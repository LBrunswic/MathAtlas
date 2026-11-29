import GX.BBS.FutPastLine
import GX.BBS.CTCVertex

/-!
# BBS § 6.2, the achronal vocabulary of singular κ-spacetimes: achronal and acausal subsets, their local forms inside an open set, edgeless subsets and space-like surfaces, over FutPast's curves, every κ

Target `T-bbs-s6-achronal` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-255, DEC-257). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2315–2370. Imports the strict `GX.BBS.FutPastLine`
(local futures `FutIn`, `PastIn` in an open set) and `GX.BBS.CTCVertex` (closed time-like curves
at a Misner vertex). 0 `sorry`, standard axioms only.

* **`bbsdef:subset_achronal_resp_acausal`** — `colI_v1.tex:2318` — in the readings of DEC-257
  (delegated under DEC-213; « non-trivial » = not constant on `[0, 1]`):
  `GX.SingularChartStructure.IsAchronal`, `…IsAcausal`, `…IsAchronalIn`, `…IsAcausalIn`,
  `…IsLocallyAchronal`, `…IsLocallyAcausal`.
* **`bbsdef:locally_achronal_subset_edgeless`** — `colI_v1.tex:2331` — in the readings of DEC-257
  (« the past of `x` (inside `U`) » = `I⁻_U(x)`): `GX.SingularChartStructure.IsEdgeless`.
* **`bbsdef:space_like_surface_closed_edgeless`** — `colI_v1.tex:2367` — in the readings of
  DEC-257 (« smooth » = `C¹`, in every chart): `GX.SingularChartStructure.IsSpacelikeSurface`.

Each marked notion (achronal, acausal, locally achronal, edgeless, space-like surface) has, **in a
singular κ-structure**, a non-empty instance (§ 5, the regular flat structure `GX.flatStructure` on
`X_0`), and achronality, local achronality and edgelessness a stated non-instance (§ 5; § 4 at
`κ = −1`); `IsSpacelikeC1` has no stated non-instance and the variant `IsEdgelessCausal` no
structure-level positive instance.

> A subset $S$ of $M$ is \textit{achronal} (resp. \textit{acausal}) if there is no non-trivial
> time-like (resp. causal) curve joining two points in $S$. It is only \textit{locally achronal}
> (resp. \textit{locally acausal}) if every point in $S$ admits a neighborhood $U$ such that the
> intersection $U \cap S$ is achronal (resp. acausal) inside $U$. (l.2320–2324)
>
> A locally achronal subset $S$ is \textit{edgeless} if every point $x$ in $S$ admits a neighborhood
> $U$ such that every causal curve in $U$ joining one point of the past of $x$ (inside $U$) to a
> point in the future (in $U$) of $x$ intersects $S$. (l.2332–2335)
>
> A space-like surface $S$ in $M$ is a closed edgeless locally acausal subset whose intersection
> with the regular part $M^\ast$ is a smooth embedded space-like surface. (l.2368–2369)

## Main declarations

* **One construction for every curve class** (§ 1, DEC-214 factorised): for a class `Γ` of curves
  on `[0, 1]`, `GX.IsAchronalFor Γ U S` (every curve of `Γ` in `U` with both ends in `S` is
  constant on `[0, 1]`, `GX.IsNontrivialOn`), `GX.IsLocallyAchronalFor`, `GX.futFor`, `GX.pastFor`,
  `GX.IsEdgelessFor`; monotonicity in `S`, `U`, `Γ`; neighbourhoods may be taken open
  (`GX.isLocallyAchronalFor_iff_open`, `GX.IsEdgeCond.mono`); achronal ⇒ locally achronal.
* **In a singular κ-structure** (§ 2): the six notions of l.2320–2324 and `IsEdgeless` for the curves
  `SingularChartStructure.IsCurve (KLt κ)` (time-like) and `(KLe κ)` (causal) of FutPast;
  `IsCurve.mono`, so acausal ⇒ achronal (`IsAcausal.isAchronal`, `IsLocallyAcausal.…`);
  `futFor` is FutPastLine's `FutIn` (`futFor_eq_futIn`); the edgeless condition with `J^±_U` in
  place of `I^±_U` implies the one of record (`isEdgeless_of_causal`); **space-like surfaces**
  `IsSpacelikeSurface` (closed, edgeless, locally acausal, and `IsSpacelikeC1` on `S ∖ 𝓛`: in every
  chart, near every point, a `C¹` embedded parametrised surface of `X_κ` whose differential is
  positive definite for `kMetric κ`), locally achronal (`IsSpacelikeSurface.isLocallyAchronal`).
* **In the local model** `e(𝔢(L))` (§ 3): the same notions for its curves `DevData.IsCurve`;
  achronality in the structure implies it in the model (`isAchronal_model_of_structure`).
* **Instances** (§ 4, `κ = −1` unless said): the vertex `{p̄}` of every `e(𝔢(L))` is achronal and
  locally achronal for the model's curves (`GammaLinkCircle.DevData.isAchronal_O`, from
  `chronFuture_vertex`); at a time-like line the vertex and `[p̄, 1]`, two points of the singular
  line, are **not** achronal, in the model and in the structure
  (`GammaLinkCircle.DevData.not_isAchronal_timelike`, `GX.exists_timelike_not_achronal`); a point of a
  closed time-like curve is not achronal, so at a Misner line, every κ, every neighbourhood of the
  vertex contains a point `x` with `{x}` not achronal (`GX.exists_misner_not_achronal_near_vertex`);
  the vertex of a Misner `e(𝔢(L))` is a closed, achronal, edgeless subset for the model's curves
  (`GX.exists_misner_vertex_edgeless`); `∅` is a space-like surface (`isSpacelikeSurface_empty`).
* **Instances in a singular κ-structure** (§ 5, `κ = 0`): `GX.flatStructure`, the regular structure
  of `X_0 = E^{1,2} ⊔ E^{1,2}` (empty singular set, identity chart), where every curve is
  controlled by the time function `GX.flatTime = x₀ t` (`flatTime_mono`, `flatTime_lt`,
  `flat_const_of_flatTime_eq`). Positive: the slice `GX.flatSlice = {x₀ = 1, t = 0}` is acausal,
  achronal, edgeless (intermediate values) and a space-like surface
  (`flatStructure_isSpacelikeSurface_flatSlice`, with the `C¹` embedding `u ↦ (1, (0, u))`).
  Negative: `X_0` is not locally achronal (`flatStructure_not_isLocallyAchronal_univ`, a time-like
  segment in every neighbourhood); the point `(1, 0)` is closed and achronal but not edgeless
  (`flatStructure_not_isEdgeless_point`, a vertical segment at a spatial offset from `I⁻_U` to
  `I⁺_U`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` a singular AdS manifold, only massive particles, no interaction (l.2276–2277) | ⚠ weakened: every singular κ-structure (DEC-214), every κ, any singularities |
| « non-trivial » curve « joining two points in `S` » (l.2321) | ⚠ reading (DEC-257): a curve on `[0, 1]` from a point of `S` to a point of `S`, not constant on `[0, 1]` (the ends may coincide: a closed curve counts) |
| time-like (causal) curves through singular points | ✓ FutPast's `IsCurve (KLt κ)` (`IsCurve (KLe κ)`), DEC-255 (a), (b) |
| « neighborhood `U` », « inside `U` » (l.2323–2324) | ✓ `U ∈ 𝓝 x`, the curves with values in `U` (equivalently `U` open) |
| « the past of `x` (inside `U`) », « the future (in `U`) » (l.2333–2334) | ⚠ reading (DEC-257): `I^∓_U(x)` (time-like curves in `U`); the `J^∓_U` reading implies it |
| « causal curve in `U` … intersects `S` » (l.2334–2335) | ✓ some parameter in `[0, 1]` lands in `S` |
| « smooth embedded space-like surface » of `M*` (l.2369) | ⚠ reading (DEC-257): in every chart, locally a `C¹` topological embedding of an open set of `ℝ²` into `X_κ` whose differential is `kMetric`-positive definite; « smooth » (`C^∞`) implies it |

## SCOPE (disclosed)

* **(a) Model and structure.** In a singular κ-structure the curves are FutPast's, read through
  **some** local model at a singular parameter. At a singular vertex the positive instances (the
  vertex achronal, the Misner vertex edgeless) are proved for the model's own curves
  `DevData.IsCurve` only, which are curves of the structure but not conversely (germ rigidity at
  the vertex, FutPast SCOPE (b), open). The structure-level positive instances are in the regular
  flat structure of § 5; the negative ones hold in the structure at `κ = −1` (§ 4) and `κ = 0` (§ 5).
* **(b) Outside § 6.** The vertex of a Misner model is a closed, achronal, edgeless point for the
  model's curves (`I^±_U = ∅`). § 6 fixes `M` with massive particles only (l.2276–2277), so this is
  an observation outside the paper's scope, not a defect of l.2339–2342.
* **(c) Space-like surfaces.** The non-empty instance is a plane of the regular flat structure; none
  through a singular line is built, and the chart independence of `IsSpacelikeC1` is not proved
  (« every chart » is kept in the definition).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. One construction for every class of curves -/

section General

variable {M : Type*}

/-- **A non-trivial curve** on `[0, 1]`: not constant there. -/
def IsNontrivialOn (γ : ℝ → M) : Prop := ∃ s ∈ Icc (0 : ℝ) 1, γ s ≠ γ 0

/-- **`S` is achronal inside `U` for the curve class `Γ`**: no non-trivial curve of `Γ` with values
in `U` joins two points of `S`. -/
def IsAchronalFor (Γ : (ℝ → M) → Prop) (U S : Set M) : Prop :=
  ∀ γ, Γ γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) → γ 0 ∈ S → γ 1 ∈ S → ¬ IsNontrivialOn γ

/-- **`S` is locally achronal for `Γ`**: every point of `S` has a neighbourhood `U` such that
`U ∩ S` is achronal inside `U`. -/
def IsLocallyAchronalFor [TopologicalSpace M] (Γ : (ℝ → M) → Prop) (S : Set M) : Prop :=
  ∀ x ∈ S, ∃ U ∈ 𝓝 x, IsAchronalFor Γ U (U ∩ S)

/-- **The future of `x` inside `U` for `Γ`**: the final ends of the curves of `Γ` in `U` from `x`. -/
def futFor (Γ : (ℝ → M) → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, Γ γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = x ∧ γ 1 = y}

/-- **The past of `x` inside `U` for `Γ`**. -/
def pastFor (Γ : (ℝ → M) → Prop) (U : Set M) (x : M) : Set M :=
  {y | ∃ γ, Γ γ ∧ (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) ∧ γ 0 = y ∧ γ 1 = x}

/-- **The edge condition at `x` in `U`**: every curve of `Γc` in `U` from the `Γp`-past of `x` in `U`
to its `Γp`-future in `U` meets `S`. -/
def IsEdgeCond (Γp Γc : (ℝ → M) → Prop) (S U : Set M) (x : M) : Prop :=
  ∀ γ, Γc γ → (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ U) → γ 0 ∈ pastFor Γp U x → γ 1 ∈ futFor Γp U x →
    ∃ s ∈ Icc (0 : ℝ) 1, γ s ∈ S

/-- **`S` is edgeless** (l.2332–2335): locally achronal for `Γa`, and every point has a
neighbourhood where the edge condition holds, past and future for `Γp`, the joining curves in
`Γc`. -/
def IsEdgelessFor [TopologicalSpace M] (Γa Γp Γc : (ℝ → M) → Prop) (S : Set M) : Prop :=
  IsLocallyAchronalFor Γa S ∧ ∀ x ∈ S, ∃ U ∈ 𝓝 x, IsEdgeCond Γp Γc S U x

variable {Γ Γ' : (ℝ → M) → Prop} {U V S T : Set M}

theorem IsAchronalFor.mono_set (h : IsAchronalFor Γ U S) (hT : T ⊆ S) : IsAchronalFor Γ U T :=
  fun γ hγ hU h0 h1 => h γ hγ hU (hT h0) (hT h1)

theorem IsAchronalFor.mono_open (h : IsAchronalFor Γ U S) (hV : V ⊆ U) : IsAchronalFor Γ V S :=
  fun γ hγ hU h0 h1 => h γ hγ (fun s hs => hV (hU s hs)) h0 h1

theorem IsAchronalFor.mono_curves (h : IsAchronalFor Γ' U S) (hΓ : ∀ γ, Γ γ → Γ' γ) :
    IsAchronalFor Γ U S :=
  fun γ hγ hU h0 h1 => h γ (hΓ γ hγ) hU h0 h1

/-- « `U ∩ S` achronal inside `U` » is « `S` achronal inside `U` ». -/
theorem isAchronalFor_inter_iff : IsAchronalFor Γ U (U ∩ S) ↔ IsAchronalFor Γ U S :=
  ⟨fun h γ hγ hU h0 h1 => h γ hγ hU ⟨hU 0 ⟨le_rfl, zero_le_one⟩, h0⟩ ⟨hU 1 ⟨zero_le_one, le_rfl⟩, h1⟩,
    fun h => h.mono_set inter_subset_right⟩

variable [TopologicalSpace M]

/-- The neighbourhoods of « locally achronal » may be taken open. -/
theorem isLocallyAchronalFor_iff_open :
    IsLocallyAchronalFor Γ S ↔ ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ IsAchronalFor Γ U (U ∩ S) :=
  ⟨fun h x hx => by
    obtain ⟨U, hU, hA⟩ := h x hx
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hV, hxV, ((isAchronalFor_inter_iff.1 hA).mono_open hVU).mono_set inter_subset_right⟩,
    fun h x hx => by
    obtain ⟨U, hU, hxU, hA⟩ := h x hx
    exact ⟨U, hU.mem_nhds hxU, hA⟩⟩

/-- **Achronal ⇒ locally achronal.** -/
theorem IsAchronalFor.isLocallyAchronalFor (h : IsAchronalFor Γ univ S) :
    IsLocallyAchronalFor Γ S :=
  fun _ _ => ⟨univ, univ_mem, isAchronalFor_inter_iff.2 h⟩

theorem IsLocallyAchronalFor.mono_set (h : IsLocallyAchronalFor Γ S) (hT : T ⊆ S) :
    IsLocallyAchronalFor Γ T :=
  fun x hx => by
    obtain ⟨U, hU, hA⟩ := h x (hT hx)
    exact ⟨U, hU, hA.mono_set (inter_subset_inter_right U hT)⟩

theorem IsLocallyAchronalFor.mono_curves (h : IsLocallyAchronalFor Γ' S)
    (hΓ : ∀ γ, Γ γ → Γ' γ) : IsLocallyAchronalFor Γ S :=
  fun x hx => by
    obtain ⟨U, hU, hA⟩ := h x hx
    exact ⟨U, hU, hA.mono_curves hΓ⟩

omit [TopologicalSpace M] in
/-- **The edge condition passes to smaller neighbourhoods** (so `U` may be taken open). -/
theorem IsEdgeCond.mono {Γp Γc : (ℝ → M) → Prop} {x : M} (h : IsEdgeCond Γp Γc S U x)
    (hV : V ⊆ U) : IsEdgeCond Γp Γc S V x :=
  fun γ hγ hγV h0 h1 => by
    obtain ⟨γ₀, hγ₀, hγ₀V, e0, e1⟩ := h0
    obtain ⟨γ₁, hγ₁, hγ₁V, f0, f1⟩ := h1
    exact h γ hγ (fun s hs => hV (hγV s hs)) ⟨γ₀, hγ₀, fun s hs => hV (hγ₀V s hs), e0, e1⟩
      ⟨γ₁, hγ₁, fun s hs => hV (hγ₁V s hs), f0, f1⟩

omit [TopologicalSpace M] in
/-- A larger past/future class gives a stronger edge condition. -/
theorem IsEdgeCond.mono_curves {Γp Γp' Γc : (ℝ → M) → Prop} {x : M}
    (h : IsEdgeCond Γp' Γc S U x) (hΓ : ∀ γ, Γp γ → Γp' γ) : IsEdgeCond Γp Γc S U x :=
  fun γ hγ hγU h0 h1 => by
    obtain ⟨γ₀, hγ₀, hγ₀U, e0, e1⟩ := h0
    obtain ⟨γ₁, hγ₁, hγ₁U, f0, f1⟩ := h1
    exact h γ hγ hγU ⟨γ₀, hΓ _ hγ₀, hγ₀U, e0, e1⟩ ⟨γ₁, hΓ _ hγ₁, hγ₁U, f0, f1⟩

end General

/-! ## 2. In a singular κ-structure -/

section Structure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **Curves for a relation are curves for a weaker one** (time-like curves are causal). -/
theorem SingularChartStructure.IsCurve.mono {A : SingularKStructure κ M}
    {R R' : KAmb 2 → KAmb 2 → Prop} (hRR : ∀ a b, R a b → R' a b) {γ : ℝ → M}
    (h : A.IsCurve R γ) : A.IsCurve R' γ :=
  by
  obtain ⟨hc, hreg, hline⟩ := h
  refine ⟨hc, fun s hs hsr => ?_, fun s hs hl => ?_⟩
  · obtain ⟨e, he, ε, hε, hw⟩ := hreg s hs hsr
    exact ⟨e, he, ε, hε, fun s₁ h₁ =>
      ⟨(hw s₁ h₁).1, fun s₂ h₂ h12 => hRR _ _ ((hw s₁ h₁).2 s₂ h₂ h12)⟩⟩
  · obtain ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, hw⟩ := hline s hs hl
    exact ⟨L, tL, C, Δ, φ, hφ, ε, hε, hsrc, fun s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂ =>
      hRR _ _ (hw s₁ h₁ s₂ h₂ h12 hor q₁ q₂ hq₁ hq₂)⟩

namespace SingularChartStructure

variable (A : SingularKStructure κ M)

/-- **`bbsdef:subset_achronal_resp_acausal`, achronal** (l.2320–2321): no non-trivial future
time-like curve joins two points of `S`. -/
def IsAchronal (S : Set M) : Prop := IsAchronalFor (A.IsCurve (KLt κ)) univ S

/-- **Acausal** (l.2320–2321): no non-trivial future causal curve joins two points of `S`. -/
def IsAcausal (S : Set M) : Prop := IsAchronalFor (A.IsCurve (KLe κ)) univ S

/-- **`S` achronal inside `U`**: the time-like curves with values in `U`. -/
def IsAchronalIn (U S : Set M) : Prop := IsAchronalFor (A.IsCurve (KLt κ)) U S

/-- **`S` acausal inside `U`.** -/
def IsAcausalIn (U S : Set M) : Prop := IsAchronalFor (A.IsCurve (KLe κ)) U S

/-- **Locally achronal** (l.2322–2324): every point of `S` has a neighbourhood `U` with `U ∩ S`
achronal inside `U`. -/
def IsLocallyAchronal (S : Set M) : Prop := IsLocallyAchronalFor (A.IsCurve (KLt κ)) S

/-- **Locally acausal** (l.2322–2324). -/
def IsLocallyAcausal (S : Set M) : Prop := IsLocallyAchronalFor (A.IsCurve (KLe κ)) S

/-- **`bbsdef:locally_achronal_subset_edgeless`** (l.2332–2335): `S` is locally achronal, and every
`x ∈ S` has a neighbourhood `U` such that every causal curve in `U` from `I⁻_U(x)` to `I⁺_U(x)`
meets `S`. -/
def IsEdgeless (S : Set M) : Prop :=
  IsEdgelessFor (A.IsCurve (KLt κ)) (A.IsCurve (KLt κ)) (A.IsCurve (KLe κ)) S

/-- The variant of « edgeless » reading « the past of `x` » as `J⁻_U(x)` (causal curves). -/
def IsEdgelessCausal (S : Set M) : Prop :=
  IsEdgelessFor (A.IsCurve (KLt κ)) (A.IsCurve (KLe κ)) (A.IsCurve (KLe κ)) S

/-- **A `C¹` embedded space-like surface of the regular part** (the reading of l.2369): at every
point `x ∈ T`, in every chart `e` at `x`, there are a neighbourhood `V ⊆ e.source` of `x`, an open
`D ⊆ ℝ²` and a map `f`, `C¹` on `D`, a topological embedding on `D`, with `f(D) = e(T ∩ V)`, whose
differential is positive definite for `kMetric κ` (space-like tangent planes). -/
def IsSpacelikeC1 (T : Set M) : Prop :=
  ∀ x ∈ T, ∀ e ∈ A.atlas, x ∈ e.source → ∃ V ∈ 𝓝 x, V ⊆ e.source ∧
    ∃ D : Set (EuclideanSpace ℝ (Fin 2)), IsOpen D ∧ ∃ f : EuclideanSpace ℝ (Fin 2) → KAmb 2,
      ContDiffOn ℝ 1 f D ∧ Topology.IsEmbedding (D.restrict f) ∧
        f '' D = (fun y => ((e y : kModel κ 2) : KAmb 2)) '' (T ∩ V) ∧
        ∀ u ∈ D, ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → 0 < kMetric κ (fderiv ℝ f u v)

/-- **`bbsdef:space_like_surface_closed_edgeless`** (l.2368–2369): a closed, edgeless, locally
acausal subset whose intersection with the regular part `M* = M ∖ 𝓛` is a `C¹` embedded
space-like surface. -/
def IsSpacelikeSurface (S : Set M) : Prop :=
  IsClosed S ∧ A.IsEdgeless S ∧ A.IsLocallyAcausal S ∧ A.IsSpacelikeC1 (S ∩ A.singᶜ)

variable {A}

/-- **Acausal ⇒ achronal.** -/
theorem IsAcausal.isAchronal {S : Set M} (h : A.IsAcausal S) : A.IsAchronal S :=
  IsAchronalFor.mono_curves h fun _ hγ => hγ.mono fun _ _ h => KLt.kle h

theorem IsLocallyAcausal.isLocallyAchronal {S : Set M} (h : A.IsLocallyAcausal S) :
    A.IsLocallyAchronal S :=
  IsLocallyAchronalFor.mono_curves h fun _ hγ => hγ.mono fun _ _ h => KLt.kle h

theorem IsAchronal.isLocallyAchronal {S : Set M} (h : A.IsAchronal S) : A.IsLocallyAchronal S :=
  IsAchronalFor.isLocallyAchronalFor h

theorem IsAcausal.isLocallyAcausal {S : Set M} (h : A.IsAcausal S) : A.IsLocallyAcausal S :=
  IsAchronalFor.isLocallyAchronalFor h

/-- The future inside `U` of the general construction is FutPastLine's `FutIn`. -/
theorem futFor_eq_futIn (R : KAmb 2 → KAmb 2 → Prop) (U : Set M) (x : M) :
    futFor (A.IsCurve R) U x = A.FutIn R U x ∧ pastFor (A.IsCurve R) U x = A.PastIn R U x :=
  ⟨rfl, rfl⟩

/-- **The `J^±_U` reading of « edgeless » implies the `I^±_U` one of record.** -/
theorem isEdgeless_of_causal {S : Set M} (h : A.IsEdgelessCausal S) : A.IsEdgeless S :=
  ⟨h.1, fun x hx => by
    obtain ⟨U, hU, hE⟩ := h.2 x hx
    exact ⟨U, hU, hE.mono_curves fun _ hγ => hγ.mono fun _ _ h => KLt.kle h⟩⟩

theorem IsSpacelikeSurface.isLocallyAchronal {S : Set M} (h : A.IsSpacelikeSurface S) :
    A.IsLocallyAchronal S :=
  h.2.2.1.isLocallyAchronal

/-- **Instance: the empty set is a space-like surface**, in every singular κ-structure. -/
theorem isSpacelikeSurface_empty : A.IsSpacelikeSurface ∅ :=
  ⟨isClosed_empty, ⟨fun _ h => h.elim, fun _ h => h.elim⟩, fun _ h => h.elim,
    fun _ h => h.1.elim⟩

end SingularChartStructure

end Structure

/-! ## 3. In the local model `e(𝔢(L))` -/

section Model

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **Achronal in `e(𝔢(L))`** for the model's own time-like curves. -/
def IsAchronal (κ : ℝ) (S : Set (Susp (BiSusp L))) : Prop :=
  IsAchronalFor (Δ.IsCurve κ (KLt κ)) univ S

/-- **Acausal in `e(𝔢(L))`.** -/
def IsAcausal (κ : ℝ) (S : Set (Susp (BiSusp L))) : Prop :=
  IsAchronalFor (Δ.IsCurve κ (KLe κ)) univ S

/-- **Locally achronal in `e(𝔢(L))`.** -/
def IsLocallyAchronal (κ : ℝ) (S : Set (Susp (BiSusp L))) : Prop :=
  IsLocallyAchronalFor (Δ.IsCurve κ (KLt κ)) S

/-- **Edgeless in `e(𝔢(L))`.** -/
def IsEdgeless (κ : ℝ) (S : Set (Susp (BiSusp L))) : Prop :=
  IsEdgelessFor (Δ.IsCurve κ (KLt κ)) (Δ.IsCurve κ (KLt κ)) (Δ.IsCurve κ (KLe κ)) S

/-- The model's curves are curves of `e(𝔢(L))` as a singular κ-structure. -/
theorem isCurve_structure {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve κ R γ) :
    (Δ.liftedSusp.kSuspStructure κ).IsCurve R γ :=
  (Δ.liftedSusp.kSuspStructure κ).isCurve_of_model
    ((Δ.liftedSusp.kSuspStructure κ).isIso_refl) hR hγ (fun _ _ => trivial)

/-- **Achronal in the structure ⇒ achronal for the model's curves.** -/
theorem isAchronal_model_of_structure {κ : ℝ} {S : Set (Susp (BiSusp L))}
    (h : (Δ.liftedSusp.kSuspStructure κ).IsAchronal S) : Δ.IsAchronal κ S :=
  IsAchronalFor.mono_curves h fun _ hγ => Δ.isCurve_structure (isKInvariant_klt κ) hγ

theorem isAcausal_model_of_structure {κ : ℝ} {S : Set (Susp (BiSusp L))}
    (h : (Δ.liftedSusp.kSuspStructure κ).IsAcausal S) : Δ.IsAcausal κ S :=
  IsAchronalFor.mono_curves h fun _ hγ => Δ.isCurve_structure (isKInvariant_kle κ) hγ

end GammaLinkCircle.DevData

end Model

/-! ## 4. Instances -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem isClosed_O {S : Type*} [TopologicalSpace S] : IsClosed (Susp.O : Set (Susp S)) :=
  isClosed_eq Susp.continuous_r continuous_const

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **Instance: the vertex `{p̄}` of every `e(𝔢(L))` is achronal** (`κ = −1`, every `L`) for the
model's curves: `I⁺(p̄) = e(ℍ⁺)` does not contain `p̄` (`chronFuture_vertex`). -/
theorem isAchronal_O : Δ.IsAchronal (-1) Susp.O :=
  fun γ hγ _ h0 h1 _ => by
    have h : γ 1 ∈ Δ.chronFuture (-1) (γ 0) := ⟨γ, hγ, rfl, rfl⟩
    rw [Δ.chronFuture_vertex h0] at h
    exact notMem_suspCone_of_mem_O h1 h

theorem isLocallyAchronal_O : Δ.IsLocallyAchronal (-1) Susp.O :=
  IsAchronalFor.isLocallyAchronalFor Δ.isAchronal_O

/-- **Instance: two points of a time-like singular line are not achronal** (`κ = −1`): at a
time-like `L` (`Q(p) < 0`), the vertex `x` and `[p̄, 1]` are two distinct points of the singular
line joined by a time-like curve of the model along the line (DEC-255 (b)), so `{x, [p̄, 1]}` is
achronal neither for the model's curves nor in the structure. -/
theorem not_isAchronal_timelike (hp : Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0)
    {x : Susp (BiSusp L)} (hx : x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    haveI := C.nonempty
    x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      Susp.mk (BiSusp.north L, 1) ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      x ≠ Susp.mk (BiSusp.north L, 1) ∧
      ¬ Δ.IsAchronal (-1) {x, Susp.mk (BiSusp.north L, 1)} ∧
      ¬ (Δ.liftedSusp.kSuspStructure (-1)).IsAchronal {x, Susp.mk (BiSusp.north L, 1)} :=
  by
  haveI := C.nonempty
  set y : Susp (BiSusp L) := Susp.mk (BiSusp.north L, 1) with hy_def
  have hxs : x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := Δ.mem_sing_of_mem_O hx
  have hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    Or.inr ⟨(BiSusp.north L, 1), ⟨Or.inl rfl, trivial⟩, rfl⟩
  have hxy : x ≠ y := fun h => by
    have h' : y.r = 0 := h ▸ hx
    exact one_ne_zero h'
  have hpiece : ∃ b : Bool, C.pt ∈ HS.piece 2 (hypPiece b) := by
    have hn := HS.minkQ_lt_zero_iff_norm.1 hp
    rcases lt_trichotomy ((C.pt : HS 2) : 𝕄).1 0 with h | h | h
    · refine ⟨false, ?_⟩
      show Causal.Flat.IsFutureTimelike _
      exact ⟨by simpa using h, by simpa using hp⟩
    · rw [h, abs_zero] at hn
      exact absurd hn (not_lt.2 (norm_nonneg _))
    · exact ⟨true, show Causal.Flat.IsFutureTimelike _ from ⟨h, hp⟩⟩
  obtain ⟨b, hb⟩ := hpiece
  have hyc : y ∈ suspCone (Δ.hypPart b) :=
    ⟨(BiSusp.north L, 1), ⟨(Δ.north_mem_hypPart_iff b).2 hb, mem_Ioi.2 zero_lt_one⟩, rfl⟩
  obtain ⟨γ, hγ, h0, h1, -⟩ := Δ.suspCone_subset_radial hx b hyc
  have key : ∀ Γ : (ℝ → Susp (BiSusp L)) → Prop, Γ γ → ¬ IsAchronalFor Γ univ {x, y} := by
    intro Γ hΓ hA
    have hI : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h0 h1
      refine hA γ hΓ (fun _ _ => trivial) (by rw [h1]; exact Or.inr rfl) (by rw [h0]; exact Or.inl rfl)
        ⟨1, hI, ?_⟩
      rw [h0, h1]; exact hxy
    · simp only [↓reduceIte] at h0 h1
      refine hA γ hΓ (fun _ _ => trivial) (by rw [h0]; exact Or.inl rfl) (by rw [h1]; exact Or.inr rfl)
        ⟨1, hI, ?_⟩
      rw [h0, h1]; exact hxy.symm
  exact ⟨hxs, hys, hxy, key _ hγ, key _ (Δ.isCurve_structure (isKInvariant_klt _) hγ)⟩

end GammaLinkCircle.DevData

/-- **A point of a closed time-like curve is not achronal**, in every singular κ-structure. -/
theorem SingularChartStructure.not_isAchronal_of_isClosedCurve {κ : ℝ} {M : Type*}
    [TopologicalSpace M] {A : SingularKStructure κ M} {Γ : ℝ → M}
    (h : A.IsClosedCurve (KLt κ) Γ) : ¬ A.IsAchronal {Γ 0} :=
  fun hA => by
  obtain ⟨hc, h01, s₁, hs₁, s₂, hs₂, hne⟩ := h
  refine hA Γ hc (fun _ _ => trivial) rfl h01.symm ?_
  by_cases h1 : Γ s₁ = Γ 0
  · exact ⟨s₂, hs₂, fun h2 => hne (h1.trans h2.symm)⟩
  · exact ⟨s₁, hs₁, h1⟩

/-- **Instance (`κ = −1`): a time-like singular line exists, and two of its points are not
achronal.** -/
theorem exists_timelike_not_achronal :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ ∃ x y : Susp (BiSusp L),
        x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
        x ≠ y ∧ ¬ (Δ.liftedSusp.kSuspStructure (-1)).IsAchronal {x, y} :=
  by
  obtain ⟨L, _, C, Δ, a, ht, hp, -⟩ := exists_timelike_line_futpast
  haveI := C.nonempty
  have hx : Susp.mk (BiSusp.north L, 0) ∈ (Susp.O : Set (Susp (BiSusp L))) := rfl
  obtain ⟨h1, h2, h3, -, h5⟩ := Δ.not_isAchronal_timelike hp hx
  exact ⟨L, inferInstance, C, Δ, a, ht, _, _, h1, h2, h3, h5⟩

/-- **Instance (Misner, every κ): non-achronal points in every neighbourhood of the vertex.** -/
theorem exists_misner_not_achronal_near_vertex :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧
        ∀ (κ : ℝ) (x : Susp (BiSusp L)), x ∈ (Susp.O : Set (Susp (BiSusp L))) → ∀ U ∈ 𝓝 x,
          ∃ y ∈ U, ¬ (Δ.liftedSusp.kSuspStructure κ).IsAchronal {y} :=
  by
  obtain ⟨L, _, C, Δ, hC, hO, h⟩ := exists_misner_ctc_near_vertex
  refine ⟨L, inferInstance, C, Δ, hC, hO, fun κ x hx U hU => ?_⟩
  obtain ⟨⟨Γ, hΓ, hΓU⟩, -⟩ := h κ x hx U hU
  exact ⟨Γ 0, hΓU 0, SingularChartStructure.not_isAchronal_of_isClosedCurve hΓ⟩

/-- **Instance (Misner, `κ = −1`): the vertex is a closed, achronal, edgeless subset** for the
model's curves (`I^±_U(p̄) = ∅`). -/
theorem exists_misner_vertex_edgeless :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ (Susp.O : Set (Susp (BiSusp L))).Nonempty ∧
        IsClosed (Susp.O : Set (Susp (BiSusp L))) ∧ Δ.IsAchronal (-1) Susp.O ∧
        Δ.IsEdgeless (-1) Susp.O :=
  by
  obtain ⟨L, _, C, Δ, hC, h⟩ := exists_misner_spacetime
  haveI := C.nonempty
  refine ⟨L, inferInstance, C, Δ, hC, ⟨Susp.mk (BiSusp.north L, 0), rfl⟩, isClosed_O,
    Δ.isAchronal_O, Δ.isLocallyAchronal_O, fun x hx => ⟨univ, univ_mem, ?_⟩⟩
  rintro γ - - ⟨γ₀, hγ₀, -, e0, e1⟩ -
  have : γ 0 ∈ Δ.chronPast (-1) x := ⟨γ₀, hγ₀, e0, e1⟩
  rw [(h x hx).2] at this
  exact this.elim

end Instances


/-! ## 5. Instances in a singular κ-structure: the regular flat structure on `X_0` -/

section Flat

/-- **The regular flat structure on `X_0`** (`κ = 0`, `X_0 = E^{1,2} ⊔ E^{1,2}`, DEC-214): empty
singular set, the identity chart. A singular κ-structure in which every curve is controlled. -/
def flatStructure : SingularKStructure 0 (kModel 0 2) where
  sing := ∅
  atlas := {OpenPartialHomeomorph.refl _}
  compatible := by
    intro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
    exact StructureGroupoid.id_mem _
  support_eq := by
    ext x
    simp only [compl_empty, mem_univ, iff_true]
    exact mem_support.2 ⟨_, mem_singleton _, by simp⟩

/-- The point `(1, w)` of the sheet `x₀ = 1` of `X_0`. -/
def flatPt (w : 𝕄) : kModel 0 2 := ⟨(1, w), by simp [kModel, kForm]⟩

theorem continuous_flatPt : Continuous flatPt :=
  (continuous_const.prodMk continuous_id).subtype_mk _

theorem flatPt_injective : Function.Injective flatPt := fun a b h => by
  have := congrArg (fun q : kModel 0 2 => (q : KAmb 2).2) h
  simpa [flatPt] using this

/-- **The time function `x₀ t` of `X_0`** (`t` on the sheet `x₀ = 1`, `−t` on `x₀ = −1`). -/
def flatTime (q : kModel 0 2) : ℝ := (q : KAmb 2).1 * (q : KAmb 2).2.1

theorem continuous_flatTime : Continuous flatTime :=
  (continuous_fst.comp continuous_subtype_val).mul
    ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)

theorem fst_sq_of_mem_kModel_zero {p : KAmb 2} (hp : p ∈ kModel 0 2) : p.1 ^ 2 = 1 := by
  have : kForm 0 p = 1 := hp
  simpa [kForm] using this

/-- `KLe 0` relates points of one sheet only. -/
theorem fst_eq_of_kle_zero {a b : KAmb 2} (ha : a ∈ kModel 0 2) (hb : b ∈ kModel 0 2)
    (h : KLe 0 a b) : b.1 = a.1 ∧ kPolar 0 a b = 1 := by
  have ha2 := fst_sq_of_mem_kModel_zero ha
  have hb2 := fst_sq_of_mem_kModel_zero hb
  have hP : kPolar 0 a b = a.1 * b.1 := by simp [kPolar]
  have h1 := h.1
  rw [hP] at h1
  have hab : a.1 * b.1 = 1 := by
    have hsq : (a.1 * b.1 - 1) * (a.1 * b.1 + 1) = 0 := by
      have : (a.1 * b.1) ^ 2 = 1 := by rw [mul_pow, ha2, hb2]; norm_num
      linear_combination this
    rcases mul_eq_zero.1 hsq with h' | h'
    · linarith
    · linarith
  exact ⟨by linear_combination (-b.1) * ha2 + a.1 * hab, by rw [hP, hab]⟩

theorem kTime_zero_eq {a b : KAmb 2} (hb1 : b.1 = a.1) (hP : kPolar 0 a b = 1) :
    kTime 0 a (b - kPolar 0 a b • a) = b.1 * b.2.1 - a.1 * a.2.1 := by
  rw [hP, one_smul]
  simp only [kTime, le_refl, if_true, Prod.fst_sub, Prod.snd_sub]
  rw [hb1]; ring

theorem flatTime_le_of_kle {a b : kModel 0 2} (h : KLe 0 (a : KAmb 2) b) :
    flatTime a ≤ flatTime b := by
  obtain ⟨hb1, hP⟩ := fst_eq_of_kle_zero a.2 b.2 h
  have := h.2.2
  rw [kTime_zero_eq hb1 hP] at this
  unfold flatTime; linarith

theorem flatTime_lt_of_klt {a b : kModel 0 2} (h : KLt 0 (a : KAmb 2) b) :
    flatTime a < flatTime b := by
  obtain ⟨hb1, hP⟩ := fst_eq_of_kle_zero a.2 b.2 h.kle
  have := h.2.2
  rw [kTime_zero_eq hb1 hP] at this
  unfold flatTime; linarith

/-- A causal pair at equal time is a point. -/
theorem eq_of_kle_of_flatTime_eq {a b : kModel 0 2} (h : KLe 0 (a : KAmb 2) b)
    (ht : flatTime a = flatTime b) : a = b := by
  obtain ⟨hb1, hP⟩ := fst_eq_of_kle_zero a.2 b.2 h
  have ha2 := fst_sq_of_mem_kModel_zero a.2
  have hm := h.2.1
  rw [hP, one_smul] at hm
  unfold flatTime at ht
  have hT : (b : KAmb 2).2.1 = (a : KAmb 2).2.1 := by
    rw [hb1] at ht
    have h0 : (a : KAmb 2).1 ≠ 0 := fun h0 => by rw [h0] at ha2; norm_num at ha2
    exact (mul_left_cancel₀ h0 ht).symm
  simp only [kMetric, Prod.fst_sub, Prod.snd_sub, div_zero, zero_add, Causal.Flat.minkQ, hT,
    sub_self] at hm
  have hx : (b : KAmb 2).2.2 - (a : KAmb 2).2.2 = 0 := by
    have : ‖(b : KAmb 2).2.2 - (a : KAmb 2).2.2‖ ^ 2 ≤ 0 := by nlinarith
    exact norm_eq_zero.1 (by nlinarith [norm_nonneg ((b : KAmb 2).2.2 - (a : KAmb 2).2.2)])
  exact Subtype.ext (Prod.ext hb1.symm (Prod.ext hT.symm (sub_eq_zero.1 hx).symm))

/-- A curve of `X_0` all of whose ordered pairs on `[0, 1]` are `R`-related is an `R`-curve of the
flat structure. -/
theorem flat_isCurve {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → kModel 0 2}
    (hc : ContinuousOn γ (Icc 0 1))
    (h : ∀ s₁ ∈ Icc (0 : ℝ) 1, ∀ s₂ ∈ Icc (0 : ℝ) 1, s₁ < s₂ → R (γ s₁ : KAmb 2) (γ s₂)) :
    flatStructure.IsCurve R γ :=
  ⟨hc, fun _ _ _ => ⟨OpenPartialHomeomorph.refl _, mem_singleton _, 1, one_pos, fun s₁ h₁ =>
    ⟨by simp, fun s₂ h₂ h12 => h s₁ h₁.2 s₂ h₂.2 h12⟩⟩,
    fun _ _ hl => absurd hl.1 (notMem_empty _)⟩

/-- The windows of a curve of the flat structure. -/
theorem flat_window {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → kModel 0 2}
    (h : flatStructure.IsCurve R γ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → R (γ s₁ : KAmb 2) (γ s₂) := by
  obtain ⟨e, he, ε, hε, hw⟩ := h.2.1 s hs (notMem_empty _)
  change e ∈ ({OpenPartialHomeomorph.refl _} : Set _) at he
  rw [mem_singleton_iff] at he
  subst he
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => (hw s₁ h₁).2 s₂ h₂ h12⟩

/-- The clamp of `ℝ` onto `[0, 1]`. -/
def clamp01 (s : ℝ) : ℝ := max 0 (min s 1)

theorem clamp01_mem (s : ℝ) : clamp01 s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clamp01_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clamp01 s = s := by
  simp [clamp01, hs.1, hs.2]

theorem clamp01_mono : Monotone clamp01 := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem abs_clamp01_sub (a b : ℝ) : |clamp01 a - clamp01 b| ≤ |a - b| := by
  rw [abs_le]
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  constructor <;> (simp only [clamp01, max_def, min_def]; split_ifs <;> linarith)

/-- Windows of `[0, 1]` read through the clamp, around any real `s`. -/
theorem clamp_window {P : ℝ → ℝ → Prop}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ → P s₁ s₂)
    (s : ℝ) : ∃ ε > 0, ∀ s₁ ∈ Ioo (s - ε) (s + ε), ∀ s₂ ∈ Ioo (s - ε) (s + ε),
      clamp01 s₁ < clamp01 s₂ → P (clamp01 s₁) (clamp01 s₂) := by
  obtain ⟨ε, hε, hw⟩ := h _ (clamp01_mem s)
  have hin : ∀ u ∈ Ioo (s - ε) (s + ε), clamp01 u ∈ parWin (clamp01 s) ε := fun u hu => by
    refine ⟨?_, clamp01_mem u⟩
    have hu' : |u - s| < ε := abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have := abs_lt.1 (lt_of_le_of_lt (abs_clamp01_sub u s) hu')
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => hw _ (hin s₁ h₁) _ (hin s₂ h₂) h12⟩

/-- **The time function is non-decreasing along a causal curve** of the flat structure. -/
theorem flatTime_mono {γ : ℝ → kModel 0 2} (h : flatStructure.IsCurve (KLe 0) γ) {s₁ s₂ : ℝ}
    (h₁ : s₁ ∈ Icc (0 : ℝ) 1) (h₂ : s₂ ∈ Icc (0 : ℝ) 1) (h12 : s₁ ≤ s₂) :
    flatTime (γ s₁) ≤ flatTime (γ s₂) := by
  have hm : Monotone (fun s => flatTime (γ (clamp01 s))) := monotone_of_local fun s => by
    obtain ⟨ε, hε, hw⟩ := clamp_window (fun s hs => flat_window h hs) s
    refine ⟨ε, hε, fun a ha b hb hab => ?_⟩
    rcases (clamp01_mono hab).lt_or_eq with hlt | heq
    · exact flatTime_le_of_kle (hw a ha b hb hlt)
    · show flatTime (γ (clamp01 a)) ≤ flatTime (γ (clamp01 b))
      rw [heq]
  have := hm h12
  simpa [clamp01_of_mem h₁, clamp01_of_mem h₂] using this

/-- **The time function increases strictly along a time-like curve** of the flat structure. -/
theorem flatTime_lt {γ : ℝ → kModel 0 2} (h : flatStructure.IsCurve (KLt 0) γ) :
    flatTime (γ 0) < flatTime (γ 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨ε, hε, hw⟩ := flat_window h h0
  set u := min (ε / 2) 1
  have hu0 : 0 < u := lt_min (by linarith) one_pos
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hu0.le, min_le_right _ _⟩
  have hu : u ∈ parWin 0 ε := ⟨⟨by linarith, by linarith [min_le_left (ε / 2) 1]⟩, huI⟩
  have hlt := flatTime_lt_of_klt (hw 0 ⟨⟨by linarith, by linarith⟩, h0⟩ u hu hu0)
  have hle := flatTime_mono (h.mono fun _ _ h => KLt.kle h) huI ⟨zero_le_one, le_rfl⟩ huI.2
  linarith

/-- **A causal curve of the flat structure with equal times at its ends is constant on `[0, 1]`.** -/
theorem flat_const_of_flatTime_eq {γ : ℝ → kModel 0 2} (h : flatStructure.IsCurve (KLe 0) γ)
    (ht : flatTime (γ 0) = flatTime (γ 1)) : ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hτ : ∀ s ∈ Icc (0 : ℝ) 1, flatTime (γ s) = flatTime (γ 0) := fun s hs =>
    le_antisymm (by linarith [flatTime_mono h hs h1 hs.2]) (flatTime_mono h h0 hs hs.1)
  have hP : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
      γ s₁ = γ s₂ := fun s hs => by
    obtain ⟨ε, hε, hw⟩ := flat_window h hs
    exact ⟨ε, hε, fun s₁ h₁ s₂ h₂ h12 => eq_of_kle_of_flatTime_eq (hw s₁ h₁ s₂ h₂ h12)
      (by rw [hτ s₁ h₁.2, hτ s₂ h₂.2])⟩
  set g : ℝ → kModel 0 2 := fun s => γ (clamp01 s)
  have hlc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun s => ?_
    obtain ⟨ε, hε, hw⟩ := clamp_window hP s
    have hs : s ∈ Ioo (s - ε) (s + ε) := ⟨by linarith, by linarith⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs] with a ha
    rcases lt_trichotomy (clamp01 a) (clamp01 s) with hlt | heq | hgt
    · exact hw a ha s hs hlt
    · show γ (clamp01 a) = γ (clamp01 s); rw [heq]
    · exact (hw s hs a ha hgt).symm
  intro s hs
  have := hlc.apply_eq_of_preconnectedSpace s 0
  simpa [g, clamp01_of_mem hs, clamp01_of_mem h0] using this

/-- **A straight segment with future time-like direction is a time-like curve** of the flat
structure. -/
theorem klt_zero_one {a b : 𝕄} (h : Causal.Flat.IsFutureTimelike (b - a)) :
    KLt 0 ((1, a) : KAmb 2) (1, b) := by
  have hP : kPolar 0 ((1, a) : KAmb 2) (1, b) = 1 := by simp [kPolar]
  unfold KLt
  rw [hP, one_smul]
  refine ⟨by norm_num, ?_, ?_⟩
  · simpa [kMetric] using h.2
  · simpa [kTime] using h.1

/-- The segment `s ↦ (1, a + s (b − a))` of the sheet `x₀ = 1`. -/
def flatSeg (a b : 𝕄) (s : ℝ) : kModel 0 2 := flatPt (a + s • (b - a))

theorem isCurve_flatSeg {a b : 𝕄} (h : Causal.Flat.IsFutureTimelike (b - a)) :
    flatStructure.IsCurve (KLt 0) (flatSeg a b) := by
  refine flat_isCurve (continuous_flatPt.comp (continuous_const.add
    (continuous_id.smul continuous_const))).continuousOn fun s₁ _ s₂ _ h12 => ?_
  have e : a + s₂ • (b - a) - (a + s₁ • (b - a)) = (s₂ - s₁) • (b - a) := by module
  have := klt_zero_one (a := a + s₁ • (b - a)) (b := a + s₂ • (b - a))
    (by rw [e]; exact isFutureTimelike_smul (by linarith) h)
  exact this

theorem norm_seg_le {a b : 𝕄} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖a + s • (b - a)‖ ≤ max ‖a‖ ‖b‖ := by
  have e : a + s • (b - a) = (1 - s) • a + s • b := by module
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
  nlinarith [le_max_left ‖a‖ ‖b‖, le_max_right ‖a‖ ‖b‖, hs.1, hs.2]

/-- `t = 0` on the sheet `x₀ = 1`: a space-like plane of `E^{1,2}`. -/
def flatSlice : Set (kModel 0 2) := {q | (q : KAmb 2).1 = 1 ∧ (q : KAmb 2).2.1 = 0}

theorem flatPt_mem_flatSlice : flatPt 0 ∈ flatSlice := ⟨rfl, rfl⟩

theorem isClosed_flatSlice : IsClosed flatSlice :=
  (isClosed_eq (continuous_fst.comp continuous_subtype_val) continuous_const).inter
    (isClosed_eq ((continuous_fst.comp continuous_snd).comp continuous_subtype_val)
      continuous_const)

theorem flatTime_of_mem_flatSlice {q : kModel 0 2} (hq : q ∈ flatSlice) : flatTime q = 0 := by
  simp [flatTime, hq.1, hq.2]

/-- **Instance: the slice `{x₀ = 1, t = 0}` is acausal** in the flat structure. -/
theorem flatStructure_isAcausal_flatSlice : flatStructure.IsAcausal flatSlice := by
  intro γ hγ _ h0 h1 ⟨s, hs, hne⟩
  exact hne (flat_const_of_flatTime_eq hγ
    (by rw [flatTime_of_mem_flatSlice h0, flatTime_of_mem_flatSlice h1]) s hs)

theorem flatStructure_isAchronal_flatSlice : flatStructure.IsAchronal flatSlice :=
  flatStructure_isAcausal_flatSlice.isAchronal

/-- **Instance: the slice is edgeless** in the flat structure: a causal curve from `I⁻_U(x)` to
`I⁺_U(x)` in the sheet `U = {x₀ > 0}` crosses `t = 0` (the time function, intermediate values). -/
theorem flatStructure_isEdgeless_flatSlice : flatStructure.IsEdgeless flatSlice := by
  refine ⟨flatStructure_isAchronal_flatSlice.isLocallyAchronal, fun x hx => ?_⟩
  set U : Set (kModel 0 2) := {q | 0 < (q : KAmb 2).1}
  have hU : IsOpen U := isOpen_lt continuous_const (continuous_fst.comp continuous_subtype_val)
  refine ⟨U, hU.mem_nhds (show (0 : ℝ) < (x : KAmb 2).1 by rw [hx.1]; exact one_pos), ?_⟩
  rintro γ hγ hγU ⟨γ₀, hγ₀, -, e0, e1⟩ ⟨γ₁, hγ₁, -, f0, f1⟩
  have hx0 := flatTime_of_mem_flatSlice hx
  have hneg : flatTime (γ 0) < 0 := by
    have := flatTime_lt hγ₀; rw [e0, e1, hx0] at this; exact this
  have hpos : 0 < flatTime (γ 1) := by
    have := flatTime_lt hγ₁; rw [f0, f1, hx0] at this; exact this
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one
    (continuous_flatTime.comp_continuousOn hγ.1) ⟨hneg.le, hpos.le⟩
  refine ⟨s, hs, ?_⟩
  have hpos1 : 0 < ((γ s : kModel 0 2) : KAmb 2).1 := hγU s hs
  have h2 := fst_sq_of_mem_kModel_zero (γ s).2
  have h1 : ((γ s : kModel 0 2) : KAmb 2).1 = 1 := by nlinarith
  refine ⟨h1, ?_⟩
  have : flatTime (γ s) = 0 := hs0
  simpa [flatTime, h1] using this

/-- **Instance: the slice is a `C¹` embedded space-like surface** of the regular part (here the
whole of `X_0`): `u ↦ (1, (0, u))`, with differential `v ↦ (0, (0, v))`, `kMetric = ‖v‖²`. -/
theorem flatStructure_isSpacelikeC1_flatSlice :
    flatStructure.IsSpacelikeC1 (flatSlice ∩ flatStructure.singᶜ) := by
  intro x _ e he _
  change e ∈ ({OpenPartialHomeomorph.refl _} : Set _) at he
  rw [mem_singleton_iff] at he
  subst he
  set f : EuclideanSpace ℝ (Fin 2) → KAmb 2 := fun u => (1, (0, u))
  have hf : ∀ u, HasFDerivAt f (((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)).prod
      ((0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))))) u := fun u =>
    (hasFDerivAt_const 1 u).prodMk ((hasFDerivAt_const 0 u).prodMk (hasFDerivAt_id u))
  have hcf : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  refine ⟨univ, univ_mem, by simp, univ, isOpen_univ, f,
    (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id)).contDiffOn, ?_, ?_, ?_⟩
  · exact (Function.LeftInverse.isEmbedding (f := fun q : KAmb 2 => q.2.2) (g := f)
      (fun _ => rfl) (continuous_snd.comp continuous_snd) hcf).comp
      Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨u, -, rfl⟩
      exact ⟨flatPt (0, u), ⟨⟨⟨rfl, rfl⟩, notMem_empty _⟩, trivial⟩, rfl⟩
    · rintro ⟨y, ⟨⟨⟨h1, h0⟩, -⟩, -⟩, rfl⟩
      exact ⟨(y : KAmb 2).2.2, trivial, Prod.ext h1.symm (Prod.ext h0.symm rfl)⟩
  · intro u _ v hv
    rw [(hf u).fderiv]
    simp [kMetric, Causal.Flat.minkQ, hv]

/-- **Instance: a non-empty space-like surface** — the slice `{x₀ = 1, t = 0}` of the flat
structure is closed, edgeless, locally acausal and a `C¹` embedded space-like surface. -/
theorem flatStructure_isSpacelikeSurface_flatSlice :
    flatStructure.IsSpacelikeSurface flatSlice :=
  ⟨isClosed_flatSlice, flatStructure_isEdgeless_flatSlice,
    flatStructure_isAcausal_flatSlice.isLocallyAcausal, flatStructure_isSpacelikeC1_flatSlice⟩

theorem flatPt_eventually {U : Set (kModel 0 2)} (hU : U ∈ 𝓝 (flatPt 0)) :
    ∃ r > 0, ∀ w : 𝕄, ‖w‖ < r → flatPt w ∈ U := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.1
    (continuous_flatPt.continuousAt.preimage_mem_nhds hU)
  exact ⟨r, hr, fun w hw => hb (by simpa using hw)⟩

/-- **Non-instance: `X_0` is not locally achronal** in the flat structure: every neighbourhood of
`(1, 0)` contains a time-like segment. -/
theorem flatStructure_not_isLocallyAchronal_univ : ¬ flatStructure.IsLocallyAchronal univ := by
  intro h
  obtain ⟨U, hU, hA⟩ := h (flatPt 0) trivial
  obtain ⟨r, hr, hb⟩ := flatPt_eventually hU
  set c : 𝕄 := (r / 2, 0)
  have hc : Causal.Flat.IsFutureTimelike (c - 0) :=
    ⟨by simp [c]; linarith, by simp [c, Causal.Flat.minkQ]; nlinarith⟩
  have hnc : ‖c‖ = r / 2 := by simp [c, Prod.norm_def, abs_of_pos hr]; positivity
  refine hA (flatSeg 0 c) (isCurve_flatSeg hc) (fun s hs => hb _ ?_) ⟨by simpa [flatSeg] using mem_of_mem_nhds hU, trivial⟩
    ⟨hb _ ?_, trivial⟩ ⟨1, ⟨zero_le_one, le_rfl⟩, fun he => ?_⟩
  · refine lt_of_le_of_lt (norm_seg_le hs) ?_
    rw [norm_zero, hnc, max_eq_right (by linarith)]; linarith
  · simp only [one_smul, sub_zero, zero_add, hnc]; linarith
  · have := flatPt_injective he
    simp only [one_smul, sub_zero, zero_add, zero_smul, add_zero] at this
    have h1 := congrArg Prod.fst this
    simp [c] at h1; linarith

/-- **Non-instance: the point `(1, 0)` is closed and achronal but not edgeless** in the flat
structure: in every neighbourhood a vertical segment at a spatial offset runs from `I⁻_U` to `I⁺_U`
of the point and misses it. -/
theorem flatStructure_not_isEdgeless_point :
    IsClosed ({flatPt 0} : Set (kModel 0 2)) ∧ flatStructure.IsAchronal {flatPt 0} ∧
      ¬ flatStructure.IsEdgeless {flatPt 0} := by
  refine ⟨isClosed_singleton, fun γ hγ _ h0 h1 _ => ?_, ?_⟩
  · have := flatTime_lt hγ
    rw [mem_singleton_iff.1 h0, mem_singleton_iff.1 h1] at this
    exact lt_irrefl _ this
  rintro ⟨-, h⟩
  obtain ⟨U, hU, hE⟩ := h _ rfl
  obtain ⟨r, hr, hb⟩ := flatPt_eventually hU
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₁ : ‖e₁‖ = 1 := by simp [e₁]
  set δ := r / 2
  set η := r / 4
  have hδ : 0 < δ := by positivity
  have hη : 0 < η := by positivity
  have hηδ : η < δ := by simp only [δ, η]; linarith
  have hδr : δ < r := by simp only [δ]; linarith
  set a : 𝕄 := (-δ, η • e₁)
  set b : 𝕄 := (δ, η • e₁)
  have hna : ‖a‖ = δ := by
    simp only [a, Prod.norm_def, norm_neg, Real.norm_eq_abs, abs_of_pos hδ, norm_smul, he₁,
      mul_one, abs_of_pos hη]
    exact max_eq_left hηδ.le
  have hnb : ‖b‖ = δ := by
    simp only [b, Prod.norm_def, Real.norm_eq_abs, abs_of_pos hδ, norm_smul, he₁,
      mul_one, abs_of_pos hη]
    exact max_eq_left hηδ.le
  have hinU : ∀ {p q : 𝕄}, ‖p‖ ≤ δ → ‖q‖ ≤ δ → ∀ s ∈ Icc (0 : ℝ) 1, flatSeg p q s ∈ U :=
    fun hp hq s hs => hb _ (lt_of_le_of_lt (norm_seg_le hs) (by
      exact lt_of_le_of_lt (max_le hp hq) hδr))
  have hab : Causal.Flat.IsFutureTimelike (b - a) := by
    refine ⟨by simp [a, b]; linarith, ?_⟩
    simp [a, b, Causal.Flat.minkQ]; nlinarith
  have ha0 : Causal.Flat.IsFutureTimelike (0 - a) := by
    refine ⟨by simp [a]; linarith, ?_⟩
    simp only [a, Causal.Flat.minkQ, zero_sub, Prod.fst_neg, Prod.snd_neg, norm_neg, norm_smul,
      he₁, Real.norm_eq_abs, abs_of_pos hη, mul_one]
    nlinarith
  have h0b : Causal.Flat.IsFutureTimelike (b - 0) := by
    refine ⟨by simp [b]; linarith, ?_⟩
    simp only [b, Causal.Flat.minkQ, sub_zero, norm_smul, he₁, Real.norm_eq_abs, abs_of_pos hη,
      mul_one]
    nlinarith
  have hn0 : ‖(0 : 𝕄)‖ ≤ δ := by rw [norm_zero]; exact hδ.le
  obtain ⟨s, -, hs⟩ := hE (flatSeg a b) ((isCurve_flatSeg hab).mono fun _ _ h => KLt.kle h)
    (hinU hna.le hnb.le)
    ⟨flatSeg a 0, isCurve_flatSeg ha0, hinU hna.le hn0, by simp [flatSeg], by simp [flatSeg]⟩
    ⟨flatSeg 0 b, isCurve_flatSeg h0b, hinU hn0 hnb.le, by simp [flatSeg], by simp [flatSeg]⟩
  have := flatPt_injective (mem_singleton_iff.1 hs)
  have h2 := congrArg Prod.snd this
  simp only [a, b, Prod.snd_add, Prod.smul_snd, Prod.snd_sub, sub_self, smul_zero, add_zero,
    Prod.snd_zero] at h2
  have := congrArg norm h2
  rw [norm_smul, he₁, norm_zero, Real.norm_eq_abs, abs_of_pos hη, mul_one] at this
  linarith

end Flat

end GX
