import GX.BBS.SingularAdS
import GX.BBS.SuspIndependence
import GX.BBS.HSPositiveMass
import GX.BBS.LinkDetermines

/-!
# Singular lines and interactions of a singular κ-spacetime; the translation along a singular line of `e(𝔢(L))`, and the positive-mass remark on its links

Target `T-bbs-singular-lines` (`roadmap/roadmap.toml`; DEC-213 (widened: definitional choices),
DEC-214, DEC-234 (c), DEC-252 (a), (b), (d)). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.966–982 and l.1797–1809. Imports the strict
`GX.BBS.SingularAdS`, `GX.BBS.SuspIndependence`, `GX.BBS.HSPositiveMass`, `GX.BBS.LinkDetermines`.
0 `sorry`, standard axioms only.

* **`bbsdef:singline`** — `colI_v1.tex:969` — marked under DEC-253 (b) (the germ reading, SCOPE (a)),
  DEC-252 (a), (b), (d), DEC-214: `GX.SingularChartStructure.IsSingLinePoint`
  (through `IsSingLinePointVia`), `GX.SingularChartStructure.IsSingularLine`,
  `GX.SingularChartStructure.IsInteraction`, every `κ`, for every singular `(G_κ, X_κ)`-structure.
* **`bbsrem:singular_ads_manifold_cone`** — `colI_v1.tex:1797` — marked under DEC-234 (c), DEC-214:
  `GX.SingularChartStructure.IsSingLinePointVia.simpleClosed_geodesic`.

> Let $M$ be a singular AdS spacetime. A singular line in $M$ is a connected subset of the
> singular set comprising points $x$ such that every neighborhood of $x$ is AdS-isomorphic to the
> suspension $e(\Sigma_x)$ where $\Sigma_x$ is a singular HS-surface ${\mathfrak e}(L_x)$ where
> $L_x$ is a $(\Gamma_p, \ell(p))$-circle. An interaction (or collision) in $M$ is a point $x$ in
> the singular set which is not on a singular line. (l.969–973)
>
> The suspension ${\mathfrak e}(L)$ contains precisely two opposite points $\bar{p}$ and
> $-\bar{p}$. Each of them defines a ray in $U$, and every point $x'$ in these rays are singular
> points, whose links are also described by the same singular HS-sphere ${\mathfrak e}(L)$.
> (l.979–982)
>
> Let $M$ be a singular AdS manifold, $c$ be a cone singularity along a time-like curve, with
> positive mass (angle less than $2\pi$). Let $x\in c$ and let $L_x$ be the link of $M$ at $x$,
> and let $\gamma$ be a simple closed space-like geodesic in the de Sitter part of $L_x$. Then the
> length of $\gamma$ is less than $2\pi$. (l.1798–1801)

## Main declarations

* **Translations of `X_κ` along a geodesic through `p₀`** (§ 1, every `κ`, every `d`, every
  direction `P`, time-like, space-like or light-like): `GX.kTrLin κ P μ`,
  `(x₀, w) ↦ (x₀ + (2κμ/D)(⟨P,w⟩ − Q(P)μx₀), w − (2μ/D)(x₀ + κμ⟨P,w⟩) P)`, `D = 1 + κQ(P)μ²`;
  inverse `R_{−μ}` (`kTrLin_neg_apply`), `F_κ`-preserving (`kForm_kTrLin`), `det = 1` by
  Sylvester's identity (`GX.det_id_add_comp`, `det_kTrLin`), time-orientation preserving along the
  path `R_{lμ}` (`GX.isKFuture_of_path`, an intermediate value argument), so **`R_μ ∈ G_κ`**
  (`GX.kTrEquiv_mem_kGroup`, `GX.kTrGroup`); it **commutes with `Γ_P`** (`GX.kTrLin_kLin`) and
  `R_{μ_s}` sends `Ξ_κ(sP)` to `p₀` (`GX.kTrMu`, `GX.kTrLin_kStraight`).
* **Page coordinates** (§ 2): a point `[[σ, t], r]` of `susp(BiSusp L)` is the point
  `(r cos t, r sin t)` of the page `σ` (`GX.pageLift`, `GX.pagePt`, `pagePt_mk`, `pageLift_pagePt`,
  `exists_eq_pagePt`); singular iff on the binding (`pagePt_mem_sing_iff`); `π : Σ × ℝ₊ → susp(Σ)`
  is a quotient map for `Σ` compact (`GX.Susp.isQuotientMap_mk_of_compactSpace`).
* **The translation of `e(𝔢(L))` along its singular line** (§§ 3–4): `GX.GammaLinkCircle.DevData.trPH`
  (`[σ, (α, β)] ↦ [σ, Ξ_κ⁻¹ R_μ Ξ_κ(αP + βW(σ))]`, through the invariants `⟨p, W⟩, Q(W)` of the lifts,
  `DevData.liftBQ`), a local homeomorphism which **is an isomorphism of `e(𝔢(L))`**
  (`DevData.isIso_trPH`: in two cone charts it reads `diag(1, g) ∘ R_μ`, `g ∈ Γ_p`); the
  **translation lemma** `DevData.centrePH_spec`: at every point `singLine L s` of the line it is
  defined and sends the point to the vertex.
* **Isomorphisms compose** (§ 5): `GX.SingularChartStructure.IsIso.trans`.
* **`bbsdef:singline`** (§ 6): `IsSingLinePointVia A x Δ` (a germ at `x` sent to the vertex of
  `e(𝔢(L))`), `IsSingLinePoint`, `IsSingularLine`, `IsInteraction`; the open-subset variant
  `IsSingLinePointOpen` and **its equivalence with the centred one** (`isSingLinePoint_iff_open`,
  by the translation lemma); `isInteraction_iff` (an interaction is a singular point which is not a
  singular-line point), `isSingLinePoint_or_isInteraction` (the two types, l.966).
* **l.979–982** (§ 9): near a singular-line point every singular point is a singular-line point
  with the same link (`IsSingLinePointVia.eventually`, from `IsIso.isSingLinePointVia`); the
  interactions form a closed set (`isClosed_setOf_isInteraction`).
* **Instances** (§§ 7–8): in `e(𝔢(L))`, every `L`, `Δ`, `κ`, every point of the line is a
  singular-line point with link `𝔢(L)` (`DevData.isSingLinePointVia_singLine`), the line is a singular
  line (`isSingularLine_range`), no interaction (`not_isInteraction`); **(1)** a Misner `L`
  (`GX.exists_misner_singularLine`); **(2)** at `κ = −1`, the elliptic `L` of cone angle `π`
  (`GX.exists_elliptic_pi`, `GX.exists_singularAdS_elliptic_remark`): the remark's conclusion at
  every point of the line; at cone angle `3π` the de Sitter part of the link has a simple closed
  geodesic of length `3π` (`GX.exists_singularAdS_elliptic_geodesic_three_pi`), so the positive
  mass hypothesis is used.

## Hypothesis checklist

| BBS | here |
|---|---|
| « Let `M` be a singular AdS spacetime » (l.970) | ⚠ weakened: any singular `(G_κ, X_κ)`-structure, every `κ` (DEC-214); AdS at `κ = −1` |
| « every neighborhood of `x` is AdS-isomorphic to `e(Σ_x)` » (l.971–972) | ⚠ reading (SCOPE (a), DEC-253 (b)): a germ at `x` sent to the vertex; equivalent at every point, in every `M`, to the open-subset form (`isSingLinePoint_iff_open`) |
| « `Σ_x` … `𝔢(L_x)` », `e` of it (l.972) | ✓ `e(𝔢(L))` of record DEC-252 (b): `Δ.liftedSusp.kSuspStructure κ`, every `Δ` (existential) |
| « a connected subset of the singular set comprising points … » (l.970–971) | ✓ `IsConnected ℓ`, `ℓ ⊆ 𝓛`, every point a singular-line point |
| « an interaction … not on a singular line » (l.972–973) | ✓ `IsInteraction`; equivalently not a singular-line point (`isInteraction_iff`) |
| l.979–982, the rays and their links | ✓ `centrePH_spec`, `IsSingLinePointVia.eventually` |
| « `M` a singular AdS manifold, `c` a cone singularity along a time-like curve, positive mass (angle `< 2π`), `x ∈ c`, `L_x` the link » (l.1798–1800) | ⚠ reading DEC-234 (c): `x` a singular-line point with link `𝔢(L)`, `L` elliptic (`Q(p) < 0`) of cone angle `θ < 2π`; ⚠ weakened: `M` any singular κ-structure |
| « `γ` simple closed space-like geodesic of the de Sitter part of `L_x` … length `< 2π` » (l.1800–1801) | ✓ `IsSimpleClosedSpacelikeGeodesic` (OQ-153 (a), (b), DEC-234 (a), (b)); length `= θ < 2π`, and one exists |

## SCOPE (disclosed)

* **(a) The germ reading.** « Every neighborhood of `x` is AdS-isomorphic to `e(Σ_x)` » cannot be
  read literally (a neighbourhood smaller than `e(Σ_x)` is not isomorphic to it, at every `κ`,
  `κ = 0` included: a bounded neighbourhood is not the whole cone); by DEC-253 (b) it is read as a
  germ at `x` sent to the vertex `p̄` (the centred reading l.976–981 use: « a neighborhood `U` of `x`
  is isomorphic to the suspension `e(Σ_x)` »), the isomorphism onto an open neighbourhood of `p̄`.
  The open-subset form of DEC-252 (a) (`x` anywhere) is defined beside it and is equivalent
  (`isSingLinePoint_iff_open`): an isomorphism sends a singular point into the singular line of
  `e(𝔢(L))`, and the translation lemma centres it.
* **(b) The translation.** `R_μ` is uniform in `κ` and in the type of `P` (no case split): it is
  the Cayley-type element `id + U ∘ F` of rank-two perturbation, with `R_μ(Ξ_κ(sP)) = p₀` for
  `μ = μ_s`; the paper's « translation along the ray » is [r] in the planner's mechanism and is
  proved here. On a page the translation is `Ξ_κ⁻¹ R_μ Ξ_κ`, read with a clamped inverse
  (`GX.clampK`) so that the page maps are continuous everywhere; the clamp is inactive on the source
  (`trTau`).
* **(c) Not here** (split off as `T-bbs-singular-lines-type`): that the link at a singular-line
  point is well defined (two links `𝔢(L)`, `𝔢(L′)` of one point are isomorphic; the remark is
  stated for every link of `x` with the hypotheses), the type of a line and its constancy
  (l.983–985), the rays at an interaction (l.988–991), that the interactions are discrete
  (l.993; their closedness is proved). A positive instance of an interaction is the marked vertex
  of `e(HS²)` with `𝓛 = {p̄}` (`GX.isInteraction_hs2_vertex`); the paper's interactions are not built.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Translations along a geodesic through `p₀` -/

section Transl

variable {d : ℕ}

open Causal.Flat in
/-- `minkB P` as a linear form. -/
def minkBL (P : Causal.Minkowski d) : Causal.Minkowski d →ₗ[ℝ] ℝ where
  toFun w := minkB P w
  map_add' u v := minkB_add_right P u v
  map_smul' c v := by simp [minkB_smul_right]

/-- The denominator `D(μ) = 1 + κ Q(P) μ²`. -/
def kTrD (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : ℝ := 1 + κ * Causal.Flat.minkQ P * μ ^ 2

theorem kTrD_neg (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : kTrD κ P (-μ) = kTrD κ P μ := by
  simp [kTrD]

/-- The first coefficient of the translation. -/
def kTrC1 (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : KAmb d →ₗ[ℝ] ℝ :=
  (2 * κ * μ / kTrD κ P μ) • ((minkBL P).comp (LinearMap.snd ℝ ℝ _) -
    (Causal.Flat.minkQ P * μ) • LinearMap.fst ℝ ℝ _)

/-- The second coefficient of the translation. -/
def kTrC2 (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : KAmb d →ₗ[ℝ] ℝ :=
  (-(2 * μ / kTrD κ P μ)) • (LinearMap.fst ℝ ℝ _ + (κ * μ) • (minkBL P).comp (LinearMap.snd ℝ ℝ _))

/-- The rank-two part `x ↦ (c₁(x), c₂(x) P)`. -/
def kTrU (P : Causal.Minkowski d) : (Fin 2 → ℝ) →ₗ[ℝ] KAmb d :=
  (LinearMap.proj 0).prod ((LinearMap.proj 1).smulRight P)

/-- The coefficient map `x ↦ (c₁(x), c₂(x))`. -/
def kTrF (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : KAmb d →ₗ[ℝ] (Fin 2 → ℝ) :=
  LinearMap.pi ![kTrC1 κ P μ, kTrC2 κ P μ]

/-- **The translation** `R_μ` along the geodesic of `X_κ` through `p₀ = (1, 0)` in the direction
`P`: `R_μ = id + U ∘ F`, i.e. `(x₀, w) ↦ (x₀ + c₁, w + c₂ P)` with
`c₁ = (2κμ/D)(⟨P, w⟩ − Q(P) μ x₀)` and `c₂ = −(2μ/D)(x₀ + κμ⟨P, w⟩)`, `D = 1 + κQ(P)μ²`. -/
def kTrLin (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) : KAmb d →ₗ[ℝ] KAmb d :=
  LinearMap.id + (kTrU P).comp (kTrF κ P μ)

theorem kTrLin_apply (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) (x : KAmb d) :
    kTrLin κ P μ x = (x.1 + (2 * κ * μ / kTrD κ P μ) *
        (Causal.Flat.minkB P x.2 - Causal.Flat.minkQ P * μ * x.1),
      x.2 + (-(2 * μ / kTrD κ P μ) * (x.1 + κ * μ * Causal.Flat.minkB P x.2)) • P) := by
  refine Prod.ext ?_ ?_
  · simp [kTrLin, kTrU, kTrF, kTrC1, kTrC2, minkBL]
  · simp [kTrLin, kTrU, kTrF, kTrC1, kTrC2, minkBL]
    module

open Causal.Flat in
theorem minkQ_add_smul' (v P : Causal.Minkowski d) (c : ℝ) :
    Causal.Flat.minkQ (v + c • P) = Causal.Flat.minkQ v + 2 * c * Causal.Flat.minkB P v + c ^ 2 * Causal.Flat.minkQ P := by
  rw [minkQ_eq_minkB, minkQ_eq_minkB v, minkQ_eq_minkB P, minkB_add_left, minkB_add_right,
    minkB_add_right, minkB_smul_left, minkB_smul_right, minkB_smul_left, minkB_smul_right,
    minkB_comm v P]
  ring

open Causal.Flat in
theorem minkB_add_smul_self (P w : Causal.Minkowski d) (c : ℝ) :
    Causal.Flat.minkB P (w + c • P) = Causal.Flat.minkB P w + c * Causal.Flat.minkQ P := by
  rw [minkB_add_right, minkB_smul_right, ← minkQ_eq_minkB]

open Causal.Flat in
/-- `R_{−μ} ∘ R_μ = id`. -/
theorem kTrLin_neg_apply {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : kTrD κ P μ ≠ 0)
    (x : KAmb d) : kTrLin κ P (-μ) (kTrLin κ P μ x) = x := by
  obtain ⟨x0, w⟩ := x
  simp only [kTrLin_apply, minkB_add_smul_self, kTrD_neg]
  set D := kTrD κ P μ with hDdef
  set B := Causal.Flat.minkB P w
  set Q := Causal.Flat.minkQ P
  have hD' : D = 1 + κ * Q * μ ^ 2 := rfl
  refine Prod.ext ?_ ?_
  · show x0 + 2 * κ * μ / D * (B - Q * μ * x0) +
        2 * κ * -μ / D * (B + -(2 * μ / D) * (x0 + κ * μ * B) * Q -
          Q * -μ * (x0 + 2 * κ * μ / D * (B - Q * μ * x0))) = x0
    field_simp
    rw [hD']
    ring
  · show w + (-(2 * μ / D) * (x0 + κ * μ * B)) • P +
        (-(2 * -μ / D) * (x0 + 2 * κ * μ / D * (B - Q * μ * x0) +
          κ * -μ * (B + -(2 * μ / D) * (x0 + κ * μ * B) * Q))) • P = w
    rw [add_assoc, ← add_smul]
    convert add_zero w using 2
    convert zero_smul ℝ P using 2
    field_simp
    rw [hD']
    ring

open Causal.Flat in
/-- **`R_μ` preserves `F_κ`.** -/
theorem kForm_kTrLin {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : kTrD κ P μ ≠ 0)
    (x : KAmb d) : kForm κ (kTrLin κ P μ x) = kForm κ x := by
  obtain ⟨x0, w⟩ := x
  simp only [kTrLin_apply, kForm, minkQ_add_smul']
  set D := kTrD κ P μ
  set B := Causal.Flat.minkB P w
  set Q := Causal.Flat.minkQ P
  have hD' : D = 1 + κ * Q * μ ^ 2 := rfl
  field_simp
  rw [hD']
  ring

/-- `R_μ` as a linear equivalence (`D ≠ 0`), inverse `R_{−μ}`. -/
def kTrEquiv (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) (hD : kTrD κ P μ ≠ 0) :
    KAmb d ≃ₗ[ℝ] KAmb d :=
  LinearEquiv.ofLinear (kTrLin κ P μ) (kTrLin κ P (-μ))
    (LinearMap.ext fun x => by
      have hD' : kTrD κ P (-μ) ≠ 0 := by rwa [kTrD_neg]
      have := kTrLin_neg_apply hD' x
      rw [neg_neg] at this
      exact this)
    (LinearMap.ext fun x => kTrLin_neg_apply hD x)

@[simp] theorem kTrEquiv_apply (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) (hD : kTrD κ P μ ≠ 0)
    (x : KAmb d) : kTrEquiv κ P μ hD x = kTrLin κ P μ x := rfl

/-- **Sylvester's determinant identity** for linear maps: `det (1 + U F) = det (1 + F U)`. -/
theorem det_id_add_comp {M N : Type*} [AddCommGroup M] [Module ℝ M] [Module.Free ℝ M]
    [Module.Finite ℝ M] [AddCommGroup N] [Module ℝ N] [Module.Free ℝ N] [Module.Finite ℝ N]
    (U : N →ₗ[ℝ] M) (F : M →ₗ[ℝ] N) :
    LinearMap.det (LinearMap.id + U ∘ₗ F) = LinearMap.det (LinearMap.id + F ∘ₗ U) := by
  classical
  let bM := Module.finBasis ℝ M
  let bN := Module.finBasis ℝ N
  rw [← LinearMap.det_toMatrix bM, ← LinearMap.det_toMatrix bN, map_add, map_add,
    LinearMap.toMatrix_id, LinearMap.toMatrix_id, LinearMap.toMatrix_comp bM bN bM,
    LinearMap.toMatrix_comp bN bM bN, Matrix.det_one_add_mul_comm]

/-- **`det R_μ = 1`.** -/
theorem det_kTrLin {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : kTrD κ P μ ≠ 0) :
    LinearMap.det (kTrLin κ P μ) = 1 := by
  rw [kTrLin, det_id_add_comp, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply]
  simp [kTrU, kTrF, kTrC1, kTrC2, minkBL, ← Causal.Flat.minkQ_eq_minkB]
  have hD' : kTrD κ P μ = 1 + κ * Causal.Flat.minkQ P * μ ^ 2 := rfl
  field_simp
  rw [hD']
  ring

/-- `kTime` is continuous in the point and the vector. -/
theorem continuous_kTime (κ : ℝ) :
    Continuous fun x : KAmb d × KAmb d => kTime κ x.1 x.2 := by
  unfold kTime
  split_ifs
  · fun_prop
  · fun_prop

/-- **Time orientation along a path**: a continuous path of linear maps from the identity, each
preserving `F_κ` and the metric of `X_κ` and injective, preserves the time orientation at its end
(a causal vector never has `kTime = 0`: `GX.eq_zero_of_kTime_eq_zero`, then the intermediate
value theorem). -/
theorem isKFuture_of_path {κ : ℝ} (γ : ℝ → KAmb d →ₗ[ℝ] KAmb d)
    (hF : ∀ l ∈ Icc (0 : ℝ) 1, ∀ x, kForm κ (γ l x) = kForm κ x)
    (hM : ∀ l ∈ Icc (0 : ℝ) 1, ∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 →
      kMetric κ (γ l v) = kMetric κ v)
    (hI : ∀ l ∈ Icc (0 : ℝ) 1, Function.Injective (γ l))
    (hc : ∀ x, ContinuousOn (fun l => γ l x) (Icc 0 1)) (h0 : ∀ x, γ 0 x = x)
    {p : KAmb d} (hp : p ∈ kModel κ d) {v : KAmb d} (hv : kPolar κ p v = 0)
    (hf : IsKFuture κ p v) : IsKFuture κ (γ 1 p) (γ 1 v) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨by rw [hM 1 h1 p hp v hv]; exact hf.1, ?_⟩
  by_contra hneg
  rw [not_le] at hneg
  by_cases hv0 : v = 0
  · rw [hv0, map_zero, kTime_zero] at hneg
    exact lt_irrefl _ hneg
  have hpos : 0 < kTime κ p v := lt_of_le_of_ne hf.2 fun h =>
    hv0 (eq_zero_of_kTime_eq_zero hp hv hf.1 h.symm)
  have hfc : ContinuousOn (fun l => kTime κ (γ l p) (γ l v)) (Icc 0 1) :=
    (continuous_kTime κ).comp_continuousOn ((hc p).prodMk (hc v))
  have hmem : (0 : ℝ) ∈ Icc (kTime κ (γ 1 p) (γ 1 v)) (kTime κ (γ 0 p) (γ 0 v)) := by
    rw [h0, h0]
    exact ⟨hneg.le, hpos.le⟩
  obtain ⟨l, hl, hfl⟩ := intermediate_value_Icc' zero_le_one hfc hmem
  have hq : γ l p ∈ kModel κ d := by
    show kForm κ (γ l p) = 1
    rw [hF l hl]
    exact hp
  have hpol : kPolar κ (γ l p) (γ l v) = 0 := by
    rw [kPolar_map (hF l hl)]
    exact hv
  have hmet : kMetric κ (γ l v) ≤ 0 := by
    rw [hM l hl p hp v hv]
    exact hf.1
  have h := eq_zero_of_kTime_eq_zero hq hpol hmet hfl
  exact hv0 (hI l hl (by rw [h, map_zero]))

theorem kTrD_pos_of_mem {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : 0 < kTrD κ P μ)
    {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) : 0 < kTrD κ P (l * μ) := by
  unfold kTrD at hD ⊢
  set c := κ * Causal.Flat.minkQ P
  have hl2 : l ^ 2 ≤ 1 := by nlinarith [hl.1, hl.2]
  rcases le_or_gt 0 c with hc | hc
  · have : 0 ≤ c * (l * μ) ^ 2 := mul_nonneg hc (sq_nonneg _)
    linarith
  · have : c * μ ^ 2 ≤ c * (l * μ) ^ 2 := by
      rw [mul_pow]
      have : (l ^ 2) * μ ^ 2 ≤ μ ^ 2 := by nlinarith [sq_nonneg μ]
      nlinarith
    linarith

theorem continuousOn_kTrLin {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : 0 < kTrD κ P μ)
    (x : KAmb d) : ContinuousOn (fun l => kTrLin κ P (l * μ) x) (Icc 0 1) := by
  have hne : ∀ l ∈ Icc (0 : ℝ) 1, kTrD κ P (l * μ) ≠ 0 := fun l hl => (kTrD_pos_of_mem hD hl).ne'
  have hDc : Continuous fun l : ℝ => kTrD κ P (l * μ) := by unfold kTrD; fun_prop
  have hne' : ∀ l ∈ Icc (0 : ℝ) 1, 1 + κ * Causal.Flat.minkQ P * (l * μ) ^ 2 ≠ 0 := hne
  simp only [kTrLin_apply, kTrD]
  refine ContinuousOn.prodMk ?_ ?_ <;> fun_prop (disch := exact hne')

/-- **`R_μ ∈ G_κ`** (`D(μ) > 0`): it preserves `F_κ`, the metric, the determinant and the time
orientation (the latter along the path `R_{lμ}`, `l ∈ [0, 1]`). -/
theorem kTrEquiv_mem_kGroup {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ} (hD : 0 < kTrD κ P μ) :
    kTrEquiv κ P μ hD.ne' ∈ kGroup κ d := by
  have hmet : ∀ μ' : ℝ, kTrD κ P μ' ≠ 0 → ∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 →
      kMetric κ (kTrLin κ P μ' v) = kMetric κ v := by
    intro μ' hD' p hp v hv
    rcases eq_or_ne κ 0 with rfl | hκ
    · have hp' : p.1 ^ 2 = 1 := by
        have := hp; simp only [kModel, kForm, mem_setOf_eq, zero_mul, add_zero] at this
        exact this
      have hv0 : v.1 = 0 := by
        have hv' : p.1 * v.1 = 0 := by simpa [kPolar] using hv
        rcases mul_eq_zero.1 hv' with h | h
        · rw [h] at hp'; norm_num at hp'
        · exact h
      have : kTrLin 0 P μ' v = v := by
        rw [kTrLin_apply, hv0]
        simp only [mul_zero, zero_mul, zero_div, add_zero, zero_smul]
        exact Prod.ext hv0.symm rfl
      rw [this]
    · have e : ∀ w : KAmb d, kMetric κ w = kForm κ w / κ := fun w =>
        eq_div_of_mul_eq hκ (by rw [mul_comm]; exact kappa_mul_kMetric hκ w)
      rw [e, e, kForm_kTrLin hD']
  refine ⟨fun x => kForm_kTrLin hD.ne' x, hmet μ hD.ne', ?_, fun p hp v hv hf => ?_⟩
  · exact det_kTrLin hD.ne'
  · have h := isKFuture_of_path (fun l => kTrLin κ P (l * μ))
      (fun l hl x => kForm_kTrLin (kTrD_pos_of_mem hD hl).ne' x)
      (fun l hl => hmet _ (kTrD_pos_of_mem hD hl).ne')
      (fun l hl => by
        intro x y hxy
        have h1 := kTrLin_neg_apply (kTrD_pos_of_mem hD hl).ne' x
        have h2 := kTrLin_neg_apply (kTrD_pos_of_mem hD hl).ne' y
        rw [← h1, ← h2]
        exact congrArg _ hxy)
      (continuousOn_kTrLin hD) (fun x => by simp [kTrLin_apply]) hp hv hf
    simp only [one_mul] at h
    exact h

/-- **The translation `R_μ` as an element of `G_κ`.** -/
def kTrGroup (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ) (hD : 0 < kTrD κ P μ) : kGroup κ d :=
  ⟨kTrEquiv κ P μ hD.ne', kTrEquiv_mem_kGroup hD⟩

@[simp] theorem coe_kTrGroup_apply (κ : ℝ) (P : Causal.Minkowski d) (μ : ℝ)
    (hD : 0 < kTrD κ P μ) (x : KAmb d) :
    ((kTrGroup κ P μ hD : KAmb d ≃ₗ[ℝ] KAmb d) x) = kTrLin κ P μ x := rfl

/-- **`R_μ` commutes with the stabiliser `Γ_P`** of `P` in `SO₀(1,d)`. -/
theorem kTrLin_kLin {κ : ℝ} {P : Causal.Minkowski d} {μ : ℝ}
    {A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d} (hA : A ∈ Causal.Flat.lorentz d)
    (hAP : A P = P) (x : KAmb d) : kTrLin κ P μ (kLin A x) = kLin A (kTrLin κ P μ x) := by
  have hB : Causal.Flat.minkB P (A x.2) = Causal.Flat.minkB P x.2 := by
    conv_lhs => rw [← hAP]
    exact Causal.Flat.lorentz.minkB_apply hA P x.2
  simp only [kTrLin_apply, kLin_apply, hB, map_add, map_smul, hAP]

/-- **`R_{μ_s}` sends `Ξ_κ(sP)` to `p₀`**, `μ_s = M(y) s / (1 + X(y))`, `y = κQ(sP)`. -/
def kTrMu (κ : ℝ) (P : Causal.Minkowski d) (s : ℝ) : ℝ :=
  kStrM (κ * Causal.Flat.minkQ (s • P)) * s / (1 + kStrX (κ * Causal.Flat.minkQ (s • P)))

theorem kTrD_kTrMu (κ : ℝ) (P : Causal.Minkowski d) (s : ℝ) :
    kTrD κ P (kTrMu κ P s) = 2 / (1 + kStrX (κ * Causal.Flat.minkQ (s • P))) := by
  have hXM := kStrX_sq_add (κ * Causal.Flat.minkQ (s • P))
  have hX := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  rw [Causal.Flat.minkQ_smul] at hXM hX ⊢
  unfold kTrD kTrMu
  rw [Causal.Flat.minkQ_smul]
  set X := kStrX (κ * (s ^ 2 * Causal.Flat.minkQ P))
  set M := kStrM (κ * (s ^ 2 * Causal.Flat.minkQ P))
  have h1 : 1 + X ≠ 0 := by linarith
  field_simp
  linear_combination hXM

theorem kTrD_kTrMu_pos (κ : ℝ) (P : Causal.Minkowski d) (s : ℝ) :
    0 < kTrD κ P (kTrMu κ P s) := by
  rw [kTrD_kTrMu]
  have := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  exact div_pos two_pos (by linarith)

theorem kTrLin_kStraight (κ : ℝ) (P : Causal.Minkowski d) (s : ℝ) :
    kTrLin κ P (kTrMu κ P s) (kStraight κ (s • P)) = kBase d := by
  have hD := kTrD_kTrMu κ P s
  have hXM := kStrX_sq_add (κ * Causal.Flat.minkQ (s • P))
  have hX := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  rw [Causal.Flat.minkQ_smul] at hXM hX hD
  unfold kTrMu at hD ⊢
  rw [kTrLin_apply, hD]
  simp only [kStraight, Causal.Flat.minkQ_smul, smul_smul, Causal.Flat.minkB_smul_right,
    ← Causal.Flat.minkQ_eq_minkB, kBase]
  set X := kStrX (κ * (s ^ 2 * Causal.Flat.minkQ P))
  set M := kStrM (κ * (s ^ 2 * Causal.Flat.minkQ P))
  set Q := Causal.Flat.minkQ P
  have h1 : 1 + X ≠ 0 := by linarith
  refine Prod.ext ?_ ?_
  · show X + 2 * κ * (M * s / (1 + X)) / (2 / (1 + X)) *
        (M * s * Q - Q * (M * s / (1 + X)) * X) = 1
    field_simp
    linear_combination hXM
  · show (M * s) • P + (-(2 * (M * s / (1 + X)) / (2 / (1 + X))) *
        (X + κ * (M * s / (1 + X)) * (M * s * Q))) • P = 0
    rw [← add_smul]
    convert zero_smul ℝ P using 2
    field_simp
    linear_combination (-(M * s)) * hXM

end Transl

/-! ## 2. Page coordinates on `susp(BiSusp L)` -/

section Page

/-- **For `Σ` compact, `π : Σ × ℝ₊ → susp(Σ)` is a quotient map** (`GX.Susp.eq_quotTop_of_compactSpace`). -/
theorem Susp.isQuotientMap_mk_of_compactSpace {S : Type*} [TopologicalSpace S] [CompactSpace S] :
    Topology.IsQuotientMap (Susp.mk : S × ℝ≥0 → Susp S) :=
  ⟨⟨Susp.eq_quotTop_of_compactSpace⟩, Susp.mk_surjective⟩

variable {L : Type*} [TopologicalSpace L]

/-- **A function of the page coordinates**: a point `[[σ, t], r]` of `susp(BiSusp L)` lies on the
page `σ` at the point `(r cos t, r sin t)` of the closed upper half-plane; a function
`F σ a b` which does not depend on the page on the binding `b = 0` descends. -/
def pageLift {Z : Type*} (F : L → ℝ → ℝ → Z) (hF : ∀ σ σ' a, F σ a 0 = F σ' a 0) :
    Susp (BiSusp L) → Z :=
  Quotient.lift (fun q : BiSusp L × ℝ≥0 => BiSusp.lift
      (fun σ t => F σ ((q.2 : ℝ) * Real.cos t) ((q.2 : ℝ) * Real.sin t))
      (fun σ σ' => by simp only [Real.cos_zero, Real.sin_zero, mul_zero]; exact hF σ σ' _)
      (fun σ σ' => by simp only [Real.cos_pi, Real.sin_pi, mul_zero]; exact hF σ σ' _) q.1)
    (by
      intro x y h
      rcases (h : x = y ∨ (x.2 = 0 ∧ y.2 = 0)) with rfl | ⟨h1, h2⟩
      · rfl
      · obtain ⟨σ, t, hx⟩ := BiSusp.mk_surjective x.1
        obtain ⟨σ', t', hy⟩ := BiSusp.mk_surjective y.1
        show BiSusp.lift _ _ _ x.1 = BiSusp.lift _ _ _ y.1
        rw [← hx, ← hy, BiSusp.lift_mk, BiSusp.lift_mk, h1, h2]
        simp only [NNReal.coe_zero, zero_mul]
        exact hF σ σ' 0)

@[simp] theorem pageLift_mk {Z : Type*} (F : L → ℝ → ℝ → Z) (hF : ∀ σ σ' a, F σ a 0 = F σ' a 0)
    (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    pageLift F hF (Susp.mk (BiSusp.mk σ t, r)) = F σ ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t) :=
  rfl

theorem continuous_pageLift [CompactSpace L] {Z : Type*} [TopologicalSpace Z]
    {F : L → ℝ → ℝ → Z} {hF : ∀ σ σ' a, F σ a 0 = F σ' a 0}
    (hc : Continuous fun x : L × ℝ × ℝ => F x.1 x.2.1 x.2.2) : Continuous (pageLift F hF) := by
  rw [Susp.isQuotientMap_mk_of_compactSpace.continuous_iff]
  refine (isQuotientMap_quotient_mk' (s := biSuspSetoid L)).continuous_lift_prod_left ?_
  show Continuous fun q : (L × Icc (0 : ℝ) Real.pi) × ℝ≥0 =>
    F q.1.1 ((q.2 : ℝ) * Real.cos q.1.2) ((q.2 : ℝ) * Real.sin q.1.2)
  have hr : Continuous fun q : (L × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (q.2 : ℝ) :=
    NNReal.continuous_coe.comp continuous_snd
  have ht : Continuous fun q : (L × Icc (0 : ℝ) Real.pi) × ℝ≥0 => (q.1.2 : ℝ) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  exact hc.comp ((continuous_fst.comp continuous_fst).prodMk
    ((hr.mul (Real.continuous_cos.comp ht)).prodMk (hr.mul (Real.continuous_sin.comp ht))))

/-- **The point of the page `σ` at `(a, b)`**, `b ≥ 0`: `[[σ, θ], ρ]` with `(ρ, θ)` the polar
coordinates of `(a, b)` (`GX.upAngle`). -/
def pagePt (σ : L) (a b : ℝ) : Susp (BiSusp L) :=
  Susp.mk (BiSusp.mk σ ⟨upAngle a b, upAngle_mem a b⟩, Real.toNNReal √(a ^ 2 + b ^ 2))

theorem pageLift_pagePt {Z : Type*} (F : L → ℝ → ℝ → Z) (hF : ∀ σ σ' a, F σ a 0 = F σ' a 0)
    (σ : L) {a b : ℝ} (hb : 0 ≤ b) : pageLift F hF (pagePt σ a b) = F σ a b := by
  unfold pagePt
  rw [pageLift_mk, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb' : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    subst ha hb'
    simp
  · show F σ (√(a ^ 2 + b ^ 2) * Real.cos (upAngle a b)) (√(a ^ 2 + b ^ 2) * Real.sin (upAngle a b))
      = F σ a b
    have hr : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    rw [cos_upAngle h, sin_upAngle h hb, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]

omit [TopologicalSpace L] in
theorem pagePt_mk (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    pagePt σ ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t) = Susp.mk (BiSusp.mk σ t, r) := by
  unfold pagePt
  have h1 : ((r : ℝ) * Real.cos t) ^ 2 + ((r : ℝ) * Real.sin t) ^ 2 = (r : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [h1, Real.sqrt_sq (NNReal.coe_nonneg r), Real.toNNReal_coe]
  rcases eq_zero_or_pos r with hr | hr
  · subst hr
    exact Susp.mk_zero_eq _ _
  · congr 3
    exact Subtype.ext (upAngle_smul_cos_sin (NNReal.coe_pos.2 hr) t.2)

theorem exists_eq_pagePt (z : Susp (BiSusp L)) : ∃ σ a b, 0 ≤ b ∧ z = pagePt σ a b := by
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  exact ⟨σ, _, _, mul_nonneg r.2 (Real.sin_nonneg_of_nonneg_of_le_pi t.2.1 t.2.2),
    (pagePt_mk σ t r).symm⟩

theorem upAngle_zero_right {a : ℝ} (ha : a ≠ 0) : upAngle a 0 = 0 ∨ upAngle a 0 = Real.pi := by
  unfold upAngle
  rw [show a ^ 2 + (0 : ℝ) ^ 2 = a ^ 2 by ring, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne ha with h | h
  · right
    rw [abs_of_neg h, div_neg, div_self ha, Real.arccos_neg_one]
  · left
    rw [abs_of_pos h, div_self ha, Real.arccos_one]

/-- On the binding `b = 0` the page does not matter. -/
theorem pagePt_zero_right (σ σ' : L) (a : ℝ) : pagePt σ a 0 = pagePt σ' a 0 := by
  unfold pagePt
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
      Real.sqrt_zero, Real.toNNReal_zero]
    exact Susp.mk_zero_eq _ _
  · congr 2
    rw [BiSusp.mk_eq_mk]
    rcases upAngle_zero_right ha with h | h
    · exact Or.inr (Or.inl ⟨h, h⟩)
    · exact Or.inr (Or.inr ⟨h, h⟩)

theorem continuous_pagePt : Continuous fun x : L × ℝ × ℝ => pagePt x.1 x.2.1 x.2.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨σ, a, b⟩ => ?_
  have hg : Continuous fun y : L × ℝ × ℝ => Real.toNNReal √(y.2.1 ^ 2 + y.2.2 ^ 2) := by fun_prop
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · have hO : pagePt σ a b ∈ (Susp.O : Set (Susp (BiSusp L))) := by
      show Real.toNNReal √(a ^ 2 + b ^ 2) = 0
      rw [← h, Real.sqrt_zero, Real.toNNReal_zero]
    refine (Susp.hasBasis_nhds_O hO).tendsto_right_iff.2 fun ε hε => ?_
    have h0 : Real.toNNReal √((σ, a, b).2.1 ^ 2 + (σ, a, b).2.2 ^ 2) < ε := by
      show Real.toNNReal √(a ^ 2 + b ^ 2) < ε
      rw [← h, Real.sqrt_zero, Real.toNNReal_zero]
      exact hε
    exact hg.continuousAt.eventually (gt_mem_nhds h0)
  · have hne : √(a ^ 2 + b ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    have hθ : ContinuousAt (fun y : L × ℝ × ℝ => upAngle y.2.1 y.2.2) (σ, a, b) := by
      unfold upAngle
      exact Real.continuous_arccos.continuousAt.comp
        ((continuous_fst.comp continuous_snd).continuousAt.div (by fun_prop) hne)
    have hθ' : ContinuousAt (fun y : L × ℝ × ℝ =>
        (⟨upAngle y.2.1 y.2.2, upAngle_mem _ _⟩ : Icc (0 : ℝ) Real.pi)) (σ, a, b) :=
      hθ.codRestrict fun y => upAngle_mem _ _
    exact Susp.continuous_mk.continuousAt.comp
      ((BiSusp.continuous_mk'.continuousAt.comp (continuousAt_fst.prodMk hθ')).prodMk
        hg.continuousAt)

omit [TopologicalSpace L] in
/-- The point is singular (on the vertex or the rays over the apices) iff `b = 0`. -/
theorem pagePt_mem_sing_iff (σ : L) (a : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    pagePt σ a b ∈ (Susp.O ∪ Susp.mk '' (BiSusp.poles L ×ˢ univ) : Set (Susp (BiSusp L))) ↔
      b = 0 := by
  rcases (add_nonneg (sq_nonneg a) (sq_nonneg b)).eq_or_lt with h | h
  · have hb' : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    refine iff_of_true (Or.inl ?_) hb'
    show Real.toNNReal √(a ^ 2 + b ^ 2) = 0
    rw [← h, Real.sqrt_zero, Real.toNNReal_zero]
  · have hr : 0 < Real.toNNReal √(a ^ 2 + b ^ 2) := Real.toNNReal_pos.2 (Real.sqrt_pos.2 h)
    have hsin := sin_upAngle h hb
    have hrr : 0 < √(a ^ 2 + b ^ 2) := Real.sqrt_pos.2 h
    constructor
    · rintro (h0 | ⟨q, ⟨hq, -⟩, hqe⟩)
      · exact absurd (h0 : Real.toNNReal √(a ^ 2 + b ^ 2) = 0) hr.ne'
      · have := Susp.eq_of_mk_eq_of_pos hqe.symm hr
        rw [← this] at hq
        have hq' : upAngle a b = 0 ∨ upAngle a b = Real.pi := hq
        have : Real.sin (upAngle a b) = 0 := by
          rcases hq' with e | e <;> rw [e] <;> simp
        rw [hsin, div_eq_zero_iff] at this
        exact this.resolve_right hrr.ne'
    · intro hb0
      subst hb0
      right
      refine ⟨_, ⟨?_, trivial⟩, rfl⟩
      show upAngle a 0 = 0 ∨ upAngle a 0 = Real.pi
      have ha : a ≠ 0 := by rintro rfl; simp at h
      exact upAngle_zero_right ha

end Page

/-! ## 3. The translation read on a page -/

section PageTransl

/-- The clamped inverse factor `2 / (1 + max (min x 1) τ)` of `Ξ_κ⁻¹` (`GX.kStraightInv`): equal to
it for `x > τ`, continuous everywhere for `τ > −1`. -/
def clampK (τ x : ℝ) : ℝ := 2 / (1 + max (min x 1) τ)

theorem continuous_clampK {τ : ℝ} (hτ : -1 < τ) : Continuous (clampK τ) := by
  unfold clampK
  refine continuous_const.div (by fun_prop) fun x => ?_
  have := le_max_right (min x 1) τ
  linarith

theorem clampK_pos {τ : ℝ} (hτ : -1 < τ) (x : ℝ) : 0 < clampK τ x := by
  unfold clampK
  have := le_max_right (min x 1) τ
  exact div_pos two_pos (by linarith)

theorem clampK_eq {τ x : ℝ} (hτ1 : τ < 1) (hx : τ < x) : clampK τ x = 2 / (1 + min x 1) := by
  unfold clampK
  rw [max_eq_left (le_min hx.le hτ1.le)]

/-- `Q(αP + βW)` from `Q = Q(P)`, `b = ⟨P, W⟩`, `q = Q(W)`. -/
def trQf (Q b q α β : ℝ) : ℝ := α ^ 2 * Q + 2 * α * β * b + β ^ 2 * q

/-- `⟨P, αP + βW⟩`. -/
def trBf (Q b α β : ℝ) : ℝ := α * Q + β * b

/-- The `x₀`-coordinate of `Ξ_κ(αP + βW)`. -/
def trX (κ Q b q α β : ℝ) : ℝ := kStrX (κ * trQf Q b q α β)

/-- The `x₀`-coordinate of `R_μ Ξ_κ(αP + βW)`. -/
def trX' (κ Q μ b q α β : ℝ) : ℝ :=
  trX κ Q b q α β + 2 * κ * μ / (1 + κ * Q * μ ^ 2) *
    (kStrM (κ * trQf Q b q α β) * trBf Q b α β - Q * μ * trX κ Q b q α β)

/-- The new `P`-coordinate. -/
def trA (κ Q μ τ b q α β : ℝ) : ℝ :=
  clampK τ (trX' κ Q μ b q α β) * (kStrM (κ * trQf Q b q α β) * α +
    -(2 * μ / (1 + κ * Q * μ ^ 2)) * (trX κ Q b q α β +
      κ * μ * (kStrM (κ * trQf Q b q α β) * trBf Q b α β)))

/-- The new `W`-coordinate. -/
def trB (κ Q μ τ b q α β : ℝ) : ℝ :=
  clampK τ (trX' κ Q μ b q α β) * (kStrM (κ * trQf Q b q α β) * β)

theorem trA_zero (κ Q μ τ b q b' q' α : ℝ) : trA κ Q μ τ b q α 0 = trA κ Q μ τ b' q' α 0 := by
  simp [trA, trX', trX, trQf, trBf]

theorem trX_zero (κ Q b q b' q' α : ℝ) : trX κ Q b q α 0 = trX κ Q b' q' α 0 := by
  simp [trX, trQf]

theorem trX'_zero (κ Q μ b q b' q' α : ℝ) : trX' κ Q μ b q α 0 = trX' κ Q μ b' q' α 0 := by
  simp [trX', trX, trQf, trBf]

@[simp] theorem trB_zero (κ Q μ τ b q α : ℝ) : trB κ Q μ τ b q α 0 = 0 := by
  simp [trB]

theorem trB_nonneg {κ Q μ τ b q α β : ℝ} (hτ : -1 < τ) (hβ : 0 ≤ β) :
    0 ≤ trB κ Q μ τ b q α β :=
  mul_nonneg (clampK_pos hτ _).le (mul_nonneg (kStrM_pos _).le hβ)

theorem trB_eq_zero_iff {κ Q μ τ b q α β : ℝ} (hτ : -1 < τ) :
    trB κ Q μ τ b q α β = 0 ↔ β = 0 := by
  unfold trB
  rw [mul_eq_zero, mul_eq_zero]
  simp [(clampK_pos hτ _).ne', (kStrM_pos _).ne']

theorem continuous_trA {κ Q μ τ : ℝ} (hτ : -1 < τ) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => trA κ Q μ τ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  have h3 := continuous_clampK hτ
  unfold trA trX' trX trQf trBf
  fun_prop

theorem continuous_trB {κ Q μ τ : ℝ} (hτ : -1 < τ) :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => trB κ Q μ τ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  have h3 := continuous_clampK hτ
  unfold trB trX' trX trQf trBf
  fun_prop

theorem continuous_trX {κ Q : ℝ} :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => trX κ Q x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := continuous_kStrX
  unfold trX trQf
  fun_prop

theorem continuous_trX' {κ Q μ : ℝ} :
    Continuous fun x : ℝ × ℝ × ℝ × ℝ => trX' κ Q μ x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have h1 := continuous_kStrX
  have h2 := continuous_kStrM
  unfold trX' trX trQf trBf
  fun_prop

variable {d : ℕ}

theorem minkQ_smul_add_smul (P W : Causal.Minkowski d) (α β : ℝ) :
    Causal.Flat.minkQ (α • P + β • W) = trQf (Causal.Flat.minkQ P) (Causal.Flat.minkB P W)
      (Causal.Flat.minkQ W) α β := by
  rw [Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkQ_eq_minkB P, Causal.Flat.minkQ_eq_minkB W]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, trQf]
  rw [Causal.Flat.minkB_comm W P]
  ring

theorem minkB_smul_add_smul (P W : Causal.Minkowski d) (α β : ℝ) :
    Causal.Flat.minkB P (α • P + β • W) = trBf (Causal.Flat.minkQ P) (Causal.Flat.minkB P W) α β := by
  simp only [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right, trBf,
    ← Causal.Flat.minkQ_eq_minkB]

/-- `Ξ_κ(αP + βW)` in coordinates. -/
theorem kStraight_smul_add_smul (κ : ℝ) (P W : Causal.Minkowski d) (α β : ℝ) :
    (kStraight κ (α • P + β • W)).1 = trX κ (Causal.Flat.minkQ P) (Causal.Flat.minkB P W)
      (Causal.Flat.minkQ W) α β := by
  simp only [kStraight, minkQ_smul_add_smul, trX]

/-- `R_μ Ξ_κ(αP + βW)`: its `x₀`-coordinate. -/
theorem kTrLin_kStraight_fst (κ μ : ℝ) (P W : Causal.Minkowski d) (α β : ℝ) :
    (kTrLin κ P μ (kStraight κ (α • P + β • W))).1 = trX' κ (Causal.Flat.minkQ P) μ
      (Causal.Flat.minkB P W) (Causal.Flat.minkQ W) α β := by
  rw [kTrLin_apply]
  simp only [kStraight, minkQ_smul_add_smul, Causal.Flat.minkB_smul_right, minkB_smul_add_smul,
    trX', trX, kTrD]

/-- **The vector identity**: `Ξ̃_τ⁻¹ R_μ Ξ_κ(αP + βW) = trA · P + trB · W`, `Ξ̃_τ⁻¹` the clamped
inverse. -/
theorem clamp_kTrLin_kStraight (κ μ τ : ℝ) (P W : Causal.Minkowski d) (α β : ℝ) :
    clampK τ (kTrLin κ P μ (kStraight κ (α • P + β • W))).1 •
        (kTrLin κ P μ (kStraight κ (α • P + β • W))).2 =
      trA κ (Causal.Flat.minkQ P) μ τ (Causal.Flat.minkB P W) (Causal.Flat.minkQ W) α β • P +
      trB κ (Causal.Flat.minkQ P) μ τ (Causal.Flat.minkB P W) (Causal.Flat.minkQ W) α β • W := by
  rw [kTrLin_kStraight_fst, kTrLin_apply]
  simp only [kStraight, minkQ_smul_add_smul, Causal.Flat.minkB_smul_right, minkB_smul_add_smul,
    trA, trB, trX, kTrD]
  module

end PageTransl

/-! ## 4. The translation of `e(𝔢(L))` along its singular line -/

section LineTransl

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

theorem GammaLinkCircle.DevData.exists_liftBQ :
    ∃ bq : L → ℝ × ℝ, Continuous bq ∧ ∀ s, bq (Δ.E s) =
      (Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s), Causal.Flat.minkQ (Δ.vlift s)) := by
  refine Δ.periodic.exists_descend ?_ fun s => ?_
  · have hv := Δ.continuous_vlift
    have h1 : Continuous fun s => Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) := by
      unfold Causal.Flat.minkB; fun_prop
    have h2 : Continuous fun s => Causal.Flat.minkQ (Δ.vlift s) :=
      Causal.Flat.continuous_minkQ.comp hv
    exact h1.prodMk h2
  · rw [Δ.vlift_add_one]
    have hA := ((Δ.hol : Causal.Flat.lorentz 2)).2
    have hp : ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := Δ.hol.2
    refine Prod.ext ?_ (Causal.Flat.lorentz.minkQ_apply hA _)
    show Causal.Flat.minkB _ _ = _
    conv_lhs => rw [← hp]
    exact Causal.Flat.lorentz.minkB_apply hA _ _

/-- **The invariants of the lifts**, `σ ↦ (⟨p, W(σ)⟩, Q(W(σ)))` for any `Γ_p`-translate `W` of the
lift `Δ.vlift` (they do not depend on the translate): continuous on `L`. -/
def GammaLinkCircle.DevData.liftBQ : L → ℝ × ℝ := Classical.choose Δ.exists_liftBQ

theorem GammaLinkCircle.DevData.continuous_liftBQ : Continuous Δ.liftBQ :=
  (Classical.choose_spec Δ.exists_liftBQ).1

theorem GammaLinkCircle.DevData.liftBQ_E (s : ℝ) : Δ.liftBQ (Δ.E s) =
    (Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s), Causal.Flat.minkQ (Δ.vlift s)) :=
  (Classical.choose_spec Δ.exists_liftBQ).2 s

/-- A lift vector at `σ` (a choice). -/
def GammaLinkCircle.DevData.wOf (σ : L) : 𝕄 := Δ.vlift (Classical.choose (Δ.periodic.surjective σ))

theorem GammaLinkCircle.DevData.liftBQ_wOf (σ : L) :
    Δ.liftBQ σ = (Causal.Flat.minkB (C.pt : 𝕄) (Δ.wOf σ), Causal.Flat.minkQ (Δ.wOf σ)) := by
  have h := Δ.liftBQ_E (Classical.choose (Δ.periodic.surjective σ))
  rwa [Classical.choose_spec (Δ.periodic.surjective σ)] at h

theorem GammaLinkCircle.DevData.tpMk_wOf_ne (σ : L) : tpMk C.pt (Δ.wOf σ) ≠ 0 :=
  Δ.tpMk_vlift_ne _

theorem gammaP_minkB_minkQ {p : HS 2} (A : GammaP p) (v : 𝕄) :
    (Causal.Flat.minkB (p : 𝕄) (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v),
      Causal.Flat.minkQ (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v)) =
    (Causal.Flat.minkB (p : 𝕄) v, Causal.Flat.minkQ v) := by
  have hA := (A : Causal.Flat.lorentz 2).2
  have hp : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := A.2
  refine Prod.ext ?_ (Causal.Flat.lorentz.minkQ_apply hA _)
  show Causal.Flat.minkB _ _ = _
  conv_lhs => rw [← hp]
  exact Causal.Flat.lorentz.minkB_apply hA _ _

/-- The lifts of the cone charts of `𝔢(L)` have the invariants `liftBQ`. -/
theorem GammaLinkCircle.DevData.liftBQ_of_isLiftOf {c : OpenPartialHomeomorph L (Link C.pt)}
    {W : L → 𝕄} (hl : Δ.IsLiftOf c W) {σ : L} (hσ : σ ∈ c.source) :
    (Causal.Flat.minkB (C.pt : 𝕄) (W σ), Causal.Flat.minkQ (W σ)) = Δ.liftBQ σ := by
  obtain ⟨s, hs, A, hA⟩ := hl σ hσ
  have h := hA.self_of_nhds
  rw [hs] at h
  rw [h, gammaP_minkB_minkQ, ← hs, Δ.liftBQ_E]

local notation "Pt" => ((C.pt : HS 2) : 𝕄)
local notation "Qp" => Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄)

/-- **The translation of `e(𝔢(L))`** along its singular line, read on the pages:
`[σ, (α, β)] ↦ [σ, (trA, trB)]`. -/
def GammaLinkCircle.DevData.trMap (κ μ τ : ℝ) : Susp (BiSusp L) → Susp (BiSusp L) :=
  pageLift (fun σ α β => pagePt σ (trA κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β)
      (trB κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β))
    (fun σ σ' a => by
      simp only [trB_zero]
      rw [trA_zero κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 (Δ.liftBQ σ').1 (Δ.liftBQ σ').2 a]
      exact pagePt_zero_right σ σ' _)

/-- The `x₀`-coordinate of `Ξ_κ`, read on the pages. -/
def GammaLinkCircle.DevData.trXFun (κ : ℝ) : Susp (BiSusp L) → ℝ :=
  pageLift (fun σ α β => trX κ Qp (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β)
    (fun _ _ a => trX_zero κ Qp _ _ _ _ a)

/-- The `x₀`-coordinate of `R_μ Ξ_κ`, read on the pages. -/
def GammaLinkCircle.DevData.trX'Fun (κ μ : ℝ) : Susp (BiSusp L) → ℝ :=
  pageLift (fun σ α β => trX' κ Qp μ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β)
    (fun _ _ a => trX'_zero κ Qp μ _ _ _ _ a)

/-- The source of the translation: both `Ξ_κ` and `R_μ Ξ_κ` above `τ`. -/
def GammaLinkCircle.DevData.trSrc (κ μ τ : ℝ) : Set (Susp (BiSusp L)) :=
  {z | τ < Δ.trXFun κ z ∧ τ < Δ.trX'Fun κ μ z}

theorem GammaLinkCircle.DevData.trMap_pagePt (κ μ τ : ℝ) (σ : L) {α β : ℝ} (hβ : 0 ≤ β) :
    Δ.trMap κ μ τ (pagePt σ α β) = pagePt σ (trA κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β)
      (trB κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β) :=
  pageLift_pagePt _ _ σ hβ

theorem GammaLinkCircle.DevData.mem_trSrc_pagePt (κ μ τ : ℝ) (σ : L) {α β : ℝ} (hβ : 0 ≤ β) :
    pagePt σ α β ∈ Δ.trSrc κ μ τ ↔ τ < trX κ Qp (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β ∧
      τ < trX' κ Qp μ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β := by
  unfold GammaLinkCircle.DevData.trSrc GammaLinkCircle.DevData.trXFun
    GammaLinkCircle.DevData.trX'Fun
  rw [mem_setOf_eq, pageLift_pagePt _ _ σ hβ, pageLift_pagePt _ _ σ hβ]

theorem GammaLinkCircle.DevData.continuous_trMap {κ μ τ : ℝ} (hτ : -1 < τ) :
    Continuous (Δ.trMap κ μ τ) := by
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  refine continuous_pageLift ?_
  have hbq := Δ.continuous_liftBQ
  have h4 : Continuous fun x : L × ℝ × ℝ =>
      ((Δ.liftBQ x.1).1, (Δ.liftBQ x.1).2, x.2.1, x.2.2) := by fun_prop
  exact continuous_pagePt.comp (continuous_fst.prodMk
    (((continuous_trA hτ).comp h4).prodMk ((continuous_trB hτ).comp h4)))

theorem GammaLinkCircle.DevData.isOpen_trSrc (κ μ τ : ℝ) : IsOpen (Δ.trSrc κ μ τ) := by
  haveI : CompactSpace L := (Classical.choice C.isCircle).symm.compactSpace
  have hbq := Δ.continuous_liftBQ
  have hX := continuous_kStrX
  have hM := continuous_kStrM
  have e1 : Continuous fun x : L × ℝ × ℝ =>
      trX κ Qp (Δ.liftBQ x.1).1 (Δ.liftBQ x.1).2 x.2.1 x.2.2 := by
    unfold trX trQf; fun_prop
  have e2 : Continuous fun x : L × ℝ × ℝ =>
      trX' κ Qp μ (Δ.liftBQ x.1).1 (Δ.liftBQ x.1).2 x.2.1 x.2.2 := by
    unfold trX' trX trQf trBf; fun_prop
  have c1 : Continuous (Δ.trXFun κ) := continuous_pageLift e1
  have c2 : Continuous (Δ.trX'Fun κ μ) := continuous_pageLift e2
  exact (isOpen_lt continuous_const c1).inter (isOpen_lt continuous_const c2)

/-- **The vector identity on a page**: for `W` with the invariants of `σ`, the translated
coordinates are those of `Ξ_κ⁻¹ R_μ Ξ_κ(αP + βW)`, and `Ξ_κ` of them is `R_μ Ξ_κ(αP + βW)`. -/
theorem GammaLinkCircle.DevData.kStraight_tr {κ μ τ : ℝ} (hτ1 : τ < 1)
    (hD : 0 < kTrD κ Pt μ) (σ : L) {W : 𝕄}
    (hW : (Causal.Flat.minkB Pt W, Causal.Flat.minkQ W) = Δ.liftBQ σ) {α β : ℝ}
    (h2 : τ < trX' κ Qp μ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β) (hτ : -1 < τ) :
    kStraight κ (trA κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β • Pt +
        trB κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 α β • W) =
      kTrLin κ Pt μ (kStraight κ (α • Pt + β • W)) := by
  rw [← hW] at h2 ⊢
  rw [← clamp_kTrLin_kStraight]
  have hx := kTrLin_kStraight_fst κ μ Pt W α β
  rw [clampK_eq hτ1 (by rw [hx]; exact h2)]
  refine kStraight_kStraightInv ⟨?_, ?_⟩
  · show kForm κ _ = 1
    rw [kForm_kTrLin hD.ne']
    exact (kStraight_mem_kE κ _).1
  · rw [hx]
    linarith

theorem GammaLinkCircle.DevData.liftBQ_wOf' (σ : L) :
    (Δ.liftBQ σ).1 = Causal.Flat.minkB Pt (Δ.wOf σ) ∧
      (Δ.liftBQ σ).2 = Causal.Flat.minkQ (Δ.wOf σ) := by
  rw [Δ.liftBQ_wOf σ]
  exact ⟨rfl, rfl⟩

/-- **The translation maps its source to the source of the inverse translation.** -/
theorem GammaLinkCircle.DevData.trMap_mem {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1)
    (hD : 0 < kTrD κ Pt μ) {z : Susp (BiSusp L)} (hz : z ∈ Δ.trSrc κ μ τ) :
    Δ.trMap κ μ τ z ∈ Δ.trSrc κ (-μ) τ := by
  obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt z
  rw [Δ.mem_trSrc_pagePt κ μ τ σ hβ] at hz
  have key := Δ.kStraight_tr hτ1 hD σ (Δ.liftBQ_wOf σ).symm hz.2 hτ
  rw [Δ.trMap_pagePt κ μ τ σ hβ, Δ.mem_trSrc_pagePt κ (-μ) τ σ (trB_nonneg hτ hβ)]
  obtain ⟨hb, hq⟩ := Δ.liftBQ_wOf' σ
  rw [hb, hq] at hz key ⊢
  rw [← kStraight_smul_add_smul, ← kTrLin_kStraight_fst, key, kTrLin_neg_apply hD.ne']
  rw [← kStraight_smul_add_smul, ← kTrLin_kStraight_fst] at hz
  exact ⟨hz.2, hz.1⟩

/-- **The inverse translation undoes the translation** on its source. -/
theorem GammaLinkCircle.DevData.trMap_neg_trMap {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1)
    (hD : 0 < kTrD κ Pt μ) {z : Susp (BiSusp L)} (hz : z ∈ Δ.trSrc κ μ τ) :
    Δ.trMap κ (-μ) τ (Δ.trMap κ μ τ z) = z := by
  obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt z
  rw [Δ.mem_trSrc_pagePt κ μ τ σ hβ] at hz
  have key := Δ.kStraight_tr hτ1 hD σ (Δ.liftBQ_wOf σ).symm hz.2 hτ
  rw [Δ.trMap_pagePt κ μ τ σ hβ, Δ.trMap_pagePt κ (-μ) τ σ (trB_nonneg hτ hβ)]
  obtain ⟨hb, hq⟩ := Δ.liftBQ_wOf' σ
  rw [hb, hq] at hz key ⊢
  set W := Δ.wOf σ
  have hv := clamp_kTrLin_kStraight κ (-μ) τ Pt W
    (trA κ Qp μ τ (Causal.Flat.minkB Pt W) (Causal.Flat.minkQ W) α β)
    (trB κ Qp μ τ (Causal.Flat.minkB Pt W) (Causal.Flat.minkQ W) α β)
  rw [key, kTrLin_neg_apply hD.ne'] at hv
  rw [← kStraight_smul_add_smul] at hz
  rw [clampK_eq hτ1 hz.1, ← kStraightInv, kStraightInv_kStraight] at hv
  rw [add_comm, add_comm (_ • Pt) (_ • W)] at hv
  obtain ⟨h1, h2⟩ := coeff_unique C.pt (Δ.tpMk_wOf_ne σ) hv.symm
  rw [h1, h2]

/-- **The translation as a local homeomorphism of `e(𝔢(L))`** (`τ ∈ ]−1, 1[`, `D(μ) > 0`), inverse
the translation by `−μ`. -/
def GammaLinkCircle.DevData.trPH (κ μ τ : ℝ) (hτ : -1 < τ) (hτ1 : τ < 1)
    (hD : 0 < kTrD κ Pt μ) : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L)) where
  toFun := Δ.trMap κ μ τ
  invFun := Δ.trMap κ (-μ) τ
  source := Δ.trSrc κ μ τ
  target := Δ.trSrc κ (-μ) τ
  map_source' _ hz := Δ.trMap_mem hτ hτ1 hD hz
  map_target' _ hz := by
    have h := Δ.trMap_mem hτ hτ1 (by rwa [kTrD_neg]) hz
    rwa [neg_neg] at h
  left_inv' _ hz := Δ.trMap_neg_trMap hτ hτ1 hD hz
  right_inv' _ hz := by
    have h := Δ.trMap_neg_trMap hτ hτ1 (by rwa [kTrD_neg]) hz
    rwa [neg_neg] at h
  open_source := Δ.isOpen_trSrc κ μ τ
  open_target := Δ.isOpen_trSrc κ (-μ) τ
  continuousOn_toFun := (Δ.continuous_trMap hτ).continuousOn
  continuousOn_invFun := (Δ.continuous_trMap hτ).continuousOn

/-- Two cone lifts of `𝔢(L)` at a common point differ near it by one element of `Γ_p`. -/
theorem GammaLinkCircle.DevData.exists_eventually_lift_eq
    {c c' : OpenPartialHomeomorph L (Link C.pt)} {W W' : L → 𝕄} (hl : Δ.IsLiftOf c W)
    (hl' : Δ.IsLiftOf c' W') {σ : L} (hσ : σ ∈ c.source) (hσ' : σ ∈ c'.source) :
    ∃ g : GammaP C.pt, ∀ᶠ σ'' in 𝓝 σ,
      W' σ'' = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
  obtain ⟨s, hs, A, hA⟩ := hl σ hσ
  obtain ⟨s', hs', A', hA'⟩ := hl' σ hσ'
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' (hs.trans hs'.symm)
  set g : GammaP C.pt := A' * Δ.hol ^ n * A⁻¹ with hg
  have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ.E s'') =
      ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
    have hA'' : ∀ᶠ s'' in 𝓝 s, W' (Δ.E (s'' + n)) =
        ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (s'' + n)) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      exact ht.eventually hA'
    filter_upwards [hA, hA''] with s'' h1 h2
    rw [show W' (Δ.E s'') = W' (Δ.E (s'' + n)) by rw [Δ.periodic.add_int], h2,
      Δ.vlift_add_int n s'', h1, hg, gammaP_coe_mul_apply, gammaP_coe_mul_apply,
      gammaP_coe_inv_apply]
  refine ⟨g, ?_⟩
  rw [← hs]
  exact Δ.eventually_of_eventually_E hev

/-- The value of a lifted cone chart of `e(𝔢(L))` at `[[σ, t], r]`. -/
theorem kConeChart_liftedConeChart_mk (κ : ℝ) {c : OpenPartialHomeomorph L (Link C.pt)}
    {W : L → 𝕄} (hW : IsConeLift c W) (σ : L) (t : Icc (0 : ℝ) Real.pi) (r : ℝ≥0) :
    ((liftedConeChart c W hW).kConeChart κ (Susp.mk (BiSusp.mk σ t, r)) : KAmb 2) =
      kStraight κ (((r : ℝ) * Real.cos t) • Pt + ((r : ℝ) * Real.sin t) • W σ) := by
  rw [LiftedChart.kConeChart_mk]
  show kStraight κ ((r : ℝ) • suspVec C.pt W (BiSusp.mk σ t)) = _
  rw [suspVec_mk, arcVec, smul_add, smul_smul, smul_smul]

omit [TopologicalSpace L] in
/-- `pagePt σ α β` with `β > 0` as a regular point. -/
theorem pagePt_eq_mk_reg (σ : L) {α β : ℝ} (hβ : 0 < β) :
    pagePt σ α β = Susp.mk (BiSusp.mk' (σ, ⟨upAngle α β, upAngle_mem α β⟩),
        Real.toNNReal √(α ^ 2 + β ^ 2)) ∧
      (σ, (⟨upAngle α β, upAngle_mem α β⟩ : Icc (0 : ℝ) Real.pi)) ∈ BiSusp.regSet univ ∧
      0 < Real.toNNReal √(α ^ 2 + β ^ 2) := by
  have h : 0 < α ^ 2 + β ^ 2 := by positivity
  refine ⟨rfl, ⟨trivial, ?_, ?_⟩, Real.toNNReal_pos.2 (Real.sqrt_pos.2 h)⟩
  · rcases (upAngle_mem α β).1.eq_or_lt with h0 | h0
    · have hs := sin_upAngle h hβ.le
      rw [← h0, Real.sin_zero] at hs
      exact absurd hs.symm (div_pos hβ (Real.sqrt_pos.2 h)).ne'
    · exact h0
  · rcases (upAngle_mem α β).2.eq_or_lt with h0 | h0
    · have hs := sin_upAngle h hβ.le
      rw [h0, Real.sin_pi] at hs
      exact absurd hs.symm (div_pos hβ (Real.sqrt_pos.2 h)).ne'
    · exact h0

/-- The value of a lifted cone chart at `pagePt σ α β`, `β ≥ 0`. -/
theorem kConeChart_pagePt (κ : ℝ) {c : OpenPartialHomeomorph L (Link C.pt)}
    {W : L → 𝕄} (hW : IsConeLift c W) (σ : L) {α β : ℝ} (hβ : 0 ≤ β) :
    ((liftedConeChart c W hW).kConeChart κ (pagePt σ α β) : KAmb 2) =
      kStraight κ (α • Pt + β • W σ) := by
  unfold pagePt
  rw [kConeChart_liftedConeChart_mk, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  rcases (add_nonneg (sq_nonneg α) (sq_nonneg β)).eq_or_lt with h | h
  · have ha : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    have hb' : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    subst ha hb'
    simp
  · have hr : √(α ^ 2 + β ^ 2) ≠ 0 := (Real.sqrt_pos.2 h).ne'
    show kStraight κ ((√(α ^ 2 + β ^ 2) * Real.cos (upAngle α β)) • Pt +
      (√(α ^ 2 + β ^ 2) * Real.sin (upAngle α β)) • W σ) = _
    rw [cos_upAngle h, sin_upAngle h hβ, mul_div_cancel₀ _ hr, mul_div_cancel₀ _ hr]

/-- **The translation is an isomorphism of `e(𝔢(L))`** (`κ` any): it matches the singular set and
reads, in any two cone charts, as `diag(1, g) ∘ R_μ`, `g ∈ Γ_p`, an element of `G_κ`. -/
theorem GammaLinkCircle.DevData.isIso_trPH {κ μ τ : ℝ} (hτ : -1 < τ) (hτ1 : τ < 1)
    (hD : 0 < kTrD κ Pt μ) :
    (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.liftedSusp.kSuspStructure κ)
      (Δ.trPH κ μ τ hτ hτ1 hD) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · obtain ⟨σ, α, β, hβ, rfl⟩ := exists_eq_pagePt x
    show Δ.trMap κ μ τ (pagePt σ α β) ∈ Susp.O ∪ Susp.mk '' (BiSusp.poles L ×ˢ univ) ↔
      pagePt σ α β ∈ Susp.O ∪ Susp.mk '' (BiSusp.poles L ×ˢ univ)
    rw [Δ.trMap_pagePt κ μ τ σ hβ, pagePt_mem_sing_iff _ _ (trB_nonneg hτ hβ),
      pagePt_mem_sing_iff _ _ hβ, trB_eq_zero_iff hτ]
  rintro x hx hxs _ ⟨a, ⟨c, W, hW, hl, rfl⟩, rfl⟩ hxe _ ⟨a', ⟨c', W', hW', hl', rfl⟩, rfl⟩ hxe'
  -- the point `x`
  rw [LiftedChart.kConeChart_source] at hxe hxe'
  obtain ⟨⟨y, r⟩, ⟨hy, hr⟩, rfl⟩ := hxe
  obtain ⟨⟨σ, t⟩, hσt, rfl⟩ := hy
  -- its image is on the page `σ`, regular, so `σ ∈ c'.source`
  have hβ : 0 < (r : ℝ) * Real.sin t := mul_pos (NNReal.coe_pos.2 hr)
    (Real.sin_pos_of_pos_of_lt_pi hσt.2.1 hσt.2.2)
  have hx' : Susp.mk (BiSusp.mk' (σ, t), r) = pagePt σ ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t) :=
    (pagePt_mk σ t r).symm
  have hσ' : σ ∈ c'.source := by
    obtain ⟨⟨y', r'⟩, ⟨hy', hr'⟩, he⟩ := hxe'
    obtain ⟨q', hq', rfl⟩ := hy'
    have hφ : (Δ.trPH κ μ τ hτ hτ1 hD) (Susp.mk (BiSusp.mk' (σ, t), r)) =
        Δ.trMap κ μ τ (Susp.mk (BiSusp.mk' (σ, t), r)) := rfl
    rw [hφ, hx', Δ.trMap_pagePt κ μ τ σ hβ.le] at he
    have hβ' : 0 < trB κ Qp μ τ (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 ((r : ℝ) * Real.cos t)
        ((r : ℝ) * Real.sin t) := lt_of_le_of_ne (trB_nonneg hτ hβ.le)
      (fun h => hβ.ne' ((trB_eq_zero_iff hτ).1 h.symm))
    obtain ⟨he2, hreg, hpos⟩ := pagePt_eq_mk_reg σ (α := trA κ Qp μ τ (Δ.liftBQ σ).1
      (Δ.liftBQ σ).2 ((r : ℝ) * Real.cos t) ((r : ℝ) * Real.sin t)) hβ'
    rw [he2] at he
    have he3 := Susp.eq_of_mk_eq_of_pos he hr'
    have he4 := BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg (congrArg Prod.fst he3)
    rw [he4] at hq'
    exact hq'.1
  -- one element of `Γ_p` relating the two lifts near `σ`
  obtain ⟨g, hg⟩ := Δ.exists_eventually_lift_eq hl hl' hσt.1 hσ'
  obtain ⟨N₀, hN₀, hN₀o, hσN₀⟩ := eventually_nhds_iff.1 hg
  set N := N₀ ∩ c.source ∩ c'.source
  have hNo : IsOpen N := (hN₀o.inter c.open_source).inter c'.open_source
  have hσN : σ ∈ N := ⟨⟨hσN₀, hσt.1⟩, hσ'⟩
  refine ⟨kLinGroup κ 2 (g : Causal.Flat.lorentz 2) * kTrGroup κ Pt μ hD, ?_⟩
  have hV : IsOpen (Susp.mk '' ((BiSusp.mk' '' BiSusp.regSet N) ×ˢ Ioi (0 : ℝ≥0)) ∩
      Δ.trSrc κ μ τ) := by
    refine IsOpen.inter (Susp.isOpen_image_mk ?_ fun q hq => hq.2) (Δ.isOpen_trSrc κ μ τ)
    exact (BiSusp.isOpen_image_mk' (BiSusp.isOpen_regSet hNo) fun q hq => ⟨trivial, hq.2⟩).prod
      isOpen_Ioi
  refine Filter.mem_of_superset (hV.mem_nhds ⟨⟨_, ⟨⟨_, ⟨hσN, hσt.2⟩, rfl⟩, hr⟩, rfl⟩, hx⟩) ?_
  rintro _ ⟨⟨⟨y'', r''⟩, ⟨⟨⟨σ'', t''⟩, hq'', rfl⟩, hr''⟩, rfl⟩, hz⟩
  have hz' : Susp.mk (BiSusp.mk' (σ'', t''), r'') =
      pagePt σ'' ((r'' : ℝ) * Real.cos t'') ((r'' : ℝ) * Real.sin t'') := (pagePt_mk σ'' t'' r'').symm
  have hβ'' : 0 ≤ (r'' : ℝ) * Real.sin t'' :=
    mul_nonneg r''.2 (Real.sin_nonneg_of_nonneg_of_le_pi t''.2.1 t''.2.2)
  rw [hz', Δ.mem_trSrc_pagePt κ μ τ σ'' hβ''] at hz
  have hinv := Δ.liftBQ_of_isLiftOf hl hq''.1.1.2
  have hgσ : W' σ'' = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := hN₀ σ'' hq''.1.1.1
  have key := Δ.kStraight_tr hτ1 hD σ'' hinv hz.2 hτ
  apply Subtype.ext
  show (((liftedConeChart c' W' hW').kConeChart κ)
      (Δ.trMap κ μ τ (Susp.mk (BiSusp.mk' (σ'', t''), r''))) : KAmb 2) =
    kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kTrLin κ Pt μ (((liftedConeChart c W hW).kConeChart κ
        (Susp.mk (BiSusp.mk' (σ'', t''), r''))) : KAmb 2))
  have hgP : ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) Pt = Pt := g.2
  rw [hz', Δ.trMap_pagePt κ μ τ σ'' hβ'', kConeChart_pagePt κ hW' σ'' (trB_nonneg hτ hβ''),
    kConeChart_pagePt κ hW σ'' hβ'', hgσ, ← key,
    ← kStraight_lorentz κ (g : Causal.Flat.lorentz 2).2, map_add, map_smul, map_smul, hgP]

omit [TopologicalSpace L] in
/-- The point `s` of the singular line is the point `(s, 0)` of the binding. -/
theorem singLine_eq_pagePt [TopologicalSpace L] [Nonempty L] (σ : L) (s : ℝ) :
    singLine L s = pagePt σ s 0 := by
  unfold singLine
  split_ifs with h
  · have e := pagePt_mk σ ⟨Real.pi, Real.pi_pos.le, le_rfl⟩ (Real.toNNReal (-s))
    simp only [Real.cos_pi, Real.sin_pi, mul_zero, mul_neg, mul_one,
      Real.coe_toNNReal _ (neg_nonneg.2 h), neg_neg] at e
    rw [e, BiSusp.south]
    congr 2
    rw [BiSusp.mk_eq_mk]
    exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · have e := pagePt_mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ (Real.toNNReal s)
    simp only [Real.cos_zero, Real.sin_zero, mul_zero, mul_one,
      Real.coe_toNNReal _ (le_of_lt (not_le.1 h))] at e
    rw [e, BiSusp.north]
    congr 2
    rw [BiSusp.mk_eq_mk]
    exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- The clamp of the translation centring `s`. -/
def trTau (κ : ℝ) (P : 𝕄) (s : ℝ) : ℝ := min ((kStrX (κ * Causal.Flat.minkQ (s • P)) - 1) / 2) 0

theorem neg_one_lt_trTau (κ : ℝ) (P : 𝕄) (s : ℝ) : -1 < trTau κ P s := by
  have := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  unfold trTau
  exact lt_min (by linarith) (by norm_num)

theorem trTau_lt_one (κ : ℝ) (P : 𝕄) (s : ℝ) : trTau κ P s < 1 :=
  lt_of_le_of_lt (min_le_right _ _) one_pos

theorem trTau_lt (κ : ℝ) (P : 𝕄) (s : ℝ) : trTau κ P s < kStrX (κ * Causal.Flat.minkQ (s • P)) := by
  have := neg_one_lt_kStrX (κ * Causal.Flat.minkQ (s • P))
  unfold trTau
  exact lt_of_le_of_lt (min_le_left _ _) (by linarith)

/-- **The centring translation** of `e(𝔢(L))` at the point `s` of its singular line. -/
def GammaLinkCircle.DevData.centrePH (κ s : ℝ) :
    OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L)) :=
  Δ.trPH κ (kTrMu κ Pt s) (trTau κ Pt s) (neg_one_lt_trTau κ Pt s) (trTau_lt_one κ Pt s)
    (kTrD_kTrMu_pos κ Pt s)

/-- **The translation lemma** (l.979–981): the centring translation is defined at the point `s`
of the singular line, sends it to the vertex, and is an isomorphism of `e(𝔢(L))`. -/
theorem GammaLinkCircle.DevData.centrePH_spec (κ s : ℝ) :
    haveI : Nonempty L := C.nonempty
    singLine L s ∈ (Δ.centrePH κ s).source ∧
      Δ.centrePH κ s (singLine L s) ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.liftedSusp.kSuspStructure κ) (Δ.centrePH κ s) := by
  haveI : Nonempty L := C.nonempty
  set σ := Classical.arbitrary L
  obtain ⟨hb, hq⟩ := Δ.liftBQ_wOf' σ
  set W := Δ.wOf σ
  have hu : s • Pt + (0 : ℝ) • W = s • Pt := by rw [zero_smul, add_zero]
  have hR := kTrLin_kStraight κ Pt s
  refine ⟨?_, ?_, Δ.isIso_trPH _ _ _⟩
  · show singLine L s ∈ Δ.trSrc κ (kTrMu κ Pt s) (trTau κ Pt s)
    rw [singLine_eq_pagePt σ, Δ.mem_trSrc_pagePt _ _ _ σ le_rfl, hb, hq,
      ← kStraight_smul_add_smul, ← kTrLin_kStraight_fst, hu, hR]
    refine ⟨?_, lt_of_lt_of_le (trTau_lt_one κ Pt s) (by simp [kBase])⟩
    exact trTau_lt κ Pt s
  · show Δ.trMap κ (kTrMu κ Pt s) (trTau κ Pt s) (singLine L s) ∈ Susp.O
    rw [singLine_eq_pagePt σ, Δ.trMap_pagePt _ _ _ σ le_rfl, trB_zero]
    have hv := clamp_kTrLin_kStraight κ (kTrMu κ Pt s) (trTau κ Pt s) Pt W s 0
    rw [hu, hR, ← hb, ← hq] at hv
    have h0 : trA κ Qp (kTrMu κ Pt s) (trTau κ Pt s) (Δ.liftBQ σ).1 (Δ.liftBQ σ).2 s 0 = 0 := by
      have h1 : (kBase 2).2 = (0 : 𝕄) := rfl
      rw [h1, smul_zero, trB_zero, zero_smul, add_zero] at hv
      exact (smul_eq_zero.1 hv.symm).resolve_right (raySphere_ne_zero _)
    rw [h0]
    show Real.toNNReal √((0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 0
    simp

end LineTransl

/-! ## 5. Isomorphisms of singular `(G, X)`-structures compose -/

section IsoTrans

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N K : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [TopologicalSpace K]

/-- **Isomorphisms of singular `(G, X)`-structures compose.** -/
theorem SingularChartStructure.IsIso.trans {A : SingularChartStructure G X M}
    {B : SingularChartStructure G X N} {D : SingularChartStructure G X K}
    {φ : OpenPartialHomeomorph M N} {ψ : OpenPartialHomeomorph N K} (hφ : A.IsIso B φ)
    (hψ : B.IsIso D ψ) : A.IsIso D (φ.trans ψ) := by
  refine ⟨fun x hx => ?_, fun x hx hxs e he hxe e'' he'' hxe'' => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source] at hx
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hψ.1 _ hx.2, hφ.1 _ hx.1]
  · rw [OpenPartialHomeomorph.trans_source] at hx
    have hφs : φ x ∉ B.sing := fun h => hxs ((hφ.1 x hx.1).1 h)
    obtain ⟨e', he', hxe'⟩ := B.exists_chart hφs
    obtain ⟨g₁, hg₁⟩ := hφ.2 x hx.1 hxs e he hxe e' he' hxe'
    obtain ⟨g₂, hg₂⟩ := hψ.2 (φ x) hx.2 hφs e' he' hxe' e'' he'' hxe''
    refine ⟨g₂ * g₁, ?_⟩
    have hg₂' := (φ.continuousAt hx.1).eventually hg₂
    filter_upwards [hg₁, hg₂'] with y h1 h2
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, h2, h1, mul_smul]

end IsoTrans

/-! ## 6. Singular lines and interactions (`bbsdef:singline`) -/

section SingLine

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

/-- **`x` is a singular-line point with link `𝔢(L)`** (centred reading, of record here): a germ at
`x` sent to the vertex `p̄` of `e(𝔢(L))`, i.e. an isomorphism of an open neighbourhood of `x` onto
an open neighbourhood of the vertex of `e(𝔢(L)) = GX.GammaLinkCircle.DevData.liftedSusp`'s
κ-suspension, with `x ↦ p̄`. -/
def SingularChartStructure.IsSingLinePointVia (A : SingularKStructure κ M) (x : M) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) : Prop :=
  ∃ φ : OpenPartialHomeomorph M (Susp (BiSusp L)), x ∈ φ.source ∧
    φ x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧ A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ

/-- **A singular-line point** (`bbsdef:singline`, l.969–972): a point `x` of the singular set
with a neighbourhood isomorphic to (a neighbourhood of the vertex of) `e(Σ_x)`,
`Σ_x = 𝔢(L_x)` for a `(Γ_p, ℓ(p))`-circle `L_x`, `x` sent to the vertex. -/
def SingularChartStructure.IsSingLinePoint (A : SingularKStructure κ M) (x : M) : Prop :=
  x ∈ A.sing ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ

/-- The open-subset variant (the reading of record DEC-252 (a) gives to the local models of a
singular κ-spacetime): `x` has a neighbourhood isomorphic to an open subset of `e(𝔢(L))`, `x` not
necessarily sent to the vertex. -/
def SingularChartStructure.IsSingLinePointOpen (A : SingularKStructure κ M) (x : M) : Prop :=
  x ∈ A.sing ∧ ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
    (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), x ∈ φ.source ∧
      A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ

/-- **A singular line** (`bbsdef:singline`): a connected subset of the singular set made of
singular-line points. -/
def SingularChartStructure.IsSingularLine (A : SingularKStructure κ M) (ℓ : Set M) : Prop :=
  IsConnected ℓ ∧ ℓ ⊆ A.sing ∧ ∀ x ∈ ℓ, A.IsSingLinePoint x

/-- **An interaction (collision)** (`bbsdef:singline`): a point of the singular set on no singular
line. -/
def SingularChartStructure.IsInteraction (A : SingularKStructure κ M) (x : M) : Prop :=
  x ∈ A.sing ∧ ∀ ℓ : Set M, A.IsSingularLine ℓ → x ∉ ℓ

namespace SingularChartStructure

variable {A : SingularKStructure κ M} {x : M}

theorem IsSingLinePoint.isSingLinePointOpen (h : A.IsSingLinePoint x) : A.IsSingLinePointOpen x := by
  obtain ⟨hx, L, _, C, Δ, φ, h1, -, h3⟩ := h
  exact ⟨hx, L, inferInstance, C, Δ, φ, h1, h3⟩

/-- **On the line, the centred and open-subset readings agree** (the translation lemma): a point
sent by an isomorphism into the singular line of `e(𝔢(L))` is sent to the vertex by its
composite with the centring translation. -/
theorem IsSingLinePointOpen.isSingLinePoint (h : A.IsSingLinePointOpen x) : A.IsSingLinePoint x := by
  obtain ⟨hx, L, _, C, Δ, φ, h1, h3⟩ := h
  haveI : Nonempty L := C.nonempty
  have hφx : φ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (h3.1 x h1).2 hx
  rw [Δ.kSuspStructure_sing_eq κ] at hφx
  obtain ⟨s, hs⟩ := hφx
  obtain ⟨hsrc, hO, hiso⟩ := Δ.centrePH_spec κ s
  refine ⟨hx, L, inferInstance, C, Δ, φ.trans (Δ.centrePH κ s), ?_, ?_, h3.trans hiso⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨h1, by rw [mem_preimage, ← hs]; exact hsrc⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hs]
    exact hO

theorem isSingLinePoint_iff_open : A.IsSingLinePoint x ↔ A.IsSingLinePointOpen x :=
  ⟨IsSingLinePoint.isSingLinePointOpen, IsSingLinePointOpen.isSingLinePoint⟩

theorem IsSingularLine.subset_sing {ℓ : Set M} (h : A.IsSingularLine ℓ) : ℓ ⊆ A.sing := h.2.1

/-- A singular-line point lies on a singular line: `{x}`. -/
theorem IsSingLinePoint.isSingularLine_singleton (h : A.IsSingLinePoint x) :
    A.IsSingularLine {x} :=
  ⟨isConnected_singleton, singleton_subset_iff.2 h.1, fun _ hy => by rw [mem_singleton_iff.1 hy]; exact h⟩

/-- **An interaction is a singular point which is not a singular-line point.** -/
theorem isInteraction_iff : A.IsInteraction x ↔ x ∈ A.sing ∧ ¬ A.IsSingLinePoint x := by
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun hl => h {x} hl.isSingularLine_singleton rfl⟩
  · rintro ⟨hx, h⟩
    exact ⟨hx, fun ℓ hℓ hxℓ => h (hℓ.2.2 x hxℓ)⟩

/-- **The two types of singular points** (l.966): every point of `𝓛` is on a singular line or is
an interaction, and not both. -/
theorem isSingLinePoint_or_isInteraction (hx : x ∈ A.sing) :
    (A.IsSingLinePoint x ∨ A.IsInteraction x) ∧ ¬ (A.IsSingLinePoint x ∧ A.IsInteraction x) := by
  rw [isInteraction_iff]
  refine ⟨?_, fun ⟨h1, _, h2⟩ => h2 h1⟩
  by_cases h : A.IsSingLinePoint x
  · exact Or.inl h
  · exact Or.inr ⟨hx, h⟩

end SingularChartStructure

end SingLine

/-! ## 7. `e(𝔢(L))`: every singular point is on the singular line; no interaction -/

section Instances

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **Every point of the singular line of `e(𝔢(L))` is a singular-line point with link `𝔢(L)`**
(l.979–981), every `κ`, through the centring translation (`GX.GammaLinkCircle.DevData.centrePH`). -/
theorem GammaLinkCircle.DevData.isSingLinePointVia_singLine (κ s : ℝ) :
    haveI : Nonempty L := C.nonempty
    (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ :=
  ⟨Δ.centrePH κ s, Δ.centrePH_spec κ s⟩

/-- **Every singular point of `e(𝔢(L))` is a singular-line point.** -/
theorem GammaLinkCircle.DevData.isSingLinePoint_of_mem_sing (κ : ℝ) {x : Susp (BiSusp L)}
    (hx : x ∈ (Δ.liftedSusp.kSuspStructure κ).sing) :
    (Δ.liftedSusp.kSuspStructure κ).IsSingLinePoint x := by
  haveI : Nonempty L := C.nonempty
  refine ⟨hx, L, inferInstance, C, Δ, ?_⟩
  rw [Δ.kSuspStructure_sing_eq κ] at hx
  obtain ⟨s, rfl⟩ := hx
  exact Δ.isSingLinePointVia_singLine κ s

/-- **The singular set of `e(𝔢(L))` is a singular line.** -/
theorem GammaLinkCircle.DevData.isSingularLine_range (κ : ℝ) :
    haveI : Nonempty L := C.nonempty
    (Δ.liftedSusp.kSuspStructure κ).IsSingularLine (range (singLine L)) := by
  haveI : Nonempty L := C.nonempty
  refine ⟨isConnected_range (continuous_singLine L), ?_, fun x hx => ?_⟩
  · rw [Δ.kSuspStructure_sing_eq κ]
  · rw [← Δ.kSuspStructure_sing_eq κ] at hx
    exact Δ.isSingLinePoint_of_mem_sing κ hx

/-- **`e(𝔢(L))` has no interaction.** -/
theorem GammaLinkCircle.DevData.not_isInteraction (κ : ℝ) (x : Susp (BiSusp L)) :
    ¬ (Δ.liftedSusp.kSuspStructure κ).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  rintro ⟨hx, h⟩
  exact h (Δ.isSingLinePoint_of_mem_sing κ hx)

/-- **Instance (1): a Misner link.** There is a Misner circle `L` (of some chirality, at a point of
`dS²`) and developing data `Δ` such that for every `κ`, `e(𝔢(L))` is a singular κ-spacetime whose
singular set is the singular line `singLine`, every point of which is a singular-line point with
link `𝔢(L)`, and which has no interaction. -/
theorem exists_misner_singularLine :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (b : Bool) (Δ : C.DevData)
      (_ : Nonempty L), C.IsMisnerOf b ∧ ∀ κ : ℝ,
        IsSingularKSpacetime κ (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure κ) ∧
        (Δ.liftedSusp.kSuspStructure κ).sing = range (singLine L) ∧
        (Δ.liftedSusp.kSuspStructure κ).IsSingularLine (range (singLine L)) ∧
        (∀ s, (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ) ∧
        ∀ x, ¬ (Δ.liftedSusp.kSuspStructure κ).IsInteraction x := by
  obtain ⟨L, _, C, b, -, hb, -⟩ := exists_isMisnerOf (HS.base_mem (d := 2) (by norm_num)
    HSPiece.deSitter)
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  exact ⟨L, inferInstance, C, b, Δ, inferInstance, hb, fun κ => ⟨Δ.isSingularKSpacetime κ,
    Δ.kSuspStructure_sing_eq κ, Δ.isSingularLine_range κ, Δ.isSingLinePointVia_singLine κ,
    Δ.not_isInteraction κ⟩⟩

end Instances

/-! ## 8. `bbsrem:singular_ads_manifold_cone` -/

section Remark

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **`bbsrem:singular_ads_manifold_cone`** (l.1797–1809), every `κ` (DEC-214; AdS at `κ = −1`),
link of record DEC-234 (c): let `x` be a point of a time-like cone singularity of positive mass,
i.e. a singular-line point whose link `L_x` is `𝔢(L)` for an elliptic `(Γ_p, ℓ(p))`-circle `L`
(`p` time-like) of cone angle `θ < 2π`. Then the de Sitter part of `L_x` contains a simple closed
space-like geodesic, of length `θ`, every one has length `θ < 2π`, and all have the same image. -/
theorem SingularChartStructure.IsSingLinePointVia.simpleClosed_geodesic
    (_hx : A.IsSingLinePointVia x Δ) (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    (hθ : C.coneAngle < 2 * Real.pi) :
    (∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ C.coneAngle) ∧
    (∀ (γ γ' : ℝ → BiSusp L) (ℓ ℓ' : ℝ), Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ ℓ →
      Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ' ℓ' → range γ = range γ') ∧
    (∀ (γ : ℝ → BiSusp L) (ℓ : ℝ), Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ ℓ →
      ℓ = C.coneAngle ∧ ℓ < 2 * Real.pi) :=
  Δ.link_simpleClosed_geodesic hp hθ

/-- **The remark on `e(𝔢(L))`**: for an elliptic `L` of cone angle `θ < 2π`, at every point of the
singular line (every `κ`, AdS at `κ = −1`) the point is a singular-line point with link `𝔢(L)` and
every simple closed space-like geodesic of the de Sitter part of the link has length `θ < 2π`. -/
theorem GammaLinkCircle.DevData.remark_singLine (Δ : C.DevData) (κ : ℝ)
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) (hθ : C.coneAngle < 2 * Real.pi) (s : ℝ) :
    haveI : Nonempty L := C.nonempty
    (Δ.liftedSusp.kSuspStructure κ).IsSingLinePointVia (singLine L s) Δ ∧
      ∀ (γ : ℝ → BiSusp L) (ℓ : ℝ), Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ ℓ →
        ℓ = C.coneAngle ∧ ℓ < 2 * Real.pi :=
  ⟨Δ.isSingLinePointVia_singLine κ s,
    ((Δ.isSingLinePointVia_singLine κ s).simpleClosed_geodesic hp hθ).2.2⟩

/-- **Positivity is used**: at `κ = −1`, the elliptic `L` of cone angle `3π` (`GX.exists_singularAdS_elliptic`'s
circle, `GX.HSCheminsing.exists_mass_neg`): `e(𝔢(L))` is a singular AdS spacetime, every point of its
singular line is a singular-line point with link `𝔢(L)`, and the de Sitter part of the link has a
simple closed space-like geodesic of length `3π`, not `< 2π`. -/
theorem exists_singularAdS_elliptic_geodesic_three_pi :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (_ : Nonempty L), Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ C.coneAngle = 3 * Real.pi ∧
      IsSingularAdSSpacetime (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure (-1)) ∧
      (∀ s, (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePointVia (singLine L s) Δ) ∧
      ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ (3 * Real.pi) ∧
        ¬ (3 * Real.pi < 2 * Real.pi) := by
  obtain ⟨L, _, C, hp, hθ, -, -, -⟩ := HSCheminsing.exists_mass_neg minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp' : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hp ▸ minkQ_pole_neg
  obtain ⟨γ, hγ, -⟩ := Δ.exists_simpleClosed_equator hp'
  rw [hθ] at hγ
  exact ⟨L, inferInstance, C, Δ, inferInstance, hp', hθ, Δ.isSingularKSpacetime (-1),
    Δ.isSingLinePointVia_singLine (-1), γ, hγ, by nlinarith [Real.pi_pos]⟩

/-- **An elliptic circle of cone angle `π`** (positive mass) at every time-like `p`: the circle
`ℝ/⟨δ⟩` (lifted holonomy `δ`, a lift of the half-turn), as `GX.HSCheminsing.exists_mass_neg`
builds `ℝ/⟨δ³⟩`. -/
theorem exists_elliptic_pi {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) < 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      C.coneAngle = Real.pi := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p
  have hlt : ∀ x, x < (GTilde.delta ^ (1 : ℤ)) x := fun x => by
    rw [GTilde.delta_zpow_apply]; push_cast; linarith
  have hDf : ∀ x, linkCover p θ ((GTilde.delta ^ (1 : ℤ)) x) =
      gammaHalfTurn hp • linkCover p θ x := fun x => by
    rw [GTilde.delta_zpow_apply]
    have e : x + ((1 : ℤ) : ℝ) = x + 1 := by push_cast; ring
    rw [e, linkCover_add_one]
    apply Subtype.ext
    rw [gammaP_smul_def, coe_linRaySmul, GammaP.tangent_gammaHalfTurn hp, norm_neg,
      norm_raySphere, inv_one, one_smul, coe_neg_sphere]
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ :=
    exists_gammaLinkCircle_quotient_of_forall_lt p
      (isCoveringMap_linkCover p θ).isLocalHomeomorph hlt hDf
  have hD : (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E ψ (GTilde.delta ^ (1 : ℤ)) :=
    ⟨hE, hψc, hψm, hdev, hψf⟩
  refine ⟨L, inferInstance, GammaLinkCircle.mk p cs hcs hL, rfl, ?_⟩
  rw [GammaLinkCircle.coneAngle_eq (C := GammaLinkCircle.mk p cs hcs hL) hθ hD,
    GTilde.angle_delta_zpow]
  push_cast; ring

/-- **Instance (2), the remark at `κ = −1`**: an elliptic `L` (`p` the pole, time-like) of cone
angle `π < 2π` and developing data `Δ`; `e(𝔢(L))` is a singular AdS spacetime, and at every point
of its singular line, a singular-line point with link `𝔢(L)`, the de Sitter part of the link has a
simple closed space-like geodesic, and every one has length `π < 2π`. -/
theorem exists_singularAdS_elliptic_remark :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (_ : Nonempty L), Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ C.coneAngle = Real.pi ∧
      IsSingularAdSSpacetime (Susp (BiSusp L)) (Δ.liftedSusp.kSuspStructure (-1)) ∧
      (∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ Real.pi) ∧
      ∀ s, (Δ.liftedSusp.kSuspStructure (-1)).IsSingLinePointVia (singLine L s) Δ ∧
        ∀ (γ : ℝ → BiSusp L) (ℓ : ℝ), Δ.suspStructure.IsSimpleClosedSpacelikeGeodesic γ ℓ →
          ℓ = Real.pi ∧ ℓ < 2 * Real.pi := by
  obtain ⟨L, _, C, hp, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hp' : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hp ▸ minkQ_pole_neg
  have hθ2 : C.coneAngle < 2 * Real.pi := by rw [hθ]; linarith [Real.pi_pos]
  obtain ⟨γ, hγ, -⟩ := Δ.exists_simpleClosed_equator hp'
  rw [hθ] at hγ
  refine ⟨L, inferInstance, C, Δ, inferInstance, hp', hθ, Δ.isSingularKSpacetime (-1),
    ⟨γ, hγ⟩, fun s => ?_⟩
  obtain ⟨h1, h2⟩ := Δ.remark_singLine (-1) hp' hθ2 s
  exact ⟨h1, fun γ ℓ h => by obtain ⟨e1, e2⟩ := h2 γ ℓ h; exact ⟨e1.trans hθ, e2⟩⟩

end Remark

/-! ## 9. The rays through a singular-line point have the same link (l.979–982) -/

section Rays

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}
  {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **A singular point of the source of an isomorphism into `e(𝔢(L))` is a singular-line point with
link `𝔢(L)`**: it is sent into the singular line, and the centring translation moves it to the
vertex. -/
theorem SingularChartStructure.IsIso.isSingLinePointVia
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ) {x : M} (hx : x ∈ φ.source)
    (hxs : x ∈ A.sing) : A.IsSingLinePointVia x Δ := by
  haveI : Nonempty L := C.nonempty
  have hφx : φ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing := (hφ.1 x hx).2 hxs
  rw [Δ.kSuspStructure_sing_eq κ] at hφx
  obtain ⟨s, hs⟩ := hφx
  obtain ⟨hsrc, hO, hiso⟩ := Δ.centrePH_spec κ s
  refine ⟨φ.trans (Δ.centrePH κ s), ?_, ?_, hφ.trans hiso⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, by rw [mem_preimage, ← hs]; exact hsrc⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, ← hs]
    exact hO

/-- **l.980–982**: near a singular-line point `x` with link `𝔢(L)`, every singular point (the rays
of `U` over `p̄` and `−p̄`) is a singular-line point with the same link `𝔢(L)`. -/
theorem SingularChartStructure.IsSingLinePointVia.eventually {x : M}
    (h : A.IsSingLinePointVia x Δ) : ∀ᶠ y in 𝓝 x, y ∈ A.sing → A.IsSingLinePointVia y Δ := by
  obtain ⟨φ, hx, -, hφ⟩ := h
  filter_upwards [φ.open_source.mem_nhds hx] with y hy hys
  exact hφ.isSingLinePointVia hy hys

/-- **The interactions form a closed set** (half of l.989, « a discrete closed subset »; the
discreteness is not formalized here). -/
theorem SingularChartStructure.isClosed_setOf_isInteraction (A : SingularKStructure κ M) :
    IsClosed {x | A.IsInteraction x} := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
  simp only [mem_compl_iff, mem_setOf_eq, SingularChartStructure.isInteraction_iff, not_and,
    not_not] at hx
  by_cases hxs : x ∈ A.sing
  · obtain ⟨-, L', _, C', Δ', hv⟩ := hx hxs
    filter_upwards [hv.eventually] with y hy
    simp only [mem_compl_iff, mem_setOf_eq, SingularChartStructure.isInteraction_iff, not_and,
      not_not]
    exact fun hys => ⟨hys, L', inferInstance, C', Δ', hy hys⟩
  · filter_upwards [A.isOpen_compl_sing.mem_nhds hxs] with y hy
    simp only [mem_compl_iff, mem_setOf_eq, SingularChartStructure.isInteraction_iff, not_and,
      not_not]
    exact fun hys => absurd hys hy

/-- **A positive instance of an interaction**: the cone `e(HS²)` with `𝓛 = {p̄}` (the vertex
declared singular, DEC-252 (d); `GX.isSingularKSpacetimeCentred_hs2`), every `κ`. It is a singular
κ-spacetime and its vertex is an interaction: an isomorphism onto a neighbourhood of the vertex of
some `e(𝔢(L))` would send nearby points of the singular line of `e(𝔢(L))` back to singular points
other than the vertex, but the vertex is the only singular point. -/
theorem isInteraction_hs2_vertex (κ : ℝ) {x : Susp (HS 2)} (hx : x ∈ (Susp.O : Set (Susp (HS 2)))) :
    IsSingularKSpacetime κ (Susp (HS 2)) (LiftedSingularHSStructure.hs2.kSuspStructure κ) ∧
      (LiftedSingularHSStructure.hs2.kSuspStructure κ).IsInteraction x := by
  obtain ⟨hc, -, hsing⟩ := isSingularKSpacetimeCentred_hs2 κ
  refine ⟨hc.isSingularKSpacetime, ?_⟩
  rw [SingularChartStructure.isInteraction_iff, hsing]
  refine ⟨hx, ?_⟩
  rintro ⟨-, L, _, C, Δ, φ, hxs, hO, hφ⟩
  haveI : Nonempty L := C.nonempty
  have h0 : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    simp [singLine, Susp.O]
  have hφx : φ x = singLine L 0 := Susp.eq_of_mem_O hO h0
  have hT : ∀ᶠ s in 𝓝 (0 : ℝ), singLine L s ∈ φ.target :=
    (continuous_singLine L).continuousAt.preimage_mem_nhds
      (φ.open_target.mem_nhds (hφx ▸ φ.map_source hxs))
  obtain ⟨ε, hε, hεT⟩ := Metric.eventually_nhds_iff.1 hT
  have hs : singLine L (ε / 2) ∈ φ.target :=
    hεT (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith)
  set y := φ.symm (singLine L (ε / 2))
  have hy : y ∈ φ.source := φ.map_target hs
  have hφy : φ y = singLine L (ε / 2) := φ.right_inv hs
  have hys : y ∈ (LiftedSingularHSStructure.hs2.kSuspStructure κ).sing := by
    refine (hφ.1 y hy).1 ?_
    rw [hφy, Δ.kSuspStructure_sing_eq κ]
    exact mem_range_self _
  rw [hsing] at hys
  have hyx : y = x := Susp.eq_of_mem_O hys hx
  have := singLine_injective L (hφy.symm.trans ((congrArg φ hyx).trans hφx))
  linarith

end Rays

end GX
