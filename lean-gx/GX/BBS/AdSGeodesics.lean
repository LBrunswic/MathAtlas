import GX.BBS.AdSCover

/-!
# Geodesics, totally geodesic planes and the orthogonal (focal) geodesic of `AdS` as plane sections of the quadric `X₋₁`, their causal character, and the lifts of `G₋₁` to `ũAdS`

Target `T-bbs-ads-geodesics` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214; the
readings DEC-262 (a), DEC-263 (b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.414–424
(background prose, no ledger label), used by § 3.7 (l.1366–1384). No label is marked.

> The geodesics of $\AdS_{3,+}$ are the intersections between projective lines of $\R P^3$ and
> the interior of $Q$. Such a projective line is the projection of a 2-plane $P$ in $\R^{2,2}$.
> If $P$ is space-like, the geodesic is space-like. If $P$ is light-like (i.e. the restriction of
> $q_{2,2}$ on $P$ is degenerate) then the geodesic is light-like. Finally, if $P$ is time-like
> (i.e. contains a time-like direction) then the geodesic is time-like. (l.414–419)
>
> Similarly, totally geodesic planes are projections of 3-planes in $\R^{2,2}$. They can be
> space-like, light-like or time-like. (l.420–421)

0 `sorry`, standard axioms only; imports the strict `GX.BBS.AdSCover` only.

## Main declarations (every `d`, every `κ < 0` where stated; the paper's `AdS₃` is `κ = −1`, `d = 2`)

* **Definitions of record** (DEC-263 (b): the printed l.414 is the definition, the κ-layer
  carrying no metric tensor). `GX.kSection κ P = X_κ ∩ P`; **`GX.IsKGeodesic`** (a non-empty
  section by a 2-plane through `0`), **`GX.IsKTotGeodPlane`** (by a 3-plane). Types of a 2-plane,
  read off `F_κ = −q_{2,2}` on it: **`GX.IsKSpacelikePlane`** (indefinite),
  **`GX.IsKTimelikePlane`** (positive definite), **`GX.IsKDegenerate`** (degenerate, the
  printed light-like). Types of a 3-plane: **`GX.IsKSpacelikeTGPlane`** (every geodesic in it is
  space-like), **`GX.IsKTimelikeTGPlane`** (it contains a time-like geodesic), degenerate.
  `GX.kTangentAt κ p P = P ∩ p^⊥`, the tangent space of the section at `p`.
* **The geodesic's causal character is its tangent's** (`κ < 0`): `GX.kPlane_type_iff` — for
  `p ∈ X_κ ∩ P` and `0 ≠ v ∈ P ∩ p^⊥`, `P` is space-like / time-like / degenerate iff
  `kMetric κ v > 0 / < 0 / = 0`; **`GX.kPlane_trichotomy`** (exactly one);
  `GX.kSection_eq_conic` (`X_κ ∩ P = {a p + b v : a² + b² F_κ(v) = 1}`).
* **Totally geodesic planes** (`κ < 0`): `GX.kTGPlane_type_iff` — space-like iff the induced
  `kMetric` is positive definite on `H ∩ p^⊥` (Riemannian), time-like iff negative somewhere;
  **`GX.kTGPlane_trichotomy`** (exactly one of the three, for every subspace meeting `X_κ`);
  `GX.kSection_span_subset` (totally geodesic). Sylvester bounds for the signature `(2, d)`:
  `GX.finrank_le_of_kForm_nonpos`, `GX.finrank_le_two_of_kForm_nonneg`.
* **Consistency with `exp_κ`** (the geodesics through `p₀`). Every 2-plane through `p₀` is
  `GX.kSpan σ = span(p₀, (0, σ))`, `σ ≠ 0` (`GX.exists_eq_kSpan`); `exp_κ(sσ)` lies on it
  (`GX.kExp_mem_kSection_kSpan`); **`GX.kSection_kSpan`**: its section is the exponential curve
  `s ↦ exp_κ(sσ)` and its antipode (every `κ`, every `σ`), the curve alone iff `σ` is time-like
  (`GX.kSection_kSpan_eq_range_iff`, `κ < 0`); its type is `σ`'s (`GX.kSpan_type_iff`). At
  `κ = −1`: **`GX.isKGeodesic_iff_kGeod`** (the geodesics through `p₀` are
  `kGeod σ (ℝ) ∪ −kGeod σ (ℝ)`), `GX.kSection_kSpan_eq_range_kGeod` (time-like: `kGeod σ (ℝ)`).
* **The orthogonal (focal) geodesic** `X_κ ∩ P^⊥` (`GX.kPerp`, the `B_κ`-orthogonal;
  `GX.nondegenerate_kPolarBil`, `GX.finrank_kPerp`, `GX.kPerp_kPerp`; DEC-273 (a): not the conjugate geodesic `c₊`; its focal reading is proved at one point of the instance, `GX.adsConjDir_adsCentre_zero`, which is `adsNegLift '' c̃`, `GX.adsConjGeod` in `GX.BBS.AdSConjugate`): every point of `X_κ ∩ P^⊥` is
  orthogonal to every point of `c` (`GX.kPolar_eq_zero_of_mem_kSection_kPerp`); for a space-like
  2-plane `P`, `P ∩ P^⊥ = 0` (`GX.inf_kPerp_eq_bot`), **`P^⊥` is again space-like**
  (`GX.isKSpacelikePlane_kPerp`, `d ≥ 2`), `X_κ ∩ P^⊥` is exactly the set of points of `X_κ`
  orthogonal to `c` (`GX.kSection_kPerp_eq`), and at `d = 2` **`X_κ ∩ P^⊥` is a space-like geodesic**
  (`GX.isKGeodesic_kPerp`).
* **Lifts of `G₋₁` to `ũAdS`.** **`GX.exists_adsLift`**: every `g ∈ kGroup (−1) d` lifts to a
  homeomorphism `φ` of `AdSCover d` (`π ∘ φ = g • π`), a `(G₋₁, X₋₁)`-morphism, and every
  continuous lift of `g` is `φ ∘ adsDeck n` for a unique `n ∈ ℤ`; **`GX.adsLift_kRotElt_iff`**:
  the lifts of `kRotElt α` are exactly the `adsRotLift (α + 2πn)`.
* **Instances** (`κ = −1`, `d = 2`). `GX.adsInst_spacelike`: `c = X ∩ span(p₀, (0,(0,e₁)))`, the
  hyperbola `x₀² − y₁² = 1`, a space-like geodesic, whose orthogonal (focal) geodesic is
  `X ∩ span((0,(1,0)), (0,(0,e₂)))`, the hyperbola `t² − y₂² = 1`, both non-empty, every point
  of one orthogonal to every point of the other. `GX.adsInst_timelike`: `span(p₀, (0,(1,0)))` is
  time-like with section `kGeod (1,0) (ℝ)`. `GX.adsInst_lightlike`: `span(p₀, (0,(1,e₁)))` is
  degenerate. `GX.adsInst_spacelikeTG`: `X ∩ p₀^⊥` is a space-like totally geodesic plane (the
  plane separating the `𝒜_n`); `GX.adsInst_timelikeTG`: `X ∩ {y₂ = 0}` is a time-like one.

## Hypothesis checklist

| BBS | here |
|---|---|
| « geodesics … intersections between projective lines … and the interior of `Q` » (l.414) | ⚠ reading (DEC-263 (b), DEC-262 (a)): sections of the quadric `X₋₁` (the double cover of `AdS_{3,+}`) by 2-planes through `0`; a space-like or light-like section is two antipodal curves (`kSection_kSpan`), one geodesic of `AdS_{3,+}` |
| « If `P` is space-like … light-like (… degenerate) … time-like (i.e. contains a time-like direction) » (l.415–419) | ⚠ reading: the type of `P` is read off `F₋₁ = −q_{2,2}` restricted to `P` (indefinite / positive definite / degenerate), equivalently off the tangent `P ∩ p^⊥` (`kPlane_type_iff`); the printed parentheses are imprecise (finding: `exists_kForm_pos_of_mem_kSection`) |
| « totally geodesic planes are projections of 3-planes » (l.420) | ✓ `IsKTotGeodPlane`, every `d` |
| « They can be space-like, light-like or time-like » (l.420–421) | ✓ `kTGPlane_trichotomy` (exactly one), for every subspace meeting `X_κ`, `κ < 0` |
| space-like planes isometric to `ℍ²`, Klein models; time-like ones to `AdS₂` (l.421–424) | ✗ not formalized (no metric object; SCOPE (b)); only Riemannian / Lorentzian character (`kTGPlane_type_iff`) |
| `c₊` the conjugate of `c` (l.485–487, l.1366–1384) | ✗ not here: of record (DEC-273 (a), correcting DEC-266 (c)) `c̃₊ = adsNegLift '' c̃`, `GX.adsConjGeod` in `GX.BBS.AdSConjugate`; `X ∩ P^⊥` here is the orthogonal (focal) geodesic (DEC-273 (a); proved at one point of the instance), space-like, orthogonal to `c`, and determined by `c` (`kSection_kPerp_eq`); it has neither printed property of `c₊` (`GX.adsInstPerp_not_mem_adsChart`, `GX.adsInstPerp_not_subset_adsInstH1`) |
| the lifts of the isometries to `ũAdS` (target title) | ✓ `exists_adsLift`, unique up to `adsDeck` (through mathlib's lifting theorem for the simply connected cover, not `developing_theorem_of_simplyConnected`: SCOPE (c)) |

## SCOPE (disclosed)

* **(a) Quadric versus projective model** (DEC-262 (a)). `AdS_{3,+}` is not in the library; its
  geodesics are the images of the sections here under `±1`.
* **(b) Metric statements.** l.421–424 (`ℍ²`, Klein model, `AdS₂`) and the affine-chart
  statements l.426–439 are not formalized; neither is `Isom₀ = PSL(2,ℝ) × PSL(2,ℝ)`
  (l.401–410).
* **(c) The developing theorem.** `developing_theorem_of_simplyConnected` needs
  `IsAnalyticAction`, which `kGroup (−1) d` lacks (kb/0379); the lift is built from mathlib's
  `IsCoveringMap.existsUnique_continuousMap_lifts` on the simply connected `ũAdS`, and its
  `(G, X)`-morphism property from `isGXMorphism_of_comp_eq_smul_pullback`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Module Real

namespace GX

variable {d : ℕ}

/-! ## 0. The polar form as a bilinear form; expansions -/

/-- `B_κ` as a bilinear form on `ℝ × ℝ^{1,d}`. -/
def kPolarBil (κ : ℝ) (d : ℕ) : LinearMap.BilinForm ℝ (KAmb d) :=
  LinearMap.mk₂ ℝ (kPolar κ)
    (fun a b c => by
      simp only [kPolar, Causal.Flat.minkB, Prod.fst_add, Prod.snd_add, inner_add_left]; ring)
    (fun r a b => by
      simp only [kPolar, Causal.Flat.minkB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        real_inner_smul_left]; ring)
    (fun a b c => by
      simp only [kPolar, Causal.Flat.minkB, Prod.fst_add, Prod.snd_add, inner_add_right]; ring)
    (fun r a b => by
      simp only [kPolar, Causal.Flat.minkB, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        real_inner_smul_right]; ring)

@[simp] theorem kPolarBil_apply (κ : ℝ) (p q : KAmb d) : kPolarBil κ d p q = kPolar κ p q := rfl

theorem kForm_add_eq (κ : ℝ) (p q : KAmb d) :
    kForm κ (p + q) = kForm κ p + 2 * kPolar κ p q + kForm κ q := by
  have := kPolar_eq κ p q
  linarith

theorem kForm_smul_eq (κ c : ℝ) (p : KAmb d) : kForm κ (c • p) = c ^ 2 * kForm κ p := by
  simp only [kForm, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Causal.Flat.minkQ_smul]; ring

/-- `F_κ(a p + b v) = a² + b² F_κ(v)` when `F_κ(p) = 1` and `B_κ(p, v) = 0`. -/
theorem kForm_comb {κ : ℝ} {p v : KAmb d} (hp : kForm κ p = 1) (hv : kPolar κ p v = 0)
    (a b : ℝ) : kForm κ (a • p + b • v) = a ^ 2 + b ^ 2 * kForm κ v := by
  rw [kForm_add_eq, kForm_smul_eq, kForm_smul_eq, ← kPolarBil_apply, map_smul, map_smul,
    LinearMap.smul_apply, kPolarBil_apply, hv, hp]
  simp

theorem kPolar_lin_left (κ a b : ℝ) (p v w : KAmb d) :
    kPolar κ (a • p + b • v) w = a * kPolar κ p w + b * kPolar κ v w := by
  rw [← kPolarBil_apply, map_add, map_smul, map_smul]; simp

theorem kPolar_lin_right (κ a b : ℝ) (p v w : KAmb d) :
    kPolar κ w (a • p + b • v) = a * kPolar κ w p + b * kPolar κ w v := by
  rw [kPolar_comm, kPolar_lin_left, kPolar_comm κ p, kPolar_comm κ v]

theorem kForm_zero_eq (κ : ℝ) : kForm κ (0 : KAmb d) = 0 := by
  simp [kForm, Causal.Flat.minkQ]

theorem ne_zero_of_kForm_eq_one {κ : ℝ} {p : KAmb d} (hp : kForm κ p = 1) : p ≠ 0 := by
  rintro rfl; rw [kForm_zero_eq] at hp; exact zero_ne_one hp

/-- For `κ < 0` the metric of `X_κ` and `F_κ` have opposite signs on vectors. -/
theorem kMetric_sign {κ : ℝ} (hκ : κ < 0) (v : KAmb d) :
    (0 < kMetric κ v ↔ kForm κ v < 0) ∧ (kMetric κ v < 0 ↔ 0 < kForm κ v) ∧
      (kMetric κ v = 0 ↔ kForm κ v = 0) := by
  have hm := kappa_mul_kMetric hκ.ne v
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hm]; exact mul_neg_of_neg_of_pos hκ h
  · by_contra h'; push Not at h'; nlinarith
  · rw [← hm]; exact mul_pos_of_neg_of_neg hκ h
  · by_contra h'; push Not at h'; nlinarith
  · rw [← hm, h, mul_zero]
  · rw [← hm] at h; exact (mul_eq_zero.1 h).resolve_left hκ.ne

/-! ## 1. Plane sections of the quadric -/

/-- **The section** `X_κ ∩ P` of the quadric by a linear subspace `P`. -/
def kSection (κ : ℝ) (P : Submodule ℝ (KAmb d)) : Set (KAmb d) := kModel κ d ∩ P

/-- **A geodesic of `X_κ`** (l.413, DEC-263 (b)): a non-empty section by a 2-plane through `0`. -/
def IsKGeodesic (κ : ℝ) (c : Set (KAmb d)) : Prop :=
  ∃ P : Submodule ℝ (KAmb d), finrank ℝ P = 2 ∧ (kSection κ P).Nonempty ∧ c = kSection κ P

/-- **A totally geodesic plane of `X_κ`** (l.420, DEC-263 (b)): a non-empty section by a
3-plane through `0`. -/
def IsKTotGeodPlane (κ : ℝ) (S : Set (KAmb d)) : Prop :=
  ∃ H : Submodule ℝ (KAmb d), finrank ℝ H = 3 ∧ (kSection κ H).Nonempty ∧ S = kSection κ H

/-- **A space-like 2-plane**: `F_κ` indefinite on `P` (the paper's `q_{2,2} = −F₋₁`). -/
def IsKSpacelikePlane (κ : ℝ) (P : Submodule ℝ (KAmb d)) : Prop :=
  (∃ u ∈ P, 0 < kForm κ u) ∧ ∃ v ∈ P, kForm κ v < 0

/-- **A time-like 2-plane**: `F_κ` positive definite on `P`. -/
def IsKTimelikePlane (κ : ℝ) (P : Submodule ℝ (KAmb d)) : Prop :=
  ∀ v ∈ P, v ≠ 0 → 0 < kForm κ v

/-- **A light-like (degenerate) subspace**: `B_κ` restricted to `P` has a non-zero kernel. -/
def IsKDegenerate (κ : ℝ) (P : Submodule ℝ (KAmb d)) : Prop :=
  ∃ v ∈ P, v ≠ 0 ∧ ∀ w ∈ P, kPolar κ v w = 0

/-- **The tangent space at `p` of a section**: `P ∩ p^⊥`. -/
def kTangentAt (κ : ℝ) (p : KAmb d) (P : Submodule ℝ (KAmb d)) : Submodule ℝ (KAmb d) :=
  P ⊓ LinearMap.ker (kPolarBil κ d p)

theorem mem_kTangentAt {κ : ℝ} {p v : KAmb d} {P : Submodule ℝ (KAmb d)} :
    v ∈ kTangentAt κ p P ↔ v ∈ P ∧ kPolar κ p v = 0 := by
  simp [kTangentAt]

/-- The decomposition `w = B(p, w) p + (w − B(p, w) p)` along `p` and `P ∩ p^⊥`. -/
theorem sub_mem_kTangentAt {κ : ℝ} {p w : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hp : kForm κ p = 1) (hpP : p ∈ P) (hw : w ∈ P) :
    w - kPolar κ p w • p ∈ kTangentAt κ p P := by
  refine mem_kTangentAt.2 ⟨P.sub_mem hw (P.smul_mem _ hpP), ?_⟩
  rw [← kPolarBil_apply, map_sub, map_smul, kPolarBil_apply, kPolarBil_apply, kPolar_self, hp]
  simp

/-- **`dim (P ∩ p^⊥) = dim P − 1`**. -/
theorem finrank_kTangentAt {κ : ℝ} {p : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hp : kForm κ p = 1) (hpP : p ∈ P) :
    finrank ℝ (kTangentAt κ p P) + 1 = finrank ℝ P := by
  set T := kTangentAt κ p P
  have hsup : Submodule.span ℝ {p} ⊔ T = P := by
    apply le_antisymm
    · exact sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hpP) inf_le_left
    · intro w hw
      rw [show w = kPolar κ p w • p + (w - kPolar κ p w • p) by abel]
      exact Submodule.add_mem_sup
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self p)) (sub_mem_kTangentAt hp hpP hw)
  have hinf : Submodule.span ℝ {p} ⊓ T = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro w ⟨hw1, hw2⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw1
    have := (mem_kTangentAt.1 hw2).2
    rw [← kPolarBil_apply, map_smul, kPolarBil_apply, kPolar_self, hp] at this
    simp only [smul_eq_mul, mul_one] at this
    simp [this]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span ℝ {p}) T
  rw [hsup, hinf, finrank_bot, finrank_span_singleton (ne_zero_of_kForm_eq_one hp)] at this
  omega

/-- A non-zero tangent vector spans the tangent line of a 2-plane. -/
theorem exists_smul_of_mem_kTangentAt {κ : ℝ} {p v w : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hp : kForm κ p = 1) (hpP : p ∈ P) (hv : v ∈ kTangentAt κ p P)
    (hv0 : v ≠ 0) (hw : w ∈ kTangentAt κ p P) : ∃ c : ℝ, w = c • v := by
  have h1 : finrank ℝ (kTangentAt κ p P) = 1 := by
    have := finrank_kTangentAt hp hpP; omega
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hv⟩ : kTangentAt κ p P)
    (by simpa using hv0)).1 h1 ⟨w, hw⟩
  exact ⟨c, by have := congrArg Subtype.val hc; simpa using this.symm⟩

/-- Every point of a 2-plane through `p` is `a p + b v`, `v` a non-zero tangent vector. -/
theorem exists_comb_of_mem {κ : ℝ} {p v w : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hp : kForm κ p = 1) (hpP : p ∈ P) (hv : v ∈ kTangentAt κ p P)
    (hv0 : v ≠ 0) (hw : w ∈ P) : ∃ a b : ℝ, w = a • p + b • v := by
  obtain ⟨c, hc⟩ := exists_smul_of_mem_kTangentAt hP hp hpP hv hv0 (sub_mem_kTangentAt hp hpP hw)
  exact ⟨kPolar κ p w, c, by rw [← hc]; abel⟩

/-- A 2-plane through a point of `X_κ` has a non-zero tangent vector there. -/
theorem exists_ne_zero_mem_kTangentAt {κ : ℝ} {p : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hp : kForm κ p = 1) (hpP : p ∈ P) :
    ∃ v ∈ kTangentAt κ p P, v ≠ 0 := by
  have h1 : finrank ℝ (kTangentAt κ p P) = 1 := by
    have := finrank_kTangentAt hp hpP; omega
  have hne : kTangentAt κ p P ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at h1; exact zero_ne_one h1
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

/-- **The causal character of a geodesic** (l.414–419), `κ < 0`: for a 2-plane `P` through
`p ∈ X_κ` and a non-zero tangent vector `v ∈ P ∩ p^⊥`, `P` is space-like (`F_κ` indefinite),
time-like (positive definite) or light-like (degenerate) according as the metric
`kMetric κ v` of the geodesic's tangent is `> 0`, `< 0`, `= 0`. -/
theorem kPlane_type_iff {κ : ℝ} (hκ : κ < 0) {p v : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hp : p ∈ kSection κ P) (hv : v ∈ kTangentAt κ p P) (hv0 : v ≠ 0) :
    (IsKSpacelikePlane κ P ↔ 0 < kMetric κ v) ∧ (IsKTimelikePlane κ P ↔ kMetric κ v < 0) ∧
      (IsKDegenerate κ P ↔ kMetric κ v = 0) := by
  have hF : kForm κ p = 1 := hp.1
  obtain ⟨hvP, hpv⟩ := mem_kTangentAt.1 hv
  have hvp : kPolar κ v p = 0 := by rw [kPolar_comm]; exact hpv
  have hc : ∀ w ∈ P, ∃ a b : ℝ, w = a • p + b • v := fun w hw =>
    exists_comb_of_mem hP hF hp.2 hv hv0 hw
  have hq := kForm_comb hF hpv
  obtain ⟨s1, s2, s3⟩ := kMetric_sign hκ v
  rw [s1, s2, s3]
  refine ⟨⟨fun ⟨_, w, hw, hneg⟩ => ?_, fun h => ⟨⟨p, hp.2, by rw [hF]; norm_num⟩, v, hvP, h⟩⟩,
    ⟨fun h => h v hvP hv0, fun h w hw hw0 => ?_⟩, ⟨fun ⟨n, hn, hn0, hker⟩ => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, b, rfl⟩ := hc w hw
    rw [hq] at hneg
    by_contra h'; push Not at h'
    nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg b) h']
  · obtain ⟨a, b, rfl⟩ := hc w hw
    rw [hq]
    by_contra hle; push Not at hle
    have ha : a ^ 2 = 0 := by nlinarith [sq_nonneg a, mul_nonneg (sq_nonneg b) h.le]
    have hb : b ^ 2 = 0 := by
      have : b ^ 2 * kForm κ v = 0 := by nlinarith [mul_nonneg (sq_nonneg b) h.le]
      exact (mul_eq_zero.1 this).resolve_right h.ne'
    apply hw0
    rw [pow_eq_zero_iff two_ne_zero] at ha hb
    simp [ha, hb]
  · obtain ⟨a, b, rfl⟩ := hc n hn
    have h1 := hker p hp.2
    rw [kPolar_lin_left, kPolar_self, hF, hvp] at h1
    have ha : a = 0 := by linarith
    have h2 := hker v hvP
    rw [kPolar_lin_left, kPolar_self, hpv, ha] at h2
    have hb : b ≠ 0 := by rintro rfl; apply hn0; simp [ha]
    have : b * kForm κ v = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hb
  · refine ⟨v, hvP, hv0, fun w hw => ?_⟩
    obtain ⟨a, b, rfl⟩ := hc w hw
    rw [kPolar_lin_right, kPolar_self, hvp, h]; ring

/-- **The geodesic as a conic**: `X_κ ∩ P = {a p + b v : a² + b² F_κ(v) = 1}`. -/
theorem kSection_eq_conic {κ : ℝ} {p v : KAmb d} {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hp : p ∈ kSection κ P) (hv : v ∈ kTangentAt κ p P) (hv0 : v ≠ 0) :
    kSection κ P = {q | ∃ a b : ℝ, q = a • p + b • v ∧ a ^ 2 + b ^ 2 * kForm κ v = 1} := by
  have hF : kForm κ p = 1 := hp.1
  obtain ⟨hvP, hpv⟩ := mem_kTangentAt.1 hv
  ext q
  constructor
  · rintro ⟨hq1, hq2⟩
    obtain ⟨a, b, rfl⟩ := exists_comb_of_mem hP hF hp.2 hv hv0 hq2
    exact ⟨a, b, rfl, by rw [← kForm_comb hF hpv]; exact hq1⟩
  · rintro ⟨a, b, rfl, h⟩
    exact ⟨by show kForm κ _ = 1; rw [kForm_comb hF hpv]; exact h,
      P.add_mem (P.smul_mem _ hp.2) (P.smul_mem _ hvP)⟩

/-- **Trichotomy**: a 2-plane meeting `X_κ` (`κ < 0`) is exactly one of space-like, time-like,
light-like. -/
theorem kPlane_trichotomy {κ : ℝ} (hκ : κ < 0) {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (hne : (kSection κ P).Nonempty) :
    (IsKSpacelikePlane κ P ∨ IsKTimelikePlane κ P ∨ IsKDegenerate κ P) ∧
      ¬ (IsKSpacelikePlane κ P ∧ IsKTimelikePlane κ P) ∧
      ¬ (IsKSpacelikePlane κ P ∧ IsKDegenerate κ P) ∧
      ¬ (IsKTimelikePlane κ P ∧ IsKDegenerate κ P) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_kTangentAt hP hp.1 hp.2
  obtain ⟨h1, h2, h3⟩ := kPlane_type_iff hκ hP hp hv hv0
  rw [h1, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases lt_trichotomy (kMetric κ v) 0 with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl h
  · rintro ⟨a, b⟩; linarith
  · rintro ⟨a, b⟩; linarith
  · rintro ⟨a, b⟩; linarith

/-- **The printed parenthesis of l.418 is imprecise as printed** (vacuous) (« time-like (i.e. contains a time-like
direction) »): every subspace meeting `X_κ` contains a `q_{2,2}`-time-like vector (`F_κ > 0`), the
point itself; and none is `q_{2,2}`-space-like (`F_κ < 0` on its non-zero vectors). -/
theorem exists_kForm_pos_of_mem_kSection {κ : ℝ} {P : Submodule ℝ (KAmb d)} {p : KAmb d}
    (hp : p ∈ kSection κ P) :
    (∃ u ∈ P, 0 < kForm κ u) ∧ ¬ ∀ v ∈ P, v ≠ 0 → kForm κ v < 0 := by
  have hF : kForm κ p = 1 := hp.1
  refine ⟨⟨p, hp.2, by rw [hF]; norm_num⟩, fun h => ?_⟩
  have := h p hp.2 (ne_zero_of_kForm_eq_one hF)
  rw [hF] at this; norm_num at this

/-! ## 2. Sylvester bounds for `F_κ`, `κ < 0` (signature `(2, d)`) -/

theorem finrank_kAmb : finrank ℝ (KAmb d) = d + 2 := by
  simp [Module.finrank_prod, finrank_euclideanSpace]; omega

/-- Two vectors of `KAmb d` with the same three components are equal. -/
theorem kAmb_ext {v w : KAmb d} (h1 : v.1 = w.1) (h2 : v.2.1 = w.2.1) (h3 : v.2.2 = w.2.2) :
    v = w :=
  Prod.ext h1 (Prod.ext h2 h3)

/-- Two subspaces whose dimensions add up beyond `d + 2` meet non-trivially. -/
theorem exists_ne_zero_mem_inf {S W : Submodule ℝ (KAmb d)}
    (h : d + 2 < finrank ℝ S + finrank ℝ W) : ∃ v, v ∈ S ∧ v ∈ W ∧ v ≠ 0 := by
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq S W
  have hle := Submodule.finrank_le (S ⊔ W)
  rw [finrank_kAmb] at hle
  have hne : S ⊓ W ≠ ⊥ := by intro h'; rw [h', finrank_bot] at hsum; omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨v, hv.1, hv.2, hv0⟩

/-- A subspace on which `F_κ ≤ 0` has dimension `≤ d`. -/
theorem finrank_le_of_kForm_nonpos {κ : ℝ} (hκ : κ < 0) {S : Submodule ℝ (KAmb d)}
    (h : ∀ v ∈ S, kForm κ v ≤ 0) : finrank ℝ S ≤ d := by
  let f : KAmb d →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp (LinearMap.snd ℝ ℝ (Causal.Minkowski d))
  have hW : 2 ≤ finrank ℝ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_euclideanSpace, Fintype.card_fin] at h2
    rw [finrank_kAmb] at h1; omega
  by_contra hlt; push Not at hlt
  obtain ⟨v, hvS, hvW, hv0⟩ := exists_ne_zero_mem_inf (S := S) (W := LinearMap.ker f) (by omega)
  have h3 : v.2.2 = 0 := hvW
  have hF := h v hvS
  simp only [kForm, Causal.Flat.minkQ, h3, norm_zero] at hF
  have hk := mul_nonneg (neg_nonneg.2 hκ.le) (sq_nonneg v.2.1)
  have ha : v.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1]
  have hb : (-κ) * v.2.1 ^ 2 = 0 := by nlinarith [sq_nonneg v.1]
  rw [pow_eq_zero_iff two_ne_zero] at ha
  have hb := pow_eq_zero_iff (n := 2) two_ne_zero |>.1 ((mul_eq_zero.1 hb).resolve_left
    (neg_ne_zero.2 hκ.ne))
  exact hv0 (kAmb_ext ha hb h3)

/-- A subspace on which `F_κ ≥ 0` has dimension `≤ 2`. -/
theorem finrank_le_two_of_kForm_nonneg {κ : ℝ} (hκ : κ < 0) {S : Submodule ℝ (KAmb d)}
    (h : ∀ v ∈ S, 0 ≤ kForm κ v) : finrank ℝ S ≤ 2 := by
  let f : KAmb d →ₗ[ℝ] ℝ × ℝ := (LinearMap.fst ℝ ℝ (Causal.Minkowski d)).prod
    ((LinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin d))).comp (LinearMap.snd ℝ ℝ (Causal.Minkowski d)))
  have hW : d ≤ finrank ℝ (LinearMap.ker f) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    have h2 := Submodule.finrank_le (LinearMap.range f)
    simp only [Module.finrank_prod, Module.finrank_self] at h2
    rw [finrank_kAmb] at h1; omega
  by_contra hlt; push Not at hlt
  obtain ⟨v, hvS, hvW, hv0⟩ := exists_ne_zero_mem_inf (S := S) (W := LinearMap.ker f) (by omega)
  have hvW' : (v.1, v.2.1) = (0, 0) := hvW
  simp only [Prod.mk.injEq] at hvW'
  have hF := h v hvS
  simp only [kForm, Causal.Flat.minkQ, hvW'.1, hvW'.2] at hF
  have hc : ‖v.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v.2.2‖]
  have h3 : v.2.2 = 0 := by simpa using hc
  exact hv0 (kAmb_ext hvW'.1 hvW'.2 h3)

/-! ### Tools: tangent vectors, spans, normalisation -/

/-- A subspace of dimension `≥ 2` has a non-zero vector `B_κ`-orthogonal to any given `p`. -/
theorem exists_ne_zero_mem_kPolar_ker (κ : ℝ) (p : KAmb d) {P : Submodule ℝ (KAmb d)}
    (hP : 2 ≤ finrank ℝ P) : ∃ w ∈ P, w ≠ 0 ∧ kPolar κ p w = 0 := by
  have hK : d + 1 ≤ finrank ℝ (LinearMap.ker (kPolarBil κ d p)) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (kPolarBil κ d p)
    have h2 := Submodule.finrank_le (LinearMap.range (kPolarBil κ d p))
    rw [Module.finrank_self] at h2
    rw [finrank_kAmb] at h1; omega
  obtain ⟨w, hwP, hwK, hw0⟩ :=
    exists_ne_zero_mem_inf (S := P) (W := LinearMap.ker (kPolarBil κ d p)) (by omega)
  exact ⟨w, hwP, hw0, by simpa using LinearMap.mem_ker.1 hwK⟩

/-- Adding a vector outside a subspace raises its dimension by one. -/
theorem finrank_sup_span_singleton {S : Submodule ℝ (KAmb d)} {n : KAmb d} (hn : n ∉ S) :
    finrank ℝ ↥(S ⊔ Submodule.span ℝ {n}) = finrank ℝ S + 1 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact hn S.zero_mem
  have hinf : S ⊓ Submodule.span ℝ {n} = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hxS, hxn⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hxn
    by_cases hc : c = 0
    · simp [hc]
    · exact absurd (by simpa [smul_smul, inv_mul_cancel₀ hc] using S.smul_mem c⁻¹ hxS) hn
  have := Submodule.finrank_sup_add_finrank_inf_eq S (Submodule.span ℝ {n})
  rw [hinf, finrank_bot, finrank_span_singleton hn0] at this
  omega

theorem mem_sup_span_singleton {S : Submodule ℝ (KAmb d)} {n x : KAmb d}
    (hx : x ∈ S ⊔ Submodule.span ℝ {n}) : ∃ w ∈ S, ∃ c : ℝ, x = w + c • n := by
  obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.1 hx
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  exact ⟨w, hw, c, rfl⟩

theorem kForm_add_smul_of_orth {κ : ℝ} {w n : KAmb d} (h : kPolar κ w n = 0) (c : ℝ) :
    kForm κ (w + c • n) = kForm κ w + c ^ 2 * kForm κ n := by
  rw [kForm_add_eq, kForm_smul_eq, ← kPolarBil_apply, map_smul, kPolarBil_apply, h]; ring

/-- `span(p, v)` for `F_κ(p) = 1`, `v ⊥ p`, `v ≠ 0`, is a 2-plane. -/
theorem finrank_span_pair_of_orth {κ : ℝ} {p v : KAmb d} (hp : kForm κ p = 1)
    (hv : kPolar κ p v = 0) (hv0 : v ≠ 0) : finrank ℝ ↥(Submodule.span ℝ {p, v}) = 2 := by
  have hpv : p ∉ Submodule.span ℝ {v} := by
    intro h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 h
    have h1 : kPolar κ (c • v) v = c * kForm κ v := by
      rw [← kPolarBil_apply, map_smul, LinearMap.smul_apply, kPolarBil_apply, kPolar_self,
        smul_eq_mul]
    rw [h1] at hv
    rw [kForm_smul_eq] at hp
    have : c ^ 2 * kForm κ v = 0 := by rw [sq, mul_assoc, hv, mul_zero]
    rw [this] at hp; exact zero_ne_one hp
  rw [Submodule.span_insert, sup_comm, finrank_sup_span_singleton hpv,
    finrank_span_singleton hv0]

theorem mem_kTangentAt_span_pair {κ : ℝ} {p v : KAmb d} (hv : kPolar κ p v = 0) :
    v ∈ kTangentAt κ p (Submodule.span ℝ {p, v}) :=
  mem_kTangentAt.2 ⟨Submodule.subset_span (by simp), hv⟩

theorem kBase_mem_kSection_span {κ : ℝ} {p v : KAmb d} (hp : kForm κ p = 1) :
    p ∈ kSection κ (Submodule.span ℝ {p, v}) :=
  ⟨hp, Submodule.subset_span (by simp)⟩

theorem span_pair_le {p v : KAmb d} {H : Submodule ℝ (KAmb d)} (hp : p ∈ H) (hv : v ∈ H) :
    Submodule.span ℝ {p, v} ≤ H :=
  Submodule.span_le.2 (insert_subset hp (singleton_subset_iff.2 hv))

/-- A vector with `F_κ > 0`, normalised, lies on the section. -/
theorem smul_mem_kSection_of_pos {κ : ℝ} {P : Submodule ℝ (KAmb d)} {u : KAmb d} (hu : u ∈ P)
    (h : 0 < kForm κ u) : (√(kForm κ u))⁻¹ • u ∈ kSection κ P := by
  refine ⟨?_, P.smul_mem _ hu⟩
  show kForm κ _ = 1
  rw [kForm_smul_eq, inv_pow, Real.sq_sqrt h.le, inv_mul_cancel₀ h.ne']

theorem kMetric_zero (κ : ℝ) : kMetric κ (0 : KAmb d) = 0 := by
  simp [kMetric, Causal.Flat.minkQ]

/-! ## 3. Totally geodesic planes -/

/-- **A space-like totally geodesic plane**: every geodesic in it is space-like. -/
def IsKSpacelikeTGPlane (κ : ℝ) (H : Submodule ℝ (KAmb d)) : Prop :=
  ∀ P : Submodule ℝ (KAmb d), P ≤ H → finrank ℝ P = 2 → (kSection κ P).Nonempty →
    IsKSpacelikePlane κ P

/-- **A time-like totally geodesic plane**: it contains a time-like geodesic. -/
def IsKTimelikeTGPlane (κ : ℝ) (H : Submodule ℝ (KAmb d)) : Prop :=
  ∃ P : Submodule ℝ (KAmb d), P ≤ H ∧ finrank ℝ P = 2 ∧ IsKTimelikePlane κ P

/-- **Pointwise reading of the types of a 3-plane** (`κ < 0`): at any `p ∈ X_κ ∩ H`, `H` is
space-like iff its induced metric `kMetric κ` is positive definite on `H ∩ p^⊥` (Riemannian), and
time-like iff it takes a negative value there. -/
theorem kTGPlane_type_iff {κ : ℝ} (hκ : κ < 0) {p : KAmb d} {H : Submodule ℝ (KAmb d)}
    (hp : p ∈ kSection κ H) :
    (IsKSpacelikeTGPlane κ H ↔ ∀ v ∈ kTangentAt κ p H, v ≠ 0 → 0 < kMetric κ v) ∧
      (IsKTimelikeTGPlane κ H ↔ ∃ v ∈ kTangentAt κ p H, kMetric κ v < 0) := by
  have hF : kForm κ p = 1 := hp.1
  refine ⟨⟨fun h v hv hv0 => ?_, fun h P hPH hP2 ⟨q, hq⟩ => ?_⟩,
    ⟨fun ⟨P, hPH, hP2, hpos⟩ => ?_, fun ⟨v, hv, hneg⟩ => ?_⟩⟩
  · obtain ⟨hvH, hpv⟩ := mem_kTangentAt.1 hv
    have hP2 := finrank_span_pair_of_orth hF hpv hv0
    have hsp := h _ (span_pair_le hp.2 hvH) hP2 ⟨p, kBase_mem_kSection_span hF⟩
    exact ((kPlane_type_iff hκ hP2 (kBase_mem_kSection_span hF)
      (mem_kTangentAt_span_pair hpv) hv0).1).1 hsp
  · obtain ⟨w, hwP, hw0, hpw⟩ := exists_ne_zero_mem_kPolar_ker κ p (P := P) hP2.ge
    have := h w (mem_kTangentAt.2 ⟨hPH hwP, hpw⟩) hw0
    exact ⟨⟨q, hq.2, by rw [show kForm κ q = 1 from hq.1]; norm_num⟩, w, hwP,
      ((kMetric_sign hκ w).1).1 this⟩
  · obtain ⟨w, hwP, hw0, hpw⟩ := exists_ne_zero_mem_kPolar_ker κ p (P := P) hP2.ge
    exact ⟨w, mem_kTangentAt.2 ⟨hPH hwP, hpw⟩, ((kMetric_sign hκ w).2.1).2 (hpos w hwP hw0)⟩
  · obtain ⟨hvH, hpv⟩ := mem_kTangentAt.1 hv
    have hv0 : v ≠ 0 := by rintro rfl; rw [kMetric_zero] at hneg; exact lt_irrefl _ hneg
    have hP2 := finrank_span_pair_of_orth hF hpv hv0
    refine ⟨_, span_pair_le hp.2 hvH, hP2, ?_⟩
    exact ((kPlane_type_iff hκ hP2 (kBase_mem_kSection_span hF)
      (mem_kTangentAt_span_pair hpv) hv0).2.1).2 hneg

/-- **Trichotomy for totally geodesic planes** (l.420–421, « They can be space-like, light-like or
time-like »): exactly one. -/
theorem kTGPlane_trichotomy {κ : ℝ} (hκ : κ < 0) {H : Submodule ℝ (KAmb d)}
    (hne : (kSection κ H).Nonempty) :
    (IsKSpacelikeTGPlane κ H ∨ IsKTimelikeTGPlane κ H ∨ IsKDegenerate κ H) ∧
      ¬ (IsKSpacelikeTGPlane κ H ∧ IsKTimelikeTGPlane κ H) ∧
      ¬ (IsKSpacelikeTGPlane κ H ∧ IsKDegenerate κ H) ∧
      ¬ (IsKTimelikeTGPlane κ H ∧ IsKDegenerate κ H) := by
  obtain ⟨p, hp⟩ := hne
  have hF : kForm κ p = 1 := hp.1
  obtain ⟨hS, hT⟩ := kTGPlane_type_iff hκ hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases ht : ∃ v ∈ kTangentAt κ p H, kMetric κ v < 0
    · exact Or.inr (Or.inl (hT.2 ht))
    push Not at ht
    by_cases hs : ∀ v ∈ kTangentAt κ p H, v ≠ 0 → 0 < kMetric κ v
    · exact Or.inl (hS.2 hs)
    push Not at hs
    obtain ⟨n, hn, hn0, hnle⟩ := hs
    obtain ⟨hnH, hpn⟩ := mem_kTangentAt.1 hn
    have hn0' : kForm κ n = 0 :=
      ((kMetric_sign hκ n).2.2).1 (le_antisymm hnle (ht n hn))
    have hnF : ∀ t ∈ kTangentAt κ p H, kForm κ t ≤ 0 := fun t ht' => by
      have := ht t ht'
      rcases this.lt_or_eq with h | h
      · exact (((kMetric_sign hκ t).1).1 h).le
      · exact (((kMetric_sign hκ t).2.2).1 h.symm).le
    have hnt : ∀ t ∈ kTangentAt κ p H, kPolar κ n t = 0 := by
      intro t htT
      set b := kPolar κ n t
      set c := kForm κ t
      have hc : c ≤ 0 := hnF t htT
      have h1c : 0 < 1 - c := by linarith
      set u := b / (1 - c)
      have hmem : n + u • t ∈ kTangentAt κ p H :=
        (kTangentAt κ p H).add_mem hn ((kTangentAt κ p H).smul_mem u htT)
      have hle := hnF _ hmem
      rw [kForm_add_eq, kForm_smul_eq, ← kPolarBil_apply, map_smul, kPolarBil_apply, hn0',
        smul_eq_mul] at hle
      have hkey : b ^ 2 * (2 - c) = (0 + 2 * (u * b) + u ^ 2 * c) * (1 - c) ^ 2 := by
        simp only [u]; field_simp; ring
      have hneg : b ^ 2 * (2 - c) ≤ 0 := by
        rw [hkey]; exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
      have : b ^ 2 ≤ 0 := by nlinarith [sq_nonneg b]
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg b))
    refine Or.inr (Or.inr ⟨n, hnH, hn0, fun w hw => ?_⟩)
    have ht' := sub_mem_kTangentAt hF hp.2 hw
    have hw' : w = kPolar κ p w • p + (1 : ℝ) • (w - kPolar κ p w • p) := by
      rw [one_smul]; abel
    rw [hw', kPolar_lin_right, hnt _ ht', kPolar_comm κ n p, hpn]; ring
  · rintro ⟨hs, ht⟩
    obtain ⟨v, hv, hneg⟩ := hT.1 ht
    have hv0 : v ≠ 0 := by rintro rfl; rw [kMetric_zero] at hneg; exact lt_irrefl _ hneg
    exact lt_asymm hneg (hS.1 hs v hv hv0)
  · rintro ⟨hs, n, hnH, hn0, hker⟩
    have hn : n ∈ kTangentAt κ p H := mem_kTangentAt.2 ⟨hnH, by rw [kPolar_comm]; exact hker p hp.2⟩
    have h1 := ((kMetric_sign hκ n).1).1 (hS.1 hs n hn hn0)
    rw [← kPolar_self, hker n hnH] at h1
    exact lt_irrefl _ h1
  · rintro ⟨⟨P, hPH, hP2, hpos⟩, n, hnH, hn0, hker⟩
    have hnn : kForm κ n = 0 := by rw [← kPolar_self]; exact hker n hnH
    have hnP : n ∉ P := fun h => by have := hpos n h hn0; rw [hnn] at this; exact lt_irrefl _ this
    have h3 := finrank_sup_span_singleton hnP
    have hge : ∀ x ∈ P ⊔ Submodule.span ℝ {n}, 0 ≤ kForm κ x := by
      intro x hx
      obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton hx
      rw [kForm_add_smul_of_orth (by rw [kPolar_comm]; exact hker w (hPH hw)), hnn, mul_zero,
        add_zero]
      by_cases hw0 : w = 0
      · rw [hw0, kForm_zero_eq]
      · exact (hpos w hw hw0).le
    have := finrank_le_two_of_kForm_nonneg hκ hge
    omega

/-- **Totally geodesic**: the geodesic of a 3-plane section through a point in a tangent
direction of the plane lies in the plane. -/
theorem kSection_span_subset {κ : ℝ} {p v : KAmb d} {H : Submodule ℝ (KAmb d)}
    (hp : p ∈ H) (hv : v ∈ H) :
    kSection κ (Submodule.span ℝ {p, v}) ⊆ kSection κ H :=
  fun _ hq => ⟨hq.1, span_pair_le hp hv hq.2⟩

/-! ## 4. The geodesics through `p₀`: consistency with `exp_κ` -/

/-- The 2-plane `span(p₀, (0, σ))`. -/
def kSpan (σ : Causal.Minkowski d) : Submodule ℝ (KAmb d) :=
  Submodule.span ℝ {kBase d, ((0 : ℝ), σ)}

theorem mem_kSpan {σ : Causal.Minkowski d} {q : KAmb d} :
    q ∈ kSpan σ ↔ ∃ a b : ℝ, q = (a, b • σ) := by
  rw [kSpan, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, by simp [kBase]⟩
  · rintro ⟨a, b, rfl⟩; exact ⟨a, b, by simp [kBase]⟩

theorem neg_mem_kSection {κ : ℝ} {P : Submodule ℝ (KAmb d)} {q : KAmb d}
    (h : q ∈ kSection κ P) : -q ∈ kSection κ P := by
  refine ⟨?_, P.neg_mem h.2⟩
  have h1 : kForm κ q = 1 := h.1
  show kForm κ (-q) = 1
  rw [show -q = (-1 : ℝ) • q by simp, kForm_smul_eq, h1]; norm_num

theorem kBase_mem_kSection_kSpan (κ : ℝ) (σ : Causal.Minkowski d) :
    kBase d ∈ kSection κ (kSpan σ) :=
  ⟨kBase_mem κ, Submodule.subset_span (by simp)⟩

theorem kForm_pair (κ a b : ℝ) (σ : Causal.Minkowski d) :
    kForm κ ((a, b • σ) : KAmb d) = a ^ 2 + κ * Causal.Flat.minkQ σ * b ^ 2 := by
  simp only [kForm, Causal.Flat.minkQ_smul]; ring

/-- The points of `X_κ ∩ span(p₀, (0, σ))` with `κQ(σ) > 0` are on the exponential curve. -/
theorem exists_kExp_of_pos {κ : ℝ} {σ : Causal.Minkowski d} {a b : ℝ}
    (hz : 0 < κ * Causal.Flat.minkQ σ) (hab : a ^ 2 + κ * Causal.Flat.minkQ σ * b ^ 2 = 1) :
    ∃ s : ℝ, ((a, b • σ) : KAmb d) = kExp κ (s • σ) := by
  set z := κ * Causal.Flat.minkQ σ
  have hsz := Real.sqrt_pos.2 hz
  set w : ℂ := ⟨a, b * √z⟩
  have hw : ‖w‖ = 1 := by
    have h2 : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_mk, ← hab]
      have := Real.sq_sqrt hz.le
      nlinarith
    have := norm_nonneg w
    nlinarith
  have hw0 : w ≠ 0 := by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw
  refine ⟨Complex.arg w / √z, ?_⟩
  rw [kExp_smul, kC_mul_sq_of_pos hz, kJac_of_pos hz, mul_div_cancel₀ _ hsz.ne',
    Complex.cos_arg hw0, Complex.sin_arg, hw]
  simp only [div_one, w]
  rw [mul_div_assoc, div_self hsz.ne', mul_one]

/-- With `κQ(σ) ≤ 0` they are on the exponential curve or its antipode. -/
theorem exists_kExp_of_nonpos {κ : ℝ} {σ : Causal.Minkowski d} {a b : ℝ}
    (hz : κ * Causal.Flat.minkQ σ ≤ 0) (hab : a ^ 2 + κ * Causal.Flat.minkQ σ * b ^ 2 = 1) :
    ∃ s : ℝ, ((a, b • σ) : KAmb d) = kExp κ (s • σ) ∨
      ((a, b • σ) : KAmb d) = -kExp κ (s • σ) := by
  set z := κ * Causal.Flat.minkQ σ
  -- the branch through `a > 0`
  have key : ∀ a' b' : ℝ, 0 < a' → a' ^ 2 + z * b' ^ 2 = 1 →
      ∃ s : ℝ, ((a', b' • σ) : KAmb d) = kExp κ (s • σ) := by
    intro a' b' ha' hab'
    rcases hz.lt_or_eq with hz' | hz'
    · have hm : 0 < -z := neg_pos.2 hz'
      have hsm := Real.sqrt_pos.2 hm
      refine ⟨Real.arsinh (b' * √(-z)) / √(-z), ?_⟩
      rw [kExp_smul, kC_mul_sq_of_neg hz', kJac_of_neg hz', mul_div_cancel₀ _ hsm.ne',
        Real.cosh_arsinh, Real.sinh_arsinh, mul_div_assoc, div_self hsm.ne', mul_one]
      have : 1 + (b' * √(-z)) ^ 2 = a' ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hm.le]; linarith
      rw [this, Real.sqrt_sq ha'.le]
    · refine ⟨b', ?_⟩
      have hz'' : κ * Causal.Flat.minkQ σ = 0 := hz'
      rw [kExp_smul, hz'']
      have : a' = 1 := by
        rw [hz', zero_mul, add_zero] at hab'
        nlinarith [sq_nonneg (a' - 1)]
      simp [this]
  have ha : a ≠ 0 := by
    rintro rfl
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg b)]
  rcases ha.lt_or_gt with ha | ha
  · obtain ⟨s, hs⟩ := key (-a) (-b) (by linarith) (by nlinarith)
    refine ⟨s, Or.inr ?_⟩
    rw [← hs]; simp [neg_smul]
  · obtain ⟨s, hs⟩ := key a b ha hab
    exact ⟨s, Or.inl hs⟩

theorem one_le_kC_of_nonpos {w : ℝ} (hw : w ≤ 0) : 1 ≤ kC w := by
  unfold kC
  split_ifs with h
  · rw [le_antisymm hw h, Real.sqrt_zero, Real.cos_zero]
  · exact Real.one_le_cosh _

theorem finrank_kSpan {σ : Causal.Minkowski d} (hσ : σ ≠ 0) : finrank ℝ (kSpan σ) = 2 :=
  finrank_span_pair_of_orth (κ := 1) (kBase_mem 1) (by simp)
    (fun h => hσ (congrArg Prod.snd h))

/-- **Every 2-plane through `p₀` is `span(p₀, (0, σ))`** for some `σ ≠ 0`. -/
theorem exists_eq_kSpan {P : Submodule ℝ (KAmb d)} (hP : finrank ℝ P = 2) (h : kBase d ∈ P) :
    ∃ σ : Causal.Minkowski d, σ ≠ 0 ∧ P = kSpan σ := by
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_kTangentAt (κ := 1) hP (kBase_mem 1) h
  obtain ⟨hvP, hv1⟩ := mem_kTangentAt.1 hv
  rw [kPolar_kBase] at hv1
  have hv' : v = ((0 : ℝ), v.2) := Prod.ext hv1 rfl
  have hσ : v.2 ≠ 0 := fun h' => hv0 (by rw [hv', h']; rfl)
  refine ⟨v.2, hσ, (Submodule.eq_of_le_of_finrank_eq ?_ (by rw [finrank_kSpan hσ, hP])).symm⟩
  exact span_pair_le h (by rw [← hv']; exact hvP)

/-- **`exp_κ(sσ)` lies in `span(p₀, (0, σ))`** (every `κ`). -/
theorem kExp_mem_kSection_kSpan (κ : ℝ) (σ : Causal.Minkowski d) (s : ℝ) :
    kExp κ (s • σ) ∈ kSection κ (kSpan σ) := by
  exact ⟨kExp_mem κ _, mem_kSpan.2 ⟨kC (κ * Causal.Flat.minkQ σ * s ^ 2),
    kJac (κ * Causal.Flat.minkQ σ) s, by rw [kExp_smul]⟩⟩

/-- **The section of `span(p₀, (0, σ))` is the exponential curve and its antipode** (every `κ`,
every `σ`). -/
theorem kSection_kSpan (κ : ℝ) (σ : Causal.Minkowski d) :
    kSection κ (kSpan σ) =
      range (fun s : ℝ => kExp κ (s • σ)) ∪ range (fun s : ℝ => -kExp κ (s • σ)) := by
  ext q
  constructor
  · rintro ⟨hqX, hq⟩
    obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hq
    have hab : a ^ 2 + κ * Causal.Flat.minkQ σ * b ^ 2 = 1 := by
      rw [← kForm_pair]; exact hqX
    rcases le_or_gt (κ * Causal.Flat.minkQ σ) 0 with hz | hz
    · obtain ⟨s, hs | hs⟩ := exists_kExp_of_nonpos hz hab
      · exact Or.inl ⟨s, hs.symm⟩
      · exact Or.inr ⟨s, hs.symm⟩
    · obtain ⟨s, hs⟩ := exists_kExp_of_pos hz hab
      exact Or.inl ⟨s, hs.symm⟩
  · rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · exact kExp_mem_kSection_kSpan κ σ s
    · exact neg_mem_kSection (kExp_mem_kSection_kSpan κ σ s)

/-- **… and the exponential curve alone exactly for time-like `σ`** (the closed geodesics). -/
theorem kSection_kSpan_eq_range_iff {κ : ℝ} (hκ : κ < 0) (σ : Causal.Minkowski d) :
    kSection κ (kSpan σ) = range (fun s : ℝ => kExp κ (s • σ)) ↔ Causal.Flat.minkQ σ < 0 := by
  constructor
  · intro h
    by_contra hQ
    push Not at hQ
    have hz : κ * Causal.Flat.minkQ σ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hκ.le hQ
    have hm : (-kBase d : KAmb d) ∈ kSection κ (kSpan σ) :=
      neg_mem_kSection (kBase_mem_kSection_kSpan κ σ)
    rw [h] at hm
    obtain ⟨s, hs⟩ := hm
    have h1 : (kExp κ (s • σ)).1 = (-kBase d).1 := congrArg Prod.fst hs
    rw [kExp_smul] at h1
    have h2 := one_le_kC_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hz (sq_nonneg s))
    simp only [kBase, Prod.fst_neg] at h1
    linarith
  · intro hQ
    have hz : 0 < κ * Causal.Flat.minkQ σ := mul_pos_of_neg_of_neg hκ hQ
    rw [kSection_kSpan]
    refine union_eq_left.2 ?_
    rintro _ ⟨s, rfl⟩
    have h := kExp_mem_kSection_kSpan κ σ s
    have hm : -kExp κ (s • σ) ∈ kSection κ (kSpan σ) := neg_mem_kSection h
    obtain ⟨a, b, hab⟩ := mem_kSpan.1 hm.2
    have hF : a ^ 2 + κ * Causal.Flat.minkQ σ * b ^ 2 = 1 := by
      rw [← kForm_pair, ← hab]; exact hm.1
    obtain ⟨t, ht⟩ := exists_kExp_of_pos hz hF
    exact ⟨t, by show kExp κ (t • σ) = -kExp κ (s • σ); rw [← ht, ← hab]⟩

/-- **The type of `span(p₀, (0, σ))` is the type of `σ`** (`κ < 0`). -/
theorem kSpan_type_iff {κ : ℝ} (hκ : κ < 0) {σ : Causal.Minkowski d} (hσ : σ ≠ 0) :
    (IsKSpacelikePlane κ (kSpan σ) ↔ 0 < Causal.Flat.minkQ σ) ∧
      (IsKTimelikePlane κ (kSpan σ) ↔ Causal.Flat.minkQ σ < 0) ∧
      (IsKDegenerate κ (kSpan σ) ↔ Causal.Flat.minkQ σ = 0) := by
  have hv : ((0 : ℝ), σ) ∈ kTangentAt κ (kBase d) (kSpan σ) :=
    mem_kTangentAt.2 ⟨Submodule.subset_span (by simp), by simp⟩
  have hv0 : ((0 : ℝ), σ) ≠ 0 := fun h => hσ (congrArg Prod.snd h)
  have := kPlane_type_iff hκ (finrank_kSpan hσ) (kBase_mem_kSection_kSpan κ σ) hv hv0
  simpa [kMetric] using this

/-- **The geodesics through `p₀` are the curves `kGeod σ`** (`κ = −1`): a set through `p₀` is a
geodesic iff it is `kGeod σ (ℝ) ∪ −kGeod σ (ℝ)` for some `σ ≠ 0`; that it is `kGeod σ (ℝ)` alone iff `σ` is
time-like is `kSection_kSpan_eq_range_iff` and `kSection_kSpan_eq_range_kGeod`. -/
theorem isKGeodesic_iff_kGeod {c : Set (KAmb d)} (hc : kBase d ∈ c) :
    IsKGeodesic (-1) c ↔ ∃ σ : Causal.Minkowski d, σ ≠ 0 ∧
      c = range (kGeod σ) ∪ range (fun s => -kGeod σ s) := by
  constructor
  · rintro ⟨P, hP, -, rfl⟩
    obtain ⟨σ, hσ, rfl⟩ := exists_eq_kSpan hP hc.2
    exact ⟨σ, hσ, kSection_kSpan _ σ⟩
  · rintro ⟨σ, hσ, rfl⟩
    exact ⟨kSpan σ, finrank_kSpan hσ, ⟨_, kBase_mem_kSection_kSpan _ σ⟩,
      (kSection_kSpan _ σ).symm⟩

theorem kSection_kSpan_eq_range_kGeod {σ : Causal.Minkowski d} (hσ : Causal.Flat.minkQ σ < 0) :
    kSection (-1) (kSpan σ) = range (kGeod σ) := by
  exact (kSection_kSpan_eq_range_iff (by norm_num) σ).2 hσ

/-! ## 5. The orthogonal (focal) geodesic `X ∩ P^⊥` (DEC-273 (a); the conjugate geodesic `c₊` is `GX.adsConjGeod`) -/

/-- **The `B_κ`-orthogonal** of a subspace. -/
def kPerp (κ : ℝ) (P : Submodule ℝ (KAmb d)) : Submodule ℝ (KAmb d) :=
  (kPolarBil κ d).orthogonal P

theorem mem_kPerp {κ : ℝ} {P : Submodule ℝ (KAmb d)} {q : KAmb d} :
    q ∈ kPerp κ P ↔ ∀ p ∈ P, kPolar κ p q = 0 := by
  simp [kPerp, LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.IsOrtho]

theorem eq_zero_of_kPolar_eq_zero {κ : ℝ} (hκ : κ ≠ 0) {m : KAmb d}
    (h : ∀ n, kPolar κ m n = 0) : m = 0 := by
  have h1 := h (1, 0)
  simp only [kPolar, Causal.Flat.minkB, mul_one, Prod.snd_zero, Prod.fst_zero, mul_zero,
    neg_zero, inner_zero_right, add_zero] at h1
  have h2 := h (0, (-m.2.1, m.2.2))
  simp only [kPolar, Causal.Flat.minkB, mul_zero, zero_add, real_inner_self_eq_norm_sq] at h2
  have h3 : m.2.1 ^ 2 + ‖m.2.2‖ ^ 2 = 0 := by
    have := (mul_eq_zero.1 h2).resolve_left hκ; nlinarith
  have ht : m.2.1 = 0 := by nlinarith [sq_nonneg m.2.1, sq_nonneg ‖m.2.2‖]
  have hy : ‖m.2.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg m.2.1, sq_nonneg ‖m.2.2‖]
  exact kAmb_ext h1 ht (by simpa using hy)

theorem nondegenerate_kPolarBil {κ : ℝ} (hκ : κ ≠ 0) : (kPolarBil κ d).Nondegenerate :=
  ⟨fun m hm => eq_zero_of_kPolar_eq_zero hκ hm,
    fun m hm => eq_zero_of_kPolar_eq_zero hκ fun n => by rw [kPolar_comm]; exact hm n⟩

theorem isRefl_kPolarBil (κ : ℝ) : (kPolarBil κ d).IsRefl := fun x y h => by
  simp only [kPolarBil_apply] at h ⊢; rw [kPolar_comm]; exact h

theorem finrank_kPerp {κ : ℝ} (hκ : κ ≠ 0) (P : Submodule ℝ (KAmb d)) :
    finrank ℝ (kPerp κ P) = d + 2 - finrank ℝ P := by
  rw [kPerp, LinearMap.BilinForm.finrank_orthogonal (nondegenerate_kPolarBil hκ), finrank_kAmb]

/-- **The orthogonal of the orthogonal** is the plane itself. -/
theorem kPerp_kPerp {κ : ℝ} (hκ : κ ≠ 0) (P : Submodule ℝ (KAmb d)) :
    kPerp κ (kPerp κ P) = P :=
  LinearMap.BilinForm.orthogonal_orthogonal (nondegenerate_kPolarBil hκ) (isRefl_kPolarBil κ) P

/-- **Every point of `X_κ ∩ P^⊥` is `B_κ`-orthogonal to every point of `c`.** -/
theorem kPolar_eq_zero_of_mem_kSection_kPerp {κ : ℝ} {P : Submodule ℝ (KAmb d)} {p q : KAmb d}
    (hp : p ∈ kSection κ P) (hq : q ∈ kSection κ (kPerp κ P)) : kPolar κ p q = 0 :=
  mem_kPerp.1 hq.2 p hp.2

/-- A space-like 2-plane is non-degenerate: `P ∩ P^⊥ = 0`. -/
theorem inf_kPerp_eq_bot {κ : ℝ} (hκ : κ < 0) {P : Submodule ℝ (KAmb d)} (hP : finrank ℝ P = 2)
    (h : IsKSpacelikePlane κ P) : P ⊓ kPerp κ P = ⊥ := by
  rw [Submodule.eq_bot_iff]
  rintro n ⟨hnP, hnQ⟩
  by_contra hn0
  obtain ⟨u, hu, hpos⟩ := h.1
  have hdeg : IsKDegenerate κ P :=
    ⟨n, hnP, hn0, fun w hw => by rw [kPolar_comm]; exact mem_kPerp.1 hnQ w hw⟩
  exact (kPlane_trichotomy hκ hP ⟨_, smul_mem_kSection_of_pos hu hpos⟩).2.2.1 ⟨h, hdeg⟩

/-- **`P^⊥` of a space-like 2-plane is again space-like** (`d ≥ 2`; `κ < 0`). -/
theorem isKSpacelikePlane_kPerp {κ : ℝ} (hκ : κ < 0) (hd : 2 ≤ d) {P : Submodule ℝ (KAmb d)}
    (hP : finrank ℝ P = 2) (h : IsKSpacelikePlane κ P) : IsKSpacelikePlane κ (kPerp κ P) := by
  have hbot := inf_kPerp_eq_bot hκ hP h
  have hdim : finrank ℝ (kPerp κ P) = d := by rw [finrank_kPerp hκ.ne, hP]; omega
  have hnot : ∀ n ∈ P, n ≠ 0 → n ∉ kPerp κ P := fun n hn hn0 hn' => by
    have : n ∈ P ⊓ kPerp κ P := ⟨hn, hn'⟩
    rw [hbot] at this; exact hn0 this
  have horth : ∀ n ∈ P, ∀ w ∈ kPerp κ P, kPolar κ w n = 0 := fun n hn w hw => by
    rw [kPolar_comm]; exact mem_kPerp.1 hw n hn
  have hne : ∀ n : KAmb d, kForm κ n ≠ 0 → n ≠ 0 := fun n h hn => by
    rw [hn, kForm_zero_eq] at h; exact h rfl
  refine ⟨?_, ?_⟩
  · by_contra hno
    push Not at hno
    obtain ⟨n, hn, hneg⟩ := h.2
    have h3 := finrank_sup_span_singleton (hnot n hn (hne n hneg.ne))
    have hle : ∀ x ∈ kPerp κ P ⊔ Submodule.span ℝ {n}, kForm κ x ≤ 0 := by
      intro x hx
      obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton hx
      rw [kForm_add_smul_of_orth (horth n hn w hw)]
      nlinarith [hno w hw, sq_nonneg c]
    have := finrank_le_of_kForm_nonpos hκ hle
    omega
  · by_contra hno
    push Not at hno
    obtain ⟨n, hn, hpos⟩ := h.1
    have h3 := finrank_sup_span_singleton (hnot n hn (hne n hpos.ne'))
    have hge : ∀ x ∈ kPerp κ P ⊔ Submodule.span ℝ {n}, 0 ≤ kForm κ x := by
      intro x hx
      obtain ⟨w, hw, c, rfl⟩ := mem_sup_span_singleton hx
      rw [kForm_add_smul_of_orth (horth n hn w hw)]
      nlinarith [hno w hw, sq_nonneg c]
    have := finrank_le_two_of_kForm_nonneg hκ hge
    omega

/-- **`X_κ ∩ P^⊥` is the set of points of `X_κ` orthogonal to every point of `c`.** -/
theorem kSection_kPerp_eq {κ : ℝ} (hκ : κ < 0) {P : Submodule ℝ (KAmb d)} (hP : finrank ℝ P = 2)
    (h : IsKSpacelikePlane κ P) :
    kSection κ (kPerp κ P) = {q | q ∈ kModel κ d ∧ ∀ p ∈ kSection κ P, kPolar κ p q = 0} := by
  ext q
  refine ⟨fun hq => ⟨hq.1, fun p hp => mem_kPerp.1 hq.2 p hp.2⟩, fun ⟨hqX, hq⟩ => ⟨hqX, ?_⟩⟩
  obtain ⟨u, hu, hpos⟩ := h.1
  have hp := smul_mem_kSection_of_pos hu hpos
  set p := (√(kForm κ u))⁻¹ • u
  have hF : kForm κ p = 1 := hp.1
  obtain ⟨v, hv, hv0⟩ := exists_ne_zero_mem_kTangentAt hP hF hp.2
  obtain ⟨hvP, hpv⟩ := mem_kTangentAt.1 hv
  have hFv : kForm κ v < 0 :=
    ((kMetric_sign hκ v).1).1 (((kPlane_type_iff hκ hP hp hv hv0).1).1 h)
  have hr : √(1 - kForm κ v) • p + (1 : ℝ) • v ∈ kSection κ P := by
    refine ⟨?_, P.add_mem (P.smul_mem _ hp.2) (P.smul_mem _ hvP)⟩
    show kForm κ _ = 1
    rw [kForm_comb hF hpv, Real.sq_sqrt (by linarith)]; ring
  have h1 := hq _ hr
  rw [kPolar_lin_left, hq p hp] at h1
  have hvq : kPolar κ v q = 0 := by linarith
  refine mem_kPerp.2 fun w hw => ?_
  obtain ⟨a, b, rfl⟩ := exists_comb_of_mem hP hF hp.2 hv hv0 hw
  rw [kPolar_lin_left, hq p hp, hvq]; ring

/-- **The orthogonal (focal) geodesic** (`d = 2`): for a space-like geodesic `c = X_κ ∩ P`,
`X_κ ∩ P^⊥` is a space-like geodesic (not the conjugate geodesic `c₊`, DEC-273 (a)). -/
theorem isKGeodesic_kPerp {κ : ℝ} (hκ : κ < 0) {P : Submodule ℝ (KAmb 2)} (hP : finrank ℝ P = 2)
    (h : IsKSpacelikePlane κ P) :
    IsKGeodesic κ (kSection κ (kPerp κ P)) ∧ IsKSpacelikePlane κ (kPerp κ P) ∧
      finrank ℝ (kPerp κ P) = 2 := by
  have hdim : finrank ℝ (kPerp κ P) = 2 := by rw [finrank_kPerp hκ.ne, hP]
  have hs := isKSpacelikePlane_kPerp hκ le_rfl hP h
  obtain ⟨u, hu, hpos⟩ := hs.1
  exact ⟨⟨_, hdim, ⟨_, smul_mem_kSection_of_pos hu hpos⟩, rfl⟩, hs, hdim⟩

/-! ## 6. Lifts of `G₋₁` to `ũAdS` -/

/-- A continuous lift through `π` of `g ∘ π`, with prescribed value at one point (`ũAdS` simply
connected, `π` a covering map). -/
theorem exists_adsLift_cont (g : kGroup (-1) d) (z₀ e₀ : AdSCover d)
    (he : adsCover e₀ = g • adsCover z₀) :
    ∃ φ : C(AdSCover d, AdSCover d), φ z₀ = e₀ ∧ ∀ z, adsCover (φ z) = g • adsCover z := by
  let f : C(AdSCover d, kModel (-1) d) :=
    ⟨fun z => g • adsCover z, (continuous_const_smul g).comp continuous_adsCover⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := isCoveringMap_adsCover.existsUnique_continuousMap_lifts f z₀ e₀ he
  exact ⟨F, hF0, fun z => congrFun hF z⟩

/-- **Every `g ∈ G₋₁` lifts to a homeomorphism of `ũAdS`**, a `(G₋₁, X₋₁)`-morphism, unique up to
the deck group: any continuous lift is `φ ∘ adsDeck n` for a unique `n`. -/
theorem exists_adsLift (g : kGroup (-1) d) :
    ∃ φ : AdSCover d ≃ₜ AdSCover d, (∀ z, adsCover (φ z) = g • adsCover z) ∧
      IsGXMorphism (kGroup (-1) d) (kModel (-1) d) φ ∧
      ∀ ψ : AdSCover d → AdSCover d, Continuous ψ → (∀ z, adsCover (ψ z) = g • adsCover z) →
        ∃! n : ℤ, ∀ z, ψ z = φ (adsDeck n z) := by
  set z₀ : AdSCover d := AdSCover.mk 0 0
  obtain ⟨e₀, he₀⟩ := surjective_adsCover (g • adsCover z₀)
  obtain ⟨φ, hφ0, hφ⟩ := exists_adsLift_cont g z₀ e₀ he₀
  obtain ⟨ψ, hψ0, hψ⟩ := exists_adsLift_cont g⁻¹ e₀ z₀ (by rw [he₀, inv_smul_smul])
  have h1 : ∀ z, ψ (φ z) = z := by
    have := isCoveringMap_adsCover.eq_of_comp_eq (ψ.continuous.comp φ.continuous) continuous_id
      (funext fun z => by simp [hψ, hφ]) z₀ (by simp [hφ0, hψ0])
    exact fun z => congrFun this z
  have h2 : ∀ z, φ (ψ z) = z := by
    have := isCoveringMap_adsCover.eq_of_comp_eq (φ.continuous.comp ψ.continuous) continuous_id
      (funext fun z => by simp [hψ, hφ]) e₀ (by simp [hφ0, hψ0])
    exact fun z => congrFun this z
  let Φ : AdSCover d ≃ₜ AdSCover d :=
    { toFun := φ, invFun := ψ, left_inv := h1, right_inv := h2,
      continuous_toFun := φ.continuous, continuous_invFun := ψ.continuous }
  refine ⟨Φ, hφ, isGXMorphism_of_comp_eq_smul_pullback _ φ.continuous g hφ, ?_⟩
  intro ψ' hψ' hψ'g
  have hcov : ∀ z, adsCover (ψ (ψ' z)) = adsCover z := fun z => by
    rw [hψ, hψ'g, inv_smul_smul]
  obtain ⟨n, hn, huniq⟩ := existsUnique_adsDeck (ψ.continuous.comp hψ') hcov
  refine ⟨n, fun z => ?_, fun m hm => huniq m fun z => ?_⟩
  · show ψ' z = φ (adsDeck n z)
    rw [← (hn z : ψ (ψ' z) = adsDeck n z)]; exact (h2 (ψ' z)).symm
  · show ψ (ψ' z) = adsDeck m z
    rw [(hm z : ψ' z = φ (adsDeck m z))]; exact h1 _

/-- **The lifts of the time rotation `kRotElt α` are the `adsRotLift (α + 2πn)`.** -/
theorem adsLift_kRotElt_iff (α : ℝ) {ψ : AdSCover d → AdSCover d} (hψ : Continuous ψ) :
    (∀ z, adsCover (ψ z) = (kRotElt (d := d) α) • adsCover z) ↔
      ∃ n : ℤ, ψ = adsRotLift (α + 2 * π * n) := by
  have key : ∀ (β : ℝ) (z : AdSCover d),
      adsCover (adsRotLift β z) = (kRotElt (d := d) β) • adsCover z :=
    fun β z => Subtype.ext (by rw [adsCover_adsRotLift]; rfl)
  have hrr : ∀ (β γ : ℝ) (z : AdSCover d),
      adsRotLift β (adsRotLift γ z) = adsRotLift (β + γ) z := fun β γ z =>
    AdSCover.ext_iff'.2 ⟨by simp [adsRotLift]; ring, rfl⟩
  constructor
  · intro h
    have hc : Continuous (adsRotLift (d := d) (-α)) := by unfold adsRotLift; fun_prop
    have hcov : ∀ z, adsCover (adsRotLift (-α) (ψ z)) = adsCover z := fun z => by
      rw [key, h, ← key, ← key, hrr, neg_add_cancel]
      exact congrArg adsCover (AdSCover.ext_iff'.2 ⟨by simp [adsRotLift], rfl⟩)
    obtain ⟨n, hn, -⟩ := existsUnique_adsDeck (hc.comp hψ) hcov
    refine ⟨n, funext fun z => ?_⟩
    have h1 : ψ z = adsRotLift α (adsRotLift (-α) (ψ z)) := by
      rw [hrr, add_neg_cancel]; exact AdSCover.ext_iff'.2 ⟨by simp [adsRotLift], rfl⟩
    have hnz : adsRotLift (-α) (ψ z) = adsDeck n z := hn z
    rw [h1, hnz]
    exact AdSCover.ext_iff'.2 ⟨by simp [adsRotLift]; ring, rfl⟩
  · rintro ⟨n, rfl⟩ z
    have : adsRotLift (α + 2 * π * n) z = adsDeck n (adsRotLift α z) :=
      AdSCover.ext_iff'.2 ⟨by simp [adsRotLift]; ring, rfl⟩
    rw [this, adsCover_adsDeck, key]

/-! ## 7. The instance at `d = 2` -/

/-- `e₁`, `e₂` in `ℝ²`. -/
def eSp (i : Fin 2) : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1

/-- The plane of the space-like geodesic `c` through `p₀`: `span(p₀, (0, (0, e₁)))`. -/
def adsInstP : Submodule ℝ (KAmb 2) := kSpan ((0 : ℝ), eSp 0)

/-- The plane of its orthogonal (focal) geodesic: `span((0, (1, 0)), (0, (0, e₂)))`. -/
def adsInstPerp : Submodule ℝ (KAmb 2) :=
  Submodule.span ℝ {((0 : ℝ), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))),
    ((0 : ℝ), ((0 : ℝ), eSp 1))}

/-- **The instance**: `c = X ∩ span(p₀, (0,(0,e₁)))` is the hyperbola `x₀² − y₁² = 1`, a
space-like geodesic; its orthogonal (focal) geodesic is `X ∩ span((0,(1,0)), (0,(0,e₂)))`, the hyperbola
`t² − y₂² = 1`; both are non-empty, and every point of one is orthogonal to every point of the
other. -/
theorem adsInst_spacelike :
    IsKGeodesic (-1) (kSection (-1) adsInstP) ∧ IsKSpacelikePlane (-1) adsInstP ∧
      kSection (-1) adsInstP =
        {q | ∃ a b : ℝ, q = (a, ((0 : ℝ), b • eSp 0)) ∧ a ^ 2 - b ^ 2 = 1} ∧
      kPerp (-1) adsInstP = adsInstPerp ∧
      kSection (-1) adsInstPerp =
        {q | ∃ t s : ℝ, q = ((0 : ℝ), (t, s • eSp 1)) ∧ t ^ 2 - s ^ 2 = 1} ∧
      kBase 2 ∈ kSection (-1) adsInstP ∧
      ((0 : ℝ), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) ∈ kSection (-1) adsInstPerp ∧
      ∀ p ∈ kSection (-1) adsInstP, ∀ q ∈ kSection (-1) adsInstPerp, kPolar (-1) p q = 0 := by
  have hσ : ((0 : ℝ), eSp 0) ≠ (0 : Causal.Minkowski 2) := fun h => by
    have := congrArg (fun x : Causal.Minkowski 2 => x.2 0) h
    simp [eSp] at this
  have hQ : 0 < Causal.Flat.minkQ ((0 : ℝ), eSp 0) := by simp [Causal.Flat.minkQ, eSp]
  have hsp : IsKSpacelikePlane (-1) adsInstP := ((kSpan_type_iff (by norm_num) hσ).1).2 hQ
  have hP2 : finrank ℝ adsInstP = 2 := finrank_kSpan hσ
  have hperp : kPerp (-1) adsInstP = adsInstPerp := by
    have hle : adsInstPerp ≤ kPerp (-1) adsInstP := by
      refine Submodule.span_le.2 (insert_subset ?_ (singleton_subset_iff.2 ?_))
      · refine mem_kPerp.2 fun p hp => ?_
        obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hp
        simp [kPolar, Causal.Flat.minkB]
      · refine mem_kPerp.2 fun p hp => ?_
        obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hp
        simp [kPolar, Causal.Flat.minkB, eSp, real_inner_smul_left,
          EuclideanSpace.inner_single_left]
    have h2 : finrank ℝ adsInstPerp = 2 :=
      finrank_span_pair_of_orth (κ := -1) (by simp [kForm, Causal.Flat.minkQ])
        (by simp [kPolar, Causal.Flat.minkB])
        (fun h => by
          have := congrArg (fun x : KAmb 2 => x.2.2 1) h
          simp [eSp] at this)
    exact (Submodule.eq_of_le_of_finrank_eq hle
      (by rw [h2, finrank_kPerp (by norm_num), hP2])).symm
  refine ⟨⟨_, hP2, ⟨_, kBase_mem_kSection_kSpan _ _⟩, rfl⟩, hsp, ?_, hperp, ?_,
    kBase_mem_kSection_kSpan _ _, ?_, ?_⟩
  · ext q
    constructor
    · rintro ⟨hqX, hq⟩
      obtain ⟨a, b, rfl⟩ := mem_kSpan.1 hq
      refine ⟨a, b, by simp, ?_⟩
      have h := hqX
      simp only [kModel, mem_setOf_eq, kForm_pair] at h
      simp only [Causal.Flat.minkQ, eSp] at h
      simp at h
      linarith
    · rintro ⟨a, b, rfl, h⟩
      refine ⟨?_, mem_kSpan.2 ⟨a, b, by simp⟩⟩
      show kForm (-1) _ = 1
      simp [kForm, Causal.Flat.minkQ, eSp, norm_smul]
      linarith
  · ext q
    simp only [kSection, adsInstPerp, mem_inter_iff, SetLike.mem_coe, Submodule.mem_span_pair]
    constructor
    · rintro ⟨hqX, a, b, rfl⟩
      refine ⟨a, b, by simp, ?_⟩
      have h : kForm (-1) _ = 1 := hqX
      simp [kForm, Causal.Flat.minkQ, eSp, norm_smul] at h
      linarith
    · rintro ⟨t, s, rfl, h⟩
      refine ⟨?_, t, s, by simp⟩
      show kForm (-1) _ = 1
      simp [kForm, Causal.Flat.minkQ, eSp, norm_smul]
      linarith
  · refine ⟨?_, Submodule.subset_span (by simp)⟩
    show kForm (-1) _ = 1
    simp [kForm, Causal.Flat.minkQ]
  · intro p hp q hq
    rw [← hperp] at hq
    exact kPolar_eq_zero_of_mem_kSection_kPerp hp hq

/-- **The instance, time-like**: `span(p₀, (0, (1, 0)))` is a time-like plane, its geodesic is
the range of `kGeod (1, 0)`. -/
theorem adsInst_timelike :
    IsKTimelikePlane (-1) (kSpan ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) ∧
      kSection (-1) (kSpan ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) =
        range (kGeod ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))) := by
  have hQ : Causal.Flat.minkQ ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) < 0 := by
    simp [Causal.Flat.minkQ]
  have hσ : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp at this
  exact ⟨((kSpan_type_iff (by norm_num) hσ).2.1).2 hQ, kSection_kSpan_eq_range_kGeod hQ⟩

/-- **A light-like geodesic** through `p₀`: `span(p₀, (0, (1, e₁)))`, degenerate. -/
theorem adsInst_lightlike :
    IsKDegenerate (-1) (kSpan ((1 : ℝ), eSp 0)) ∧
      IsKGeodesic (-1) (kSection (-1) (kSpan ((1 : ℝ), eSp 0))) := by
  have hσ : ((1 : ℝ), eSp 0) ≠ (0 : Causal.Minkowski 2) := fun h => by
    have := congrArg Prod.fst h; simp at this
  have hQ : Causal.Flat.minkQ ((1 : ℝ), eSp 0) = 0 := by simp [Causal.Flat.minkQ, eSp]
  exact ⟨((kSpan_type_iff (by norm_num) hσ).2.2).2 hQ,
    ⟨_, finrank_kSpan hσ, ⟨_, kBase_mem_kSection_kSpan _ _⟩, rfl⟩⟩

/-- The 3-plane `p₀^⊥ = {x₀ = 0}`. -/
def adsInstH0 : Submodule ℝ (KAmb 2) := LinearMap.ker (LinearMap.fst ℝ ℝ (Causal.Minkowski 2))

/-- **A space-like totally geodesic plane**: `X ∩ p₀^⊥`, the plane `{x₀ = 0}` separating the
affine charts `𝒜_n` (l.451–452; `GX.not_mem_iUnion_adsChart_iff`). -/
theorem adsInst_spacelikeTG :
    IsKTotGeodPlane (-1) (kSection (-1) adsInstH0) ∧ IsKSpacelikeTGPlane (-1) adsInstH0 := by
  set q : KAmb 2 := ((0 : ℝ), ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))))
  have hq : q ∈ kSection (-1) adsInstH0 :=
    ⟨by show kForm (-1) q = 1; simp [q, kForm, Causal.Flat.minkQ], by simp [adsInstH0, q]⟩
  have h3 : finrank ℝ adsInstH0 = 3 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (LinearMap.fst ℝ ℝ (Causal.Minkowski 2))
    rw [LinearMap.range_eq_top.2 (fun x => ⟨(x, 0), rfl⟩), finrank_top, Module.finrank_self,
      finrank_kAmb] at h1
    have h2 : finrank ℝ (LinearMap.ker (LinearMap.fst ℝ ℝ (Causal.Minkowski 2))) = 3 := by omega
    exact h2
  refine ⟨⟨_, h3, ⟨q, hq⟩, rfl⟩, ((kTGPlane_type_iff (by norm_num) hq).1).2 ?_⟩
  intro v hv hv0
  obtain ⟨hvH, hqv⟩ := mem_kTangentAt.1 hv
  have h1 : v.1 = 0 := hvH
  have h2 : v.2.1 = 0 := by simpa [q, kPolar, Causal.Flat.minkB] using hqv
  have hy : v.2.2 ≠ 0 := fun h => hv0 (kAmb_ext h1 h2 h)
  simp only [kMetric, h1, h2, Causal.Flat.minkQ]
  have := norm_pos_iff.2 hy
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    zero_add]
  positivity

/-- The 3-plane `{y₂ = 0}`. -/
def adsInstH1 : Submodule ℝ (KAmb 2) :=
  LinearMap.ker ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ∘ₗ
    (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ (LinearMap.snd ℝ ℝ (Causal.Minkowski 2)))

/-- **A time-like totally geodesic plane**: `X ∩ {y₂ = 0}` (an `AdS₂`), containing the time-like
geodesic `kGeod (1, 0)`. -/
theorem adsInst_timelikeTG :
    IsKTotGeodPlane (-1) (kSection (-1) adsInstH1) ∧ IsKTimelikeTGPlane (-1) adsInstH1 := by
  have hmem : ∀ v : KAmb 2, v ∈ adsInstH1 ↔ v.2.2 1 = 0 := fun v => by
    simp [adsInstH1]
  have hle : kSpan ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ≤ adsInstH1 :=
    span_pair_le ((hmem _).2 (by simp [kBase])) ((hmem _).2 (by simp))
  have h3 : finrank ℝ adsInstH1 = 3 := by
    set f := ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).toLinearMap ∘ₗ
      (LinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 2))) ∘ₗ (LinearMap.snd ℝ ℝ (Causal.Minkowski 2)))
    have h1 := LinearMap.finrank_range_add_finrank_ker f
    rw [LinearMap.range_eq_top.2 (fun x => ⟨(0, (0, EuclideanSpace.single 1 x)), by simp [f]⟩),
      finrank_top, Module.finrank_self, finrank_kAmb] at h1
    have h2 : finrank ℝ (LinearMap.ker f) = 3 := by omega
    exact h2
  have hσ : ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2))) ≠ 0 := fun h => by
    have := congrArg Prod.fst h; simp at this
  have h0 := kBase_mem_kSection_kSpan (-1) ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  exact ⟨⟨_, h3, ⟨_, h0.1, hle h0.2⟩, rfl⟩, _, hle, finrank_kSpan hσ, adsInst_timelike.1⟩

end GX
