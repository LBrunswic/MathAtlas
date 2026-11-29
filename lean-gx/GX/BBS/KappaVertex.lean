import GX.BBS.KappaSuspension
import Mathlib.Topology.PartitionOfUnity

/-!
# The vertex `p̄` of the κ-suspension `e(Σ) = e*(Σ) ∪ {p̄}` over a finite atlas: the printed quotient, a cone over `Σ`, Hausdorff, independent of the atlas, `e*(Σ) ≅ Σ × ℝ`, `e(HSᵈ) ≅ E_κ(p₀)`

Target `T-bbs-kappa-suspension-vertex` (`roadmap/roadmap.toml`, kind `research`; DEC-213,
DEC-214, DEC-216). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.649–659. No ledger label is
anchored here (none is marked). 0 `sorry`, standard axioms only; imports the strict
`GX.BBS.KappaSuspension` (`GX.GXGlue`, `e*(Σ) = GX.KSuspReg`) and mathlib's partitions of unity.

> Define $e(\Sigma)$ as the disjoint union of the $e(U_i)$, quotiented by the relation
> identifying $q$ in $e(U_{ij})$ with $g_{ij}(q)$ in $e(U_{ji})$. This quotient space contains a
> special point $\bar{p}$, represented in every $e(U_i)$ by $p$, and called the
> \textit{vertex} (l.649–653)
>
> The fact that $\Sigma$ is a surface implies that $e(\Sigma) \setminus \bar{p}$ is a
> three-dimensional manifold, homeomorphic to $\Sigma \times \R$. The topological space
> $e(\Sigma)$ itself is homeomorphic to the cone over $\Sigma.$ Therefore $e(\Sigma)$ is a
> manifold only when $\Sigma$ is homeomorphic to the 2-sphere. (l.654–657)
>
> the suspension $e(\HS^2)$ is simply the regular AdS-manifold $E(p)$. (l.659)

## Main declarations (DEC-214: every `κ`, every `d`)

* **The straightening** `GX.kStraightHomeo : ℝ^{1,d} ≃ₜ E_κ(p₀)` (`GX.kStraight`,
  `u ↦ (X(κQ(u)), M(κQ(u)) u)`, inverse `(x₀, w) ↦ (2/(1 + min x₀ 1)) w`): `0 ↦ p₀`,
  `SO₀(1,d)`-equivariant (`GX.kStraight_lorentz`, `GX.kStraightInv_kLin`), ray-preserving
  (`GX.rayNormalize_kStraight`). It is the « choice of trivialisation » of NOTES-3+1 N6, made once:
  the radius `‖Ξ_κ⁻¹ q‖` is not `SO₀(1,d)`-invariant, but chart changes act on it linearly.
* **The finite atlas and the printed quotient.** `GX.KAtlas d ι S`: charts of the maximal atlas
  covering `S` (finite for `[Fintype ι]`); `GX.KAtlas.Rep` `= ⊔_i e(U_i)`, `U_i = (c i).target`,
  each with the ambient topology; **`e(Σ) = GX.KSuspV κ A`** `= Option (e*(Σ))` (`GX.KSuspV.vertex`
  `= p̄ = none`, `GX.KSuspV.ofReg : e*(Σ) → e(Σ)`), with the quotient topology of `GX.KAtlas.qV`
  (**`GX.KAtlas.isQuotientMap_qV`**); `p₀ ↦ p̄` in every piece (`GX.KAtlas.qV_eq_vertex_iff`) and
  off `p₀` the relation is the printed one, `q' = diag(1, g_ij) q` (**`GX.KAtlas.qV_eq_qV_iff`**).
* **The gauge.** For a partition of unity `ρ` subordinate to the atlas,
  `GX.KAtlas.gauge`, `G(z) = Σ ρ_i(x) ‖Ξ_κ⁻¹(c_i z)‖`: continuous, positive, linear along every ray
  (`GX.KAtlas.gauge_rayPt`); a point is determined by its projection and its gauge
  (`GX.KAtlas.eq_of_proj_gauge`). **`e*(Σ) ≅ Σ × ]0,∞[ ≅ Σ × ℝ`** over the projection
  (`GX.KAtlas.regHomeo`, `GX.KAtlas.regHomeoReal`, `GX.KAtlas.exists_regHomeoReal`).
* **The cone.** `GX.KAtlas.Bounded`: the chart changes of each pair of charts form a bounded set of
  linear maps. For a bounded finite atlas, **`GX.KAtlas.coneHomeo : e(Σ) ≃ₜ susp(Σ)`**
  (`GX.Susp`, gx's cone), `p̄ ↦ O`, `z ↦ [x, G(z)]` (`GX.KAtlas.exists_coneHomeo`); hence
  **Hausdorff** (`GX.KAtlas.t2Space_kSuspV`) and **independent of the bounded finite atlas** up to a
  homeomorphism fixing `p̄` (`GX.KAtlas.exists_homeomorph_of_bounded`). Every compact `Σ` has a
  bounded finite atlas (**`GX.KAtlas.exists_bounded`**); **the assembly `GX.kSuspV_compact`**. For
  compact `Σ` the cone may equally be read with the quotient topology (`GX.suspHomeoQ`, from
  `GX.Susp.eq_quotTop_of_compactSpace`).
* **Instances.** `GX.KAtlas.single` (`{id}` on `HSᵈ`): **`GX.kSuspVHS : e(HSᵈ) ≃ₜ E_κ(p₀)`**,
  `p̄ ↦ p₀` (`GX.kSuspVHS_vertex`), extending `GX.kSuspRegHS` (`GX.kSuspVHS_ofReg`); `κ = −1`
  (`GX.kSuspVHS_neg_one`: `{x₀ > −1}` in AdS), `κ = 0` (`GX.kSuspVHSZero : e(HSᵈ) ≃ₜ E^{1,d}`,
  `p̄ ↦ 0`), both at `d = 2` in `GX.kSuspV_hs2_instances`; `e(HSᵈ) ≃ₜ ℝ^{1,d}`
  (`GX.kSuspVHSMink`, the « if » half of l.656–657). `GX.KAtlas.twoChart` (`{id, B ·}`): both
  atlases are bounded (`GX.KAtlas.bounded_of_smul`) and give homeomorphic `e(HSᵈ)`, vertex to
  vertex (`GX.kSuspV_twoChart`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ` an HS-surface (l.640) | ⚠ weakened: any `(SO₀(1,d), HSᵈ)`-manifold `S`; the cone and `Σ × ℝ` use `S` paracompact Hausdorff (compact in the scope, l.963–964), the cone also `S ≠ ∅` |
| « the disjoint union of open domains `U_i` » (l.640–644) | ⚠ reading: a finite family of charts of the maximal atlas covering `S` (`KAtlas`), `U_i = (c i).target` |
| the quotient (l.649–651) | ✓ `KSuspV`, quotient topology (`isQuotientMap_qV`), relation `qV_eq_qV_iff` (germ-wise chart changes, DEC-213, SCOPE (a) of `GX.BBS.KappaSuspension`) |
| `p̄` « represented in every `e(U_i)` by `p` » (l.652–653) | ✓ `qV_eq_vertex_iff` |
| `e(Σ) ∖ p̄ ≅ Σ × ℝ` (l.654–656) | ✓ `isOpenEmbedding_ofReg` (`e*(Σ)` is the open subspace `e(Σ) ∖ p̄`) and `exists_regHomeoReal` (any finite atlas) |
| `e(Σ)` ≅ the cone over `Σ` (l.656) | ⚠ reading: atlases with bounded chart changes (`KAtlas.Bounded`), which every compact `S` admits (`exists_bounded`); SCOPE (a) |
| `e(HS²) = E(p)` (l.659) | ✓ `kSuspVHS`, `p̄ ↦ p₀`, in the quadric (KappaModel SCOPE (b)) |
| κ (DEC-214) | ✓ every `κ`, every `d`; instances `κ = −1`, `κ = 0` |

## SCOPE (disclosed)

* **(a) Which atlases: a reading of the maximal-atlas model.** Atlases are read as in DEC-251:
  restrictions of maximal-atlas charts to relatively compact subsets of their sources. This
  implies `KAtlas.Bounded` (the argument of `exists_bounded`), and every compact `Σ` has such an
  atlas. Over arbitrary finite families of maximal-atlas charts, the vertex topology can fail to
  be Hausdorff ([r] sketch, not formalized). The sketch uses a chart whose source has infinitely
  many components accumulating at a point of another chart's source, with unbounded chart
  changes there. This is a note on the maximal-atlas reading of « open domains `U_i` », not a
  defect of l.656. For atlases of connected domains the question is open: connected sources do
  not imply `KAtlas.Bounded` on surfaces.
* **(b) Not here.** The « only if » of l.656–657 (`e(Σ)` a manifold ⇒ `Σ ≅ S²`) needs invariance
  of domain or local homology: not formalized. « every HS-structure on the 2-sphere is
  isomorphic to `HS²` » (l.658–659) is not in scope. Non-compact `Σ` with infinite atlases
  (NOTES-3+1 N8) is not attempted.
* **(c) The trivialisation is chosen** (`kStraight`, the partition of unity `ρ`): the geometry does
  not single out a radius (NOTES-3+1 N6); the cone homeomorphism is not canonical, only its
  existence is.
* **(d) `Σ = ∅`.** `KSuspV κ A` always contains `p̄`; the paper's quotient of an empty union is
  empty. The quotient statements assume `S ≠ ∅`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

universe u

/-! ### A straightening `ℝ^{1,d} ≃ₜ E_κ(p₀)`, equivariant and ray-preserving -/

section Straight

variable {d : ℕ}

/-- The `x₀`-profile of the straightening: `√(1 − y)` for `y ≤ 0`, `(4 − y)/(4 + y)` for
`y > 0`. -/
def kStrX (y : ℝ) : ℝ := √(1 - min y 0) + ((4 - max y 0) / (4 + max y 0) - 1)

/-- The radial factor of the straightening: `1` for `y ≤ 0`, `4/(4 + y)` for `y > 0`. -/
def kStrM (y : ℝ) : ℝ := 4 / (4 + max y 0)

theorem kStrX_of_nonpos {y : ℝ} (hy : y ≤ 0) : kStrX y = √(1 - y) := by
  simp [kStrX, min_eq_left hy, max_eq_right hy]

theorem kStrX_of_pos {y : ℝ} (hy : 0 < y) : kStrX y = (4 - y) / (4 + y) := by
  simp only [kStrX, min_eq_right hy.le, max_eq_left hy.le, sub_zero, Real.sqrt_one]
  ring

theorem kStrM_of_nonpos {y : ℝ} (hy : y ≤ 0) : kStrM y = 1 := by
  simp [kStrM, max_eq_right hy]

theorem kStrM_of_pos {y : ℝ} (hy : 0 < y) : kStrM y = 4 / (4 + y) := by
  simp [kStrM, max_eq_left hy.le]

theorem four_add_max_pos (y : ℝ) : 0 < 4 + max y 0 := by
  have := le_max_right y 0; linarith

theorem kStrM_pos (y : ℝ) : 0 < kStrM y := by
  unfold kStrM; have := le_max_right y 0; positivity

theorem kStrX_sq_add (y : ℝ) : kStrX y ^ 2 + kStrM y ^ 2 * y = 1 := by
  rcases le_or_gt y 0 with hy | hy
  · rw [kStrX_of_nonpos hy, kStrM_of_nonpos hy, Real.sq_sqrt (by linarith)]; ring
  · rw [kStrX_of_pos hy, kStrM_of_pos hy]
    have : (4 + y) ≠ 0 := by positivity
    field_simp
    ring

theorem neg_one_lt_kStrX (y : ℝ) : -1 < kStrX y := by
  rcases le_or_gt y 0 with hy | hy
  · rw [kStrX_of_nonpos hy]; linarith [Real.sqrt_nonneg (1 - y)]
  · rw [kStrX_of_pos hy, lt_div_iff₀ (by positivity)]; linarith

theorem continuous_kStrX : Continuous kStrX := by
  unfold kStrX
  refine ((continuous_const.sub (continuous_id.min continuous_const)).sqrt).add
    (((continuous_const.sub (continuous_id.max continuous_const)).div
      (continuous_const.add (continuous_id.max continuous_const)) fun y => ?_).sub continuous_const)
  exact (four_add_max_pos y).ne'

theorem continuous_kStrM : Continuous kStrM :=
  continuous_const.div (continuous_const.add (continuous_id.max continuous_const)) fun y =>
    (four_add_max_pos y).ne'

/-- **The straightening** `Ξ_κ : ℝ^{1,d} → E_κ(p₀)`, `u ↦ (X(y), M(y) u)` with `y = κQ(u)`: a
homeomorphism onto `E_κ(p₀)` (`GX.kStraightHomeo`), `SO₀(1,d)`-equivariant
(`GX.kStraight_lorentz`), `0 ↦ p₀`, sending each ray of `ℝ^{1,d}` into the ray `e(σ)` of the same
direction (`GX.rayNormalize_kStraight`). It is not the exponential map: a choice of radial
trivialisation (NOTES-3+1 N6), made once for every `κ`. -/
def kStraight (κ : ℝ) (u : Causal.Minkowski d) : KAmb d :=
  (kStrX (κ * Causal.Flat.minkQ u), kStrM (κ * Causal.Flat.minkQ u) • u)

/-- Its inverse on `E_κ(p₀)`: `(x₀, w) ↦ (2 / (1 + min x₀ 1)) w`. -/
def kStraightInv (q : KAmb d) : Causal.Minkowski d := (2 / (1 + min q.1 1)) • q.2

theorem kStraight_mem_kE (κ : ℝ) (u : Causal.Minkowski d) : kStraight κ u ∈ kE κ d := by
  refine ⟨?_, neg_one_lt_kStrX _⟩
  show kForm κ (kStraight κ u) = 1
  simp only [kForm, kStraight, Causal.Flat.minkQ_smul]
  have := kStrX_sq_add (κ * Causal.Flat.minkQ u)
  linear_combination this

theorem continuous_kStraight (κ : ℝ) : Continuous (kStraight (d := d) κ) := by
  have hy : Continuous fun u : Causal.Minkowski d => κ * Causal.Flat.minkQ u := by
    refine continuous_const.mul ?_
    unfold Causal.Flat.minkQ
    fun_prop
  exact (continuous_kStrX.comp hy).prodMk ((continuous_kStrM.comp hy).smul continuous_id)

@[simp] theorem kStraight_zero (κ : ℝ) : kStraight κ (0 : Causal.Minkowski d) = kBase d := by
  simp [kStraight, kBase, kStrX_of_nonpos (le_refl (0 : ℝ))]

theorem kStraight_snd (κ : ℝ) (u : Causal.Minkowski d) :
    (kStraight κ u).2 = kStrM (κ * Causal.Flat.minkQ u) • u := rfl

theorem one_add_min_pos {x : ℝ} (hx : -1 < x) : 0 < 1 + min x 1 := by
  rcases le_total x 1 with h | h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h]; norm_num

theorem kStraightInv_kStraight (κ : ℝ) (u : Causal.Minkowski d) :
    kStraightInv (kStraight κ u) = u := by
  unfold kStraightInv
  rw [kStraight_snd, smul_smul]
  set y := κ * Causal.Flat.minkQ u
  convert one_smul ℝ u using 2
  rcases le_or_gt y 0 with hy | hy
  · have h1 : 1 ≤ (kStraight κ u).1 := by
      show 1 ≤ kStrX y
      rw [kStrX_of_nonpos hy]
      exact Real.one_le_sqrt.2 (by linarith)
    rw [min_eq_right h1, kStrM_of_nonpos hy]; norm_num
  · have h1 : (kStraight κ u).1 = (4 - y) / (4 + y) := kStrX_of_pos hy
    have h2 : (4 - y) / (4 + y) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    rw [h1, min_eq_left h2, kStrM_of_pos hy]
    have : (4 + y) ≠ 0 := by positivity
    field_simp
    ring

theorem kStraight_kStraightInv {κ : ℝ} {q : KAmb d} (hq : q ∈ kE κ d) :
    kStraight κ (kStraightInv q) = q := by
  have hF : q.1 ^ 2 + κ * Causal.Flat.minkQ q.2 = 1 := hq.1
  have h1 := hq.2
  unfold kStraight kStraightInv
  rw [Causal.Flat.minkQ_smul]
  rcases le_or_gt 1 q.1 with hx | hx
  · rw [min_eq_right hx]
    have hl : (2 : ℝ) / (1 + 1) = 1 := by norm_num
    rw [hl, one_pow, one_mul, one_smul]
    have hy : κ * Causal.Flat.minkQ q.2 ≤ 0 := by nlinarith
    rw [kStrX_of_nonpos hy, kStrM_of_nonpos hy, one_smul]
    refine Prod.ext ?_ rfl
    show √(1 - κ * Causal.Flat.minkQ q.2) = q.1
    rw [show 1 - κ * Causal.Flat.minkQ q.2 = q.1 ^ 2 by linarith]
    exact Real.sqrt_sq (by linarith)
  · rw [min_eq_left hx.le]
    have hp : 0 < 1 + q.1 := by linarith
    have hy : κ * ((2 / (1 + q.1)) ^ 2 * Causal.Flat.minkQ q.2) = 4 * (1 - q.1) / (1 + q.1) := by
      have : κ * Causal.Flat.minkQ q.2 = (1 - q.1) * (1 + q.1) := by nlinarith
      rw [show κ * ((2 / (1 + q.1)) ^ 2 * Causal.Flat.minkQ q.2) =
        (2 / (1 + q.1)) ^ 2 * (κ * Causal.Flat.minkQ q.2) by ring, this]
      field_simp
      norm_num
    have hy0 : 0 < 4 * (1 - q.1) / (1 + q.1) := div_pos (by linarith) hp
    rw [hy, kStrX_of_pos hy0, kStrM_of_pos hy0, smul_smul]
    refine Prod.ext ?_ ?_
    · show (4 - 4 * (1 - q.1) / (1 + q.1)) / (4 + 4 * (1 - q.1) / (1 + q.1)) = q.1
      field_simp
      ring
    · show (4 / (4 + 4 * (1 - q.1) / (1 + q.1)) * (2 / (1 + q.1))) • q.2 = q.2
      convert one_smul ℝ q.2 using 2
      field_simp
      ring

theorem continuousOn_kStraightInv :
    ContinuousOn (kStraightInv (d := d)) {q : KAmb d | -1 < q.1} := by
  refine ContinuousOn.smul ?_ continuous_snd.continuousOn
  refine continuousOn_const.div ?_ fun q hq => (one_add_min_pos hq).ne'
  exact (continuous_const.add (continuous_fst.min continuous_const)).continuousOn

theorem kStraightInv_kBase : kStraightInv (kBase d) = 0 := by
  simp [kStraightInv, kBase]

theorem kStraightInv_eq_zero_iff {κ : ℝ} {q : KAmb d} (hq : q ∈ kE κ d) :
    kStraightInv q = 0 ↔ q = kBase d := by
  constructor
  · intro h
    have hl : (2 / (1 + min q.1 1)) ≠ 0 := (div_pos two_pos (one_add_min_pos hq.2)).ne'
    exact snd_eq_zero_of_mem_kE hq ((smul_eq_zero.1 h).resolve_left hl)
  · rintro rfl; exact kStraightInv_kBase

theorem kStraightInv_ne_zero {κ : ℝ} {q : KAmb d} (hq : q ∈ kE κ d) (h : q ≠ kBase d) :
    kStraightInv q ≠ 0 := fun h' => h ((kStraightInv_eq_zero_iff hq).1 h')

/-- **Equivariance**: `Ξ_κ(A u) = diag(1, A) Ξ_κ(u)` for `A ∈ SO₀(1,d)`. -/
theorem kStraight_lorentz (κ : ℝ) {A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d}
    (hA : A ∈ Causal.Flat.lorentz d) (u : Causal.Minkowski d) :
    kStraight κ (A u) = kLin A (kStraight κ u) := by
  simp [kStraight, Causal.Flat.lorentz.minkQ_apply hA]

theorem kStraightInv_kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (q : KAmb d) :
    kStraightInv (kLin A q) = A (kStraightInv q) := by
  simp [kStraightInv]

/-- **Rays go to rays**: `Ξ_κ(u)` has the direction of `u`. -/
theorem rayNormalize_kStraight (κ : ℝ) (σ₀ : HS d) {u : Causal.Minkowski d} (hu : u ≠ 0) :
    rayNormalize σ₀ (kStraight κ u).2 = rayNormalize σ₀ u := by
  rw [kStraight_snd, rayNormalize_smul_of_pos _ hu (kStrM_pos _)]

theorem rayNormalize_kStraightInv {κ : ℝ} (σ₀ : HS d) {q : KAmb d} (hq : q ∈ kE κ d)
    (h : q.2 ≠ 0) : rayNormalize σ₀ (kStraightInv q) = rayNormalize σ₀ q.2 :=
  rayNormalize_smul_of_pos _ h (div_pos two_pos (one_add_min_pos hq.2))

variable (d) in
/-- **`Ξ_κ : ℝ^{1,d} ≃ₜ E_κ(p₀)`.** -/
def kStraightHomeo (κ : ℝ) : Causal.Minkowski d ≃ₜ kE κ d where
  toFun u := ⟨kStraight κ u, kStraight_mem_kE κ u⟩
  invFun q := kStraightInv (q : KAmb d)
  left_inv u := kStraightInv_kStraight κ u
  right_inv q := Subtype.ext (kStraight_kStraightInv q.2)
  continuous_toFun := (continuous_kStraight κ).subtype_mk _
  continuous_invFun := continuousOn_kStraightInv.comp_continuous continuous_subtype_val
    fun q => q.2.2

end Straight


/-! ### Points of `e(U)` and of `E_κ(p₀) ∖ p₀` -/

section Points

variable {d : ℕ}

theorem kSusp_subset_kE (κ : ℝ) (U : Set (HS d)) : kSusp κ U ⊆ kE κ d :=
  iUnion₂_subset fun σ _ => kRay_subset_kE κ σ

/-- `p₀ ∈ e(U)` iff `U ≠ ∅`. -/
theorem kBase_mem_kSusp_iff {κ : ℝ} {U : Set (HS d)} : kBase d ∈ kSusp κ U ↔ U.Nonempty := by
  constructor
  · intro h
    obtain ⟨σ, hσ, -⟩ := mem_iUnion₂.1 h
    exact ⟨σ, hσ⟩
  · rintro ⟨σ, hσ⟩
    exact mem_iUnion₂.2 ⟨σ, hσ, kBase_mem_kRay κ σ⟩

theorem mem_diff_kBase {κ : ℝ} {U : Set (HS d)} {q : KAmb d} (h1 : q ∈ kSusp κ U)
    (h2 : q ≠ kBase d) : q ∈ kSusp κ U \ {kBase d} :=
  ⟨h1, h2⟩

/-- A point of `e(U) ∖ p₀`, as a point of `E_κ(p₀) ∖ p₀`. -/
def kPunctOf {κ : ℝ} {U : Set (HS d)} {q : KAmb d} (h : q ∈ kSusp κ U \ {kBase d}) :
    kPunct κ d :=
  ⟨⟨q, (mem_kSusp_diff_iff.1 h).1⟩,
    mem_kPunct_iff.2 ⟨(mem_kSusp_diff_iff.1 h).2.1, (mem_kSusp_diff_iff.1 h).2.2.1⟩⟩

@[simp] theorem coe_kPunctOf {κ : ℝ} {U : Set (HS d)} {q : KAmb d}
    (h : q ∈ kSusp κ U \ {kBase d}) : ((kPunctOf h : kModel κ d) : KAmb d) = q := rfl

theorem kProj_kPunctOf {κ : ℝ} {U : Set (HS d)} {q : KAmb d} (h : q ∈ kSusp κ U \ {kBase d}) :
    kProj κ d (kPunctOf h) ∈ U :=
  mem_piece_kProj_iff.2 h

/-- The underlying point of `E_κ(p₀) ∖ p₀` in the ambient space. -/
abbrev kVal {κ : ℝ} (q : kPunct κ d) : KAmb d := ((q : kModel κ d) : KAmb d)

theorem continuous_kVal (κ : ℝ) : Continuous (kVal (κ := κ) (d := d)) :=
  continuous_subtype_val.comp continuous_subtype_val

theorem kVal_mem_kE {κ : ℝ} (q : kPunct κ d) : kVal q ∈ kE κ d := (mem_kPunct_iff'.1 q.2).1

theorem kVal_ne_kBase {κ : ℝ} (q : kPunct κ d) : kVal q ≠ kBase d := (mem_kPunct_iff'.1 q.2).2

theorem kVal_mem_kSusp {κ : ℝ} {U : Set (HS d)} (q : kPunct κ d) (h : kProj κ d q ∈ U) :
    kVal q ∈ kSusp κ U \ {kBase d} :=
  mem_piece_kProj_iff.1 h

theorem kVal_smul {κ : ℝ} (A : Causal.Flat.lorentz d) (q : kPunct κ d) :
    kVal (A • q) = kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (kVal q) := rfl

theorem kStraight_ne_kBase (κ : ℝ) {u : Causal.Minkowski d} (hu : u ≠ 0) :
    kStraight κ u ≠ kBase d := fun h => hu (by
  rw [← kStraightInv_kStraight κ u, h, kStraightInv_kBase])

/-- `Ξ_κ(u)`, `u ≠ 0`, as a point of `E_κ(p₀) ∖ p₀`. -/
def kStraightPunct (κ : ℝ) {u : Causal.Minkowski d} (hu : u ≠ 0) : kPunct κ d :=
  ⟨⟨kStraight κ u, (kStraight_mem_kE κ u).1⟩,
    mem_kPunct_iff'.2 ⟨kStraight_mem_kE κ u, kStraight_ne_kBase κ hu⟩⟩

@[simp] theorem kVal_kStraightPunct (κ : ℝ) {u : Causal.Minkowski d} (hu : u ≠ 0) :
    kVal (kStraightPunct κ hu) = kStraight κ u := rfl

theorem kProj_kStraightPunct (κ : ℝ) {u : Causal.Minkowski d} (hu : u ≠ 0) :
    kProj κ d (kStraightPunct κ hu) = rayNormalize (HS.pole d) u :=
  rayNormalize_kStraight κ _ hu

theorem kStraightInv_kVal_ne_zero {κ : ℝ} (q : kPunct κ d) : kStraightInv (kVal q) ≠ 0 :=
  kStraightInv_ne_zero (kVal_mem_kE q) (kVal_ne_kBase q)

theorem rayNormalize_kStraightInv_kVal {κ : ℝ} (q : kPunct κ d) :
    rayNormalize (HS.pole d) (kStraightInv (kVal q)) = kProj κ d q :=
  rayNormalize_kStraightInv _ (kVal_mem_kE q) (mem_kPunct_iff.1 q.2).2

/-- Every point of `E_κ(p₀) ∖ p₀` over `σ` is `Ξ_κ(t σ)` for `t = ‖Ξ_κ⁻¹ q‖ > 0`. -/
theorem kStraightInv_kVal_eq {κ : ℝ} (q : kPunct κ d) :
    kStraightInv (kVal q) = ‖kStraightInv (kVal q)‖ • ((kProj κ d q : HS d) : Causal.Minkowski d) := by
  rw [← rayNormalize_kStraightInv_kVal, coe_rayNormalize _ (kStraightInv_kVal_ne_zero q), smul_smul,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 (kStraightInv_kVal_ne_zero q)), one_smul]

end Points

/-! ### Finite atlases, and `e(Σ)` as the printed quotient -/

variable (d : ℕ) in
/-- **A finite atlas** of a `(SO₀(1,d), HSᵈ)`-manifold `S` (finite when `ι` is): charts
`c i` of the maximal atlas whose sources cover `S` (l.640–644: « the disjoint union of open
domains `U_i` in `HS²` »; `U_i = (c i).target`). -/
structure KAtlas (ι : Type*) (S : Type u) [TopologicalSpace S] [ChartedSpace (HS d) S] where
  /-- The charts. -/
  c : ι → OpenPartialHomeomorph S (HS d)
  mem : ∀ i, c i ∈ (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas S
  cover : ∀ x, ∃ i, x ∈ (c i).source

namespace KAtlas

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  (A : KAtlas d ι S)

/-- **Bounded chart changes**: for each pair of charts, the chart changes `g_ij ∈ SO₀(1,d)`
(germ-wise, on `U_ij`) form a bounded set of linear maps of `ℝ^{1,d}`. Every compact `S` has
such a finite atlas (`GX.KAtlas.exists_bounded`); the hypothesis is what makes the printed
quotient a cone at the vertex (see SCOPE). -/
def Bounded : Prop :=
  ∀ i j, ∃ C : ℝ, ∀ x ∈ (A.c i).source ∩ (A.c j).source, ∀ g : Causal.Flat.lorentz d,
    (∀ᶠ z in 𝓝 x, A.c j z = g • A.c i z) →
      ∀ u, ‖(g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) u‖ ≤ C * ‖u‖

variable (κ : ℝ)

/-- **The representatives**: the disjoint union of the `e(U_i)`, `U_i = (c i).target`, each with
the topology of `ℝ × ℝ^{1,d}` (l.650: « the disjoint union of the `e(U_i)` »). -/
abbrev Rep : Type _ := Σ i : ι, {q : KAmb d // q ∈ kSusp κ (A.c i).target}

/-- The point `[c_i, c_i⁻¹(σ), q]` of `e*(S)` given by a point `q` of `e(U_i) ∖ p₀`. -/
def pt (i : ι) (q : kPunct κ d) (h : kProj κ d q ∈ (A.c i).target) : KSuspReg κ d S :=
  GXGlue.mk (A.c i) (A.mem i) ((A.c i).symm (kProj κ d q)) q ((A.c i).map_target h)
    ((A.c i).right_inv h).symm

open Classical in
/-- **The quotient map** `⊔ e(U_i) → e(Σ) = e*(Σ) ∪ {p̄}`: `p₀ ↦ p̄` (`none`) in every piece,
`q ↦ [c_i, q]` off `p₀`. -/
def toOpt (a : A.Rep κ) : Option (KSuspReg κ d S) :=
  if h : a.2.1 = kBase d then none else
    some (A.pt κ a.1 (kPunctOf (mem_diff_kBase a.2.2 h)) (kProj_kPunctOf _))

end KAtlas

/-- **The κ-suspension with its vertex**, `e(Σ) = e*(Σ) ∪ {p̄}` over the finite atlas `A`: the
points are those of `e*(Σ)` (`some`) and the vertex `p̄` (`none`); the topology is the quotient
topology of the disjoint union of the `e(U_i)` (l.649–652; `GX.KAtlas.isQuotientMap_qV`). -/
def KSuspV {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
    (κ : ℝ) (_A : KAtlas d ι S) : Type u :=
  Option (KSuspReg κ d S)

namespace KSuspV

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  {κ : ℝ} {A : KAtlas d ι S}

instance : TopologicalSpace (KSuspV κ A) := TopologicalSpace.coinduced (A.toOpt κ) inferInstance

/-- **The vertex** `p̄`. -/
def vertex : KSuspV κ A := none

/-- The inclusion `e*(Σ) → e(Σ)`. -/
def ofReg (z : KSuspReg κ d S) : KSuspV κ A := some z

theorem ofReg_ne_vertex (z : KSuspReg κ d S) : (ofReg z : KSuspV κ A) ≠ vertex :=
  Option.some_ne_none z

theorem eq_vertex_or_ofReg (x : KSuspV κ A) : x = vertex ∨ ∃ z, x = ofReg z := by
  cases x with
  | none => exact Or.inl rfl
  | some z => exact Or.inr ⟨z, rfl⟩

end KSuspV

namespace KAtlas

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  (A : KAtlas d ι S) (κ : ℝ)

/-- The quotient map, into `e(Σ)`. -/
def qV : A.Rep κ → KSuspV κ A := A.toOpt κ

theorem continuous_qV : Continuous (A.qV κ) := continuous_coinduced_rng

/-- **The vertex is `p₀` in every piece** (l.650–652: « `p̄`, represented in every `e(U_i)` by
`p` »). -/
theorem qV_eq_vertex_iff (a : A.Rep κ) : A.qV κ a = KSuspV.vertex ↔ a.2.1 = kBase d := by
  unfold qV toOpt KSuspV.vertex
  split_ifs with h <;> simp [h]

/-- **The printed relation** (l.649–651: « identifying `q` in `e(U_ij)` with `g_ij(q)` in
`e(U_ji)` »): two representatives give the same point of `e(Σ)` iff both are `p₀`, or neither is,
they lie over the same point `x` of `Σ`, and `q' = diag(1, g) q` for the chart change `g` of the
two charts near `x` (germ-wise, DEC-213: SCOPE (a) of `GX.BBS.KappaSuspension`). -/
theorem qV_eq_qV_iff (a b : A.Rep κ) :
    A.qV κ a = A.qV κ b ↔ (a.2.1 = kBase d ∧ b.2.1 = kBase d) ∨
      (a.2.1 ≠ kBase d ∧ b.2.1 ≠ kBase d ∧
        (A.c a.1).symm (rayNormalize (HS.pole d) a.2.1.2) =
          (A.c b.1).symm (rayNormalize (HS.pole d) b.2.1.2) ∧
        ∃ g : Causal.Flat.lorentz d,
          (∀ᶠ z in 𝓝 ((A.c a.1).symm (rayNormalize (HS.pole d) a.2.1.2)),
            A.c b.1 z = g • A.c a.1 z) ∧
          b.2.1 = kLin (g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) a.2.1) := by
  change A.toOpt κ a = A.toOpt κ b ↔ _
  unfold toOpt
  by_cases ha : a.2.1 = kBase d <;> by_cases hb : b.2.1 = kBase d
  · simp [ha, hb]
  · simp [ha, hb]
  · simp [ha, hb]
  · rw [dif_neg ha, dif_neg hb, Option.some_inj]
    refine Iff.trans ?_ (or_iff_right fun h => ha h.1).symm
    refine Iff.trans ?_ (and_iff_right ha).symm
    refine Iff.trans ?_ (and_iff_right hb).symm
    unfold pt
    rw [GXGlue.mk_eq_mk_iff]
    refine and_congr Iff.rfl (exists_congr fun g => and_congr Iff.rfl ?_)
    constructor
    · intro h; exact congrArg kVal h
    · intro h; exact Subtype.ext (Subtype.ext h)

theorem mem_kSusp_of_chartFun {i : ι} {z : KSuspReg κ d S} (hz : GXGlue.proj z ∈ (A.c i).source) :
    kVal (GXGlue.chartFun (A.c i) (A.mem i) z) ∈ kSusp κ (A.c i).target :=
  (kVal_mem_kSusp _ (by rw [GXGlue.proj_chartFun hz]; exact (A.c i).map_source hz)).1

/-- **Every point of `e*(Σ)` over `U_i` is represented in `e(U_i)`**, by its chart value. -/
theorem qV_chartFun {i : ι} {z : KSuspReg κ d S} (hz : GXGlue.proj z ∈ (A.c i).source) :
    A.qV κ ⟨i, ⟨_, A.mem_kSusp_of_chartFun κ hz⟩⟩ = KSuspV.ofReg z := by
  unfold qV toOpt KSuspV.ofReg
  rw [dif_neg (kVal_ne_kBase _)]
  congr 1
  unfold pt
  conv_rhs => rw [← GXGlue.mk_chartFun (hc := A.mem i) hz]
  refine GXGlue.mk_congr_point ?_
  change (A.c i).symm (kProj κ d (GXGlue.chartFun (A.c i) (A.mem i) z)) = _
  rw [GXGlue.proj_chartFun hz, (A.c i).left_inv hz]

/-- **The quotient map is onto** (for `Σ ≠ ∅`). -/
theorem qV_surjective [Nonempty S] : Function.Surjective (A.qV κ) := by
  intro x
  rcases KSuspV.eq_vertex_or_ofReg x with rfl | ⟨z, rfl⟩
  · obtain ⟨i, hi⟩ := A.cover (Classical.arbitrary S)
    have h : kBase d ∈ kSusp κ (A.c i).target :=
      kBase_mem_kSusp_iff.2 ⟨_, (A.c i).map_source hi⟩
    exact ⟨⟨i, ⟨kBase d, h⟩⟩, (A.qV_eq_vertex_iff κ _).2 rfl⟩
  · obtain ⟨i, hi⟩ := A.cover (GXGlue.proj z)
    exact ⟨_, A.qV_chartFun κ hi⟩

/-- **`e(Σ)` is the quotient of `⊔ e(U_i)`** (l.649–651), its topology the quotient topology. -/
theorem isQuotientMap_qV [Nonempty S] : Topology.IsQuotientMap (A.qV κ) :=
  ⟨⟨rfl⟩, A.qV_surjective κ⟩

end KAtlas


/-! ### The radial gauge, and `e*(Σ) ≅ Σ × ℝ` -/

namespace KAtlas

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  (A : KAtlas d ι S) (κ : ℝ)

/-- The radius of `z ∈ e*(Σ)` read in the chart `c_i`: `‖Ξ_κ⁻¹(c_i z)‖` (meaningful over
`U_i`). -/
def N (i : ι) (z : KSuspReg κ d S) : ℝ :=
  ‖kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) z))‖

theorem N_pos (i : ι) (z : KSuspReg κ d S) : 0 < A.N κ i z :=
  norm_pos_iff.2 (kStraightInv_kVal_ne_zero _)

theorem continuousOn_N (i : ι) :
    ContinuousOn (A.N κ i) (GXGlue.proj ⁻¹' (A.c i).source) := by
  have h := GXGlue.continuousOn_chartFun (π := kProj κ d) (A.c i) (A.mem i)
  refine continuous_norm.comp_continuousOn ?_
  exact continuousOn_kStraightInv.comp ((continuous_kVal κ).comp_continuousOn h)
    fun z _ => (kVal_mem_kE _).2

/-- **Chart changes act linearly on the straightened radius**: over a point `x` of `U_i ∩ U_j`
the chart change `g` reads `c_j z = g • c_i z` for every `z` over `x`. -/
theorem exists_transition {i j : ι} {x : S} (hi : x ∈ (A.c i).source)
    (hj : x ∈ (A.c j).source) :
    ∃ g : Causal.Flat.lorentz d, (∀ᶠ z in 𝓝 x, A.c j z = g • A.c i z) ∧
      ∀ z : KSuspReg κ d S, GXGlue.proj z = x →
        kStraightInv (kVal (GXGlue.chartFun (A.c j) (A.mem j) z)) =
          (g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d)
            (kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) z))) := by
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_maximalAtlas (A.mem i) (A.mem j) hi hj
  refine ⟨g, hg, fun z hz => ?_⟩
  subst hz
  have h : GXGlue.chartFun (A.c j) (A.mem j) z = g • GXGlue.chartFun (A.c i) (A.mem i) z := by
    conv_lhs => rw [← GXGlue.mk_chartFun (hc := A.mem i) hi]
    exact GXGlue.chartFun_mk_of_eventually (hx := hj) hg
  rw [h, kVal_smul, kStraightInv_kLin]

/-- The point `[c_i, σ, Ξ_κ(t c_i(σ))]` of `e*(Σ)`, at radius `t` on the ray over `σ ∈ U_i`. -/
def rayPt (i : ι) (σ : S) (hσ : σ ∈ (A.c i).source) (t : ℝ) (ht : 0 < t) : KSuspReg κ d S :=
  GXGlue.mk (A.c i) (A.mem i) σ
    (kStraightPunct κ (smul_ne_zero ht.ne' (raySphere_ne_zero (A.c i σ)))) hσ (by
      rw [kProj_kStraightPunct, rayNormalize_smul_of_pos _ (raySphere_ne_zero _) ht,
        rayNormalize_raySphere])

@[simp] theorem proj_rayPt (i : ι) (σ : S) (hσ : σ ∈ (A.c i).source) (t : ℝ) (ht : 0 < t) :
    GXGlue.proj (A.rayPt κ i σ hσ t ht) = σ := rfl

theorem rayPt_congr {i : ι} {σ σ' : S} {hσ : σ ∈ (A.c i).source} {hσ' : σ' ∈ (A.c i).source}
    {t t' : ℝ} {ht : 0 < t} {ht' : 0 < t'} (h : σ = σ') (h' : t = t') :
    A.rayPt κ i σ hσ t ht = A.rayPt κ i σ' hσ' t' ht' := by
  subst h h'; rfl

theorem kStraightInv_chartFun_rayPt (i : ι) (σ : S) (hσ : σ ∈ (A.c i).source) (t : ℝ)
    (ht : 0 < t) :
    kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) (A.rayPt κ i σ hσ t ht))) =
      t • ((A.c i σ : HS d) : Causal.Minkowski d) := by
  unfold rayPt
  rw [GXGlue.chartFun_mk, kVal_kStraightPunct, kStraightInv_kStraight]

theorem N_rayPt_self (i : ι) (σ : S) (hσ : σ ∈ (A.c i).source) (t : ℝ) (ht : 0 < t) :
    A.N κ i (A.rayPt κ i σ hσ t ht) = t := by
  unfold N
  rw [kStraightInv_chartFun_rayPt, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs,
    abs_of_pos ht]

/-- **Homogeneity in every chart**: the radius read in `c_j` along a ray of `c_i` is linear. -/
theorem N_rayPt {i j : ι} (σ : S) (hσ : σ ∈ (A.c i).source) (hj : σ ∈ (A.c j).source) (t : ℝ)
    (ht : 0 < t) : A.N κ j (A.rayPt κ i σ hσ t ht) = t * A.N κ j (A.rayPt κ i σ hσ 1 one_pos) := by
  obtain ⟨g, -, hg⟩ := A.exists_transition κ hσ hj
  unfold N
  rw [hg _ rfl, hg _ rfl, kStraightInv_chartFun_rayPt, kStraightInv_chartFun_rayPt, map_smul,
    map_smul, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht, norm_one, one_mul]

theorem mk_congr_q {c : OpenPartialHomeomorph S (HS d)}
    {hc : c ∈ (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas S} {x : S}
    {q q' : kPunct κ d} {hx : x ∈ c.source} {hq : kProj κ d q = c x}
    {hq' : kProj κ d q' = c x} (h : q = q') :
    (GXGlue.mk c hc x q hx hq : KSuspReg κ d S) = GXGlue.mk c hc x q' hx hq' := by
  subst h; rfl

/-- **Every point over `U_i` lies on the ray of `c_i`**, at radius `N_i z`. -/
theorem eq_rayPt {i : ι} {z : KSuspReg κ d S} (hz : GXGlue.proj z ∈ (A.c i).source) :
    z = A.rayPt κ i (GXGlue.proj z) hz (A.N κ i z) (A.N_pos κ i z) := by
  conv_lhs => rw [← GXGlue.mk_chartFun (hc := A.mem i) hz]
  unfold rayPt
  refine mk_congr_q κ (Subtype.ext (Subtype.ext ?_))
  change kVal (GXGlue.chartFun (A.c i) (A.mem i) z) = kStraight κ _
  have h := kStraightInv_kVal_eq (GXGlue.chartFun (A.c i) (A.mem i) z)
  rw [GXGlue.proj_chartFun hz] at h
  change _ = kStraight κ (‖kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) z))‖ •
    ((A.c i (GXGlue.proj z) : HS d) : Causal.Minkowski d))
  rw [← h, kStraight_kStraightInv (kVal_mem_kE _)]

variable [Fintype ι] (ρ : PartitionOfUnity ι S)

/-- **The radial gauge** of `e*(Σ)`: `G(z) = Σ_i ρ_i(x) ‖Ξ_κ⁻¹(c_i z)‖` for a partition of unity
`ρ` subordinate to the atlas. Positive, continuous, and linear along every ray
(`GX.KAtlas.gauge_rayPt`): the chosen trivialisation of NOTES-3+1 N6. -/
def gauge (z : KSuspReg κ d S) : ℝ := ∑ i, ρ i (GXGlue.proj z) * A.N κ i z

variable {A ρ}

theorem sum_rho (x : S) : ∑ i, ρ i x = 1 := by
  rw [← finsum_eq_sum_of_fintype]; exact ρ.sum_eq_one (mem_univ x)

omit [Fintype ι] in
theorem rho_eq_zero (hρ : ρ.IsSubordinate fun i => (A.c i).source) {i : ι} {x : S}
    (hx : x ∉ (A.c i).source) : ρ i x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (hρ i h)

theorem exists_rho_pos (x : S) : ∃ i, 0 < ρ i x := by
  by_contra h
  simp only [not_exists, not_lt] at h
  have h0 : ∀ i, ρ i x = 0 := fun i => le_antisymm (h i) (ρ.nonneg i x)
  have := sum_rho (ρ := ρ) x
  simp [h0] at this

variable (A ρ) in
theorem gauge_pos (z : KSuspReg κ d S) : 0 < A.gauge κ ρ z := by
  obtain ⟨i, hi⟩ := exists_rho_pos (ρ := ρ) (GXGlue.proj z)
  exact Finset.sum_pos' (fun j _ => mul_nonneg (ρ.nonneg j _) (A.N_pos κ j z).le)
    ⟨i, Finset.mem_univ _, mul_pos hi (A.N_pos κ i z)⟩

theorem continuous_gauge (hρ : ρ.IsSubordinate fun i => (A.c i).source) :
    Continuous (A.gauge κ ρ) := by
  refine continuous_finsetSum _ fun i _ => continuous_iff_continuousAt.2 fun z => ?_
  by_cases h : GXGlue.proj z ∈ tsupport (ρ i)
  · have hs : GXGlue.proj z ∈ (A.c i).source := hρ i h
    exact (((ρ i).continuous.comp GXGlue.continuous_proj).continuousAt).mul
      ((A.continuousOn_N κ i).continuousAt
        (((A.c i).open_source.preimage GXGlue.continuous_proj).mem_nhds hs))
  · have ho : IsOpen (GXGlue.proj ⁻¹' (tsupport (ρ i))ᶜ : Set (KSuspReg κ d S)) :=
      (isClosed_tsupport _).isOpen_compl.preimage GXGlue.continuous_proj
    have hev : (fun _ : KSuspReg κ d S => (0 : ℝ)) =ᶠ[𝓝 z]
        fun w => ρ i (GXGlue.proj w) * A.N κ i w := by
      filter_upwards [ho.mem_nhds h] with w hw
      rw [image_eq_zero_of_notMem_tsupport hw, zero_mul]
    exact continuousAt_const.congr hev

/-- **The gauge is linear along the rays.** -/
theorem gauge_rayPt (hρ : ρ.IsSubordinate fun i => (A.c i).source) (i : ι) (σ : S)
    (hσ : σ ∈ (A.c i).source) (t : ℝ) (ht : 0 < t) :
    A.gauge κ ρ (A.rayPt κ i σ hσ t ht) = t * A.gauge κ ρ (A.rayPt κ i σ hσ 1 one_pos) := by
  unfold gauge
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [proj_rayPt]
  by_cases hj : σ ∈ (A.c j).source
  · rw [A.N_rayPt κ σ hσ hj t ht]; ring
  · rw [rho_eq_zero hρ hj]; ring

theorem gauge_eq (hρ : ρ.IsSubordinate fun i => (A.c i).source) {i : ι} {z : KSuspReg κ d S}
    (hz : GXGlue.proj z ∈ (A.c i).source) :
    A.gauge κ ρ z = A.N κ i z * A.gauge κ ρ (A.rayPt κ i (GXGlue.proj z) hz 1 one_pos) := by
  have h := gauge_rayPt (κ := κ) hρ i (GXGlue.proj z) hz (A.N κ i z) (A.N_pos κ i z)
  rwa [← A.eq_rayPt κ hz] at h

/-- **A point of `e*(Σ)` is determined by its projection and its gauge.** -/
theorem eq_of_proj_gauge (hρ : ρ.IsSubordinate fun i => (A.c i).source)
    {z w : KSuspReg κ d S} (hp : GXGlue.proj z = GXGlue.proj w)
    (hg : A.gauge κ ρ z = A.gauge κ ρ w) : z = w := by
  obtain ⟨i, hi⟩ := A.cover (GXGlue.proj z)
  have hw : GXGlue.proj w ∈ (A.c i).source := hp ▸ hi
  rw [gauge_eq κ hρ hi, gauge_eq κ hρ hw,
    A.rayPt_congr κ (hσ' := hi) (ht' := one_pos) hp.symm rfl] at hg
  have hN : A.N κ i z = A.N κ i w :=
    mul_right_cancel₀ (A.gauge_pos κ ρ _).ne' hg
  rw [A.eq_rayPt κ hi, A.eq_rayPt κ hw]
  exact A.rayPt_congr κ hp hN

variable (A ρ) in
/-- The gauge of the unit point over `σ` in the chart `c_i`. -/
def unitGauge (i : ι) (σ : S) (hσ : σ ∈ (A.c i).source) : ℝ :=
  A.gauge κ ρ (A.rayPt κ i σ hσ 1 one_pos)

variable (A ρ) in
/-- **The inverse trivialisation** `Σ × ]0, ∞[ → e*(Σ)`: the point over `σ` of gauge `r`. -/
def ofProd (p : S × Ioi (0 : ℝ)) : KSuspReg κ d S :=
  A.rayPt κ (A.cover p.1).choose p.1 (A.cover p.1).choose_spec
    ((p.2 : ℝ) / A.unitGauge κ ρ _ p.1 (A.cover p.1).choose_spec)
    (div_pos p.2.2 (A.gauge_pos κ ρ _))

@[simp] theorem proj_ofProd (p : S × Ioi (0 : ℝ)) : GXGlue.proj (A.ofProd κ ρ p) = p.1 := rfl

theorem gauge_ofProd (hρ : ρ.IsSubordinate fun i => (A.c i).source) (p : S × Ioi (0 : ℝ)) :
    A.gauge κ ρ (A.ofProd κ ρ p) = p.2 := by
  unfold ofProd
  rw [gauge_rayPt κ hρ]
  exact div_mul_cancel₀ _ (A.gauge_pos κ ρ _).ne'

theorem ofProd_proj_gauge (hρ : ρ.IsSubordinate fun i => (A.c i).source) (z : KSuspReg κ d S) :
    A.ofProd κ ρ (GXGlue.proj z, ⟨A.gauge κ ρ z, A.gauge_pos κ ρ z⟩) = z :=
  eq_of_proj_gauge κ hρ (proj_ofProd κ _) (gauge_ofProd κ hρ _)

omit [Fintype ι] in
variable (A) in
theorem continuous_rayPt (i : ι) :
    Continuous fun p : {p : S × ℝ // p.1 ∈ (A.c i).source ∧ 0 < p.2} =>
      A.rayPt κ i p.1.1 p.2.1 p.1.2 p.2.2 := by
  have hc : Continuous fun p : {p : S × ℝ // p.1 ∈ (A.c i).source ∧ 0 < p.2} =>
      ((A.c i p.1.1 : HS d) : Causal.Minkowski d) :=
    continuous_subtype_val.comp ((A.c i).continuousOn.comp_continuous
      (continuous_fst.comp continuous_subtype_val) fun p => p.2.1)
  have hq : Continuous fun p : {p : S × ℝ // p.1 ∈ (A.c i).source ∧ 0 < p.2} =>
      kStraightPunct κ (smul_ne_zero p.2.2.ne' (raySphere_ne_zero (A.c i p.1.1))) := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact (continuous_kStraight κ).comp ((continuous_snd.comp continuous_subtype_val).smul hc)
  exact GXGlue.continuous_qmk.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk hq) _))

theorem continuous_unitGauge (hρ : ρ.IsSubordinate fun i => (A.c i).source) (i : ι) :
    Continuous fun σ : (A.c i).source => A.unitGauge κ ρ i σ σ.2 :=
  (continuous_gauge κ hρ).comp ((A.continuous_rayPt κ i).comp
    (Continuous.subtype_mk (continuous_subtype_val.prodMk continuous_const) fun σ => ⟨σ.2, one_pos⟩))

theorem ofProd_eq (hρ : ρ.IsSubordinate fun i => (A.c i).source) {i : ι} (p : S × Ioi (0 : ℝ))
    (h : p.1 ∈ (A.c i).source) :
    A.ofProd κ ρ p = A.rayPt κ i p.1 h ((p.2 : ℝ) / A.unitGauge κ ρ i p.1 h)
      (div_pos p.2.2 (A.gauge_pos κ ρ _)) := by
  refine eq_of_proj_gauge κ hρ ((proj_ofProd κ p).trans (A.proj_rayPt κ i p.1 h _ _).symm) ?_
  rw [gauge_ofProd κ hρ, gauge_rayPt κ hρ]
  exact (div_mul_cancel₀ _ (A.gauge_pos κ ρ _).ne').symm

/-- **The inverse trivialisation is continuous.** -/
theorem continuous_ofProd (hρ : ρ.IsSubordinate fun i => (A.c i).source) :
    Continuous (A.ofProd κ ρ) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨i, hi⟩ := A.cover p.1
  set W : Set (S × Ioi (0 : ℝ)) := {p | p.1 ∈ (A.c i).source}
  have hW : IsOpen W := (A.c i).open_source.preimage continuous_fst
  have hF : Continuous fun p : W => A.rayPt κ i p.1.1 p.2 ((p.1.2 : ℝ) /
      A.unitGauge κ ρ i p.1.1 p.2) (div_pos p.1.2.2 (A.gauge_pos κ ρ _)) := by
    have h1 : Continuous fun p : W => ((p.1.2 : Ioi (0 : ℝ)) : ℝ) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have h2 : Continuous fun p : W => A.unitGauge κ ρ i p.1.1 p.2 :=
      (continuous_unitGauge κ hρ i).comp (Continuous.subtype_mk
        (continuous_fst.comp continuous_subtype_val) fun p => p.2)
    have hpair : Continuous fun p : W =>
        ((p.1.1, (p.1.2 : ℝ) / A.unitGauge κ ρ i p.1.1 p.2) : S × ℝ) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        (h1.div h2 fun p => (A.gauge_pos κ ρ _).ne')
    exact (A.continuous_rayPt κ i).comp
      (hpair.subtype_mk fun p => ⟨p.2, div_pos p.1.2.2 (A.gauge_pos κ ρ _)⟩)
  have hon : ContinuousOn (A.ofProd κ ρ) W := by
    rw [continuousOn_iff_continuous_restrict]
    refine hF.congr fun p => ?_
    exact (ofProd_eq κ hρ p.1 p.2).symm
  exact hon.continuousAt (hW.mem_nhds hi)

variable (A ρ) in
/-- **`e*(Σ) ≅ Σ × ]0, ∞[`** (l.654–656: « homeomorphic to `Σ × ℝ` »), `z ↦ (x, G(z))`, over
the projection; the trivialisation is the gauge `G` of `ρ`. -/
def regHomeo (hρ : ρ.IsSubordinate fun i => (A.c i).source) :
    KSuspReg κ d S ≃ₜ S × Ioi (0 : ℝ) where
  toFun z := (GXGlue.proj z, ⟨A.gauge κ ρ z, A.gauge_pos κ ρ z⟩)
  invFun := A.ofProd κ ρ
  left_inv z := ofProd_proj_gauge κ hρ z
  right_inv p := Prod.ext rfl (Subtype.ext (gauge_ofProd κ hρ p))
  continuous_toFun :=
    GXGlue.continuous_proj.prodMk ((continuous_gauge κ hρ).subtype_mk _)
  continuous_invFun := continuous_ofProd κ hρ

variable (A ρ) in
/-- **`e*(Σ) ≅ Σ × ℝ`**, through `log`. -/
def regHomeoReal (hρ : ρ.IsSubordinate fun i => (A.c i).source) : KSuspReg κ d S ≃ₜ S × ℝ :=
  (A.regHomeo κ ρ hρ).trans
    ((Homeomorph.refl S).prodCongr Real.expOrderIso.toHomeomorph.symm)

theorem fst_regHomeoReal (hρ : ρ.IsSubordinate fun i => (A.c i).source) (z : KSuspReg κ d S) :
    (A.regHomeoReal κ ρ hρ z).1 = GXGlue.proj z := rfl

end KAtlas


/-! ### The vertex: `e(Σ)` is the cone over `Σ` -/

namespace KAtlas

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  (A : KAtlas d ι S) (κ : ℝ)

/-- **The inclusion `e*(Σ) → e(Σ)` is continuous.** -/
theorem continuous_ofReg : Continuous (KSuspV.ofReg : KSuspReg κ d S → KSuspV κ A) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  obtain ⟨i, hi⟩ := A.cover (GXGlue.proj z)
  have hO : IsOpen (GXGlue.proj ⁻¹' (A.c i).source : Set (KSuspReg κ d S)) :=
    (A.c i).open_source.preimage GXGlue.continuous_proj
  have hcont : ContinuousOn (KSuspV.ofReg : KSuspReg κ d S → KSuspV κ A)
      (GXGlue.proj ⁻¹' (A.c i).source) := by
    rw [continuousOn_iff_continuous_restrict]
    have hval : Continuous fun w : (GXGlue.proj ⁻¹' (A.c i).source : Set (KSuspReg κ d S)) =>
        kVal (GXGlue.chartFun (A.c i) (A.mem i) (w : KSuspReg κ d S)) :=
      (continuous_kVal κ).comp ((GXGlue.continuousOn_chartFun (A.c i) (A.mem i)).comp_continuous
        continuous_subtype_val fun w => w.2)
    have hF : Continuous fun w : (GXGlue.proj ⁻¹' (A.c i).source : Set (KSuspReg κ d S)) =>
        A.qV κ ⟨i, ⟨_, A.mem_kSusp_of_chartFun κ w.2⟩⟩ :=
      (A.continuous_qV κ).comp (continuous_sigmaMk.comp (hval.subtype_mk _))
    exact hF.congr fun w => A.qV_chartFun κ w.2
  exact hcont.continuousAt (hO.mem_nhds hi)

theorem qV_of_ne (i : ι) (q : {q : KAmb d // q ∈ kSusp κ (A.c i).target}) (h : q.1 ≠ kBase d) :
    A.qV κ ⟨i, q⟩ = KSuspV.ofReg (A.pt κ i (kPunctOf (mem_diff_kBase q.2 h)) (kProj_kPunctOf _)) := by
  unfold qV toOpt
  rw [dif_neg h]
  rfl

theorem continuous_pt (i : ι) :
    Continuous fun q : {q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} // q.1 ≠ kBase d} =>
      A.pt κ i (kPunctOf (mem_diff_kBase q.1.2 q.2)) (kProj_kPunctOf _) := by
  have hq : Continuous fun q : {q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} // q.1 ≠ kBase d} =>
      kPunctOf (mem_diff_kBase q.1.2 q.2) :=
    Continuous.subtype_mk (Continuous.subtype_mk
      (continuous_subtype_val.comp continuous_subtype_val) _) _
  have hx : Continuous fun q : {q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} // q.1 ≠ kBase d} =>
      (A.c i).symm (kProj κ d (kPunctOf (mem_diff_kBase q.1.2 q.2))) :=
    (A.c i).continuousOn_symm.comp_continuous ((kProj κ d).continuous.comp hq)
      fun q => kProj_kPunctOf _
  exact GXGlue.continuous_qmk.comp (continuous_sigmaMk.comp
    (Continuous.subtype_mk (hx.prodMk hq) _))

/-- **`e*(Σ)` is the open subspace `e(Σ) ∖ p̄`** (l.654), for every finite atlas: the inclusion
is an open embedding. -/
theorem isOpenEmbedding_ofReg :
    IsOpenEmbedding (KSuspV.ofReg : KSuspReg κ d S → KSuspV κ A) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (A.continuous_ofReg κ)
    (fun _ _ h => Option.some_inj.1 h) fun W hW => ?_
  rw [isOpen_coinduced]
  change IsOpen (A.qV κ ⁻¹' _)
  rw [isOpen_sigma_iff]
  intro i
  have hO : IsOpen {q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} | q.1 ≠ kBase d} :=
    isOpen_ne_fun continuous_subtype_val continuous_const
  have he : Sigma.mk i ⁻¹' (A.qV κ ⁻¹' (KSuspV.ofReg '' W)) = Subtype.val ''
      ((fun q : {q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} // q.1 ≠ kBase d} =>
        A.pt κ i (kPunctOf (mem_diff_kBase q.1.2 q.2)) (kProj_kPunctOf _)) ⁻¹' W) := by
    ext q
    simp only [mem_preimage, mem_image]
    by_cases h : q.1 = kBase d
    · rw [(A.qV_eq_vertex_iff κ _).2 h]
      constructor
      · rintro ⟨z, -, hz⟩; exact absurd hz (KSuspV.ofReg_ne_vertex z)
      · rintro ⟨q', -, rfl⟩; exact absurd h q'.2
    · rw [A.qV_of_ne κ i q h]
      constructor
      · rintro ⟨z, hz, hz'⟩
        refine ⟨⟨q, h⟩, ?_, rfl⟩
        have : z = _ := Option.some_inj.1 hz'
        rw [← this]; exact hz
      · rintro ⟨q', hq', rfl⟩
        exact ⟨_, hq', rfl⟩
  rw [he]
  exact hO.isOpenMap_subtype_val _ (hW.preimage (A.continuous_pt κ i))

theorem norm_lorentz_apply_le (g : Causal.Flat.lorentz d) (u : Causal.Minkowski d) :
    ‖(g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) u‖ ≤
      ‖LinearMap.toContinuousLinearMap
        ((g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : Causal.Minkowski d →ₗ[ℝ]
          Causal.Minkowski d)‖ * ‖u‖ :=
  (LinearMap.toContinuousLinearMap
    ((g : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : Causal.Minkowski d →ₗ[ℝ]
      Causal.Minkowski d)).le_opNorm u

variable [Fintype ι] {ρ : PartitionOfUnity ι S}

/-- **With bounded chart changes, the gauge is dominated by the radius in any chart.** -/
theorem gauge_le (hρ : ρ.IsSubordinate fun i => (A.c i).source) (hB : A.Bounded) (i : ι) :
    ∃ C : ℝ, ∀ z : KSuspReg κ d S, GXGlue.proj z ∈ (A.c i).source →
      A.gauge κ ρ z ≤ C * ‖kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) z))‖ := by
  choose C hC using hB i
  refine ⟨∑ j, |C j|, fun z hz => ?_⟩
  unfold gauge
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  set u := kStraightInv (kVal (GXGlue.chartFun (A.c i) (A.mem i) z))
  by_cases hj : GXGlue.proj z ∈ (A.c j).source
  · obtain ⟨g, hg, hg'⟩ := A.exists_transition κ hz hj
    have h1 : A.N κ j z ≤ |C j| * ‖u‖ := by
      unfold N
      rw [hg' z rfl]
      exact (hC j _ ⟨hz, hj⟩ g hg _).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))
    calc ρ j (GXGlue.proj z) * A.N κ j z ≤ ρ j (GXGlue.proj z) * (|C j| * ‖u‖) :=
          mul_le_mul_of_nonneg_left h1 (ρ.nonneg _ _)
      _ ≤ 1 * (|C j| * ‖u‖) := mul_le_mul_of_nonneg_right (ρ.le_one _ _) (by positivity)
      _ = |C j| * ‖u‖ := one_mul _
  · rw [rho_eq_zero hρ hj, zero_mul]; positivity

/-- **Some chart reads every point at a radius at most `#ι` times its gauge.** -/
theorem exists_N_le_gauge (hρ : ρ.IsSubordinate fun i => (A.c i).source) [Nonempty ι]
    (z : KSuspReg κ d S) :
    ∃ j, GXGlue.proj z ∈ (A.c j).source ∧ A.N κ j z ≤ Fintype.card ι * A.gauge κ ρ z := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => ρ j (GXGlue.proj z))
    Finset.univ_nonempty
  have hsum : (1 : ℝ) ≤ Fintype.card ι * ρ j (GXGlue.proj z) := by
    calc (1 : ℝ) = ∑ k, ρ k (GXGlue.proj z) := (sum_rho _).symm
      _ ≤ ∑ _k : ι, ρ j (GXGlue.proj z) := Finset.sum_le_sum fun k _ => hj k (Finset.mem_univ k)
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hpos : 0 < ρ j (GXGlue.proj z) := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))
      (not_lt.1 h)
    linarith
  refine ⟨j, ?_, ?_⟩
  · by_contra h
    rw [rho_eq_zero hρ h] at hpos
    exact lt_irrefl _ hpos
  · have hterm : ρ j (GXGlue.proj z) * A.N κ j z ≤ A.gauge κ ρ z :=
      Finset.single_le_sum (f := fun k => ρ k (GXGlue.proj z) * A.N κ k z)
        (fun k _ => mul_nonneg (ρ.nonneg _ _) (A.N_pos κ k z).le) (Finset.mem_univ j)
    calc A.N κ j z = 1 * A.N κ j z := (one_mul _).symm
      _ ≤ (Fintype.card ι * ρ j (GXGlue.proj z)) * A.N κ j z :=
          mul_le_mul_of_nonneg_right hsum (A.N_pos κ j z).le
      _ = Fintype.card ι * (ρ j (GXGlue.proj z) * A.N κ j z) := mul_assoc _ _ _
      _ ≤ Fintype.card ι * A.gauge κ ρ z :=
          mul_le_mul_of_nonneg_left hterm (Nat.cast_nonneg _)

variable [Nonempty S]

variable (ρ) in
/-- **The cone map** `e(Σ) → susp(Σ)`: `p̄ ↦ O`, `z ↦ [x, G(z)]`. -/
def toSusp (x : KSuspV κ A) : Susp S :=
  Option.elim (x : Option (KSuspReg κ d S)) (Susp.mk (Classical.arbitrary S, 0))
    fun z => Susp.mk (GXGlue.proj z, (⟨A.gauge κ ρ z, (A.gauge_pos κ ρ z).le⟩ : NNReal))

theorem toSusp_vertex_eq :
    A.toSusp κ ρ KSuspV.vertex = Susp.mk (Classical.arbitrary S, 0) := rfl

/-- **`p̄ ↦ O`**: the vertex goes to the cone point. -/
theorem toSusp_vertex : A.toSusp κ ρ KSuspV.vertex ∈ (Susp.O : Set (Susp S)) :=
  Susp.mk_mem_O.2 rfl

theorem toSusp_ofReg (z : KSuspReg κ d S) :
    A.toSusp κ ρ (KSuspV.ofReg z) =
      Susp.mk (GXGlue.proj z, (⟨A.gauge κ ρ z, (A.gauge_pos κ ρ z).le⟩ : NNReal)) := rfl

theorem toSusp_ofReg_not_mem_O (z : KSuspReg κ d S) :
    A.toSusp κ ρ (KSuspV.ofReg z) ∉ (Susp.O : Set (Susp S)) := by
  rw [toSusp_ofReg, Susp.mk_mem_O]
  intro h
  have := congrArg (fun r : NNReal => (r : ℝ)) h
  exact (A.gauge_pos κ ρ z).ne' this

variable (ρ) in
/-- **The inverse cone map** `susp(Σ) → e(Σ)`: `O ↦ p̄`, `[σ, r] ↦` the point over `σ` of
gauge `r`. -/
def ofSusp : Susp S → KSuspV κ A :=
  Quotient.lift (fun p : S × NNReal => if h : (0 : ℝ) < p.2 then
      KSuspV.ofReg (A.ofProd κ ρ (p.1, ⟨p.2, h⟩)) else KSuspV.vertex) (by
    intro a b h
    rcases h with rfl | ⟨ha, hb⟩
    · rfl
    · simp only [ha, hb, NNReal.coe_zero, lt_self_iff_false, dif_neg, not_false_eq_true])

omit [Nonempty S] in
theorem ofSusp_mk (p : S × NNReal) :
    A.ofSusp κ ρ (Susp.mk p) = if h : (0 : ℝ) < p.2 then
      KSuspV.ofReg (A.ofProd κ ρ (p.1, ⟨p.2, h⟩)) else KSuspV.vertex := rfl

omit [Nonempty S] in
theorem ofSusp_of_mem_O {y : Susp S} (hy : y ∈ (Susp.O : Set (Susp S))) :
    A.ofSusp κ ρ y = KSuspV.vertex := by
  obtain ⟨p, rfl⟩ := Susp.mk_surjective y
  have hp : p.2 = 0 := hy
  rw [ofSusp_mk, dif_neg (by rw [hp]; simp)]

theorem ofSusp_toSusp (hρ : ρ.IsSubordinate fun i => (A.c i).source) (x : KSuspV κ A) :
    A.ofSusp κ ρ (A.toSusp κ ρ x) = x := by
  rcases KSuspV.eq_vertex_or_ofReg x with rfl | ⟨z, rfl⟩
  · exact A.ofSusp_of_mem_O κ (A.toSusp_vertex κ)
  · rw [toSusp_ofReg, ofSusp_mk]
    exact (dif_pos (A.gauge_pos κ ρ z)).trans (congrArg KSuspV.ofReg (ofProd_proj_gauge κ hρ z))

theorem toSusp_ofSusp (hρ : ρ.IsSubordinate fun i => (A.c i).source) (y : Susp S) :
    A.toSusp κ ρ (A.ofSusp κ ρ y) = y := by
  obtain ⟨p, rfl⟩ := Susp.mk_surjective y
  rw [ofSusp_mk]
  split_ifs with h
  · rw [toSusp_ofReg]
    congr 1
    exact Prod.ext rfl (NNReal.eq (gauge_ofProd κ hρ _))
  · have hp : p.2 = 0 := NNReal.coe_eq_zero.1 (le_antisymm (not_lt.1 h) p.2.2)
    rw [toSusp_vertex_eq]
    exact Susp.mk_eq_mk.2 (Or.inr ⟨rfl, hp⟩)

/-- **The cone map is continuous** — the step that uses the bounded chart changes: near `p₀` in
`e(U_i)` the gauge is at most a constant times the radius read in `c_i`. -/
theorem continuous_toSusp (hρ : ρ.IsSubordinate fun i => (A.c i).source) (hB : A.Bounded) :
    Continuous (A.toSusp κ ρ) := by
  refine (A.isQuotientMap_qV κ).continuous_iff.2 (continuous_sigma fun i => ?_)
  refine continuous_iff_continuousAt.2 fun q => ?_
  by_cases hq : q.1 = kBase d
  · have h0 : A.toSusp κ ρ (A.qV κ ⟨i, q⟩) ∈ (Susp.O : Set (Susp S)) := by
      rw [(A.qV_eq_vertex_iff κ _).2 hq]; exact A.toSusp_vertex κ
    refine (Susp.hasBasis_nhds_O h0).tendsto_right_iff.2 fun ε hε => ?_
    obtain ⟨C, hC⟩ := A.gauge_le κ hρ hB i
    have hcont : ContinuousAt (kStraightInv (d := d)) q.1 := by
      refine continuousOn_kStraightInv.continuousAt
        ((isOpen_lt continuous_const continuous_fst).mem_nhds ?_)
      show (-1 : ℝ) < q.1.1
      rw [hq]; norm_num [kBase]
    have ht : Tendsto (fun q' : {q : KAmb d // q ∈ kSusp κ (A.c i).target} =>
        |C| * ‖kStraightInv q'.1‖) (𝓝 q) (𝓝 0) := by
      have h1 : Tendsto (fun q' : {q : KAmb d // q ∈ kSusp κ (A.c i).target} =>
          |C| * ‖kStraightInv q'.1‖) (𝓝 q) (𝓝 (|C| * ‖kStraightInv q.1‖)) :=
        ((hcont.comp continuous_subtype_val.continuousAt).norm.const_mul |C|)
      have h2 : |C| * ‖kStraightInv q.1‖ = 0 := by
        rw [hq, kStraightInv_kBase, norm_zero, mul_zero]
      rwa [h2] at h1
    filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε from hε))] with q' hq'
    show A.toSusp κ ρ (A.qV κ ⟨i, q'⟩) ∈ Susp.ball ε
    by_cases h' : q'.1 = kBase d
    · rw [(A.qV_eq_vertex_iff κ _).2 h']
      exact Susp.O_subset_ball hε (A.toSusp_vertex κ)
    · rw [A.qV_of_ne κ i q' h', toSusp_ofReg]
      refine NNReal.coe_lt_coe.1 ?_
      show A.gauge κ ρ _ < (ε : ℝ)
      have hz : GXGlue.proj (A.pt κ i (kPunctOf (mem_diff_kBase q'.2 h')) (kProj_kPunctOf _)) ∈
          (A.c i).source := (A.c i).map_target (kProj_kPunctOf _)
      have hle := hC _ hz
      unfold pt at hle
      rw [GXGlue.chartFun_mk] at hle
      calc A.gauge κ ρ _ ≤ C * ‖kStraightInv q'.1‖ := hle
        _ ≤ |C| * ‖kStraightInv q'.1‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ < ε := hq'
  · have hW : IsOpen {q' : {q : KAmb d // q ∈ kSusp κ (A.c i).target} | q'.1 ≠ kBase d} :=
      isOpen_ne_fun continuous_subtype_val continuous_const
    have hF := A.continuous_pt κ i
    have hG : Continuous fun q' : {q' : {q : KAmb d // q ∈ kSusp κ (A.c i).target} //
        q'.1 ≠ kBase d} => A.toSusp κ ρ (A.qV κ ⟨i, q'.1⟩) := by
      have he : (fun q' : {q' : {q : KAmb d // q ∈ kSusp κ (A.c i).target} // q'.1 ≠ kBase d} =>
          A.toSusp κ ρ (A.qV κ ⟨i, q'.1⟩)) = fun q' =>
          Susp.mk (GXGlue.proj (A.pt κ i (kPunctOf (mem_diff_kBase q'.1.2 q'.2)) (kProj_kPunctOf _)),
            ⟨A.gauge κ ρ (A.pt κ i (kPunctOf (mem_diff_kBase q'.1.2 q'.2)) (kProj_kPunctOf _)),
              (A.gauge_pos κ ρ _).le⟩) := by
        funext q'
        rw [A.qV_of_ne κ i q'.1 q'.2, toSusp_ofReg]
      rw [he]
      exact Susp.continuous_mk.comp ((GXGlue.continuous_proj.comp hF).prodMk
        (((continuous_gauge κ hρ).comp hF).subtype_mk _))
    exact (continuousOn_iff_continuous_restrict.2 hG).continuousAt (hW.mem_nhds hq)

/-- **The inverse cone map is continuous** (no hypothesis on the chart changes: a point of small
gauge is close to `p₀` in the chart where `ρ` is largest). -/
theorem continuous_ofSusp (hρ : ρ.IsSubordinate fun i => (A.c i).source) :
    Continuous (A.ofSusp κ ρ) := by
  refine Susp.continuous_of (fun p hp => ?_) fun x hx V hV => ?_
  · have hp' : (0 : ℝ) < p.2 := hp
    set F : S × NNReal → KSuspV κ A := fun p' => KSuspV.ofReg (A.ofProd κ ρ
      (p'.1, ⟨max (p'.2 : ℝ) ((p.2 : ℝ) / 2), lt_max_of_lt_right (half_pos hp')⟩))
    have hFc : Continuous F :=
      (A.continuous_ofReg κ).comp ((continuous_ofProd κ hρ).comp (continuous_fst.prodMk
        (Continuous.subtype_mk ((NNReal.continuous_coe.comp continuous_snd).max
          continuous_const) _)))
    refine hFc.continuousAt.congr ?_
    have hev : ∀ᶠ p' in 𝓝 p, (p.2 : ℝ) / 2 < p'.2 :=
      (NNReal.continuous_coe.comp continuous_snd).continuousAt.eventually
        (lt_mem_nhds (half_lt_self hp'))
    filter_upwards [hev] with p' hp'2
    have h0 : (0 : ℝ) < p'.2 := (half_pos hp').trans hp'2
    show F p' = A.ofSusp κ ρ (Susp.mk p')
    rw [ofSusp_mk, dif_pos h0]
    have e : (⟨max (p'.2 : ℝ) ((p.2 : ℝ) / 2), lt_max_of_lt_right (half_pos hp')⟩ :
        Ioi (0 : ℝ)) = ⟨p'.2, h0⟩ := Subtype.ext (max_eq_left hp'2.le)
    simp only [F, e]
  · rw [A.ofSusp_of_mem_O κ hx] at hV
    obtain ⟨V', hV'V, hV'o, hvV'⟩ := mem_nhds_iff.1 hV
    have hP : IsOpen (A.qV κ ⁻¹' V') := hV'o.preimage (A.continuous_qV κ)
    have hloc : ∀ i, ∀ᶠ u in 𝓝 (0 : Causal.Minkowski d),
        ∀ h : kStraight κ u ∈ kSusp κ (A.c i).target, A.qV κ ⟨i, ⟨kStraight κ u, h⟩⟩ ∈ V' := by
      intro i
      by_cases hb : kBase d ∈ kSusp κ (A.c i).target
      · have hPi : IsOpen ((fun q : {q : KAmb d // q ∈ kSusp κ (A.c i).target} =>
            A.qV κ ⟨i, q⟩) ⁻¹' V') := hP.preimage continuous_sigmaMk
        obtain ⟨t, ht, hteq⟩ := isOpen_induced_iff.1 hPi
        have hbt : kBase d ∈ t := by
          have : (⟨kBase d, hb⟩ : {q : KAmb d // q ∈ kSusp κ (A.c i).target}) ∈
              Subtype.val ⁻¹' t := by
            rw [hteq]
            show A.qV κ ⟨i, ⟨kBase d, hb⟩⟩ ∈ V'
            rw [(A.qV_eq_vertex_iff κ _).2 rfl]
            exact hvV'
          exact this
        have hk : ∀ᶠ u in 𝓝 (0 : Causal.Minkowski d), kStraight κ u ∈ t :=
          (continuous_kStraight κ).continuousAt.eventually
            (by rw [kStraight_zero]; exact ht.mem_nhds hbt)
        filter_upwards [hk] with u hu h
        have : (⟨kStraight κ u, h⟩ : {q : KAmb d // q ∈ kSusp κ (A.c i).target}) ∈
            Subtype.val ⁻¹' t := hu
        rw [hteq] at this
        exact this
      · refine Filter.Eventually.of_forall fun u h => absurd ?_ hb
        obtain ⟨σ, hσ, -⟩ := mem_iUnion₂.1 h
        exact kBase_mem_kSusp_iff.2 ⟨σ, hσ⟩
    obtain ⟨η, hη, hηall⟩ := Metric.eventually_nhds_iff.1 (Filter.eventually_all.2 hloc)
    haveI : Nonempty ι := ⟨(A.cover (Classical.arbitrary S)).choose⟩
    have hn : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
    refine ⟨⟨η / Fintype.card ι, (div_pos hη hn).le⟩, NNReal.coe_pos.1 (div_pos hη hn),
      fun y hy => hV'V ?_⟩
    obtain ⟨p', rfl⟩ := Susp.mk_surjective y
    have hy' : (p'.2 : ℝ) < η / Fintype.card ι := NNReal.coe_lt_coe.2 hy
    show A.ofSusp κ ρ (Susp.mk p') ∈ V'
    rw [ofSusp_mk]
    split_ifs with h0
    · set z := A.ofProd κ ρ (p'.1, ⟨p'.2, h0⟩)
      obtain ⟨j, hj, hNj⟩ := A.exists_N_le_gauge κ hρ z
      have hgz : A.gauge κ ρ z = p'.2 := gauge_ofProd κ hρ _
      have hu : dist (kStraightInv (kVal (GXGlue.chartFun (A.c j) (A.mem j) z))) 0 < η := by
        rw [dist_zero_right]
        calc ‖kStraightInv (kVal (GXGlue.chartFun (A.c j) (A.mem j) z))‖ = A.N κ j z := rfl
          _ ≤ Fintype.card ι * A.gauge κ ρ z := hNj
          _ = Fintype.card ι * p'.2 := by rw [hgz]
          _ < Fintype.card ι * (η / Fintype.card ι) := mul_lt_mul_of_pos_left hy' hn
          _ = η := mul_div_cancel₀ _ hn.ne'
      have hku : kStraight κ (kStraightInv (kVal (GXGlue.chartFun (A.c j) (A.mem j) z))) =
          kVal (GXGlue.chartFun (A.c j) (A.mem j) z) := kStraight_kStraightInv (kVal_mem_kE _)
      have hmem := A.mem_kSusp_of_chartFun κ hj
      have hmem' : kStraight κ (kStraightInv (kVal (GXGlue.chartFun (A.c j) (A.mem j) z))) ∈
          kSusp κ (A.c j).target := by rw [hku]; exact hmem
      have := hηall hu j hmem'
      have e : (⟨_, hmem'⟩ : {q : KAmb d // q ∈ kSusp κ (A.c j).target}) = ⟨_, hmem⟩ :=
        Subtype.ext hku
      rw [e, A.qV_chartFun κ hj] at this
      exact this
    · exact hvV'

variable (ρ) in
/-- **`e(Σ)` is homeomorphic to the cone `susp(Σ)` over `Σ`** (l.656: « The topological space
`e(Σ)` itself is homeomorphic to the cone over `Σ` »), for a finite atlas with bounded chart
changes: `p̄ ↦ O`, `z ↦ [x, G(z)]`. -/
def coneHomeo (hρ : ρ.IsSubordinate fun i => (A.c i).source) (hB : A.Bounded) :
    KSuspV κ A ≃ₜ Susp S where
  toFun := A.toSusp κ ρ
  invFun := A.ofSusp κ ρ
  left_inv := A.ofSusp_toSusp κ hρ
  right_inv := A.toSusp_ofSusp κ hρ
  continuous_toFun := A.continuous_toSusp κ hρ hB
  continuous_invFun := A.continuous_ofSusp κ hρ

end KAtlas


/-! ### The statements: cone, Hausdorff, independence of the atlas, `e*(Σ) ≅ Σ × ℝ` -/

namespace KAtlas

variable {d : ℕ} {ι : Type*} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]
  (A : KAtlas d ι S) (κ : ℝ)

/-- A partition of unity subordinate to the atlas (`Σ` paracompact Hausdorff, e.g. compact). -/
theorem exists_subordinate [T2Space S] [ParacompactSpace S] :
    ∃ ρ : PartitionOfUnity ι S, ρ.IsSubordinate fun i => (A.c i).source :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun i => (A.c i).open_source)
    fun x _ => mem_iUnion.2 (A.cover x)

/-- **`e(Σ)` is homeomorphic to the cone over `Σ`, with `p̄` at the cone point** (l.656), for a
finite atlas with bounded chart changes of a paracompact Hausdorff (e.g. compact) `Σ ≠ ∅`. The
homeomorphism lies over the identity of `Σ` off the vertex. -/
theorem exists_coneHomeo [Fintype ι] [Nonempty S] [T2Space S] [ParacompactSpace S]
    (hB : A.Bounded) :
    ∃ f : KSuspV κ A ≃ₜ Susp S, f KSuspV.vertex ∈ (Susp.O : Set (Susp S)) ∧
      ∀ z : KSuspReg κ d S, ∃ r : NNReal, 0 < r ∧ f (KSuspV.ofReg z) = Susp.mk (GXGlue.proj z, r) := by
  obtain ⟨ρ, hρ⟩ := A.exists_subordinate
  refine ⟨A.coneHomeo κ ρ hρ hB, A.toSusp_vertex κ (ρ := ρ), fun z =>
    ⟨_, ?_, A.toSusp_ofReg κ (ρ := ρ) z⟩⟩
  exact NNReal.coe_pos.1 (A.gauge_pos κ ρ z)

/-- **`e(Σ)` is Hausdorff** (for a finite atlas with bounded chart changes). -/
theorem t2Space_kSuspV [Fintype ι] [Nonempty S] [T2Space S] [ParacompactSpace S]
    (hB : A.Bounded) : T2Space (KSuspV κ A) := by
  obtain ⟨f, -⟩ := A.exists_coneHomeo κ hB
  exact f.isEmbedding.t2Space

/-- **`e(Σ)` does not depend on the finite atlas** (among those with bounded chart changes), up
to a homeomorphism fixing the vertex. -/
theorem exists_homeomorph_of_bounded {ι' : Type*} [Fintype ι] [Fintype ι'] [Nonempty S]
    [T2Space S] [ParacompactSpace S] (B : KAtlas d ι' S) (hA : A.Bounded) (hB : B.Bounded) :
    ∃ f : KSuspV κ A ≃ₜ KSuspV κ B, f KSuspV.vertex = KSuspV.vertex := by
  obtain ⟨ρ, hρ⟩ := A.exists_subordinate
  obtain ⟨ρ', hρ'⟩ := B.exists_subordinate
  refine ⟨(A.coneHomeo κ ρ hρ hA).trans (B.coneHomeo κ ρ' hρ' hB).symm, ?_⟩
  exact B.ofSusp_of_mem_O κ (ρ := ρ') (A.toSusp_vertex κ (ρ := ρ))

/-- **`e*(Σ) = e(Σ) ∖ p̄` is homeomorphic to `Σ × ℝ`** (l.654–656), over the projection to `Σ`,
for any finite atlas of a paracompact Hausdorff `Σ`. -/
theorem exists_regHomeoReal [Fintype ι] [T2Space S] [ParacompactSpace S] (A₀ : KAtlas d ι S) :
    ∃ f : KSuspReg κ d S ≃ₜ S × ℝ, ∀ z, (f z).1 = GXGlue.proj z := by
  obtain ⟨ρ, hρ⟩ := A₀.exists_subordinate
  exact ⟨A₀.regHomeoReal κ ρ hρ, A₀.fst_regHomeoReal κ hρ⟩

end KAtlas

/-! ### Every compact `Σ` has a finite atlas with bounded chart changes -/

section Existence

variable {d : ℕ} {S : Type u} [TopologicalSpace S] [ChartedSpace (HS d) S]

/-- **A compact `(SO₀(1,d), HSᵈ)`-manifold has a finite atlas with bounded chart changes**:
restrict the preferred charts to interiors of closed neighbourhoods; on the compact
`t_x ∩ t_y` the chart change takes finitely many values (rigidity), so it is bounded. -/
theorem KAtlas.exists_bounded [CompactSpace S] [T2Space S]
    [HasGroupoid S (gxGroupoid (Causal.Flat.lorentz d) (HS d))] :
    ∃ (ι : Type u) (_ : Fintype ι) (A : KAtlas d ι S), A.Bounded := by
  have hU : ∀ x : S, (chartAt (HS d) x).source ∈ 𝓝 x := fun x =>
    (chartAt (HS d) x).open_source.mem_nhds (mem_chart_source (HS d) x)
  choose t ht htc htU using fun x => exists_mem_nhds_isClosed_subset (hU x)
  obtain ⟨F, hF⟩ := isCompact_univ.elim_finite_subcover (fun x => interior (t x))
    (fun x => isOpen_interior) fun y _ => mem_iUnion.2 ⟨y, mem_interior_iff_mem_nhds.2 (ht y)⟩
  let c : F → OpenPartialHomeomorph S (HS d) := fun x =>
    (chartAt (HS d) (x : S)).restr (interior (t x))
  have hsrc : ∀ x : F, (c x).source = interior (t x) := fun x => by
    simp only [c]
    rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior]
    exact inter_eq_right.2 (interior_subset.trans (htU x))
  refine ⟨F, inferInstance, ⟨c, fun x => restr_mem_maximalAtlas
    (gxGroupoid (Causal.Flat.lorentz d) (HS d))
    ((gxGroupoid (Causal.Flat.lorentz d) (HS d)).chart_mem_maximalAtlas _) isOpen_interior,
    fun y => ?_⟩, ?_⟩
  · obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 (hF (mem_univ y))
    exact ⟨⟨x, hx⟩, by rw [hsrc]; exact hy⟩
  · intro i j
    have hK : IsCompact (t i ∩ t j) := ((htc i).inter (htc j)).isCompact
    have hloc : ∀ k ∈ t i ∩ t j, ∃ g : Causal.Flat.lorentz d, ∃ O : TopologicalSpace.Opens S,
        k ∈ O ∧ ∀ z ∈ O, chartAt (HS d) (j : S) z = g • chartAt (HS d) (i : S) z := by
      intro k hk
      obtain ⟨g, O, hkO, -, hO⟩ := exists_smul_eq_of_mem_gxGroupoid
        (HasGroupoid.compatible (G := gxGroupoid (Causal.Flat.lorentz d) (HS d))
          (chart_mem_atlas (HS d) (i : S)) (chart_mem_atlas (HS d) (j : S)))
        (htU i hk.1) (htU j hk.2)
      exact ⟨g, O, hkO, hO⟩
    choose! g O hkO hO using hloc
    obtain ⟨T, hTK, hKT⟩ := hK.elim_nhds_subcover (fun k => (O k : Set S))
      fun k hk => (O k).isOpen.mem_nhds (hkO k hk)
    refine ⟨∑ k ∈ T, ‖LinearMap.toContinuousLinearMap
      ((g k : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : Causal.Minkowski d →ₗ[ℝ]
        Causal.Minkowski d)‖, fun x hx h hh u => ?_⟩
    rw [hsrc, hsrc] at hx
    have hxK : x ∈ t i ∩ t j := ⟨interior_subset hx.1, interior_subset hx.2⟩
    obtain ⟨k, hkT, hxk⟩ := mem_iUnion₂.1 (hKT hxK)
    have hev : ∀ᶠ z in 𝓝 x, c j z = g k • c i z := by
      filter_upwards [(O k).isOpen.mem_nhds hxk] with z hz
      exact hO k (hTK k hkT) z hz
    have hxi : x ∈ (c i).source := by rw [hsrc]; exact hx.1
    have hgk : h = g k := GXGlue.eq_of_eventually_smul_eq hxi hh hev
    subst hgk
    refine (KAtlas.norm_lorentz_apply_le _ u).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    exact Finset.single_le_sum (f := fun k => ‖LinearMap.toContinuousLinearMap
      ((g k : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) : Causal.Minkowski d →ₗ[ℝ]
        Causal.Minkowski d)‖) (fun _ _ => norm_nonneg _) hkT

/-- **`e(Σ)` of a compact `Σ`** (the scope of the vertex, l.963–964): there is a finite atlas
with bounded chart changes, and for every such atlas `e(Σ)` is Hausdorff and homeomorphic to the
cone over `Σ` with `p̄` at the cone point, any two such atlases giving homeomorphic `e(Σ)`, and
`e*(Σ) ≅ Σ × ℝ`. -/
theorem kSuspV_compact [CompactSpace S] [T2Space S] [Nonempty S]
    [HasGroupoid S (gxGroupoid (Causal.Flat.lorentz d) (HS d))] (κ : ℝ) :
    (∃ (ι : Type u) (_ : Fintype ι) (A : KAtlas d ι S), A.Bounded) ∧
      (∀ {ι : Type u} [Fintype ι] (A : KAtlas d ι S), A.Bounded →
        T2Space (KSuspV κ A) ∧
          ∃ f : KSuspV κ A ≃ₜ Susp S, f KSuspV.vertex ∈ (Susp.O : Set (Susp S))) ∧
      (∀ {ι ι' : Type u} [Fintype ι] [Fintype ι'] (A : KAtlas d ι S) (B : KAtlas d ι' S),
        A.Bounded → B.Bounded → ∃ f : KSuspV κ A ≃ₜ KSuspV κ B, f KSuspV.vertex = KSuspV.vertex) ∧
      Nonempty (KSuspReg κ d S ≃ₜ S × ℝ) := by
  obtain ⟨ι, hι, A, hA⟩ := KAtlas.exists_bounded (d := d) (S := S)
  refine ⟨⟨ι, hι, A, hA⟩, fun A hA => ⟨A.t2Space_kSuspV κ hA, ?_⟩,
    fun A B hA hB => A.exists_homeomorph_of_bounded κ B hA hB, ?_⟩
  · obtain ⟨f, hf, -⟩ := A.exists_coneHomeo κ hA
    exact ⟨f, hf⟩
  · obtain ⟨f, -⟩ := KAtlas.exists_regHomeoReal κ A
    exact ⟨f⟩

end Existence


/-! ### Instances: `e(HSᵈ) ≅ E_κ(p₀)`, `p̄ ↦ p₀`; two atlases of `HSᵈ` -/

section Instances

variable (d : ℕ)

/-- **The one-chart atlas `{id}` of `HSᵈ`.** -/
def KAtlas.single : KAtlas d Unit (HS d) where
  c _ := OpenPartialHomeomorph.refl (HS d)
  mem _ := refl_mem_maximalAtlas_hs d
  cover _ := ⟨(), mem_univ _⟩

theorem kSusp_target_single (κ : ℝ) (i : Unit) :
    kSusp κ ((KAtlas.single d).c i).target = kE κ d := by
  change kSusp κ univ = kE κ d
  exact kSusp_univ κ

variable {d}

/-- The value in `E_κ(p₀)` of a point of `e(HSᵈ)` (`p̄ ↦ p₀`). -/
def kSuspVHSFun (κ : ℝ) (x : KSuspV κ (KAtlas.single d)) : kE κ d :=
  Option.elim (x : Option (KSuspReg κ d (HS d))) ⟨kBase d, kSusp_univ (d := d) κ ▸
      kBase_mem_kSusp_iff.2 ⟨HS.pole d, mem_univ _⟩⟩
    fun z => ⟨kVal (kSuspRegHS κ d z), kVal_mem_kE _⟩

theorem kSuspVHSFun_qV (κ : ℝ) (q : {q : KAmb d // q ∈ kSusp κ ((KAtlas.single d).c ()).target}) :
    ((kSuspVHSFun κ ((KAtlas.single d).qV κ ⟨(), q⟩) : kE κ d) : KAmb d) = q.1 := by
  by_cases h : q.1 = kBase d
  · rw [((KAtlas.single d).qV_eq_vertex_iff κ _).2 h, h]; rfl
  · rw [(KAtlas.single d).qV_of_ne κ () q h]
    change kVal (GXGlue.chartFun ((KAtlas.single d).c ()) ((KAtlas.single d).mem ())
      ((KAtlas.single d).pt κ () _ _)) = _
    unfold KAtlas.pt
    rw [GXGlue.chartFun_mk]
    rfl

/-- The inverse: `q ↦ [q]`, `p₀ ↦ p̄`. -/
def kSuspVHSInv (κ : ℝ) (q : kE κ d) : KSuspV κ (KAtlas.single d) :=
  (KAtlas.single d).qV κ ⟨(), ⟨q.1, (kSusp_target_single d κ ()).symm ▸ q.2⟩⟩

theorem kSuspVHSInv_fun (κ : ℝ) (x : KSuspV κ (KAtlas.single d)) :
    kSuspVHSInv κ (kSuspVHSFun κ x) = x := by
  rcases KSuspV.eq_vertex_or_ofReg x with h | ⟨z, h⟩
  · subst h
    exact ((KAtlas.single d).qV_eq_vertex_iff κ _).2 rfl
  · subst h
    exact (KAtlas.single d).qV_chartFun κ (i := ()) (mem_univ _)

theorem continuous_kSuspVHSFun (κ : ℝ) : Continuous (kSuspVHSFun (d := d) κ) := by
  refine ((KAtlas.single d).isQuotientMap_qV κ).continuous_iff.2 (continuous_sigma fun i => ?_)
  cases i
  have hc : Continuous fun q : {q : KAmb d // q ∈ kSusp κ ((KAtlas.single d).c ()).target} =>
      (⟨q.1, kSusp_target_single d κ () ▸ q.2⟩ : kE κ d) :=
    continuous_subtype_val.subtype_mk _
  exact hc.congr fun q => Subtype.ext (kSuspVHSFun_qV κ q).symm

/-- **`e(HSᵈ) ≅ E_κ(p₀)`, `p̄ ↦ p₀`** (l.658–659: « the suspension `e(HS²)` is simply the regular
AdS-manifold `E(p)` »), for the one-chart atlas, every `κ` and every `d`. -/
def kSuspVHS (κ : ℝ) : KSuspV κ (KAtlas.single d) ≃ₜ kE κ d where
  toFun := kSuspVHSFun κ
  invFun := kSuspVHSInv κ
  left_inv := kSuspVHSInv_fun κ
  right_inv _ := Subtype.ext (kSuspVHSFun_qV κ _)
  continuous_toFun := continuous_kSuspVHSFun κ
  continuous_invFun := (KAtlas.continuous_qV _ κ).comp
    (continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _))

/-- `p̄ ↦ p₀`. -/
theorem kSuspVHS_vertex (κ : ℝ) : ((kSuspVHS κ (KSuspV.vertex : KSuspV κ (KAtlas.single d)) :
    kE κ d) : KAmb d) = kBase d := rfl

/-- Off the vertex, `e(HSᵈ) ≅ E_κ(p₀)` restricts to `e*(HSᵈ) ≅ E_κ(p₀) ∖ p₀`
(`GX.kSuspRegHS`). -/
theorem kSuspVHS_ofReg (κ : ℝ) (z : KSuspReg κ d (HS d)) :
    ((kSuspVHS κ (KSuspV.ofReg z : KSuspV κ (KAtlas.single d)) : kE κ d) : KAmb d) =
      kVal (kSuspRegHS κ d z) := rfl

/-- **`κ = −1`**: `e(HSᵈ)` is `E(p₀) = {x₀ > −1}` in AdS (`−x₀² + Q(w) = −1`), `p̄ ↦ p₀`. -/
theorem kSuspVHS_neg_one (x : KSuspV (-1) (KAtlas.single d)) :
    (-((kSuspVHS (-1) x : kE (-1) d) : KAmb d).1 ^ 2 +
        Causal.Flat.minkQ ((kSuspVHS (-1) x : kE (-1) d) : KAmb d).2 = -1) ∧
      -1 < ((kSuspVHS (-1) x : kE (-1) d) : KAmb d).1 :=
  ⟨mem_kModel_neg_one_iff.1 (kSuspVHS (-1) x).2.1, (kSuspVHS (-1) x).2.2⟩

/-- **`κ = 0`**: `e(HSᵈ)` is the sheet `x₀ = 1`, i.e. Minkowski space `E^{1,d}`
(`GX.kEZeroHomeo`), `p̄ ↦ 0`. -/
def kSuspVHSZero : KSuspV 0 (KAtlas.single d) ≃ₜ Causal.Minkowski d :=
  (kSuspVHS 0).trans (kEZeroHomeo d)

theorem kSuspVHS_zero (x : KSuspV 0 (KAtlas.single d)) :
    ((kSuspVHS 0 x : kE 0 d) : KAmb d).1 = 1 :=
  (mem_kE_zero_iff.1 (kSuspVHS 0 x).2)

/-! #### A second atlas of `HSᵈ` -/

theorem smul_mem_maximalAtlas_hs (B : Causal.Flat.lorentz d) :
    (Homeomorph.smul B : HS d ≃ₜ HS d).toOpenPartialHomeomorph ∈
      (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas (HS d) :=
  mem_maximalAtlas_iff_eventually.2 fun x _ => ⟨B, Eventually.of_forall fun z => by
    rw [chartAt_self_eq]; rfl⟩

variable (d) in
/-- **The two-chart atlas `{id, B ·}` of `HSᵈ`.** -/
def KAtlas.twoChart (B : Causal.Flat.lorentz d) : KAtlas d Bool (HS d) where
  c b := if b then (Homeomorph.smul B : HS d ≃ₜ HS d).toOpenPartialHomeomorph
    else OpenPartialHomeomorph.refl (HS d)
  mem b := by
    cases b
    · exact refl_mem_maximalAtlas_hs d
    · exact smul_mem_maximalAtlas_hs B
  cover _ := ⟨false, mem_univ _⟩

/-- **An atlas of `HSᵈ` by global translates `c_i = g_i ·` has bounded chart changes**: by
rigidity the chart change of `c_i, c_j` is `g_j g_i⁻¹` everywhere. -/
theorem KAtlas.bounded_of_smul {ι : Type*} [Fintype ι] (A : KAtlas d ι (HS d))
    (g : ι → Causal.Flat.lorentz d) (hg : ∀ i σ, A.c i σ = g i • σ) : A.Bounded := by
  intro i j
  refine ⟨‖LinearMap.toContinuousLinearMap
    ((g j * (g i)⁻¹ : Causal.Flat.lorentz d) : Causal.Minkowski d →ₗ[ℝ] Causal.Minkowski d)‖,
    fun x hx h hh u => ?_⟩
  have hev : ∀ᶠ z in 𝓝 x, A.c j z = (g j * (g i)⁻¹) • A.c i z :=
    Eventually.of_forall fun z => by rw [hg, hg, mul_smul, inv_smul_smul]
  have := GXGlue.eq_of_eventually_smul_eq hx.1 hh hev
  subst this
  exact KAtlas.norm_lorentz_apply_le _ u

theorem KAtlas.single_bounded : (KAtlas.single d).Bounded :=
  KAtlas.bounded_of_smul _ (fun _ => 1) fun _ σ => (one_smul _ σ).symm

theorem KAtlas.twoChart_bounded (B : Causal.Flat.lorentz d) : (KAtlas.twoChart d B).Bounded :=
  KAtlas.bounded_of_smul _ (fun b => if b then B else 1) fun b σ => by
    cases b
    · exact (one_smul _ σ).symm
    · rfl

/-- **Two finite atlases of `HSᵈ` give homeomorphic `e(HSᵈ)`**, vertex to vertex: `{id}` and
`{id, B ·}`; hence `e(HSᵈ, {id, B ·}) ≅ E_κ(p₀)` too. -/
theorem kSuspV_twoChart (κ : ℝ) (B : Causal.Flat.lorentz d) :
    (∃ f : KSuspV κ (KAtlas.single d) ≃ₜ KSuspV κ (KAtlas.twoChart d B),
      f KSuspV.vertex = KSuspV.vertex) ∧
    ∃ f : KSuspV κ (KAtlas.twoChart d B) ≃ₜ kE κ d, ((f KSuspV.vertex : kE κ d) : KAmb d) = kBase d := by
  obtain ⟨f, hf⟩ := (KAtlas.single d).exists_homeomorph_of_bounded κ (KAtlas.twoChart d B)
    KAtlas.single_bounded (KAtlas.twoChart_bounded B)
  refine ⟨⟨f, hf⟩, f.symm.trans (kSuspVHS κ), ?_⟩
  have : f.symm KSuspV.vertex = KSuspV.vertex := by rw [← hf, Homeomorph.symm_apply_apply]
  show ((kSuspVHS κ (f.symm KSuspV.vertex) : kE κ d) : KAmb d) = kBase d
  rw [this]
  rfl

/-- **The instances of the target at `κ = −1` and `κ = 0`, `d = 2`**: `e(HS²) ≅ E_{−1}(p₀)` and
`e(HS²) ≅ E^{1,2}`, `p̄ ↦ p₀`. -/
theorem kSuspV_hs2_instances :
    (∃ f : KSuspV (-1) (KAtlas.single 2) ≃ₜ kE (-1) 2,
      ((f KSuspV.vertex : kE (-1) 2) : KAmb 2) = kBase 2) ∧
    ∃ f : KSuspV 0 (KAtlas.single 2) ≃ₜ Causal.Minkowski 2, f KSuspV.vertex = 0 :=
  ⟨⟨kSuspVHS (-1), rfl⟩, ⟨kSuspVHSZero, rfl⟩⟩

/-- **The « if » half of l.656–657**: `e(HSᵈ)` is homeomorphic to `ℝ^{1,d} ≅ ℝ^{d+1}` (so a
manifold), `p̄ ↦ 0`, through the straightening. -/
def kSuspVHSMink (κ : ℝ) : KSuspV κ (KAtlas.single d) ≃ₜ Causal.Minkowski d :=
  (kSuspVHS κ).trans (kStraightHomeo d κ).symm

theorem kSuspVHSMink_vertex (κ : ℝ) :
    kSuspVHSMink κ (KSuspV.vertex : KSuspV κ (KAtlas.single d)) = 0 := by
  show kStraightInv (kBase d) = 0
  exact kStraightInv_kBase

end Instances

/-! ### The quotient-topology reading of the cone (compact `Σ`) -/

section QuotientReading

variable {S : Type u} [TopologicalSpace S]

/-- For compact `Σ` the cone topology of `GX.Susp` is the quotient topology
(`GX.Susp.eq_quotTop_of_compactSpace`, gx l.722), so the cone of l.656 may be read either way. -/
def suspHomeoQ [CompactSpace S] : Susp S ≃ₜ SuspQ S where
  toEquiv := Equiv.refl _
  continuous_toFun := ⟨fun s hs =>
    TopologicalSpace.le_def.1 (Susp.eq_quotTop_of_compactSpace (S := S)).le s hs⟩
  continuous_invFun := ⟨fun s hs => TopologicalSpace.le_def.1 (Susp.quotTop_le (S := S)) s hs⟩

end QuotientReading

end GX
