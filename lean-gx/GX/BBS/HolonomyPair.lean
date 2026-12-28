import GX.BBS.DualDomain
import GX.BBS.HolonomyPairMatrix

/-!
# From two holonomies to the quadric (BBS § 7.3): `ρ : Γ → G₋₁` that lifts `(h_l, h_r)`, the compact set `Λ` of null vectors over the limit set, and the bounds at each boundary loop

Target `T-bbs-s7-pp-holonomy` (`roadmap/roadmap.toml`, kind `research`; `papers/bbs/NOTES-3+1.md` N74 § 1, steps 1, 2
and 5; OQ-215). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.3182–3214, towards `bbsprop:pp` (l.3243). No ledger label is
marked. 0 `sorry`, standard axioms only.

> Let us fix a surface $S$ with some boundary component and negative Euler characteristic. Consider on $S$ two
> hyperbolic metrics $\mu_l$ and $\mu_r$ with geodesic boundary such that each boundary component has the same length with
> respect to those metrics. (l.3182–3187)
>
> The pair $(h_l,h_r):\pi_1(S)\rightarrow PSL(2,\mathbb R)\times PSL(2,\mathbb R)$ induces an isometric action of
> $\pi_1(S)$ on $AdS_3$. (l.3190–3194)
>
> First consider the \emph{limit set} $\Lambda$ defined as the closure of the set of pairs
> $(x^+(h_l(\gamma)), x^+(h_r(\gamma))$ for $\gamma\in\pi_1(S)$. (l.3205–3206)

## Main declarations

* **The hypotheses**: `GX.HolonomyPair Γ I`, the properties (H1)–(H4) of the two holonomies, each field with the
  textbook fact it is. The points of `ℝP¹` are given by vectors of `ℝ²`: `GX.IsAttractingVec g ξ`, and the cyclic order by the
  sign of `GX.cyclicDet` (`GX.BBS.HolonomyPairMatrix`, with the matrices).
* **The theorem**: **`GX.HolonomyPair.nonempty_quadricData`**: for every such pair there is a
  `GX.HolonomyPair.QuadricData`: `ρ`, `Λ`, the hypotheses of `GX.DualDomainData`
  (`GX.HolonomyPair.QuadricData.toDualDomainData`), `B₋₁ ≥ 0` on `Λ`, `Λ` over the closure of the pairs of attracting points,
  `Ω ≠ ∅`, and for each `i` a `GX.HolonomyPair.IsEnd`: `ρ c_i = g γ_ζ g⁻¹`, `ζ > 0` the boundary length, the two null
  vectors `g (0, (1, ± e₂))` in the cone on `Λ`, and every other vector of `Λ` beside the axis, with
  `0 < m ≤ u / v ≤ M` (`GX.HolonomyPair.IsBeside`).
* **At the axes**: `l₂ ⊂ Ω` (`QuadricData.axis_mem_Omega`); `B₋₁(a, a') > 1` for `a`, `a'` on two different axes of
  conjugates of the `c_i` (**`QuadricData.one_lt_axes`**, `IsEnd.one_lt_axes`); `⟨c_i⟩` is the stabiliser of the axis
  (`mem_zpowers_of_fix`, `IsEnd.mem_zpowers_of_axis`).
* **The two rays are not empty** (`IsEnd.rays`): on the dual axis the points `(cosh s, ε sinh s · e₁)`, `e^{2s} < m`, and
  the opposites of those with `M < e^{2s}`, are positive on `Λ` less the two null vectors of the axis, `0` on these. So no
  pair with (H1)–(H4) has an empty ray.
* **An instance with all the hypotheses**: `GX.Pants.pantsPair`, a pair of pants, `h_l = h_r`, `I` two of its boundary
  loops (`GX.Pants.nonempty_quadricData_pantsPair`).

## The proof

`Λ₀`: for each `γ` the null vector of norm `1` over `(x⁺(h_l γ), x⁺(h_r γ))` whose product with three fixed ones is `≥ 0`;
the products are then all `≥ 0` by (H3) (`IsBase.nonneg₀`), and `Λ` is the closure. `ρ γ` is the lift that keeps the cone on
`Λ`; there is one (`IsBase.exists_isLift`) and one only (`IsBase.isLift_unique`), hence a homomorphism. In coordinates where
`c_i` is `u ↦ L u`, `v ↦ L v`, one `L` by the equality of lengths, the other pairs have `u, v > 0`, and `v` increases with
`u` by (H3); a point between two consecutive translates of one point has its `v` between the two `v`: this bounds `u / v`
(`IsBase.exists_frame`). For the axes: a point `w` of the second
is a positive combination of two null vectors beside the first, so `B₋₁(a, w)² ≥ t² − y₂² = 1 + (y₁² − x₀²) > 1`; the relation of
Ptolemy of the note is not used.

## Hypothesis checklist

| text | here |
|---|---|
| `S`, `μ_l`, `μ_r` (l.3182–3187) | (!) replaced by (H1)–(H4) for `h_l`, `h_r`, taken as hypotheses; with `S`, `μ_l`, `μ_r`: `GX.BBS.SurfacePair` |
| `S` compact, oriented | in (H1)–(H4); « compact » is not in the text; an orientation is implied by holonomies in `PSL(2, ℝ)`, that `μ_l` and `μ_r` have the same one is not said |
| « the same length » (l.3186) | `length_eq` |
| `⟨c_i⟩` the stabiliser of the axis, axes of different components distinct | proved: `mem_zpowers_of_fix`, `conj_not_mem`, from `side`, `eq_of_conj` |
| `h_l`, `h_r` conjugate or not | both allowed |

## SCOPE (disclosed)

* **(a)** That the holonomies of two hyperbolic metrics have (H1)–(H4) is not proved: it is the cited
  input of `GX.BBS.SurfacePair`, where the surface and its two metrics are in the statement. By hand each is true, a pair of pants included, whose three loops are
  boundary loops. `I` may be a part of the boundary components, or empty.
* **(b)** `GX.Pants.pantsPair` is stated for the group and its representation; that the quotient is a pair of pants of
  which the two loops are boundary components is said by hand. The third loop is not listed: it is
  `a b⁻¹`, up to conjugation and orientation, of trace `−14`, for `a = gen true`, `b = gen false`. And `h_l = h_r`; pairs that are
  not conjugate, with the whole boundary, are in `GX.BBS.HolonomyPairTorus`.
* **(c)** Not here: `Ω / Γ` (`GX.BBS.DualDomain`), the wedges, the separation, the singular lines (`T-bbs-s7-pp-ends`); `K`,
  its faces, and « strongly causal », « homeomorphic to `S × ℝ`» (l.3198–3199).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology
open scoped MatrixGroups Matrix

namespace GX

/-! ## 1. The hypotheses -/

/-- **Two holonomies of one surface** (l.3182–3194): the properties (H1)–(H4) of the holonomies `h_l`, `h_r` of two
hyperbolic metrics `μ_l`, `μ_r` with geodesic boundary, and equal boundary lengths, on one compact oriented surface `S`
of negative Euler characteristic; `Γ = π₁(S)`, `I` a set of boundary components. Each field says which textbook fact it
is. The two developing maps are taken for one orientation of `S`. -/
structure HolonomyPair (Γ I : Type*) [Group Γ] where
  /-- the holonomy of `μ_l` -/
  hl : Γ →* PSL(2, ℝ)
  /-- the holonomy of `μ_r` -/
  hr : Γ →* PSL(2, ℝ)
  /-- (H1), **discreteness**: for every `C` finitely many `γ` have both matrices with entries `≤ C` in absolute value.
  The holonomy of a complete hyperbolic surface, or of a compact one with geodesic boundary, is faithful and discrete, so this holds
  for `h_l` alone. -/
  finite_bounded : ∀ C : ℝ, {γ | ∃ A B : SL(2, ℝ), pslMk A = hl γ ∧ pslMk B = hr γ ∧
    (∀ m n, |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C) ∧
    ∀ m n, |(B : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite
  /-- (H2), **no elliptic and no parabolic element**: a non-trivial free homotopy class of a compact hyperbolic surface
  with geodesic boundary contains a closed geodesic. -/
  hyperbolic_left : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (hl γ)
  /-- (H2), the same for `μ_r` -/
  hyperbolic_right : ∀ γ, γ ≠ 1 → PSL2.IsHyperbolic (hr γ)
  /-- (H2), **not elementary**: three attracting points are distinct; `χ(S) < 0`. For `h_r` it follows by (H3). -/
  exists_three : ∃ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃, IsAttractingVec (hl γ₁) ξ₁ ∧ IsAttractingVec (hl γ₂) ξ₂ ∧
    IsAttractingVec (hl γ₃) ξ₃ ∧ cyclicDet ξ₁ ξ₂ ξ₃ ≠ 0
  /-- (H3), **one cyclic order**: the identity of `S` lifts to an equivariant quasi-isometry of the two universal covers,
  which extends to an equivariant homeomorphism of the limit sets that keeps the cyclic order, `S` having one
  orientation. It takes `x⁺(h_l γ)` to `x⁺(h_r γ)`. -/
  cyclic : ∀ γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃, IsAttractingVec (hl γ₁) ξ₁ → IsAttractingVec (hl γ₂) ξ₂ →
    IsAttractingVec (hl γ₃) ξ₃ → IsAttractingVec (hr γ₁) η₁ → IsAttractingVec (hr γ₂) η₂ → IsAttractingVec (hr γ₃) η₃ →
    (0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃)
  /-- the boundary loops, one for each `i ∈ I` -/
  c : I → Γ
  /-- (H4), a boundary component of `S` is not contractible: `S` is not a disc. -/
  c_ne_one : ∀ i, c i ≠ 1
  /-- (H4), **the boundary loop `c_i` bounds**: the attracting points of the elements off `⟨c_i⟩` are strictly on one side of
  the axis of `h_l c_i`. The universal cover of `S` is on one side of each line that covers a boundary geodesic, and a
  boundary loop generates the stabiliser of its axis, `S` being neither an annulus nor a Möbius band. -/
  side : ∀ i p q, IsAttractingVec (hl (c i)) p → IsAttractingVec (hl (c i))⁻¹ q → ∀ γ γ' ξ ξ',
    γ ∉ Subgroup.zpowers (c i) → γ' ∉ Subgroup.zpowers (c i) → IsAttractingVec (hl γ) ξ → IsAttractingVec (hl γ') ξ' →
    0 < cyclicDet p ξ q * cyclicDet p ξ' q
  /-- (H4), **two boundary components are not freely homotopic**, with any orientations: `S` is not an annulus. -/
  eq_of_conj : ∀ i k g, g * c i * g⁻¹ = c k ∨ g * c i * g⁻¹ = (c k)⁻¹ → i = k
  /-- (H4), l.3184–3187: « each boundary component has the same length with respect to those metrics », `tr² =
  4 cosh²(length / 2)`. -/
  length_eq : ∀ i, PSL2.trSq (hl (c i)) = PSL2.trSq (hr (c i))

/-! ## 2. Pairs of attracting points -/

theorem slVec_npow {A : SL(2, ℝ)} {ξ : Fin 2 → ℝ} {l : ℝ} (h : slVec A ξ = l • ξ) (n : ℕ) :
    slVec (A ^ n) ξ = l ^ n • ξ := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, slVec_mul, h, slVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem slVec_zpow {A : SL(2, ℝ)} {ξ : Fin 2 → ℝ} {l : ℝ} (hl : l ≠ 0) (h : slVec A ξ = l • ξ) (n : ℤ) :
    slVec (A ^ n) ξ = l ^ n • ξ := by
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using slVec_npow h k
  · rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, eq_inv_smul_iff₀ (pow_ne_zero _ hl), ← slVec_smul,
      ← slVec_npow h, slVec_inv_slVec]

theorem planeDet_eq_zero_of_common {a b ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (ha : planeDet a ξ = 0)
    (hb : planeDet b ξ = 0) : planeDet a b = 0 := by
  obtain ⟨r, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero hξ (by rw [planeDet_swap, ha, neg_zero])
  obtain ⟨s, rfl⟩ := exists_eq_smul_of_planeDet_eq_zero hξ (by rw [planeDet_swap, hb, neg_zero])
  rw [planeDet_smul_left, planeDet_smul_right, planeDet_self]; simp

theorem cyclicDet_swap (a b c : Fin 2 → ℝ) : cyclicDet b a c = -cyclicDet a b c := by
  simp only [cyclicDet, planeDet]; ring

/-- Three pairwise distinct points: at most one of them is `ξ`, at most one of the others is `η`. -/
theorem exists_index_good {x y : Fin 3 → Fin 2 → ℝ} (hx : ∀ i j, i ≠ j → planeDet (x i) (x j) ≠ 0)
    (hy : ∀ i j, i ≠ j → planeDet (y i) (y j) ≠ 0) {ξ η : Fin 2 → ℝ} (hξ : ξ ≠ 0) (hη : η ≠ 0) :
    ∃ i, planeDet (x i) ξ ≠ 0 ∧ planeDet (y i) η ≠ 0 := by
  by_contra h
  push Not at h
  have h1 : ∀ i j, i ≠ j → planeDet (x i) ξ = 0 → planeDet (x j) ξ ≠ 0 := fun i j hij h1 h2 =>
    hx i j hij (planeDet_eq_zero_of_common hξ h1 h2)
  have h2 : ∀ i j, i ≠ j → planeDet (y i) η = 0 → planeDet (y j) η ≠ 0 := fun i j hij h1 h2 =>
    hy i j hij (planeDet_eq_zero_of_common hη h1 h2)
  have e : ∀ i, planeDet (x i) ξ = 0 ∨ planeDet (y i) η = 0 := fun i => or_iff_not_imp_left.2 (h i)
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  rcases e 0 with a | a <;> rcases e 1 with b | b <;> rcases e 2 with c | c
  · exact h1 _ _ h01 a b
  · exact h1 _ _ h01 a b
  · exact h1 _ _ h02 a c
  · exact h2 _ _ h12 b c
  · exact h1 _ _ h12 b c
  · exact h2 _ _ h02 a c
  · exact h2 _ _ h01 a b
  · exact h2 _ _ h01 a b

namespace HolonomyPair

variable {Γ I : Type*} [Group Γ] (D : HolonomyPair Γ I)

/-- `ξ`, `η` span the pair `(x⁺(h_l γ), x⁺(h_r γ))` of l.3206. -/
def Attr (γ : Γ) (ξ η : Fin 2 → ℝ) : Prop := IsAttractingVec (D.hl γ) ξ ∧ IsAttractingVec (D.hr γ) η

variable {D}

theorem Attr.ne_one {γ : Γ} {ξ η : Fin 2 → ℝ} (h : D.Attr γ ξ η) : γ ≠ 1 := by
  rintro rfl
  have h1 := h.1
  rw [map_one] at h1
  exact h1.planeDet_ne_zero (by rw [inv_one]; exact h1) (planeDet_self ξ)

variable (D)

theorem exists_attr {γ : Γ} (h : γ ≠ 1) : ∃ ξ η, D.Attr γ ξ η := by
  obtain ⟨ξ, hξ⟩ := exists_isAttracting (D.hyperbolic_left γ h)
  obtain ⟨η, hη⟩ := exists_isAttracting (D.hyperbolic_right γ h)
  exact ⟨ξ, η, hξ, hη⟩

variable {D}

theorem Attr.conj {γ : Γ} {ξ η : Fin 2 → ℝ} (h : D.Attr γ ξ η) {δ : Γ} {A B : SL(2, ℝ)}
    (hA : pslMk A = D.hl δ) (hB : pslMk B = D.hr δ) : D.Attr (δ * γ * δ⁻¹) (slVec A ξ) (slVec B η) := by
  constructor
  · rw [map_mul, map_mul, map_inv, ← hA]; exact h.1.conj A
  · rw [map_mul, map_mul, map_inv, ← hB]; exact h.2.conj B

/-- (H3) for the weak sign and for coincidences. -/
theorem Attr.cyclic {γ₁ γ₂ γ₃ : Γ} {ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ} (h₁ : D.Attr γ₁ ξ₁ η₁)
    (h₂ : D.Attr γ₂ ξ₂ η₂) (h₃ : D.Attr γ₃ ξ₃ η₃) : (0 < cyclicDet ξ₁ ξ₂ ξ₃ ↔ 0 < cyclicDet η₁ η₂ η₃) ∧
      (cyclicDet ξ₁ ξ₂ ξ₃ < 0 ↔ cyclicDet η₁ η₂ η₃ < 0) ∧ (cyclicDet ξ₁ ξ₂ ξ₃ = 0 ↔ cyclicDet η₁ η₂ η₃ = 0) := by
  have a := D.cyclic _ _ _ _ _ _ _ _ _ h₁.1 h₂.1 h₃.1 h₁.2 h₂.2 h₃.2
  have b := D.cyclic _ _ _ _ _ _ _ _ _ h₂.1 h₁.1 h₃.1 h₂.2 h₁.2 h₃.2
  rw [cyclicDet_swap ξ₁, cyclicDet_swap η₁, neg_pos, neg_pos] at b
  refine ⟨a, b, ?_⟩
  constructor <;> intro h
  · rcases lt_trichotomy (cyclicDet η₁ η₂ η₃) 0 with h' | h' | h'
    · have := b.2 h'; linarith
    · exact h'
    · have := a.2 h'; linarith
  · rcases lt_trichotomy (cyclicDet ξ₁ ξ₂ ξ₃) 0 with h' | h' | h'
    · have := b.1 h'; linarith
    · exact h'
    · have := a.1 h'; linarith

theorem Attr.triple_nonneg {γ₁ γ₂ γ₃ : Γ} {ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ : Fin 2 → ℝ} (h₁ : D.Attr γ₁ ξ₁ η₁)
    (h₂ : D.Attr γ₂ ξ₂ η₂) (h₃ : D.Attr γ₃ ξ₃ η₃) :
    0 ≤ kPolar (-1) (kNull ξ₁ η₁) (kNull ξ₂ η₂) * kPolar (-1) (kNull ξ₂ η₂) (kNull ξ₃ η₃) *
      kPolar (-1) (kNull ξ₃ η₃) (kNull ξ₁ η₁) := by
  obtain ⟨a, b, c⟩ := h₁.cyclic h₂ h₃
  rw [kPolar_kNull, kPolar_kNull, kPolar_kNull]
  have e : planeDet ξ₁ ξ₂ * planeDet η₁ η₂ / 2 * (planeDet ξ₂ ξ₃ * planeDet η₂ η₃ / 2) *
      (planeDet ξ₃ ξ₁ * planeDet η₃ η₁ / 2) = cyclicDet ξ₁ ξ₂ ξ₃ * cyclicDet η₁ η₂ η₃ / 8 := by
    simp only [cyclicDet]; ring
  rw [e]
  rcases lt_trichotomy (cyclicDet ξ₁ ξ₂ ξ₃) 0 with h | h | h
  · have := mul_pos_of_neg_of_neg h (b.1 h); linarith
  · rw [h]; simp
  · have := mul_pos h (a.1 h); linarith

variable (D)

/-- three pairs, pairwise positive -/
def IsBase (x y : Fin 3 → Fin 2 → ℝ) : Prop := (∀ i, ∃ γ, D.Attr γ (x i) (y i)) ∧
  ∀ i j, i ≠ j → 0 < kPolar (-1) (kNull (x i) (y i)) (kNull (x j) (y j))

variable {D}

theorem IsBase.ne_left {x y : Fin 3 → Fin 2 → ℝ} (h : D.IsBase x y) (i j : Fin 3) (hij : i ≠ j) :
    planeDet (x i) (x j) ≠ 0 := fun h0 => by
  have := h.2 i j hij; rw [kPolar_kNull, h0] at this; simp at this

theorem IsBase.ne_right {x y : Fin 3 → Fin 2 → ℝ} (h : D.IsBase x y) (i j : Fin 3) (hij : i ≠ j) :
    planeDet (y i) (y j) ≠ 0 := fun h0 => by
  have := h.2 i j hij; rw [kPolar_kNull, h0] at this; simp at this

variable (D)

theorem exists_isBase : ∃ x y, D.IsBase x y := by
  obtain ⟨γ₁, γ₂, γ₃, ξ₁, ξ₂, ξ₃, h₁, h₂, h₃, h0⟩ := D.exists_three
  have hne : ∀ γ ξ, IsAttractingVec (D.hl γ) ξ → γ ≠ 1 := by
    rintro γ ξ h rfl
    rw [map_one] at h
    exact h.planeDet_ne_zero (by rw [inv_one]; exact h) (planeDet_self ξ)
  obtain ⟨η₁, k₁⟩ := exists_isAttracting (D.hyperbolic_right _ (hne _ _ h₁))
  obtain ⟨η₂, k₂⟩ := exists_isAttracting (D.hyperbolic_right _ (hne _ _ h₂))
  obtain ⟨η₃, k₃⟩ := exists_isAttracting (D.hyperbolic_right _ (hne _ _ h₃))
  have a₁ : D.Attr γ₁ ξ₁ η₁ := ⟨h₁, k₁⟩
  have a₂ : D.Attr γ₂ ξ₂ η₂ := ⟨h₂, k₂⟩
  have a₃ : D.Attr γ₃ ξ₃ η₃ := ⟨h₃, k₃⟩
  have h0' : cyclicDet η₁ η₂ η₃ ≠ 0 := fun h => h0 ((a₁.cyclic a₂ a₃).2.2.2 h)
  -- signs
  have sgn : ∀ (γ : Γ) (ξ η : Fin 2 → ℝ), D.Attr γ ξ η → planeDet ξ₁ ξ ≠ 0 → planeDet η₁ η ≠ 0 →
      ∃ η', D.Attr γ ξ η' ∧ planeDet η₁ η' ≠ 0 ∧ 0 < kPolar (-1) (kNull ξ₁ η₁) (kNull ξ η') := by
    intro γ ξ η h h1 h2
    rcases lt_or_gt_of_ne (mul_ne_zero h1 h2) with h3 | h3
    · refine ⟨(-1 : ℝ) • η, ⟨h.1, h.2.smul (by norm_num)⟩, ?_, ?_⟩
      · rw [planeDet_smul_right]; simpa using h2
      · rw [kPolar_kNull, planeDet_smul_right]; linarith
    · exact ⟨η, h, h2, by rw [kPolar_kNull]; linarith⟩
  have n12 : planeDet ξ₁ ξ₂ ≠ 0 := fun h => h0 (by simp [cyclicDet, h])
  have n23 : planeDet ξ₂ ξ₃ ≠ 0 := fun h => h0 (by simp [cyclicDet, h])
  have n31 : planeDet ξ₃ ξ₁ ≠ 0 := fun h => h0 (by simp [cyclicDet, h])
  have m12 : planeDet η₁ η₂ ≠ 0 := fun h => h0' (by simp [cyclicDet, h])
  have m31 : planeDet η₃ η₁ ≠ 0 := fun h => h0' (by simp [cyclicDet, h])
  obtain ⟨η₂', b₂, -, p₂⟩ := sgn _ _ _ a₂ n12 m12
  obtain ⟨η₃', b₃, m13, p₃⟩ := sgn _ _ _ a₃ (by rw [planeDet_swap]; simpa using n31)
    (by rw [planeDet_swap]; simpa using m31)
  have p₂₃ : 0 < kPolar (-1) (kNull ξ₂ η₂') (kNull ξ₃ η₃') := by
    have h1 := a₁.triple_nonneg b₂ b₃
    rw [kPolar_comm (-1) (kNull ξ₃ η₃')] at h1
    have h2 : 0 ≤ kPolar (-1) (kNull ξ₂ η₂') (kNull ξ₃ η₃') := by
      by_contra h; push Not at h
      have := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg p₂ h) p₃
      linarith
    refine lt_of_le_of_ne h2 fun h3 => h0 ?_
    refine (a₁.cyclic b₂ b₃).2.2.2 ?_
    rw [kPolar_kNull] at h3
    have : planeDet η₂' η₃' = 0 := (mul_eq_zero.1 (by linarith :
      planeDet ξ₂ ξ₃ * planeDet η₂' η₃' = 0)).resolve_left n23
    simp [cyclicDet, this]
  refine ⟨![ξ₁, ξ₂, ξ₃], ![η₁, η₂', η₃'], fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i
    · exact ⟨_, a₁⟩
    · exact ⟨_, b₂⟩
    · exact ⟨_, b₃⟩
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl hij
      | exact p₂
      | exact p₃
      | exact p₂₃
      | (rw [kPolar_comm]; exact p₂)
      | (rw [kPolar_comm]; exact p₃)
      | (rw [kPolar_comm]; exact p₂₃)

variable {D}

/-- the two boundary maps separate the same attracting points -/
theorem Attr.planeDet_eq_zero_iff {γ₁ γ₂ : Γ} {ξ₁ ξ₂ η₁ η₂ : Fin 2 → ℝ} (h₁ : D.Attr γ₁ ξ₁ η₁)
    (h₂ : D.Attr γ₂ ξ₂ η₂) : planeDet ξ₁ ξ₂ = 0 ↔ planeDet η₁ η₂ = 0 := by
  obtain ⟨x, y, hb⟩ := D.exists_isBase
  have key : ∀ z : Fin 3 → Fin 2 → ℝ,
      (∀ i j, i ≠ j → planeDet (z i) (z j) ≠ 0) → ∀ a b : Fin 2 → ℝ, a ≠ 0 → b ≠ 0 → planeDet a b ≠ 0 →
      ∃ l, cyclicDet a b (z l) ≠ 0 := by
    intro z hz a b ha hb hab
    obtain ⟨l, h1, h2⟩ := exists_index_good hz hz ha hb
    exact ⟨l, mul_ne_zero (mul_ne_zero hab (by rw [planeDet_swap]; simpa using h2)) h1⟩
  constructor <;> intro h <;> by_contra h'
  · obtain ⟨l, hl⟩ := key y hb.ne_right _ _ h₁.2.1 h₂.2.1 h'
    obtain ⟨γ, hγ⟩ := hb.1 l
    exact hl ((h₁.cyclic h₂ hγ).2.2.1 (by simp [cyclicDet, h]))
  · obtain ⟨l, hl⟩ := key x hb.ne_left _ _ h₁.1.1 h₂.1.1 h'
    obtain ⟨γ, hγ⟩ := hb.1 l
    exact hl ((h₁.cyclic h₂ hγ).2.2.2 (by simp [cyclicDet, h]))

/-! ## 3. The compact set -/

variable (D)

/-- The vectors of norm `1` over the pairs of attracting points, with the sign given by three of them. -/
def nullSet (x y : Fin 3 → Fin 2 → ℝ) : Set (KAmb 2) := {l | ∃ γ ξ η, D.Attr γ ξ η ∧ l = kNull ξ η ∧ ‖l‖ = 1 ∧
  ∀ i, 0 ≤ kPolar (-1) (kNull (x i) (y i)) l}

variable {D}
variable {x y : Fin 3 → Fin 2 → ℝ}

theorem IsBase.exists_pos (hb : D.IsBase x y) {γ : Γ} {ξ η : Fin 2 → ℝ} (h : D.Attr γ ξ η) :
    ∃ r : ℝ, r ≠ 0 ∧ r • kNull ξ η ∈ D.nullSet x y := by
  obtain ⟨i, h1, h2⟩ := exists_index_good hb.ne_left hb.ne_right h.1.1 h.2.1
  obtain ⟨δ, hδ⟩ := hb.1 i
  have hn : 0 < ‖kNull ξ η‖ := norm_pos_iff.2 (kNull_ne_zero h.1.1 h.2.1)
  have hB : kPolar (-1) (kNull (x i) (y i)) (kNull ξ η) ≠ 0 := by
    rw [kPolar_kNull]; exact div_ne_zero (mul_ne_zero h1 h2) two_ne_zero
  have main : ∀ s : ℝ, |s| = 1 → 0 < s * kPolar (-1) (kNull (x i) (y i)) (kNull ξ η) →
      ∃ r : ℝ, r ≠ 0 ∧ r • kNull ξ η ∈ D.nullSet x y := by
    intro s hs hpos
    have hs0 : s ≠ 0 := fun h => by rw [h] at hs; simp at hs
    refine ⟨s * ‖kNull ξ η‖⁻¹, mul_ne_zero hs0 (inv_ne_zero hn.ne'), γ, (s * ‖kNull ξ η‖⁻¹) • ξ, η,
      ⟨h.1.smul (mul_ne_zero hs0 (inv_ne_zero hn.ne')), h.2⟩, by rw [kNull_smul_left], ?_, fun j => ?_⟩
    · rw [norm_smul, norm_mul, norm_inv, norm_norm, Real.norm_eq_abs, hs, one_mul, inv_mul_cancel₀ hn.ne']
    · rw [kPolar_smul_right]
      have e : s * ‖kNull ξ η‖⁻¹ * kPolar (-1) (kNull (x j) (y j)) (kNull ξ η) =
        ‖kNull ξ η‖⁻¹ * (s * kPolar (-1) (kNull (x j) (y j)) (kNull ξ η)) := by ring
      rw [e]
      refine mul_nonneg (inv_nonneg.2 hn.le) ?_
      by_cases hij : j = i
      · rw [hij]; exact hpos.le
      · obtain ⟨δ', hδ'⟩ := hb.1 j
        have h3 := hδ.triple_nonneg h hδ'
        rw [kPolar_comm (-1) (kNull ξ η)] at h3
        have h4 := hb.2 j i hij
        have h5 : 0 ≤ (s * kPolar (-1) (kNull (x i) (y i)) (kNull ξ η)) *
            (s * kPolar (-1) (kNull (x j) (y j)) (kNull ξ η)) := by
          have h6 := nonneg_of_mul_nonneg_left h3 h4
          have h7 : s * s = 1 := by rw [← abs_mul_abs_self, hs, one_mul]
          calc (0 : ℝ) ≤ _ := h6
            _ = (s * s) * (kPolar (-1) (kNull (x i) (y i)) (kNull ξ η) *
              kPolar (-1) (kNull (x j) (y j)) (kNull ξ η)) := by rw [h7, one_mul]
            _ = _ := by ring
        exact nonneg_of_mul_nonneg_right h5 hpos
  rcases lt_or_gt_of_ne hB with h3 | h3
  · exact main (-1) (by simp) (by linarith)
  · exact main 1 (by simp) (by linarith)

/-- the three of the base, normalised -/
theorem IsBase.exists_base_smul (hb : D.IsBase x y) (i : Fin 3) :
    ∃ r : ℝ, 0 < r ∧ r • kNull (x i) (y i) ∈ D.nullSet x y := by
  obtain ⟨δ, hδ⟩ := hb.1 i
  obtain ⟨r, hr, hm⟩ := hb.exists_pos hδ
  refine ⟨r, ?_, hm⟩
  obtain ⟨-, -, -, -, -, -, h⟩ := hm
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ i := by
    by_cases h0 : i = 0
    · exact ⟨1, by rw [h0]; decide⟩
    · exact ⟨0, fun h => h0 h.symm⟩
  have h1 := h j
  rw [kPolar_smul_right] at h1
  have h2 := nonneg_of_mul_nonneg_left h1 (hb.2 j i hj)
  exact lt_of_le_of_ne h2 hr.symm

theorem IsBase.nonneg₀ (hb : D.IsBase x y) {l m : KAmb 2} (hl : l ∈ D.nullSet x y)
    (hm : m ∈ D.nullSet x y) : 0 ≤ kPolar (-1) l m := by
  obtain ⟨γ, ξ, η, h, rfl, -, hp⟩ := hl
  obtain ⟨γ', ξ', η', h', rfl, -, hp'⟩ := hm
  obtain ⟨i, h1, h2⟩ := exists_index_good hb.ne_left hb.ne_left h.1.1 h'.1.1
  obtain ⟨δ, hδ⟩ := hb.1 i
  have h3 := hδ.triple_nonneg h h'
  have pos : ∀ {γ ξ η}, D.Attr γ ξ η → planeDet (x i) ξ ≠ 0 →
      0 ≤ kPolar (-1) (kNull (x i) (y i)) (kNull ξ η) → 0 < kPolar (-1) (kNull (x i) (y i)) (kNull ξ η) := by
    intro γ ξ η h h1 hp
    refine lt_of_le_of_ne hp fun h0 => ?_
    rw [kPolar_kNull] at h0
    exact mul_ne_zero h1 (fun h2 => h1 ((hδ.planeDet_eq_zero_iff h).2 h2)) (by linarith)
  have q1 := pos h h1 (hp i)
  have q2 := pos h' h2 (hp' i)
  rw [kPolar_comm (-1) (kNull ξ' η')] at h3
  exact nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left h3 q2) q1

theorem isCompact_closure_nullSet : IsCompact (closure (D.nullSet x y)) :=
  (isCompact_sphere (0 : KAmb 2) 1).of_isClosed_subset isClosed_closure
    (closure_minimal (fun l hl => by obtain ⟨-, -, -, -, -, h, -⟩ := hl; simpa using h) Metric.isClosed_sphere)

theorem norm_of_mem_closure {l : KAmb 2} (h : l ∈ closure (D.nullSet x y)) : ‖l‖ = 1 := by
  have : closure (D.nullSet x y) ⊆ Metric.sphere (0 : KAmb 2) 1 :=
    closure_minimal (fun l hl => by obtain ⟨-, -, -, -, -, h, -⟩ := hl; simpa using h) Metric.isClosed_sphere
  simpa using this h

theorem ne_zero_of_mem_closure {l : KAmb 2} (h : l ∈ closure (D.nullSet x y)) : l ≠ 0 := fun h0 => by
  have := norm_of_mem_closure h; rw [h0, norm_zero] at this; norm_num at this

theorem null_of_mem_closure {l : KAmb 2} (h : l ∈ closure (D.nullSet x y)) : kForm (-1) l = 0 := by
  have hc : IsClosed {l : KAmb 2 | kForm (-1) l = 0} := by
    refine isClosed_eq ?_ continuous_const
    rw [show kForm (d := 2) (-1) = _ from funext kForm_neg_one_eq]; fun_prop
  exact closure_minimal (fun l hl => by obtain ⟨_, ξ, η, -, rfl, -⟩ := hl; exact kForm_kNull ξ η) hc h

theorem IsBase.nonneg (hb : D.IsBase x y) {l m : KAmb 2} (hl : l ∈ closure (D.nullSet x y))
    (hm : m ∈ closure (D.nullSet x y)) : 0 ≤ kPolar (-1) l m := by
  have h := closure_minimal (s := D.nullSet x y ×ˢ D.nullSet x y)
    (t := {z : KAmb 2 × KAmb 2 | 0 ≤ kPolar (-1) z.1 z.2}) (fun z hz => hb.nonneg₀ hz.1 hz.2)
    (isClosed_le continuous_const (continuous_kPolar_pair (-1)))
  rw [closure_prod_eq] at h
  exact h (show (l, m) ∈ _ from ⟨hl, hm⟩)

theorem IsBase.exists_kPolar_pos (hb : D.IsBase x y) {m : KAmb 2} (hm : m ∈ closure (D.nullSet x y)) :
    ∃ i, 0 < kPolar (-1) (kNull (x i) (y i)) m := by
  obtain ⟨ξ, η, hξ, hη, rfl⟩ := exists_eq_kNull (null_of_mem_closure hm) (ne_zero_of_mem_closure hm)
  obtain ⟨i, h1, h2⟩ := exists_index_good hb.ne_left hb.ne_right hξ hη
  refine ⟨i, lt_of_le_of_ne ?_ fun h => ?_⟩
  · obtain ⟨r, hr, hr'⟩ := hb.exists_base_smul i
    have := hb.nonneg (subset_closure hr') hm
    rw [kPolar_smul_left] at this
    exact nonneg_of_mul_nonneg_right this hr
  · rw [kPolar_kNull] at h; exact mul_ne_zero h1 h2 (by linarith)

/-! ## 4. The representation -/

theorem mem_closure_of_mapsTo {S : Set (KAmb 2)} (hS : ∀ l ∈ S, ‖l‖ = 1) (g : KAmb 2 ≃ₗ[ℝ] KAmb 2)
    (h : ∀ l ∈ S, ∃ r : ℝ, 0 < r ∧ ∃ m ∈ S, g l = r • m) {l : KAmb 2} (hl : l ∈ closure S) :
    ∃ r : ℝ, 0 < r ∧ ∃ m ∈ closure S, g l = r • m := by
  have hl1 : ‖l‖ = 1 := by
    have : closure S ⊆ Metric.sphere (0 : KAmb 2) 1 :=
      closure_minimal (fun l hl => by simpa using hS l hl) Metric.isClosed_sphere
    simpa using this hl
  have hl0 : l ≠ 0 := fun h => by rw [h, norm_zero] at hl1; norm_num at hl1
  have hg0 : 0 < ‖g l‖ := norm_pos_iff.2 (by simpa using hl0)
  refine ⟨‖g l‖, hg0, ‖g l‖⁻¹ • g l, ?_, by rw [smul_smul, mul_inv_cancel₀ hg0.ne', one_smul]⟩
  have hc : Continuous g := LinearMap.continuous_of_finiteDimensional (g : KAmb 2 →ₗ[ℝ] KAmb 2)
  have hc' : ContinuousAt (fun l => ‖g l‖⁻¹ • g l) l := (hc.norm.continuousAt.inv₀ hg0.ne').smul hc.continuousAt
  refine hc'.continuousWithinAt.mem_closure hl fun m hm => ?_
  obtain ⟨r, hr, k, hk, e⟩ := h m hm
  have : ‖g m‖ = r := by rw [e, norm_smul, hS k hk, mul_one, Real.norm_of_nonneg hr.le]
  simp only [this]
  rw [e, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]; exact hk

variable (D) in
/-- `g ∈ G₋₁` lifts `(h_l γ, h_r γ)` and keeps the cone on `Λ`. -/
def IsLift (x y : Fin 3 → Fin 2 → ℝ) (γ : Γ) (g : kGroup (-1) 2) : Prop :=
  (∃ A B : SL(2, ℝ), pslMk A = D.hl γ ∧ pslMk B = D.hr γ ∧ g = adsLRHom (A, B)) ∧
  ∀ l ∈ closure (D.nullSet x y), ∃ r : ℝ, 0 < r ∧ ∃ m ∈ closure (D.nullSet x y),
    (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = r • m

theorem IsBase.exists_isLift (hb : D.IsBase x y) (γ : Γ) : ∃ g, D.IsLift x y γ g := by
  obtain ⟨A, hA⟩ := pslMk_surjective (D.hl γ)
  obtain ⟨B, hB⟩ := pslMk_surjective (D.hr γ)
  have h1 : ∀ l ∈ D.nullSet x y, ∃ r : ℝ, r ≠ 0 ∧ ∃ m ∈ D.nullSet x y, adsLR A B l = r • m := by
    rintro l ⟨δ, ξ, η, h, rfl, -, -⟩
    obtain ⟨r, hr, hm⟩ := hb.exists_pos (h.conj hA hB)
    exact ⟨r⁻¹, inv_ne_zero hr, _, hm, by rw [smul_smul, inv_mul_cancel₀ hr, one_smul, adsLR_kNull]⟩
  -- one sign
  have h2 : ∀ l ∈ D.nullSet x y, ∀ m ∈ D.nullSet x y, 0 < kPolar (-1) l m → ∀ r r' : ℝ,
      ∀ l' ∈ D.nullSet x y, ∀ m' ∈ D.nullSet x y, adsLR A B l = r • l' → adsLR A B m = r' • m' →
      0 < r * r' := by
    intro l _ m _ hp r r' l' hl' m' hm' e e'
    have h3 := kPolar_map (g := (adsLR A B : KAmb 2 →ₗ[ℝ] KAmb 2)) (kForm_adsLR A B) l m
    simp only [LinearEquiv.coe_coe] at h3
    rw [e, e', kPolar_smul_left, kPolar_smul_right] at h3
    have h4 := hb.nonneg₀ hl' hm'
    by_contra h5; push Not at h5
    have := mul_nonpos_of_nonpos_of_nonneg h5 h4
    linarith
  choose s hs hsm using hb.exists_base_smul
  obtain ⟨r₀, hr₀, m₀, hm₀, e₀⟩ := h1 _ (hsm 0)
  have h3 : ∀ l ∈ D.nullSet x y, ∀ r : ℝ, ∀ m ∈ D.nullSet x y, adsLR A B l = r • m → 0 < r₀ * r := by
    intro l hl r m hm e
    obtain ⟨i, hi⟩ := hb.exists_kPolar_pos (subset_closure hl)
    obtain ⟨r₁, hr₁, m₁, hm₁, e₁⟩ := h1 _ (hsm i)
    have h4 := h2 _ (hsm i) _ hl (by rw [kPolar_smul_left]; exact mul_pos (hs i) hi) _ _ _ hm₁ _ hm e₁ e
    by_cases h0 : i = 0
    · subst h0
      have h5 : 0 < r₀ * r₁ := by
        obtain ⟨j, hj⟩ : ∃ j : Fin 3, j ≠ 0 := ⟨1, by decide⟩
        obtain ⟨r₂, hr₂, m₂, hm₂, e₂⟩ := h1 _ (hsm j)
        have hp : 0 < kPolar (-1) (s 0 • kNull (x 0) (y 0)) (s j • kNull (x j) (y j)) := by
          rw [kPolar_smul_left, kPolar_smul_right]
          exact mul_pos (hs 0) (mul_pos (hs j) (hb.2 0 j hj.symm))
        have q1 := h2 _ (hsm 0) _ (hsm j) hp _ _ _ hm₀ _ hm₂ e₀ e₂
        have q2 := h2 _ (hsm 0) _ (hsm j) hp _ _ _ hm₁ _ hm₂ e₁ e₂
        have : 0 < (r₀ * r₁) * r₂ ^ 2 := by nlinarith [mul_pos q1 q2]
        exact (mul_pos_iff_of_pos_right (by positivity)).1 this
      have : 0 < (r₀ * r) * r₁ ^ 2 := by nlinarith [mul_pos h5 h4]
      exact (mul_pos_iff_of_pos_right (by positivity)).1 this
    · have h5 := h2 _ (hsm 0) _ (hsm i) (by
        rw [kPolar_smul_left, kPolar_smul_right]
        exact mul_pos (hs 0) (mul_pos (hs i) (hb.2 0 i (Ne.symm h0)))) _ _ _ hm₀ _ hm₁ e₀ e₁
      have : 0 < (r₀ * r) * r₁ ^ 2 := by nlinarith [mul_pos h5 h4]
      exact (mul_pos_iff_of_pos_right (by positivity)).1 this
  have hS : ∀ l ∈ D.nullSet x y, ‖l‖ = 1 := fun l hl => norm_of_mem_closure (subset_closure hl)
  rcases lt_or_gt_of_ne hr₀ with h0 | h0
  · refine ⟨adsLRHom (-A, B), ⟨-A, B, by rw [pslMk_neg, hA], hB, rfl⟩, fun l hl => ?_⟩
    refine mem_closure_of_mapsTo hS _ (fun l hl => ?_) hl
    obtain ⟨r, hr, m, hm, e⟩ := h1 l hl
    refine ⟨-r, ?_, m, hm, ?_⟩
    · have := h3 l hl r m hm e; nlinarith
    · rw [adsLRHom_apply, adsLR_neg_left, e, neg_smul]
  · refine ⟨adsLRHom (A, B), ⟨A, B, hA, hB, rfl⟩, fun l hl => ?_⟩
    refine mem_closure_of_mapsTo hS _ (fun l hl => ?_) hl
    obtain ⟨r, hr, m, hm, e⟩ := h1 l hl
    exact ⟨r, (mul_pos_iff_of_pos_left h0).1 (h3 l hl r m hm e), m, hm, e⟩

/-- two lifts are equal or opposite -/
theorem eq_or_neg_of_lift {γ : Γ} {A B A' B' : SL(2, ℝ)} (hA : pslMk A = D.hl γ) (hB : pslMk B = D.hr γ)
    (hA' : pslMk A' = D.hl γ) (hB' : pslMk B' = D.hr γ) :
    (∀ p, adsLR A' B' p = adsLR A B p) ∨ ∀ p, adsLR A' B' p = -adsLR A B p := by
  rcases eq_or_eq_neg_of_pslMk_eq (hA.trans hA'.symm) with rfl | rfl <;>
    rcases eq_or_eq_neg_of_pslMk_eq (hB.trans hB'.symm) with rfl | rfl
  · exact Or.inl fun p => rfl
  · exact Or.inr fun p => adsLR_neg_right _ _ _
  · exact Or.inr fun p => adsLR_neg_left _ _ _
  · exact Or.inl fun p => by rw [adsLR_neg_left, adsLR_neg_right, neg_neg]

theorem IsBase.ne_neg (hb : D.IsBase x y) {m m' : KAmb 2} (hm : m ∈ closure (D.nullSet x y))
    (hm' : m' ∈ closure (D.nullSet x y)) {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r') : r • m ≠ -(r' • m') := by
  intro e
  obtain ⟨i, hi⟩ := hb.exists_kPolar_pos hm
  obtain ⟨s, hs, hs'⟩ := hb.exists_base_smul i
  have h1 := hb.nonneg (subset_closure hs') hm'
  rw [kPolar_smul_left] at h1
  have h1' := nonneg_of_mul_nonneg_right h1 hs
  have h2 := congrArg (kPolar (-1) (kNull (x i) (y i))) e
  rw [kPolar_neg_right, kPolar_smul_right, kPolar_smul_right] at h2
  have := mul_pos hr hi
  have := mul_nonneg hr'.le h1'
  linarith

theorem IsBase.isLift_unique (hb : D.IsBase x y) {γ : Γ} {g g' : kGroup (-1) 2} (h : D.IsLift x y γ g)
    (h' : D.IsLift x y γ g') : g = g' := by
  obtain ⟨⟨A, B, hA, hB, rfl⟩, hc⟩ := h
  obtain ⟨⟨A', B', hA', hB', rfl⟩, hc'⟩ := h'
  rcases eq_or_neg_of_lift hA hB hA' hB' with h | h
  · exact kGroup_ext fun p => (h p).symm
  · exfalso
    obtain ⟨s, hs, hs'⟩ := hb.exists_base_smul 0
    obtain ⟨r, hr, m, hm, e⟩ := hc _ (subset_closure hs')
    obtain ⟨r', hr', m', hm', e'⟩ := hc' _ (subset_closure hs')
    rw [adsLRHom_apply] at e e'
    refine hb.ne_neg hm' hm hr' hr ?_
    rw [← e, ← e']; exact h _

theorem IsLift.mul {γ γ' : Γ} {g g' : kGroup (-1) 2} (h : D.IsLift x y γ g) (h' : D.IsLift x y γ' g') :
    D.IsLift x y (γ * γ') (g * g') := by
  obtain ⟨⟨A, B, hA, hB, rfl⟩, hc⟩ := h
  obtain ⟨⟨A', B', hA', hB', rfl⟩, hc'⟩ := h'
  refine ⟨⟨A * A', B * B', by rw [map_mul, ← hA, ← hA']; rfl, by rw [map_mul, ← hB, ← hB']; rfl, ?_⟩,
    fun l hl => ?_⟩
  · rw [← map_mul]; rfl
  · obtain ⟨r', hr', m', hm', e'⟩ := hc' l hl
    obtain ⟨r, hr, m, hm, e⟩ := hc m' hm'
    exact ⟨r' * r, mul_pos hr' hr, m, hm, by rw [kGroup_mul_apply, e', map_smul, e, smul_smul]⟩

/-- **The representation `ρ`**. -/
def IsBase.rho (hb : D.IsBase x y) : Γ →* kGroup (-1) 2 :=
  MonoidHom.mk' (fun γ => (hb.exists_isLift γ).choose) fun γ γ' =>
    hb.isLift_unique (hb.exists_isLift (γ * γ')).choose_spec
      ((hb.exists_isLift γ).choose_spec.mul (hb.exists_isLift γ').choose_spec)

theorem IsBase.isLift_rho (hb : D.IsBase x y) (γ : Γ) : D.IsLift x y γ (hb.rho γ) :=
  (hb.exists_isLift γ).choose_spec

/-! ## 5. The boundary loops -/

theorem _root_.GX.IsAttractingVec.exists_eigen {g : PSL(2, ℝ)} {ξ : Fin 2 → ℝ} (h : IsAttractingVec g ξ) {A : SL(2, ℝ)}
    (hA : pslMk A = g) : ∃ l : ℝ, 1 < |l| ∧ slVec A ξ = l • ξ := by
  obtain ⟨-, B, l, hB, hl, he⟩ := h
  rcases eq_or_eq_neg_of_pslMk_eq (hB.trans hA.symm) with rfl | rfl
  · exact ⟨l, lt_abs.2 (Or.inl hl), he⟩
  · exact ⟨-l, lt_abs.2 (Or.inr (by simpa using hl)), by rw [slVec_neg, he, neg_smul]⟩

/-- A lift of a hyperbolic element, on its two fixed points. -/
theorem _root_.GX.IsAttractingVec.exists_lift {g : PSL(2, ℝ)} {p q : Fin 2 → ℝ} (hp : IsAttractingVec g p)
    (hq : IsAttractingVec g⁻¹ q) : ∃ (A : SL(2, ℝ)) (l : ℝ), pslMk A = g ∧ 1 < l ∧ slVec A p = l • p ∧
      slVec A q = l⁻¹ • q := by
  have hpq := hp.planeDet_ne_zero hq
  obtain ⟨-, A, l, hA, hl, he⟩ := hp
  obtain ⟨m, hm, hm'⟩ := hq.exists_eigen (A := A⁻¹) (by rw [← hA]; rfl)
  have hm0 : m ≠ 0 := fun h => by rw [h, abs_zero] at hm; linarith
  have h1 : slVec A q = m⁻¹ • q := by
    rw [eq_inv_smul_iff₀ hm0, ← slVec_smul, ← hm', slVec_slVec_inv]
  have h2 := eigen_mul_eq_one he h1 hpq
  exact ⟨A, l, hA, hl, he, by rw [h1, eq_inv_of_mul_eq_one_right h2]⟩

/-- The attracting point of a power. -/
theorem _root_.GX.IsAttractingVec.of_zpow {g : PSL(2, ℝ)} {p q ξ : Fin 2 → ℝ} (hp : IsAttractingVec g p)
    (hq : IsAttractingVec g⁻¹ q) {n : ℤ} (hξ : IsAttractingVec (g ^ n) ξ) : planeDet p ξ = 0 ∨ planeDet q ξ = 0 := by
  obtain ⟨A, l, hA, hl, h1, h2⟩ := hp.exists_lift hq
  have hl0 : l ≠ 0 := by positivity
  obtain ⟨m, hm, h3⟩ := hξ.exists_eigen (A := A ^ n) (by rw [← hA]; rfl)
  by_contra h
  push Not at h
  have e1 := eigen_mul_eq_one (slVec_zpow hl0 h1 n) h3 h.1
  have e2 := eigen_mul_eq_one (slVec_zpow (inv_ne_zero hl0) h2 n) h3 h.2
  have h4 : l ^ n * l⁻¹ ^ n = 1 := by rw [← mul_zpow, mul_inv_cancel₀ hl0, one_zpow]
  have h5 : m ^ 2 = 1 := by
    calc m ^ 2 = (l ^ n * l⁻¹ ^ n) * m ^ 2 := by rw [h4, one_mul]
      _ = (l ^ n * m) * (l⁻¹ ^ n * m) := by ring
      _ = 1 := by rw [e1, e2, one_mul]
  have := one_lt_sq_iff_one_lt_abs m |>.2 hm
  linarith

/-- `Γ` has no torsion. -/
theorem torsionFree (D : HolonomyPair Γ I) {γ : Γ} (h : IsOfFinOrder γ) : γ = 1 := by
  by_contra h1
  obtain ⟨n, hn, hγ⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  obtain ⟨ξ, η, hξ, -⟩ := D.exists_attr h1
  obtain ⟨A, hA⟩ := pslMk_surjective (D.hl γ)
  obtain ⟨l, hl, he⟩ := hξ.exists_eigen hA
  have h2 : pslMk 1 = pslMk (A ^ n) := by
    change (1 : PSL(2, ℝ)) = (pslMk A) ^ n
    rw [hA, ← map_pow, hγ, map_one]
  have h3 := slVec_npow he n
  have h4 : 1 < |l ^ n| := by rw [abs_pow]; exact one_lt_pow₀ hl hn.ne'
  rcases eq_or_eq_neg_of_pslMk_eq h2 with h5 | h5
  · rw [h5, slVec_one] at h3
    have : l ^ n = 1 := (smul_left_injective ℝ hξ.1 (by simpa using h3)).symm
    rw [this] at h4; simp at h4
  · rw [h5, slVec_neg, slVec_one] at h3
    have : l ^ n = -1 := (smul_left_injective ℝ hξ.1 (by simpa using h3)).symm
    rw [this] at h4; simp at h4

variable {i k : I} {p p' q q' : Fin 2 → ℝ}

/-- The attracting points off `⟨c⟩` are not those of `c`. -/
theorem side_ne (hp : D.Attr (D.c i) p p') (hq : D.Attr (D.c i)⁻¹ q q') {γ : Γ}
    (hγ : γ ∉ Subgroup.zpowers (D.c i)) {ξ η : Fin 2 → ℝ} (h : D.Attr γ ξ η) :
    (planeDet p ξ ≠ 0 ∧ planeDet q ξ ≠ 0) ∧ planeDet p' η ≠ 0 ∧ planeDet q' η ≠ 0 := by
  have h1 := D.side i p q hp.1 (by rw [← map_inv]; exact hq.1) γ γ ξ ξ hγ hγ h.1 h.1
  have h2 : cyclicDet p ξ q ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
  have a : planeDet p ξ ≠ 0 := fun h0 => h2 (by simp [cyclicDet, h0])
  have b : planeDet q ξ ≠ 0 := fun h0 => h2 (by rw [planeDet_swap] at h0; simp [cyclicDet, neg_eq_zero.1 h0])
  exact ⟨⟨a, b⟩, fun h0 => a ((hp.planeDet_eq_zero_iff h).2 h0), fun h0 => b ((hq.planeDet_eq_zero_iff h).2 h0)⟩

/-- **`⟨c_i⟩` is the stabiliser of the axis of `h_l c_i`** (l.3275–3276 for `U(c)`): an element that takes one fixed point of `h_l c_i`
to one of the two is a power of `c_i`. -/
theorem mem_zpowers_of_fix (hp : D.Attr (D.c i) p p') (hq : D.Attr (D.c i)⁻¹ q q') {γ : Γ} {A : SL(2, ℝ)}
    (hA : pslMk A = D.hl γ) (h : planeDet p (slVec A p) = 0 ∨ planeDet p (slVec A q) = 0 ∧
      planeDet q (slVec A p) = 0) : γ ∈ Subgroup.zpowers (D.c i) := by
  by_contra hγ
  have h1 : γ ≠ 1 := fun h => hγ (h ▸ Subgroup.one_mem _)
  have hh := D.hyperbolic_left γ h1
  rw [← hA] at hh
  have fin : planeDet p (slVec A p) ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := exists_eq_smul_of_planeDet_eq_zero hp.1.1 h0
    rcases isAttracting_or_of_eigen hh hp.1.1 hr with h2 | h2
    · rw [hA] at h2
      obtain ⟨η, hη⟩ := exists_isAttracting (D.hyperbolic_right γ h1)
      exact (side_ne hp hq hγ ⟨h2, hη⟩).1.1 (planeDet_self p)
    · rw [hA, ← map_inv] at h2
      obtain ⟨η, hη⟩ := exists_isAttracting (D.hyperbolic_right γ⁻¹ (inv_ne_one.2 h1))
      exact (side_ne hp hq (fun h => hγ (by simpa using h)) ⟨h2, hη⟩).1.1 (planeDet_self p)
  rcases h with h | ⟨h2, h3⟩
  · exact fin h
  · obtain ⟨r, hr⟩ := exists_eq_smul_of_planeDet_eq_zero hq.1.1 h3
    have h4 : planeDet p (slVec A (slVec A p)) = 0 := by rw [hr, slVec_smul, planeDet_smul_right, h2, mul_zero]
    have h5 : planeDet p (slVec A (slVec A p)) =
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) * planeDet p (slVec A p) := by
      rw [sl_cayley]; simp only [planeDet, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h4] at h5
    have h6 := (mul_eq_zero.1 h5.symm).resolve_right fin
    change 4 < Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 at hh
    rw [h6] at hh; norm_num at hh

/-- **The axes of `γ c_k γ⁻¹` and `c_i` are different**, except when `k = i` and `γ ∈ ⟨c_i⟩`. -/
theorem conj_not_mem {γ : Γ} (h : ¬(i = k ∧ γ ∈ Subgroup.zpowers (D.c i))) :
    γ * D.c k * γ⁻¹ ∉ Subgroup.zpowers (D.c i) := by
  rintro ⟨n, hn⟩
  simp only at hn
  obtain ⟨p, p', hp⟩ := D.exists_attr (D.c_ne_one i)
  obtain ⟨q, q', hq⟩ := D.exists_attr (inv_ne_one.2 (D.c_ne_one i))
  obtain ⟨r, r', hr⟩ := D.exists_attr (D.c_ne_one k)
  obtain ⟨s, s', hs⟩ := D.exists_attr (inv_ne_one.2 (D.c_ne_one k))
  obtain ⟨G, hG⟩ := pslMk_surjective (D.hl γ)
  obtain ⟨G', hG'⟩ := pslMk_surjective (D.hr γ)
  -- the two loops have the same axis
  have hr2 := hr.conj hG hG'
  have hs2 := hs.conj hG hG'
  have hs3 : γ * (D.c k)⁻¹ * γ⁻¹ = (D.c i) ^ (-n) := by rw [zpow_neg, hn]; group
  rw [← hn] at hr2
  rw [hs3] at hs2
  have hr3 := hr2.1; have hs4 := hs2.1
  rw [map_zpow] at hr3 hs4
  have h1 := hp.1.of_zpow (by rw [← map_inv]; exact hq.1) hr3
  have h2 := hp.1.of_zpow (by rw [← map_inv]; exact hq.1) hs4
  have hrs : planeDet (slVec G r) (slVec G s) ≠ 0 := by
    rw [planeDet_slVec]; exact hr.1.planeDet_ne_zero (by rw [← map_inv]; exact hs.1)
  have hrs' : ∀ a : Fin 2 → ℝ, a ≠ 0 → planeDet a (slVec G r) = 0 → planeDet a (slVec G s) ≠ 0 :=
    fun a ha h3 h4 => hrs (planeDet_eq_zero_of_common ha (by rw [planeDet_swap, h3, neg_zero])
      (by rw [planeDet_swap, h4, neg_zero]))
  -- `γ⁻¹ c_i γ ∈ ⟨c_k⟩`
  have h3 : γ⁻¹ * D.c i * γ ∈ Subgroup.zpowers (D.c k) := by
    by_contra h4
    have hp2 := hp.conj (δ := γ⁻¹) (A := G⁻¹) (B := G'⁻¹) (by rw [map_inv, ← hG]; rfl)
      (by rw [map_inv, ← hG']; rfl)
    rw [inv_inv] at hp2
    obtain ⟨⟨h5, h6⟩, -⟩ := side_ne hr hs h4 hp2
    rw [← planeDet_slVec G, slVec_slVec_inv, planeDet_swap] at h5 h6
    rcases h1 with h1 | h1
    · exact h5 (by rw [h1, neg_zero])
    · rcases h2 with h2 | h2
      · exact h6 (by rw [h2, neg_zero])
      · exact hrs' q hq.1.1 h1 h2
  obtain ⟨m, hm⟩ := h3
  simp only at hm
  have h4 : D.c i ^ (n * m - 1) = 1 := by
    have : D.c i = D.c i ^ (n * m) := by
      calc D.c i = γ * (γ⁻¹ * D.c i * γ) * γ⁻¹ := by group
        _ = (γ * D.c k * γ⁻¹) ^ m := by rw [← hm, conj_zpow]
        _ = _ := by rw [← hn, ← zpow_mul]
    rw [zpow_sub, zpow_one, ← this, mul_inv_cancel]
  have h5 : n * m = 1 := by
    by_contra h5
    exact D.c_ne_one i (D.torsionFree (isOfFinOrder_iff_zpow_eq_one.2 ⟨n * m - 1, by omega, h4⟩))
  have h6 : γ * D.c k * γ⁻¹ = D.c i ∨ γ * D.c k * γ⁻¹ = (D.c i)⁻¹ := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h5 with h | h
    · left; rw [← hn, h, zpow_one]
    · right; rw [← hn, h, zpow_neg_one]
  obtain rfl := D.eq_of_conj k i γ h6
  refine h ⟨rfl, ?_⟩
  have h7 := hp.conj hG hG'
  have h8 := hq.conj hG hG'
  rcases h6 with h6 | h6
  · rw [h6] at h7
    exact mem_zpowers_of_fix hp hq hG (Or.inl (hp.1.planeDet_eq_zero h7.1))
  · have h6' : γ * (D.c k)⁻¹ * γ⁻¹ = D.c k := by
      rw [show γ * (D.c k)⁻¹ * γ⁻¹ = (γ * D.c k * γ⁻¹)⁻¹ by group, h6, inv_inv]
    rw [h6] at h7
    rw [h6'] at h8
    exact mem_zpowers_of_fix hp hq hG (Or.inr ⟨hp.1.planeDet_eq_zero h8.1, hq.1.planeDet_eq_zero h7.1⟩)

/-! ## 6. The frame of an axis -/

/-- the first vector of the basis -/
def e₁ : Fin 2 → ℝ := ![1, 0]
/-- the second vector of the basis -/
def e₂ : Fin 2 → ℝ := ![0, 1]

theorem planeDet_e₁ (z : Fin 2 → ℝ) : planeDet e₁ z = z 1 := by simp [planeDet, e₁]
theorem planeDet_e₂ (z : Fin 2 → ℝ) : planeDet z e₂ = z 0 := by simp [planeDet, e₂]

theorem slVec_add (A : SL(2, ℝ)) (ξ η : Fin 2 → ℝ) : slVec A (ξ + η) = slVec A ξ + slVec A η := by
  simp [slVec, Matrix.mulVec_add]

theorem eq_e₁_add_e₂ (z : Fin 2 → ℝ) : z = z 0 • e₁ + z 1 • e₂ := by
  ext j; fin_cases j <;> simp [e₁, e₂]

theorem slVec_slDiag_e₁ (l : ℝˣ) : slVec (slDiag l) e₁ = (l : ℝ) • e₁ := slVec_slDiag_zero l

theorem slVec_slDiag_e₂ (l : ℝˣ) : slVec (slDiag l) e₂ = (l : ℝ)⁻¹ • e₂ := by
  ext i; fin_cases i <;> simp [slVec_zero_eq, slVec_one_eq, slDiag, e₂]

theorem slVec_slDiag_zpow (l : ℝˣ) (n : ℤ) (z : Fin 2 → ℝ) : slVec (slDiag l ^ n) z =
    ((l : ℝ) ^ n * z 0) • e₁ + ((l : ℝ)⁻¹ ^ n * z 1) • e₂ := by
  conv_lhs => rw [eq_e₁_add_e₂ z]
  rw [slVec_add, slVec_smul, slVec_smul, slVec_zpow l.ne_zero (slVec_slDiag_e₁ l) n,
    slVec_zpow (inv_ne_zero l.ne_zero) (slVec_slDiag_e₂ l) n, smul_smul, smul_smul, mul_comm (z 0),
    mul_comm (z 1)]

theorem sl_ext {A B : SL(2, ℝ)} (h1 : slVec A e₁ = slVec B e₁) (h2 : slVec A e₂ = slVec B e₂) : A = B := by
  ext i j
  have a := congrFun h1 i
  have b := congrFun h2 i
  fin_cases i <;> fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, e₁, e₂] at a b ⊢ <;> assumption

/-- The basis of the two fixed points. -/
theorem _root_.GX.IsAttractingVec.exists_diag {g : PSL(2, ℝ)} {p q : Fin 2 → ℝ} (hp : IsAttractingVec g p)
    (hq : IsAttractingVec g⁻¹ q) : ∃ (P : SL(2, ℝ)) (l : ℝˣ), 1 < (l : ℝ) ∧ g = pslMk (P * slDiag l * P⁻¹) ∧
      slVec P e₁ = p ∧ slVec P e₂ = (planeDet p q)⁻¹ • q := by
  have hs := hp.planeDet_ne_zero hq
  obtain ⟨A, l, hA, hl, h1, h2⟩ := hp.exists_lift hq
  have hl0 : l ≠ 0 := by positivity
  set s := planeDet p q with hsdef
  let P : SL(2, ℝ) := ⟨!![p 0, s⁻¹ * q 0; p 1, s⁻¹ * q 1], by
    rw [Matrix.det_fin_two_of]
    have : s = p 0 * q 1 - p 1 * q 0 := rfl
    have h3 : s⁻¹ * s = 1 := inv_mul_cancel₀ hs
    rw [this] at h3 ⊢; linear_combination h3⟩
  have hP1 : slVec P e₁ = p := by
    ext j; fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, P, e₁]
  have hP2 : slVec P e₂ = s⁻¹ • q := by
    ext j; fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, P, e₂]
  refine ⟨P, Units.mk0 l hl0, hl, ?_, hP1, hP2⟩
  rw [← hA]
  congr 1
  have : A * P = P * slDiag (Units.mk0 l hl0) := by
    refine sl_ext ?_ ?_
    · rw [slVec_mul, slVec_mul, hP1, h1, slVec_slDiag_e₁, slVec_smul, hP1]; rfl
    · rw [slVec_mul, slVec_mul, hP2, slVec_slDiag_e₂, slVec_smul, slVec_smul, hP2, h2, smul_comm]; rfl
  rw [← this, mul_inv_cancel_right]

theorem trSq_diag (P : SL(2, ℝ)) (l : ℝˣ) : PSL2.trSq (pslMk (P * slDiag l * P⁻¹)) =
    PSL2.trSq (pslMk (slDiag l)) := by
  rw [PSL2.trSq_mk, PSL2.trSq_mk, sl_trace_conj]

theorem trSq_inv (g : PSL(2, ℝ)) : PSL2.trSq g⁻¹ = PSL2.trSq g := by
  obtain ⟨A, rfl⟩ := pslMk_surjective g
  change Matrix.trace ((A⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = _
  rw [sl_trace_inv]; rfl

/-- the slope `z₀ / z₁` is the coordinate on the half-circle beside the axis -/
theorem cyclicDet_e₁_pos_iff {z w : Fin 2 → ℝ} (hz : z 1 ≠ 0) (hw : w 1 ≠ 0) :
    0 < cyclicDet e₁ z w ↔ z 0 / z 1 < w 0 / w 1 := by
  have h0 : 0 < (z 1 * w 1) ^ 2 := by positivity
  have e : cyclicDet e₁ z w = (z 1 * w 1) ^ 2 * (w 0 / w 1 - z 0 / z 1) := by
    simp only [cyclicDet, planeDet, e₁, Matrix.cons_val_zero, Matrix.cons_val_one]; field_simp; ring
  rw [e, mul_pos_iff_of_pos_left h0, sub_pos]

variable (D) in
/-- the lifts of one boundary loop, diagonal, with the other attracting points between the two fixed points -/
structure Frame (x y : Fin 3 → Fin 2 → ℝ) (i : I) (c : Γ) (P Q : SL(2, ℝ)) (l : ℝˣ) (m M : ℝ) : Prop where
  eq_or : c = D.c i ∨ c = (D.c i)⁻¹
  one_lt : 1 < (l : ℝ)
  left : D.hl c = pslMk (P * slDiag l * P⁻¹)
  right : D.hr c = pslMk (Q * slDiag l * Q⁻¹)
  attr₁ : D.Attr c (slVec P e₁) (slVec Q e₁)
  attr₂ : D.Attr c⁻¹ (slVec P e₂) (slVec Q e₂)
  mem : kNull (slVec P e₁) (slVec Q e₁) ∈ D.nullSet x y
  m_pos : 0 < m
  pos : ∀ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) → D.Attr γ ξ η →
    0 < slVec P⁻¹ ξ 0 * slVec P⁻¹ ξ 1 ∧ 0 < slVec Q⁻¹ η 0 * slVec Q⁻¹ η 1
  ratio : ∀ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) → D.Attr γ ξ η →
    m ≤ (slVec P⁻¹ ξ 0 / slVec P⁻¹ ξ 1) / (slVec Q⁻¹ η 0 / slVec Q⁻¹ η 1) ∧
    (slVec P⁻¹ ξ 0 / slVec P⁻¹ ξ 1) / (slVec Q⁻¹ η 0 / slVec Q⁻¹ η 1) ≤ M

variable (D) in
/-- there are attracting points off `⟨c_i⟩` -/
theorem exists_not_mem (i : I) : ∃ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) ∧ D.Attr γ ξ η := by
  obtain ⟨x, y, hb⟩ := D.exists_isBase
  obtain ⟨p, p', hp⟩ := D.exists_attr (D.c_ne_one i)
  obtain ⟨q, q', hq⟩ := D.exists_attr (inv_ne_one.2 (D.c_ne_one i))
  by_contra h
  push Not at h
  have h1 : ∀ j, planeDet (x j) p = 0 ∨ planeDet (x j) q = 0 := fun j => by
    obtain ⟨γ, hγ⟩ := hb.1 j
    obtain ⟨n, hn⟩ : γ ∈ Subgroup.zpowers (D.c i) := by
      by_contra h2; exact h _ _ _ h2 hγ
    have h2 := hγ.1
    rw [← hn, map_zpow] at h2
    have := hp.1.of_zpow (by rw [← map_inv]; exact hq.1) h2
    exact this.imp (fun t => by rw [planeDet_swap, t, neg_zero]) fun t => by rw [planeDet_swap, t, neg_zero]
  obtain ⟨j, h2, h3⟩ := exists_index_good hb.ne_left hb.ne_left hp.1.1 hq.1.1
  rcases h1 j with h | h
  · exact h2 h
  · exact h3 h

/-- bounds of the ratio, from an order-preserving equivariant correspondence -/
theorem ratio_bound {u v u0 v0 L : ℝ} {n : ℤ} (hL : 1 < L) (hu0 : 0 < u0) (hv0 : 0 < v0)
    (h1 : L ^ n * u0 ≤ u) (h2 : u ≤ L ^ (n + 1) * u0) (h3 : L ^ n * v0 ≤ v)
    (h4 : v ≤ L ^ (n + 1) * v0) : u0 / (L * v0) ≤ u / v ∧ u / v ≤ L * u0 / v0 := by
  have hn : 0 < L ^ n := by positivity
  have hv : 0 < v := lt_of_lt_of_le (by positivity) h3
  rw [zpow_add_one₀ (by positivity)] at h2 h4
  constructor
  · rw [div_le_div_iff₀ (by positivity) hv]
    calc u0 * v ≤ u0 * (L ^ n * L * v0) := by gcongr
      _ = (L ^ n * u0) * (L * v0) := by ring
      _ ≤ u * (L * v0) := by gcongr
  · rw [div_le_div_iff₀ hv hv0]
    calc u * v0 ≤ (L ^ n * L * u0) * v0 := by gcongr
      _ = L * u0 * (L ^ n * v0) := by ring
      _ ≤ L * u0 * v := by gcongr

theorem IsBase.exists_frame (hb : D.IsBase x y) (i : I) : ∃ c P Q l m M, D.Frame x y i c P Q l m M := by
  -- the loop or its inverse
  obtain ⟨c, hc, hside⟩ : ∃ c, (c = D.c i ∨ c = (D.c i)⁻¹) ∧ ∀ p p' q q', D.Attr c p p' → D.Attr c⁻¹ q q' →
      ∀ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) → D.Attr γ ξ η → cyclicDet p ξ q < 0 ∧ cyclicDet p' η q' < 0 := by
    obtain ⟨γ₀, ξ₀, η₀, hγ₀, h₀⟩ := D.exists_not_mem i
    obtain ⟨p, p', hp⟩ := D.exists_attr (D.c_ne_one i)
    obtain ⟨q, q', hq⟩ := D.exists_attr (inv_ne_one.2 (D.c_ne_one i))
    have hs := D.side i
    have sm : ∀ (r s : ℝ) (a b z : Fin 2 → ℝ), cyclicDet (r • a) z (s • b) = (r * s) ^ 2 * cyclicDet a z b := by
      intro r s a b z
      simp only [cyclicDet, planeDet_smul_left, planeDet_smul_right]; ring
    have hq' : IsAttractingVec (D.hl (D.c i))⁻¹ q := by rw [← map_inv]; exact hq.1
    have h1 := D.side i p q hp.1 hq' γ₀ γ₀ ξ₀ ξ₀ hγ₀ hγ₀ h₀.1 h₀.1
    have h2 : cyclicDet p ξ₀ q ≠ 0 := fun h0 => by rw [h0] at h1; simp at h1
    have rev : ∀ a b z : Fin 2 → ℝ, cyclicDet a z b = -cyclicDet b z a := by
      intro a b z; simp only [cyclicDet, planeDet]; ring
    rcases lt_or_gt_of_ne h2 with h3 | h3
    · refine ⟨D.c i, Or.inl rfl, fun a a' b b' ha hb' γ ξ η hγ h => ?_⟩
      have h4 : cyclicDet a ξ b < 0 := by
        have h5 := D.side i p q hp.1 hq' γ₀ γ ξ₀ ξ hγ₀ hγ h₀.1 h.1
        obtain ⟨r, hr, rfl⟩ := hp.1.exists_smul ha.1
        obtain ⟨s, hs, rfl⟩ := hq.1.exists_smul hb'.1
        rw [sm]
        exact mul_neg_of_pos_of_neg (by positivity) (neg_of_mul_pos_right h5 h3.le)
      exact ⟨h4, (ha.cyclic h hb').2.1.1 h4⟩
    · refine ⟨(D.c i)⁻¹, Or.inr rfl, fun a a' b b' ha hb' γ ξ η hγ h => ?_⟩
      rw [inv_inv] at hb'
      have h4 : cyclicDet a ξ b < 0 := by
        have h5 := D.side i p q hp.1 hq' γ₀ γ ξ₀ ξ hγ₀ hγ h₀.1 h.1
        obtain ⟨r, hr, rfl⟩ := hq.1.exists_smul ha.1
        obtain ⟨s, hs, rfl⟩ := hp.1.exists_smul hb'.1
        rw [rev, sm, neg_lt_zero]
        exact mul_pos (by positivity) (pos_of_mul_pos_right h5 h3.le)
      exact ⟨h4, (ha.cyclic h hb').2.1.1 h4⟩
  have hc1 : c ≠ 1 := by
    rcases hc with rfl | rfl
    · exact D.c_ne_one i
    · exact inv_ne_one.2 (D.c_ne_one i)
  have hcz : c ∈ Subgroup.zpowers (D.c i) := by
    rcases hc with rfl | rfl
    · exact Subgroup.mem_zpowers _
    · exact inv_mem (Subgroup.mem_zpowers _)
  obtain ⟨p₀, p', hp₀⟩ := D.exists_attr hc1
  obtain ⟨q, q', hq⟩ := D.exists_attr (inv_ne_one.2 hc1)
  obtain ⟨r, hr, hmem⟩ := hb.exists_pos hp₀
  set p := r • p₀ with hpdef
  have hp : D.Attr c p p' := ⟨hp₀.1.smul hr, hp₀.2⟩
  rw [← kNull_smul_left] at hmem
  obtain ⟨P, l, hl, hP, hP1, hP2⟩ := hp.1.exists_diag (by rw [← map_inv]; exact hq.1)
  obtain ⟨Q, l', hl', hQ, hQ1, hQ2⟩ := hp.2.exists_diag (by rw [← map_inv]; exact hq.2)
  have hs : planeDet p q ≠ 0 := hp.1.planeDet_ne_zero (by rw [← map_inv]; exact hq.1)
  have hs' : planeDet p' q' ≠ 0 := hp.2.planeDet_ne_zero (by rw [← map_inv]; exact hq.2)
  -- one translation length
  obtain rfl : l' = l := by
    have h1 : PSL2.trSq (pslMk (slDiag l)) = PSL2.trSq (pslMk (slDiag l')) := by
      rw [← trSq_diag P l, ← trSq_diag Q l', ← hP, ← hQ]
      rcases hc with rfl | rfl
      · exact D.length_eq i
      · rw [map_inv, map_inv, trSq_inv, trSq_inv]; exact D.length_eq i
    have ha : ∀ l : ℝˣ, 1 < (l : ℝ) → PSL2.IsHyperbolic (pslMk (slDiag l)) := fun l hl =>
      PSL2.isHyperbolic_slDiag (lt_abs.2 (Or.inl hl))
    exact ((PSL2.slDiag_conj_iff hl hl').1 (((ha l hl).isConj_iff_trSq_eq (ha l' hl')).2 h1)).symm
  -- positivity
  have pos1 : ∀ (P : SL(2, ℝ)) (p q ξ : Fin 2 → ℝ), planeDet p q ≠ 0 → slVec P e₁ = p →
      slVec P e₂ = (planeDet p q)⁻¹ • q → cyclicDet p ξ q < 0 → 0 < slVec P⁻¹ ξ 0 * slVec P⁻¹ ξ 1 := by
    intro P p q ξ hs h1 h2 h3
    have a : slVec P⁻¹ ξ 0 = (planeDet p q)⁻¹ * planeDet ξ q := by
      rw [← planeDet_e₂ (slVec P⁻¹ ξ), ← planeDet_slVec P, slVec_slVec_inv, h2, planeDet_smul_right]
    have b : slVec P⁻¹ ξ 1 = planeDet p ξ := by
      rw [← planeDet_e₁ (slVec P⁻¹ ξ), ← planeDet_slVec P, slVec_slVec_inv, h1]
    have e : slVec P⁻¹ ξ 0 * slVec P⁻¹ ξ 1 = ((planeDet p q)⁻¹) ^ 2 * -cyclicDet p ξ q := by
      rw [a, b, cyclicDet, planeDet_swap p q]; field_simp
    rw [e]; exact mul_pos (by positivity) (neg_pos.2 h3)
  have pos : ∀ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) → D.Attr γ ξ η →
      0 < slVec P⁻¹ ξ 0 * slVec P⁻¹ ξ 1 ∧ 0 < slVec Q⁻¹ η 0 * slVec Q⁻¹ η 1 := fun γ ξ η hγ h =>
    have h1 := hside p p' q q' hp hq γ ξ η hγ h
    ⟨pos1 P p q ξ hs hP1 hP2 h1.1, pos1 Q p' q' η hs' hQ1 hQ2 h1.2⟩
  have dpos : ∀ a b : ℝ, 0 < a * b → 0 < a / b ∧ b ≠ 0 := fun a b h => by
    have hb : b ≠ 0 := fun h0 => by rw [h0, mul_zero] at h; exact lt_irrefl _ h
    refine ⟨?_, hb⟩
    rw [show a / b = a * b * (b⁻¹) ^ 2 by field_simp]; positivity
  -- one order
  have mono : ∀ γ ξ η γ' ξ' η', γ ∉ Subgroup.zpowers (D.c i) → D.Attr γ ξ η → γ' ∉ Subgroup.zpowers (D.c i) →
      D.Attr γ' ξ' η' → (slVec P⁻¹ ξ 0 / slVec P⁻¹ ξ 1 < slVec P⁻¹ ξ' 0 / slVec P⁻¹ ξ' 1 ↔
        slVec Q⁻¹ η 0 / slVec Q⁻¹ η 1 < slVec Q⁻¹ η' 0 / slVec Q⁻¹ η' 1) := by
    intro γ ξ η γ' ξ' η' hγ h hγ' h'
    have a := pos _ _ _ hγ h
    have b := pos _ _ _ hγ' h'
    rw [← cyclicDet_e₁_pos_iff (dpos _ _ a.1).2 (dpos _ _ b.1).2,
      ← cyclicDet_e₁_pos_iff (dpos _ _ a.2).2 (dpos _ _ b.2).2, ← cyclicDet_slVec P e₁,
      ← cyclicDet_slVec Q e₁, slVec_slVec_inv, slVec_slVec_inv, slVec_slVec_inv, slVec_slVec_inv, hP1, hQ1]
    exact (hp.cyclic h h').1
  obtain ⟨γ₀, ξ₀, η₀, hγ₀, h₀⟩ := D.exists_not_mem i
  have hu0 := (dpos _ _ (pos _ _ _ hγ₀ h₀).1).1
  have hv0 := (dpos _ _ (pos _ _ _ hγ₀ h₀).2).1
  set u₀ := slVec P⁻¹ ξ₀ 0 / slVec P⁻¹ ξ₀ 1 with hu₀
  set v₀ := slVec Q⁻¹ η₀ 0 / slVec Q⁻¹ η₀ 1 with hv₀
  have hl0 : (0 : ℝ) < l' := by linarith
  have hL : 1 < (l' : ℝ) ^ 2 := one_lt_pow₀ hl two_ne_zero
  -- the translates of one point
  have iter : ∀ n : ℤ, ∃ γ ξ η, γ ∉ Subgroup.zpowers (D.c i) ∧ D.Attr γ ξ η ∧
      slVec P⁻¹ ξ 0 / slVec P⁻¹ ξ 1 = ((l' : ℝ) ^ 2) ^ n * u₀ ∧
      slVec Q⁻¹ η 0 / slVec Q⁻¹ η 1 = ((l' : ℝ) ^ 2) ^ n * v₀ := by
    intro n
    have pw : ∀ P : SL(2, ℝ), pslMk (P * slDiag l' ^ n * P⁻¹) = pslMk (P * slDiag l' * P⁻¹) ^ n := by
      intro P
      rw [← conj_zpow]; rfl
    refine ⟨c ^ n * γ₀ * (c ^ n)⁻¹, _, _, fun h => hγ₀ ?_, h₀.conj (δ := c ^ n)
      (A := P * slDiag l' ^ n * P⁻¹) (B := Q * slDiag l' ^ n * Q⁻¹)
      (by rw [pw, ← hP, map_zpow]) (by rw [pw, ← hQ, map_zpow]), ?_, ?_⟩
    · have hz := zpow_mem hcz n
      have := mul_mem (mul_mem (inv_mem hz) h) hz
      convert this using 1; group
    all_goals
      rw [slVec_mul, slVec_mul, slVec_inv_slVec, slVec_slDiag_zpow]
      simp only [e₁, e₂, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
      rw [mul_div_mul_comm, inv_zpow, div_inv_eq_mul, ← mul_zpow, ← sq]
  refine ⟨c, P, Q, l', u₀ / ((l' : ℝ) ^ 2 * v₀), (l' : ℝ) ^ 2 * u₀ / v₀, hc, hl, hP, hQ,
    by rw [hP1, hQ1]; exact hp, ?_, by rw [hP1, hQ1]; exact hmem, by positivity, pos, ?_⟩
  · rw [hP2, hQ2]; exact ⟨hq.1.smul (inv_ne_zero hs), hq.2.smul (inv_ne_zero hs')⟩
  · intro γ ξ η hγ h
    have hu := (dpos _ _ (pos _ _ _ hγ h).1).1
    obtain ⟨n, hn1, hn2⟩ := exists_mem_Ico_zpow (div_pos hu hu0) hL
    rw [le_div_iff₀ hu0] at hn1
    rw [div_lt_iff₀ hu0] at hn2
    obtain ⟨γ₁, ξ₁, η₁, hγ₁, h₁, e₁', e₁''⟩ := iter n
    obtain ⟨γ₂, ξ₂, η₂, hγ₂, h₂, e₂', e₂''⟩ := iter (n + 1)
    refine ratio_bound hL hu0 hv0 hn1 hn2.le ?_ ?_
    · rw [← e₁''] ; rw [← e₁'] at hn1
      exact not_lt.1 fun h3 => absurd ((mono _ _ _ _ _ _ hγ h hγ₁ h₁).2 h3) (not_lt.2 hn1)
    · rw [← e₂''] ; rw [← e₂'] at hn2
      exact ((mono _ _ _ _ _ _ hγ h hγ₂ h₂).1 hn2).le

/-! ## 7. Finiteness -/

theorem exists_kappa_pair {u v : Fin 2 → ℝ} (h : planeDet u v ≠ 0) : ∃ κ : ℝ, 0 < κ ∧ ∀ A : SL(2, ℝ),
    (∃ a, ∀ m n, κ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A u a|) ∨
    ∃ a, ∀ m n, κ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A v a| := by
  set X := |u 0| + |u 1| + |v 0| + |v 1| + 1 with hX
  have hX0 : 0 < X := by positivity
  refine ⟨|planeDet u v| / (2 * X), by positivity, fun A => ?_⟩
  -- the largest coordinate of the two images
  obtain ⟨⟨b, a⟩, hmax⟩ := Finite.exists_max fun j : Bool × Fin 2 => |slVec A (cond j.1 u v) j.2|
  have key : ∀ m n, |planeDet u v| / (2 * X) * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤
      |slVec A (cond b u v) a| := by
    intro m n
    set N := |slVec A (cond b u v) a|
    have hu : |slVec A u m| ≤ N := hmax (true, m)
    have hv : |slVec A v m| ≤ N := hmax (false, m)
    have hN : 0 ≤ N := abs_nonneg _
    have hz : ∀ z : Fin 2 → ℝ, |planeDet z v| ≤ X → |planeDet u z| ≤ X →
        |planeDet u v| * |slVec A z m| ≤ 2 * X * N := by
      intro z h1 h2
      have e := congrFun (congrArg (slVec A) (planeDet_smul_eq u v z)) m
      rw [slVec_smul, slVec_add, slVec_smul, slVec_smul] at e
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e
      rw [← abs_mul, e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have h3 := mul_le_mul h1 hu (abs_nonneg _) hX0.le
      have h4 := mul_le_mul h2 hv (abs_nonneg _) hX0.le
      linarith
    have en : ∃ z : Fin 2 → ℝ, |planeDet z v| ≤ X ∧ |planeDet u z| ≤ X ∧
        slVec A z m = (A : Matrix (Fin 2) (Fin 2) ℝ) m n := by
      have p1 := abs_nonneg (u 0); have p2 := abs_nonneg (u 1)
      have p3 := abs_nonneg (v 0); have p4 := abs_nonneg (v 1)
      fin_cases n
      · refine ⟨e₁, ?_, ?_, by fin_cases m <;> simp [slVec_zero_eq, slVec_one_eq, e₁]⟩ <;>
          simp only [planeDet, e₁, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, mul_one, mul_zero,
            sub_zero, zero_sub, abs_neg] <;> linarith
      · refine ⟨e₂, ?_, ?_, by fin_cases m <;> simp [slVec_zero_eq, slVec_one_eq, e₂]⟩ <;>
          simp only [planeDet, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, mul_one, mul_zero,
            sub_zero, zero_sub, abs_neg] <;> linarith
    obtain ⟨z, h1, h2, h3⟩ := en
    have h4 := hz z h1 h2
    rw [h3] at h4
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  cases b
  · exact Or.inr ⟨a, key⟩
  · exact Or.inl ⟨a, key⟩

theorem exists_kappa {x : Fin 3 → Fin 2 → ℝ} (hx : ∀ i j, i ≠ j → planeDet (x i) (x j) ≠ 0) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ A : SL(2, ℝ), ∃ i₀, ∀ i, i ≠ i₀ →
      ∃ a, ∀ m n, κ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A (x i) a| := by
  have h1 : ∀ j : Fin 3 × Fin 3, ∃ κ : ℝ, 0 < κ ∧ (j.1 ≠ j.2 → ∀ A : SL(2, ℝ),
      (∃ a, ∀ m n, κ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A (x j.1) a|) ∨
      ∃ a, ∀ m n, κ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A (x j.2) a|) := fun j => by
    by_cases h : j.1 = j.2
    · exact ⟨1, one_pos, fun h' => absurd h h'⟩
    · obtain ⟨κ, h2, h3⟩ := exists_kappa_pair (hx _ _ h)
      exact ⟨κ, h2, fun _ => h3⟩
  choose k hk hk' using h1
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min k
  refine ⟨k j₀, hk j₀, fun A => ?_⟩
  by_cases hall : ∀ i, ∃ a, ∀ m n, k j₀ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ |slVec A (x i) a|
  · exact ⟨0, fun i _ => hall i⟩
  · push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    refine ⟨i₀, fun i hi => ?_⟩
    have mono : ∀ m n, k j₀ * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤
        k (i, i₀) * |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| := fun m n =>
      mul_le_mul_of_nonneg_right (hj₀ _) (abs_nonneg _)
    rcases hk' (i, i₀) hi A with ⟨a, ha⟩ | ⟨a, ha⟩
    · exact ⟨a, fun m n => (mono m n).trans (ha m n)⟩
    · obtain ⟨m, n, h⟩ := hi₀ a
      exact absurd ((mono m n).trans (ha m n)) (not_le.2 h)

theorem exists_half_le (A : SL(2, ℝ)) : ∃ m n, 1 / 2 ≤ |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| := by
  by_contra h
  push Not at h
  have h1 := sl_det_entries A
  have a := h 0 0; have b := h 0 1; have c := h 1 0; have d := h 1 1
  have e1 := mul_lt_mul'' a d (abs_nonneg _) (abs_nonneg _)
  have e2 := mul_lt_mul'' b c (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul] at e1 e2
  have := le_abs_self ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1)
  have := neg_abs_le ((A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0)
  linarith

theorem IsBase.finite_rho (hb : D.IsBase x y) (C : ℝ) : {γ | ∀ l ∈ closure (D.nullSet x y),
    ‖(hb.rho γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l‖ ≤ C}.Finite := by
  choose s hs hsm using hb.exists_base_smul
  obtain ⟨j₀, hj₀⟩ := Finite.exists_min s
  obtain ⟨κ, hκ, h1⟩ := exists_kappa hb.ne_left
  obtain ⟨κ', hκ', h2⟩ := exists_kappa hb.ne_right
  set K := 2 * (C / s j₀)
  refine (D.finite_bounded (2 * K / (κ * κ'))).subset fun γ hγ => ?_
  obtain ⟨⟨A, B, hA, hB, e⟩, -⟩ := hb.isLift_rho γ
  refine ⟨A, B, hA, hB, ?_⟩
  -- the images of the three
  have h3 : ∀ i a b, |slVec A (x i) a| * |slVec B (y i) b| ≤ K := fun i a b => by
    have h4 := hγ _ (subset_closure (hsm i))
    rw [e, adsLRHom_apply, map_smul, norm_smul, Real.norm_of_nonneg (hs i).le, adsLR_kNull] at h4
    refine (abs_mul_abs_le_norm_kNull _ _ a b).trans ?_
    have h5 : ‖kNull (slVec A (x i)) (slVec B (y i))‖ ≤ C / s j₀ := by
      rw [le_div_iff₀ (hs j₀)]
      have := mul_le_mul_of_nonneg_right (hj₀ i) (norm_nonneg (kNull (slVec A (x i)) (slVec B (y i))))
      linarith
    linarith
  obtain ⟨iA, hiA⟩ := h1 A
  obtain ⟨iB, hiB⟩ := h2 B
  obtain ⟨i, hi, hi'⟩ : ∃ i : Fin 3, i ≠ iA ∧ i ≠ iB := by
    have : ∀ a b : Fin 3, ∃ i : Fin 3, i ≠ a ∧ i ≠ b := by decide
    exact this iA iB
  obtain ⟨a, ha⟩ := hiA i hi
  obtain ⟨b, hb'⟩ := hiB i hi'
  have h6 : ∀ m n m' n', |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| * |(B : Matrix (Fin 2) (Fin 2) ℝ) m' n'| ≤
      K / (κ * κ') := fun m n m' n' => by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul (ha m n) (hb' m' n') (by positivity) (abs_nonneg _)
    linarith [h3 i a b]
  have h7 : 2 * K / (κ * κ') = 2 * (K / (κ * κ')) := by ring
  rw [h7]
  constructor
  · obtain ⟨m', n', h8⟩ := exists_half_le B
    intro m n
    have := h6 m n m' n'
    nlinarith [abs_nonneg ((A : Matrix (Fin 2) (Fin 2) ℝ) m n)]
  · obtain ⟨m, n, h8⟩ := exists_half_le A
    intro m' n'
    have := h6 m n m' n'
    nlinarith [abs_nonneg ((B : Matrix (Fin 2) (Fin 2) ℝ) m' n')]

/-! ## 8. The conclusion -/

/-- the null direction `(0, (1, σ e₂))` of `γ_ζ`, `σ = ±1` -/
def nullDir (σ : ℝ) : KAmb 2 := (0, (1, EuclideanSpace.single 1 σ))

/-- the point `(0, (cosh s, sinh s · e₂))` of the axis of `γ_ζ`, the geodesic `l₂` of l.3260 -/
def axisPt (s : ℝ) : KAmb 2 := (0, (Real.cosh s, EuclideanSpace.single 1 (Real.sinh s)))

/-- the point `(cosh s, (0, sinh s · e₁))` of the dual axis `l₁`, which `γ_ζ` fixes -/
def dualAxisPt (s : ℝ) : KAmb 2 := (Real.cosh s, (0, EuclideanSpace.single 0 (Real.sinh s)))

/-- **The null vectors beside the axis**, on its side `ε`: `z = (x₀, (t, y))` with `|y₂| < t`, and the two numbers
`u = ε y₁ + x₀`, `v = ε y₁ − x₀` positive, `m ≤ u / v ≤ M`. -/
def IsBeside (ε m M : ℝ) (z : KAmb 2) : Prop := |z.2.2 1| < z.2.1 ∧ 0 < ε * z.2.2 0 - z.1 ∧ 0 < ε * z.2.2 0 + z.1 ∧
  m * (ε * z.2.2 0 - z.1) ≤ ε * z.2.2 0 + z.1 ∧ ε * z.2.2 0 + z.1 ≤ M * (ε * z.2.2 0 - z.1)

variable (D) in
/-- **The two ends of one boundary loop.** -/
structure IsEnd (ρ : Γ →* kGroup (-1) 2) (Λ : Set (KAmb 2)) (i : I) (g : kGroup (-1) 2) (ζ ε m M : ℝ) : Prop where
  ζ_pos : 0 < ζ
  /-- the side of the axis on which the other attracting points are -/
  ε_eq : ε = 1 ∨ ε = -1
  m_pos : 0 < m
  /-- `ρ c_i` is conjugate to the `γ_ζ` of record -/
  rho_c : ρ (D.c i) = g * adsBTZGamma ζ * g⁻¹
  /-- `ζ` is the length of the boundary component -/
  trSq_eq : PSL2.trSq (D.hl (D.c i)) = 4 * Real.cosh (ζ / 2) ^ 2
  /-- the attracting null vector of `ρ c_i` is in the cone on `Λ`, over `(x⁺(h_l c_i), x⁺(h_r c_i))` -/
  attr : ∃ r : ℝ, 0 < r ∧ ∃ ξ η, D.Attr (D.c i) ξ η ∧ kNull ξ η ∈ Λ ∧
    kNull ξ η = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1)
  /-- and the repelling one -/
  attr_inv : ∃ r : ℝ, 0 < r ∧ ∃ ξ η, D.Attr (D.c i)⁻¹ ξ η ∧ kNull ξ η ∈ Λ ∧
    kNull ξ η = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1))
  /-- **the bounds**: a vector of `Λ` is on one of these two, or beside the axis with `m ≤ u / v ≤ M` -/
  dichotomy : ∀ l ∈ Λ, (∃ r : ℝ, 0 < r ∧ (l = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1) ∨
    l = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1)))) ∨
    IsBeside ε m M (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) l)
  /-- a vector of `Λ` over a pair of `δ ∉ ⟨c_i⟩` is beside the axis -/
  beside : ∀ (δ : Γ) (ξ η : Fin 2 → ℝ) (r : ℝ), δ ∉ Subgroup.zpowers (D.c i) → D.Attr δ ξ η → r • kNull ξ η ∈ Λ →
    IsBeside ε m M (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (r • kNull ξ η))

theorem kNull_e₁_e₁ : kNull e₁ e₁ = (1 / 2 : ℝ) • nullDir 1 := by
  obtain ⟨a, b, c, d⟩ := kNull_coord e₁ e₁
  refine Prod.ext (by rw [a]; simp [e₁, nullDir]) (Prod.ext (by rw [b]; simp [e₁, nullDir]) ?_)
  ext j; fin_cases j
  · exact c.trans (by simp [e₁, nullDir])
  · exact d.trans (by simp [e₁, nullDir])

theorem kNull_e₂_e₂ : kNull e₂ e₂ = (1 / 2 : ℝ) • nullDir (-1) := by
  obtain ⟨a, b, c, d⟩ := kNull_coord e₂ e₂
  refine Prod.ext (by rw [a]; simp [e₂, nullDir]) (Prod.ext (by rw [b]; simp [e₂, nullDir]) ?_)
  ext j; fin_cases j
  · exact c.trans (by simp [e₂, nullDir])
  · exact d.trans (by simp [e₂, nullDir]; norm_num)

/-- the closed region beside the axis -/
def besideCl (m M : ℝ) : Set (KAmb 2) := {z | 0 ≤ z.2.1 - z.2.2 1 ∧ 0 ≤ z.2.1 + z.2.2 1 ∧
    0 ≤ z.2.2 0 - z.1 ∧ m * (z.2.2 0 - z.1) ≤ z.2.2 0 + z.1 ∧ z.2.2 0 + z.1 ≤ M * (z.2.2 0 - z.1)}

theorem isClosed_besideCl (m M : ℝ) : IsClosed (besideCl m M) := by
  simp only [besideCl, setOf_and]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
      (isClosed_le (by fun_prop) (by fun_prop)))))

/-- proportional null vectors are over one pair -/
theorem planeDet_eq_zero_of_smul {ξ η p p' : Fin 2 → ℝ} {r : ℝ} (hη : η ≠ 0) (h : kNull ξ η = r • kNull p p') :
    planeDet p ξ = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, planeDet η z ≠ 0 := by
    refine ⟨![-η 1, η 0], fun h0 => hη ?_⟩
    simp only [planeDet, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
    have h1 : η 0 = 0 := by nlinarith [sq_nonneg (η 0), sq_nonneg (η 1)]
    have h2 : η 1 = 0 := by nlinarith [sq_nonneg (η 0), sq_nonneg (η 1)]
    ext j; fin_cases j <;> assumption
  have h1 := congrArg (fun a => kPolar (-1) a (kNull p z)) h
  simp only [kPolar_smul_left, kPolar_kNull, planeDet_self, zero_mul, zero_div, mul_zero] at h1
  have := (mul_eq_zero.1 (by linarith : planeDet ξ p * planeDet η z = 0)).resolve_right hz
  rw [planeDet_swap, this, neg_zero]

theorem kGroup_apply_inv (g : kGroup (-1) 2) (p : KAmb 2) : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2)
    (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) p) = p := by
  rw [← kGroup_mul_apply, mul_inv_cancel]; rfl

theorem kGroup_inv_apply (g : kGroup (-1) 2) (p : KAmb 2) : ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
    ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) p) = p := by
  rw [← kGroup_mul_apply, inv_mul_cancel]; rfl

/-- a null vector in the closed region is beside the axis or on it -/
theorem beside_or {m M : ℝ} (hm : 0 < m) {z : KAmb 2} (h0 : kForm (-1) z = 0) (hz : z ≠ 0)
    (h : 0 ≤ z.2.1 - z.2.2 1 ∧ 0 ≤ z.2.1 + z.2.2 1 ∧ 0 ≤ z.2.2 0 - z.1 ∧ m * (z.2.2 0 - z.1) ≤ z.2.2 0 + z.1 ∧
      z.2.2 0 + z.1 ≤ M * (z.2.2 0 - z.1)) :
    (∃ r : ℝ, 0 < r ∧ (z = r • nullDir 1 ∨ z = r • nullDir (-1))) ∨ IsBeside 1 m M z := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  rw [kForm_neg_one_eq] at h0
  rcases h3.eq_or_lt with h6 | h6
  · left
    rw [← h6, mul_zero] at h4 h5
    have hx : z.1 = 0 := by linarith
    have hy : z.2.2 0 = 0 := by linarith
    have ht : 0 < z.2.1 := by
      refine lt_of_le_of_ne (by linarith) fun h7 => hz ?_
      have : z.2.2 1 = 0 := by linarith
      refine Prod.ext hx (Prod.ext h7.symm ?_)
      ext j; fin_cases j <;> assumption
    have h8 : (z.2.1 - z.2.2 1) * (z.2.1 + z.2.2 1) = 0 := by rw [hx, hy] at h0; linarith
    refine ⟨z.2.1, ht, ?_⟩
    rcases mul_eq_zero.1 h8 with h9 | h9
    · left
      refine Prod.ext (by simp [hx, nullDir]) (Prod.ext (by simp [nullDir]) ?_)
      ext j; fin_cases j
      · simp [hy, nullDir]
      · simp [nullDir]; linarith
    · right
      refine Prod.ext (by simp [hx, nullDir]) (Prod.ext (by simp [nullDir]) ?_)
      ext j; fin_cases j
      · simp [hy, nullDir]
      · simp [nullDir]; linarith
  · right
    have h7 : 0 < z.2.2 0 + z.1 := lt_of_lt_of_le (mul_pos hm h6) h4
    have h8 : 0 < (z.2.1 - z.2.2 1) * (z.2.1 + z.2.2 1) := by
      have := mul_pos h6 h7; nlinarith
    have h9 : 0 < z.2.1 - z.2.2 1 := lt_of_le_of_ne h1 fun h => by rw [← h] at h8; simp at h8
    have h10 : 0 < z.2.1 + z.2.2 1 := lt_of_le_of_ne h2 fun h => by rw [← h] at h8; simp at h8
    exact ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by simpa using h4, by simpa using h5⟩

theorem trSq_diag_eq (P : SL(2, ℝ)) (l : ℝˣ) (hl : 1 < (l : ℝ)) :
    PSL2.trSq (pslMk (P * slDiag l * P⁻¹)) = 4 * Real.cosh (2 * Real.log l / 2) ^ 2 := by
  rw [trSq_diag, PSL2.trSq_pslMk_slDiag, mul_div_cancel_left₀ _ two_ne_zero, Real.cosh_log (by linarith),
    Units.val_inv_eq_inv_val]
  ring

theorem Frame.isEnd (hb : D.IsBase x y) {i : I} {c : Γ} {P Q : SL(2, ℝ)} {l : ℝˣ} {m M : ℝ}
    (F : D.Frame x y i c P Q l m M) :
    ∃ g ζ ε, D.IsEnd hb.rho (closure (D.nullSet x y)) i g ζ ε m M := by
  set g : kGroup (-1) 2 := adsLRHom (P, Q) with hg
  set ζ := 2 * Real.log (l : ℝ) with hζ
  have hl0 : (0 : ℝ) < l := by linarith [F.one_lt]
  have hζ0 : 0 < ζ := by have := Real.log_pos F.one_lt; positivity
  have hlζ : (l : ℝ) = Real.exp (ζ / 2) := by
    rw [hζ, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log hl0]
  set Λ := closure (D.nullSet x y) with hΛ
  have hE1 : kNull (slVec P e₁) (slVec Q e₁) = (1 / 2 : ℝ) • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1) := by
    rw [← map_smul, ← kNull_e₁_e₁, hg, adsLRHom_apply, adsLR_kNull]
  have hE2 : kNull (slVec P e₂) (slVec Q e₂) = (1 / 2 : ℝ) • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1)) := by
    rw [← map_smul, ← kNull_e₂_e₂, hg, adsLRHom_apply, adsLR_kNull]
  -- the image of `c`
  have hrho : hb.rho c = g * adsBTZGamma ζ * g⁻¹ := by
    have e : g * adsBTZGamma ζ * g⁻¹ = adsLRHom (P * slDiag l * P⁻¹, Q * slDiag l * Q⁻¹) := by
      have e1 : adsBTZGamma ζ = adsLRHom (slDiag l, slDiag l) := kGroup_ext fun p => by
        rw [adsLRHom_apply, adsLR_slDiag ζ l hlζ]
      rw [e1, hg, ← map_inv, ← map_mul, ← map_mul]; rfl
    obtain ⟨⟨A, B, hA, hB, e2⟩, hc⟩ := hb.isLift_rho c
    rw [e, e2]
    rcases eq_or_neg_of_lift F.left.symm F.right.symm hA hB with h | h
    · exact kGroup_ext fun p => h p
    · exfalso
      obtain ⟨r, hr, k, hk, e3⟩ := hc _ (subset_closure F.mem)
      rw [e2, adsLRHom_apply] at e3
      refine hb.ne_neg hk (subset_closure F.mem) hr (show 0 < (l : ℝ) * l by positivity) ?_
      rw [← e3]
      refine (h _).trans ?_
      rw [adsLR_kNull, slVec_mul, slVec_mul, slVec_mul, slVec_mul, slVec_inv_slVec, slVec_inv_slVec,
        slVec_slDiag_e₁, slVec_smul, slVec_smul, kNull_smul_left, kNull_smul_right, smul_smul]
  -- the second null vector
  obtain ⟨r₂, hr₂, hm₂⟩ : ∃ r : ℝ, 0 < r ∧ r • kNull (slVec P e₂) (slVec Q e₂) ∈ D.nullSet x y := by
    obtain ⟨r, hr, hm⟩ := hb.exists_pos F.attr₂
    refine ⟨r, lt_of_le_of_ne ?_ hr.symm, hm⟩
    have := hb.nonneg₀ F.mem hm
    rw [kPolar_smul_right, kPolar_kNull, planeDet_slVec, planeDet_slVec] at this
    have h1 : planeDet e₁ e₂ = 1 := by simp [planeDet, e₁, e₂]
    rw [h1] at this; linarith
  -- a vector over a pair, in the frame
  have ginv : ∀ ξ η, ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kNull ξ η) =
      kNull (slVec P⁻¹ ξ) (slVec Q⁻¹ η) := fun ξ η => by
    rw [hg, ← map_inv, adsLRHom_apply]; exact adsLR_kNull _ _ _ _
  have ne0 : ∀ k ∈ Λ, ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k ≠ 0 := fun k hk h =>
    ne_zero_of_mem_closure hk (by rw [← kGroup_apply_inv g k, h, map_zero])
  have nul : ∀ k ∈ Λ, kForm (-1) (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k) = 0 := fun k hk => by
    rw [kForm_kGroup]; exact null_of_mem_closure hk
  have cl : ∀ k ∈ Λ, ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k ∈ besideCl m M := by
    have hc : Continuous ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) := LinearMap.continuous_of_finiteDimensional
      (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)
    refine closure_minimal (fun k hk => ?_) ((isClosed_besideCl m M).preimage hc)
    have hk1 := hb.nonneg₀ F.mem hk
    have hk2 := hb.nonneg₀ hm₂ hk
    obtain ⟨γ, ξ, η, h, rfl, -, -⟩ := hk
    change ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kNull ξ η) ∈ besideCl m M
    rw [ginv]
    have e1 : planeDet (slVec P e₁) ξ = slVec P⁻¹ ξ 1 := by
      rw [← planeDet_e₁ (slVec P⁻¹ ξ), ← planeDet_slVec P e₁, slVec_slVec_inv]
    have e1' : planeDet (slVec Q e₁) η = slVec Q⁻¹ η 1 := by
      rw [← planeDet_e₁ (slVec Q⁻¹ η), ← planeDet_slVec Q e₁, slVec_slVec_inv]
    have e2 : planeDet (slVec P e₂) ξ = -slVec P⁻¹ ξ 0 := by
      rw [← planeDet_e₂ (slVec P⁻¹ ξ), ← planeDet_swap, ← planeDet_slVec P e₂, slVec_slVec_inv]
    have e2' : planeDet (slVec Q e₂) η = -slVec Q⁻¹ η 0 := by
      rw [← planeDet_e₂ (slVec Q⁻¹ η), ← planeDet_swap, ← planeDet_slVec Q e₂, slVec_slVec_inv]
    rw [kPolar_kNull, e1, e1'] at hk1
    rw [kPolar_smul_left, kPolar_kNull, e2, e2'] at hk2
    have hk2 := nonneg_of_mul_nonneg_right hk2 hr₂
    obtain ⟨a, b, c', d⟩ := kNull_coord (slVec P⁻¹ ξ) (slVec Q⁻¹ η)
    have z1 := (F.attr₁.planeDet_eq_zero_iff h)
    have z2 := (F.attr₂.planeDet_eq_zero_iff h)
    rw [e1, e1'] at z1
    rw [e2, e2', neg_eq_zero, neg_eq_zero] at z2
    have hpos := F.pos γ ξ η
    have hrat := F.ratio γ ξ η
    rw [besideCl, mem_setOf_eq, a, b, c', d]
    set u := slVec P⁻¹ ξ 0; set v := slVec P⁻¹ ξ 1; set u' := slVec Q⁻¹ η 0; set v' := slVec Q⁻¹ η 1
    have t1 : (v * v' + u * u') / 2 - (u * u' - v * v') / 2 = v * v' := by ring
    have t2 : (v * v' + u * u') / 2 + (u * u' - v * v') / 2 = u * u' := by ring
    have t3 : (u * v' + v * u') / 2 - (u * v' - v * u') / 2 = v * u' := by ring
    have t4 : (u * v' + v * u') / 2 + (u * v' - v * u') / 2 = u * v' := by ring
    rw [t1, t2, t3, t4]
    refine ⟨by linarith, by linarith, ?_⟩
    by_cases hγ : γ ∈ Subgroup.zpowers (D.c i)
    · -- on the axis
      have h0 : v = 0 ∨ u = 0 := by
        have hc1 : D.Attr c (slVec P e₁) (slVec Q e₁) := F.attr₁
        have hγ' : γ ∈ Subgroup.zpowers c := by
          rcases F.eq_or with h | h
          · rwa [h]
          · rwa [h, Subgroup.zpowers_inv]
        obtain ⟨n, hn⟩ := hγ'
        have h2 := h.1
        rw [← hn, map_zpow] at h2
        have := F.attr₁.1.of_zpow (by rw [← map_inv]; exact F.attr₂.1) h2
        rw [e1, e2, neg_eq_zero] at this
        exact this
      rcases h0 with h0 | h0
      · rw [h0, z1.1 h0]; simp
      · rw [h0, z2.1 h0]; simp
    · obtain ⟨p1, p2⟩ := hpos hγ h
      obtain ⟨q1, q2⟩ := hrat hγ h
      have hv : v ≠ 0 := fun h => by rw [h, mul_zero] at p1; exact lt_irrefl _ p1
      have hv' : v' ≠ 0 := fun h => by rw [h, mul_zero] at p2; exact lt_irrefl _ p2
      have hu' : u' ≠ 0 := fun h => by rw [h, zero_mul] at p2; exact lt_irrefl _ p2
      have hvv : 0 < v * v' := lt_of_le_of_ne (by linarith) (mul_ne_zero hv hv').symm
      have hvu : 0 < v * u' := by
        have : 0 < (v * u') * v' ^ 2 := by
          rw [show v * u' * v' ^ 2 = (v * v') * (u' * v') by ring]; exact mul_pos hvv p2
        exact (mul_pos_iff_of_pos_right (by positivity)).1 this
      have e3 : u / v / (u' / v') = (u * v') / (v * u') := by field_simp
      rw [e3] at q1 q2
      exact ⟨hvu.le, (le_div_iff₀ hvu).1 q1, (div_le_iff₀ hvu).1 q2⟩
  have dich : ∀ k ∈ Λ, (∃ r : ℝ, 0 < r ∧ (k = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1) ∨
      k = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1)))) ∨
      IsBeside 1 m M (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k) := by
    intro k hk
    refine (beside_or F.m_pos (nul k hk) (ne0 k hk) (cl k hk)).imp_left ?_
    rintro ⟨r, hr, h⟩
    refine ⟨r, hr, h.imp (fun h => ?_) fun h => ?_⟩ <;> rw [← map_smul, ← h, kGroup_apply_inv]
  have bes : ∀ (δ : Γ) (ξ η : Fin 2 → ℝ) (r : ℝ), δ ∉ Subgroup.zpowers (D.c i) → D.Attr δ ξ η → r • kNull ξ η ∈ Λ →
      IsBeside 1 m M (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (r • kNull ξ η)) := by
    intro δ ξ η r hδ h hk
    refine (dich _ hk).resolve_left ?_
    have hr0 : r ≠ 0 := fun h0 => ne_zero_of_mem_closure hk (by rw [h0, zero_smul])
    have h3 : planeDet (slVec P e₁) ξ ≠ 0 ∧ planeDet (slVec P e₂) ξ ≠ 0 := by
      rcases F.eq_or with h2 | h2
      · exact (side_ne (by rw [← h2]; exact F.attr₁) (by rw [← h2]; exact F.attr₂) hδ h).1
      · exact (side_ne (by rw [← inv_inv (D.c i), ← h2]; exact F.attr₂) (by rw [← h2]; exact F.attr₁) hδ h).1.symm
    rintro ⟨s, -, h1 | h1⟩
    · refine h3.1 (planeDet_eq_zero_of_smul (r := r⁻¹ * s * 2) h.2.1 (p' := slVec Q e₁) ?_)
      rw [hE1, smul_smul, show r⁻¹ * s * 2 * (1 / 2) = r⁻¹ * s by ring, mul_smul, ← h1, smul_smul,
        inv_mul_cancel₀ hr0, one_smul]
    · refine h3.2 (planeDet_eq_zero_of_smul (r := r⁻¹ * s * 2) h.2.1 (p' := slVec Q e₂) ?_)
      rw [hE2, smul_smul, show r⁻¹ * s * 2 * (1 / 2) = r⁻¹ * s by ring, mul_smul, ← h1, smul_smul,
        inv_mul_cancel₀ hr0, one_smul]
  have A1 : ∃ r : ℝ, 0 < r ∧ ∃ ξ η, D.Attr c ξ η ∧ kNull ξ η ∈ Λ ∧
      kNull ξ η = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1) :=
    ⟨1 / 2, by norm_num, _, _, F.attr₁, subset_closure F.mem, hE1⟩
  have A2 : ∃ r : ℝ, 0 < r ∧ ∃ ξ η, D.Attr c⁻¹ ξ η ∧ kNull ξ η ∈ Λ ∧
      kNull ξ η = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1)) :=
    ⟨r₂ * (1 / 2), by positivity, r₂ • slVec P e₂, _, ⟨F.attr₂.1.smul hr₂.ne', F.attr₂.2⟩,
      by rw [kNull_smul_left]; exact subset_closure hm₂, by rw [kNull_smul_left, hE2, smul_smul]⟩
  rcases F.eq_or with hc | hc
  · refine ⟨g, ζ, 1, hζ0, Or.inl rfl, F.m_pos, by rw [← hc]; exact hrho, ?_, by rw [← hc]; exact A1,
      by rw [← hc]; exact A2, dich, bes⟩
    rw [← hc, F.left]; exact trSq_diag_eq P l F.one_lt
  · -- the loop is the inverse: turn by `ρ`
    have hc' : D.c i = c⁻¹ := by rw [hc, inv_inv]
    have hR : ∀ σ : ℝ, ((g * adsRhoGamma : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir σ) =
        (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-σ)) := fun σ => by
      rw [kGroup_mul_apply, adsRhoGamma_apply]
      congr 1
      refine Prod.ext rfl (Prod.ext rfl ?_)
      ext j; fin_cases j <;> simp [nullDir]
    have hRi : ∀ k, (((g * adsRhoGamma)⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k =
        (adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2) (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) k) := fun k => by
      rw [mul_inv_rev, kGroup_mul_apply, inv_eq_of_mul_eq_one_left adsRhoGamma_mul_self]
    have hB : ∀ z, IsBeside 1 m M z → IsBeside (-1) m M ((adsRhoGamma : KAmb 2 ≃ₗ[ℝ] KAmb 2) z) := fun z h => by
      rw [adsRhoGamma_apply]
      simpa [IsBeside] using h
    refine ⟨g * adsRhoGamma, ζ, -1, hζ0, Or.inr rfl, F.m_pos, ?_, ?_, ?_, ?_, fun k hk => ?_,
      fun δ ξ η r hδ h hk => ?_⟩
    · have e : g * adsRhoGamma * adsBTZGamma ζ * (g * adsRhoGamma)⁻¹ = g * (adsBTZGamma (-ζ)) * g⁻¹ := by
        rw [mul_assoc g, adsRhoGamma_mul]; group
      have e2 : adsBTZGamma (-ζ) = (adsBTZGamma ζ)⁻¹ := by
        rw [eq_inv_iff_mul_eq_one, ← adsBTZGamma_add, neg_add_cancel, adsBTZGamma_zero]
      rw [hc', map_inv, hrho, e, e2]; group
    · rw [hc', map_inv, trSq_inv, F.left]; exact trSq_diag_eq P l F.one_lt
    · rw [hc', hR]; exact A2
    · rw [hc', inv_inv, hR, neg_neg]; exact A1
    · rw [hR, hR, neg_neg, hRi]
      refine (dich k hk).imp (fun ⟨r, hr, h⟩ => ⟨r, hr, h.symm⟩) (hB _)
    · rw [hRi]; exact hB _ (bes δ ξ η r hδ h hk)

/-! ### Consequences for the axes and for the dual axes -/

variable {ρ : Γ →* kGroup (-1) 2} {Λ : Set (KAmb 2)} {g g' : kGroup (-1) 2} {ζ ε m M ζ' ε' m' M' : ℝ}

theorem axisPt_eq (s : ℝ) : axisPt s = (Real.exp s / 2) • nullDir 1 + (Real.exp (-s) / 2) • nullDir (-1) := by
  refine Prod.ext (by simp [axisPt, nullDir]) (Prod.ext (by simp [axisPt, nullDir, Real.cosh_eq]; ring) ?_)
  ext j; fin_cases j
  · simp [axisPt, nullDir]
  · simp [axisPt, nullDir, Real.sinh_eq]; ring

theorem kForm_axisPt (s : ℝ) : kForm (-1) (axisPt s) = 1 := by
  rw [kForm_neg_one_eq]; simp [axisPt, Real.cosh_sq]

theorem kForm_dualAxisPt (s : ℝ) : kForm (-1) (dualAxisPt s) = 1 := by
  rw [kForm_neg_one_eq]; simp [dualAxisPt, Real.cosh_sq]

theorem kPolar_axisPt (s : ℝ) (z : KAmb 2) :
    kPolar (-1) (axisPt s) z = Real.cosh s * z.2.1 - Real.sinh s * z.2.2 1 := by
  rw [kPolar_neg_one_eq]; simp [axisPt]

theorem kPolar_dualAxisPt (s : ℝ) (z : KAmb 2) :
    kPolar (-1) (dualAxisPt s) z = Real.cosh s * z.1 - Real.sinh s * z.2.2 0 := by
  rw [kPolar_neg_one_eq]; simp [dualAxisPt]

theorem abs_sinh_lt_cosh (s : ℝ) : |Real.sinh s| < Real.cosh s :=
  abs_lt.2 ⟨by linarith [Real.exp_pos s, Real.cosh_add_sinh s], Real.sinh_lt_cosh s⟩

theorem kPolar_axisPt_pos (s : ℝ) {z : KAmb 2} (h : |z.2.2 1| < z.2.1) : 0 < kPolar (-1) (axisPt s) z := by
  rw [kPolar_axisPt]
  have h1 := abs_sinh_lt_cosh s
  have h2 := mul_lt_mul'' h1 h (abs_nonneg _) (abs_nonneg _)
  rw [← abs_mul] at h2
  linarith [le_abs_self (Real.sinh s * z.2.2 1)]

theorem kPolar_eq_inv (g : kGroup (-1) 2) (p q : KAmb 2) : kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) p) q =
    kPolar (-1) p (((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) := by
  rw [← kPolar_kGroup g p, kGroup_apply_inv]

/-- **The axis is in the dual domain**: a point of the axis is positive on all of `Λ`. -/
theorem IsEnd.axis_pos (E : D.IsEnd ρ Λ i g ζ ε m M) (s : ℝ) {l : KAmb 2} (hl : l ∈ Λ) :
    0 < kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s)) l := by
  rcases E.dichotomy l hl with ⟨r, hr, rfl | rfl⟩ | h
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_axisPt]
    refine mul_pos hr ?_
    have := Real.exp_pos (-s); rw [← Real.cosh_sub_sinh] at this; simpa [nullDir] using this
  · rw [kPolar_smul_right, kPolar_kGroup, kPolar_axisPt]
    refine mul_pos hr ?_
    have := Real.exp_pos s; rw [← Real.cosh_add_sinh] at this; simpa [nullDir] using this
  · rw [kPolar_eq_inv]; exact kPolar_axisPt_pos s h.1

/-- **The axes are far from each other**: for two different axes of conjugates of the `c_i`, `B₋₁(a, a') > 1`.
Everything is moved by an element of `Γ` so that the first axis is that of `c_i`. -/
theorem IsEnd.one_lt_axes (hmap : ∀ γ, ∀ l ∈ Λ, ∃ r : ℝ, 0 < r ∧ ∃ n ∈ Λ, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = r • n)
    (hlift : ∀ γ, ∃ A B : SL(2, ℝ), pslMk A = D.hl γ ∧ pslMk B = D.hr γ ∧ ρ γ = adsLRHom (A, B))
    (E : D.IsEnd ρ Λ i g ζ ε m M) (E' : D.IsEnd ρ Λ k g' ζ' ε' m' M') {γ : Γ}
    (h : ¬(i = k ∧ γ ∈ Subgroup.zpowers (D.c i))) (s s' : ℝ) :
    1 < kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s))
      ((ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s'))) := by
  have hc := conj_not_mem h
  have hc' : γ * (D.c k)⁻¹ * γ⁻¹ ∉ Subgroup.zpowers (D.c i) := fun h1 => hc (by
    have := inv_mem h1
    rwa [show (γ * (D.c k)⁻¹ * γ⁻¹)⁻¹ = γ * D.c k * γ⁻¹ by group] at this)
  obtain ⟨A, B, hA, hB, hAB⟩ := hlift γ
  -- one null end of the second axis
  have key : ∀ (δ : Γ) (σ : ℝ), γ * δ * γ⁻¹ ∉ Subgroup.zpowers (D.c i) → (∃ r : ℝ, 0 < r ∧ ∃ ξ η, D.Attr δ ξ η ∧
      kNull ξ η ∈ Λ ∧ kNull ξ η = r • (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir σ)) →
      ∃ (r : ℝ) (z : KAmb 2), 0 < r ∧ IsBeside ε m M z ∧ ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
        ((ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir σ))) = r • z := by
    rintro δ σ hδ ⟨r, hr, ξ, η, h1, h2, h3⟩
    obtain ⟨t, ht, n, hn, h4⟩ := hmap γ _ h2
    have h5 : n = t⁻¹ • kNull (slVec A ξ) (slVec B η) := by
      rw [eq_inv_smul_iff₀ ht.ne', ← h4, hAB, adsLRHom_apply, adsLR_kNull]
    have h6 := E.beside _ _ _ t⁻¹ hδ (h1.conj hA hB) (h5 ▸ hn)
    rw [← h5] at h6
    refine ⟨r⁻¹ * t, _, by positivity, h6, ?_⟩
    have h7 : (g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir σ) = r⁻¹ • kNull ξ η := by
      rw [h3, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
    rw [h7, map_smul, h4, smul_smul, map_smul]
  obtain ⟨r₁, z₁, hr₁, b₁, e₁'⟩ := key _ _ hc E'.attr
  obtain ⟨r₂, z₂, hr₂, b₂, e₂'⟩ := key _ _ hc' E'.attr_inv
  rw [kPolar_eq_inv]
  set w := ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2)
    ((ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s'))) with hw
  have hw1 : kForm (-1) w = 1 := by rw [hw, kForm_kGroup, kForm_kGroup, kForm_kGroup, kForm_axisPt]
  set α := Real.exp s' / 2 * r₁ with hα
  set β := Real.exp (-s') / 2 * r₂ with hβ
  have hα0 : 0 < α := by positivity
  have hβ0 : 0 < β := by positivity
  have hw2 : w = α • z₁ + β • z₂ := by
    rw [hw, axisPt_eq]; simp only [map_add, map_smul]; rw [e₁', e₂', smul_smul, smul_smul]
  have c1 : w.1 = α * z₁.1 + β * z₂.1 := by rw [hw2]; simp
  have c2 : w.2.1 = α * z₁.2.1 + β * z₂.2.1 := by rw [hw2]; simp
  have c3 : ∀ j, w.2.2 j = α * z₁.2.2 j + β * z₂.2.2 j := fun j => by rw [hw2]; simp
  obtain ⟨a1, a2, a3, -, -⟩ := b₁
  obtain ⟨a1', a2', a3', -, -⟩ := b₂
  rw [abs_lt] at a1 a1'
  have d1 : |w.2.2 1| < w.2.1 := by
    rw [abs_lt, c2, c3]
    constructor
    · have := mul_pos hα0 (sub_pos.2 a1.1); have := mul_pos hβ0 (sub_pos.2 a1'.1); linarith
    · have := mul_pos hα0 (sub_pos.2 a1.2); have := mul_pos hβ0 (sub_pos.2 a1'.2); linarith
  have d2 : 0 < ε * w.2.2 0 - w.1 := by
    rw [c1, c3]; have := mul_pos hα0 a2; have := mul_pos hβ0 a2'; linarith
  have d3 : 0 < ε * w.2.2 0 + w.1 := by
    rw [c1, c3]; have := mul_pos hα0 a3; have := mul_pos hβ0 a3'; linarith
  have hε : ε ^ 2 = 1 := by rcases E.ε_eq with h | h <;> rw [h] <;> norm_num
  have d4 : 1 < w.2.1 ^ 2 - w.2.2 1 ^ 2 := by
    rw [kForm_neg_one_eq] at hw1
    have h1 := mul_pos d2 d3
    have h2 : (ε * w.2.2 0 - w.1) * (ε * w.2.2 0 + w.1) = ε ^ 2 * w.2.2 0 ^ 2 - w.1 ^ 2 := by ring
    rw [h2, hε] at h1; linarith
  have d5 := kPolar_axisPt_pos s d1
  rw [kPolar_axisPt] at d5 ⊢
  have d6 : (Real.cosh s * w.2.1 - Real.sinh s * w.2.2 1) ^ 2 =
      (w.2.1 ^ 2 - w.2.2 1 ^ 2) + (Real.sinh s * w.2.1 - Real.cosh s * w.2.2 1) ^ 2 := by
    linear_combination (w.2.1 ^ 2 - w.2.2 1 ^ 2) * Real.cosh_sq_sub_sinh_sq s
  have d7 : 1 < (Real.cosh s * w.2.1 - Real.sinh s * w.2.2 1) ^ 2 := by
    rw [d6]; linarith [sq_nonneg (Real.sinh s * w.2.1 - Real.cosh s * w.2.2 1)]
  exact (one_lt_sq_iff₀ d5.le).1 d7

/-- **`⟨c_i⟩` is the stabiliser of the axis `l₂` of `ρ c_i`**, and the other translates do not meet it. -/
theorem IsEnd.mem_zpowers_of_axis
    (hmap : ∀ γ, ∀ l ∈ Λ, ∃ r : ℝ, 0 < r ∧ ∃ n ∈ Λ, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = r • n)
    (hlift : ∀ γ, ∃ A B : SL(2, ℝ), pslMk A = D.hl γ ∧ pslMk B = D.hr γ ∧ ρ γ = adsLRHom (A, B))
    (E : D.IsEnd ρ Λ i g ζ ε m M) (E' : D.IsEnd ρ Λ k g' ζ' ε' m' M') {γ : Γ} {s s' : ℝ}
    (h : (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s')) =
      (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s)) : i = k ∧ γ ∈ Subgroup.zpowers (D.c i) := by
  by_contra h1
  have h2 := E.one_lt_axes hmap hlift E' h1 s s'
  rw [h, kPolar_kGroup, kPolar_self, kForm_axisPt] at h2
  exact lt_irrefl _ h2

/-- **The two rays of `l₁` are not empty.** In the frame of the axis, the point `(cosh s, ε sinh s · e₁)` of the dual
axis is positive on every vector of `Λ` off the axis when `e^{2s} < m`, and its opposite is when `M < e^{2s}`; both
are `0` on the two null vectors of the axis. -/
theorem IsEnd.rays (E : D.IsEnd ρ Λ i g ζ ε m M) (s : ℝ) {l : KAmb 2} (hl : l ∈ Λ) :
    ((∃ r : ℝ, 0 < r ∧ (l = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir 1) ∨
      l = r • (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (nullDir (-1)))) ∧
      kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (dualAxisPt (ε * s))) l = 0) ∨
    ((Real.exp (2 * s) < m → 0 < kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (dualAxisPt (ε * s))) l) ∧
      (M < Real.exp (2 * s) → 0 < kPolar (-1) (-(g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (dualAxisPt (ε * s))) l)) := by
  rcases E.dichotomy l hl with ⟨r, hr, h⟩ | h
  · left
    refine ⟨⟨r, hr, h⟩, ?_⟩
    rcases h with rfl | rfl <;> rw [kPolar_smul_right, kPolar_kGroup, kPolar_dualAxisPt] <;> simp [nullDir]
  · right
    set z := ((g⁻¹ : kGroup (-1) 2) : KAmb 2 ≃ₗ[ℝ] KAmb 2) l
    obtain ⟨-, h2, h3, h4, h5⟩ := h
    have e : kPolar (-1) ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (dualAxisPt (ε * s))) l =
        Real.exp (-s) / 2 * ((ε * z.2.2 0 + z.1) - Real.exp (2 * s) * (ε * z.2.2 0 - z.1)) := by
      have h6 : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [← Real.exp_add]; ring_nf
      have h7 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
      rw [kPolar_eq_inv, kPolar_dualAxisPt, h6]
      rcases E.ε_eq with h | h <;> rw [h]
      · rw [one_mul, Real.cosh_eq, Real.sinh_eq]
        linear_combination (Real.exp s / 2 * (z.2.2 0 - z.1)) * h7
      · rw [neg_one_mul, Real.cosh_neg, Real.sinh_neg, Real.cosh_eq, Real.sinh_eq]
        linear_combination (Real.exp s / 2 * (-z.2.2 0 - z.1)) * h7
    have h8 : 0 < Real.exp (-s) / 2 := by positivity
    constructor
    · intro h9
      rw [e]
      refine mul_pos h8 ?_
      have := mul_lt_mul_of_pos_right h9 h2; linarith
    · intro h9
      rw [kPolar_comm, kPolar_neg_right, kPolar_comm, e, ← mul_neg]
      refine mul_pos h8 ?_
      have := mul_lt_mul_of_pos_right h9 h2; linarith

/-! ### The theorem -/

variable (D) in
/-- **What the quadric receives from the two holonomies**: the hypotheses of `GX.DualDomainData`, what `Λ` is over, and
for each boundary loop the frame of its axis with the bounds. -/
structure QuadricData where
  /-- the representation -/
  ρ : Γ →* kGroup (-1) 2
  /-- the compact set -/
  Λ : Set (KAmb 2)
  /-- `ρ γ` is `x ↦ A x B⁻¹` for lifts `A`, `B` of `h_l γ`, `h_r γ`: the isometric action of l.3190–3194 -/
  lift : ∀ γ, ∃ A B : SL(2, ℝ), pslMk A = D.hl γ ∧ pslMk B = D.hr γ ∧ ρ γ = adsLRHom (A, B)
  isCompact : IsCompact Λ
  /-- `ρ γ` keeps the cone on `Λ`: this chooses the sign of `ρ γ` -/
  map_mem : ∀ γ, ∀ l ∈ Λ, ∃ r : ℝ, 0 < r ∧ ∃ n ∈ Λ, (ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l = r • n
  /-- finitely many `ρ γ` are bounded on `Λ` -/
  finite_bounded : ∀ C : ℝ, {γ | ∀ l ∈ Λ, ‖(ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) l‖ ≤ C}.Finite
  torsionFree : ∀ γ : Γ, IsOfFinOrder γ → γ = 1
  null : ∀ l ∈ Λ, kForm (-1) l = 0
  norm_eq_one : ∀ l ∈ Λ, ‖l‖ = 1
  /-- `Λ` is in the closed half-space of each of its elements: `K` is in `AdS_{3,+}` (l.3212) -/
  nonneg : ∀ l ∈ Λ, ∀ n ∈ Λ, 0 ≤ kPolar (-1) l n
  /-- every pair of attracting points is under `Λ` -/
  exists_mem : ∀ γ ξ η, D.Attr γ ξ η → ∃ r : ℝ, r ≠ 0 ∧ r • kNull ξ η ∈ Λ
  /-- `Λ` is over the closure of these pairs (l.3205–3206) -/
  eq_closure : Λ = closure {l ∈ Λ | ∃ γ ξ η, D.Attr γ ξ η ∧ l = kNull ξ η}
  /-- `Ω` is not empty -/
  exists_dual : ∃ x ∈ kModel (-1) 2, ∀ l ∈ Λ, 0 < kPolar (-1) x l
  /-- the frame of the axis of `ρ c_i` -/
  g : I → kGroup (-1) 2
  /-- the translation length -/
  ζ : I → ℝ
  /-- the side of the axis -/
  ε : I → ℝ
  /-- the lower bound -/
  m : I → ℝ
  /-- the upper bound -/
  M : I → ℝ
  isEnd : ∀ i, D.IsEnd ρ Λ i (g i) (ζ i) (ε i) (m i) (M i)

variable (D) in
/-- **BBS § 7.3, l.3182–3214, from two holonomies to the quadric**: a pair of holonomies with (H1)–(H4) gives a
representation `ρ : Γ → G₋₁` that lifts `(h_l, h_r)`, a compact set `Λ` of null vectors over the closure of the pairs of
attracting points, and the ends. No theorem on `Ω` is cited. -/
theorem nonempty_quadricData : Nonempty D.QuadricData := by
  obtain ⟨x, y, hb⟩ := D.exists_isBase
  have h : ∀ i, ∃ m M g ζ ε, D.IsEnd hb.rho (closure (D.nullSet x y)) i g ζ ε m M := fun i => by
    obtain ⟨c, P, Q, l, m, M, F⟩ := hb.exists_frame i
    exact ⟨m, M, F.isEnd hb⟩
  choose m M g ζ ε hE using h
  refine ⟨⟨hb.rho, closure (D.nullSet x y), fun γ => (hb.isLift_rho γ).1, isCompact_closure_nullSet,
    fun γ => (hb.isLift_rho γ).2, hb.finite_rho, fun γ => D.torsionFree, fun _ => null_of_mem_closure,
    fun _ => norm_of_mem_closure, fun _ hl _ => hb.nonneg hl, fun γ ξ η h => ?_, ?_, ?_, g, ζ, ε, m, M, hE⟩⟩
  · obtain ⟨r, hr, h1⟩ := hb.exists_pos h
    exact ⟨r, hr, subset_closure h1⟩
  · refine subset_antisymm (closure_mono fun l hl => ⟨subset_closure hl, ?_⟩)
      (closure_minimal (fun l hl => hl.1) isClosed_closure)
    obtain ⟨γ, ξ, η, h1, h2, -⟩ := hl
    exact ⟨γ, ξ, η, h1, h2⟩
  · set w := kNull (x 0) (y 0) + kNull (x 1) (y 1) + kNull (x 2) (y 2) with hw
    have pos : ∀ l ∈ closure (D.nullSet x y), 0 < kPolar (-1) w l := fun l hl => by
      have h1 : ∀ j, 0 ≤ kPolar (-1) (kNull (x j) (y j)) l := fun j => by
        obtain ⟨r, hr, h2⟩ := hb.exists_base_smul j
        have := hb.nonneg (subset_closure h2) hl
        rw [kPolar_smul_left] at this
        exact nonneg_of_mul_nonneg_right this hr
      obtain ⟨j, hj⟩ := hb.exists_kPolar_pos hl
      rw [hw, kPolar_add_left, kPolar_add_left]
      have a := h1 0; have b := h1 1; have c := h1 2
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hj <;> linarith
    have hF : 0 < kForm (-1) w := by
      rw [← kPolar_self, hw]
      simp only [kPolar_add_left, kPolar_add_right, kPolar_kNull, planeDet_self, zero_mul, zero_div]
      have a := hb.2 0 1 (by decide); have b := hb.2 0 2 (by decide); have c := hb.2 1 2 (by decide)
      have a' := hb.2 1 0 (by decide); have b' := hb.2 2 0 (by decide); have c' := hb.2 2 1 (by decide)
      rw [kPolar_kNull] at a b c a' b' c'
      linarith
    have hs := Real.sqrt_pos.2 hF
    refine ⟨(Real.sqrt (kForm (-1) w))⁻¹ • w, ?_, fun l hl => ?_⟩
    · change kForm (-1) _ = 1
      rw [← kPolar_self, kPolar_smul_left, kPolar_smul_right, kPolar_self, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hF.le, inv_mul_cancel₀ hF.ne']
    · rw [kPolar_smul_left]; exact mul_pos (inv_pos.2 hs) (pos l hl)

namespace QuadricData

variable (Q : D.QuadricData)

/-- **The data of `GX.DualDomainData`**: `Ω`, the free and properly discontinuous action and the Hausdorff
quotient `Ω / Γ` without singular point follow (`GX.DualDomainData.printed`). -/
def toDualDomainData : DualDomainData Γ where
  ρ := Q.ρ
  Λ := Q.Λ
  isCompact := Q.isCompact
  map_mem := Q.map_mem
  finite_bounded := Q.finite_bounded
  torsionFree := Q.torsionFree

/-- `Ω` is not empty, with or without boundary loops. -/
theorem nonempty_Omega : (Q.toDualDomainData.Omega : Set (kModel (-1) 2)).Nonempty := by
  obtain ⟨x, hx, h⟩ := Q.exists_dual
  exact ⟨⟨x, hx⟩, h⟩

/-- **The geodesic `l₂` of `c_i` is in `Ω`** (l.3261). -/
theorem axis_mem_Omega (i : I) (s : ℝ) : ∃ x ∈ Q.toDualDomainData.Omega,
    (x : KAmb 2) = (Q.g i : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s) :=
  ⟨⟨_, by change kForm (-1) _ = 1; rw [kForm_kGroup, kForm_axisPt]⟩, fun _ hl => (Q.isEnd i).axis_pos s hl, rfl⟩

/-- Two different axes of conjugates of the `c_i` have `B₋₁(a, a') > 1`. -/
theorem one_lt_axes {i k : I} {γ γ' : Γ} (h : ¬(i = k ∧ γ⁻¹ * γ' ∈ Subgroup.zpowers (D.c i))) (s s' : ℝ) :
    1 < kPolar (-1) ((Q.ρ γ : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((Q.g i : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s)))
      ((Q.ρ γ' : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((Q.g k : KAmb 2 ≃ₗ[ℝ] KAmb 2) (axisPt s'))) := by
  have := (Q.isEnd i).one_lt_axes Q.map_mem Q.lift (Q.isEnd k) h s s'
  rwa [map_mul, map_inv, kGroup_mul_apply, ← kPolar_eq_inv] at this

end QuadricData

end HolonomyPair

/-! ## 9. An instance: a pair of pants

`Γ` is the free group on two generators, `h_l = h_r` its representation by the two matrices below, `I = Bool`: two
of the three boundary loops of a pair of pants. All the hypotheses are proved. The matrices are in an order of the
quaternion algebra `(2, 3)` over `ℚ`, which has no zero divisor: that gives (H1) and (H2). -/

namespace Pants

/-- `diag(3 + 2√2, 3 − 2√2)`, of axis `0, ∞`, and `[[3 + 4√2, −6√2], [2√2, 3 − 4√2]]`, of axis `1, 3`. -/
def gen : Bool → SL(2, ℝ)
  | true => ⟨!![3 + 2 * √2, 0; 0, 3 - 2 * √2], by
      rw [Matrix.det_fin_two_of]; linear_combination (-4) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)⟩
  | false => ⟨!![3 + 4 * √2, -(6 * √2); 2 * √2, 3 - 4 * √2], by
      rw [Matrix.det_fin_two_of]; linear_combination (-4) * Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)⟩

/-- the free group in `SL(2, ℝ)` -/
def hom : FreeGroup Bool →* SL(2, ℝ) := FreeGroup.lift gen

/-- the two coordinates in which the generator `j` is diagonal -/
def U : Bool → (Fin 2 → ℝ) → ℝ
  | true, ξ => ξ 0
  | false, ξ => ξ 0 - ξ 1

/-- the second coordinate -/
def W : Bool → (Fin 2 → ℝ) → ℝ
  | true, ξ => ξ 1
  | false, ξ => 3 * ξ 1 - ξ 0

/-- positive on one side of the axis of the generator `j` -/
def sideQ : Bool → (Fin 2 → ℝ) → ℝ
  | true, ξ => ξ 0 * ξ 1
  | false, ξ => -((ξ 0 - ξ 1) * (3 * ξ 1 - ξ 0))

/-- the four intervals of the game of ping-pong -/
def Dom (x : Bool × Bool) (ξ : Fin 2 → ℝ) : Prop :=
  cond x.2 (25 * W x.1 ξ ^ 2 ≤ U x.1 ξ ^ 2) (25 * U x.1 ξ ^ 2 ≤ W x.1 ξ ^ 2)

/-- a letter -/
def letter (x : Bool × Bool) : SL(2, ℝ) := cond x.2 (gen x.1) (gen x.1)⁻¹

theorem sq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem gen_coord (j : Bool) (ξ : Fin 2 → ℝ) : U j (slVec (gen j) ξ) = (3 + 2 * √2) * U j ξ ∧
    W j (slVec (gen j) ξ) = (3 - 2 * √2) * W j ξ := by
  cases j
  · simp only [U, W, gen, slVec_zero_eq, slVec_one_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring
  · simp only [U, W, gen, slVec_zero_eq, slVec_one_eq, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor <;> ring

theorem gen_inv_coord (j : Bool) (ξ : Fin 2 → ℝ) : U j (slVec (gen j)⁻¹ ξ) = (3 - 2 * √2) * U j ξ ∧
    W j (slVec (gen j)⁻¹ ξ) = (3 + 2 * √2) * W j ξ := by
  obtain ⟨h1, h2⟩ := gen_coord j (slVec (gen j)⁻¹ ξ)
  rw [slVec_slVec_inv] at h1 h2
  constructor
  · rw [h1]; linear_combination (4 * U j (slVec (gen j)⁻¹ ξ)) * sq2
  · rw [h2]; linear_combination (4 * W j (slVec (gen j)⁻¹ ξ)) * sq2

theorem lam_bounds : 25 ≤ (3 + 2 * √2) ^ 2 ∧ 0 < 3 - 2 * √2 ∧ (3 + 2 * √2) * (3 - 2 * √2) = 1 := by
  have h1 := sq2
  have h2 : 1.4 < √2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h3 : √2 < 1.42 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  exact ⟨by nlinarith, by linarith, by linear_combination (-4) * h1⟩

/-- (F1) a letter takes the complement of the interval of its inverse in its own interval -/
theorem dom_letter {x : Bool × Bool} {ξ : Fin 2 → ℝ} (h : ¬ Dom (x.1, !x.2) ξ) : Dom x (slVec (letter x) ξ) := by
  obtain ⟨h1, h2, h3⟩ := lam_bounds
  set a := 3 + 2 * √2
  set b := 3 - 2 * √2
  have key : ∀ u v : ℝ, v ^ 2 < 25 * u ^ 2 → 25 * (b * v) ^ 2 ≤ (a * u) ^ 2 := fun u v h => by
    have h4 : 25 * b ^ 2 ≤ 1 := by
      have : (a * b) ^ 2 = 1 := by rw [h3]; norm_num
      nlinarith [sq_nonneg b]
    have e1 : 25 * (b * v) ^ 2 = 25 * b ^ 2 * v ^ 2 := by ring
    have e2 : (a * u) ^ 2 = a ^ 2 * u ^ 2 := by ring
    rw [e1, e2]
    calc 25 * b ^ 2 * v ^ 2 ≤ 1 * v ^ 2 := mul_le_mul_of_nonneg_right h4 (sq_nonneg v)
      _ ≤ 25 * u ^ 2 := by linarith
      _ ≤ a ^ 2 * u ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg u)
  obtain ⟨j, s⟩ := x
  cases s
  · simp only [Dom, letter, Bool.not_false, cond_true, cond_false, not_le] at h ⊢
    rw [(gen_inv_coord j ξ).1, (gen_inv_coord j ξ).2]; exact key _ _ h
  · simp only [Dom, letter, Bool.not_true, cond_true, cond_false, not_le] at h ⊢
    rw [(gen_coord j ξ).1, (gen_coord j ξ).2]; exact key _ _ h

theorem sq_add_sq_pos {ξ : Fin 2 → ℝ} (h : ξ ≠ 0) : 0 < ξ 0 ^ 2 + ξ 1 ^ 2 := by
  refine lt_of_le_of_ne (by positivity) fun h0 => h ?_
  have h1 : ξ 0 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  have h2 : ξ 1 = 0 := by nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1)]
  ext j; fin_cases j <;> assumption

/-- (F2) the intervals of one generator are disjoint from those of the other, on one side of its axis -/
theorem dom_other {x : Bool × Bool} {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : Dom x ξ) {k : Bool} (hk : x.1 ≠ k) :
    (∀ s, ¬ Dom (k, s) ξ) ∧ 0 < sideQ k ξ := by
  have h0 := sq_add_sq_pos hξ
  obtain ⟨j, s⟩ := x
  cases j <;> cases k <;> first | exact absurd rfl hk | skip
  · cases s <;> simp only [Dom, U, W, cond_true, cond_false, sideQ] at h ⊢
    · refine ⟨fun s => ?_, ?_⟩
      · cases s <;> simp only [cond_true, cond_false, not_le] <;>
          nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 - 0.5 * ξ 1), sq_nonneg (ξ 0 - 1.3 * ξ 1),
            sq_nonneg (ξ 1), sq_nonneg (ξ 0)]
      · nlinarith [sq_nonneg (ξ 0 - ξ 1), sq_nonneg (ξ 0 - 0.5 * ξ 1), sq_nonneg (ξ 0 - 1.3 * ξ 1),
            sq_nonneg (ξ 1), sq_nonneg (ξ 0)]
    · refine ⟨fun s => ?_, ?_⟩
      · cases s <;> simp only [cond_true, cond_false, not_le] <;>
          nlinarith [sq_nonneg (ξ 0 - 3 * ξ 1), sq_nonneg (ξ 0 - 3.5 * ξ 1), sq_nonneg (ξ 0 - 2.6 * ξ 1),
            sq_nonneg (ξ 1), sq_nonneg (ξ 0)]
      · nlinarith [sq_nonneg (ξ 0 - 3 * ξ 1), sq_nonneg (ξ 0 - 3.5 * ξ 1), sq_nonneg (ξ 0 - 2.6 * ξ 1),
            sq_nonneg (ξ 1), sq_nonneg (ξ 0)]
  · cases s <;> simp only [Dom, U, W, cond_true, cond_false, sideQ] at h ⊢
    · refine ⟨fun s => ?_, ?_⟩
      · cases s <;> simp only [cond_true, cond_false, not_le] <;>
          nlinarith [sq_nonneg (ξ 1 - 4.7 * ξ 0), sq_nonneg (ξ 1 - 3 * ξ 0), sq_nonneg (ξ 1 - 6 * ξ 0),
            sq_nonneg (ξ 0)]
      · nlinarith [sq_nonneg (ξ 1 - 4.7 * ξ 0), sq_nonneg (ξ 1 - 3 * ξ 0), sq_nonneg (ξ 1 - 6 * ξ 0),
            sq_nonneg (ξ 0)]
    · refine ⟨fun s => ?_, ?_⟩
      · cases s <;> simp only [cond_true, cond_false, not_le] <;>
          nlinarith [sq_nonneg (ξ 0 - 4.7 * ξ 1), sq_nonneg (ξ 0 - 3 * ξ 1), sq_nonneg (ξ 0 - 6 * ξ 1),
            sq_nonneg (ξ 1)]
      · nlinarith [sq_nonneg (ξ 0 - 4.7 * ξ 1), sq_nonneg (ξ 0 - 3 * ξ 1), sq_nonneg (ξ 0 - 6 * ξ 1),
            sq_nonneg (ξ 1)]

theorem sideQ_eq (k : Bool) (ξ : Fin 2 → ℝ) : sideQ k ξ = cond k 1 (-1) * (U k ξ * W k ξ) := by
  cases k <;> simp [sideQ, U, W]

/-- (F3) the side is kept by the generator -/
theorem sideQ_letter (x : Bool × Bool) (ξ : Fin 2 → ℝ) : sideQ x.1 (slVec (letter x) ξ) = sideQ x.1 ξ := by
  obtain ⟨-, -, h3⟩ := lam_bounds
  obtain ⟨j, s⟩ := x
  rw [sideQ_eq, sideQ_eq]
  cases s
  · simp only [letter, cond_false]; rw [(gen_inv_coord j ξ).1, (gen_inv_coord j ξ).2]
    linear_combination (cond j 1 (-1) * (U j ξ * W j ξ)) * h3
  · simp only [letter, cond_true]; rw [(gen_coord j ξ).1, (gen_coord j ξ).2]
    linear_combination (cond j 1 (-1) * (U j ξ * W j ξ)) * h3

/-- (F5) the two intervals of one generator are disjoint -/
theorem dom_disjoint {j s : Bool} {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : Dom (j, s) ξ) : ¬ Dom (j, !s) ξ := by
  intro h'
  have h0 := sq_add_sq_pos hξ
  have h1 : 25 * W j ξ ^ 2 ≤ U j ξ ^ 2 ∧ 25 * U j ξ ^ 2 ≤ W j ξ ^ 2 := by
    cases s <;> simp only [Dom, Bool.not_true, Bool.not_false, cond_true, cond_false] at h h'
    · exact ⟨h', h⟩
    · exact ⟨h, h'⟩
  have hU : U j ξ = 0 := by nlinarith [sq_nonneg (U j ξ), sq_nonneg (W j ξ)]
  have hW : W j ξ = 0 := by nlinarith [sq_nonneg (U j ξ), sq_nonneg (W j ξ)]
  cases j <;> simp only [U, W] at hU hW
  · have a : ξ 1 = 0 := by linarith
    have b : ξ 0 = 0 := by linarith
    rw [a, b] at h0; norm_num at h0
  · rw [hU, hW] at h0; norm_num at h0

/-- **Ping-pong.** A reduced word is a power of the generator `k`, or takes the two fixed points of `k` strictly on
one side of its axis. -/
theorem word (k : Bool) {ξ : Fin 2 → ℝ} (hξ : ξ ≠ 0) (h : U k ξ = 0 ∨ W k ξ = 0) (L : List (Bool × Bool))
    (hL : FreeGroup.IsReduced L) :
    ((∀ x ∈ L, x.1 = k) ∧ (U k (slVec (L.map letter).prod ξ) = 0 ∨ W k (slVec (L.map letter).prod ξ) = 0)) ∨
    (0 < sideQ k (slVec (L.map letter).prod ξ) ∧ ∀ x ∈ L.head?, Dom x (slVec (L.map letter).prod ξ)) := by
  induction L with
  | nil => left; simpa using h
  | cons x L ih =>
    have hw : slVec (List.map letter (x :: L)).prod ξ = slVec (letter x) (slVec (L.map letter).prod ξ) := by
      rw [List.map_cons, List.prod_cons, slVec_mul]
    have hw0 : slVec (L.map letter).prod ξ ≠ 0 := slVec_ne_zero _ hξ
    have hL' : FreeGroup.IsReduced L := by
      cases L with
      | nil => exact FreeGroup.IsReduced.nil
      | cons y L => exact (FreeGroup.isReduced_cons_cons.1 hL).2
    rw [hw]
    set w := slVec (L.map letter).prod ξ
    have hxw0 : slVec (letter x) w ≠ 0 := slVec_ne_zero _ hw0
    rcases ih hL' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · by_cases hx : x.1 = k
      · left
        refine ⟨fun y hy => ?_, ?_⟩
        · rcases List.mem_cons.1 hy with rfl | hy
          · exact hx
          · exact h1 y hy
        · have h3 := sideQ_letter x w
          rw [hx, sideQ_eq, sideQ_eq, show U k w * W k w = 0 by rcases h2 with h | h <;> simp [h], mul_zero] at h3
          rcases mul_eq_zero.1 h3 with h4 | h4
          · cases k <;> norm_num at h4
          · exact mul_eq_zero.1 h4
      · right
        obtain ⟨s, hs⟩ : ∃ s, Dom (k, s) w := by
          rcases h2 with h | h
          · exact ⟨false, by simp only [Dom, cond_false, h]; nlinarith [sq_nonneg (W k w)]⟩
          · exact ⟨true, by simp only [Dom, cond_true, h]; nlinarith [sq_nonneg (U k w)]⟩
        have h3 := dom_letter (x := x) ((dom_other hw0 hs (Ne.symm hx)).1 _)
        exact ⟨(dom_other hxw0 h3 hx).2, by simpa using h3⟩
    · right
      have hd : Dom x (slVec (letter x) w) := by
        refine dom_letter ?_
        cases L with
        | nil =>
          exfalso
          have h3 : w = ξ := by simp [w]
          rw [h3, sideQ_eq, show U k ξ * W k ξ = 0 by rcases h with h | h <;> simp [h], mul_zero] at h1
          exact lt_irrefl _ h1
        | cons y L =>
          have h3 : Dom y w := h2 y (by simp)
          have h4 := (FreeGroup.isReduced_cons_cons.1 hL).1
          by_cases h5 : x.1 = y.1
          · have h6 : y = (x.1, x.2) := Prod.ext h5.symm (h4 h5).symm
            rw [h6] at h3
            exact dom_disjoint hw0 h3
          · exact (dom_other hw0 h3 (Ne.symm h5)).1 _
      refine ⟨?_, by simpa using hd⟩
      by_cases hx : x.1 = k
      · subst hx; rw [sideQ_letter]; exact h1
      · exact (dom_other hxw0 hd hx).2

theorem hom_eq (γ : FreeGroup Bool) : hom γ = (γ.toWord.map letter).prod := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := γ)]
  rfl

theorem mem_zpowers_of_forall (k : Bool) (L : List (Bool × Bool)) (h : ∀ x ∈ L, x.1 = k) :
    FreeGroup.mk L ∈ Subgroup.zpowers (FreeGroup.of k) := by
  induction L with
  | nil => exact Subgroup.one_mem _
  | cons x L ih =>
    have h1 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h2 : x.1 = k := h x List.mem_cons_self
    have e : FreeGroup.mk (x :: L) = FreeGroup.mk [x] * FreeGroup.mk L := by rw [FreeGroup.mul_mk]; rfl
    rw [e]
    refine mul_mem ?_ h1
    obtain ⟨j, s⟩ := x
    simp only at h2
    subst h2
    cases s
    · have : FreeGroup.mk [(j, false)] = (FreeGroup.of j)⁻¹ := rfl
      rw [this]; exact inv_mem (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_zpowers _

theorem sideQ_hom {k : Bool} {γ : FreeGroup Bool} (hγ : γ ∉ Subgroup.zpowers (FreeGroup.of k)) {ξ : Fin 2 → ℝ}
    (hξ : ξ ≠ 0) (h : U k ξ = 0 ∨ W k ξ = 0) : 0 < sideQ k (slVec (hom γ) ξ) := by
  rw [hom_eq]
  refine ((word k hξ h γ.toWord FreeGroup.isReduced_toWord).resolve_left fun h1 => hγ ?_).1
  have := mem_zpowers_of_forall k _ h1.1
  rwa [FreeGroup.mk_toWord] at this

/-- the exponent of the generator `k` -/
def expo (k : Bool) : FreeGroup Bool →* Multiplicative ℤ :=
  FreeGroup.lift fun j => Multiplicative.ofAdd (if j = k then 1 else 0)

theorem expo_of (k j : Bool) : expo k (FreeGroup.of j) = Multiplicative.ofAdd (if j = k then 1 else 0) := by
  simp [expo]

theorem exists_not_mem_zpowers {γ : FreeGroup Bool} (h : γ ≠ 1) :
    ∃ k, γ ∉ Subgroup.zpowers (FreeGroup.of k) := by
  by_contra h1
  push Not at h1
  obtain ⟨n, hn⟩ := h1 true
  obtain ⟨m, hm⟩ := h1 false
  simp only at hn hm
  have h2 := congrArg (expo true) (hn.trans hm.symm)
  rw [map_zpow, map_zpow, expo_of, expo_of] at h2
  have h3 : n = 0 := by simpa [← ofAdd_zsmul] using h2
  exact h (by rw [← hn, h3, zpow_zero])

/-! ### The quaternions -/

/-- `2x² + 3y² = 6z²` has no other integer solution than `0`. -/
theorem descent (n : ℕ) : ∀ x y z : ℤ, z.natAbs ≤ n → 2 * x ^ 2 + 3 * y ^ 2 = 6 * z ^ 2 → z = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x y z hz h
    have p3 : Prime (3 : ℤ) := Int.prime_three
    obtain ⟨x', rfl⟩ : (3 : ℤ) ∣ x := by
      have : (3 : ℤ) ∣ 2 * x ^ 2 := ⟨2 * z ^ 2 - y ^ 2, by linarith⟩
      rcases p3.dvd_or_dvd this with h1 | h1
      · norm_num at h1
      · exact p3.dvd_of_dvd_pow h1
    have h2 : 6 * x' ^ 2 + y ^ 2 = 2 * z ^ 2 := by nlinarith
    have h3 : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z := by
      have h4 : (y ^ 2 - 2 * z ^ 2) % 3 = 0 := by omega
      have hy : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
      have hz' : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
      rcases hy with hy | hy | hy <;> rcases hz' with hz' | hz' | hz' <;>
        first
          | exact ⟨Int.dvd_of_emod_eq_zero hy, Int.dvd_of_emod_eq_zero hz'⟩
          | simp [Int.sub_emod, Int.mul_emod, pow_two, hy, hz'] at h4
    obtain ⟨⟨y', rfl⟩, ⟨z', rfl⟩⟩ := h3
    by_contra h0
    have h5 : z' ≠ 0 := fun h => h0 (by rw [h, mul_zero])
    refine h5 (ih z'.natAbs ?_ x' y' z' le_rfl (by nlinarith))
    have : (3 * z').natAbs = 3 * z'.natAbs := by rw [Int.natAbs_mul]; rfl
    have := Int.natAbs_pos.2 h5
    omega

/-- the matrix of a quaternion `x₀ + 2 x₁ i + 2 x₂ j + 2 x₃ ij`, `i² = 2`, `j² = 3` -/
def IsQuat (A : SL(2, ℝ)) (x : ℤ × ℤ × ℤ × ℤ) : Prop :=
  (A : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = x.1 + 2 * √2 * x.2.1 ∧
  (A : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 3 * (2 * x.2.2.1 + 2 * √2 * x.2.2.2) ∧
  (A : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 2 * x.2.2.1 - 2 * √2 * x.2.2.2 ∧
  (A : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = x.1 - 2 * √2 * x.2.1

theorem IsQuat.mul {A B : SL(2, ℝ)} {x y : ℤ × ℤ × ℤ × ℤ} (hA : IsQuat A x) (hB : IsQuat B y) :
    ∃ z, IsQuat (A * B) z := by
  obtain ⟨a, b, c, d⟩ := hA
  obtain ⟨a', b', c', d'⟩ := hB
  refine ⟨(x.1 * y.1 + 8 * x.2.1 * y.2.1 + 12 * x.2.2.1 * y.2.2.1 - 24 * x.2.2.2 * y.2.2.2,
    x.1 * y.2.1 + x.2.1 * y.1 + 6 * (x.2.2.2 * y.2.2.1 - x.2.2.1 * y.2.2.2),
    x.1 * y.2.2.1 + 4 * x.2.1 * y.2.2.2 + x.2.2.1 * y.1 - 4 * x.2.2.2 * y.2.1,
    x.1 * y.2.2.2 + 2 * x.2.1 * y.2.2.1 + x.2.2.2 * y.1 - 2 * x.2.2.1 * y.2.1), ?_⟩
  have h := sq2
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two] <;>
    simp only [a, b, c, d, a', b', c', d'] <;> push_cast
  · linear_combination (4 * (x.2.1 : ℝ) * y.2.1 - 12 * x.2.2.2 * y.2.2.2) * h
  · linear_combination (12 * (x.2.1 : ℝ) * y.2.2.2 - 12 * x.2.2.2 * y.2.1) * h
  · linear_combination (-4 * (x.2.2.2 : ℝ) * y.2.1 + 4 * x.2.1 * y.2.2.2) * h
  · linear_combination (-12 * (x.2.2.2 : ℝ) * y.2.2.2 + 4 * x.2.1 * y.2.1) * h

theorem IsQuat.inv {A : SL(2, ℝ)} {x : ℤ × ℤ × ℤ × ℤ} (hA : IsQuat A x) :
    IsQuat A⁻¹ (x.1, -x.2.1, -x.2.2.1, -x.2.2.2) := by
  obtain ⟨a, b, c, d⟩ := hA
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two] <;>
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      a, b, c, d] <;> push_cast <;> ring

theorem exists_isQuat (γ : FreeGroup Bool) : ∃ x, IsQuat (hom γ) x := by
  have hg : ∀ j, ∃ x, IsQuat (gen j) x := by
    intro j
    cases j
    · refine ⟨(3, 2, 0, -1), ?_, ?_, ?_, ?_⟩ <;>
        simp only [gen, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> push_cast <;> ring
    · refine ⟨(3, 1, 0, 0), ?_, ?_, ?_, ?_⟩ <;> simp [gen]
  induction γ using FreeGroup.induction_on with
  | C1 => exact ⟨(1, 0, 0, 0), by simp [IsQuat]⟩
  | of j => obtain ⟨x, hx⟩ := hg j; exact ⟨x, by simpa [hom] using hx⟩
  | inv_of j _ => obtain ⟨x, hx⟩ := hg j; exact ⟨_, by simpa [hom] using hx.inv⟩
  | mul a b ha hb =>
    obtain ⟨x, hx⟩ := ha
    obtain ⟨y, hy⟩ := hb
    rw [map_mul]; exact hx.mul hy

theorem IsQuat.norm {A : SL(2, ℝ)} {x : ℤ × ℤ × ℤ × ℤ} (h : IsQuat A x) :
    x.1 ^ 2 - 8 * x.2.1 ^ 2 - 12 * x.2.2.1 ^ 2 + 24 * x.2.2.2 ^ 2 = 1 := by
  obtain ⟨a, b, c, d⟩ := h
  have h1 := sl_det_entries A
  rw [a, b, c, d] at h1
  have h2 : ((x.1 ^ 2 - 8 * x.2.1 ^ 2 - 12 * x.2.2.1 ^ 2 + 24 * x.2.2.2 ^ 2 : ℤ) : ℝ) = 1 := by
    push_cast
    linear_combination h1 + (4 * (x.2.1 : ℝ) ^ 2 - 12 * (x.2.2.2 : ℝ) ^ 2) * sq2
  exact_mod_cast h2

/-- (H2) -/
theorem four_lt {γ : FreeGroup Bool} (h : γ ≠ 1) :
    4 < Matrix.trace (hom γ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 := by
  obtain ⟨x, hx⟩ := exists_isQuat γ
  have hn := hx.norm
  have ht : Matrix.trace (hom γ : Matrix (Fin 2) (Fin 2) ℝ) ^ 2 = ((4 * x.1 ^ 2 : ℤ) : ℝ) := by
    rw [Matrix.trace_fin_two, hx.1, hx.2.2.2]; push_cast; ring
  rw [ht]
  suffices h1 : 1 < x.1 ^ 2 by
    have : 4 < 4 * x.1 ^ 2 := by omega
    exact_mod_cast this
  by_contra h1
  -- then the matrix is `±1`
  have h2 : x.1 ^ 2 = 1 := by
    have := sq_nonneg x.1
    omega
  have h3 : 2 * x.2.1 ^ 2 + 3 * x.2.2.1 ^ 2 = 6 * x.2.2.2 ^ 2 := by linarith
  have h4 := descent _ _ _ _ le_rfl h3
  rw [h4] at h3
  have h5 : x.2.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1]
  have h6 : x.2.2.1 = 0 := by nlinarith [sq_nonneg x.2.1, sq_nonneg x.2.2.1]
  obtain ⟨a, b, c, d⟩ := hx
  rw [h5] at a d
  rw [h6, h4] at b c
  obtain ⟨k, hk⟩ := exists_not_mem_zpowers h
  obtain ⟨ξ, hξ, hU⟩ : ∃ ξ : Fin 2 → ℝ, ξ ≠ 0 ∧ U k ξ = 0 := by
    refine ⟨cond k ![0, 1] ![1, 1], ?_, ?_⟩ <;> cases k <;> simp [U]
  have h7 := sideQ_hom hk hξ (Or.inl hU)
  have h8 : slVec (hom γ) ξ = (x.1 : ℝ) • ξ := by
    ext j; fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, a, b, c, d]
  have h9 : ∀ r : ℝ, sideQ k (r • ξ) = r ^ 2 * sideQ k ξ := fun r => by
    cases k <;> simp only [sideQ, Pi.smul_apply, smul_eq_mul] <;> ring
  rw [h8, h9, sideQ_eq, hU] at h7
  simp at h7

theorem hyp {γ : FreeGroup Bool} (h : γ ≠ 1) : PSL2.IsHyperbolic (pslMk (hom γ)) := four_lt h

/-- (H4), the side: the attracting points off `⟨c_k⟩` are strictly on one side of the axis of the generator `k`. -/
theorem sideQ_attr {k : Bool} {γ : FreeGroup Bool} (hγ : γ ∉ Subgroup.zpowers (FreeGroup.of k)) {ξ : Fin 2 → ℝ}
    (h : IsAttractingVec (pslMk (hom γ)) ξ) : 0 < sideQ k ξ := by
  have h1 : γ ≠ 1 := fun h => hγ (h ▸ Subgroup.one_mem _)
  obtain ⟨η, hη⟩ := exists_isAttracting (isHyperbolic_inv (hyp h1))
  obtain ⟨A, l, hA, hl, e1, e2⟩ := h.exists_lift hη
  have hs := h.planeDet_ne_zero hη
  have hsm : ∀ (r : ℝ) (z : Fin 2 → ℝ), sideQ k (r • z) = r ^ 2 * sideQ k z := fun r z => by
    cases k <;> simp only [sideQ, Pi.smul_apply, smul_eq_mul] <;> ring
  have hl0 : 0 < l := by linarith
  -- a fixed point of the generator
  obtain ⟨p, hp, hU⟩ : ∃ p : Fin 2 → ℝ, p ≠ 0 ∧ U k p = 0 := by
    refine ⟨cond k ![0, 1] ![1, 1], ?_, ?_⟩ <;> cases k <;> simp [U]
  have hp0 : sideQ k p = 0 := by rw [sideQ_eq, hU]; simp
  -- the action of `±A`
  have hact : ∀ (n : ℕ) z, sideQ k (slVec (hom (γ ^ n)) z) = sideQ k (slVec (A ^ n) z) := by
    intro n z
    have : pslMk (hom (γ ^ n)) = pslMk (A ^ n) := by
      rw [map_pow]; change pslMk (hom γ) ^ n = pslMk A ^ n; rw [hA]
    rcases eq_or_eq_neg_of_pslMk_eq this with h | h
    · rw [h]
    · rw [h, slVec_neg, ← neg_one_smul ℝ (slVec _ _), hsm]; ring
  -- a fixed point of the generator is not one of `γ`
  have hfix : ∀ r : ℝ, slVec A p = r • p → False := fun r hr => by
    have h2 := sideQ_hom hγ hp (Or.inl hU)
    have h3 := hact 1 p
    rw [pow_one, pow_one, hr, hsm, hp0, mul_zero] at h3
    linarith
  set s := planeDet ξ η
  set α := s⁻¹ * planeDet p η with hα
  set β := s⁻¹ * planeDet ξ p with hβ
  have hpe : p = α • ξ + β • η := by
    have h2 := planeDet_smul_eq ξ η p
    rw [hα, hβ, mul_smul, mul_smul, ← smul_add, ← h2, smul_smul, inv_mul_cancel₀ hs, one_smul]
  have hα0 : α ≠ 0 := fun h0 => hfix l⁻¹ (by rw [hpe, h0, zero_smul, zero_add, slVec_smul, e2, smul_comm])
  have hβ0 : β ≠ 0 := fun h0 => hfix l (by rw [hpe, h0, zero_smul, add_zero, slVec_smul, e1, smul_comm])
  have hAn : ∀ n : ℕ, slVec (A ^ n) p = l ^ n • (α • ξ + (β * (l⁻¹ ^ n) ^ 2) • η) := fun n => by
    have h4 : l ^ n * l⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hl0.ne', one_pow]
    conv_lhs => rw [hpe]
    rw [HolonomyPair.slVec_add, slVec_smul, slVec_smul, slVec_npow e1, slVec_npow e2, smul_add, smul_smul, smul_smul, smul_smul,
      smul_smul, mul_comm α]
    congr 2
    linear_combination (-(β * l⁻¹ ^ n)) * h4
  -- the powers of `γ` are off `⟨c⟩`
  have hpow : ∀ n : ℕ, 0 < n → γ ^ n ∉ Subgroup.zpowers (FreeGroup.of k) := by
    rintro n hn ⟨m, hm⟩
    simp only at hm
    have h5 : ∃ r : ℝ, slVec (hom (γ ^ n)) p = r • p := by
      have h6 : slVec (gen k) p = (3 - 2 * √2) • p := by
        have h7 := gen_coord k p
        cases k <;> simp only [U, W] at hU h7 <;> ext j <;> fin_cases j <;>
          simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
        · linear_combination (3 / 2) * h7.1 + (1 / 2) * h7.2 + 6 * √2 * hU
        · linear_combination (1 / 2) * h7.1 + (1 / 2) * h7.2 + 2 * √2 * hU
        · linear_combination h7.1 + 4 * √2 * hU
        · exact h7.2
      refine ⟨(3 - 2 * √2) ^ m, ?_⟩
      rw [← hm, map_zpow]
      have : hom (FreeGroup.of k) = gen k := by simp [hom]
      rw [this]
      exact slVec_zpow lam_bounds.2.1.ne' h6 m
    obtain ⟨r, hr⟩ := h5
    have h8 : planeDet p (slVec (A ^ n) p) = 0 := by
      have : pslMk (hom (γ ^ n)) = pslMk (A ^ n) := by
        rw [map_pow]; change pslMk (hom γ) ^ n = pslMk A ^ n; rw [hA]
      rcases eq_or_eq_neg_of_pslMk_eq this with h | h
      · rw [h, hr, planeDet_smul_right, planeDet_self, mul_zero]
      · rw [h, slVec_neg, hr, ← neg_smul, planeDet_smul_right, planeDet_self, mul_zero]
    have h9 : planeDet p (slVec (A ^ n) p) = l ^ n * (α * β * s * ((l⁻¹ ^ n) ^ 2 - 1)) := by
      rw [hAn, planeDet_smul_right]
      congr 1
      conv_lhs => rw [hpe]
      simp only [s, planeDet, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [h8] at h9
    have h10 : (l⁻¹ ^ n) ^ 2 < 1 := by
      have : l⁻¹ < 1 := inv_lt_one_of_one_lt₀ hl
      have h11 : l⁻¹ ^ n < 1 := pow_lt_one₀ (by positivity) this hn.ne'
      have h12 : 0 < l⁻¹ ^ n := by positivity
      nlinarith
    exact mul_ne_zero (pow_ne_zero _ hl0.ne') (mul_ne_zero (mul_ne_zero (mul_ne_zero hα0 hβ0) hs) (by linarith))
      h9.symm
  -- the limit
  have hcont : Continuous (sideQ k) := by
    cases k
    · change Continuous fun ξ : Fin 2 → ℝ => -((ξ 0 - ξ 1) * (3 * ξ 1 - ξ 0)); fun_prop
    · change Continuous fun ξ : Fin 2 → ℝ => ξ 0 * ξ 1; fun_prop
  have hlim : Tendsto (fun n : ℕ => sideQ k (α • ξ + (β * (l⁻¹ ^ n) ^ 2) • η)) atTop (𝓝 (sideQ k (α • ξ))) := by
    refine (hcont.tendsto _).comp ?_
    have h11 : Tendsto (fun n : ℕ => l⁻¹ ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hl)
    have h12 := ((((h11.pow 2).const_mul β).smul_const η).const_add (α • ξ))
    simpa using h12
  have h13 : 0 ≤ sideQ k (α • ξ) := by
    refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun n hn => ?_⟩)
    have h14 := sideQ_hom (hpow n hn) hp (Or.inl hU)
    rw [hact, hAn, hsm] at h14
    exact (pos_of_mul_pos_right h14 (by positivity)).le
  rw [hsm] at h13
  have h15 : 0 ≤ sideQ k ξ := nonneg_of_mul_nonneg_right h13 (by positivity)
  refine lt_of_le_of_ne h15 fun h16 => ?_
  -- `ξ` is not a fixed point of the generator
  have h20 := h16.symm
  rw [sideQ_eq] at h16
  have h17 : U k ξ = 0 ∨ W k ξ = 0 := by
    rcases mul_eq_zero.1 h16.symm with h | h
    · cases k <;> norm_num at h
    · exact mul_eq_zero.1 h
  have h18 := sideQ_hom hγ h.1 h17
  have h19 := hact 1 ξ
  rw [pow_one, pow_one, e1, hsm, h20, mul_zero] at h19
  linarith

/-- the two fixed points of the generator `k` -/
def fix (k : Bool) (s : Bool) : Fin 2 → ℝ := cond k (cond s ![1, 0] ![0, 1]) (cond s ![3, 1] ![1, 1])

theorem fix_attr (k : Bool) : IsAttractingVec (pslMk (gen k)) (fix k true) ∧
    IsAttractingVec (pslMk (gen k))⁻¹ (fix k false) := by
  obtain ⟨h1, h2, h3⟩ := lam_bounds
  have h4 : 1 < 3 + 2 * √2 := by have := Real.sqrt_nonneg 2; linarith
  have h5 : slVec (gen k) (fix k true) = (3 + 2 * √2) • fix k true := by
    ext j; cases k <;> fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, gen, fix] <;> ring
  have h6 : slVec (gen k) (fix k false) = (3 - 2 * √2) • fix k false := by
    ext j; cases k <;> fin_cases j <;> simp [slVec_zero_eq, slVec_one_eq, gen, fix] <;> ring
  refine ⟨⟨by cases k <;> simp [fix], gen k, _, rfl, h4, h5⟩, by cases k <;> simp [fix], (gen k)⁻¹, _, rfl, h4, ?_⟩
  have h7 := slVec_inv_slVec (gen k) (fix k false)
  rw [h6, slVec_smul] at h7
  calc _ = ((3 + 2 * √2) * (3 - 2 * √2)) • slVec (gen k)⁻¹ (fix k false) := by rw [h3, one_smul]
    _ = _ := by rw [mul_smul, h7]

/-- the representation in `PSL(2, ℝ)` -/
def pslHom : FreeGroup Bool →* PSL(2, ℝ) :=
  (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp hom

theorem pslHom_apply (γ : FreeGroup Bool) : pslHom γ = pslMk (hom γ) := rfl

theorem cyclicDet_smul (r s t : ℝ) (a b c : Fin 2 → ℝ) :
    cyclicDet (r • a) (s • b) (t • c) = (r * s * t) ^ 2 * cyclicDet a b c := by
  simp only [cyclicDet, planeDet_smul_left, planeDet_smul_right]; ring

/-- (H1) -/
theorem finite_bounded (C : ℝ) : {γ | ∃ A B : SL(2, ℝ), pslMk A = pslHom γ ∧ pslMk B = pslHom γ ∧
    (∀ m n, |(A : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C) ∧
    ∀ m n, |(B : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C}.Finite := by
  choose q hq using exists_isQuat
  have hinj : Function.Injective q := by
    intro γ δ h
    have h1 : hom γ = hom δ := by
      have a := hq γ; have b := hq δ
      rw [h] at a
      ext i j; fin_cases i <;> fin_cases j
      · exact a.1.trans b.1.symm
      · exact a.2.1.trans b.2.1.symm
      · exact a.2.2.1.trans b.2.2.1.symm
      · exact a.2.2.2.trans b.2.2.2.symm
    by_contra h2
    have h3 : γ * δ⁻¹ ≠ 1 := fun h => h2 (mul_inv_eq_one.1 h)
    have h4 := four_lt h3
    rw [map_mul, map_inv, h1, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one] at h4
    norm_num at h4
  set N : ℤ := ⌈C⌉ with hN
  have hfin : (Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N ×ˢ Icc (-N) N : Set (ℤ × ℤ × ℤ × ℤ)).Finite :=
    (finite_Icc _ _).prod ((finite_Icc _ _).prod ((finite_Icc _ _).prod (finite_Icc _ _)))
  refine (hfin.preimage hinj.injOn).subset ?_
  rintro γ ⟨A, -, hA, -, hC, -⟩
  have hC' : ∀ m n, |(hom γ : Matrix (Fin 2) (Fin 2) ℝ) m n| ≤ C := fun m n => by
    rcases eq_or_eq_neg_of_pslMk_eq hA with h | h
    · rw [h]; exact hC m n
    · rw [h, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, abs_neg]; exact hC m n
  obtain ⟨a, b, c, d⟩ := hq γ
  have a1 := hC' 0 0; have b1 := hC' 0 1; have c1 := hC' 1 0; have d1 := hC' 1 1
  rw [a] at a1; rw [b] at b1; rw [c] at c1; rw [d] at d1
  have h1 : (1 : ℝ) ≤ √2 := by rw [Real.one_le_sqrt]; norm_num
  have h0 : 0 ≤ C := (abs_nonneg _).trans a1
  have hCN : C ≤ N := Int.le_ceil C
  rw [abs_le] at a1 b1 c1 d1
  have big : ∀ z : ℤ, |2 * √2 * (z : ℝ)| ≤ C → z ∈ Icc (-N) N := fun z hz => by
    have h2 : |(z : ℝ)| ≤ C := by
      rw [abs_mul, abs_of_pos (by positivity)] at hz
      nlinarith [abs_nonneg (z : ℝ)]
    have h3 : |(z : ℝ)| ≤ N := h2.trans hCN
    rw [abs_le] at h3
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  have small : ∀ z : ℤ, |(z : ℝ)| ≤ C → z ∈ Icc (-N) N := fun z hz => by
    have h3 : |(z : ℝ)| ≤ N := hz.trans hCN
    rw [abs_le] at h3
    exact ⟨by exact_mod_cast h3.1, by exact_mod_cast h3.2⟩
  refine ⟨small _ ?_, big _ ?_, small _ ?_, big _ ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- **The holonomy of a pair of pants, twice**, with two of its three boundary loops: it has all of (H1)–(H4). -/
def pantsPair : HolonomyPair (FreeGroup Bool) Bool where
  hl := pslHom
  hr := pslHom
  finite_bounded := finite_bounded
  hyperbolic_left γ h := hyp h
  hyperbolic_right γ h := hyp h
  exists_three := by
    have h : ∀ k, pslHom (FreeGroup.of k) = pslMk (gen k) := fun k => by
      rw [pslHom_apply, hom, FreeGroup.lift_apply_of]
    refine ⟨FreeGroup.of true, (FreeGroup.of true)⁻¹, FreeGroup.of false, _, _, _, by rw [h]; exact (fix_attr true).1,
      by rw [map_inv, h]; exact (fix_attr true).2, by rw [h]; exact (fix_attr false).1, ?_⟩
    simp [cyclicDet, planeDet, fix]
  cyclic := by
    intro γ₁ γ₂ γ₃ ξ₁ ξ₂ ξ₃ η₁ η₂ η₃ h₁ h₂ h₃ k₁ k₂ k₃
    obtain ⟨r, hr, rfl⟩ := h₁.exists_smul k₁
    obtain ⟨s, hs, rfl⟩ := h₂.exists_smul k₂
    obtain ⟨t, ht, rfl⟩ := h₃.exists_smul k₃
    rw [cyclicDet_smul, mul_pos_iff_of_pos_left (by positivity)]
  c := FreeGroup.of
  c_ne_one := FreeGroup.of_ne_one
  side := by
    intro k p q hp hq γ γ' ξ ξ' hγ hγ' h h'
    have hk : pslHom (FreeGroup.of k) = pslMk (gen k) := by rw [pslHom_apply, hom, FreeGroup.lift_apply_of]
    rw [hk] at hp hq
    obtain ⟨r, hr, rfl⟩ := (fix_attr k).1.exists_smul hp
    obtain ⟨s, hs, rfl⟩ := (fix_attr k).2.exists_smul hq
    have e : ∀ z : Fin 2 → ℝ, cyclicDet (r • fix k true) z (s • fix k false) =
        (r * s) ^ 2 * (cond k (-1) 2 * sideQ k z) := fun z => by
      cases k <;> simp [cyclicDet, planeDet, fix, sideQ] <;> ring
    have a := sideQ_attr hγ h
    have b := sideQ_attr hγ' h'
    rw [e, e]
    have e2 : (r * s) ^ 2 * (cond k (-1) 2 * sideQ k ξ) * ((r * s) ^ 2 * (cond k (-1) 2 * sideQ k ξ')) =
        ((r * s) ^ 2 * cond k (-1) 2) ^ 2 * (sideQ k ξ * sideQ k ξ') := by ring
    rw [e2]
    have : (cond k (-1) 2 : ℝ) ≠ 0 := by cases k <;> norm_num
    positivity
  eq_of_conj := by
    intro i k g h
    by_contra hik
    have h1 : ∀ x : FreeGroup Bool, expo i (g * x * g⁻¹) = expo i x := fun x => by
      rw [map_mul, map_mul, map_inv, mul_comm (expo i g), mul_inv_cancel_right]
    have h2 := h1 (FreeGroup.of i)
    rcases h with h | h <;> rw [h] at h2 <;>
      · have h3 := congrArg Multiplicative.toAdd h2
        simp [expo_of, Ne.symm hik] at h3
  length_eq _ := rfl

/-- **All the conclusions hold for the pair of pants.** -/
theorem nonempty_quadricData_pantsPair : Nonempty pantsPair.QuadricData := pantsPair.nonempty_quadricData

end Pants
end GX
