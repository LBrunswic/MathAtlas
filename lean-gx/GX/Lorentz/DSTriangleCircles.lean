import GX.Lorentz.DSTriangle
import GX.BBS.HSBTZSphere
import GX.BBS.HolonomyBridge

/-!
# BBS § 7, the three vertex links of the white hole–black hole double: at each vertex of a de Sitter triangle with time-like sides, the `(Γ_{v_i}, ℓ(v_i))`-circle of the doubled wedge, BTZ-like or a tachyon; for the kite, a black hole at `p`, a white hole at `q′` and a tachyon at `q`, library-negative and positive of record

Target `T-bbs-wbh-circles` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N52 §§ 1–2; DEC-213, DEC-214, DEC-232, DEC-250 (b)). **No label is
marked here.** Step (c1) of five toward the second sentence of
`bbsrem:easy_construct_singular_hyperbolic` (`colI_v1.tex` l.2233–2253) and case (4) of
`bbsthm:thierry`; the types are those of l.855–915. **0 `sorry`**, standard axioms only.

> The resulting spacetime is as required an interaction between a BTZ black hole corresponding to
> $\bar{p}$ with a white hole corresponding to $\bar{q}'$ - it contains also a tachyon of positive
> mass corresponding to $\bar{q}$. (`colI_v1.tex` l.2250–2251)

> In other words, the singularity is positive if and only if for every $x$ in $I^+$ we have
> $gx \geq x$. (l.915)

## Main declarations

* **(1) The vertex geometry** (`GX.DSTriangle`, any de Sitter triangle with time-like sides).
  `GX.DSTriangle.vtxDir t i` is the direction at `v_i` of the side `i + 2` (toward `v_{i+1}`),
  `GX.DSTriangle.vtxDir' t i` that of the side `i + 1` (toward `v_{i+2}`); both are time-like
  (`…vtxDir_timelike`), projecting to positive multiples of `v_j − ⟨v_i, v_j⟩ v_i`
  (`GX.DSTriangle.vtxTan`, `…vtx_dsProj_dirOf`). The vertex holonomy maps the first to its mirror
  `g_i [v_{i+1}] = [σ_{i+1} v_{i+1}]` (`…gP_smul_vtxDir`), which it moves (`…gP_smul_vtxDir_ne`);
  `⟨n_{i+1}, ·⟩` is `> 0` on `[v_{i+1}]` and `< 0` on its image (`…minkB_n_dsProj_vtxDir`,
  `…minkB_n_dsProj_gP_smul_vtxDir`), and `[v_{i+2}]` is the only direction of its time cone on
  which it vanishes (`…eq_vtxDir'_of`). The two sides lie in one time cone or in opposite ones
  (`…vtx_cone_cases`).
* **(2) One time cone: a BTZ-like link.** `GX.DSTriangle.exists_vertexCircle_sameCone`: the
  quotient of the component through `D s₀` of `{x | x < f x}`
  (`GX.exists_gammaLinkCircle_quotient_of_lt_apply`), `f` the lift with a fixed point of `g_i` or
  of `g_i⁻¹`, with lifted developing pair `(D, f)`; one period `[s₀, s₀ + 1]` develops the doubled
  wedge: it runs between `[v_{i+1}]` and `g_i [v_{i+1}]`, stays in the time cone `K` of the two
  sides, and crosses the side `i + 1`. Type `.btzFuture` (`K` past) or `.btzPast` (`K` future),
  `IsPositive` and `IsPositiveGlue` (`GX.GammaLinkCircle.btz_isPositive`, `…btz_isPositiveGlue`).
* **(3) Opposite cones: a tachyon.** `GX.DSTriangle.exists_vertexCircle_oppCone`: the doubled
  wedge is the complement of the short wedge `[a, b]` of `K` between `[v_{i+1}]` and its image, so
  the circle is the wedge link `GX.GammaLinkCircle.IsWedgeLink θ a b ρ` (`ρ = g_i^{±1}`), the
  quotient of `ℝ` by `f = δ² g′` (`f b = a + 2`, `g′` hyperbolic with a fixed point, `g′ b = a`),
  one period `[s₀, s₀ + 1]` developing `[b, a + 2]` and crossing the side `i + 1`; of type
  `.spacelike false 2`, **`IsSpacelikeNegative`, `IsPositiveGlue`, not `IsSpacelikePositive`, not
  `IsPositive`** (`GX.GammaLinkCircle.IsWedgeLink.spacelike`,
  `GX.GammaLinkCircle.IsSpacelikeNegative.isPositiveGlue`).
* **(4) Every vertex.** `GX.DSTriangle.exists_vertexCircle`: at every vertex, a circle with
  holonomy `g_i^{±1}` crossing the side `i + 1`, positive of record, BTZ-like or a
  library-negative tachyon of degree `2`.
* **(5) The kite** (`GX.dsKite`, N52 § 1). `GX.dsKite_vtx_cones`: at `p` both sides past, at `q′`
  both future, at `q` one past and one future (`GX.dsKite_vtxTan_fst`). Hence
  **`GX.dsKite_linkCircle_p`**: `.btzFuture` (the black hole), **`GX.dsKite_linkCircle_q'`**:
  `.btzPast` (the white hole), both positive in both readings; **`GX.dsKite_linkCircle_q`**: the
  tachyon, `.spacelike false 2`, lifted holonomy `δ² g′`, `g′` hyperbolic with a fixed point,
  library-negative and positive of record, as N52 § 2 predicted. The printed « tachyon of positive
  mass » (l.2251) holds in the paper's convention (`IsPositiveGlue`, DEC-250 (b)); it is not
  `IsPositive` in the library's.

## Hypothesis checklist

| the paper / the target | here |
|---|---|
| « a BTZ black hole corresponding to $\bar{p}$ » (l.2250) | ✓ `.btzFuture` at `v₀ = p` (`dsKite_linkCircle_p`), l.875–876 |
| « a white hole corresponding to $\bar{q}'$ » (l.2251) | ✓ `.btzPast` at `v₂ = q′` (`dsKite_linkCircle_q'`), l.873–874 |
| « a tachyon of positive mass corresponding to $\bar{q}$ » (l.2251) | ✓ space-like of degree `2` at `v₁ = q`, positive of record (`IsPositiveGlue`); ⚠ « positive mass » read as positivity of l.906–915 (as `GX.BBS.HSCheminsing` SCOPE (b)) |
| the link is the doubled wedge glued by the vertex holonomy (N52 § 1) | ✓ ends `[v_{i+1}]`, `g_i [v_{i+1}]`, the side `i + 1` crossed, holonomy `g_i^{±1}`; ⚠ the developed set of a period is not identified with `W ∪ σ_{i+1} W` as a set (SCOPE (a)) |

## SCOPE (disclosed)

* **(a) The doubled wedge.** A period of each circle is shown to run between `[v_{i+1}]` and
  `g_i [v_{i+1}] = [σ_{i+1} v_{i+1}]`, to cross `[v_{i+2}]` (the side `i + 1`), and either to stay in
  the time cone of the two sides (BTZ-like case) or to be the complement of the short wedge of that
  cone between its ends (tachyon case). The developed arc is not compared, as a set, with the
  union `W ∪ σ_{i+1} W` of the wedge `W = {⟨n_{i+1}, ·⟩ ≥ 0, ⟨n_{i+2}, ·⟩ ≥ 0}` and its mirror; no
  isomorphism of the circle with the link of the double `Sph2` at the vertex is built (that is
  T-bbs-wbh-apex, after T-bbs-wbh-double).
* **(b) The lift.** The lifted holonomy is `g_i` or `g_i⁻¹` (`ρ`), whichever makes the chosen start
  `x₀` satisfy `x₀ < f x₀` (the circle's orientation is the increasing one of `ℝP̃¹`); both
  alternatives are kept in the statements, with the matching order of the ends.
* **(c) No polar map, no apex link** (T-bbs-wbh-apex), no singular HS-structure (T-bbs-wbh-double).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's
pin, through the strict imports `GX.Lorentz.DSTriangle`, `GX.BBS.HSBTZSphere`,
`GX.BBS.HolonomyBridge` (DEC-33).
-/

noncomputable section

open Set Real

namespace GX

local notation "𝕄" => Causal.Minkowski 2

local notation "𝐁" => Causal.Flat.minkB

/-! ## 1. The vertex geometry of a de Sitter triangle -/

namespace DSCircles

theorem fin_ne_add_one (i : Fin 3) : i ≠ i + 1 := by fin_cases i <;> decide

theorem fin_ne_add_two (i : Fin 3) : i ≠ i + 2 := by fin_cases i <;> decide

theorem fin_add_one_ne_add_two (i : Fin 3) : i + 1 ≠ i + 2 := by fin_cases i <;> decide

end DSCircles

open DSCircles

namespace DSTriangle

variable (t : DSTriangle)

/-- **The tangent vector at `v_i` toward `v_j`**: `v_j − ⟨v_i, v_j⟩ v_i ∈ v_i^⊥`. -/
def vtxTan (i j : Fin 3) : 𝕄 := t.v j - 𝐁 (t.v i) (t.v j) • t.v i

/-- **The direction at the vertex `v_i` of the side `i + 2`**, toward `v_{i+1}`. -/
def vtxDir (i : Fin 3) : Link (t.vRay i) := dirOf (t.vRay i) (t.v (i + 1))

/-- **The direction at the vertex `v_i` of the side `i + 1`**, toward `v_{i+2}`. -/
def vtxDir' (i : Fin 3) : Link (t.vRay i) := dirOf (t.vRay i) (t.v (i + 2))

theorem vtx_minkB_v_self (i : Fin 3) : 𝐁 (t.v i) (t.v i) = 1 := by
  rw [← Causal.Flat.minkQ_eq_minkB, t.v_unit]

theorem minkB_v_vtxTan (i j : Fin 3) : 𝐁 (t.v i) (t.vtxTan i j) = 0 := by
  rw [vtxTan, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, t.vtx_minkB_v_self]; ring

/-- `Q(v_j − ⟨v_i, v_j⟩ v_i) = 1 − ⟨v_i, v_j⟩² < 0`: the side is time-like at `v_i`. -/
theorem minkQ_vtxTan {i j : Fin 3} (h : i ≠ j) : Causal.Flat.minkQ (t.vtxTan i j) < 0 := by
  have hb := t.timelike i j h
  have hc : 𝐁 (t.v j) (t.v i) = 𝐁 (t.v i) (t.v j) := Causal.Flat.minkB_comm _ _
  rw [Causal.Flat.minkQ_eq_minkB, vtxTan, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right,
    Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, t.vtx_minkB_v_self, t.vtx_minkB_v_self, hc]
  nlinarith

theorem minkB_n_vtxTan_self {i j : Fin 3} (h : i ≠ j) :
    𝐁 (t.n j) (t.vtxTan i j) = 𝐁 (t.n j) (t.v j) := by
  rw [vtxTan, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, t.n_v i j h.symm]; ring

theorem minkB_n_vtxTan_other {i j k : Fin 3} (hki : k ≠ i) (hkj : k ≠ j) :
    𝐁 (t.n k) (t.vtxTan i j) = 0 := by
  rw [vtxTan, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, t.n_v i k hki,
    t.n_v j k hkj]; ring

theorem vtx_minkB_n_σ_self (k : Fin 3) (x : 𝕄) : 𝐁 (t.n k) (t.σ k x) = -𝐁 (t.n k) x := by
  have hn : 𝐁 (t.n k) (t.n k) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB, t.unit]
  rw [σ_apply, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, hn]; ring

theorem vtx_norm_v_pos (i : Fin 3) : 0 < ‖t.v i‖ := norm_pos_iff.2 (t.v_ne_zero i)

/-- `v_j ∉ ℝ v_i` for `j ≠ i`: the class of `v_j` in `T_{v_i} HS²` is not `0`. -/
theorem vtx_tpMk_ne_zero {i j : Fin 3} (h : i ≠ j) : tpMk (t.vRay i) (t.v j) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff (t.vRay i)).1 h0
  rw [coe_vRay, smul_smul] at hc
  set a := c * ‖t.v i‖⁻¹
  have h1 : 𝐁 (t.v i) (t.v j) = a := by
    rw [hc, Causal.Flat.minkB_smul_right, t.vtx_minkB_v_self, mul_one]
  have h2 : a ^ 2 = 1 := by
    have := t.v_unit j
    rw [hc, Causal.Flat.minkQ_smul, t.v_unit, mul_one] at this
    exact this
  have hb := t.timelike i j h
  rw [h1] at hb
  nlinarith

/-- The orthogonal projection onto `T_{v_i} dS² = v_i^⊥`, read on `v_i`. -/
theorem vtx_perpLin (i : Fin 3) (w : 𝕄) :
    perpLin (t.vRay i) w = (‖t.v i‖⁻¹ ^ 2) • (w - 𝐁 (t.v i) w • t.v i) := by
  rw [perpLin_apply, coe_vRay, Causal.Flat.minkQ_smul, t.v_unit, mul_one,
    Causal.Flat.minkB_smul_left, smul_sub, smul_smul, smul_smul]
  congr 1
  ring_nf

/-- **The direction of `v_j` at `v_i` is a positive multiple of `v_j − ⟨v_i, v_j⟩ v_i`.** -/
theorem vtx_dsProj_dirOf {i j : Fin 3} (h : i ≠ j) :
    ∃ k : ℝ, 0 < k ∧ dsProj (t.vRay i) (dirOf (t.vRay i) (t.v j)) = k • t.vtxTan i j := by
  have hw := t.vtx_tpMk_ne_zero h
  refine ⟨‖tpMk (t.vRay i) (t.v j)‖⁻¹ * ‖t.v i‖⁻¹ ^ 2, ?_, ?_⟩
  · have := norm_pos_iff.2 hw
    have := t.vtx_norm_v_pos i
    positivity
  · rw [dsProj_dirOf _ hw, vtx_perpLin, smul_smul, vtxTan]

theorem vtx_minkB_vRay (i : Fin 3) (w : 𝕄) :
    𝐁 (t.vRay i : 𝕄) w = ‖t.v i‖⁻¹ * 𝐁 (t.v i) w := by
  rw [coe_vRay, Causal.Flat.minkB_smul_left]

/-- Every direction at `v_i` projects into `v_i^⊥`. -/
theorem vtx_minkB_v_dsProj (i : Fin 3) (σ : TpHS (t.vRay i)) : 𝐁 (t.v i) (dsProj (t.vRay i) σ) = 0 := by
  have h := minkB_dsProj (t.vRay i) σ
  rw [t.vtx_minkB_vRay] at h
  have := t.vtx_norm_v_pos i
  exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero this.ne')

theorem vtx_dirOf_timelike {i j : Fin 3} (h : i ≠ j) :
    dirOf (t.vRay i) (t.v j) ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) := by
  obtain ⟨k, hk, he⟩ := t.vtx_dsProj_dirOf h
  refine timelike_of_minkQ_neg ?_
  rw [he, Causal.Flat.minkQ_smul]
  have := t.minkQ_vtxTan h
  have : 0 < k ^ 2 := by positivity
  nlinarith

theorem vtx_dirOf_mem_past {i j : Fin 3} (h : i ≠ j) (h0 : (t.vtxTan i j).1 < 0) :
    dirOf (t.vRay i) (t.v j) ∈ dsPastDirs (t.vRay i) := by
  obtain ⟨k, hk, he⟩ := t.vtx_dsProj_dirOf h
  refine ⟨?_, ?_⟩
  · rw [he]; simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul]; nlinarith
  · rw [he, Causal.Flat.minkQ_neg, Causal.Flat.minkQ_smul]
    have := t.minkQ_vtxTan h
    have : 0 < k ^ 2 := by positivity
    nlinarith

theorem vtx_dirOf_mem_future {i j : Fin 3} (h : i ≠ j) (h0 : 0 < (t.vtxTan i j).1) :
    dirOf (t.vRay i) (t.v j) ∈ dsFutureDirs (t.vRay i) := by
  obtain ⟨k, hk, he⟩ := t.vtx_dsProj_dirOf h
  refine ⟨?_, ?_⟩
  · rw [he]; simp only [Prod.smul_fst, smul_eq_mul]; positivity
  · rw [he, Causal.Flat.minkQ_smul]
    have := t.minkQ_vtxTan h
    have : 0 < k ^ 2 := by positivity
    nlinarith

theorem vtxDir_timelike (i : Fin 3) :
    t.vtxDir i ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) :=
  t.vtx_dirOf_timelike (fin_ne_add_one i)

theorem vtxDir'_timelike (i : Fin 3) :
    t.vtxDir' i ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) :=
  t.vtx_dirOf_timelike (fin_ne_add_two i)

/-- **The vertex holonomy maps the direction of the side `i + 2` to its mirror image in the side
`i + 1`**: `g_i [v_{i+1}] = [σ_{i+1} v_{i+1}]` (`σ_{i+2}` fixes the side `i + 2`). -/
theorem gP_smul_vtxDir (i : Fin 3) :
    t.gP i • t.vtxDir i = dirOf (t.vRay i) (t.σ (i + 1) (t.v (i + 1))) := by
  have h2 : t.σ (i + 2) (t.v (i + 1)) = t.v (i + 1) := t.σ_v (fin_add_one_ne_add_two i).symm
  rw [vtxDir, ← dirOf_gammaP _ (t.gP i) (t.vtx_tpMk_ne_zero (fin_ne_add_one i))]
  congr 1
  show t.σ (i + 1) (t.σ (i + 2) (t.v (i + 1))) = _
  rw [h2]

theorem vtx_gP_ne_one (i : Fin 3) : t.gP i ≠ 1 := fun h =>
  t.g_ne_one i (congrArg Subtype.val h)

/-- `g_i` moves the direction of the side `i + 2` (it is time-like, `g_i ≠ 1`). -/
theorem gP_smul_vtxDir_ne (i : Fin 3) : t.gP i • t.vtxDir i ≠ t.vtxDir i := fun h =>
  t.vtx_gP_ne_one i (eq_one_of_smul_eq_of_deSitter (t.vRay_mem_deSitter i) h
    (minkQ_neg_of_timelike (t.vtxDir_timelike i)).ne)

end DSTriangle

/-! ## 2. Lifts in `ℓ(p)`, `p ∈ dS²` -/

namespace DSCircles

variable {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ}

/-- An increasing map has no fixed point between `t₀` and `F t₀` when `t₀ < F t₀`. -/
theorem noFix_of_lt {F : GTilde} {t₀ : ℝ} (h : t₀ < F t₀) : ∀ t ∈ Icc t₀ (F t₀), F t ≠ t := by
  rintro t ⟨h1, h2⟩ he
  rcases h1.lt_or_eq with h1 | rfl
  · have := GTilde.strictMono F h1; linarith
  · exact h.ne' he

/-- An increasing map has no fixed point between `F t₀` and `t₀` when `F t₀ < t₀`. -/
theorem noFix_of_gt {F : GTilde} {t₀ : ℝ} (h : F t₀ < t₀) : ∀ t ∈ Icc (F t₀) t₀, F t ≠ t := by
  rintro t ⟨h1, h2⟩ he
  rcases h2.lt_or_eq with h2 | rfl
  · have := GTilde.strictMono F h2; linarith
  · exact h.ne he

theorem past_not_future (σ : Link p) (h1 : σ ∈ dsPastDirs p) (h2 : σ ∈ dsFutureDirs p) : False := by
  have a := h1.1; have b := h2.1
  simp only [Prod.fst_neg] at a
  linarith

/-- **A cone of directions is closed under connected non-null motion**: on an interval where the
lift `F` of `A ≠ 1` (with a fixed point) has no fixed point, every direction is non-null, so the
interval stays in the time cone of any one of its points. -/
theorem cone_of_noFix (hp : p ∈ HS.piece 2 .deSitter) {A : GammaP p} (hA : A ≠ 1) {F : GTilde}
    (hF : ∀ t, linkCover p θ (F t) = A • linkCover p θ t) (hfix : ∃ x, F x = x) {x y : ℝ}
    (hno : ∀ t ∈ Icc x y, F t ≠ t) {K : Set (Link p)}
    (hK : K = dsPastDirs p ∨ K = dsFutureDirs p) {z : ℝ} (hz : z ∈ Icc x y)
    (hzK : linkCover p θ z ∈ K) : ∀ t ∈ Icc x y, linkCover p θ t ∈ K := by
  have hfn := fixed_iff_null hp hA hF hfix
  set S : Set (Link p) := {σ | 0 < Causal.Flat.minkQ (dsProj p σ)}
  have hSo : IsOpen S :=
    isOpen_lt continuous_const (Causal.Flat.continuous_minkQ.comp (continuous_dsProj p))
  have hTS : ∀ σ ∈ dsFutureDirs p ∪ dsPastDirs p, σ ∉ S := fun σ h1 h2 =>
    (minkQ_neg_of_timelike h1).not_gt h2
  have key : ∀ T : Set (Link p), IsOpen K → IsOpen T → Disjoint K T →
      (∀ σ : Link p, Causal.Flat.minkQ (dsProj p σ) ≠ 0 → σ ∈ K ∪ T) →
      ∀ t ∈ Icc x y, linkCover p θ t ∈ K := by
    intro T hKo hTo hKT hcov t ht
    have hsub : linkCover p θ '' Icc x y ⊆ K ∪ T := by
      rintro _ ⟨u, hu, rfl⟩
      exact hcov _ fun h0 => hno u hu ((hfn u).2 h0)
    exact (isPreconnected_Icc.image _
      (isCoveringMap_linkCover p θ).continuous.continuousOn).subset_left_of_subset_union hKo hTo
      hKT hsub ⟨_, ⟨z, hz, rfl⟩, hzK⟩ ⟨t, ht, rfl⟩
  have hcov : ∀ σ : Link p, Causal.Flat.minkQ (dsProj p σ) ≠ 0 →
      σ ∈ dsFutureDirs p ∨ σ ∈ dsPastDirs p ∨ σ ∈ S := fun σ h0 => by
    rcases h0.lt_or_gt with h | h
    · rcases timelike_of_minkQ_neg h with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  rcases hK with rfl | rfl
  · refine key (dsFutureDirs p ∪ S) (isOpen_dsPastDirs p) ((isOpen_dsFutureDirs p).union hSo)
      (Set.disjoint_left.2 fun σ h1 h2 => ?_) fun σ h0 => ?_
    · rcases h2 with h2 | h2
      · exact past_not_future σ h1 h2
      · exact hTS σ (Or.inr h1) h2
    · rcases hcov σ h0 with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
  · refine key (dsPastDirs p ∪ S) (isOpen_dsFutureDirs p) ((isOpen_dsPastDirs p).union hSo)
      (Set.disjoint_left.2 fun σ h1 h2 => ?_) fun σ h0 => ?_
    · rcases h2 with h2 | h2
      · exact past_not_future σ h2 h1
      · exact hTS σ (Or.inl h1) h2
    · rcases hcov σ h0 with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

/-- Two directions whose projections to `p^⊥` are positively proportional are equal. -/
theorem link_eq_of_dsProj_eq_smul (hp : p ∈ HS.piece 2 .deSitter) {σ τ : Link p} {c : ℝ}
    (hc : 0 < c) (h : dsProj p σ = c • dsProj p τ) : σ = τ := by
  have hq : Causal.Flat.minkQ (p : 𝕄) ≠ 0 := (show 0 < Causal.Flat.minkQ (p : 𝕄) from hp).ne'
  have e : (σ : TpHS p) = c • (τ : TpHS p) :=
    dsProj_injective p hq (by rw [map_smul]; exact h)
  have hn := congrArg norm e
  rw [norm_smul, norm_raySphere, norm_raySphere, Real.norm_eq_abs, abs_of_pos hc, mul_one] at hn
  apply Subtype.ext
  rw [e, ← hn, one_smul]

end DSCircles

/-! ## 3. The two sides at a vertex, read on `ℓ(v_i)` -/

namespace DSTriangle

variable (t : DSTriangle)

/-- At `v_i`, a vector orthogonal to `v_i`, `n_{i+1}` and `n_{i+2}` is `0`. -/
theorem vtx_eq_zero {i : Fin 3} {u : 𝕄} (h1 : 𝐁 (t.n (i + 1)) u = 0)
    (h2 : 𝐁 (t.n (i + 2)) u = 0) (h0 : 𝐁 (t.v i) u = 0) : u = 0 := by
  have hμ : ∀ j, j ≠ i → t.μ u j = 0 := by
    intro j hj
    have : j = i + 1 ∨ j = i + 2 := by
      fin_cases i <;> fin_cases j <;> simp_all
    rcases this with rfl | rfl
    · simp [μ, h1]
    · simp [μ, h2]
  have e : u = t.μ u i • t.v i := by
    conv_lhs => rw [t.eq_sum u]
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [hμ j hj, zero_smul])
      (fun h => absurd (Finset.mem_univ i) h)]
  have h3 : t.μ u i = 0 := by
    have := h0
    rw [e, Causal.Flat.minkB_smul_right, t.vtx_minkB_v_self, mul_one] at this
    exact this
  rw [e, h3, zero_smul]

/-- **The side `i + 1` is the only direction of its time cone orthogonal to `n_{i+1}`**: a
direction `σ` at `v_i` with `⟨n_{i+1}, σ⟩ = 0`, in the time cone of `[v_{i+2}]`, is `[v_{i+2}]`. -/
theorem eq_vtxDir'_of {i : Fin 3} {σ : Link (t.vRay i)}
    (hσ : 𝐁 (t.n (i + 1)) (dsProj (t.vRay i) σ) = 0)
    (hc : (σ ∈ dsPastDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsPastDirs (t.vRay i)) ∨
      (σ ∈ dsFutureDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsFutureDirs (t.vRay i))) :
    σ = t.vtxDir' i := by
  set w := dsProj (t.vRay i) σ
  set T := t.vtxTan i (i + 2)
  set μ := 𝐁 (t.n (i + 2)) w / 𝐁 (t.n (i + 2)) (t.v (i + 2))
  have hpos := t.v_inside (i + 2)
  have hw : w = μ • T := by
    rw [← sub_eq_zero]
    refine t.vtx_eq_zero (i := i) ?_ ?_ ?_
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, hσ,
        t.minkB_n_vtxTan_other (fin_ne_add_one i).symm (fin_add_one_ne_add_two i), mul_zero,
        sub_zero]
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right,
        t.minkB_n_vtxTan_self (fin_ne_add_two i)]
      simp only [μ]
      field_simp
      ring
    · rw [Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, t.vtx_minkB_v_dsProj,
        t.minkB_v_vtxTan, mul_zero, sub_zero]
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_two i)
  have hd' : dsProj (t.vRay i) (t.vtxDir' i) = k • T := hd
  have hwd : w = (μ / k) • dsProj (t.vRay i) (t.vtxDir' i) := by
    rw [hw, hd', smul_smul, div_mul_cancel₀ _ hk.ne']
  refine DSCircles.link_eq_of_dsProj_eq_smul (t.vRay_mem_deSitter i) ?_ hwd
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have a := h1.1
    have b := h2.1
    change 0 < (-w).1 at a
    rw [hwd] at a
    simp only [Prod.fst_neg, Prod.smul_fst, smul_eq_mul] at a b
    by_contra hc
    push Not at hc
    nlinarith
  · have a := h1.1
    have b := h2.1
    change 0 < w.1 at a
    rw [hwd] at a
    simp only [Prod.smul_fst, smul_eq_mul] at a b
    by_contra hc
    push Not at hc
    nlinarith

/-- `⟨n_{i+1}, [v_{i+1}]⟩ > 0` at `v_i`. -/
theorem minkB_n_dsProj_vtxDir (i : Fin 3) :
    0 < 𝐁 (t.n (i + 1)) (dsProj (t.vRay i) (t.vtxDir i)) := by
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_one i)
  rw [vtxDir, hd, Causal.Flat.minkB_smul_right, t.minkB_n_vtxTan_self (fin_ne_add_one i)]
  exact mul_pos hk (t.v_inside _)

/-- `σ_{i+2}` fixes the tangent vector of the side `i + 2` at `v_i`. -/
theorem σ_vtxTan (i : Fin 3) : t.σ (i + 2) (t.vtxTan i (i + 1)) = t.vtxTan i (i + 1) := by
  rw [vtxTan, map_sub, map_smul, t.σ_v (fin_add_one_ne_add_two i).symm,
    t.σ_v (fin_ne_add_two i).symm]

/-- `⟨n_{i+1}, g_i [v_{i+1}]⟩ < 0` at `v_i`: `g_i` carries the side `i + 2` across the side
`i + 1`. -/
theorem minkB_n_dsProj_gP_smul_vtxDir (i : Fin 3) :
    𝐁 (t.n (i + 1)) (dsProj (t.vRay i) (t.gP i • t.vtxDir i : Link (t.vRay i))) < 0 := by
  obtain ⟨k, hk, hd⟩ := t.vtx_dsProj_dirOf (fin_ne_add_one i)
  rw [dsProj_smul, Causal.Flat.minkB_smul_right, vtxDir, hd, map_smul,
    Causal.Flat.minkB_smul_right]
  have e : ((t.gP i : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (t.vtxTan i (i + 1)) =
      t.σ (i + 1) (t.vtxTan i (i + 1)) := by
    show t.σ (i + 1) (t.σ (i + 2) (t.vtxTan i (i + 1))) = _
    rw [t.σ_vtxTan]
  rw [e, t.vtx_minkB_n_σ_self, t.minkB_n_vtxTan_self (fin_ne_add_one i)]
  have h1 := t.v_inside (i + 1)
  have h2 : 0 < ‖GammaP.tangent (t.gP i) ((dirOf (t.vRay i) (t.v (i + 1)) : Link (t.vRay i)) : TpHS (t.vRay i))‖⁻¹ :=
    inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero _ _ _))
  have := mul_pos h2 (mul_pos hk h1)
  linarith

end DSTriangle

namespace DSCircles

/-- A zero in the open interval, for a continuous function with values of opposite signs at the
ends. -/
theorem exists_zero_Ioo {φ : ℝ → ℝ} (hφ : Continuous φ) {a b : ℝ} (hab : a ≤ b)
    (hs : (0 < φ a ∧ φ b < 0) ∨ (φ a < 0 ∧ 0 < φ b)) : ∃ s ∈ Ioo a b, φ s = 0 := by
  have h0 : (0 : ℝ) ∈ uIcc (φ a) (φ b) := by
    rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Set.mem_uIcc.2 (Or.inr ⟨h2.le, h1.le⟩)
    · exact Set.mem_uIcc.2 (Or.inl ⟨h1.le, h2.le⟩)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_uIcc hφ.continuousOn h0
  rw [Set.uIcc_of_le hab] at hc
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 fun h => ?_, lt_of_le_of_ne hc.2 fun h => ?_⟩, hc0⟩
  · subst h; rcases hs with ⟨h1, -⟩ | ⟨h1, -⟩ <;> linarith
  · subst h; rcases hs with ⟨-, h2⟩ | ⟨-, h2⟩ <;> linarith

/-- The inverse of a lift is a lift of the inverse. -/
theorem lift_inv {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {A : GammaP p} {F : GTilde}
    (hF : ∀ t, linkCover p θ (F t) = A • linkCover p θ t) :
    ∀ t, linkCover p θ (F⁻¹ t) = A⁻¹ • linkCover p θ t := fun t => by
  have := hF (F⁻¹ t)
  rw [GTilde.apply_inv_apply] at this
  rw [this, inv_smul_smul]

theorem fixed_inv {F : GTilde} (hfix : ∃ x, F x = x) : ∃ x, F⁻¹ x = x := by
  obtain ⟨x, hx⟩ := hfix
  refine ⟨x, ?_⟩
  conv_lhs => rw [← hx]
  exact GTilde.inv_apply_apply F x

/-- A lift with a fixed point fixes every lift of a direction it fixes. -/
theorem fixed_of_linkCover_eq {p : HS 2} {θ : TpHS p ≃ₗ[ℝ] ℂ} {F : GTilde}
    (hfix : ∃ x, F x = x) {x : ℝ} (h : linkCover p θ (F x) = linkCover p θ x) : F x = x := by
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff p θ).1 h.symm
  have h1 := GTilde.sub_one_lt_apply_of_fixed hfix x
  have h2 := GTilde.apply_lt_delta_of_fixed hfix x
  rw [GTilde.delta_apply] at h2
  rw [hn] at h1 h2
  have e1 : (-1 : ℝ) < 2 * n := by linarith
  have e2 : (2 * n : ℝ) < 1 := by linarith
  have : n = 0 := by
    have : (-1 : ℤ) < 2 * n := by exact_mod_cast e1
    have : 2 * n < (1 : ℤ) := by exact_mod_cast e2
    omega
  rw [hn, this]; simp

end DSCircles

/-! ## 4. The link at a vertex whose two sides lie in one time cone: a BTZ-like circle -/

namespace DSTriangle

variable (t : DSTriangle)

/-- **The link of the double at a vertex whose two sides lie in one time cone `K`** (N52 § 1, the
vertices `p` and `q′` of the kite): a `(Γ_{v_i}, ℓ(v_i))`-circle, the quotient of the component
of `{x | x < f x}` through the start of a period (`GX.exists_gammaLinkCircle_quotient_of_lt_apply`),
`f` the lift with a fixed point of `g_i` or of `g_i⁻¹`. One period `[s₀, s₀ + 1]` develops the
doubled wedge: it runs from the side `i + 2` to its image `g_i [v_{i+1}] = [σ_{i+1} v_{i+1}]` (or
back), stays in `K`, and crosses the side `i + 1`. The circle is BTZ-like (`.btzFuture` when `K`
is past, `.btzPast` when it is future), positive in both readings. -/
theorem exists_vertexCircle_sameCone (i : Fin 3) {K : Set (Link (t.vRay i))}
    (hK : K = dsPastDirs (t.vRay i) ∨ K = dsFutureDirs (t.vRay i))
    (hd : t.vtxDir i ∈ K) (hd' : t.vtxDir' i ∈ K) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))) (hL : IsCircle L)
      (θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde)
      (ρ : GammaP (t.vRay i)) (s₀ : ℝ),
      IsOrientedTangent (t.vRay i) θ ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) ∧
      range D = connectedComponentIn {x | x < f x} (D s₀) ∧
      GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧
      ((ρ = t.gP i ∧ linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
          linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
        (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
          linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i)) ∧
      (∀ s ∈ Icc s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) ∈ K) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) ∧
      (K = dsPastDirs (t.vRay i) →
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzFuture) ∧
      (K = dsFutureDirs (t.vRay i) →
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzPast) ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositive ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositiveGlue := by
  have hp : (t.vRay i) ∈ HS.piece 2 .deSitter := t.vRay_mem_deSitter i
  have hr := HS.region_eq_of_mem hp
  have hq : 0 ≤ Causal.Flat.minkQ ((t.vRay i) : 𝕄) := (show 0 < Causal.Flat.minkQ ((t.vRay i) : 𝕄) from hp).le
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent (t.vRay i)
  obtain ⟨F, hF, hfix⟩ := exists_lift_fixed hq θ (t.gP i)
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective (t.vRay i) θ (t.vtxDir i)
  have hA := t.vtx_gP_ne_one i
  have hFt : F t₀ ≠ t₀ := fun h => (minkQ_neg_of_timelike (t.vtxDir_timelike i)).ne
    (ht₀ ▸ (fixed_iff_null hp hA hF hfix t₀).1 h)
  have hFd : linkCover (t.vRay i) θ (F t₀) = t.gP i • t.vtxDir i := by rw [hF, ht₀]
  have hφd := t.minkB_n_dsProj_vtxDir i
  have hφg := t.minkB_n_dsProj_gP_smul_vtxDir i
  -- the core: a period `[x₀, f x₀]` in `K` from one end to the other
  have core : ∀ (ρ : GammaP (t.vRay i)) (f : GTilde) (x₀ : ℝ),
      (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) → (∃ x, f x = x) → x₀ < f x₀ →
      ((ρ = t.gP i ∧ linkCover (t.vRay i) θ x₀ = t.vtxDir i ∧
          linkCover (t.vRay i) θ (f x₀) = t.gP i • t.vtxDir i) ∨
        (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ x₀ = t.gP i • t.vtxDir i ∧
          linkCover (t.vRay i) θ (f x₀) = t.vtxDir i)) →
      (∀ x ∈ Icc x₀ (f x₀), linkCover (t.vRay i) θ x ∈ K) →
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))) (hL : IsCircle L)
        (θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde) (ρ : GammaP (t.vRay i)) (s₀ : ℝ),
        IsOrientedTangent (t.vRay i) θ ∧ (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f ∧
        (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) ∧
        range D = connectedComponentIn {x | x < f x} (D s₀) ∧
        GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧
        ((ρ = t.gP i ∧ linkCover (t.vRay i) θ (D s₀) = t.vtxDir i ∧
            linkCover (t.vRay i) θ (D (s₀ + 1)) = t.gP i • t.vtxDir i) ∨
          (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ (D s₀) = t.gP i • t.vtxDir i ∧
            linkCover (t.vRay i) θ (D (s₀ + 1)) = t.vtxDir i)) ∧
        (∀ s ∈ Icc s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) ∈ K) ∧
        (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) ∧
        (K = dsPastDirs (t.vRay i) → (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzFuture) ∧
        (K = dsFutureDirs (t.vRay i) → (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzPast) ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositive ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositiveGlue := by
    intro ρ f x₀ hf hfix' hlt hends hcone
    obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψr, hψf, hdev⟩ :=
      exists_gammaLinkCircle_quotient_of_lt_apply (t.vRay i) (isCoveringMap_linkCover (t.vRay i) θ).isLocalHomeomorph
        hlt hf
    have hx₀ : x₀ ∈ range ψ := by
      rw [hψr]; exact mem_connectedComponentIn (show x₀ ∈ {x : ℝ | x < f x} from hlt)
    obtain ⟨s₀, hs₀⟩ := hx₀
    have hs₁ : ψ (s₀ + 1) = f x₀ := by rw [hψf, hs₀]
    have hD : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E ψ f := ⟨hE, hψc, hψm, hdev, hψf⟩
    have hh : GTilde.IsHyperbolic f := (isHyperbolic_iff_ne_one_of_lift hp hf hfix').2
      fun h1 => by rw [h1, GTilde.one_apply] at hlt; exact lt_irrefl _ hlt
    have hconeD : ∀ s ∈ Icc s₀ (s₀ + 1), linkCover (t.vRay i) θ (ψ s) ∈ K := fun s hs =>
      hcone _ ⟨hs₀ ▸ hψm.monotone hs.1, hs₁ ▸ hψm.monotone hs.2⟩
    have hK0 : linkCover (t.vRay i) θ (ψ s₀) ∈ K := hconeD s₀ ⟨le_rfl, by linarith⟩
    -- the side `i + 1` is crossed
    have hcross : ∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (ψ s) = t.vtxDir' i := by
      have hφc : Continuous fun s => 𝐁 (t.n (i + 1)) (dsProj (t.vRay i) (linkCover (t.vRay i) θ (ψ s))) :=
        ((continuous_minkB_left (t.n (i + 1))).comp ((continuous_dsProj (t.vRay i)).comp
          ((isCoveringMap_linkCover (t.vRay i) θ).continuous.comp hψc))).congr fun s =>
            Causal.Flat.minkB_comm _ _
      obtain ⟨s, hs, hs0⟩ := DSCircles.exists_zero_Ioo hφc (show s₀ ≤ s₀ + 1 by linarith) (by
        simp only [hs₀, hs₁]
        rcases hends with ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
        · rw [h1, h2]; exact Or.inl ⟨hφd, hφg⟩
        · rw [h1, h2]; exact Or.inr ⟨hφg, hφd⟩)
      refine ⟨s, hs, t.eq_vtxDir'_of hs0 ?_⟩
      have hsK := hconeD s ⟨hs.1.le, hs.2.le⟩
      rcases hK with h | h
      · exact Or.inl ⟨h ▸ hsK, h ▸ hd'⟩
      · exact Or.inr ⟨h ▸ hsK, h ▸ hd'⟩
    have htype : (K = dsPastDirs (t.vRay i) → (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzFuture) ∧
        (K = dsFutureDirs (t.vRay i) → (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzPast) := by
      have hmem : linkCover (t.vRay i) θ (ψ s₀) ∈ linkCover (t.vRay i) θ '' range ψ := ⟨ψ s₀, mem_range_self _, rfl⟩
      rcases GammaLinkCircle.IsLiftedDev.spacelike_degree_zero (C := ⟨(t.vRay i), cs, hcs, hL⟩) hθ hD hp hh
          hfix' with ⟨hi, -⟩ | ⟨hi, -⟩ | ⟨hi, -⟩
      · refine ⟨fun hKp => ?_, fun _ => ⟨θ, hθ, E, ψ, f, hD, hr, hh, hfix', hi⟩⟩
        exfalso
        have h1 : linkCover (t.vRay i) θ (ψ s₀) ∈ dsPastDirs (t.vRay i) := hKp ▸ hK0
        have h2 : linkCover (t.vRay i) θ (ψ s₀) ∈ iPlus (t.vRay i) := by rw [← hi]; exact hmem
        rw [iPlus_of_deSitter hp] at h2
        exact DSCircles.past_not_future _ h1 h2
      · refine ⟨fun _ => ⟨θ, hθ, E, ψ, f, hD, hr, hh, hfix', hi⟩, fun hKf => ?_⟩
        exfalso
        have h1 : linkCover (t.vRay i) θ (ψ s₀) ∈ dsFutureDirs (t.vRay i) := hKf ▸ hK0
        have h2 : linkCover (t.vRay i) θ (ψ s₀) ∈ iMinus (t.vRay i) := by rw [← hi]; exact hmem
        rw [iMinus_of_deSitter hp] at h2
        exact DSCircles.past_not_future _ h2 h1
      · exfalso
        have h1 : linkCover (t.vRay i) θ (ψ s₀) ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) := by
          rcases hK with h | h
          · exact Or.inr (h ▸ hK0)
          · exact Or.inl (h ▸ hK0)
        exact (minkQ_neg_of_timelike h1).not_gt (hi hmem)
    have hbtz : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzPast ∨
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzFuture := by
      rcases hK with h | h
      · exact Or.inr (htype.1 h)
      · exact Or.inl (htype.2 h)
    refine ⟨L, inferInstance, cs, hcs, hL, θ, E, ψ, f, ρ, s₀, hθ, hD, hf, by rw [hs₀]; exact hψr, hh,
      hfix', ?_, hconeD, hcross, htype.1, htype.2, GammaLinkCircle.btz_isPositive hbtz,
      GammaLinkCircle.btz_isPositiveGlue hbtz⟩
    rw [hs₀, hs₁]; exact hends
  rcases lt_or_gt_of_ne hFt with hlt | hlt
  · -- `F t₀ < t₀`: the period runs from `g_i [v_{i+1}]` back to `[v_{i+1}]`
    have hno := DSCircles.noFix_of_gt hlt
    refine core (t.gP i)⁻¹ F⁻¹ (F t₀) (DSCircles.lift_inv hF) (DSCircles.fixed_inv hfix)
      (by rw [GTilde.inv_apply_apply]; exact hlt) (Or.inr ⟨rfl, hFd, by
        rw [GTilde.inv_apply_apply, ht₀]⟩) ?_
    rw [GTilde.inv_apply_apply]
    exact DSCircles.cone_of_noFix hp hA hF hfix hno hK ⟨hlt.le, le_rfl⟩ (ht₀ ▸ hd)
  · -- `t₀ < F t₀`
    have hno := DSCircles.noFix_of_lt hlt
    exact core (t.gP i) F t₀ hF hfix hlt (Or.inl ⟨rfl, ht₀, hFd⟩)
      (DSCircles.cone_of_noFix hp hA hF hfix hno hK ⟨le_rfl, hlt.le⟩ (ht₀ ▸ hd))

end DSTriangle

/-! ## 5. The link at a vertex whose two sides lie in opposite time cones: a tachyon -/

namespace DSTriangle

variable (t : DSTriangle)

/-- **The link of the double at a vertex whose two sides lie in opposite time cones** (N52 § 1–2,
the vertex `q` of the kite): the doubled wedge runs from the side `i + 2` (in the cone `K`)
through the side `i + 1` (in the opposite cone `K′`) to `g_i [v_{i+1}]`, so it is the complement
of the short wedge `[a, b]` of `K` between `[v_{i+1}]` and `g_i [v_{i+1}]`: the circle is the
wedge link `GX.GammaLinkCircle.IsWedgeLink θ a b ρ`, `ρ = g_i^{±1}` (`ρ [b] = [a]`), the quotient
of `ℝ` by its lifted holonomy `f = δ² g′` (`f b = a + 2`, `g′` hyperbolic with a fixed point,
`g′ b = a`), one period `[s₀, s₀ + 1]` developing `[b, a + 2]` and crossing the side `i + 1`. It is a
space-like singularity of degree `2` (`.spacelike false 2`), **negative in the library's
convention and positive in the paper's** (`IsPositiveGlue`, DEC-250 (b)), not `IsPositive`. -/
theorem exists_vertexCircle_oppCone (i : Fin 3) {K K' : Set (Link (t.vRay i))}
    (hK : (K = dsPastDirs (t.vRay i) ∧ K' = dsFutureDirs (t.vRay i)) ∨
      (K = dsFutureDirs (t.vRay i) ∧ K' = dsPastDirs (t.vRay i)))
    (hd : t.vtxDir i ∈ K) (hd' : t.vtxDir' i ∈ K') :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))) (hL : IsCircle L)
      (θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f g : GTilde)
      (ρ : GammaP (t.vRay i)) (a b s₀ : ℝ),
      IsOrientedTangent (t.vRay i) θ ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsWedgeLink θ a b ρ ∧
      a < b ∧ b < a + 1 ∧ range D = univ ∧ D s₀ = b ∧ D (s₀ + 1) = a + 2 ∧
      f = GTilde.delta ^ (2 : ℤ) * g ∧ (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧ g b = a ∧
      ((ρ = t.gP i ∧ linkCover (t.vRay i) θ a = t.gP i • t.vtxDir i ∧
          linkCover (t.vRay i) θ b = t.vtxDir i) ∨
        (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ a = t.vtxDir i ∧
          linkCover (t.vRay i) θ b = t.gP i • t.vtxDir i)) ∧
      (∀ x ∈ Icc a b, linkCover (t.vRay i) θ x ∈ K) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType (.spacelike false 2) ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsSpacelikeNegative ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositiveGlue ∧
      ¬ (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsSpacelikePositive ∧
      ¬ (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositive := by
  have hp : t.vRay i ∈ HS.piece 2 .deSitter := t.vRay_mem_deSitter i
  have hr := HS.region_eq_of_mem hp
  have hq : 0 ≤ Causal.Flat.minkQ ((t.vRay i) : 𝕄) :=
    (show 0 < Causal.Flat.minkQ ((t.vRay i) : 𝕄) from hp).le
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent (t.vRay i)
  obtain ⟨F, hF, hfix⟩ := exists_lift_fixed hq θ (t.gP i)
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective (t.vRay i) θ (t.vtxDir i)
  have hA := t.vtx_gP_ne_one i
  have hFt : F t₀ ≠ t₀ := fun h => (minkQ_neg_of_timelike (t.vtxDir_timelike i)).ne
    (ht₀ ▸ (fixed_iff_null hp hA hF hfix t₀).1 h)
  have hFd : linkCover (t.vRay i) θ (F t₀) = t.gP i • t.vtxDir i := by rw [hF, ht₀]
  have hKK' : ∀ σ ∈ K, σ ∉ K' := fun σ h1 h2 => by
    rcases hK with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact DSCircles.past_not_future σ (e1 ▸ h1) (e2 ▸ h2)
    · exact DSCircles.past_not_future σ (e2 ▸ h2) (e1 ▸ h1)
  have hKt : ∀ σ ∈ K, σ ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) := fun σ h => by
    rcases hK with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inr (e1 ▸ h)
    · exact Or.inl (e1 ▸ h)
  have hK1 : K = dsPastDirs (t.vRay i) ∨ K = dsFutureDirs (t.vRay i) := by
    rcases hK with ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl e1
    · exact Or.inr e1
  -- the core: the wedge `[a, b]` in `K`, glued by `ρ`
  have core : ∀ (ρ : GammaP (t.vRay i)) (a b : ℝ), a < b →
      ρ • linkCover (t.vRay i) θ b = linkCover (t.vRay i) θ a →
      (∀ x ∈ Icc a b, ρ • linkCover (t.vRay i) θ x ≠ linkCover (t.vRay i) θ x) →
      ((ρ = t.gP i ∧ linkCover (t.vRay i) θ a = t.gP i • t.vtxDir i ∧
          linkCover (t.vRay i) θ b = t.vtxDir i) ∨
        (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ a = t.vtxDir i ∧
          linkCover (t.vRay i) θ b = t.gP i • t.vtxDir i)) →
      (∀ x ∈ Icc a b, linkCover (t.vRay i) θ x ∈ K) →
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i))))
        (hL : IsCircle L)
        (θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f g : GTilde)
        (ρ : GammaP (t.vRay i)) (a b s₀ : ℝ),
        IsOrientedTangent (t.vRay i) θ ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f ∧
        (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsWedgeLink θ a b ρ ∧
        a < b ∧ b < a + 1 ∧ range D = univ ∧ D s₀ = b ∧ D (s₀ + 1) = a + 2 ∧
        f = GTilde.delta ^ (2 : ℤ) * g ∧ (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧ g b = a ∧
        ((ρ = t.gP i ∧ linkCover (t.vRay i) θ a = t.gP i • t.vtxDir i ∧
            linkCover (t.vRay i) θ b = t.vtxDir i) ∨
          (ρ = (t.gP i)⁻¹ ∧ linkCover (t.vRay i) θ a = t.vtxDir i ∧
            linkCover (t.vRay i) θ b = t.gP i • t.vtxDir i)) ∧
        (∀ x ∈ Icc a b, linkCover (t.vRay i) θ x ∈ K) ∧
        (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType (.spacelike false 2) ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsSpacelikeNegative ∧
        (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsSpacelikePositive ∧
        ¬ (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositive := by
    intro ρ a b hab hh hnf hends hcone
    obtain ⟨f, hf, hfb⟩ := HSCheminsing.exists_linkLift_through (t.vRay i) θ ρ (s := b)
      (t := a + 2) (by
        rw [hh, show a + 2 = a + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul])
    obtain ⟨hba, g, hfg, hgfix, hgb, hg, hg1⟩ := HSCheminsing.wedge_factor hq hf hab hfb hnf
    have hlt : ∀ x, x < f x := fun x => by
      have := GTilde.sub_one_lt_apply_of_fixed hgfix x
      rw [hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; linarith
    obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψr, hψf, hdev⟩ :=
      exists_gammaLinkCircle_quotient_of_lt_apply (t.vRay i)
        (isCoveringMap_linkCover (t.vRay i) θ).isLocalHomeomorph (hlt b) hf
    have hset : {x : ℝ | x < f x} = univ := Set.eq_univ_of_forall hlt
    have hψu : range ψ = univ := by
      rw [hψr, hset, connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]
    obtain ⟨s₀, hs₀⟩ : b ∈ range ψ := by rw [hψu]; exact mem_univ b
    have hs₁ : ψ (s₀ + 1) = a + 2 := by rw [hψf, hs₀, hfb]
    have hD : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E ψ f :=
      ⟨hE, hψc, hψm, hdev, hψf⟩
    have hW : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsWedgeLink θ a b ρ :=
      ⟨hθ, E, ψ, f, hD, hf, hfb⟩
    have hbK : linkCover (t.vRay i) θ b ∈ K := hcone b ⟨hab.le, le_rfl⟩
    have hρ1 : ρ ≠ 1 := by
      rintro rfl
      exact hnf b ⟨hab.le, le_rfl⟩ (one_smul _ _)
    have hhyp : GTilde.IsHyperbolic g := (isHyperbolic_iff_ne_one_of_lift hp hg hgfix).2 hg1
    have hdown : ∀ x, linkCover (t.vRay i) θ x ∈ dsFutureDirs (t.vRay i) ∪ dsPastDirs (t.vRay i) →
        g x < x := by
      rcases timelike_spacelike_dir hp hρ1 hg hgfix with ⟨h1, -⟩ | ⟨h1, -⟩
      · exfalso; have := h1 b (hKt _ hbK); linarith
      · exact h1
    have htype : (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType (.spacelike false 2) :=
      ⟨θ, hθ, E, ψ, f, hD, hr, by norm_num, g, hgfix, hhyp, hfg, fun s hs => (hdown _ (Or.inl (by
        rw [iPlus_of_deSitter hp] at hs; exact hs))).le⟩
    obtain ⟨hneg, -, hnpos, hnP, -⟩ := GammaLinkCircle.IsWedgeLink.spacelike hW hp hab hnf
      (hKt _ hbK)
    -- the side `i + 1` is crossed
    have hcross : ∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (ψ s) = t.vtxDir' i := by
      obtain ⟨y, hy⟩ := linkCover_surjective (t.vRay i) θ (t.vtxDir' i)
      set n := ⌊(y - a) / 2⌋
      have hn1 : (n : ℝ) ≤ (y - a) / 2 := Int.floor_le _
      have hn2 : (y - a) / 2 < n + 1 := Int.lt_floor_add_one _
      set y' := y + 2 * ((-n : ℤ) : ℝ)
      have hy' : linkCover (t.vRay i) θ y' = t.vtxDir' i := by
        rw [linkCover_add_two_mul, hy]
      have ha : a ≤ y' := by simp only [y']; push_cast; linarith
      have ha2 : y' < a + 2 := by simp only [y']; push_cast; linarith
      have hb : b < y' := by
        by_contra hc
        push Not at hc
        exact hKK' _ (hcone y' ⟨ha, hc⟩) (hy' ▸ hd')
      obtain ⟨s, hs⟩ : y' ∈ range ψ := by rw [hψu]; exact mem_univ _
      refine ⟨s, ⟨?_, ?_⟩, by rw [hs, hy']⟩
      · rw [← hψm.lt_iff_lt, hs, hs₀]; exact hb
      · rw [← hψm.lt_iff_lt, hs, hs₁]; exact ha2
    exact ⟨L, inferInstance, cs, hcs, hL, θ, E, ψ, f, g, ρ, a, b, s₀, hθ, hD, hf, hW, hab, hba, hψu,
      hs₀, hs₁, hfg, hgfix, hhyp, hgb, hends, hcone, hcross, htype, hneg,
      GammaLinkCircle.IsSpacelikeNegative.isPositiveGlue hneg, hnpos, hnP⟩
  rcases lt_or_gt_of_ne hFt with hlt | hlt
  · -- `F t₀ < t₀`: the wedge `[F t₀, t₀]`, glued by `g_i`
    have hno := DSCircles.noFix_of_gt hlt
    refine core (t.gP i) (F t₀) t₀ hlt (by rw [ht₀, hFd]) (fun x hx he => hno x hx
      (DSCircles.fixed_of_linkCover_eq hfix (by rw [hF]; exact he))) (Or.inl ⟨rfl, hFd, ht₀⟩)
      (DSCircles.cone_of_noFix hp hA hF hfix hno hK1 ⟨hlt.le, le_rfl⟩ (ht₀ ▸ hd))
  · -- `t₀ < F t₀`: the wedge `[t₀, F t₀]`, glued by `g_i⁻¹`
    have hno := DSCircles.noFix_of_lt hlt
    refine core (t.gP i)⁻¹ t₀ (F t₀) hlt (by rw [hFd, inv_smul_smul, ht₀]) (fun x hx he => hno x hx
      (DSCircles.fixed_of_linkCover_eq hfix (by
        rw [hF]
        have := congrArg (t.gP i • ·) he
        simp only [smul_inv_smul] at this
        exact this.symm))) (Or.inr ⟨rfl, ht₀, hFd⟩)
      (DSCircles.cone_of_noFix hp hA hF hfix hno hK1 ⟨le_rfl, hlt.le⟩ (ht₀ ▸ hd))

end DSTriangle

/-! ## 6. Every vertex, and the kite -/

namespace DSTriangle

variable (t : DSTriangle)

/-- **The two sides at a vertex lie in one time cone or in opposite ones.** -/
theorem vtx_cone_cases (i : Fin 3) :
    (t.vtxDir i ∈ dsPastDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsPastDirs (t.vRay i)) ∨
    (t.vtxDir i ∈ dsFutureDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsFutureDirs (t.vRay i)) ∨
    (t.vtxDir i ∈ dsPastDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsFutureDirs (t.vRay i)) ∨
    (t.vtxDir i ∈ dsFutureDirs (t.vRay i) ∧ t.vtxDir' i ∈ dsPastDirs (t.vRay i)) := by
  rcases t.vtxDir_timelike i with h1 | h1 <;> rcases t.vtxDir'_timelike i with h2 | h2
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))
  · exact Or.inl ⟨h1, h2⟩

/-- **Every vertex link of the double** (N52 § 1, step (c1)): at every vertex `v_i` of a de Sitter
triangle with time-like sides there is a `(Γ_{v_i}, ℓ(v_i))`-circle developing the doubled wedge
with holonomy `g_i^{±1}`; it is BTZ-like (`.btzFuture` / `.btzPast`, positive in both readings)
when the two sides at `v_i` lie in one time cone, and a space-like singularity of degree `2`,
library-negative and positive of record (`IsPositiveGlue`), when they lie in opposite cones. -/
theorem exists_vertexCircle (i : Fin 3) :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (t.vRay i)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (t.vRay i)) (Link (t.vRay i)))) (hL : IsCircle L)
      (θ : TpHS (t.vRay i) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde)
      (ρ : GammaP (t.vRay i)) (s₀ : ℝ),
      IsOrientedTangent (t.vRay i) θ ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (t.vRay i) θ (f x) = ρ • linkCover (t.vRay i) θ x) ∧
      (ρ = t.gP i ∨ ρ = (t.gP i)⁻¹) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (t.vRay i) θ (D s) = t.vtxDir' i) ∧
      (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsPositiveGlue ∧
      (((GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzFuture ∨
          (GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType .btzPast) ∨
        ((GammaLinkCircle.mk (t.vRay i) cs hcs hL).HasType (.spacelike false 2) ∧
          (GammaLinkCircle.mk (t.vRay i) cs hcs hL).IsSpacelikeNegative)) := by
  have key : (∃ K : Set (Link (t.vRay i)),
      (K = dsPastDirs (t.vRay i) ∨ K = dsFutureDirs (t.vRay i)) ∧
        t.vtxDir i ∈ K ∧ t.vtxDir' i ∈ K) ∨
      (∃ K K' : Set (Link (t.vRay i)),
        ((K = dsPastDirs (t.vRay i) ∧ K' = dsFutureDirs (t.vRay i)) ∨
          (K = dsFutureDirs (t.vRay i) ∧ K' = dsPastDirs (t.vRay i))) ∧
        t.vtxDir i ∈ K ∧ t.vtxDir' i ∈ K') := by
    rcases t.vtx_cone_cases i with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨_, Or.inl rfl, h1, h2⟩
    · exact Or.inl ⟨_, Or.inr rfl, h1, h2⟩
    · exact Or.inr ⟨_, _, Or.inl ⟨rfl, rfl⟩, h1, h2⟩
    · exact Or.inr ⟨_, _, Or.inr ⟨rfl, rfl⟩, h1, h2⟩
  rcases key with ⟨K, hK, hd, hd'⟩ | ⟨K, K', hK, hd, hd'⟩
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, -, -, -, hends, -, hcross, h1, h2,
      -, hglue⟩ := t.exists_vertexCircle_sameCone i hK hd hd'
    refine ⟨L, inferInstance, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, ?_, hcross, hglue,
      Or.inl ?_⟩
    · rcases hends with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    · rcases hK with h | h
      · exact Or.inl (h1 h)
      · exact Or.inr (h2 h)
  · obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, g, ρ, a, b, s₀, hθ, hD, hf, -, -, -, -, -, -, -, -, -,
      -, hends, -, hcross, htype, hneg, hglue, -, -⟩ := t.exists_vertexCircle_oppCone i hK hd hd'
    refine ⟨L, inferInstance, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, ?_, hcross, hglue,
      Or.inr ⟨htype, hneg⟩⟩
    rcases hends with ⟨h, -⟩ | ⟨h, -⟩
    · exact Or.inl h
    · exact Or.inr h

end DSTriangle

/-! ## 7. The kite (N52 § 1–2) -/

/-- The time components of the tangent vectors at the vertices of the kite (N52 § 1): at `p`
both sides point to the past, at `q′` both to the future, at `q` the side `[q, q′]` to the past
and the side `[q, p]` to the future. -/
theorem dsKite_vtxTan_fst :
    (dsKite.vtxTan 0 1).1 = -25 / 32 ∧ (dsKite.vtxTan 0 2).1 = -4 / 3 ∧
      (dsKite.vtxTan 1 2).1 = -133 / 256 ∧ (dsKite.vtxTan 1 0).1 = 125 / 128 ∧
      (dsKite.vtxTan 2 0).1 = 20 / 9 ∧ (dsKite.vtxTan 2 1).1 = 175 / 288 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [DSTriangle.vtxTan, minkB_coords, mink3]

/-- **The time cones of the sides at the three vertices of the kite**: at `p` (`i = 0`) both sides
are past, at `q′` (`i = 2`) both future, at `q` (`i = 1`) the side `i + 2` (toward `q′`) is past
and the side `i + 1` (toward `p`) future. -/
theorem dsKite_vtx_cones :
    (dsKite.vtxDir 0 ∈ dsPastDirs (dsKite.vRay 0) ∧
        dsKite.vtxDir' 0 ∈ dsPastDirs (dsKite.vRay 0)) ∧
      (dsKite.vtxDir 2 ∈ dsFutureDirs (dsKite.vRay 2) ∧
        dsKite.vtxDir' 2 ∈ dsFutureDirs (dsKite.vRay 2)) ∧
      (dsKite.vtxDir 1 ∈ dsPastDirs (dsKite.vRay 1) ∧
        dsKite.vtxDir' 1 ∈ dsFutureDirs (dsKite.vRay 1)) := by
  obtain ⟨h01, h02, h12, h10, h20, h21⟩ := dsKite_vtxTan_fst
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact dsKite.vtx_dirOf_mem_past (i := 0) (j := 0 + 1) (by decide) (by
      rw [show (0 : Fin 3) + 1 = 1 from rfl, h01]; norm_num)
  · exact dsKite.vtx_dirOf_mem_past (i := 0) (j := 0 + 2) (by decide) (by
      rw [show (0 : Fin 3) + 2 = 2 from rfl, h02]; norm_num)
  · exact dsKite.vtx_dirOf_mem_future (i := 2) (j := 2 + 1) (by decide) (by
      rw [show (2 : Fin 3) + 1 = 0 from rfl, h20]; norm_num)
  · exact dsKite.vtx_dirOf_mem_future (i := 2) (j := 2 + 2) (by decide) (by
      rw [show (2 : Fin 3) + 2 = 1 from rfl, h21]; norm_num)
  · exact dsKite.vtx_dirOf_mem_past (i := 1) (j := 1 + 1) (by decide) (by
      rw [show (1 : Fin 3) + 1 = 2 from rfl, h12]; norm_num)
  · exact dsKite.vtx_dirOf_mem_future (i := 1) (j := 1 + 2) (by decide) (by
      rw [show (1 : Fin 3) + 2 = 0 from rfl, h10]; norm_num)

/-- **The link at `p = v₀` of the kite double: a BTZ-like future singularity** (N52 § 1, the printed
black hole of l.2251; `dsKite.vRay 0 = isoBasePt`, `GX.dsKite_vRay_zero`): the circle of
`GX.DSTriangle.exists_vertexCircle_sameCone`, its period in the past cone, of type `.btzFuture`,
positive in both readings. -/
theorem dsKite_linkCircle_p :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (dsKite.vRay 0)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (dsKite.vRay 0)) (Link (dsKite.vRay 0))))
      (hL : IsCircle L) (θ : TpHS (dsKite.vRay 0) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde)
      (ρ : GammaP (dsKite.vRay 0)) (s₀ : ℝ),
      IsOrientedTangent (dsKite.vRay 0) θ ∧
      (GammaLinkCircle.mk (dsKite.vRay 0) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (dsKite.vRay 0) θ (f x) = ρ • linkCover (dsKite.vRay 0) θ x) ∧
      (ρ = dsKite.gP 0 ∨ ρ = (dsKite.gP 0)⁻¹) ∧ GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧
      (∀ s ∈ Icc s₀ (s₀ + 1), linkCover (dsKite.vRay 0) θ (D s) ∈ dsPastDirs (dsKite.vRay 0)) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (dsKite.vRay 0) θ (D s) = dsKite.vtxDir' 0) ∧
      (GammaLinkCircle.mk (dsKite.vRay 0) cs hcs hL).HasType .btzFuture ∧
      (GammaLinkCircle.mk (dsKite.vRay 0) cs hcs hL).IsPositive ∧
      (GammaLinkCircle.mk (dsKite.vRay 0) cs hcs hL).IsPositiveGlue := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.1
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, -, hh, hfix, hends, hcone, hcross, h1, h2,
    hpos, hglue⟩ := dsKite.exists_vertexCircle_sameCone 0 (K := dsPastDirs (dsKite.vRay 0))
      (Or.inl rfl) hd hd'
  refine ⟨L, inferInstance, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, ?_, hh, hfix, hcone, hcross,
    h1 rfl, hpos, hglue⟩
  rcases hends with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **The link at `q′ = v₂` of the kite double: a BTZ-like past singularity** (N52 § 1, the printed
white hole of l.2251): its period in the future cone, of type `.btzPast`, positive in both
readings. -/
theorem dsKite_linkCircle_q' :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (dsKite.vRay 2)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (dsKite.vRay 2)) (Link (dsKite.vRay 2))))
      (hL : IsCircle L) (θ : TpHS (dsKite.vRay 2) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde)
      (ρ : GammaP (dsKite.vRay 2)) (s₀ : ℝ),
      IsOrientedTangent (dsKite.vRay 2) θ ∧
      (GammaLinkCircle.mk (dsKite.vRay 2) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (dsKite.vRay 2) θ (f x) = ρ • linkCover (dsKite.vRay 2) θ x) ∧
      (ρ = dsKite.gP 2 ∨ ρ = (dsKite.gP 2)⁻¹) ∧ GTilde.IsHyperbolic f ∧ (∃ x, f x = x) ∧
      (∀ s ∈ Icc s₀ (s₀ + 1), linkCover (dsKite.vRay 2) θ (D s) ∈ dsFutureDirs (dsKite.vRay 2)) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (dsKite.vRay 2) θ (D s) = dsKite.vtxDir' 2) ∧
      (GammaLinkCircle.mk (dsKite.vRay 2) cs hcs hL).HasType .btzPast ∧
      (GammaLinkCircle.mk (dsKite.vRay 2) cs hcs hL).IsPositive ∧
      (GammaLinkCircle.mk (dsKite.vRay 2) cs hcs hL).IsPositiveGlue := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.2.1
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, -, hh, hfix, hends, hcone, hcross, h1, h2,
    hpos, hglue⟩ := dsKite.exists_vertexCircle_sameCone 2 (K := dsFutureDirs (dsKite.vRay 2))
      (Or.inr rfl) hd hd'
  refine ⟨L, inferInstance, cs, hcs, hL, θ, E, D, f, ρ, s₀, hθ, hD, hf, ?_, hh, hfix, hcone, hcross,
    h2 rfl, hpos, hglue⟩
  rcases hends with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

/-- **The link at `q = v₁` of the kite double: the tachyon** (N52 § 1–2; « a tachyon of positive
mass corresponding to $\bar{q}$ », l.2251): the wedge link of the short past wedge `[a, b]`
between `[q′]` and `g₁ [q′]`, glued by `ρ = g₁^{±1}`, with lifted holonomy `f = δ² g′`, `g′`
hyperbolic with a fixed point; a space-like singularity of degree `2` (`.spacelike false 2`),
**`IsSpacelikeNegative` in the library's convention and `IsPositiveGlue` (positive of record,
DEC-250 (b))**, neither `IsSpacelikePositive` nor `IsPositive`. -/
theorem dsKite_linkCircle_q :
    ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (dsKite.vRay 1)) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP (dsKite.vRay 1)) (Link (dsKite.vRay 1))))
      (hL : IsCircle L) (θ : TpHS (dsKite.vRay 1) ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f g : GTilde)
      (ρ : GammaP (dsKite.vRay 1)) (a b s₀ : ℝ),
      IsOrientedTangent (dsKite.vRay 1) θ ∧
      (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsLiftedDev θ E D f ∧
      (∀ x, linkCover (dsKite.vRay 1) θ (f x) = ρ • linkCover (dsKite.vRay 1) θ x) ∧
      (ρ = dsKite.gP 1 ∨ ρ = (dsKite.gP 1)⁻¹) ∧
      (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsWedgeLink θ a b ρ ∧
      D s₀ = b ∧ D (s₀ + 1) = a + 2 ∧
      f = GTilde.delta ^ (2 : ℤ) * g ∧ (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧
      (∀ x ∈ Icc a b, linkCover (dsKite.vRay 1) θ x ∈ dsPastDirs (dsKite.vRay 1)) ∧
      (∃ s ∈ Ioo s₀ (s₀ + 1), linkCover (dsKite.vRay 1) θ (D s) = dsKite.vtxDir' 1) ∧
      (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).HasType (.spacelike false 2) ∧
      (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsSpacelikeNegative ∧
      (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsPositiveGlue ∧
      ¬ (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsSpacelikePositive ∧
      ¬ (GammaLinkCircle.mk (dsKite.vRay 1) cs hcs hL).IsPositive := by
  obtain ⟨hd, hd'⟩ := dsKite_vtx_cones.2.2
  obtain ⟨L, _, cs, hcs, hL, θ, E, D, f, g, ρ, a, b, s₀, hθ, hD, hf, hW, -, -, -, hs₀, hs₁, hfg,
    hgfix, hhyp, -, hends, hcone, hcross, htype, hneg, hglue, hnpos, hnP⟩ :=
    dsKite.exists_vertexCircle_oppCone 1 (K := dsPastDirs (dsKite.vRay 1))
      (K' := dsFutureDirs (dsKite.vRay 1)) (Or.inl ⟨rfl, rfl⟩) hd hd'
  refine ⟨L, inferInstance, cs, hcs, hL, θ, E, D, f, g, ρ, a, b, s₀, hθ, hD, hf, ?_, hW, hs₀, hs₁,
    hfg, hgfix, hhyp, hcone, hcross, htype, hneg, hglue, hnpos, hnP⟩
  rcases hends with ⟨h, -⟩ | ⟨h, -⟩
  · exact Or.inl h
  · exact Or.inr h

end GX
