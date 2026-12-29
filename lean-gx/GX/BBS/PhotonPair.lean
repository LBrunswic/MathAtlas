import GX.BBS.GottBlackHole

/-!
# A sphere with two light-like particles and a future BTZ-like point: the double of the triangle of `HS²` with one vertex in `dS²` and two on `∂ℍ²₋`

Research target `T-bbs-photon-pair-sphere` (`roadmap/roadmap.toml`); `papers/bbs/NOTES-3+1.md` N76 § 3. **No label is marked**: there is no printed statement, and no row of the ledger closes. 0 `sorry`, standard axioms only.

> the creation of a BTZ black-hole by a pair of light-like particles, or by a pair of massive particles (`colI_v1.tex` l.1398)

The pair of massive particles is `GX.GottHole.HoleTriangle` (`GX.BBS.GottBlackHole`). This file gives an HS-sphere for a light-like pair: a surface, the link of a point. No spacetime is built here, no collision is stated, and nothing is claimed about the spacetimes that the text reports.

## The surface

`PhotonTriangle`: a triangle with `v₀ ∈ dS²`, `v₁, v₂` past light-like, `⟨v₀, v₁⟩ > 0`, `⟨v₀, v₂⟩ > 0`. `Σ = T.double` (`GX.HSTri.SideTriangle.double`), a structure on `𝕊²` singular at the three vertices.

## Main declarations (namespace `GX.PhotonPair`)

* **The sphere**, for every `T`: `PhotonTriangle.sphere`. `Σ` is a closed causal singular HS-surface, `≃ₜ 𝕊²`, with exactly three singular points: `v₁`, `v₂`, light-like of degree `2` (type `.lightlike false false 2`, so past), and `v₀`, future BTZ-like. `ℍ²₋(Σ)` is `{y | Q(foldV y) < 0}`, not empty, without singular point; `ℍ²₊(Σ)` is empty.
* **The signs.** At `v₁` and `v₂`, and for `Σ`: `IsPositiveGlue`, the gluing-map convention, holds; `IsPositive`, the holonomy convention, fails. Which of the two is the sign, and the « positive mass », of the text is OQ-179; nothing here presumes its answer.
* **The same kind of particle as the photon lines of `GX.BBS.AdSPhotonLine`**: a wedge is taken out, the degree is `2`, the two signs are the same. There the line is read at a future point, type `.lightlike true false 2`; here the point is past, and the type is the antipode of that one (`GX.LinkType.antipode`), so the type of line is the same. That the links here satisfy `GX.GammaLinkCircle.IsPhotonLineLink`, which asks for a future point and a chart of `ũAdS₃`, is not stated.
* **The light-like vertex**, for any `SideTriangle`: `exists_link_lightlike`. If `v_i` is light-like and the ends of its two sides are on the two sides of `v_i^⊥`, `v_i` is an apex of the double with a link of type `.lightlike b false 2`, `b` the time sign of `v_i`, with the two signs above.
* **The two cases**: `gram_of_null`, `⟨n_j, n_j'⟩ = 1` in this case, `−1` if the two ends are on one side of `v_i^⊥`. `other_sign`: if this side is the time-like one, `⟨v_i, ·⟩ < 0`, every direction of the triangle at `v_i` goes inside `ℍ²`.
* **The triangles that exist**: `exists_of_vertices`, every `v₀ ∈ dS²`, `v₁, v₂` past light-like and not proportional, with the two products `> 0`; independence follows.
* **The instance**: `pair`, `pair_sphere`: `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)`, all the hypotheses and all the conclusions at once.

## The proof

The new piece is the polar chart at a light-like vertex. It uses the barycentric coordinates of the double, so it needs no small radius.

* **The link** (`Corner`, `Corner.exists_sweep`). In the basis `([v_j'], [v_j])` of `T_p HS²`, `σ_j v_j = −v_j − κ v_j'` with `κ > 0` (`exists_kappa`, where the hypothesis on the two sides is used). The doubled wedge is the arc `[b, 1/2]` of the circle of directions, `b = −1/2 − arctan κ / π`; the arc left out `[−3/2, b]` has no direction fixed by the gluing `σ_j' σ_j` (`left_out`, `minkB_eq_zero_of_fixed`). So the link is a wedge link (`GX.GammaLinkCircle.IsWedgeLink`), and `GX.GammaLinkCircle.IsWedgeLink.lightlike` gives the signs.
* **The chart** (`Corner.Sweep.isApexLink`). The lift `w(s)` of the developing map is chosen so that its fold is on the segment `[v_j', v_j]`. Then `[s, τ] ↦ cos τ v_i + sin τ φ(s)`, on the copy of `s`, is an HS-isomorphism of `{ht < π/2}` in `𝔢(L)` onto the double less the side `i`: the side chart `j` reads the whole turn less the seam, the side chart `j'` reads the seam.
* **`v₀`** is the vertex of `GX.GottHole.IsNormal`, as for two massive particles. **Causality**: `GX.GottHole.no_ccc_double`, and no degree `≥ 4`.

## Hypothesis checklist

| the target | here |
|---|---|
| (a) « every such `v₀, v₁, v₂` with `v₁, v₂` not proportional » | ✓ `exists_of_vertices` |
| (b) `IsApexLink (vertex i) C`, `HasType (.lightlike b false 2)` | ✓ `PhotonTriangle.isApexLink`, `b = false` |
| (b) both signs, `IsPositiveGlue` and not `IsPositive` | ✓ the same, and `isPositiveGlue`, `neg_isPositive` for `Σ` |
| (b) the hypothesis `⟨v₀, v_i⟩ > 0` is used, the other sign said | ✓ `neg₁`, `neg₂`; `other_sign` |
| (c) `IsBTZOfSign T.double true (vertex 0)` | ✓ `btzFuture` |
| (d) `IsSingularHSSurface`, `IsClosedCausalHSSurface`, the three vertices | ✓ `isSingularHSSurface`, `surface`, `sphere` |
| (e) `hypPart false`, without singular point; `hypPart true = ∅` | ✓ `hypPart_false`, `disjoint_sing`, `hypPart_true` |

## SCOPE (disclosed)

* **(a) The other sign.** If `⟨v₀, v_i⟩ < 0`, `other_sign` applies, since `⟨v₁, v₂⟩ < 0`: every direction of the triangle at `v_i` enters `ℍ²₋`, and none is light-like. By hand, not proved: `v_i` is then a past cuspidal point (`.cuspidal false`), the end of a cusp of `ℍ²₋(Σ)`, and not a light-like particle; it is not of the type `.extremeBTZ false`, whose directions enter `dS²`.
* **(b) Not here, but in `GX.BBS.PhotonPairHole`**: that `ℍ²₋(Σ)` is a disc, the hole, the circle of photons through `v₁`, `v₂`, the spacetime `e(Σ)` (`PhotonTriangle.whole_plane`, `hole`, `collision`); and in `GX.BBS.PhotonThreeLines` an extension of it with a closed time-like curve (`PhotonTriangle.three_lines`). `ℍ²₋(Σ)` is two half-planes glued along `]v₁, v₂[`, a whole `ℍ²`. So from its side the circle of photons develops onto `ℝP̃¹`, and the hypothesis « not onto » of `GX.BlackHole.black_hole` fails, unlike for two massive particles.
* **(c)** A light-like vector has no preferred scale: `v₁`, `v₂` enter by their rays, and the scale of the vectors changes the barycentric coordinates only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `gram_lt`, `exists_isNormal`, the hyperbolic parts and `exists_of_vertices` follow `GX.BBS.GottBlackHole`.
-/

noncomputable section

open Set Filter Topology Real GX.HSTri GX.HSCheminsing

namespace GX.PhotonPair

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

open Causal.Flat

/-! ## 1. Two vectors and the circle of directions -/

section Frame

variable {p : HS 2} {A B : 𝕄}

theorem tpMk_comb_ne (hv : vol3 p A B ≠ 0) {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : tpMk p (a • A + b • B) ≠ 0 := by
  intro h0
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
  have e1 : vol3 p A (a • A + b • B) = b * vol3 p A B := by rw [vol3_eq, vol3_eq]; simp; ring
  have e2 : vol3 p (a • A + b • B) B = a * vol3 p A B := by rw [vol3_eq, vol3_eq]; simp; ring
  have z1 : vol3 p A (c • (p : 𝕄)) = 0 := by rw [vol3_eq]; simp; ring
  have z2 : vol3 p (c • (p : 𝕄)) B = 0 := by rw [vol3_eq]; simp; ring
  rw [hc, z1] at e1
  rw [hc, z2] at e2
  rcases h with h | h
  · exact (mul_ne_zero h hv) e2.symm
  · exact (mul_ne_zero h hv) e1.symm

theorem dirOf_smul {c : ℝ} (hc : 0 < c) {w : 𝕄} (hw : tpMk p w ≠ 0) : dirOf p (c • w) = dirOf p w := by
  have e : tpMk p (c • w) = c • tpMk p w := Submodule.Quotient.mk_smul _ _ _
  rw [dirOf, dirOf, e, rayNormalize_smul_of_pos _ hw hc]

theorem dirOf_congr {v w : 𝕄} (h : tpMk p v = tpMk p w) : dirOf p v = dirOf p w := by rw [dirOf, dirOf, h]

/-- **An oriented identification `T_p HS² ≃ ℂ` that sends `[A]` to `1` and `[B]` to `i`**, for a direct basis `(p, A, B)`. -/
theorem exists_frame (hv : 0 < vol3 p A B) : ∃ θ : TpHS p ≃ₗ[ℝ] ℂ, IsOrientedTangent p θ ∧
    ∀ t, linkCover p θ t = dirOf p (cos (π * t) • A + sin (π * t) • B) := by
  let f : ℂ →ₗ[ℝ] TpHS p := Complex.reLm.smulRight (tpMk p A) + Complex.imLm.smulRight (tpMk p B)
  have hf : ∀ z : ℂ, f z = tpMk p (z.re • A + z.im • B) := fun z => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    by_contra hne
    refine tpMk_comb_ne (p := p) hv.ne' (a := z.re) (b := z.im) ?_ hz
    by_contra hc
    push Not at hc
    exact hne (Complex.ext hc.1 hc.2)
  let e : ℂ ≃ₗ[ℝ] TpHS p := LinearMap.linearEquivOfInjective f hinj (by rw [finrank_tpHS, Complex.finrank_real_complex])
  have he : ∀ z, e z = f z := fun z => rfl
  have h1 : tpMk p A = e.symm.symm 1 := by
    rw [LinearEquiv.symm_symm, he, hf]; simp
  have h2 : tpMk p B = e.symm.symm Complex.I := by
    rw [LinearEquiv.symm_symm, he, hf]; simp
  refine ⟨e.symm, fun w₁ w₂ a b => ?_, fun t => ?_⟩
  · rw [vol3_eq_of_mk_eq p (a.trans h1.symm) (b.trans h2.symm)]; exact hv
  · obtain ⟨k, hk, H⟩ := CutGlue.exists_tpMk_linkCover e.symm h1 h2 t
    rw [← dirOf_eq p H.symm]
    refine dirOf_smul hk (tpMk_comb_ne hv.ne' ?_)
    by_contra hc
    push Not at hc
    have := sin_sq_add_cos_sq (π * t)
    rw [hc.1, hc.2] at this
    norm_num at this

end Frame

/-! ## 2. The corner of a triangle at a light-like vertex -/

/-- **A light-like vertex `v_i`, with its two sides `j`, `j'`**, the ends of the sides on the two sides of the light-like plane `v_i^⊥`; `(v_i, v_j', v_j)` is direct. -/
structure Corner (t : SideTriangle) (i j j' : Fin 3) : Prop where
  hj : i ≠ j
  hj' : i ≠ j'
  hjj' : j ≠ j'
  null : Causal.Flat.minkQ (t.v i) = 0
  vol : 0 < vol3 (t.v i) (t.v j') (t.v j)
  neg : minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j) < 0

namespace Corner

variable {t : SideTriangle} {i j j' : Fin 3}

theorem v_ne_zero (t : SideTriangle) (i : Fin 3) : t.v i ≠ 0 := fun h => by
  have := t.inside i
  rw [h, minkB_zero_right] at this
  exact lt_irrefl _ this

/-- The vertex, as a point of `HS²`. -/
def vRay (t : SideTriangle) (i : Fin 3) : HS 2 := DSTriangle.ray (t.v i)

theorem coe_vRay : (vRay t i : 𝕄) = ‖t.v i‖⁻¹ • t.v i := DSTriangle.coe_ray (v_ne_zero t i)

theorem norm_pos : 0 < ‖t.v i‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (v_ne_zero t i))

theorem σ_v {k : Fin 3} (h : k ≠ i) : t.σ k (t.v i) = t.v i := t.σ_of_minkB_eq_zero (t.orth i k h)

theorem σ_vRay {k : Fin 3} (h : k ≠ i) : t.σ k (vRay t i : 𝕄) = vRay t i := by rw [coe_vRay, map_smul, σ_v h]

/-- The holonomy `σ_j' σ_j`, in the stabiliser of the vertex. -/
def hol (h : Corner t i j j') : GammaP (vRay t i) := ⟨t.chg j j', by
  show t.σ j' (t.σ j (vRay t i : 𝕄)) = vRay t i
  rw [σ_vRay h.hj.symm, σ_vRay h.hj'.symm]⟩

variable (h : Corner t i j j')

theorem hol_apply (x : 𝕄) : ((h.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) x = t.σ j' (t.σ j x) := rfl

include h

theorem vol_ray : 0 < vol3 (vRay t i) (t.v j') (t.v j) := by
  have e : vol3 (vRay t i) (t.v j') (t.v j) = ‖t.v i‖⁻¹ * vol3 (t.v i) (t.v j') (t.v j) := by
    rw [coe_vRay, vol3_eq, vol3_eq]; simp; ring
  rw [e]; exact mul_pos norm_pos h.vol

theorem sum_eq (z : 𝕄) : z = t.μ i z • t.v i + (t.μ j' z • t.v j' + t.μ j z • t.v j) := by
  refine t.ext_μ fun l => ?_
  have k : ∀ a b : Fin 3, a ≠ b → t.μ a (t.v b) = 0 := fun a b hab => t.μ_eq_zero_iff.2 (t.orth b a hab)
  have k1 : ∀ a : Fin 3, t.μ a (t.v a) = 1 := fun a => div_self (t.inside a).ne'
  have add : ∀ x y : 𝕄, t.μ l (x + y) = t.μ l x + t.μ l y := fun x y => by
    rw [SideTriangle.μ, SideTriangle.μ, SideTriangle.μ, minkB_add_right, add_div]
  rw [add, add, t.μ_smul, t.μ_smul, t.μ_smul]
  rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
  · rw [k1, k _ _ h.hj, k _ _ h.hj']; ring
  · rw [k1, k _ _ h.hj.symm, k _ _ h.hjj']; ring
  · rw [k1, k _ _ h.hj'.symm, k _ _ h.hjj'.symm]; ring

omit h in
theorem μ_σ_self (t : SideTriangle) (j : Fin 3) (z : 𝕄) : t.μ j (t.σ j z) = -t.μ j z := by
  rw [SideTriangle.μ, t.minkB_n_σ, neg_div]; rfl

/-- **The mirror of `v_j` in the side `j`**, modulo the vertex: `σ_j v_j = −v_j − κ v_j'`, `κ > 0`. This is where the two ends of the sides are on the two sides of the light-like plane. -/
theorem exists_kappa : ∃ κ m : ℝ, 0 < κ ∧ t.σ j (t.v j) = -t.v j - κ • t.v j' + m • t.v i ∧
    κ * minkB (t.v i) (t.v j') = -2 * minkB (t.v i) (t.v j) := by
  have e := h.sum_eq (t.σ j (t.v j))
  rw [μ_σ_self, show t.μ j (t.v j) = 1 from div_self (t.inside j).ne'] at e
  have hB : minkB (t.v i) (t.σ j (t.v j)) = minkB (t.v i) (t.v j) := by
    conv_lhs => rw [← σ_v (t := t) (i := i) h.hj.symm]
    exact minkB_minkRefl _ _ _
  rw [e, minkB_add_right, minkB_add_right, minkB_smul_right, minkB_smul_right, minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, h.null] at hB
  set c := t.μ j' (t.σ j (t.v j))
  have hk : -c * minkB (t.v i) (t.v j') = -2 * minkB (t.v i) (t.v j) := by linarith
  refine ⟨-c, t.μ i (t.σ j (t.v j)), ?_, ?_, hk⟩
  · have hn := h.neg
    by_contra hc
    push Not at hc
    have h1 : 0 ≤ -c * minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j') * 0 + (-(-c)) * minkB (t.v i) (t.v j') ^ 2 :=  by
      have := mul_nonneg (neg_nonneg.2 hc) (sq_nonneg (minkB (t.v i) (t.v j')))
      linarith
    have h2 : (-c * minkB (t.v i) (t.v j')) * minkB (t.v i) (t.v j') = -2 * (minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j)) := by rw [hk]; ring
    nlinarith
  · conv_lhs => rw [e]
    module

/-- **The gluing fixes only light-like directions.** -/
theorem minkB_eq_zero_of_fixed {X : 𝕄} (hX : tpMk (vRay t i) X ≠ 0) (hf : h.hol • dirOf (vRay t i) X = dirOf (vRay t i) X) :
    minkB (t.v i) X = 0 := by
  by_contra hne
  rw [← dirOf_gammaP _ _ hX, h.hol_apply] at hf
  set Y := t.σ j' (t.σ j X) with hY
  have hY0 : tpMk (vRay t i) Y ≠ 0 := tpMk_gammaP_ne_zero h.hol hX
  -- `Y = c X + m v_i`
  have e1 := congrArg (fun u : Link (vRay t i) => (u : TpHS (vRay t i))) hf
  simp only [coe_dirOf _ hY0, coe_dirOf _ hX] at e1
  have n1 : 0 < ‖tpMk (vRay t i) Y‖ := norm_pos_iff.2 hY0
  have n2 : 0 < ‖tpMk (vRay t i) X‖ := norm_pos_iff.2 hX
  set c := ‖tpMk (vRay t i) Y‖ * ‖tpMk (vRay t i) X‖⁻¹ with hc
  have e2 : tpMk (vRay t i) Y = tpMk (vRay t i) (c • X) := by
    have : tpMk (vRay t i) (c • X) = c • tpMk (vRay t i) X := Submodule.Quotient.mk_smul _ _ _
    rw [this, hc, mul_smul, ← e1, smul_smul, mul_inv_cancel₀ n1.ne', one_smul]
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff _).1 e2
  rw [coe_vRay, smul_smul] at hm
  set m' := m * ‖t.v i‖⁻¹
  have hiso : ∀ u w : 𝕄, minkB (t.σ j' (t.σ j u)) (t.σ j' (t.σ j w)) = minkB u w := fun u w => by
    rw [show t.σ j' = minkRefl _ (t.unit j') from rfl, minkB_minkRefl, show t.σ j = minkRefl _ (t.unit j) from rfl, minkB_minkRefl]
  have b1 : minkB (t.v i) Y = minkB (t.v i) X := by
    conv_lhs => rw [← σ_v (t := t) (i := i) h.hj'.symm]
    nth_rewrite 1 [← σ_v (t := t) (i := i) h.hj.symm]
    exact hiso _ _
  have q0 : minkB (t.v i) (t.v i) = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h.null
  have hc1 : c = 1 := by
    rw [hm, minkB_add_right, minkB_smul_right, minkB_smul_right, q0, mul_zero, add_zero] at b1
    exact mul_right_cancel₀ hne (by rw [b1, one_mul])
  rw [hc1, one_smul] at hm
  have b2 := hiso X X
  rw [← hY, hm, minkB_add_left, minkB_add_right, minkB_add_right, minkB_smul_left, minkB_smul_left, minkB_smul_right, minkB_smul_right, q0, minkB_comm X (t.v i)] at b2
  have hm0 : m' = 0 := by
    have : m' * minkB (t.v i) X = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hne
  rw [hm0, zero_smul, add_zero] at hm
  -- `σ_j X = σ_j' X`
  have b3 : t.σ j X = t.σ j' X := by rw [← t.σ_σ j' (t.σ j X), ← hY, hm]
  rw [t.σ_apply, t.σ_apply] at b3
  have b4 : minkB (t.n j) X • t.n j = minkB (t.n j') X • t.n j' := by
    have : (2 : ℝ) • (minkB (t.n j) X • t.n j) = (2 : ℝ) • (minkB (t.n j') X • t.n j') := by
      rw [smul_smul, smul_smul]; exact sub_right_injective b3
    exact smul_right_injective _ (two_ne_zero) this
  have b5 := congrArg (fun z => minkB z (t.v j)) b4
  simp only [minkB_smul_left, t.orth j j' h.hjj'.symm, mul_zero] at b5
  have c1 := (mul_eq_zero.1 b5).resolve_right (t.inside j).ne'
  have b6 := congrArg (fun z => minkB z (t.v j')) b4
  simp only [minkB_smul_left, t.orth j' j h.hjj', mul_zero] at b6
  have c2 := (mul_eq_zero.1 b6.symm).resolve_right (t.inside j').ne'
  have := h.sum_eq X
  rw [t.μ_eq_zero_iff.2 c1, t.μ_eq_zero_iff.2 c2, zero_smul, zero_smul, add_zero, add_zero] at this
  rw [this, minkB_smul_right, q0, mul_zero] at hne
  exact hne rfl

end Corner

/-! ## 3. Functions with a prescribed period -/

/-- **A continuous map on `[s₀, s₀ + 1]` with `r (s₀ + 1) = G (r s₀)` extends to `ℝ`** with `v (s + 1) = G (v s)`. -/
theorem exists_ext {X : Type*} [TopologicalSpace X] (G : X ≃ₜ X) {r : ℝ → X} {s₀ : ℝ} (hr : ContinuousOn r (Icc s₀ (s₀ + 1)))
    (h : r (s₀ + 1) = G (r s₀)) : ∃ v : ℝ → X, Continuous v ∧ (∀ s, v (s + 1) = G (v s)) ∧ ∀ s ∈ Icc s₀ (s₀ + 1), v s = r s := by
  let v : ℝ → X := fun s => (G ^ ⌊s - s₀⌋) (r (s - ⌊s - s₀⌋))
  have hz : ∀ (k : ℤ) (x : X), (G ^ (k + 1)) x = (G ^ k) (G x) := fun k x => by rw [zpow_add_one]; rfl
  have key : ∀ k : ℤ, ∀ s ∈ Icc (s₀ + k) (s₀ + k + 1), v s = (G ^ k) (r (s - k)) := fun k s hs => by
    rcases hs.2.lt_or_eq with h1 | h1
    · have : ⌊s - s₀⌋ = k := Int.floor_eq_iff.2 ⟨by linarith [hs.1], by linarith⟩
      show (G ^ ⌊s - s₀⌋) (r (s - ⌊s - s₀⌋)) = _
      rw [this]
    · have : ⌊s - s₀⌋ = k + 1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩
      show (G ^ ⌊s - s₀⌋) (r (s - ⌊s - s₀⌋)) = _
      rw [this, hz, show s - ((k + 1 : ℤ) : ℝ) = s₀ by push_cast; linarith, ← h, show s - (k : ℝ) = s₀ + 1 by linarith]
  refine ⟨v, ?_, fun s => ?_, fun s hs => ?_⟩
  · have hlf : LocallyFinite fun k : ℤ => Icc (s₀ + (k : ℝ)) (s₀ + k + 1) := fun s => by
      refine ⟨Metric.ball s 1, Metric.ball_mem_nhds s one_pos, (finite_int_near (s - s₀) 2).subset ?_⟩
      rintro k ⟨x, hx, hx'⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx'
      show |(k : ℝ) - (s - s₀)| < 2
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
    refine hlf.continuous (iUnion_eq_univ_iff.2 fun s => ⟨⌊s - s₀⌋, ?_⟩) (fun k => isClosed_Icc) fun k => ?_
    · exact ⟨by linarith [Int.floor_le (s - s₀)], by linarith [Int.lt_floor_add_one (s - s₀)]⟩
    · refine ContinuousOn.congr ?_ (key k)
      refine (G ^ k).continuous.comp_continuousOn (hr.comp (continuous_id.sub continuous_const).continuousOn fun s hs => ?_)
      exact ⟨show s₀ ≤ s - k by linarith [hs.1], show s - k ≤ s₀ + 1 by linarith [hs.2]⟩
  · show (G ^ ⌊s + 1 - s₀⌋) (r (s + 1 - ⌊s + 1 - s₀⌋)) = G ((G ^ ⌊s - s₀⌋) (r (s - ⌊s - s₀⌋)))
    rw [show s + 1 - s₀ = s - s₀ + 1 by ring, Int.floor_add_one, show s + 1 - ((⌊s - s₀⌋ + 1 : ℤ) : ℝ) = s - ⌊s - s₀⌋ by push_cast; ring,
      add_comm, zpow_one_add]
    rfl
  · have := key 0 s (by simpa using hs)
    simpa using this

/-! ## 4. The doubled wedge, swept by an arc -/

/-- The start of the arc: the direction of `σ_j v_j`, in the basis `(v_j', v_j)`. -/
def bb (κ : ℝ) : ℝ := -1 / 2 - arctan κ / π

/-- The coordinates of the fold of the direction at `x`, before normalisation. -/
def c₁ (κ x : ℝ) : ℝ := cos (π * x) - κ * min (sin (π * x)) 0

def c₂ (x : ℝ) : ℝ := |sin (π * x)|

section Arc

variable {κ : ℝ} (hκ : 0 < κ)

theorem pi_mul_bb : π * bb κ = -(π / 2) - arctan κ := by rw [bb]; field_simp

include hκ

theorem bb_mem : bb κ ∈ Ioo (-1 : ℝ) (-1 / 2) := by
  have h1 := arctan_pos.2 hκ
  have h2 := arctan_lt_pi_div_two κ
  have e := pi_mul_bb (κ := κ)
  constructor
  · by_contra hc
    push Not at hc
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left hc pi_pos.le]
  · by_contra hc
    push Not at hc
    nlinarith [pi_pos, mul_le_mul_of_nonneg_left hc pi_pos.le]

omit hκ in
/-- `cos y − κ sin y = cos (y + arctan κ) / cos (arctan κ)`. -/
theorem cos_sub_mul (y : ℝ) : cos y - κ * sin y = cos (y + arctan κ) / cos (arctan κ) := by
  have hC := cos_arctan_pos κ
  have eT : sin (arctan κ) = κ * cos (arctan κ) := by rw [← tan_mul_cos hC.ne', tan_arctan]
  rw [cos_add, eT]; field_simp

theorem sin_nonpos_of {x : ℝ} (h0 : bb κ ≤ x) (h1 : x ≤ 0) : sin (π * x) ≤ 0 :=
  sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos pi_pos.le h1) (by nlinarith [(bb_mem hκ).1, pi_pos])

theorem sin_neg_of {x : ℝ} (h0 : bb κ ≤ x) (h1 : x < 0) : sin (π * x) < 0 :=
  sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg pi_pos h1) (by nlinarith [(bb_mem hκ).1, pi_pos])

omit hκ in
theorem sin_pos_of {x : ℝ} (h0 : 0 < x) (h1 : x ≤ 1 / 2) : 0 < sin (π * x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (by nlinarith [pi_pos])

omit hκ in
theorem c₁_of_nonneg {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 2) : c₁ κ x = cos (π * x) ∧ c₂ x = sin (π * x) := by
  have : 0 ≤ sin (π * x) := by
    rcases h0.lt_or_eq with h | h
    · exact (sin_pos_of h h1).le
    · rw [← h, mul_zero, sin_zero]
  exact ⟨by rw [c₁, min_eq_right this]; ring, abs_of_nonneg this⟩

theorem c₁_of_nonpos {x : ℝ} (h0 : bb κ ≤ x) (h1 : x ≤ 0) : c₁ κ x = cos (π * x) - κ * sin (π * x) ∧ c₂ x = -sin (π * x) := by
  have := sin_nonpos_of hκ h0 h1
  exact ⟨by rw [c₁, min_eq_left this], abs_of_nonpos this⟩

theorem c₁_pos {x : ℝ} (hx : x ∈ Ioo (bb κ) (1 / 2)) : 0 < c₁ κ x := by
  rcases le_total 0 x with h | h
  · rw [(c₁_of_nonneg h hx.2.le).1]
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos, hx.2]⟩
  · rw [(c₁_of_nonpos hκ hx.1.le h).1, cos_sub_mul]
    refine div_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩) (cos_arctan_pos κ)
    · have := mul_lt_mul_of_pos_left hx.1 pi_pos
      rw [pi_mul_bb] at this; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos pi_pos.le h
      linarith [arctan_lt_pi_div_two κ]

theorem c₁_bb : c₁ κ (bb κ) = 0 := by
  rw [(c₁_of_nonpos hκ le_rfl (by linarith [(bb_mem hκ).2])).1, cos_sub_mul, pi_mul_bb, show -(π / 2) - arctan κ + arctan κ = -(π / 2) by ring,
    cos_neg, cos_pi_div_two, zero_div]

omit hκ in
theorem c₁_half : c₁ κ (1 / 2) = 0 ∧ c₂ (1 / 2) = 1 := by
  obtain ⟨a, b⟩ := c₁_of_nonneg (κ := κ) (x := 1 / 2) (by norm_num) le_rfl
  rw [a, b, show π * (1 / 2) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two]; exact ⟨rfl, rfl⟩

theorem c₂_pos {x : ℝ} (hx : x ∈ Icc (bb κ) (1 / 2)) (h0 : x ≠ 0) : 0 < c₂ x := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact abs_pos.2 (sin_neg_of hκ hx.1 h).ne
  · exact abs_pos.2 (sin_pos_of h hx.2).ne'

omit hκ in
theorem c₂_nonneg (x : ℝ) : 0 ≤ c₂ x := abs_nonneg _

omit hκ in
theorem c₂_zero : c₂ 0 = 0 := by simp [c₂]

theorem c₁_nonneg {x : ℝ} (hx : x ∈ Icc (bb κ) (1 / 2)) : 0 ≤ c₁ κ x := by
  rcases hx.1.lt_or_eq with h | h
  · rcases hx.2.lt_or_eq with h' | h'
    · exact (c₁_pos hκ ⟨h, h'⟩).le
    · rw [h', c₁_half.1]
  · rw [← h, c₁_bb hκ]

theorem sum_pos {x : ℝ} (hx : x ∈ Icc (bb κ) (1 / 2)) : 0 < c₁ κ x + c₂ x := by
  by_cases h0 : x = 0
  · subst h0
    have := c₁_pos hκ (x := 0) ⟨by linarith [(bb_mem hκ).2], by norm_num⟩
    linarith [c₂_nonneg 0]
  · linarith [c₁_nonneg hκ hx, c₂_pos hκ hx h0]

omit hκ in
theorem continuous_c₁ : Continuous (c₁ κ) := by unfold c₁; fun_prop

omit hκ in
theorem continuous_c₂ : Continuous c₂ := by unfold c₂; fun_prop

/-- On `[−3/2, b]`, the arc left out, `β_B sin − (2/κ) β_B cos ≠ 0`: no direction is light-like. -/
theorem left_out {x : ℝ} (hx : x ∈ Icc (-3 / 2) (bb κ)) : κ * sin (π * x) - 2 * cos (π * x) > 0 := by
  have hb := bb_mem hκ
  rcases le_total x (-1) with h | h
  · have e1 : sin (π * x) = -sin (π * (x + 1)) := by rw [mul_add, mul_one, sin_add_pi, neg_neg]
    have e2 : cos (π * x) = -cos (π * (x + 1)) := by rw [mul_add, mul_one, cos_add_pi, neg_neg]
    have h1 : sin (π * (x + 1)) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le (by nlinarith [pi_pos]) (by nlinarith [pi_pos, hx.1])
    have h2 : 0 ≤ cos (π * (x + 1)) := cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hx.1], by nlinarith [pi_pos]⟩
    have h3 := sin_sq_add_cos_sq (π * (x + 1))
    rw [e1, e2]
    have h4 : 0 ≤ κ * -sin (π * (x + 1)) := mul_nonneg hκ.le (by linarith)
    rcases h2.lt_or_eq with h5 | h5
    · linarith
    · rcases h1.lt_or_eq with h6 | h6
      · have := mul_pos hκ (neg_pos.2 h6); linarith
      · rw [← h5, h6] at h3; norm_num at h3
  · have h1 : cos (π * x) < 0 := by
      have : cos (π * x) = -cos (π * x + π) := by rw [cos_add_pi, neg_neg]
      rw [this, neg_lt_zero]
      exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos, hb.2, hx.2]⟩
    have h2 : cos (π * x) - κ * sin (π * x) ≤ 0 := by
      rw [cos_sub_mul]
      refine div_nonpos_of_nonpos_of_nonneg ?_ (cos_arctan_pos κ).le
      have e : cos (π * x + arctan κ) = -cos (π * x + arctan κ + π) := by rw [cos_add_pi, neg_neg]
      rw [e, neg_nonpos]
      have h3 := mul_le_mul_of_nonneg_left hx.2 pi_pos.le
      rw [pi_mul_bb] at h3
      exact cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, arctan_pos.2 hκ], by linarith⟩
    linarith

end Arc

/-! ## 5. The link of a light-like vertex -/

namespace Corner

variable {t : SideTriangle} {i j j' : Fin 3}

/-- The fold of the direction at `x`, on the segment `[v_j', v_j]`. -/
def fv (t : SideTriangle) (j j' : Fin 3) (κ x : ℝ) : 𝕄 :=
  (c₁ κ x / (c₁ κ x + c₂ x)) • t.v j' + (c₂ x / (c₁ κ x + c₂ x)) • t.v j

/-- The direction at `x`: the fold on the upper copy, its mirror in the side `j` on the lower one. -/
def rv (t : SideTriangle) (j j' : Fin 3) (κ x : ℝ) : 𝕄 := if 0 ≤ x then fv t j j' κ x else t.σ j (fv t j j' κ x)

variable (h : Corner t i j j')

include h

theorem μ_comb (a b : ℝ) : t.μ i (a • t.v j' + b • t.v j) = 0 ∧ t.μ j' (a • t.v j' + b • t.v j) = a ∧ t.μ j (a • t.v j' + b • t.v j) = b := by
  have k : ∀ a b : Fin 3, a ≠ b → t.μ a (t.v b) = 0 := fun a b hab => t.μ_eq_zero_iff.2 (t.orth b a hab)
  have k1 : ∀ a : Fin 3, t.μ a (t.v a) = 1 := fun a => div_self (t.inside a).ne'
  have add : ∀ l, ∀ x y : 𝕄, t.μ l (x + y) = t.μ l x + t.μ l y := fun l x y => by
    rw [SideTriangle.μ, SideTriangle.μ, SideTriangle.μ, minkB_add_right, add_div]
  refine ⟨?_, ?_, ?_⟩ <;> rw [add, t.μ_smul, t.μ_smul]
  · rw [k _ _ h.hj, k _ _ h.hj']; ring
  · rw [k1, k _ _ h.hjj'.symm]; ring
  · rw [k1, k _ _ h.hjj']; ring

theorem tot_eq (z : 𝕄) : t.tot z = t.μ i z + (t.μ j' z + t.μ j z) := by
  rw [SideTriangle.tot, Fin.sum_univ_three]
  have h1 := h.hj
  have h2 := h.hj'
  have h3 := h.hjj'
  clear h
  fin_cases i <;> fin_cases j <;> fin_cases j' <;> first | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3 | (simp; ring)

/-- **The data of one turn around the vertex.** `[s₀, s₁]` is the lower copy, `[s₁, s₀ + 1]` the upper one; `φ` is the fold of the direction, on the segment `[v_j', v_j]`, `sg` the side. -/
structure Sweep {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link (vRay t i)) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP (vRay t i)) (Link (vRay t i)))} {hL : IsCircle L}
    (Δ : (GammaLinkCircle.mk (vRay t i) cs hcs hL).DevData) (s₀ s₁ : ℝ) (φ : ℝ → 𝕄) (sg : ℝ → ℝ) : Prop where
  lt₀ : s₀ < s₁
  lt₁ : s₁ < s₀ + 1
  hol : Δ.hol = h.hol
  cφ : Continuous φ
  csg : Continuous sg
  perφ : ∀ s, φ (s + 1) = φ s
  persg : ∀ s, sg (s + 1) = sg s
  μi : ∀ s, t.μ i (φ s) = 0
  μj : ∀ s, 0 ≤ t.μ j (φ s)
  μj' : ∀ s, 0 ≤ t.μ j' (φ s)
  tot : ∀ s, t.μ j' (φ s) + t.μ j (φ s) = 1
  sg_zero : ∀ s, sg s = 0 → t.μ j' (φ s) = 0 ∨ t.μ j (φ s) = 0
  up : ∀ s ∈ Icc s₁ (s₀ + 1), 0 ≤ sg s ∧ Δ.vlift s = φ s
  low : ∀ s ∈ Ioo s₀ s₁, sg s < 0 ∧ Δ.vlift s = t.σ j (φ s)
  posj' : ∀ s ∈ Ioo s₀ (s₀ + 1), 0 < t.μ j' (φ s)
  posj : ∀ s, (s ∈ Ioo s₀ s₁ ∨ s ∈ Ioc s₁ (s₀ + 1)) → 0 < t.μ j (φ s)
  inj : InjOn Δ.d (Ioc s₀ (s₀ + 1))
  surjUp : ∀ b ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc s₁ (s₀ + 1), t.μ j (φ s) = b
  surjLow : ∀ b ∈ Ioo (0 : ℝ) 1, ∃ s ∈ Ioo s₀ s₁, t.μ j (φ s) = b

omit h in
theorem continuousOn_fv {κ : ℝ} (hκ : 0 < κ) : ContinuousOn (fv t j j' κ) (Icc (bb κ) (1 / 2)) := by
  have hs : Continuous fun x => c₁ κ x + c₂ x := continuous_c₁.add continuous_c₂
  have h0 : ∀ x ∈ Icc (bb κ) (1 / 2), c₁ κ x + c₂ x ≠ 0 := fun x hx => (sum_pos hκ hx).ne'
  exact ((continuous_c₁.continuousOn.div hs.continuousOn h0).smul continuousOn_const).add
    ((continuous_c₂.continuousOn.div hs.continuousOn h0).smul continuousOn_const)

omit h in
theorem fv_zero {κ : ℝ} (hκ : 0 < κ) : fv t j j' κ 0 = t.v j' := by
  have := sum_pos hκ (x := 0) ⟨by linarith [(bb_mem hκ).2], by norm_num⟩
  rw [fv, c₂_zero] at *
  rw [add_zero] at *
  rw [div_self this.ne', zero_div, one_smul, zero_smul, add_zero]

omit h in
theorem fv_half (κ : ℝ) : fv t j j' κ (1 / 2) = t.v j := by
  rw [fv, c₁_half.1, (c₁_half (κ := κ)).2]; simp

omit h in
theorem fv_bb {κ : ℝ} (hκ : 0 < κ) : fv t j j' κ (bb κ) = t.v j := by
  have := c₂_pos hκ (x := bb κ) ⟨le_rfl, by linarith [(bb_mem hκ).2]⟩ (by linarith [(bb_mem hκ).2])
  rw [fv, c₁_bb hκ, zero_add, div_self this.ne', zero_div, zero_smul, one_smul, zero_add]

theorem continuousOn_rv {κ : ℝ} (hκ : 0 < κ) : ContinuousOn (rv t j j' κ) (Icc (bb κ) (1 / 2)) := by
  have hc := continuousOn_fv (t := t) (j := j) (j' := j') hκ
  have hz : t.σ j (fv t j j' κ 0) = fv t j j' κ 0 := by rw [fv_zero hκ]; exact σ_v h.hjj'
  have e1 : ∀ x ∈ Icc (bb κ) 0, rv t j j' κ x = t.σ j (fv t j j' κ x) := fun x hx => by
    rcases hx.2.lt_or_eq with h1 | h1
    · exact if_neg (not_le.2 h1)
    · subst h1; rw [rv, if_pos le_rfl, hz]
  have e2 : ∀ x ∈ Icc (0 : ℝ) (1 / 2), rv t j j' κ x = fv t j j' κ x := fun x hx => if_pos hx.1
  have hb := (bb_mem hκ).2
  rw [← Icc_union_Icc_eq_Icc (show bb κ ≤ 0 by linarith) (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact ((t.continuous_σ j).comp_continuousOn (hc.mono (Icc_subset_Icc_right (by norm_num)))).congr e1
  · exact (hc.mono (Icc_subset_Icc_left (by linarith))).congr e2

/-- **The direction of `rv x` is the point of angle `π x` of the circle of directions.** -/
theorem dirOf_rv {κ m : ℝ} (hκ : 0 < κ) (hσ : t.σ j (t.v j) = -t.v j - κ • t.v j' + m • t.v i) {x : ℝ} (hx : x ∈ Icc (bb κ) (1 / 2)) :
    tpMk (vRay t i) (rv t j j' κ x) ≠ 0 ∧
      dirOf (vRay t i) (rv t j j' κ x) = dirOf (vRay t i) (cos (π * x) • t.v j' + sin (π * x) • t.v j) := by
  have hN := inv_pos.2 (sum_pos hκ hx)
  set N := c₁ κ x + c₂ x with hNdef
  set X := cos (π * x) • t.v j' + sin (π * x) • t.v j with hX
  have hX0 : tpMk (vRay t i) X ≠ 0 := by
    refine tpMk_comb_ne h.vol_ray.ne' ?_
    by_contra hc
    push Not at hc
    have := sin_sq_add_cos_sq (π * x)
    rw [hc.1, hc.2] at this
    norm_num at this
  have hv : t.v i = ‖t.v i‖ • (vRay t i : 𝕄) := by
    rw [coe_vRay, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 (v_ne_zero t i)), one_smul]
  have key : tpMk (vRay t i) (rv t j j' κ x) = tpMk (vRay t i) (N⁻¹ • X) := by
    rw [tpMk_eq_tpMk_iff]
    rcases le_or_gt 0 x with h0 | h0
    · refine ⟨0, ?_⟩
      obtain ⟨a, b⟩ := c₁_of_nonneg (κ := κ) h0 hx.2
      rw [rv, if_pos h0, fv, ← hNdef, a, b, hX]; module
    · refine ⟨-(N⁻¹ * sin (π * x) * m * ‖t.v i‖), ?_⟩
      obtain ⟨a, b⟩ := c₁_of_nonpos hκ hx.1 h0.le
      rw [rv, if_neg (not_le.2 h0), fv, ← hNdef, map_add, map_smul, map_smul, hσ, σ_v h.hjj', a, b, hX, neg_smul, mul_smul (N⁻¹ * sin (π * x) * m), ← hv]; module
  have hs : tpMk (vRay t i) (N⁻¹ • X) ≠ 0 := by
    have : tpMk (vRay t i) (N⁻¹ • X) = N⁻¹ • tpMk (vRay t i) X := Submodule.Quotient.mk_smul _ _ _
    rw [this]; exact smul_ne_zero hN.ne' hX0
  exact ⟨by rw [key]; exact hs, by rw [dirOf_congr key, dirOf_smul hN hX0]⟩

/-- **The link of the vertex**: the circle whose fundamental arc is the doubled wedge, the rest `[−3/2, b]` of the turn being taken out; it contains no direction fixed by the gluing. With its sweep. -/
theorem exists_sweep : ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (vRay t i)) L)
    (hcs : HasGroupoid L (gxGroupoid (GammaP (vRay t i)) (Link (vRay t i)))) (hL : IsCircle L)
    (Δ : (GammaLinkCircle.mk (vRay t i) cs hcs hL).DevData) (s₀ s₁ : ℝ) (φ : ℝ → 𝕄) (sg : ℝ → ℝ), h.Sweep Δ s₀ s₁ φ sg ∧
      ∃ (θ : TpHS (vRay t i) ≃ₗ[ℝ] ℂ) (a b : ℝ), a < b ∧ (GammaLinkCircle.mk (vRay t i) cs hcs hL).IsWedgeLink θ a b h.hol ∧
        ∀ x ∈ Icc a b, h.hol • linkCover (vRay t i) θ x ≠ linkCover (vRay t i) θ x := by
  obtain ⟨κ, m, hκ, hσ, hβ⟩ := h.exists_kappa
  obtain ⟨θ, hθ, hlc⟩ := exists_frame h.vol_ray
  have hb := bb_mem hκ
  have hb1 : bb κ < 1 / 2 := by linarith [hb.2]
  have hbI : bb κ ∈ Icc (bb κ) (1 / 2) := ⟨le_rfl, hb1.le⟩
  have hhI : (1 / 2 : ℝ) ∈ Icc (bb κ) (1 / 2) := ⟨hb1.le, le_rfl⟩
  have hσj : t.σ j (t.v j') = t.v j' := σ_v h.hjj'
  have hσj' : t.σ j' (t.v j) = t.v j := σ_v h.hjj'.symm
  -- the direction of `rv x`
  have hdir : ∀ x ∈ Icc (bb κ) (1 / 2), tpMk (vRay t i) (rv t j j' κ x) ≠ 0 ∧ dirOf (vRay t i) (rv t j j' κ x) = linkCover (vRay t i) θ x :=
    fun x hx => by rw [hlc]; exact h.dirOf_rv hκ hσ hx
  have rb : rv t j j' κ (bb κ) = t.σ j (t.v j) := by rw [rv, if_neg (by linarith [hb.2]), fv_bb hκ]
  have rh : rv t j j' κ (1 / 2) = t.v j := by rw [rv, if_pos (by norm_num), fv_half]
  have hrb : ((h.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (t.σ j (t.v j)) = t.v j := by rw [h.hol_apply, t.σ_σ, hσj']
  have hglue : h.hol • linkCover (vRay t i) θ (bb κ) = linkCover (vRay t i) θ (1 / 2) := by
    rw [← (hdir _ hbI).2, ← (hdir _ hhI).2, rb, rh, ← dirOf_gammaP _ _ (by rw [← rb]; exact (hdir _ hbI).1), hrb]
  have hnf : ∀ x ∈ Icc (-3 / 2) (bb κ), h.hol • linkCover (vRay t i) θ x ≠ linkCover (vRay t i) θ x := fun x hx he => by
    have hne : tpMk (vRay t i) (cos (π * x) • t.v j' + sin (π * x) • t.v j) ≠ 0 := by
      refine tpMk_comb_ne h.vol_ray.ne' ?_
      by_contra hc
      push Not at hc
      have := left_out hκ hx
      rw [hc.1, hc.2] at this; norm_num at this
    rw [hlc] at he
    have h0 := h.minkB_eq_zero_of_fixed hne he
    rw [minkB_add_right, minkB_smul_right, minkB_smul_right] at h0
    have h1 := left_out hκ hx
    have hB : minkB (t.v i) (t.v j) ≠ 0 := fun h' => by have := h.neg; rw [h', mul_zero] at this; exact lt_irrefl _ this
    have h2 : (κ * sin (π * x) - 2 * cos (π * x)) * minkB (t.v i) (t.v j) = 0 := by linear_combination κ * h0 - cos (π * x) * hβ
    exact (mul_ne_zero h1.ne' hB) h2
  obtain ⟨L, _, cs, hcs, hL, hW⟩ := exists_isWedgeLink (vRay t i) hθ (a := -3 / 2) (b := bb κ) (by linarith [hb.1]) (by linarith) h.hol
    (by
      rw [hglue, show (1 / 2 : ℝ) = -3 / 2 + 2 * ((1 : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul])
    (Or.inr hnf)
  obtain ⟨-, E, D, f, hD, hf, hfb⟩ := id hW
  obtain ⟨-, g, hfg, hfix, -, -, -⟩ := wedge_factor (p := vRay t i) (by
    rw [coe_vRay, Causal.Flat.minkQ_smul, h.null, mul_zero]) hf (show (-3 / 2 : ℝ) < bb κ by linarith [hb.1]) hfb hnf
  have hsurj := hD.range_eq_univ (by norm_num : (2 : ℤ) ≠ 0) hfix hfg
  obtain ⟨hE, hDc, hDm, hdev, hDs⟩ := hD
  obtain ⟨s₀, hs₀⟩ : bb κ ∈ range D := by rw [hsurj]; trivial
  obtain ⟨s₁, hs₁⟩ : (0 : ℝ) ∈ range D := by rw [hsurj]; trivial
  have hs₂ : D (s₀ + 1) = 1 / 2 := by rw [hDs, hs₀, hfb]; norm_num
  have l0 : s₀ < s₁ := hDm.lt_iff_lt.1 (by rw [hs₀, hs₁]; linarith [hb.2])
  have l1 : s₁ < s₀ + 1 := hDm.lt_iff_lt.1 (by rw [hs₂, hs₁]; norm_num)
  have hmap : MapsTo D (Icc s₀ (s₀ + 1)) (Icc (bb κ) (1 / 2)) := fun s hs =>
    ⟨by rw [← hs₀]; exact hDm.monotone hs.1, by rw [← hs₂]; exact hDm.monotone hs.2⟩
  -- the three extensions
  let Gh : 𝕄 ≃ₜ 𝕄 := ((h.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄).toContinuousLinearEquiv.toHomeomorph
  obtain ⟨w, hwc, hws, hwI⟩ := exists_ext Gh (r := fun s => rv t j j' κ (D s)) (s₀ := s₀) ((h.continuousOn_rv hκ).comp hDc.continuousOn hmap)
    (by show rv t j j' κ (D (s₀ + 1)) = ((h.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (rv t j j' κ (D s₀)); rw [hs₂, hs₀, rb, rh, hrb])
  obtain ⟨φ, hφc, hφs, hφI⟩ := exists_ext (Homeomorph.refl 𝕄) (r := fun s => fv t j j' κ (D s)) (s₀ := s₀) ((continuousOn_fv hκ).comp hDc.continuousOn hmap)
    (by show fv t j j' κ (D (s₀ + 1)) = fv t j j' κ (D s₀); rw [hs₂, hs₀, fv_bb hκ, fv_half])
  obtain ⟨sg, hsgc, hsgs, hsgI⟩ := exists_ext (Homeomorph.refl ℝ) (r := fun s => D s * (1 / 2 - D s) * (D s - bb κ)) (s₀ := s₀) (by fun_prop)
    (by show D (s₀ + 1) * (1 / 2 - D (s₀ + 1)) * (D (s₀ + 1) - bb κ) = D s₀ * (1 / 2 - D s₀) * (D s₀ - bb κ); rw [hs₂, hs₀]; ring)
  have hφs' : ∀ s, φ (s + 1) = φ s := hφs
  have hsgs' : ∀ s, sg (s + 1) = sg s := hsgs
  have hper : ∀ s, ∃ s' ∈ Icc s₀ (s₀ + 1), φ s = φ s' ∧ sg s = sg s' := fun s => by
    have hp : Function.Periodic (fun s => (φ s, sg s)) 1 := fun s => Prod.ext (hφs' s) (hsgs' s)
    obtain ⟨s', hs', e⟩ := hp.exists_mem_Ico one_pos s s₀
    exact ⟨s', Ico_subset_Icc_self hs', congrArg Prod.fst e, congrArg Prod.snd e⟩
  have hcoord : ∀ s ∈ Icc s₀ (s₀ + 1), t.μ i (φ s) = 0 ∧ t.μ j' (φ s) = c₁ κ (D s) / (c₁ κ (D s) + c₂ (D s)) ∧
      t.μ j (φ s) = c₂ (D s) / (c₁ κ (D s) + c₂ (D s)) := fun s hs => by rw [hφI s hs]; exact h.μ_comb _ _
  have hN : ∀ s ∈ Icc s₀ (s₀ + 1), 0 < c₁ κ (D s) + c₂ (D s) := fun s hs => sum_pos hκ (hmap hs)
  have hd1 : ∀ s, linkCover (vRay t i) θ (D (s + 1)) = h.hol • linkCover (vRay t i) θ (D s) := fun s => by rw [hDs, hf]
  -- the lift has the direction of the developing map
  have hlift : ∀ s, tpMk (vRay t i) (w s) ≠ 0 ∧ dirOf (vRay t i) (w s) = linkCover (vRay t i) θ (D s) := by
    have hstep : ∀ s, (tpMk (vRay t i) (w s) ≠ 0 ∧ dirOf (vRay t i) (w s) = linkCover (vRay t i) θ (D s)) ↔
        (tpMk (vRay t i) (w (s + 1)) ≠ 0 ∧ dirOf (vRay t i) (w (s + 1)) = linkCover (vRay t i) θ (D (s + 1))) := fun s => by
      have e : w (s + 1) = ((h.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (w s) := hws s
      have hiff : tpMk (vRay t i) (w (s + 1)) ≠ 0 ↔ tpMk (vRay t i) (w s) ≠ 0 := by
        rw [e, tpMk_gammaP]; exact LinearEquiv.map_ne_zero_iff _
      constructor
      · rintro ⟨a, b⟩
        exact ⟨hiff.2 a, by rw [e, dirOf_gammaP _ _ a, b, hd1]⟩
      · rintro ⟨a, b⟩
        have a' := hiff.1 a
        rw [e, dirOf_gammaP _ _ a', hd1] at b
        exact ⟨a', smul_left_cancel _ b⟩
    have hint : ∀ (n : ℤ) (s : ℝ), (tpMk (vRay t i) (w s) ≠ 0 ∧ dirOf (vRay t i) (w s) = linkCover (vRay t i) θ (D s)) ↔
        (tpMk (vRay t i) (w (s + n)) ≠ 0 ∧ dirOf (vRay t i) (w (s + n)) = linkCover (vRay t i) θ (D (s + n))) := by
      intro n
      induction n using Int.induction_on with
      | zero => intro s; simp
      | succ k ih => intro s; rw [ih s, hstep]; push_cast; rw [add_assoc]
      | pred k ih =>
        intro s
        have := hstep (s + ((-(k : ℤ) - 1 : ℤ) : ℝ))
        rw [show s + ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1 = s + ((-(k : ℤ) : ℤ) : ℝ) by push_cast; ring] at this
        rw [ih s, this]
    intro s
    rw [hint (-⌊s - s₀⌋) s]
    have hs : s + ((-⌊s - s₀⌋ : ℤ) : ℝ) ∈ Icc s₀ (s₀ + 1) := by
      push_cast; exact ⟨by linarith [Int.floor_le (s - s₀)], by linarith [Int.lt_floor_add_one (s - s₀)]⟩
    rw [hwI _ hs]
    exact hdir _ (hmap hs)
  let Δ : (GammaLinkCircle.mk (vRay t i) cs hcs hL).DevData :=
    { E := E
      periodic := hE
      d := linkCover (vRay t i) θ ∘ D
      dev := hdev
      hol := h.hol
      d_add_one := hd1
      vlift := w
      continuous_vlift := hwc
      tpMk_vlift_ne := fun s => (hlift s).1
      dirOf_vlift := fun s => (hlift s).2
      vlift_add_one := hws }
  have hup : ∀ s ∈ Icc s₁ (s₀ + 1), s ∈ Icc s₀ (s₀ + 1) ∧ D s ∈ Icc (0 : ℝ) (1 / 2) := fun s hs =>
    ⟨⟨l0.le.trans hs.1, hs.2⟩, by rw [← hs₁]; exact hDm.monotone hs.1, by rw [← hs₂]; exact hDm.monotone hs.2⟩
  have hlow : ∀ s ∈ Ioo s₀ s₁, s ∈ Icc s₀ (s₀ + 1) ∧ D s ∈ Ioo (bb κ) 0 := fun s hs =>
    ⟨⟨hs.1.le, (hs.2.trans l1).le⟩, by rw [← hs₀]; exact hDm hs.1, by rw [← hs₁]; exact hDm hs.2⟩
  have hφ0 : t.μ j (φ s₁) = 0 := by
    rw [(hcoord s₁ ⟨l0.le, l1.le⟩).2.2, hs₁, c₂_zero, zero_div]
  have hφ1 : t.μ j (φ (s₀ + 1)) = 1 := by
    rw [(hcoord _ ⟨by linarith, le_rfl⟩).2.2, hs₂, c₁_half.1, (c₁_half (κ := κ)).2]; norm_num
  have hcμ : Continuous fun s => t.μ j (φ s) := (t.continuous_μ j).comp hφc
  refine ⟨L, inferInstance, cs, hcs, hL, Δ, s₀, s₁, φ, sg, ⟨l0, l1, rfl, hφc, hsgc, hφs', hsgs', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    θ, -3 / 2, bb κ, by linarith [hb.1], hW, hnf⟩
  · intro s; obtain ⟨s', hs', e, -⟩ := hper s; rw [e]; exact (hcoord s' hs').1
  · intro s; obtain ⟨s', hs', e, -⟩ := hper s; rw [e, (hcoord s' hs').2.2]; exact div_nonneg (c₂_nonneg _) (hN s' hs').le
  · intro s; obtain ⟨s', hs', e, -⟩ := hper s; rw [e, (hcoord s' hs').2.1]; exact div_nonneg (c₁_nonneg hκ (hmap hs')) (hN s' hs').le
  · intro s; obtain ⟨s', hs', e, -⟩ := hper s; rw [e, (hcoord s' hs').2.1, (hcoord s' hs').2.2, ← add_div, div_self (hN s' hs').ne']
  · intro s hs
    obtain ⟨s', hs', e, e'⟩ := hper s
    rw [e', hsgI s' hs'] at hs
    rw [e, (hcoord s' hs').2.1, (hcoord s' hs').2.2]
    rcases mul_eq_zero.1 hs with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · right; rw [h2, c₂_zero, zero_div]
      · left; rw [show D s' = 1 / 2 by linarith, c₁_half.1, zero_div]
    · left; rw [show D s' = bb κ by linarith, c₁_bb hκ, zero_div]
  · intro s hs
    obtain ⟨a, b⟩ := hup s hs
    refine ⟨?_, ?_⟩
    · rw [hsgI s a]; exact mul_nonneg (mul_nonneg b.1 (by linarith [b.2])) (by linarith [b.1, hb.2])
    · show w s = φ s
      rw [hwI s a, hφI s a]; exact if_pos b.1
  · intro s hs
    obtain ⟨a, b⟩ := hlow s hs
    refine ⟨?_, ?_⟩
    · rw [hsgI s a]; exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos b.2 (by linarith [b.2])) (by linarith [b.1])
    · show w s = t.σ j (φ s)
      rw [hwI s a, hφI s a]; exact if_neg (not_le.2 b.2)
  · intro s hs
    have a : s ∈ Icc s₀ (s₀ + 1) := Ioo_subset_Icc_self hs
    rw [(hcoord s a).2.1]
    exact div_pos (c₁_pos hκ ⟨by rw [← hs₀]; exact hDm hs.1, by rw [← hs₂]; exact hDm hs.2⟩) (hN s a)
  · intro s hs
    have a : s ∈ Icc s₀ (s₀ + 1) ∧ D s ≠ 0 := by
      rcases hs with hs | hs
      · exact ⟨(hlow s hs).1, (hlow s hs).2.2.ne⟩
      · exact ⟨(hup s ⟨hs.1.le, hs.2⟩).1, by rw [← hs₁]; exact (hDm hs.1).ne'⟩
    rw [(hcoord s a.1).2.2]
    exact div_pos (c₂_pos hκ (hmap a.1) a.2) (hN s a.1)
  · intro s hs s' hs' he
    obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff _ _).1 (show linkCover (vRay t i) θ (D s) = linkCover (vRay t i) θ (D s') from he)
    have a := hmap (Ioc_subset_Icc_self hs)
    have b := hmap (Ioc_subset_Icc_self hs')
    have hn0 : n = 0 := by
      have h1 : (-1 : ℝ) < n := by linarith [a.1, a.2, b.1, b.2, hb.1]
      have h2 : (n : ℝ) < 1 := by linarith [a.1, a.2, b.1, b.2, hb.1]
      have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
      have h2' : n < (1 : ℤ) := by exact_mod_cast h2
      omega
    rw [hn0] at hn
    exact hDm.injective (by simpa using hn.symm)
  · intro b hb'
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc l1.le hcμ.continuousOn (show b ∈ Icc _ _ by rw [hφ0, hφ1]; exact hb')
    exact ⟨s, hs, e⟩
  · intro b hb'
    have hφ2 : t.μ j (φ s₀) = 1 := by rw [← hφs', hφ1]
    obtain ⟨s, hs, e⟩ := intermediate_value_Ioo' l0.le hcμ.continuousOn (show b ∈ Ioo _ _ by rw [hφ0, hφ2]; exact hb')
    exact ⟨s, hs, e⟩

end Corner

/-! ## 6. The polar chart at a light-like vertex -/

/-- The fold of the point of the double over the vector `z` of the cone. -/
theorem foldV_mkD (t : SideTriangle) {z : 𝕄} (hz : z ∈ t.T) (h0 : z ≠ 0) (r : ℝ) : t.foldV (mkD (t.nrm z) r) = (t.tot z)⁻¹ • z :=
  t.ext_μ fun l => by rw [t.μ_foldV, t.μ_smul, bary_mkD (t.nrm_mem hz h0), t.bc_nrm hz h0, div_eq_inv_mul]

theorem arcPt_eq_ray {p : HS 2} {w : 𝕄} (hw : tpMk p w ≠ 0) (τ : ℝ) : arcPt p w τ = DSTriangle.ray (arcVec p w τ) := by
  have := arcVec_ne_zero p hw τ
  exact Subtype.ext (by rw [DSTriangle.coe_ray this]; exact coe_rayNormalize _ this)

/-- A continuous map on `ℝ × [0, π]`, of period `1`, constant for `τ = 0` and for `τ = π`, is one on `𝔢(L)`. -/
theorem exists_descend {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {X : Type*} [TopologicalSpace X] {g : ℝ × ℝ → X}
    (hg : Continuous g) (h1 : ∀ s τ, g (s + 1, τ) = g (s, τ)) (h0 : ∀ s s', g (s, 0) = g (s', 0)) (hπ : ∀ s s', g (s, π) = g (s', π)) :
    ∃ G : BiSusp L → X, Continuous G ∧ ∀ s (τ : Icc (0 : ℝ) π), G (BiSusp.mk (Δ.E s) τ) = g (s, τ) := by
  let q : C(ℝ × Icc (0 : ℝ) π, BiSusp L) := ⟨fun z => BiSusp.mk (Δ.E z.1) z.2, (DSApex.isQuotientMap_mkE Δ).continuous⟩
  have hq : IsQuotientMap q := DSApex.isQuotientMap_mkE Δ
  let g' : C(ℝ × Icc (0 : ℝ) π, X) := ⟨fun z => g (z.1, z.2), hg.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩
  have hc : ∀ z z' : ℝ × Icc (0 : ℝ) π, BiSusp.mk (Δ.E z.1) z.2 = BiSusp.mk (Δ.E z'.1) z'.2 → g' z = g' z' := fun z z' h => by
    show g (z.1, z.2) = g (z'.1, z'.2)
    rcases BiSusp.mk_eq_mk.1 h with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ a
      have hp : Function.Periodic (fun s => g (s, (z.2 : ℝ))) 1 := fun s => h1 s _
      rw [hn, ← b]
      simpa using (hp.int_mul n z.1).symm
    · rw [a, b]; exact h0 _ _
    · rw [a, b]; exact hπ _ _
  have hc' : Function.FactorsThrough g' q := fun z z' e => hc z z' e
  exact ⟨hq.lift g' hc', (hq.lift g' hc').continuous, fun s τ => DFunLike.congr_fun (hq.lift_comp g' hc') (s, τ)⟩

namespace Corner

variable {t : SideTriangle} {i j j' : Fin 3} (h : Corner t i j j')

/-- The fold of the point at angle `τ` in the direction `s`. -/
def Vz (t : SideTriangle) (i : Fin 3) (φ : ℝ → 𝕄) (q : ℝ × ℝ) : 𝕄 := cos q.2 • (vRay t i : 𝕄) + sin q.2 • φ q.1

namespace Sweep

variable {L : Type} [TopologicalSpace L] {cs : ChartedSpace (Link (vRay t i)) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP (vRay t i)) (Link (vRay t i)))} {hL : IsCircle L}
    {Δ : (GammaLinkCircle.mk (vRay t i) cs hcs hL).DevData} {s₀ s₁ : ℝ} {φ : ℝ → 𝕄} {sg : ℝ → ℝ} (S : h.Sweep Δ s₀ s₁ φ sg)

include S

theorem μ_Vz (s τ : ℝ) : t.μ i (Vz t i φ (s, τ)) = cos τ * ‖t.v i‖⁻¹ ∧ t.μ j' (Vz t i φ (s, τ)) = sin τ * t.μ j' (φ s) ∧
    t.μ j (Vz t i φ (s, τ)) = sin τ * t.μ j (φ s) := by
  have add : ∀ l, ∀ x y : 𝕄, t.μ l (x + y) = t.μ l x + t.μ l y := fun l x y => by
    rw [SideTriangle.μ, SideTriangle.μ, SideTriangle.μ, minkB_add_right, add_div]
  have k : ∀ l, l ≠ i → t.μ l (vRay t i) = 0 := fun l hl => by
    rw [coe_vRay, t.μ_smul, t.μ_eq_zero_iff.2 (t.orth i l hl), mul_zero]
  have k1 : t.μ i (vRay t i) = ‖t.v i‖⁻¹ := by
    rw [coe_vRay, t.μ_smul, show t.μ i (t.v i) = 1 from div_self (t.inside i).ne', mul_one]
  refine ⟨?_, ?_, ?_⟩ <;> rw [Vz, add, t.μ_smul, t.μ_smul]
  · rw [k1, S.μi]; ring
  · rw [k _ h.hj'.symm]; ring
  · rw [k _ h.hj.symm]; ring

theorem tot_Vz (s τ : ℝ) : t.tot (Vz t i φ (s, τ)) = cos τ * ‖t.v i‖⁻¹ + sin τ := by
  obtain ⟨a, b, c⟩ := S.μ_Vz h s τ
  rw [h.tot_eq, a, b, c, ← mul_add, S.tot, mul_one]

theorem Vz_mem {s τ : ℝ} (hτ : τ ∈ Icc 0 (π / 2)) : Vz t i φ (s, τ) ∈ t.T ∧ Vz t i φ (s, τ) ≠ 0 := by
  have hc := cos_nonneg_of_mem_Icc (show τ ∈ Icc (-(π / 2)) (π / 2) from ⟨by linarith [hτ.1, pi_pos], hτ.2⟩)
  have hs := sin_nonneg_of_mem_Icc (show τ ∈ Icc 0 π from ⟨hτ.1, by linarith [hτ.2, pi_pos]⟩)
  obtain ⟨a, b, c⟩ := S.μ_Vz h s τ
  have hn := norm_pos (t := t) (i := i)
  refine ⟨fun l => ?_, fun h0 => ?_⟩
  · rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · rw [a]; exact mul_nonneg hc hn.le
    · rw [c]; exact mul_nonneg hs (S.μj s)
    · rw [b]; exact mul_nonneg hs (S.μj' s)
  · have e := S.tot_Vz h s τ
    rw [h0, show t.tot 0 = 0 by simp [SideTriangle.tot, SideTriangle.μ]] at e
    have h1 := sin_sq_add_cos_sq τ
    have h2 : cos τ * ‖t.v i‖⁻¹ = 0 := by linarith [mul_nonneg hc hn.le]
    have h3 := (mul_eq_zero.1 h2).resolve_right hn.ne'
    rw [h3, zero_mul, zero_add] at e
    rw [h3, ← e] at h1; norm_num at h1

/-- The point of the double at angle `τ` in the direction `s`. -/
def pol (t : SideTriangle) (i : Fin 3) (φ : ℝ → 𝕄) (sg : ℝ → ℝ) (q : ℝ × ℝ) : Dbl := mkD (t.nrm (Vz t i φ q)) (sin q.2 * sg q.1)

theorem bary_pol {s τ : ℝ} (hτ : τ ∈ Icc 0 (π / 2)) (l : Fin 3) : 0 < bary (pol t i φ sg (s, τ)) l ↔ 0 < t.μ l (Vz t i φ (s, τ)) := by
  obtain ⟨a, b⟩ := S.Vz_mem h (s := s) hτ
  rw [pol, bary_mkD (t.nrm_mem a b), t.bc_nrm_pos_iff a b]

/-- On the upper copy every side chart reads the point as `cos τ p + sin τ w(s)`. -/
theorem read_up {s τ : ℝ} (hτ : τ ∈ Icc 0 (π / 2)) (h1 : 0 ≤ sg s) (h2 : Δ.vlift s = φ s) (k : Fin 3) :
    t.devRay k (pol t i φ sg (s, τ)) = arcPt (vRay t i) (Δ.vlift s) τ := by
  obtain ⟨a, b⟩ := S.Vz_mem h (s := s) hτ
  have hs := sin_nonneg_of_mem_Icc (show τ ∈ Icc 0 π from ⟨hτ.1, by linarith [hτ.2, pi_pos]⟩)
  have hh : 0 ≤ height (pol t i φ sg (s, τ)) := height_mkD_nonneg (t.nrm_mem a b) (mul_nonneg hs h1)
  rw [SideTriangle.devRay, SideTriangle.devV, if_pos hh, pol, foldV_mkD t a b, SideTriangle.ray_smul (inv_pos.2 (t.tot_pos a b)),
    arcPt_eq_ray (Δ.tpMk_vlift_ne s), h2]
  rfl

/-- On the lower copy the side chart `k` reads it if `w(s)` is the mirror of the fold in the side `k`. -/
theorem read_low {s τ : ℝ} (hτ : τ ∈ Ico 0 (π / 2)) {k : Fin 3} (hk : k ≠ i) (h1 : sg s < 0) (h2 : Δ.vlift s = t.σ k (φ s))
    (h3 : 0 < t.μ j (φ s)) (h4 : 0 < t.μ j' (φ s)) :
    t.devRay k (pol t i φ sg (s, τ)) = arcPt (vRay t i) (Δ.vlift s) τ := by
  have hτ' := Ico_subset_Icc_self hτ
  obtain ⟨a, b⟩ := S.Vz_mem h (s := s) hτ'
  have hr := inv_pos.2 (t.tot_pos a b)
  have e : t.σ k (Vz t i φ (s, τ)) = arcVec (vRay t i) (Δ.vlift s) τ := by
    rw [Vz, map_add, map_smul, map_smul, σ_vRay hk, h2]; rfl
  have hdev : t.devV k (pol t i φ sg (s, τ)) = (t.tot (Vz t i φ (s, τ)))⁻¹ • t.σ k (Vz t i φ (s, τ)) := by
    rcases hτ.1.lt_or_eq with h0 | h0
    · have hs := sin_pos_of_pos_of_lt_pi h0 (by linarith [hτ.2, pi_pos])
      have hc := cos_pos_of_mem_Ioo (show τ ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos], hτ.2⟩)
      obtain ⟨m1, m2, m3⟩ := S.μ_Vz h s τ
      have hh : height (pol t i φ sg (s, τ)) < 0 := by
        refine height_mkD_neg (fun l => ?_) (mul_neg_of_pos_of_neg hs h1)
        rw [t.bc_nrm_pos_iff a b]
        rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
        · rw [m1]; exact mul_pos hc norm_pos
        · rw [m3]; exact mul_pos hs h3
        · rw [m2]; exact mul_pos hs h4
      rw [SideTriangle.devV, if_neg (not_le.2 hh), pol, foldV_mkD t a b, map_smul]
    · subst h0
      have hh : 0 ≤ height (pol t i φ sg (s, 0)) := height_mkD_nonneg (t.nrm_mem a b) (by simp)
      have e0 : t.σ k (Vz t i φ (s, 0)) = Vz t i φ (s, 0) := by simp [Vz, σ_vRay hk]
      rw [SideTriangle.devV, if_pos hh, pol, foldV_mkD t a b, e0]
  rw [SideTriangle.devRay, hdev, SideTriangle.ray_smul hr, e, arcPt_eq_ray (Δ.tpMk_vlift_ne s)]

/-- **The side chart `j` reads the whole turn.** -/
theorem read_j {s τ : ℝ} (hs : s ∈ Ioc s₀ (s₀ + 1)) (hτ : τ ∈ Ico 0 (π / 2)) :
    t.devRay j (pol t i φ sg (s, τ)) = arcPt (vRay t i) (Δ.vlift s) τ := by
  rcases le_or_gt s₁ s with h1 | h1
  · obtain ⟨a, b⟩ := S.up s ⟨h1, hs.2⟩
    exact S.read_up h (Ico_subset_Icc_self hτ) a b j
  · obtain ⟨a, b⟩ := S.low s ⟨hs.1, h1⟩
    exact S.read_low h hτ h.hj.symm a b (S.posj s (Or.inl ⟨hs.1, h1⟩)) (S.posj' s ⟨hs.1, h1.trans S.lt₁⟩)

theorem posj_of {s : ℝ} (hs : s ∈ Ioo s₁ (s₁ + 1)) : 0 < t.μ j (φ s) := by
  rcases le_or_gt s (s₀ + 1) with h1 | h1
  · exact S.posj s (Or.inr ⟨hs.1, h1⟩)
  · rw [show s = s - 1 + 1 by ring, S.perφ]
    exact S.posj _ (Or.inl ⟨by linarith, by linarith [hs.2]⟩)

/-- **The side chart `j'` reads the turn from the middle of the upper copy**, across the seam. -/
theorem read_j' {s τ : ℝ} (hs : s ∈ Ioo s₁ (s₁ + 1)) (hτ : τ ∈ Ico 0 (π / 2)) :
    t.devRay j' (pol t i φ sg (s, τ)) = arcPt (vRay t i) (Δ.vlift s) τ := by
  rcases le_or_gt s (s₀ + 1) with h1 | h1
  · obtain ⟨a, b⟩ := S.up s ⟨hs.1.le, h1⟩
    exact S.read_up h (Ico_subset_Icc_self hτ) a b j'
  · have h2 : s - 1 ∈ Ioo s₀ s₁ := ⟨by linarith, by linarith [hs.2]⟩
    obtain ⟨a, b⟩ := S.low _ h2
    have e1 : φ s = φ (s - 1) := by rw [← S.perφ (s - 1), sub_add_cancel]
    have e2 : sg s = sg (s - 1) := by rw [← S.persg (s - 1), sub_add_cancel]
    have e3 : Δ.vlift s = t.σ j' (φ s) := by
      have := Δ.vlift_add_one (s - 1)
      rw [sub_add_cancel, S.hol, h.hol_apply, b, t.σ_σ] at this
      rw [this, e1]
    exact S.read_low h hτ h.hj'.symm (e2 ▸ a) e3 (S.posj_of h hs) (e1 ▸ S.posj' _ ⟨h2.1, h2.2.trans S.lt₁⟩)

/-- The points at a positive angle `< π/2` are in the domain of the side chart that reads them. -/
theorem mem_U {s τ : ℝ} (hτ : τ ∈ Ioo 0 (π / 2)) : (s ∈ Ioo s₀ (s₀ + 1) → pol t i φ sg (s, τ) ∈ U j) ∧
    (s ∈ Ioo s₁ (s₁ + 1) → pol t i φ sg (s, τ) ∈ U j') := by
  have hs := sin_pos_of_pos_of_lt_pi hτ.1 (by linarith [hτ.2, pi_pos])
  have hc := cos_pos_of_mem_Ioo (show τ ∈ Ioo (-(π / 2)) (π / 2) from ⟨by linarith [pi_pos, hτ.1], hτ.2⟩)
  obtain ⟨m1, m2, m3⟩ := S.μ_Vz h s τ
  constructor
  · intro h1 l hl
    rw [S.bary_pol h (Ioo_subset_Icc_self hτ)]
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · rw [m1]; exact mul_pos hc norm_pos
    · exact absurd rfl hl
    · rw [m2]; exact mul_pos hs (S.posj' s h1)
  · intro h1 l hl
    rw [S.bary_pol h (Ioo_subset_Icc_self hτ)]
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · rw [m1]; exact mul_pos hc norm_pos
    · rw [m3]; exact mul_pos hs (S.posj_of h h1)
    · exact absurd rfl hl

/-- **The vertex is the apex of the suspension of the circle**: the polar chart is an HS-isomorphism from the open part `{ht < π/2}` of `𝔢(L)` onto the double less the side opposite to the vertex. -/
theorem isApexLink : t.double.IsApexLink (vertex i) (GammaLinkCircle.mk (vRay t i) cs hcs hL) := by
  obtain ⟨V, hVc, hV⟩ := exists_descend Δ (g := Vz t i φ)
    (((continuous_cos.comp continuous_snd).smul continuous_const).add ((continuous_sin.comp continuous_snd).smul (S.cφ.comp continuous_fst)))
    (fun s τ => by show cos τ • _ + sin τ • φ (s + 1) = cos τ • _ + sin τ • φ s; rw [S.perφ]) (fun s s' => by simp [Vz]) (fun s s' => by simp [Vz])
  obtain ⟨W, hWc, hW⟩ := exists_descend Δ (g := fun q : ℝ × ℝ => sin q.2 * sg q.1)
    ((continuous_sin.comp continuous_snd).mul (S.csg.comp continuous_fst))
    (fun s τ => by show sin τ * sg (s + 1) = sin τ * sg s; rw [S.persg]) (fun s s' => by simp) (fun s s' => by simp)
  have hπ := pi_pos
  let f : BiSusp L → Dbl := fun x => mkD (t.nrm (V x)) (W x)
  have hf : ∀ s (τ : Icc (0 : ℝ) π), f (BiSusp.mk (Δ.E s) τ) = pol t i φ sg (s, τ) := fun s τ => by
    show mkD (t.nrm (V _)) (W _) = _
    rw [hV, hW]; rfl
  have rep : ∀ x : BiSusp L, ∃ s ∈ Ioc s₀ (s₀ + 1), ∃ τ : Icc (0 : ℝ) π, x = BiSusp.mk (Δ.E s) τ := fun x => by
    obtain ⟨σ, τ, rfl⟩ := BiSusp.mk_surjective x
    obtain ⟨s', rfl⟩ := Δ.periodic.surjective σ
    obtain ⟨y, hy, e⟩ := (show Function.Periodic Δ.E 1 from Δ.periodic.add_one).exists_mem_Ioc one_pos s' s₀
    exact ⟨y, hy, τ, by rw [e]⟩
  let K : Set (BiSusp L) := {x | BiSusp.ht x ≤ π / 2}
  let O : Set (BiSusp L) := {x | BiSusp.ht x < π / 2}
  haveI : CompactSpace (BiSusp L) := (GammaLinkCircle.mk (vRay t i) cs hcs hL).suspHomeomorph.symm.compactSpace
  have hK : IsCompact K := (isClosed_le BiSusp.continuous_ht continuous_const).isCompact
  have hO : IsOpen O := isOpen_lt BiSusp.continuous_ht continuous_const
  have hOK : O ⊆ K := fun x hx => le_of_lt (show BiSusp.ht x < π / 2 from hx)
  have hVT : ∀ x ∈ K, V x ∈ t.T ∧ V x ≠ 0 := fun x hx => by
    obtain ⟨s, -, τ, rfl⟩ := rep x
    have hx' : (τ : ℝ) ≤ π / 2 := by simpa [K] using hx
    rw [hV]; exact S.Vz_mem h ⟨τ.2.1, hx'⟩
  have hfc : ContinuousOn f K := by
    refine continuousOn_mkD (t.continuousOn_nrm hVc.continuousOn (fun x hx => (hVT x hx).1) fun x hx => (hVT x hx).2) hWc.continuousOn
      (fun x hx => t.nrm_mem (hVT x hx).1 (hVT x hx).2) fun x hx h0 => ?_
    have key : t.μ j (V x) = 0 ∨ t.μ j' (V x) = 0 := by
      obtain ⟨s, -, τ, rfl⟩ := rep x
      obtain ⟨-, m2, m3⟩ := S.μ_Vz h s τ
      rw [hW] at h0
      rw [hV, m2, m3]
      rcases mul_eq_zero.1 h0 with h1 | h1
      · left; rw [show sin (τ : ℝ) = 0 from h1, zero_mul]
      · rcases S.sg_zero s h1 with h2 | h2
        · right; rw [h2, mul_zero]
        · left; rw [h2, mul_zero]
    rcases key with h1 | h1
    · exact ⟨j, (t.bc_nrm_eq_zero_iff (hVT x hx).1 (hVT x hx).2 j).2 h1⟩
    · exact ⟨j', (t.bc_nrm_eq_zero_iff (hVT x hx).1 (hVT x hx).2 j').2 h1⟩
  have hbi : ∀ x ∈ K, (0 < bary (f x) i ↔ x ∈ O) := fun x hx => by
    obtain ⟨s, -, τ, rfl⟩ := rep x
    have hx' : (τ : ℝ) ≤ π / 2 := by simpa [K] using hx
    rw [hf, S.bary_pol h ⟨τ.2.1, hx'⟩, (S.μ_Vz h s τ).1, mul_pos_iff_of_pos_right norm_pos]
    show _ ↔ BiSusp.ht (BiSusp.mk (Δ.E s) τ) < π / 2
    rw [BiSusp.ht_mk]
    constructor
    · intro hc
      refine lt_of_le_of_ne hx' fun e => ?_
      rw [e, cos_pi_div_two] at hc; exact lt_irrefl _ hc
    · exact fun hc => cos_pos_of_mem_Ioo ⟨by linarith [τ.2.1], hc⟩
  have hread : ∀ s ∈ Ioc s₀ (s₀ + 1), ∀ τ : Icc (0 : ℝ) π, (τ : ℝ) < π / 2 → t.devRay j (f (BiSusp.mk (Δ.E s) τ)) = arcPt (vRay t i) (Δ.vlift s) τ :=
    fun s hs τ hτ => by rw [hf]; exact S.read_j h hs ⟨τ.2.1, hτ⟩
  have hinj : InjOn f O := by
    intro x hx x' hx' he
    obtain ⟨s, hs, τ, rfl⟩ := rep x
    obtain ⟨s', hs', τ', rfl⟩ := rep x'
    have a : (τ : ℝ) < π / 2 := by simpa [O] using hx
    have a' : (τ' : ℝ) < π / 2 := by simpa [O] using hx'
    have hr := congrArg (t.devRay j) he
    rw [hread s hs τ a, hread s' hs' τ' a'] at hr
    have hw : tpMk (vRay t i) (Δ.vlift s) ≠ 0 := Δ.tpMk_vlift_ne s
    have hw' : tpMk (vRay t i) (Δ.vlift s') ≠ 0 := Δ.tpMk_vlift_ne s'
    rcases τ.2.1.lt_or_eq with h0 | h0
    · rcases τ'.2.1.lt_or_eq with h0' | h0'
      · have hd := dirOf_arcPt (vRay t i) hw h0 (by linarith)
        rw [hr, dirOf_arcPt (vRay t i) hw' h0' (by linarith), show dirOf (vRay t i) (Δ.vlift s) = Δ.d s from Δ.dirOf_vlift s,
          show dirOf (vRay t i) (Δ.vlift s') = Δ.d s' from Δ.dirOf_vlift s'] at hd
        have hss : s' = s := S.inj hs' hs hd
        subst hss
        have ht := arcAngle_arcPt (vRay t i) hw h0 (by linarith)
        rw [hr, arcAngle_arcPt (vRay t i) hw h0' (by linarith)] at ht
        rw [show τ = τ' from Subtype.ext ht.symm]
      · exfalso
        have := tpMk_arcPt_ne_zero (vRay t i) hw h0 (by linarith)
        rw [hr, show (τ' : ℝ) = 0 from h0'.symm, arcPt_zero] at this
        exact this (tpMk_self _)
    · rcases τ'.2.1.lt_or_eq with h0' | h0'
      · exfalso
        have := tpMk_arcPt_ne_zero (vRay t i) hw' h0' (by linarith)
        rw [← hr, show (τ : ℝ) = 0 from h0.symm, arcPt_zero] at this
        exact this (tpMk_self _)
      · exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h0.symm, h0'.symm⟩))
  have hzero : ∀ s, f (BiSusp.mk (Δ.E s) ⟨0, le_rfl, hπ.le⟩) = vertex i := fun s => by
    rw [hf]
    have hz : (0 : ℝ) ∈ Icc 0 (π / 2) := ⟨le_rfl, by linarith⟩
    obtain ⟨-, m2, m3⟩ := S.μ_Vz h s 0
    refine (eq_vertex_iff _ i).2 fun l hl => le_antisymm (not_lt.1 fun hp => ?_) (bary_nonneg _ l)
    rw [S.bary_pol h hz] at hp
    rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
    · exact hl rfl
    · rw [m3, sin_zero, zero_mul] at hp; exact lt_irrefl _ hp
    · rw [m2, sin_zero, zero_mul] at hp; exact lt_irrefl _ hp
  have himg : f '' O = {y | 0 < bary y i} := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact (hbi x (hOK hx)).2 hx
    · intro hy
      have hy : 0 < bary y i := hy
      have hsum : bary y i + (bary y j' + bary y j) = 1 := by
        have := t.tot_foldV y
        rwa [h.tot_eq, t.μ_foldV, t.μ_foldV, t.μ_foldV] at this
      by_cases hv : y = vertex i
      · exact ⟨BiSusp.mk (Δ.E 0) ⟨0, le_rfl, hπ.le⟩, by show BiSusp.ht _ < _; rw [BiSusp.ht_mk]; show (0 : ℝ) < π / 2; linarith, by rw [hzero, hv]⟩
      set q := bary y j' + bary y j with hq
      have hj0 := bary_nonneg y j
      have hj0' := bary_nonneg y j'
      have hq0 : 0 < q := by
        refine lt_of_le_of_ne (by linarith) fun h0 => hv ((eq_vertex_iff y i).2 fun l hl => ?_)
        rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
        · exact absurd rfl hl
        · linarith
        · linarith
      have hvn := norm_pos (t := t) (i := i)
      -- the direction
      obtain ⟨s, hsb, hs1, hs2⟩ : ∃ s, t.μ j (φ s) = bary y j / q ∧ (0 < height y → 0 ≤ sg s) ∧ (height y < 0 → sg s < 0) := by
        rcases lt_or_ge (height y) 0 with h0 | h0
        · obtain ⟨s, hs, e⟩ := S.surjLow (bary y j / q) ⟨div_pos (bary_pos h0.ne j) hq0, by
            rw [div_lt_one hq0]; linarith [bary_pos h0.ne j']⟩
          exact ⟨s, e, fun h' => absurd h' (not_lt.2 h0.le), fun _ => (S.low s hs).1⟩
        · obtain ⟨s, hs, e⟩ := S.surjUp (bary y j / q) ⟨div_nonneg hj0 hq0.le, by rw [div_le_one hq0]; linarith⟩
          exact ⟨s, e, fun _ => (S.up s hs).1, fun h' => absurd h' (not_lt.2 h0)⟩
      -- the angle
      set r := q / (bary y i * ‖t.v i‖) with hr
      have hvn' : 0 < ‖t.v i‖ := inv_pos.1 hvn
      have hr0 : 0 < r := div_pos hq0 (mul_pos hy hvn')
      have ha0 := arctan_pos.2 hr0
      have ha1 := arctan_lt_pi_div_two r
      have hC := cos_arctan_pos r
      have eT : sin (arctan r) = r * cos (arctan r) := by rw [← tan_mul_cos hC.ne', tan_arctan]
      have hsin : 0 < sin (arctan r) := by rw [eT]; exact mul_pos hr0 hC
      refine ⟨BiSusp.mk (Δ.E s) ⟨arctan r, ha0.le, by linarith⟩, by show BiSusp.ht _ < _; rw [BiSusp.ht_mk]; exact ha1, ?_⟩
      rw [hf]
      show mkD (t.nrm (Vz t i φ (s, arctan r))) (sin (arctan r) * sg s) = y
      have hc : 0 < cos (arctan r) / (bary y i * ‖t.v i‖) := div_pos hC (mul_pos hy hvn')
      have eV : Vz t i φ (s, arctan r) = (cos (arctan r) / (bary y i * ‖t.v i‖)) • t.foldV y := by
        obtain ⟨m1, m2, m3⟩ := S.μ_Vz h s (arctan r)
        have ej' : t.μ j' (φ s) = bary y j' / q := by
          have := S.tot s
          rw [hsb] at this
          field_simp at this ⊢; linarith
        refine t.ext_μ fun l => ?_
        rw [t.μ_smul, t.μ_foldV]
        rcases fin3_cases i j j' l h.hj h.hj' h.hjj' with rfl | rfl | rfl
        · rw [m1]; field_simp
        · rw [m3, hsb, eT, hr]; field_simp
        · rw [m2, ej', eT, hr]; field_simp
      rw [eV, t.nrm_smul hc.ne', t.nrm_foldV]
      exact mkD_eq (fun h' => mul_nonneg hsin.le (hs1 h')) fun h' => mul_neg_of_pos_of_neg hsin (hs2 h')
  have hop : IsOpenMap (O.restrict f) := isOpenMap_restrict_of_isCompact hK hO hOK hfc hinj
    (by rw [himg]; exact isOpen_lt continuous_const (continuous_bary i)) fun x hx hx' hy => hx' ((hbi x hx).1 (by rw [himg] at hy; exact hy))
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.mk (Δ.E 0) ⟨0, le_rfl, hπ.le⟩⟩
  let Φ : OpenPartialHomeomorph (BiSusp L) Dbl := OpenPartialHomeomorph.ofContinuousOpenRestrict (hinj.toPartialEquiv f O) (hfc.mono hOK) hop hO
  have hΦ : ∀ x, Φ x = f x := fun x => rfl
  -- one chart of the double near a point of the tube
  have main : ∀ (k : Fin 3) (I : Set ℝ), IsOpen I → (∀ s ∈ I, ∀ τ ∈ Ioo (0 : ℝ) (π / 2), pol t i φ sg (s, τ) ∈ U k ∧
      t.devRay k (pol t i φ sg (s, τ)) = arcPt (vRay t i) (Δ.vlift s) τ) → ∀ s ∈ I, ∀ τ : Icc (0 : ℝ) π, 0 < (τ : ℝ) → (τ : ℝ) < π / 2 →
      ∃ e ∈ Δ.suspStructure.atlas, BiSusp.mk (Δ.E s) τ ∈ e.source ∧ ∃ e' ∈ t.double.atlas, Φ (BiSusp.mk (Δ.E s) τ) ∈ e'.source ∧
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 (BiSusp.mk (Δ.E s) τ), e' (Φ y) = g • e y := by
    intro k I hI hread' s hs τ h0 h1
    obtain ⟨χ, hχ, B, Oo, hOo, hsOo, hχp⟩ := DSApex.exists_suspChart_at Δ s
    refine ⟨χ, hχ, (hχp s hsOo τ h0 (by linarith)).1, t.devK k, ⟨k, rfl⟩, ?_, ((B⁻¹ : GammaP _) : Causal.Flat.lorentz 2), ?_⟩
    · rw [t.devK_source, hΦ, hf]; exact (hread' s hs τ ⟨h0, h1⟩).1
    · refine DSApex.eventually_mkE Δ (Q := fun x => t.devK k (Φ x) = ((B⁻¹ : GammaP _) : Causal.Flat.lorentz 2) • χ x) h0 (by linarith) ?_
      have hc : Continuous fun z : ℝ × Icc (0 : ℝ) π => (z.2 : ℝ) := continuous_subtype_val.comp continuous_snd
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds ((hOo.inter hI).mem_nhds ⟨hsOo, hs⟩),
        hc.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (show (τ : ℝ) ∈ Ioo 0 (π / 2) from ⟨h0, h1⟩))] with z hz hz'
      have hz' : (z.2 : ℝ) ∈ Ioo 0 (π / 2) := hz'
      obtain ⟨a, b⟩ := hread' z.1 hz.2 z.2 hz'
      rw [hΦ, hf, t.devK_apply a, b, (hχp z.1 hz.1 z.2 hz'.1 (by linarith [hz'.2])).2, Subgroup.coe_inv, inv_smul_smul]
  have hreg : ∀ x ∈ O, x ∉ BiSusp.poles L → ∃ e ∈ Δ.suspStructure.atlas, x ∈ e.source ∧ ∃ e' ∈ t.double.atlas, Φ x ∈ e'.source ∧
        ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, e' (Φ y) = g • e y := fun x hx hxp => by
    obtain ⟨s, hs, τ, rfl⟩ := rep x
    have h0 := (BiSusp.notMem_poles_iff.1 hxp).1
    have h1 : (τ : ℝ) < π / 2 := by simpa [O] using hx
    rcases hs.2.lt_or_eq with h2 | h2
    · exact main j (Ioo s₀ (s₀ + 1)) isOpen_Ioo (fun s hs τ hτ => ⟨(S.mem_U h hτ).1 hs, S.read_j h ⟨hs.1, hs.2.le⟩ ⟨hτ.1.le, hτ.2⟩⟩) s ⟨hs.1, h2⟩ τ h0 h1
    · exact main j' (Ioo s₁ (s₁ + 1)) isOpen_Ioo (fun s hs τ hτ => ⟨(S.mem_U h hτ).2 hs, S.read_j' h hs ⟨hτ.1.le, hτ.2⟩⟩) s
        ⟨by rw [h2]; exact S.lt₁, by rw [h2]; linarith [S.lt₀]⟩ τ h0 h1
  have hiso : Δ.suspStructure.IsIso t.double Φ := by
    refine SingularHSStructure.isIso_of_exists_chart (fun x hx => ⟨fun hs => ?_, fun hp => ?_⟩) fun x hx hxs => hreg x hx hxs
    · by_contra hp
      obtain ⟨-, -, -, e', he', h2, -⟩ := hreg x hx hp
      have : Φ x ∈ support t.double.atlas := mem_support.2 ⟨e', he', h2⟩
      rw [t.double.support_eq] at this
      exact this hs
    · obtain ⟨s, -, τ, rfl⟩ := rep x
      have h1 : (τ : ℝ) < π / 2 := by have h' : BiSusp.mk (Δ.E s) τ ∈ O := hx; simpa [O] using h'
      rcases hp with h2 | h2
      · have e : BiSusp.mk (Δ.E s) τ = BiSusp.mk (Δ.E s) ⟨0, le_rfl, hπ.le⟩ := BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h2, rfl⟩))
        exact ⟨i, by rw [hΦ, e, hzero]⟩
      · have h2 : (τ : ℝ) = π := h2
        linarith
  have hN : BiSusp.mk (Δ.E 0) ⟨0, le_rfl, hπ.le⟩ ∈ Φ.source := by
    show BiSusp.ht _ < _; rw [BiSusp.ht_mk]; show (0 : ℝ) < π / 2; linarith
  have hv : Φ (BiSusp.mk (Δ.E 0) ⟨0, le_rfl, hπ.le⟩) = vertex i := hzero 0
  refine ⟨Δ, Φ.symm, ?_, hiso.symm, ?_⟩
  · rw [← hv]; exact Φ.map_source hN
  · rw [← hv, Φ.left_inv hN, BiSusp.ht_mk]

end Sweep

end Corner

/-! ## 7. The type and the signs of a light-like vertex -/

section Vertex

variable (t : SideTriangle) {i j j' : Fin 3}

/-- The three vertices are independent. -/
theorem vol_ne_zero (hj : i ≠ j) (hj' : i ≠ j') (hjj' : j ≠ j') : vol3 (t.v i) (t.v j') (t.v j) ≠ 0 := by
  have hv0 := Corner.v_ne_zero t i
  let p := Corner.vRay t i
  let f : ℂ →ₗ[ℝ] TpHS p := Complex.reLm.smulRight (tpMk p (t.v j')) + Complex.imLm.smulRight (tpMk p (t.v j))
  have hf : ∀ z : ℂ, f z = tpMk p (z.re • t.v j' + z.im • t.v j) := fun z => rfl
  have hinj : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 hz
    have hc : z.re • t.v j' + z.im • t.v j = c • (p : 𝕄) := hc
    rw [show (p : 𝕄) = ‖t.v i‖⁻¹ • t.v i from Corner.coe_vRay] at hc
    have k : ∀ l, l ≠ i → minkB (t.n l) (z.re • t.v j' + z.im • t.v j) = 0 := fun l hl => by
      rw [hc, minkB_smul_right, minkB_smul_right, t.orth i l hl]; ring
    have h1 := k j hj.symm
    have h2 := k j' hj'.symm
    rw [minkB_add_right, minkB_smul_right, minkB_smul_right, t.orth j' j hjj', mul_zero, zero_add] at h1
    rw [minkB_add_right, minkB_smul_right, minkB_smul_right, t.orth j j' hjj'.symm, mul_zero, add_zero] at h2
    exact Complex.ext ((mul_eq_zero.1 h2).resolve_right (t.inside j').ne') ((mul_eq_zero.1 h1).resolve_right (t.inside j).ne')
  let e : ℂ ≃ₗ[ℝ] TpHS p := LinearMap.linearEquivOfInjective f hinj (by rw [finrank_tpHS, Complex.finrank_real_complex])
  have he : ∀ z, e z = f z := fun z => rfl
  have h := vol3_ne_zero p e.symm (w₁ := t.v j') (w₂ := t.v j) (by rw [LinearEquiv.symm_symm, he, hf]; simp) (by rw [LinearEquiv.symm_symm, he, hf]; simp)
  intro h0
  refine h ?_
  have : vol3 (p : 𝕄) (t.v j') (t.v j) = ‖t.v i‖⁻¹ * vol3 (t.v i) (t.v j') (t.v j) := by
    rw [show (p : 𝕄) = ‖t.v i‖⁻¹ • t.v i from Corner.coe_vRay, vol3_eq, vol3_eq]; simp; ring
  rw [this, h0, mul_zero]

/-- **The two cases at a light-like vertex `v_i`.** The ends of the two sides are never on the plane `v_i^⊥`; if they are on its two sides, the normals satisfy `⟨n_j, n_j'⟩ = 1`; if they are on the same side, `⟨n_j, n_j'⟩ = −1`. -/
theorem gram_of_null (hj : i ≠ j) (hj' : i ≠ j') (hjj' : j ≠ j') (h0 : Causal.Flat.minkQ (t.v i) = 0) :
    minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j) ≠ 0 ∧ (minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j) < 0 → minkB (t.n j) (t.n j') = 1) ∧
      (0 < minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j) → minkB (t.n j) (t.n j') = -1) := by
  have q0 : minkB (t.v i) (t.v i) = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact h0
  have key : ∀ {k l : Fin 3}, i ≠ k → i ≠ l → k ≠ l →
      minkB (t.n k) (t.v k) * minkB (t.n k) (t.n l) * minkB (t.v i) (t.v l) = -(minkB (t.n l) (t.v l) * minkB (t.v i) (t.v k)) := by
    intro k l hk hl hkl
    have e := t.eq_sum (t.σ k (t.v k))
    have hs : ∀ f : Fin 3 → 𝕄, ∑ m, f m = f i + (f l + f k) := fun f => by
      rw [Fin.sum_univ_three]
      clear e h0 q0 hj hj' hjj'
      fin_cases i <;> fin_cases k <;> fin_cases l <;> first | exact absurd rfl hk | exact absurd rfl hl | exact absurd rfl hkl | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]; abel)
    rw [hs, Corner.μ_σ_self, show t.μ k (t.v k) = 1 from div_self (t.inside k).ne'] at e
    set c := t.μ l (t.σ k (t.v k)) with hc
    have hB : minkB (t.v i) (t.σ k (t.v k)) = minkB (t.v i) (t.v k) := by
      conv_lhs => rw [← Corner.σ_v (t := t) (i := i) hk.symm]
      exact minkB_minkRefl _ _ _
    rw [e, minkB_add_right, minkB_add_right, minkB_smul_right, minkB_smul_right, minkB_smul_right, q0] at hB
    have hc' : c * minkB (t.n l) (t.v l) = -2 * minkB (t.n k) (t.v k) * minkB (t.n k) (t.n l) := by
      rw [hc, SideTriangle.μ, div_mul_cancel₀ _ (t.inside l).ne', t.σ_apply, minkB_sub_right, minkB_smul_right, t.orth k l hkl.symm, minkB_comm (t.n l) (t.n k)]; ring
    linear_combination (1 / 2) * minkB (t.v i) (t.v l) * hc' - (1 / 2) * minkB (t.n l) (t.v l) * hB
  have k1 := key hj hj' hjj'
  have k2 := key hj' hj hjj'.symm
  rw [minkB_comm (t.n j') (t.n j)] at k2
  have x0 := t.inside j
  have y0 := t.inside j'
  set x := minkB (t.n j) (t.v j)
  set y := minkB (t.n j') (t.v j')
  set a := minkB (t.v i) (t.v j') with ha
  set b := minkB (t.v i) (t.v j) with hb
  set g := minkB (t.n j) (t.n j')
  have hzero : a = 0 → b = 0 → False := fun h1 h2 => by
    have hall : ∀ z, minkB (t.v i) z = 0 := fun z => by
      have hs : ∀ m : Fin 3, minkB (t.v i) (t.v m) = 0 := fun m => by
        rcases fin3_cases i j j' m hj hj' hjj' with rfl | rfl | rfl
        · exact q0
        · exact h2
        · exact h1
      rw [t.eq_sum z, Fin.sum_univ_three, minkB_add_right, minkB_add_right, minkB_smul_right, minkB_smul_right, minkB_smul_right, hs, hs, hs]; ring
    have := t.inside i
    rw [minkB_comm, hall] at this
    exact lt_irrefl _ this
  have ha0 : a ≠ 0 := fun h1 => hzero h1 (by
    rw [h1, mul_zero] at k1
    exact (mul_eq_zero.1 (neg_eq_zero.1 k1.symm)).resolve_left y0.ne')
  have hb0 : b ≠ 0 := fun h1 => hzero (by
    rw [h1, mul_zero] at k2
    exact (mul_eq_zero.1 (neg_eq_zero.1 k2.symm)).resolve_left x0.ne') h1
  have hab := mul_ne_zero ha0 hb0
  have hg2 : g ^ 2 = 1 := by
    have : (x * y * (a * b)) * (g ^ 2 - 1) = 0 := by linear_combination (y * g * b) * k1 - (y * b) * k2
    have h1 := (mul_eq_zero.1 this).resolve_left (mul_ne_zero (mul_pos x0 y0).ne' hab)
    linarith
  have hs : x * a ^ 2 * g = -(y * (a * b)) := by linear_combination a * k1
  have hxa : 0 < x * a ^ 2 := mul_pos x0 (by positivity)
  refine ⟨hab, fun h1 => ?_, fun h1 => ?_⟩
  · have hg : 0 < g := by
      by_contra hc; push Not at hc
      have := mul_nonneg hxa.le (neg_nonneg.2 hc)
      have := mul_neg_of_pos_of_neg y0 h1
      linarith
    nlinarith
  · have hg : g < 0 := by
      by_contra hc; push Not at hc
      have := mul_nonneg hxa.le hc
      have := mul_pos y0 h1
      linarith
    nlinarith

/-- **The other case**: near a light-like point `v`, the ray of `v + ε w` with `⟨v, w⟩ < 0` is time-like. If the ends of the two sides at the vertex are both on this side of `v^⊥`, so is every direction of the triangle: it reaches the vertex inside `ℍ²`, and there is no light-like direction. -/
theorem timelike_near {v w : 𝕄} (hv : Causal.Flat.minkQ v = 0) (hw : minkB v w < 0) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, Causal.Flat.minkQ (v + ε • w) < 0 := by
  refine ⟨-minkB v w / (|Causal.Flat.minkQ w| + 1), by have := abs_nonneg (Causal.Flat.minkQ w); exact div_pos (by linarith) (by linarith), fun ε hε => ?_⟩
  have h1 := abs_nonneg (Causal.Flat.minkQ w)
  have h2 := (lt_div_iff₀ (by linarith)).1 hε.2
  have h3 : ε * Causal.Flat.minkQ w ≤ ε * |Causal.Flat.minkQ w| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.1.le
  rw [Causal.Flat.minkQ_add, hv, Causal.Flat.minkQ_smul, minkB_smul_right]
  have : ε * (2 * minkB v w + ε * Causal.Flat.minkQ w) < 0 := mul_neg_of_pos_of_neg hε.1 (by nlinarith [hε.1])
  linarith

/-- **What happens for the other sign**, at a light-like vertex `v_i` of any triangle: if the ends `v_j`, `v_j'` of its two sides are both on the time-like side of `v_i^⊥`, then `⟨n_j, n_j'⟩ = −1`, and the triangle reaches `v_i` from inside `ℍ²` in every direction, so in no light-like one. Such a vertex is not of the kind of `exists_link_lightlike`; its link is not studied here. -/
theorem other_sign (hj : i ≠ j) (hj' : i ≠ j') (hjj' : j ≠ j') (h0 : Causal.Flat.minkQ (t.v i) = 0)
    (h1 : minkB (t.v i) (t.v j) < 0) (h2 : minkB (t.v i) (t.v j') < 0) : minkB (t.n j) (t.n j') = -1 ∧
      ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 < a + b → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, Causal.Flat.minkQ (t.v i + ε • (a • t.v j + b • t.v j')) < 0 := by
  refine ⟨(gram_of_null t hj hj' hjj' h0).2.2 (mul_pos_of_neg_of_neg h2 h1), fun a b ha hb hab => timelike_near h0 ?_⟩
  rw [minkB_add_right, minkB_smul_right, minkB_smul_right]
  rcases ha.lt_or_eq with h | h
  · nlinarith [mul_neg_of_pos_of_neg h h1, mul_nonneg hb (neg_pos.2 h2).le]
  · have hb' : 0 < b := by linarith
    nlinarith [mul_neg_of_pos_of_neg hb' h2, mul_nonneg ha (neg_pos.2 h1).le]

variable {t}

/-- **A light-like vertex whose two sides end on the two sides of the light-like plane is a light-like singular point of degree `2`**, future if `v_i` is, past if it is. **The two signs**: positive in the gluing-map convention (`IsPositiveGlue`), not positive in the holonomy convention (`¬ IsPositive`). -/
theorem exists_link_lightlike (hj : i ≠ j) (hj' : i ≠ j') (hjj' : j ≠ j') (h0 : Causal.Flat.minkQ (t.v i) = 0)
    (hneg : minkB (t.v i) (t.v j') * minkB (t.v i) (t.v j) < 0) {b : Bool} (hb : bif b then 0 < (t.v i).1 else (t.v i).1 < 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), t.double.IsApexLink (vertex i) C ∧ C.pt = DSTriangle.ray (t.v i) ∧
      C.HasType (.lightlike b false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      (C.IsPositiveGlue ∧ C.IsLightlikePositiveGlue) ∧ (¬ C.IsPositive ∧ C.IsLightlikeNegative) := by
  have main : ∀ {j j' : Fin 3}, Corner t i j j' → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), t.double.IsApexLink (vertex i) C ∧
      C.pt = DSTriangle.ray (t.v i) ∧ C.HasType (.lightlike b false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      (C.IsPositiveGlue ∧ C.IsLightlikePositiveGlue) ∧ (¬ C.IsPositive ∧ C.IsLightlikeNegative) := by
    intro j j' h
    obtain ⟨L, _, cs, hcs, hL, Δ, s₀, s₁, φ, sg, S, θ, a, b', hab, hw, hnf⟩ := h.exists_sweep
    have hP := S.isApexLink h
    set C := GammaLinkCircle.mk (Corner.vRay t i) cs hcs hL with hC
    have hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by
      show Causal.Flat.minkQ (Corner.vRay t i : 𝕄) = 0
      rw [Corner.coe_vRay, Causal.Flat.minkQ_smul, h.null, mul_zero]
    have hpt : C.pt ∈ HS.piece 2 (GX.bdPiece b) := by
      have e : (C.pt : 𝕄).1 = ‖t.v i‖⁻¹ * (t.v i).1 := by
        show (Corner.vRay t i : 𝕄).1 = _
        rw [Corner.coe_vRay]; rfl
      have hn := Corner.norm_pos (t := t) (i := i)
      cases b
      · refine ⟨hp, ?_⟩
        rw [e]; exact mul_neg_of_pos_of_neg hn hb
      · refine ⟨hp, ?_⟩
        rw [e]; exact mul_pos hn hb
    obtain ⟨hneg, hpg, hnp, hnP, hreg⟩ := hw.lightlike hp hab hnf
    obtain ⟨hθ, E, D, f, hD, hf, hfb⟩ := hw
    obtain ⟨-, g, hfg, hfix, hgb, hg, hg1⟩ := wedge_factor hp.ge hf hab hfb hnf
    have hpar : GTilde.IsParabolic g := (isParabolic_iff_ne_one_of_lift hp hg hfix).2 hg1
    have ht : C.HasType (.lightlike b false 2) :=
      ⟨θ, hθ, E, D, f, hD, HS.mem_piece_iff_region.1 hpt, by norm_num, g, hfix, hpar, hfg, fun x => hneg.apply_le_of_isLiftedDev hθ hD hfix hfg x⟩
    exact ⟨L, inferInstance, C, hP, rfl, ht, by rw [GammaLinkCircle.hasType_iff.1 ht]; rfl, hreg, ⟨hpg.isPositiveGlue, hpg⟩, hnP, hneg⟩
  rcases lt_or_gt_of_ne (vol_ne_zero t hj hj' hjj') with hv | hv
  · refine main (j := j') (j' := j) ⟨hj', hj, hjj'.symm, h0, ?_, by rw [mul_comm]; exact hneg⟩
    have : vol3 (t.v i) (t.v j) (t.v j') = -vol3 (t.v i) (t.v j') (t.v j) := by rw [vol3_eq, vol3_eq]; ring
    linarith
  · exact main ⟨hj, hj', hjj', h0, hv, hneg⟩

end Vertex

/-! ## 8. The triangle: one vertex in `dS²`, two on `∂ℍ²₋` -/

/-- Two past light-like vectors which are not proportional have a negative product. -/
theorem minkB_neg_of_null {u w : 𝕄} (hu : Causal.Flat.minkQ u = 0) (hw : Causal.Flat.minkQ w = 0) (u0 : u.1 < 0) (w0 : w.1 < 0)
    (hne : ∀ c : ℝ, w ≠ c • u) : minkB u w < 0 := by
  have h1 : minkB (-u) (-w) ≤ 0 := minkB_le_zero_of_isFutureCausal ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, hu]⟩
    ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, hw]⟩
  rw [minkB_neg_neg] at h1
  refine lt_of_le_of_ne h1 fun h0 => hne (w.1 / u.1) ?_
  rw [minkQ_coords] at hu hw
  rw [minkB_coords] at h0
  set a := u.1; set x := u.2 0; set y := u.2 1
  set b := w.1; set x' := w.2 0; set y' := w.2 1
  have hc : x * y' - y * x' = 0 := by
    have : (x * y' - y * x') ^ 2 = 0 := by
      have e1 : x ^ 2 + y ^ 2 = a ^ 2 := by linarith
      have e2 : x' ^ 2 + y' ^ 2 = b ^ 2 := by linarith
      have e3 : x * x' + y * y' = a * b := by linarith
      calc (x * y' - y * x') ^ 2 = (x ^ 2 + y ^ 2) * (x' ^ 2 + y' ^ 2) - (x * x' + y * y') ^ 2 := by ring
        _ = 0 := by rw [e1, e2, e3]; ring
    exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  have ha := u0.ne
  refine mink3_ext ?_ ?_ ?_
  · show b = b / a * a
    field_simp
  · show x' = b / a * x
    have : a * (a * x' - b * x) = 0 := by linear_combination (-x') * hu + x * h0 - y * hc
    have := (mul_eq_zero.1 this).resolve_left ha
    field_simp; linarith
  · show y' = b / a * y
    have : a * (a * y' - b * y) = 0 := by linear_combination (-y') * hu + y * h0 + x * hc
    have := (mul_eq_zero.1 this).resolve_left ha
    field_simp; linarith

/-- **A triangle of `HS²` with one vertex `v₀ ∈ dS²` and two vertices `v₁`, `v₂` on `∂ℍ²₋`**, with `⟨v₀, v₁⟩ > 0` and `⟨v₀, v₂⟩ > 0`. -/
structure PhotonTriangle extends SideTriangle where
  v₀_unit : Causal.Flat.minkQ (v 0) = 1
  v₁_null : Causal.Flat.minkQ (v 1) = 0
  v₂_null : Causal.Flat.minkQ (v 2) = 0
  past₁ : (v 1).1 < 0
  past₂ : (v 2).1 < 0
  pos₁ : 0 < minkB (v 0) (v 1)
  pos₂ : 0 < minkB (v 0) (v 2)

namespace PhotonTriangle

variable (T : PhotonTriangle)

theorem null {i : Fin 3} (hi : i ≠ 0) : Causal.Flat.minkQ (T.v i) = 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact T.v₁_null
  · exact T.v₂_null

theorem past {i : Fin 3} (hi : i ≠ 0) : (T.v i).1 < 0 := by
  fin_cases i
  · exact absurd rfl hi
  · exact T.past₁
  · exact T.past₂

theorem fc {i : Fin 3} (hi : i ≠ 0) : IsFutureCausal (-T.v i) :=
  ⟨by rw [Prod.fst_neg]; linarith [T.past hi], by rw [Causal.Flat.minkQ_neg, T.null hi]⟩

theorem minkB₁₂ : minkB (T.v 1) (T.v 2) < 0 := by
  refine minkB_neg_of_null T.v₁_null T.v₂_null T.past₁ T.past₂ fun c hc => ?_
  have := T.inside 2
  rw [hc, minkB_smul_right, T.orth 1 2 (by decide), mul_zero] at this
  exact lt_irrefl _ this

/-- At `v₁` and at `v₂` the two sides end on the two sides of the light-like plane: this is where `⟨v₀, v_i⟩ > 0` is used. -/
theorem neg₁ : minkB (T.v 1) (T.v 2) * minkB (T.v 1) (T.v 0) < 0 :=
  mul_neg_of_neg_of_pos T.minkB₁₂ (by rw [minkB_comm]; exact T.pos₁)

theorem neg₂ : minkB (T.v 2) (T.v 1) * minkB (T.v 2) (T.v 0) < 0 :=
  mul_neg_of_neg_of_pos (by rw [minkB_comm]; exact T.minkB₁₂) (by rw [minkB_comm]; exact T.pos₂)

/-- The normals of the sides at `v₁` and at `v₂`: the gluing there is parabolic. -/
theorem gram : minkB (T.n 0) (T.n 2) = 1 ∧ minkB (T.n 0) (T.n 1) = 1 :=
  ⟨(gram_of_null T.toSideTriangle (i := 1) (j := 0) (j' := 2) (by decide) (by decide) (by decide) T.v₁_null).2.1 T.neg₁,
    (gram_of_null T.toSideTriangle (i := 2) (j := 0) (j' := 1) (by decide) (by decide) (by decide) T.v₂_null).2.1 T.neg₂⟩

/-- **`v₁` and `v₂` are light-like particles**: light-like singular points of degree `2`, past, of non-trivial (parabolic) holonomy. **The two signs**: `IsPositiveGlue`, the gluing-map convention, holds; `IsPositive`, the holonomy convention, does not. -/
theorem isApexLink {i : Fin 3} (hi : i ≠ 0) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), T.double.IsApexLink (vertex i) C ∧ C.pt = DSTriangle.ray (T.v i) ∧
      C.HasType (.lightlike false false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      (C.IsPositiveGlue ∧ C.IsLightlikePositiveGlue) ∧ (¬ C.IsPositive ∧ C.IsLightlikeNegative) := by
  fin_cases i
  · exact absurd rfl hi
  · exact exists_link_lightlike (t := T.toSideTriangle) (i := 1) (j := 0) (j' := 2) (by decide) (by decide) (by decide) T.v₁_null T.neg₁ (b := false) T.past₁
  · exact exists_link_lightlike (t := T.toSideTriangle) (i := 2) (j := 0) (j' := 1) (by decide) (by decide) (by decide) T.v₂_null T.neg₂ (b := false) T.past₂

/-! ### The vertex `v₀` -/

/-- **The two time-like planes through `v₀` do not meet in `ℍ²`**: `⟨n₁, n₂⟩ < −1`. -/
theorem gram_lt : minkB (T.n 1) (T.n 2) < -1 := by
  set c := minkB (T.n 1) (T.n 2) with hc
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have o1 : minkB (T.n 1) (T.v 0) = 0 := T.orth 0 1 (by decide)
  have o2 : minkB (T.n 2) (T.v 0) = 0 := T.orth 0 2 (by decide)
  have o12 : minkB (T.n 1) (T.v 2) = 0 := T.orth 2 1 (by decide)
  have o21 : minkB (T.n 2) (T.v 1) = 0 := T.orth 1 2 (by decide)
  have i1 := T.inside 1
  have i2 := T.inside 2
  have hv0 : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
  set p := T.n 1 - c • T.n 2 with hp
  have p1 : minkB p (T.v 1) = minkB (T.n 1) (T.v 1) := by
    rw [hp, minkB_sub_left, minkB_smul_left, o21]; ring
  have p2 : minkB p (T.v 2) = -c * minkB (T.n 2) (T.v 2) := by
    rw [hp, minkB_sub_left, minkB_smul_left, o12]; ring
  have p0 : minkB p (T.v 0) = 0 := by rw [hp, minkB_sub_left, minkB_smul_left, o1, o2]; ring
  have pn : minkB p (T.n 2) = 0 := by rw [hp, minkB_sub_left, minkB_smul_left, u, ← hc]; ring
  have pne : p ≠ 0 := fun h => by rw [h, minkB_zero_left] at p1; linarith
  have pQ : minkB p p = 1 - c ^ 2 := by
    have : minkB p p = minkB p (T.n 1) - c * minkB p (T.n 2) := by
      conv_lhs => rw [hp]
      rw [← hp, minkB_sub_right, minkB_smul_right]
    rw [this, pn, hp, minkB_sub_left, minkB_smul_left, u, minkB_comm (T.n 2) (T.n 1), ← hc]; ring
  have hle : 1 ≤ c ^ 2 := by
    have h := vol3_sq_eq_neg_gram (T.v 0) p (T.n 2)
    rw [hv0, u, pn, pQ, minkB_comm (T.v 0) p, p0, minkB_comm (T.v 0) (T.n 2), o2] at h
    nlinarith [sq_nonneg (vol3 (T.v 0) p (T.n 2))]
  by_contra hcon
  push Not at hcon
  have hq : Causal.Flat.minkQ p ≤ 0 := by rw [Causal.Flat.minkQ_eq_minkB, pQ]; linarith
  rcases hcon.lt_or_eq with h1 | h1
  · have hc1 : 0 < c := by nlinarith
    have s1 : 0 < minkB p (T.v 1) := by rw [p1]; exact i1
    have s2 : minkB p (T.v 2) < 0 := by rw [p2]; nlinarith
    rcases le_total p.1 0 with h | h
    · have := minkB_le_zero_of_isFutureCausal (z := -p) ⟨by rw [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg]; exact hq⟩ (T.fc (i := 1) (by decide))
      rw [minkB_neg_neg] at this; linarith
    · have := minkB_le_zero_of_isFutureCausal (z := p) ⟨h, hq⟩ (T.fc (i := 2) (by decide))
      rw [minkB_neg_right] at this; linarith
  · have pn1 : minkB p (T.n 1) = 0 := by
      rw [hp, minkB_sub_left, minkB_smul_left, u, minkB_comm (T.n 2) (T.n 1), ← hc, ← h1]; ring
    have e := T.eq_sum p
    have m1 : T.μ 1 p = 0 := T.μ_eq_zero_iff.2 (by rw [minkB_comm]; exact pn1)
    have m2 : T.μ 2 p = 0 := T.μ_eq_zero_iff.2 (by rw [minkB_comm]; exact pn)
    rw [Fin.sum_univ_three, m1, m2, zero_smul, zero_smul, add_zero, add_zero] at e
    have m0 : T.μ 0 p = 0 := by
      have := p0
      rw [e, minkB_smul_left, hv0, mul_one] at this; exact this
    exact pne (by rw [e, m0, zero_smul])

/-- **The rapidity `ℓ` between the two sides through `v₀`**: `cosh ℓ = −⟨n₁, n₂⟩`. -/
def rap : ℝ := arcosh (-minkB (T.n 1) (T.n 2))

theorem rap_pos : 0 < T.rap := arcosh_pos (by linarith [T.gram_lt])

theorem cosh_rap : cosh T.rap = -minkB (T.n 1) (T.n 2) := cosh_arcosh (by linarith [T.gram_lt])

/-- **Every such triangle can be put in the normal position of `GX.GottHole.IsNormal`** by an element of `SO₀(1,2)`. -/
theorem exists_isNormal : ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), GottHole.IsNormal (T.toSideTriangle.map g) j j' T.rap := by
  have u : ∀ k, minkB (T.n k) (T.n k) = 1 := fun k => by rw [← Causal.Flat.minkQ_eq_minkB, T.unit]
  have hv0 : minkB (T.v 0) (T.v 0) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact T.v₀_unit
  have hs := sinh_pos_iff.2 T.rap_pos
  have hcs := cosh_sq_sub_sinh_sq T.rap
  have main : ∀ j j' : Fin 3, j ≠ 0 → j' ≠ 0 → j ≠ j' → minkB (T.n j) (T.n j') = -cosh T.rap → 0 < vol3 (T.n j) (T.v 0) (T.n j') →
      ∃ (g : Causal.Flat.lorentz 2) (j j' : Fin 3), GottHole.IsNormal (T.toSideTriangle.map g) j j' T.rap := by
    intro j j' hj hj' hjj' hg hvol
    set ℓ := T.rap
    set a : 𝕄 := (sinh ℓ)⁻¹ • T.n j + ((sinh ℓ)⁻¹ * cosh ℓ) • T.n j' with ha
    have F : IsOrthoFrame2 a (T.v 0) (T.n j') := by
      refine ⟨?_, hv0, u j', ?_, ?_, ?_⟩
      · simp only [ha, minkB_add_left, minkB_add_right, minkB_smul_left, minkB_smul_right, u, minkB_comm (T.n j') (T.n j), hg]
        field_simp
        linear_combination -hcs
      · rw [ha, minkB_add_left, minkB_smul_left, minkB_smul_left, T.orth 0 j hj, T.orth 0 j' hj']; ring
      · rw [ha, minkB_add_left, minkB_smul_left, minkB_smul_left, u, hg]; ring
      · rw [minkB_comm]; exact T.orth 0 j' hj'
    have haf : 0 < a.1 := by
      have hq : Causal.Flat.minkQ a < 0 := by rw [Causal.Flat.minkQ_eq_minkB, F.aa]; norm_num
      refine (Causal.Flat.isFutureTimelike_of_minkB_neg hq (u := -T.v j') (T.fc hj') ?_).1
      rw [minkB_neg_right, ha, minkB_add_left, minkB_smul_left, minkB_smul_left, T.orth j' j hjj']
      have := T.inside j'
      have h2 : 0 < (sinh ℓ)⁻¹ * cosh ℓ := mul_pos (inv_pos.2 hs) (cosh_pos _)
      nlinarith [mul_pos h2 this]
    have hv1 : vol3 a (T.v 0) (T.n j') = 1 := by
      refine F.vol3_eq_one ?_
      have : vol3 a (T.v 0) (T.n j') = (sinh ℓ)⁻¹ * vol3 (T.n j) (T.v 0) (T.n j') := by
        rw [ha, vol3_eq, vol3_eq]; simp; ring
      rw [this]; exact mul_pos (inv_pos.2 hs) hvol
    let G : Causal.Flat.lorentz 2 := ⟨F.toLin, F.toLin_mem_lorentz haf hv1⟩
    have hinv : ∀ w z : 𝕄, F.toLin w = z → ((G⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) z = w := fun w z h => by
      show F.toLin.symm z = w
      rw [← h, LinearEquiv.symm_apply_apply]
    refine ⟨G⁻¹, j, j', hj, hj', hjj', T.rap_pos, ?_, ?_, ?_⟩
    · refine hinv _ _ ?_
      rw [F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3]; simp
    · refine hinv _ _ ?_
      rw [F.toLin_mink3, ha, zero_smul, add_zero, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hs.ne', ← mul_assoc, mul_inv_cancel₀ hs.ne']
      module
  have h12 : minkB (T.n 1) (T.n 2) = -cosh T.rap := by rw [T.cosh_rap]; ring
  have hsq : 0 < vol3 (T.n 1) (T.v 0) (T.n 2) ^ 2 := by
    rw [vol3_sq_eq_neg_gram, u, u, hv0, T.orth 0 1 (by decide), h12, minkB_comm (T.v 0) (T.n 2), T.orth 0 2 (by decide)]
    nlinarith [mul_pos hs hs]
  rcases lt_trichotomy (vol3 (T.n 1) (T.v 0) (T.n 2)) 0 with h | h | h
  · refine main 2 1 (by decide) (by decide) (by decide) (by rw [minkB_comm]; exact h12) ?_
    have : vol3 (T.n 2) (T.v 0) (T.n 1) = -vol3 (T.n 1) (T.v 0) (T.n 2) := by rw [vol3_eq, vol3_eq]; ring
    linarith
  · rw [h] at hsq; norm_num at hsq
  · exact main 1 2 (by decide) (by decide) (by decide) h12 h

/-- **`v₀` is a future BTZ-like point of the double.** -/
theorem btzFuture : ExtLeafProduct.IsBTZOfSign T.double true (vertex 0) := by
  obtain ⟨g, j, j', h⟩ := T.exists_isNormal
  obtain ⟨L, _, C, hC, ht⟩ := h.btzFuture
  exact ⟨L, inferInstance, C, SingularHSStructure.IsApexLink.of_isIso_refl (T.toSideTriangle.isIso_map g) hC, ht⟩

/-! ### The double is a closed causal singular HS-sphere -/

theorem vertex_zero_mem : vertex 0 ∈ T.double.singPiece .deSitter := by
  obtain ⟨L, _, C, hC, ht⟩ := T.btzFuture
  exact ⟨L, inferInstance, C, hC, (GammaLinkCircle.btz_data (Or.inr ht)).1⟩

/-- `v₁` and `v₂` are in `𝒫(Σ)`. -/
theorem vertex_mem_photon {i : Fin 3} (hi : i ≠ 0) : vertex i ∈ T.double.photonPart := by
  obtain ⟨L, _, C, hC, hp, -⟩ := T.isApexLink hi
  refine hC.mem_photonPart_iff_minkQ.2 ?_
  rw [hp, DSTriangle.coe_ray (Corner.v_ne_zero T.toSideTriangle i), Causal.Flat.minkQ_smul, T.null hi, mul_zero]

theorem isSingularHSSurface : IsSingularHSSurface Dbl T.double := by
  refine ⟨isTopologicalSurface_dbl, ?_, ?_⟩
  · have : T.double.sing.Finite := finite_range _
    haveI := this.to_subtype
    infer_instance
  · rintro _ ⟨i, rfl⟩
    by_cases hi : i = 0
    · subst hi
      obtain ⟨L, _, C, ⟨Δ, φ, h1, h2, -⟩, -⟩ := T.btzFuture
      exact ⟨L, inferInstance, C, Δ, φ, h1, h2⟩
    · obtain ⟨L, _, C, ⟨Δ, φ, h1, h2, -⟩, -⟩ := T.isApexLink hi
      exact ⟨L, inferInstance, C, Δ, φ, h1, h2⟩

theorem no_highDegree (x : Dbl) (hx : x ∈ T.double.sing) : ¬ T.double.HasHighDegreeAt x := by
  obtain ⟨i, rfl⟩ := hx
  rintro ⟨L, _, C, hC, hd⟩
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L', _, C', hC', ht⟩ := T.btzFuture
    rw [hC'.linkType_eq hC, GammaLinkCircle.hasType_iff.1 ht] at hd
    exact hd
  · obtain ⟨L', _, C', hC', -, ht, -⟩ := T.isApexLink hi
    rw [hC'.linkType_eq hC, GammaLinkCircle.hasType_iff.1 ht] at hd
    have hd : (4 : ℤ) ≤ 2 := hd
    norm_num at hd

/-- **Causal**: no singular point of degree `≥ 4`, no closed causal curve. -/
theorem isCausal : T.double.IsCausal := ⟨T.no_highDegree, GottHole.no_ccc_double T.toSideTriangle⟩

/-- **The double is a closed causal singular HS-surface.** -/
theorem surface : HyphypNonPositive.IsClosedCausalHSSurface T.double := Thierry.surface_of_sphere T.isSingularHSSurface T.isCausal ⟨homeoSph2⟩

/-- **The sign in the gluing-map convention**: every singular point has it. -/
theorem isPositiveGlue : T.double.IsPositiveGlue := by
  rintro _ ⟨i, rfl⟩
  by_cases hi : i = 0
  · subst hi
    obtain ⟨L, _, C, hC, ht⟩ := T.btzFuture
    exact ⟨L, inferInstance, C, hC, GammaLinkCircle.btz_isPositiveGlue (Or.inr ht)⟩
  · obtain ⟨L, _, C, hC, -, -, -, -, h, -⟩ := T.isApexLink hi
    exact ⟨L, inferInstance, C, hC, h.1⟩

/-- **The sign in the holonomy convention**: the two photons do not have it, whatever link is taken. -/
theorem neg_isPositive : ¬ T.double.IsPositive := fun h => by
  obtain ⟨L, _, C, hC, -, -, -, -, -, hn, -⟩ := T.isApexLink (i := 1) (by decide)
  obtain ⟨L', _, C', hC', hp⟩ := h _ ⟨1, rfl⟩
  exact hn (hC'.isPositive hC hp)

/-! ### The hyperbolic parts -/

/-- **The triangle has no point in the closure of `ℍ²₊`.** -/
theorem foldV_past {y : Dbl} (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) : (T.foldV y).1 < 0 := by
  have hsum : bary y 0 + bary y 1 + bary y 2 = 1 := by rw [← Fin.sum_univ_three]; exact sum_bary y
  have e : T.foldV y = bary y 0 • T.v 0 + (bary y 1 • T.v 1 + bary y 2 • T.v 2) := by
    rw [SideTriangle.foldV, Fin.sum_univ_three, add_assoc]
  have b0 := bary_nonneg y 0
  have b1 := bary_nonneg y 1
  have b2 := bary_nonneg y 2
  have p1 := T.past₁
  have p2 := T.past₂
  -- `−(b₁ v₁ + b₂ v₂)` is future causal
  have hw : IsFutureCausal (-(bary y 1 • T.v 1 + bary y 2 • T.v 2)) := by
    refine ⟨?_, ?_⟩
    · simp only [Prod.fst_neg, Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      nlinarith [mul_nonneg b1 (neg_pos.2 p1).le, mul_nonneg b2 (neg_pos.2 p2).le]
    · rw [Causal.Flat.minkQ_neg, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, T.v₁_null, T.v₂_null, minkB_smul_left, minkB_smul_right]
      have := mul_nonneg (mul_nonneg b1 b2) (neg_pos.2 T.minkB₁₂).le
      nlinarith
  by_contra hf
  push Not at hf
  rcases b0.lt_or_eq with h0 | h0
  · have e2 : bary y 0 • T.v 0 = T.foldV y + -(bary y 1 • T.v 1 + bary y 2 • T.v 2) := by rw [e]; abel
    have h2 : IsFutureCausal (bary y 0 • T.v 0) := by rw [e2]; exact isFutureCausal_add ⟨hf, h⟩ hw
    have := h2.2
    rw [Causal.Flat.minkQ_smul, T.v₀_unit] at this
    nlinarith
  · rw [e, ← h0, zero_smul, zero_add] at hf
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at hf
    rcases b1.lt_or_eq with h1 | h1
    · nlinarith [mul_neg_of_pos_of_neg h1 p1, mul_nonneg b2 (neg_pos.2 p2).le]
    · have h2 : 0 < bary y 2 := by linarith
      nlinarith [mul_neg_of_pos_of_neg h2 p2, mul_nonneg b1 (neg_pos.2 p1).le]

theorem minkQ_devK {k : Fin 3} {y : Dbl} (hy : y ∈ U k) : ∃ c > 0, Causal.Flat.minkQ (T.devK k y : 𝕄) = c * Causal.Flat.minkQ (T.foldV y) := by
  have hc : 0 < ‖T.devV k y‖⁻¹ ^ 2 := pow_pos (inv_pos.2 (norm_pos_iff.2 (T.devV_ne_zero k y))) 2
  refine ⟨_, hc, ?_⟩
  rw [T.devK_apply hy, T.coe_devRay, Causal.Flat.minkQ_smul]
  congr 1
  unfold SideTriangle.devV
  split_ifs
  · rfl
  · exact minkQ_minkRefl _ _

/-- A causal value in a chart is past. -/
theorem devK_past {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (h : Causal.Flat.minkQ (T.foldV y) ≤ 0) : IsFutureCausal (-(T.devK k y : 𝕄)) := by
  have h1 : IsFutureCausal (-T.foldV y) := ⟨by rw [Prod.fst_neg]; linarith [T.foldV_past h], by rw [Causal.Flat.minkQ_neg]; exact h⟩
  have h2 : IsFutureCausal (-T.devV k y) := by
    unfold SideTriangle.devV
    split_ifs
    · exact h1
    · rw [← map_neg]; exact isFutureCausal_minkRefl (T.unit k) h1
  have hc : 0 < ‖T.devV k y‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (T.devV_ne_zero k y))
  rw [T.devK_apply hy, T.coe_devRay, ← smul_neg]
  exact ⟨by rw [Prod.smul_fst, smul_eq_mul]; exact mul_nonneg hc.le h2.1, by rw [Causal.Flat.minkQ_smul]; exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h2.2⟩

theorem mem_regPiece {k : Fin 3} {y : Dbl} (hy : y ∈ U k) (P : HSPiece) : y ∈ T.double.regPiece P ↔ T.devK k y ∈ HS.piece 2 P := by
  have he : T.devK k ∈ T.double.atlas := ⟨k, rfl⟩
  have hs : y ∈ (T.devK k).source := by rw [T.devK_source]; exact hy
  exact ⟨fun h => (SingularHSStructure.mem_regPiece_iff.1 h).2 _ he hs, fun h => ⟨_, he, hs, h⟩⟩

/-- **No singular point is hyperbolic**, future or past. -/
theorem vertex_notMem_hypPart (i : Fin 3) (b : Bool) : vertex i ∉ T.double.hypPart b := by
  by_cases hi : i = 0
  · subst hi
    exact fun h => Set.disjoint_left.1 (T.double.disjoint_hypPart_dsPart b) h (Or.inr T.vertex_zero_mem)
  · intro h
    refine T.vertex_mem_photon hi (Or.inl ?_)
    cases b
    · exact Or.inr h
    · exact Or.inl h

theorem disjoint_sing (b : Bool) : Disjoint (T.double.hypPart b) T.double.sing :=
  Set.disjoint_left.2 fun _ h ⟨i, hi⟩ => T.vertex_notMem_hypPart i b (hi ▸ h)

/-- **`ℍ²₋(Σ)` is the past time-like part of the double.** -/
theorem hypPart_false : T.double.hypPart false = {y | Causal.Flat.minkQ (T.foldV y) < 0} := by
  ext y
  by_cases hs : y ∈ range vertex
  · obtain ⟨i, rfl⟩ := hs
    refine iff_of_false (T.vertex_notMem_hypPart i false) fun h => ?_
    have h' : Causal.Flat.minkQ (T.foldV (vertex i)) < 0 := h
    rw [T.foldV_vertex] at h'
    by_cases hi : i = 0
    · subst hi; rw [T.v₀_unit] at h'; norm_num at h'
    · rw [T.null hi] at h'; exact lt_irrefl _ h'
  · obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
    have h1 : y ∈ T.double.hypPart false ↔ y ∈ T.double.regPiece (hypPiece false) :=
      or_iff_left fun h => hs (T.double.singPiece_subset_sing _ h)
    rw [h1, T.mem_regPiece hk]
    obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
    constructor
    · intro h
      have := minkQ_lt_zero_of_mem_hypPiece h
      rw [e] at this
      show Causal.Flat.minkQ (T.foldV y) < 0
      exact neg_of_mul_neg_right this hc.le
    · intro h
      have h' : Causal.Flat.minkQ (T.foldV y) < 0 := h
      have h2 := T.devK_past hk h'.le
      have h3 : Causal.Flat.minkQ (-(T.devK k y : 𝕄)) < 0 := by rw [Causal.Flat.minkQ_neg, e]; exact mul_neg_of_pos_of_neg hc h'
      exact ⟨h2.1.lt_of_ne fun h0 => by
        have := minkQ_nonneg_of_fst_eq_zero h0.symm
        linarith, h3⟩

/-- **There is no future hyperbolic point.** -/
theorem hypPart_true : T.double.hypPart true = ∅ := by
  refine eq_empty_of_forall_notMem fun y hy => ?_
  have hs : y ∉ range vertex := fun ⟨i, hi⟩ => T.vertex_notMem_hypPart i true (hi ▸ hy)
  have h := hy.resolve_right fun h => hs (T.double.singPiece_subset_sing _ h)
  obtain ⟨k, hk⟩ := (exists_mem_U_iff y).2 hs
  have h' : IsFutureTimelike (T.devK k y : 𝕄) := (T.mem_regPiece hk _).1 h
  obtain ⟨c, hc, e⟩ := T.minkQ_devK hk
  have h2 := h'.2
  rw [e] at h2
  have := (T.devK_past hk (neg_of_mul_neg_right h2 hc.le).le).1
  rw [Prod.fst_neg] at this
  linarith [h'.1]

/-- The past hyperbolic part is not empty: it contains the side `]v₁, v₂[`. -/
theorem side_subset {y : Dbl} (h0 : bary y 0 = 0) (h1 : 0 < bary y 1) (h2 : 0 < bary y 2) : y ∈ T.double.hypPart false := by
  rw [T.hypPart_false]
  show Causal.Flat.minkQ (T.foldV y) < 0
  rw [SideTriangle.foldV, Fin.sum_univ_three, h0, zero_smul, zero_add, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, T.v₁_null, T.v₂_null,
    minkB_smul_left, minkB_smul_right]
  have := mul_neg_of_pos_of_neg (mul_pos h1 h2) T.minkB₁₂
  linarith

theorem hypPart_false_nonempty : (T.double.hypPart false).Nonempty := by
  have hb : ∑ i, (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) i = 1 := by rw [Fin.sum_univ_three]; simp; norm_num
  have hK : ofBary ![0, 1 / 2, 1 / 2] ∈ K := fun i => by rw [bc_ofBary hb]; fin_cases i <;> simp
  refine ⟨mkD (ofBary ![0, 1 / 2, 1 / 2]) 0, T.side_subset ?_ ?_ ?_⟩ <;> rw [bary_mkD hK, bc_ofBary hb] <;> simp

/-- **The sphere with two light-like particles and a future BTZ-like point.** For every triangle with one vertex `v₀ ∈ dS²` and two vertices `v₁, v₂ ∈ ∂ℍ²₋`, `⟨v₀, v₁⟩, ⟨v₀, v₂⟩ > 0`, its double is a closed causal singular HS-surface, homeomorphic to `𝕊²`, with exactly three singular points: `v₁` and `v₂`, past light-like of degree `2`, and `v₀`, future BTZ-like. No singular point is hyperbolic, there is no future hyperbolic point, and there are past ones.
**The two signs**: `IsPositiveGlue` holds, for the surface and for the links of `v₁`, `v₂`; `IsPositive` fails, for the surface and for these links. -/
theorem sphere : IsSingularHSSurface Dbl T.double ∧ HyphypNonPositive.IsClosedCausalHSSurface T.double ∧ Nonempty (Dbl ≃ₜ Sph2) ∧
    (T.double.sing = {vertex 0, vertex 1, vertex 2} ∧ T.double.sing.ncard = 3) ∧
    (∀ i : Fin 3, i ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), T.double.IsApexLink (vertex i) C ∧
      C.pt = DSTriangle.ray (T.v i) ∧ C.HasType (.lightlike false false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    ExtLeafProduct.IsBTZOfSign T.double true (vertex 0) ∧
    (T.double.IsPositiveGlue ∧ ¬ T.double.IsPositive) ∧
    (T.double.hypPart false = {y | Causal.Flat.minkQ (T.foldV y) < 0} ∧ (T.double.hypPart false).Nonempty ∧
      Disjoint (T.double.hypPart false) T.double.sing) ∧ T.double.hypPart true = ∅ := by
  refine ⟨T.isSingularHSSurface, T.surface, ⟨homeoSph2⟩, ⟨?_, T.ncard_sing⟩, fun i hi => ?_, T.btzFuture, ⟨T.isPositiveGlue, T.neg_isPositive⟩,
    ⟨T.hypPart_false, T.hypPart_false_nonempty, T.disjoint_sing false⟩, T.hypPart_true⟩
  · rw [T.double_sing]
    ext y
    simp only [mem_range, mem_insert_iff, mem_singleton_iff, Fin.exists_fin_succ, Fin.exists_fin_zero, eq_comm (a := y)]
    simp
  · obtain ⟨L, _, C, a1, a2, a3, a4, a5, a6, a7⟩ := T.isApexLink hi
    exact ⟨L, inferInstance, C, a1, a2, a3, a4, a5, a6.1, a7.1⟩

end PhotonTriangle

/-! ## 9. The triangles that exist, and an explicit one -/

/-- **Every `v₀ ∈ dS²` and `v₁, v₂ ∈ ∂ℍ²₋`, not proportional, with `⟨v₀, v₁⟩, ⟨v₀, v₂⟩ > 0`, are the vertices of such a triangle**: they are independent. -/
theorem exists_of_vertices (v : Fin 3 → 𝕄) (h0 : Causal.Flat.minkQ (v 0) = 1) (h1 : Causal.Flat.minkQ (v 1) = 0) (h2 : Causal.Flat.minkQ (v 2) = 0)
    (p1 : (v 1).1 < 0) (p2 : (v 2).1 < 0) (s1 : 0 < minkB (v 0) (v 1)) (s2 : 0 < minkB (v 0) (v 2)) (hne : ∀ c : ℝ, v 2 ≠ c • v 1) :
    ∃ T : PhotonTriangle, T.v = v := by
  have hg := minkB_neg_of_null h1 h2 p1 p2 hne
  set d := vol3 (v 0) (v 1) (v 2) with hd
  have hvol : d ≠ 0 := by
    have h := vol3_sq_eq_neg_gram (v 0) (v 1) (v 2)
    rw [← hd, ← Causal.Flat.minkQ_eq_minkB, ← Causal.Flat.minkQ_eq_minkB, ← Causal.Flat.minkQ_eq_minkB, h0, h1, h2] at h
    intro hd0
    rw [hd0] at h
    have := mul_neg_of_pos_of_neg (mul_pos s1 s2) hg
    nlinarith [sq_nonneg (minkB (v 1) (v 2))]
  let W : Fin 3 → 𝕄 := ![HSTriangle.cross (v 1) (v 2), HSTriangle.cross (v 2) (v 0), HSTriangle.cross (v 0) (v 1)]
  have hWd : ∀ k, minkB (W k) (v k) = d := fun k => by
    fin_cases k
    · show minkB (HSTriangle.cross (v 1) (v 2)) (v 0) = d
      rw [HSTriangle.minkB_cross, vol3_cyc]
    · show minkB (HSTriangle.cross (v 2) (v 0)) (v 1) = d
      rw [HSTriangle.minkB_cross, vol3_cyc, vol3_cyc]
    · exact HSTriangle.minkB_cross _ _ _
  have hW0 : ∀ i j, j ≠ i → minkB (W j) (v i) = 0 := fun i j hij => by
    have a : ∀ a b : 𝕄, minkB (HSTriangle.cross a b) a = 0 := fun a b => by rw [HSTriangle.minkB_cross, vol3_eq]; ring
    have b : ∀ a b : 𝕄, minkB (HSTriangle.cross a b) b = 0 := fun a b => by rw [HSTriangle.minkB_cross, vol3_eq]; ring
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact b (v 2) (v 0)
    · exact a (v 0) (v 1)
    · exact a (v 1) (v 2)
    · exact absurd rfl hij
    · exact b (v 0) (v 1)
    · exact b (v 1) (v 2)
    · exact a (v 2) (v 0)
    · exact absurd rfl hij
  have hQc : ∀ a b : 𝕄, Causal.Flat.minkQ (HSTriangle.cross a b) = minkB a b ^ 2 - Causal.Flat.minkQ a * Causal.Flat.minkQ b := fun a b => by
    rw [minkQ_coords, minkQ_coords, minkQ_coords, minkB_coords]; simp [HSTriangle.cross]; ring
  have hWQ : ∀ k, 0 < Causal.Flat.minkQ (W k) := fun k => by
    fin_cases k
    · show 0 < Causal.Flat.minkQ (HSTriangle.cross (v 1) (v 2))
      rw [hQc, h1, zero_mul, sub_zero]; exact pow_two_pos_of_ne_zero hg.ne
    · show 0 < Causal.Flat.minkQ (HSTriangle.cross (v 2) (v 0))
      rw [hQc, h2, zero_mul, sub_zero, minkB_comm]; exact pow_pos s2 2
    · show 0 < Causal.Flat.minkQ (HSTriangle.cross (v 0) (v 1))
      rw [hQc, h1, mul_zero, sub_zero]; exact pow_pos s1 2
  have hs0 : 0 < |d| := abs_pos.2 hvol
  let c : Fin 3 → ℝ := fun k => d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹
  have hc2 : ∀ k, c k ^ 2 * Causal.Flat.minkQ (W k) = 1 := fun k => by
    show (d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹) ^ 2 * _ = 1
    rw [mul_pow, div_pow, sq_abs, div_self (pow_ne_zero 2 hvol), one_mul, inv_pow,
      Real.sq_sqrt (hWQ k).le, inv_mul_cancel₀ (hWQ k).ne']
  exact ⟨{ n := fun k => c k • W k
           v := v
           unit := fun k => by rw [Causal.Flat.minkQ_smul]; exact hc2 k
           orth := fun i j h => by rw [minkB_smul_left, hW0 i j h, mul_zero]
           inside := fun k => by
             rw [minkB_smul_left, hWd]
             show 0 < d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d
             have : d / |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ * d = |d| * (√(Causal.Flat.minkQ (W k)))⁻¹ := by
               field_simp
               rw [sq_abs]
             rw [this]
             exact mul_pos hs0 (inv_pos.2 (Real.sqrt_pos.2 (hWQ k)))
           v₀_unit := h0
           v₁_null := h1
           v₂_null := h2
           past₁ := p1
           past₂ := p2
           pos₁ := s1
           pos₂ := s2 }, rfl⟩

/-- **The symmetric triangle**: `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)`. -/
def pair : PhotonTriangle where
  n := ![mink3 (-1) (√2) 0, mink3 1 0 (-√2), mink3 1 0 (√2)]
  v := ![mink3 0 1 0, mink3 (-√2) 1 (-1), mink3 (-√2) 1 1]
  unit k := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    fin_cases k
    · show Causal.Flat.minkQ (mink3 (-1) (√2) 0) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith
    · show Causal.Flat.minkQ (mink3 1 0 (-√2)) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [neg_sq (√2)]
    · show Causal.Flat.minkQ (mink3 1 0 (√2)) = 1
      rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith
  orth i j hij := by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (show minkB (mink3 _ _ _) (mink3 _ _ _) = 0; rw [minkB_coords]; simp)
  inside i := by
    have h : 0 < √2 := Real.sqrt_pos.2 (by norm_num)
    fin_cases i <;> (show 0 < minkB (mink3 _ _ _) (mink3 _ _ _); rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith)
  v₀_unit := by show Causal.Flat.minkQ (mink3 _ _ _) = 1; rw [minkQ_coords]; simp
  v₁_null := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    show Causal.Flat.minkQ (mink3 _ _ _) = 0
    rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [neg_sq (√2)]
  v₂_null := by
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    show Causal.Flat.minkQ (mink3 _ _ _) = 0
    rw [minkQ_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linarith [neg_sq (√2)]
  past₁ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; exact neg_neg_of_pos (Real.sqrt_pos.2 (by norm_num))
  past₂ := by show (mink3 _ _ _).1 < 0; rw [mink3_fst]; exact neg_neg_of_pos (Real.sqrt_pos.2 (by norm_num))
  pos₁ := by show 0 < minkB (mink3 _ _ _) (mink3 _ _ _); rw [minkB_coords]; simp
  pos₂ := by show 0 < minkB (mink3 _ _ _) (mink3 _ _ _); rw [minkB_coords]; simp

/-- **The instance**: the vertices `v₀ = (0, 1, 0)`, `v₁ = (−√2, 1, −1)`, `v₂ = (−√2, 1, 1)` have all the hypotheses of `exists_of_vertices`, with `⟨v₀, v₁⟩ = ⟨v₀, v₂⟩ = 1`, `⟨v₁, v₂⟩ = −2`; the sides of `pair` have `⟨n₀, n₁⟩ = ⟨n₀, n₂⟩ = 1` and `⟨n₁, n₂⟩ = −3 = −cosh ℓ`; and its double has all the conclusions at once. -/
theorem pair_sphere : (pair.v 0 = mink3 0 1 0 ∧ pair.v 1 = mink3 (-√2) 1 (-1) ∧ pair.v 2 = mink3 (-√2) 1 1) ∧
    (Causal.Flat.minkQ (pair.v 0) = 1 ∧ Causal.Flat.minkQ (pair.v 1) = 0 ∧ Causal.Flat.minkQ (pair.v 2) = 0) ∧
    ((pair.v 1).1 < 0 ∧ (pair.v 2).1 < 0 ∧ ∀ c : ℝ, pair.v 2 ≠ c • pair.v 1) ∧
    (minkB (pair.v 0) (pair.v 1) = 1 ∧ minkB (pair.v 0) (pair.v 2) = 1 ∧ minkB (pair.v 1) (pair.v 2) = -2) ∧
    (minkB (pair.n 0) (pair.n 1) = 1 ∧ minkB (pair.n 0) (pair.n 2) = 1 ∧ minkB (pair.n 1) (pair.n 2) = -3 ∧ cosh pair.rap = 3) ∧
    (IsSingularHSSurface Dbl pair.double ∧ HyphypNonPositive.IsClosedCausalHSSurface pair.double ∧ Nonempty (Dbl ≃ₜ Sph2)) ∧
    (pair.double.sing = {vertex 0, vertex 1, vertex 2} ∧ pair.double.sing.ncard = 3) ∧
    (∀ i : Fin 3, i ≠ 0 → ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), pair.double.IsApexLink (vertex i) C ∧
      C.pt = DSTriangle.ray (pair.v i) ∧ C.HasType (.lightlike false false 2) ∧ C.linkType.degree = 2 ∧ ¬ C.IsRegular ∧
      C.IsPositiveGlue ∧ ¬ C.IsPositive) ∧
    ExtLeafProduct.IsBTZOfSign pair.double true (vertex 0) ∧
    (pair.double.IsPositiveGlue ∧ ¬ pair.double.IsPositive) ∧
    (pair.double.hypPart false = {y | Causal.Flat.minkQ (pair.foldV y) < 0} ∧ (pair.double.hypPart false).Nonempty ∧
      Disjoint (pair.double.hypPart false) pair.double.sing) ∧ pair.double.hypPart true = ∅ := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have g12 : minkB (pair.n 1) (pair.n 2) = -3 := by
    show minkB (mink3 _ _ _) (mink3 _ _ _) = -3
    rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := pair.sphere
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨pair.v₀_unit, pair.v₁_null, pair.v₂_null⟩, ⟨pair.past₁, pair.past₂, fun c hc => ?_⟩, ⟨?_, ?_, ?_⟩,
    ⟨pair.gram.2, pair.gram.1, g12, by rw [pair.cosh_rap, g12]; norm_num⟩, ⟨a1, a2, a3⟩, a4, a5, a6, a7, a8, a9⟩
  · have := pair.inside 2
    rw [hc, minkB_smul_right, pair.orth 1 2 (by decide), mul_zero] at this
    exact lt_irrefl _ this
  · show minkB (mink3 _ _ _) (mink3 _ _ _) = 1
    rw [minkB_coords]; simp
  · show minkB (mink3 _ _ _) (mink3 _ _ _) = 1
    rw [minkB_coords]; simp
  · show minkB (mink3 _ _ _) (mink3 _ _ _) = -2
    rw [minkB_coords]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; linear_combination -h

end GX.PhotonPair
