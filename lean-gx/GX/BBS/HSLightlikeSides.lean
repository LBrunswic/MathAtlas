import GX.BBS.HSDeSitterSide
import GX.BBS.HSConeRecutCircle
import GX.BBS.HSHypFirstCone
import GX.BBS.PositiveEvery
import GX.BBS.HSLinkRemarks
import GX.BBS.HSPosposComplete

/-!
# The two `ℝP¹`-structures of a circle of photons through light-like points

Research target `T-bbs-lightlike-two-sides` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 5, case 2), a step towards `bbsprop:hyphyp`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2056–2062) for circles through a light-like point. **No label is marked.** 0 `sorry`, standard axioms only.

> Let $C$ be a circle of photons. It admits two natural $\R\PP^1$-structures, which may not coincide if
> $C$ contains light-like singularities. (l.1895–1896)
>
> But it is not necessarily true if $C$ contains light-like singularities. Actually, the holonomy from one side is obtained
> by composing the holonomy from the other side by parabolic elements, one for each light-like singularity in $C$.
> Observe that in general even the degrees may not coincide. (l.1924–1926)

## Main declarations

`A` is the HS-structure on `Σ = M`, `b` the sign of the photons of `Z` (`true` future), `ℝP̃¹ = ℝ`, `G̃ = GTilde`, `δ y = y + 1`.
From the de Sitter side a pair is `GX.DeSitterSide.IsSidePair A T Z b E D_S`; from the hyperbolic side it is `GX.HypExpDisc.IsHypSidePair A Z H b E D`.

* `TwoSides A T H Z b`, the hypotheses: those of `GX.DeSitterSide.Hyps`, `H ∈ A.hypRegions b` and `Z ⊆ closure H`.
* **Existence.** `TwoSides.exists_isHypSidePair`: along every periodic covering of `Z` there is a hyperbolic-side pair, light-like points allowed. At a light-like apex the side map is
  `disc`: `[cos t p + sin t w(s)] ↦ [E s, t]` for the directions `w(s)` that enter `ℍ²`, and `p ↦ p̄` (`ArcData.exists_side`). It is made for the photons in `∂ℍ²₊`; for
  `b = false` the antipodal structure is used (`isHypSidePair_of_signed`).
* **At one photon** `TwoSides.pointCompare`: near `a`, `D_S = Λ₋ ∘ D` where `D ≤ D a` and `D_S = Λ₊ ∘ D` where `D ≥ D a`, with `Λ₋`, `Λ₊ ∈ G̃` equal at `D a`; `Λ₋ = Λ₊` at a regular
  photon; `Λ₋ ≠ Λ₊` at a light-like point of non-trivial holonomy; `Λ₊ ≤ Λ₋` on `ℝP̃¹` if the point has the sign of the convention of record, `Λ₋ ≤ Λ₊` for the other sign (`PointCompare`).
* **On the circle**, `D` increasing, `D (s + 1) = f (D s)`, `D_S (s + 1) = f_S (D_S s)`. `TwoSides.holonomy_le`: if every singular point of `Z` satisfies
  `GX.SingularHSStructure.IsPositiveGlueAt`, then `f_S ≤ Γ f Γ⁻¹` for one `Γ ∈ G̃`: the turn seen from the de Sitter side is the smaller one. `TwoSides.holonomy_ge`: if every singular point
  of `Z` satisfies `GX.SingularHSStructure.IsPositiveAt`, then `Γ f Γ⁻¹ ≤ f_S`. `TwoSides.one_point`: with one singular point on `Z`, `f_S = κ Γ f Γ⁻¹`, `κ` with a fixed point, parabolic if
  the point has a sign and non-trivial holonomy.
* **Onto.** `TwoSides.surjective_of_positiveGlue`, `lightlike_two_sides`, the planned statement: in the convention of record, if the `D_S` of one de Sitter-side pair is onto, the `D` of
  every hyperbolic-side pair is onto. `TwoSides.surjective_of_positive`: for the other sign the implication goes from `D` to `D_S`.
* **Declared singular points** `trivialHolonomy_positive`: a circle of trivial holonomy over a light-like point satisfies both `IsPositiveGlue` and `IsPositive`.
* **Instances.** `instance_lightlike`, both `b`, both signs of the light-like point: the suspension of a circle of type `.lightlike b c 2`, with all the hypotheses, `p̄ ∈ Z`, `f = δ`,
  `f_S = κ δ`, `κ` parabolic with a fixed point, `κ ≤ 1` for `c = false` (which is `IsPositiveGlue`) and `κ ≥ 1` for `c = true` (which is `IsPositive`), `D` and `D_S` onto, and `f_S` not conjugate to `f`
  in `G̃`. `instance_trivial`: type `.trivialHolonomy 2`.

## The direction

At `p ∈ ∂ℍ²₊` the directions that enter `ℍ²₊` fill one arc `]z₀, z₁[` of a period of the link, those that enter `dS²` the other. The hyperbolic side is read on the first arc, the de Sitter side across the
second, from `c ∈ ]z₀, z₁[` to `c + 1`. The two arcs of `Z` at `p` leave along `z₀` and `z₁`: the second is read alike, the first by `σ` and by `g σ`, `g ∈ Γ_p` the holonomy. In the convention of record `g` moves
the directions of `]z₀, z₁[` towards `z₀` (`ArcData.slope_succ`), so on `∂ℍ²₊` it moves the first arc towards `p` (`ArcData.exists_compare`; both are read on one coordinate, `slope`): the development
from the de Sitter side is behind. This does not depend on the orientation of `Z`.

## Hypothesis checklist

| roadmap (T-bbs-lightlike-two-sides) / BBS | here |
|---|---|
| « `A` a singular HS-surface on a compact `M`, no photon of degree `≥ 4` » | ✓ carried, `GX.DeSitterSide.Hyps` |
| « `T ∈ A.dsRegions` with no closed causal curve contained in `T` and every point of `T ∩ A.sing` BTZ-like » | ✓ carried; BTZ-like is **not in the paper** |
| « `H ∈ A.hypRegions b` » | ✓ carried |
| « `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to `Circle`, `Z ⊆ closure T ∩ closure H` » | ✓ `Z ⊆ closure H` carried; for `T`, weakened to one point of sign `b` in `closure T` |
| « every singular point of `Z` satisfying `IsPositiveGlueAt` » | ✓ carried for the comparison in the convention of record; not used for the existence nor for `pointCompare` |
| « hyperbolic-side pair » | ✓ `GX.HypExpDisc.IsHypSidePair` |
| « if the `D_S` of one de Sitter-side pair is onto, `D_H` is onto » | ✓ for every hyperbolic-side pair, with any covering |
| connected (l.1862) | not used |

## SCOPE (disclosed)

* **(a)** `bbsprop:hyphyp` is not proved. Whether `D_S` is onto is a hypothesis here; that « `D` onto » makes `H` a disc is not said here.
* **(b) The two conventions.** Both signs are stated, and the open question OQ-179 is not decided: `IsPositiveGlue` is the convention of record, `IsPositive` the literal reading of l.919–921. That « `D_S` onto ⇒ `D` onto » fails
  for the other sign is not proved here; `surjective_of_positive` gives only the reverse implication. In `instance_lightlike` both maps are onto.
* **(c) Several light-like points.** `holonomy_le` and `holonomy_ge` allow any number of singular points, all of one sign. « By composing […] by parabolic elements, one for each » (l.1925) is stated for one singular
  point (`one_point`); for several, `pointCompare` gives the change at each, and the product is not written. No instance with two is given.
* **(d) Orientation.** `holonomy_le`, `holonomy_ge`, `one_point` are for `D` increasing; if `D` decreases, run both pairs backwards. The statements « onto » hold for both.
* **(e) The degrees** (l.1926) are not compared.
* **(f) The structure from the hyperbolic side** (l.1905) is given by its developing pairs, not as an atlas on `Z`. For a given `E`, `D` is unique up to `G̃` (`GX.ConeRecutCircle.exists_eq_comp`).
* **(g)** `exists_sideDev_formula` repeats the construction of `GX.DeSitterSide.exists_isSideDev_apex`, with the slit given and the formula stated.
* **(h) The hypotheses on `Σ` and `T`** (compact, no closed causal curve in `T`, BTZ-like points) are not needed for the comparison: for a singular HS-surface no photon of which has degree `≥ 4`, `Z` a component of the non-isolated photons, homeomorphic to the circle, and `T`, `H` its two sides, see
  `GX.SideLocal.Hyps.pointCompare`, `holonomy_le`, `holonomy_ge`, `surjective_of_positiveGlue`, `surjective_of_positive`. `one_point` is stated for `TwoSides` only.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSDeSitterSide`, `GX.BBS.HSConeRecutCircle`, `GX.BBS.HSHypFirstCone`, `GX.BBS.PositiveEvery`,
`GX.BBS.HSPosposComplete`, `GX.BBS.HSLinkRemarks`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology
open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt continuous_bdPt bdPt_mem bdPt_mem_closure closure_hyp isOpen_hyp bdPt_eq_iff exists_bdPt)
open GX.ConeRecutCircle (lor lor_mul lor_inv lor_surjective bdPt_apply bdPt_add_int isSideMap_smul)
open GX.LeafSinkLight (conePt coe_proj ht_conePt conePt_notMem_poles mem_regPiece_conePt)
open GX.DeSitterSide (IsSideDev IsSidePair)
open GX.AnnulusFullTurn (signed)
open scoped MatrixGroups

namespace GX.LightlikeSides

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Two orders at once -/

section Order

/-- `x ≤ y` if `b = true`, `y ≤ x` if `b = false`. -/
def Le (b : Bool) (x y : ℝ) : Prop := cond b (x ≤ y) (y ≤ x)

variable {b : Bool} {x y z : ℝ} {F : ℝ → ℝ}

theorem Le.refl (b : Bool) (x : ℝ) : Le b x x := by cases b <;> exact le_rfl

theorem Le.trans (h : Le b x y) (h' : Le b y z) : Le b x z := by
  cases b
  · exact le_trans (α := ℝ) h' h
  · exact le_trans (α := ℝ) h h'

theorem Le.map (hF : Monotone F) (h : Le b x y) : Le b (F x) (F y) := by cases b <;> exact hF h

theorem Le.map_anti (hF : Antitone F) (h : Le b x y) : Le b (F y) (F x) := by cases b <;> exact hF h

theorem Le.add (h : Le b x y) (c : ℝ) : Le b (x + c) (y + c) := by
  cases b <;> exact add_le_add_left (α := ℝ) h c

end Order

/-! ## 2. The sign of a light-like circle, and the developed directions in degree `2` -/

section Arcs

/-- **The sign of a circle over a light-like point.** `b = true`: the light-like clause of `GX.GammaLinkCircle.IsPositiveGlue`, the convention of
record, read on the library's holonomy: `g x ≤ x`. `b = false`: that of `GX.GammaLinkCircle.IsPositive`: `x ≤ g x`. -/
def LightSign {L : Type*} [TopologicalSpace L] (b : Bool) (C : GammaLinkCircle L) : Prop :=
  ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ → ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f →
    ∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) → f = GTilde.delta ^ k * g → 2 ≤ k → ∀ x, Le b (g x) x

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem lightSign_true (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (h : C.IsPositiveGlue) : LightSign true C :=
  (C.isPositiveGlue_iff.1 h).2.2 hp

theorem lightSign_false (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (h : C.IsPositive) : LightSign false C := h.lightlike hp

/-- `B(v, m) B(w, p) − B(w, m) B(v, p)`: an area form on `T_p HS²`, for `p` light-like and `m ⟂ p`. -/
def area (p m v w : 𝕄) : ℝ := Causal.Flat.minkB v m * Causal.Flat.minkB w p - Causal.Flat.minkB w m * Causal.Flat.minkB v p

/-- **The directions at a light-like `p` over a circle of degree `2`**, on one period from `z₀`: `D` is a lift of the developing map to
`ℝP̃¹`, increasing, up to an orientation of the circle; `d(s)` enters `ℍ²_±` for `z₀ < s < z₁`. -/
structure ArcData (Δ : C.DevData) (z₀ z₁ : ℝ) (D : ℝ → ℝ) : Prop where
  cont : Continuous D
  mono : StrictMono D
  half : D z₁ = D z₀ + 1
  turn : D (z₀ + 1) = D z₀ + 2
  turn₁ : D (z₁ + 1) = D z₁ + 2
  open_d : IsOpenMap Δ.d
  zero₀ : Δ.photonB z₀ = 0
  neg : ∀ s ∈ Ioo z₀ z₁, Δ.photonB s < 0
  mem : ∀ s ∈ Ico z₀ (z₀ + 1), Δ.photonB s < 0 → s ∈ Ioo z₀ z₁
  eq_iff : ∀ s s', Δ.d s = Δ.d s' ↔ ∃ n : ℤ, D s' = D s + 2 * n
  surj : ∀ σ : Link C.pt, ∃ s ∈ Ico z₀ (z₀ + 1), Δ.d s = σ
  cross : ∀ s s', ∃ κ : ℝ, 0 < κ ∧ area C.pt (Δ.vlift z₀) (Δ.vlift s) (Δ.vlift s') = -κ * Real.sin (Real.pi * (D s' - D s))
  sign : ∀ b, LightSign b C → ∀ s, Le b (D (s + 1)) (D s + 2)

theorem ArcData.lt {Δ : C.DevData} {z₀ z₁ : ℝ} {D : ℝ → ℝ} (h : ArcData Δ z₀ z₁ D) : z₀ < z₁ ∧ z₁ < z₀ + 1 :=
  ⟨h.mono.lt_iff_lt.1 (by rw [h.half]; linarith), h.mono.lt_iff_lt.1 (by rw [h.half, h.turn]; linarith)⟩

/-- An increasing lift, with the sign. -/
theorem exists_signed_lift (Δ : C.DevData) (hdeg : C.linkType.degree = 2) :
    ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (σ : ℝ) (D : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ Continuous D ∧ StrictMono D ∧ Function.Surjective D ∧
      (∀ s, linkCover C.pt θ (σ * D s) = Δ.d s) ∧ ∀ b, LightSign b C → ∀ s, Le b (D (s + 1)) (D s + 2) := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent (p := C.pt)
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have hk : (1 : ℤ) ≤ C.linkType.degree := by rw [hdeg]; norm_num
  rcases Δ.isLiftedDev_or hDc hD hf with hA | hB
  · obtain ⟨g, hg, hfg, -, -⟩ := hA.exists_of_one_le_degree hθ hk
    have hr := hA.range_eq_univ (by omega) hg hfg
    rw [hdeg] at hfg
    refine ⟨θ, 1, D, Or.inl rfl, hDc, hA.2.2.1, range_eq_univ.1 hr, fun s => by rw [one_mul, hD], fun b hb s => ?_⟩
    rw [hf, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
    push_cast
    exact (hb θ hθ _ _ _ hA 2 g hg hfg le_rfl (D s)).add 2
  · obtain ⟨g, hg, hfg, -, -⟩ := hB.exists_of_one_le_degree hθ hk
    have hr := range_eq_univ.1 (hB.range_eq_univ (by omega) hg hfg)
    rw [hdeg] at hfg
    refine ⟨θ, -1, fun s => -D s, Or.inr rfl, hDc.neg, fun a c hac => ?_, fun y => ?_, fun s => by rw [neg_one_mul, neg_neg, hD],
      fun b hb s => ?_⟩
    · have := hB.2.2.1 (neg_lt_neg hac)
      simp only [Function.comp_apply, neg_neg] at this
      exact neg_lt_neg this
    · obtain ⟨s, hs⟩ := hr (-y)
      exact ⟨-s, by simp only [Function.comp_apply] at hs ⊢; rw [hs, neg_neg]⟩
    · have h1 : D s = f⁻¹ (D (s + 1)) := by rw [hf, GTilde.inv_apply_apply]
      have h2 := hb θ hθ _ _ _ hB 2 g hg hfg le_rfl (D (s + 1))
      have h3 : D s = g (D (s + 1)) + 2 := by
        rw [h1, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
      have h4 := (h2.map_anti (F := fun x => -x) fun _ _ h => neg_le_neg h)
      have h5 : -g (D (s + 1)) = -D s + 2 := by rw [h3]; ring
      simp only [h5] at h4
      exact h4

/-- **The arcs exist**, in degree `2`. -/
theorem exists_arcData (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hdeg : C.linkType.degree = 2) :
    ∃ z₀ z₁ D, ArcData Δ z₀ z₁ D := by
  obtain ⟨z₀, z₁, h01, h12, b0, b1, hneg, hpos⟩ := DeSitterSide.exists_two_arcs Δ hp hdeg
  obtain ⟨θ, σ, D, hσ, hDc, hDm, hDs, hD, hsign⟩ := exists_signed_lift Δ hdeg
  have hσσ : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have heq : ∀ s s', Δ.d s = Δ.d s' ↔ ∃ n : ℤ, D s' = D s + 2 * n := fun s s' => by
    rw [← hD, ← hD, linkCover_eq_linkCover_iff]
    rcases hσ with rfl | rfl
    · simp only [one_mul]
    · exact ⟨fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩, fun ⟨n, hn⟩ => ⟨-n, by push_cast; linarith⟩⟩
  -- the pairing
  set m := Δ.vlift z₀ with hm
  have hBm : Causal.Flat.minkB (C.pt : 𝕄) m = 0 := b0
  have hQm : 0 < Causal.Flat.minkQ m := minkQ_pos_of_minkB_eq_zero hp hBm (Δ.tpMk_vlift_ne z₀)
  obtain ⟨n, hn⟩ := Submodule.Quotient.mk_surjective _
    (θ.symm (Circle.exp (Real.pi * (σ * D z₀ + 1 / 2)) : ℂ))
  replace hn : tpMk C.pt n = θ.symm (Circle.exp (Real.pi * (σ * D z₀ + 1 / 2)) : ℂ) := hn
  obtain ⟨a₀, ha₀, hm₀⟩ := PosposComplete.exists_pos_of_dirOf (Δ.tpMk_vlift_ne z₀) (θ := θ) (t := σ * D z₀) (by rw [Δ.dirOf_vlift, hD])
  have hw : ∀ s, ∃ a : ℝ, 0 < a ∧ ∃ c : ℝ, Δ.vlift s = (a * Real.cos (Real.pi * (σ * (D s - D z₀))) * a₀⁻¹) • m +
      (a * Real.sin (Real.pi * (σ * (D s - D z₀)))) • n + c • (C.pt : 𝕄) := fun s => by
    obtain ⟨a, ha, h1⟩ := PosposComplete.exists_pos_of_dirOf (Δ.tpMk_vlift_ne s) (θ := θ) (t := σ * D s) (by rw [Δ.dirOf_vlift, hD])
    refine ⟨a, ha, ?_⟩
    obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff C.pt).1 (show tpMk C.pt (Δ.vlift s) = tpMk C.pt
      ((a * Real.cos (Real.pi * (σ * (D s - D z₀))) * a₀⁻¹) • m + (a * Real.sin (Real.pi * (σ * (D s - D z₀)))) • n) by
        rw [show tpMk C.pt ((a * Real.cos (Real.pi * (σ * (D s - D z₀))) * a₀⁻¹) • m +
          (a * Real.sin (Real.pi * (σ * (D s - D z₀)))) • n) = (a * Real.cos (Real.pi * (σ * (D s - D z₀))) * a₀⁻¹) •
            tpMk C.pt m + (a * Real.sin (Real.pi * (σ * (D s - D z₀)))) • tpMk C.pt n from rfl, h1, hm₀, hn, smul_smul,
          show σ * D s = σ * D z₀ + σ * (D s - D z₀) by ring, circle_exp_pi_add, map_add, map_smul, map_smul, smul_add,
          smul_smul, smul_smul]
        congr 2
        field_simp)
    exact ⟨c, hc⟩
  have hpp : Causal.Flat.minkB (C.pt : 𝕄) (C.pt : 𝕄) = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hp
  have hBp : ∀ s, ∃ a : ℝ, 0 < a ∧ Δ.photonB s = a * Real.sin (Real.pi * (σ * (D s - D z₀))) * Causal.Flat.minkB (C.pt : 𝕄) n := fun s => by
    obtain ⟨a, ha, c, h1⟩ := hw s
    refine ⟨a, ha, ?_⟩
    rw [GammaLinkCircle.DevData.photonB, h1, Causal.Flat.minkB_add_right, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_right, hBm, hpp]
    ring
  have hsσ : ∀ u, Real.sin (Real.pi * (σ * u)) = σ * Real.sin (Real.pi * u) := fun u => by
    rcases hσ with rfl | rfl
    · simp
    · rw [neg_one_mul, neg_one_mul, mul_neg, Real.sin_neg]
  have hpi := Real.pi_pos
  -- a full turn from `z₀`
  have hturn' : ∀ z, Δ.photonB z = 0 → D (z + 1) = D z + 2 := fun z hz => by
    have hfix : ∀ A : GammaP C.pt, A • Δ.d z = Δ.d z := fun A => smul_eq_of_null hp ((Δ.photonB_eq_zero_iff hp z).1 hz) A
    obtain ⟨k, hk⟩ := (heq z (z + 1)).1 (by rw [Δ.d_add_one, hfix])
    have hk0 : (0 : ℝ) < k := by have := hDm (show z < z + 1 by linarith); rw [hk] at this; linarith
    have hinj := Δ.injOn_d_of_degree_two hdeg (s₀ := z) hfix
    have hk1 : k = 1 := by
      by_contra hne
      have h1 : 0 < k := by exact_mod_cast hk0
      have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      obtain ⟨s, hs⟩ := hDs (D z + 2)
      have h3 : z < s := hDm.lt_iff_lt.1 (by rw [hs]; linarith)
      have h4 : s < z + 1 := hDm.lt_iff_lt.1 (by rw [hs, hk]; linarith)
      have := hinj ⟨le_rfl, by linarith⟩ ⟨h3.le, h4⟩ ((heq z s).2 ⟨1, by rw [hs]; push_cast; ring⟩)
      linarith
    rw [hk, hk1]; push_cast; ring
  have hturn := hturn' z₀ b0
  have hhalf : D z₁ = D z₀ + 1 ∧ Real.sin (Real.pi * (D z₁ - D z₀)) = 0 := by
    obtain ⟨a, ha, h1⟩ := hBp z₁
    have hBn : Causal.Flat.minkB (C.pt : 𝕄) n ≠ 0 := fun h0 => by
      obtain ⟨a', ha', h2⟩ := hBp ((z₀ + z₁) / 2)
      have h3 := hneg ((z₀ + z₁) / 2) ⟨by linarith, by linarith⟩
      rw [h2, h0, mul_zero] at h3; exact lt_irrefl _ h3
    rw [b1, hsσ] at h1
    have h2 : Real.sin (Real.pi * (D z₁ - D z₀)) = 0 := by
      by_contra h
      exact (mul_ne_zero (mul_ne_zero ha.ne' (mul_ne_zero hσ0 h)) hBn) h1.symm
    refine ⟨?_, h2⟩
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 h2
    have h3 : D z₁ - D z₀ = j := by
      have : Real.pi * (D z₁ - D z₀ - j) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hpi.ne'
      · linarith
    have h4 := hDm h01
    have h5 := hDm h12
    rw [hturn] at h5
    have h6 : (0 : ℝ) < j := by linarith
    have h7 : (j : ℝ) < 2 := by linarith
    have h8 : 0 < j := by exact_mod_cast h6
    have h9 : j < 2 := by exact_mod_cast h7
    have : j = 1 := by omega
    rw [this] at h3; push_cast at h3; linarith
  have hσn : σ * Causal.Flat.minkB (C.pt : 𝕄) n < 0 := by
    have hz : (z₀ + z₁) / 2 ∈ Ioo z₀ z₁ := ⟨by linarith, by linarith⟩
    obtain ⟨a, ha, h1⟩ := hBp ((z₀ + z₁) / 2)
    have h3 := hneg _ hz
    have h4 := hDm hz.1
    have h5 := hDm hz.2
    rw [hhalf.1] at h5
    have h6 : 0 < Real.sin (Real.pi * (D ((z₀ + z₁) / 2) - D z₀)) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith)) (by nlinarith)
    rw [h1, hsσ] at h3
    by_contra hc
    push Not at hc
    have : 0 ≤ a * Real.sin (Real.pi * (D ((z₀ + z₁) / 2) - D z₀)) * (σ * Causal.Flat.minkB (C.pt : 𝕄) n) :=
      mul_nonneg (mul_pos ha h6).le hc
    linarith
  refine ⟨z₀, z₁, D, hDc, hDm, hhalf.1, hturn, hturn' z₁ b1, ?_, b0, hneg, fun s hs hB => ⟨hs.1.lt_of_ne ?_, ?_⟩, heq, fun τ => ?_,
    fun s s' => ?_, hsign⟩
  · have h1 : Δ.d = linkCover C.pt θ ∘ (fun x => σ * x) ∘ D := funext fun s => (hD s).symm
    have h2 : IsOpenMap D := (StrictMono.orderIsoOfSurjective D hDm hDs).toHomeomorph.isOpenMap
    rw [h1]
    exact (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph.isOpenMap.comp ((Homeomorph.mulLeft₀ σ hσ0).isOpenMap.comp h2)
  · rintro rfl; linarith
  · by_contra h
    rcases (not_lt.1 h).eq_or_lt with h | h
    · rw [← h, b1] at hB; exact lt_irrefl _ hB
    · linarith [hpos s ⟨h, hs.2⟩]
  · obtain ⟨x, hx⟩ := linkCover_surjective C.pt θ τ
    set k := ⌊(σ * x - D z₀) / 2⌋ with hk
    have h1 := Int.floor_le ((σ * x - D z₀) / 2)
    have h2 := Int.lt_floor_add_one ((σ * x - D z₀) / 2)
    rw [← hk] at h1 h2
    obtain ⟨s, hs⟩ := hDs (σ * x - 2 * k)
    refine ⟨s, ⟨hDm.le_iff_le.1 (by rw [hs]; linarith), hDm.lt_iff_lt.1 (by rw [hs, hturn]; linarith)⟩, ?_⟩
    rw [← hD, hs, ← hx, linkCover_eq_linkCover_iff]
    rcases hσ with rfl | rfl
    · exact ⟨k, by ring⟩
    · exact ⟨-k, by push_cast; ring⟩
  · obtain ⟨a, ha, c, h1⟩ := hw s
    obtain ⟨a', ha', c', h1'⟩ := hw s'
    refine ⟨a * a' * a₀⁻¹ * Causal.Flat.minkQ m * -(σ * Causal.Flat.minkB (C.pt : 𝕄) n),
      mul_pos (mul_pos (mul_pos (mul_pos ha ha') (inv_pos.2 ha₀)) hQm) (by linarith), ?_⟩
    have e1 : Real.sin (Real.pi * (σ * (D s' - D s))) = σ * Real.sin (Real.pi * (D s' - D s)) := hsσ _
    have e2 : Real.sin (Real.pi * (σ * (D s' - D s))) = Real.sin (Real.pi * (σ * (D s' - D z₀))) * Real.cos (Real.pi * (σ * (D s - D z₀))) -
        Real.cos (Real.pi * (σ * (D s' - D z₀))) * Real.sin (Real.pi * (σ * (D s - D z₀))) := by
      rw [← Real.sin_sub]; congr 1; ring
    have e3 : Causal.Flat.minkB m m = Causal.Flat.minkQ m := (Causal.Flat.minkQ_eq_minkB m).symm
    have e4 : Causal.Flat.minkB m (C.pt : 𝕄) = 0 := by rw [Causal.Flat.minkB_comm]; exact hBm
    have e5 : Causal.Flat.minkB n (C.pt : 𝕄) = Causal.Flat.minkB (C.pt : 𝕄) n := Causal.Flat.minkB_comm _ _
    rw [area, h1, h1', ← hm]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, e3, e4, e5, hBm, hpp]
    linear_combination (a * a' * a₀⁻¹ * Causal.Flat.minkQ m * Causal.Flat.minkB (C.pt : 𝕄) n) * (e1 - e2)

end Arcs

/-! ## 3. The slope of a direction at a light-like point -/

section Slope

/-- `B(v, m) / −B(v, p)`: for `v` null, `p` and `m` as in `area`, an affine coordinate on `∂ℍ²` minus `p`; it depends only on the
direction of `v` at `p`. -/
def slope (p m v : 𝕄) : ℝ := Causal.Flat.minkB v m / -Causal.Flat.minkB v p

theorem slope_le_iff {p m v w : 𝕄} (hv : Causal.Flat.minkB v p < 0) (hw : Causal.Flat.minkB w p < 0) :
    slope p m v ≤ slope p m w ↔ 0 ≤ area p m v w := by
  rw [slope, slope, div_le_div_iff₀ (by linarith) (by linarith), area]
  constructor <;> intro h <;> linarith

theorem slope_arcPt {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {m w : 𝕄} (hm : Causal.Flat.minkB (p : 𝕄) m = 0)
    (hw : tpMk p w ≠ 0) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) :
    slope p m (arcPt p w t : 𝕄) = slope p m w := by
  have hv := arcVec_ne_zero p hw t
  have hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ
  have hpp : Causal.Flat.minkB (p : 𝕄) (p : 𝕄) = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hp
  rw [slope, slope, arcPt, coe_rayNormalize _ hv, arcVec]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, hm, hpp, mul_zero, zero_add]
  rw [← mul_assoc, ← mul_assoc, neg_mul_eq_mul_neg]
  exact mul_div_mul_left _ _ (mul_pos (inv_pos.2 (norm_pos_iff.2 hv)) hs).ne'

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {z₀ z₁ : ℝ} {D : ℝ → ℝ}

theorem photonB_eq (s : ℝ) : Causal.Flat.minkB (Δ.vlift s) (C.pt : 𝕄) = Δ.photonB s := Causal.Flat.minkB_comm _ _

/-- The slope decreases along the directions that enter `ℍ²`. -/
theorem ArcData.slope_anti (h : ArcData Δ z₀ z₁ D) :
    StrictAntiOn (fun s => slope C.pt (Δ.vlift z₀) (Δ.vlift s)) (Ioo z₀ z₁) := by
  intro s hs s' hs' hss
  refine not_le.1 fun hle => ?_
  rw [slope_le_iff (by rw [photonB_eq]; exact h.neg s hs) (by rw [photonB_eq]; exact h.neg s' hs')] at hle
  obtain ⟨κ, hκ, he⟩ := h.cross s s'
  have h1 := h.mono hss
  have h2 := h.mono hs.1
  have h3 := h.mono hs'.2
  rw [h.half] at h3
  have := Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos (show 0 < D s' - D s by linarith))
    (by nlinarith [Real.pi_pos])
  rw [he] at hle
  nlinarith

theorem ArcData.photonB_succ (h : ArcData Δ z₀ z₁ D) {s : ℝ} (hs : s ∈ Ioo z₀ z₁) : Δ.photonB (s + 1) < 0 := by
  have := Δ.photonB_add_int s 1
  rw [Int.cast_one] at this; rw [this]; exact h.neg s hs

/-- **The holonomy moves the slopes in one sense**, upwards for the convention of record. -/
theorem ArcData.slope_succ (h : ArcData Δ z₀ z₁ D) {b : Bool} (hb : LightSign b C) {s : ℝ} (hs : s ∈ Ioo z₀ z₁) :
    Le b (slope C.pt (Δ.vlift z₀) (Δ.vlift s)) (slope C.pt (Δ.vlift z₀) (Δ.vlift (s + 1))) := by
  have hB := h.neg s hs
  have hB' := h.photonB_succ hs
  rw [← photonB_eq] at hB hB'
  have h1 := h.sign b hb s
  have h2 := h.mono (show z₀ + 1 < s + 1 by linarith [hs.1])
  have h3 := h.mono (show s + 1 < z₁ + 1 by linarith [hs.2])
  have h4 := h.mono hs.1
  have h5 := h.mono hs.2
  rw [h.turn] at h2
  rw [h.turn₁, h.half] at h3
  rw [h.half] at h5
  have hsin : Real.sin (Real.pi * (D (s + 1) - D s)) = Real.sin (Real.pi * (D (s + 1) - D s - 2)) := by
    rw [show Real.pi * (D (s + 1) - D s - 2) = Real.pi * (D (s + 1) - D s) - 2 * Real.pi by ring, Real.sin_sub_two_pi]
  have hpi := Real.pi_pos
  cases b
  · show slope _ _ _ ≤ slope _ _ _
    rw [slope_le_iff hB' hB]
    obtain ⟨κ, hκ, he⟩ := h.cross s (s + 1)
    have h6 : D s + 2 ≤ D (s + 1) := h1
    have := Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le (show 0 ≤ D (s + 1) - D s - 2 by linarith)) (by nlinarith)
    have e : area C.pt (Δ.vlift z₀) (Δ.vlift (s + 1)) (Δ.vlift s) = -area C.pt (Δ.vlift z₀) (Δ.vlift s) (Δ.vlift (s + 1)) := by
      rw [area, area]; ring
    rw [e, he, hsin]
    nlinarith
  · show slope _ _ _ ≤ slope _ _ _
    rw [slope_le_iff hB hB']
    obtain ⟨κ, hκ, he⟩ := h.cross s (s + 1)
    have h6 : D (s + 1) ≤ D s + 2 := h1
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := Real.pi * (D (s + 1) - D s - 2))
      (mul_nonpos_of_nonneg_of_nonpos hpi.le (by linarith)) (by nlinarith)
    rw [he, hsin]
    nlinarith

end Slope

/-! ## 4. The closed disc over the arc of the directions that enter `ℍ²₊` -/

section Model

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {z₀ z₁ : ℝ} {D : ℝ → ℝ}

theorem minkB_neg_of_mem {p σ : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) (hσ : σ ∈ closure (HS.piece 2 (hypPiece true)))
    (hne : σ ≠ p) : Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) < 0 := by
  rw [closure_hyp] at hσ
  rcases hσ with h | h
  · exact HypFirstCone.minkB_neg (b := true) hp h
  · exact Cheminsing.minkB_neg_of_bdPlus hp h fun h => hne h.symm

theorem tpMk_ne_of_minkB {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) {v : 𝕄} (h : Causal.Flat.minkB (p : 𝕄) v < 0) :
    tpMk p v ≠ 0 := fun h0 => by
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 h0
  rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hp.1, mul_zero] at h
  exact lt_irrefl _ h

/-- Every point of the closed disc other than `p` is `[cos t p + sin t w(s)]` with `z₀ < s < z₁`. -/
theorem ArcData.exists_arc (h : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) {σ : HS 2}
    (hσ : σ ∈ closure (HS.piece 2 (hypPiece true))) (hne : σ ≠ C.pt) :
    ∃ s ∈ Ioo z₀ z₁, Δ.d s = dirOf C.pt (σ : 𝕄) := by
  have hB := minkB_neg_of_mem hp hσ hne
  have h0 := tpMk_ne_of_minkB hp hB
  obtain ⟨s, hs, hd⟩ := h.surj (dirOf C.pt (σ : 𝕄))
  refine ⟨s, h.mem s hs ?_, hd⟩
  have h1 := nullPairing_dirOf C.pt hp.1 (Δ.tpMk_vlift_ne s)
  have h2 := nullPairing_dirOf C.pt hp.1 h0
  rw [Δ.dirOf_vlift, hd, h2] at h1
  have h3 := inv_pos.2 (norm_pos_iff.2 h0)
  have h4 := inv_pos.2 (norm_pos_iff.2 (Δ.tpMk_vlift_ne s))
  by_contra hc
  push Not at hc
  have : 0 ≤ ‖tpMk C.pt (Δ.vlift s)‖⁻¹ * Causal.Flat.minkB (C.pt : 𝕄) (Δ.vlift s) := mul_nonneg h4.le hc
  rw [← h1] at this
  nlinarith

theorem ArcData.injOn_d (h : ArcData Δ z₀ z₁ D) : InjOn Δ.d (Ioo z₀ z₁) := fun s hs s' hs' he => by
  obtain ⟨n, hn⟩ := (h.eq_iff s s').1 he
  have h1 := h.mono hs.1; have h2 := h.mono hs.2; have h3 := h.mono hs'.1; have h4 := h.mono hs'.2
  rw [h.half] at h2 h4
  have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (abs_lt.2 ⟨by linarith, by linarith⟩)
  rw [this, Int.cast_zero, mul_zero, add_zero] at hn
  exact (h.mono.injective hn).symm

/-- The parameter of the direction of `σ`. -/
def param (Δ : C.DevData) (z₀ z₁ : ℝ) (σ : HS 2) : ℝ :=
  open Classical in if h : ∃ s ∈ Ioo z₀ z₁, Δ.d s = dirOf C.pt (σ : 𝕄) then h.choose else z₀

theorem ArcData.param_eq (h : ArcData Δ z₀ z₁ D) {σ : HS 2} {s : ℝ} (hs : s ∈ Ioo z₀ z₁) (hd : Δ.d s = dirOf C.pt (σ : 𝕄)) :
    param Δ z₀ z₁ σ = s := by
  have hex : ∃ s ∈ Ioo z₀ z₁, Δ.d s = dirOf C.pt (σ : 𝕄) := ⟨s, hs, hd⟩
  rw [param, dif_pos hex]
  exact h.injOn_d hex.choose_spec.1 hs (hex.choose_spec.2.trans hd.symm)

/-- **The disc**: `K p = p̄`, `K [cos t p + sin t w(s)] = [E s, t]` for `z₀ < s < z₁`. -/
def disc (Δ : C.DevData) (z₀ z₁ : ℝ) (σ : HS 2) : BiSusp L :=
  haveI := C.nonempty
  open Classical in if σ = C.pt then BiSusp.north L
    else conePt Δ (param Δ z₀ z₁ σ) (arcAngle C.pt (σ : 𝕄) (Δ.vlift (param Δ z₀ z₁ σ)))

theorem disc_pt : disc Δ z₀ z₁ C.pt = @BiSusp.north L C.nonempty := by rw [disc]; exact if_pos rfl

theorem arcPt_ne (s : ℝ) {t : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) : arcPt C.pt (Δ.vlift s) t ≠ C.pt := fun h =>
  tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne s) h0 hπ (by rw [h]; exact tpMk_self C.pt)

theorem ArcData.param_arcPt (h : ArcData Δ z₀ z₁ D) {s t : ℝ} (hs : s ∈ Ioo z₀ z₁) (h0 : 0 < t) (hπ : t < Real.pi) :
    param Δ z₀ z₁ (arcPt C.pt (Δ.vlift s) t) = s :=
  h.param_eq hs (by rw [dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s) h0 hπ, Δ.dirOf_vlift])

theorem ArcData.disc_arcPt (h : ArcData Δ z₀ z₁ D) {s t : ℝ} (hs : s ∈ Ioo z₀ z₁) (h0 : 0 < t) (hπ : t < Real.pi) :
    disc Δ z₀ z₁ (arcPt C.pt (Δ.vlift s) t) = conePt Δ s t := by
  rw [disc, if_neg (arcPt_ne s h0 hπ), h.param_arcPt hs h0 hπ, arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s) h0 hπ]

theorem ArcData.exists_eq (h : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) {σ : HS 2}
    (hσ : σ ∈ closure (HS.piece 2 (hypPiece true))) (hne : σ ≠ C.pt) :
    ∃ s ∈ Ioo z₀ z₁, ∃ t, 0 < t ∧ t < Real.pi ∧ arcPt C.pt (Δ.vlift s) t = σ ∧ disc Δ z₀ z₁ σ = conePt Δ s t := by
  obtain ⟨s, hs, hd⟩ := h.exists_arc hp hσ hne
  have h0 := tpMk_ne_of_minkB hp (minkB_neg_of_mem hp hσ hne)
  have h1 := arcAngle_mem C.pt h0 (Δ.tpMk_vlift_ne s)
  have h2 := arcPt_arcAngle C.pt h0 (Δ.tpMk_vlift_ne s) (by rw [Δ.dirOf_vlift, hd])
  refine ⟨s, hs, _, h1.1, h1.2, h2, ?_⟩
  conv_lhs => rw [← h2]
  exact h.disc_arcPt hs h1.1 h1.2

/-- Two points `[E s, t]` over one period are equal only for the same `s`, `t`. -/
theorem conePt_inj {s s' t t' : ℝ} (hs : |s' - s| < 1) (h0 : 0 < t) (hπ : t < Real.pi) (h0' : 0 < t') (hπ' : t' < Real.pi)
    (he : conePt Δ s t = conePt Δ s' t') : s = s' ∧ t = t' := by
  obtain ⟨h4, h5⟩ := BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj h0 hπ]; exact h0) (by rw [coe_proj h0 hπ]; exact hπ) he
  have h6 := congrArg Subtype.val h5
  rw [coe_proj h0 hπ, coe_proj h0' hπ'] at h6
  obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h4
  rw [show s' - s = n by linarith] at hs
  rw [AnnulusFullTurn.int_eq_zero_of_abs hs, Int.cast_zero, add_zero] at hn
  exact ⟨hn.symm, h6⟩

theorem ArcData.disc_injOn (h : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) :
    InjOn (disc Δ z₀ z₁) (closure (HS.piece 2 (hypPiece true))) := by
  haveI := C.nonempty
  have key : ∀ {σ τ : HS 2}, σ ∈ closure (HS.piece 2 (hypPiece true)) → σ ≠ C.pt → disc Δ z₀ z₁ σ ≠ BiSusp.north L := by
    intro σ _ hσ hne he
    obtain ⟨s, -, t, h0, hπ, -, h1⟩ := h.exists_eq hp hσ hne
    have := congrArg BiSusp.ht (h1.symm.trans he)
    rw [ht_conePt Δ s h0 hπ] at this
    exact h0.ne' this
  intro σ hσ τ hτ he
  by_cases h1 : σ = C.pt
  · by_contra h2
    exact key (τ := σ) hτ (fun h => h2 (h1.trans h.symm)) (by rw [← he, h1, disc_pt])
  by_cases h2 : τ = C.pt
  · exact absurd (by rw [he, h2, disc_pt]) (key (τ := σ) hσ h1)
  obtain ⟨s, hs, t, h0, hπ, h3, h4⟩ := h.exists_eq hp hσ h1
  obtain ⟨s', hs', t', h0', hπ', h3', h4'⟩ := h.exists_eq hp hτ h2
  have := h.lt
  obtain ⟨rfl, rfl⟩ := conePt_inj (Δ := Δ) (abs_lt.2 ⟨by linarith [hs.1, hs.2, hs'.1, hs'.2], by linarith [hs.1, hs.2, hs'.1, hs'.2]⟩)
    h0 hπ h0' hπ' (h4.symm.trans (he.trans h4'))
  rw [← h3, h3']

theorem ArcData.continuousAt_param (h : ArcData Δ z₀ z₁ D) {σ : HS 2} (h0 : tpMk C.pt (σ : 𝕄) ≠ 0) {s : ℝ} (hs : s ∈ Ioo z₀ z₁)
    (hd : Δ.d s = dirOf C.pt (σ : 𝕄)) : ContinuousAt (param Δ z₀ z₁) σ := by
  rw [ContinuousAt, h.param_eq hs hd]
  refine fun U hU => mem_map.2 ?_
  have h1 : ContinuousAt (fun τ : HS 2 => dirOf C.pt (τ : 𝕄)) σ :=
    ((continuousOn_dirOf C.pt).continuousAt ((isOpen_ne.preimage (continuous_tpMk C.pt)).mem_nhds h0)).comp
      continuous_subtype_val.continuousAt
  have h2 : Δ.d '' (U ∩ Ioo z₀ z₁) ∈ 𝓝 (dirOf C.pt (σ : 𝕄)) := by
    rw [← hd]; exact h.open_d.image_mem_nhds (inter_mem hU (Ioo_mem_nhds hs.1 hs.2))
  filter_upwards [h1.preimage_mem_nhds h2] with τ ⟨s', hs', he⟩
  rw [mem_preimage, h.param_eq hs'.2 he]; exact hs'.1

/-- **The disc is continuous on `closure ℍ²₊`**, at `p` too. -/
theorem ArcData.disc_continuousOn (h : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) :
    ContinuousOn (disc Δ z₀ z₁) (closure (HS.piece 2 (hypPiece true))) := by
  haveI := C.nonempty
  intro σ hσ
  by_cases hne : σ = C.pt
  · subst hne
    rw [ContinuousWithinAt, disc_pt]
    refine C.tendsto_apexNorth_of_ht (Metric.tendsto_nhds.2 fun δ hδ => ?_)
    filter_upwards [nhdsWithin_le_nhds (LeafSinkLight.eventually_height_lt Δ z₀ z₁ hδ), self_mem_nhdsWithin] with τ h1 h2
    by_cases hτ : τ = C.pt
    · rw [hτ, disc_pt]
      rw [show BiSusp.ht (BiSusp.north L) = 0 from by rw [← disc_pt (Δ := Δ) (z₀ := z₀) (z₁ := z₁)]; rw [disc_pt]; rfl, dist_self]
      exact hδ
    · obtain ⟨s, hs, t, ht0, htπ, h3, h4⟩ := h.exists_eq hp h2 hτ
      rw [h4, ht_conePt Δ s ht0 htπ, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact h1 s (Ioo_subset_Icc_self hs) t ht0 htπ h3
  · have h0 := tpMk_ne_of_minkB hp (minkB_neg_of_mem hp hσ hne)
    obtain ⟨s, hs, hd⟩ := h.exists_arc hp hσ hne
    have hP := h.continuousAt_param h0 hs hd
    have hW : ContinuousAt (fun τ => Δ.vlift (param Δ z₀ z₁ τ)) σ := Δ.continuous_vlift.continuousAt.comp hP
    have hT : ContinuousAt (fun τ : HS 2 => arcAngle C.pt (τ : 𝕄) (Δ.vlift (param Δ z₀ z₁ τ))) σ :=
      (continuousAt_arcAngle C.pt h0 (Δ.tpMk_vlift_ne _)).comp (f := fun τ : HS 2 => ((τ : 𝕄), Δ.vlift (param Δ z₀ z₁ τ)))
        (continuous_subtype_val.continuousAt.prodMk hW)
    have hK : ContinuousAt (fun τ : HS 2 => conePt Δ (param Δ z₀ z₁ τ) (arcAngle C.pt (τ : 𝕄) (Δ.vlift (param Δ z₀ z₁ τ)))) σ :=
      BiSusp.continuous_mk'.continuousAt.comp
        (f := fun τ : HS 2 => (Δ.E (param Δ z₀ z₁ τ), projIcc 0 Real.pi Real.pi_pos.le (arcAngle C.pt (τ : 𝕄) (Δ.vlift (param Δ z₀ z₁ τ)))))
        ((Δ.periodic.isCoveringMap.continuous.continuousAt.comp hP).prodMk (continuous_projIcc.continuousAt.comp hT))
    refine (hK.congr ?_).continuousWithinAt
    filter_upwards [isOpen_ne.mem_nhds hne] with τ hτ
    rw [disc, if_neg hτ]

end Model

/-! ## 5. The two sides of a light-like apex -/

section Apex

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H : Set M} {x : M}
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
  {z₀ z₁ : ℝ} {D : ℝ → ℝ}

/-- **The points over `[E s, t]` are read as `[cos t p + sin t w(s)]`**, in every chart, near `(s, t)`. -/
theorem eventually_read (hφ : A.IsIso Δ.suspStructure φ) {s t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) (htg : conePt Δ s t ∈ φ.target)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hwe : φ.symm (conePt Δ s t) ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ q : ℝ × ℝ in 𝓝 (s, t),
      e (φ.symm (conePt Δ q.1 q.2)) = G • arcPt C.pt (Δ.vlift q.1) q.2 := by
  have hws : φ.symm (conePt Δ s t) ∈ φ.source := φ.map_target htg
  have hφw : φ (φ.symm (conePt Δ s t)) = conePt Δ s t := φ.right_inv htg
  have hnp := conePt_notMem_poles Δ s ht0 htπ
  have hwn : φ.symm (conePt Δ s t) ∉ A.sing := fun h => hnp (by have := (hφ.1 _ hws).2 h; rwa [hφw] at this)
  obtain ⟨e', he', hwe'⟩ := Δ.suspStructure.exists_chart hnp
  obtain ⟨g, hg⟩ := hφ.2 _ hws hwn e he hwe e' he' (by rw [hφw]; exact hwe')
  obtain ⟨g', hg'⟩ := Δ.eventually_chart_lift' (X := ℝ × ℝ) he' (ŝ := Prod.fst) continuous_fst
    (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.2) (x₀ := (s, t))
    (by rw [coe_proj ht0 htπ]; exact ht0) (by rw [coe_proj ht0 htπ]; exact htπ) hwe'
  have hc : Continuous fun q : ℝ × ℝ => conePt Δ q.1 q.2 := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp continuous_snd))
  have h1 : Tendsto (fun q : ℝ × ℝ => conePt Δ q.1 q.2) (𝓝 (s, t)) (𝓝 (conePt Δ s t)) := hc.tendsto (s, t)
  have h2 := (φ.continuousAt_symm htg).tendsto.comp h1
  refine ⟨g⁻¹ * (g' : Causal.Flat.lorentz 2), ?_⟩
  filter_upwards [hg', h2.eventually hg, h1.eventually (φ.open_target.mem_nhds htg),
    continuous_snd.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ht0 htπ)] with q h3 h4 h5 h6
  simp only [Function.comp_apply] at h4
  rw [φ.right_inv h5] at h4
  rw [coe_proj h6.1 h6.2] at h3
  rw [mul_smul, eq_inv_smul_iff, ← h4]
  exact h3

theorem ne_of_mem_hyp (hp : C.pt ∈ HS.piece 2 .bdPlus) {σ : HS 2} (hσ : σ ∈ HS.piece 2 (hypPiece true)) : σ ≠ C.pt := fun h => by
  rw [h] at hσ
  have h2 := HS.region_eq_of_mem hσ; rw [HS.region_eq_of_mem hp] at h2; exact absurd h2 (by decide)

/-- **The disc is an HS-map on `ℍ²₊`**, read in `M`. -/
theorem ArcData.isHSMap_disc (hd : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hφ : A.IsIso Δ.suspStructure φ) :
    IsHSMap A ({σ | disc Δ z₀ z₁ σ ∈ φ.target} ∩ HS.piece 2 (hypPiece true)) (fun σ => φ.symm (disc Δ z₀ z₁ σ)) := by
  refine ⟨φ.continuousOn_symm.comp ((hd.disc_continuousOn hp).mono (inter_subset_right.trans subset_closure)) fun σ hσ => hσ.1,
    fun σ hσ => ?_⟩
  obtain ⟨s, hs, t, ht0, htπ, h1, h2⟩ := hd.exists_eq hp (subset_closure hσ.2) (ne_of_mem_hyp hp hσ.2)
  have htg : disc Δ z₀ z₁ σ ∈ φ.target := hσ.1
  rw [h2] at htg
  have hws : φ.symm (conePt Δ s t) ∈ φ.source := φ.map_target htg
  simp only [h2]
  refine ⟨fun h => conePt_notMem_poles Δ s ht0 htπ (by have := (hφ.1 _ hws).2 h; rwa [φ.right_inv htg] at this), fun e he hwe => ?_⟩
  obtain ⟨G, hG⟩ := eventually_read hφ ht0 htπ htg he hwe
  refine ⟨G, nhdsWithin_le_nhds ?_⟩
  have hne : tpMk C.pt (σ : 𝕄) ≠ 0 := by rw [← h1]; exact tpMk_arcPt_ne_zero C.pt (Δ.tpMk_vlift_ne s) ht0 htπ
  have hds : Δ.d s = dirOf C.pt (σ : 𝕄) := by rw [← h1, dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s) ht0 htπ, Δ.dirOf_vlift]
  have hP := hd.continuousAt_param hne hs hds
  have hT : ContinuousAt (fun τ : HS 2 => arcAngle C.pt (τ : 𝕄) (Δ.vlift (param Δ z₀ z₁ τ))) σ :=
    (continuousAt_arcAngle C.pt hne (Δ.tpMk_vlift_ne _)).comp (f := fun τ : HS 2 => ((τ : 𝕄), Δ.vlift (param Δ z₀ z₁ τ)))
      (continuous_subtype_val.continuousAt.prodMk (Δ.continuous_vlift.continuousAt.comp hP))
  have hPT : Tendsto (fun τ : HS 2 => (param Δ z₀ z₁ τ, arcAngle C.pt (τ : 𝕄) (Δ.vlift (param Δ z₀ z₁ τ)))) (𝓝 σ) (𝓝 (s, t)) := by
    have := hP.prodMk hT
    rw [ContinuousAt] at this
    convert this using 2
    rw [hd.param_eq hs hds, ← h1, arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s) ht0 htπ]
  filter_upwards [hPT.eventually hG, (isOpen_hyp true).mem_nhds hσ.2] with τ h3 h4
  obtain ⟨s', hs', t', ht0', htπ', h5, h6⟩ := hd.exists_eq hp (subset_closure h4) (ne_of_mem_hyp hp h4)
  have h7 : param Δ z₀ z₁ τ = s' := by rw [← h5]; exact hd.param_arcPt hs' ht0' htπ'
  have h8 : arcAngle C.pt (τ : 𝕄) (Δ.vlift s') = t' := by rw [← h5]; exact arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s') ht0' htπ'
  simp only [h7, h8, h5] at h3
  rw [h6]; exact h3

/-- **The side map of the hyperbolic side at a light-like apex of degree `2`**: near `p`, on the closed disc, `[cos t p + sin t w(s)] ↦ [E s, t]`,
`z₀ < s < z₁`. The cone is slit along a direction that enters `dS²`; the closed disc does not meet the slit. -/
theorem ArcData.exists_side (hd : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hx : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) {W : Set M} (hW : W ∈ 𝓝 x) (hWH : W ∩ A.hypPart true ⊆ H) :
    ∃ N, IsOpen N ∧ C.pt ∈ N ∧ (∀ σ ∈ N ∩ closure (HS.piece 2 (hypPiece true)), disc Δ z₀ z₁ σ ∈ φ.target) ∧
      ContinuousOn (fun σ => φ.symm (disc Δ z₀ z₁ σ)) (N ∩ closure (HS.piece 2 (hypPiece true))) ∧
      InjOn (fun σ => φ.symm (disc Δ z₀ z₁ σ)) (N ∩ closure (HS.piece 2 (hypPiece true))) ∧
      IsHSMap A (N ∩ HS.piece 2 (hypPiece true)) (fun σ => φ.symm (disc Δ z₀ z₁ σ)) ∧
      MapsTo (fun σ => φ.symm (disc Δ z₀ z₁ σ)) (N ∩ HS.piece 2 (hypPiece true)) H := by
  haveI := C.nonempty
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have hpcl : C.pt ∈ closure (HS.piece 2 (hypPiece true)) := by rw [closure_hyp]; exact Or.inr hp
  have hcont := hd.disc_continuousOn hp
  have hpre : φ.target ∩ φ.symm ⁻¹' W ∈ 𝓝 (disc Δ z₀ z₁ C.pt) := by
    rw [disc_pt, ← hN]
    exact inter_mem (φ.open_target.mem_nhds (φ.map_source hx)) ((φ.continuousAt_symm (φ.map_source hx)).preimage_mem_nhds
      (by rw [φ.left_inv hx]; exact hW))
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ((hcont _ hpcl).preimage_mem_nhdsWithin hpre)
  obtain ⟨N, hNV, hNo, hpN⟩ := mem_nhds_iff.1 hV
  have hsub : ∀ σ ∈ N ∩ closure (HS.piece 2 (hypPiece true)), disc Δ z₀ z₁ σ ∈ φ.target ∩ φ.symm ⁻¹' W := fun σ hσ =>
    hVV ⟨hNV hσ.1, hσ.2⟩
  have hkc : ContinuousOn (fun σ => φ.symm (disc Δ z₀ z₁ σ)) (N ∩ closure (HS.piece 2 (hypPiece true))) :=
    φ.continuousOn_symm.comp (hcont.mono inter_subset_right) fun σ hσ => (hsub σ hσ).1
  have hcone : ∀ σ ∈ N ∩ HS.piece 2 (hypPiece true), ∃ s ∈ Ioo z₀ z₁, ∃ t, 0 < t ∧ t < Real.pi ∧
      arcPt C.pt (Δ.vlift s) t = σ ∧ disc Δ z₀ z₁ σ = conePt Δ s t := fun σ hσ =>
    hd.exists_eq hp (subset_closure hσ.2) (ne_of_mem_hyp hp hσ.2)
  refine ⟨N, hNo, hpN, fun σ hσ => (hsub σ hσ).1, hkc, fun σ hσ τ hτ he => ?_,
    (hd.isHSMap_disc hp hφ).mono fun σ hσ => ⟨(hsub σ ⟨hσ.1, subset_closure hσ.2⟩).1, hσ.2⟩, fun σ hσ => ?_⟩
  · exact hd.disc_injOn hp hσ.2 hτ.2 (φ.symm.injOn (hsub σ hσ).1 (hsub τ hτ).1 he)
  · obtain ⟨s, hs, t, ht0, htπ, h1, h2⟩ := hcone σ hσ
    have h3 := hsub σ ⟨hσ.1, subset_closure hσ.2⟩
    refine hWH ⟨h3.2, Or.inl ?_⟩
    rw [h2] at h3
    show φ.symm (disc Δ z₀ z₁ σ) ∈ A.regPiece (hypPiece true)
    rw [h2]
    exact (mem_regPiece_conePt hφ ht0 htπ h3.1).2 (by rw [h1]; exact hσ.2)

/-- **The photons near the apex are on the disc**: they are over points of `∂ℍ²₊`. -/
theorem ArcData.photon_disc (hd : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hx : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) (hsd : ∃ W ∈ 𝓝 x, W ∩ A.sing ⊆ {x}) :
    ∀ᶠ w in 𝓝 x, w ∈ PhotonSides.bdPart A true → w ∈ φ.source ∧ ∃ σ ∈ HS.piece 2 .bdPlus, disc Δ z₀ z₁ σ = φ w := by
  haveI := C.nonempty
  have hN : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨W, hW, hWs⟩ := hsd
  obtain ⟨δ₁, hδ₁, hδ₁π, -, htgt, hrep⟩ := RegionAnnulus.exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) (univ_mem (f := 𝓝 C.pt))
  filter_upwards [φ.open_source.mem_nhds hx, hW, hrep] with w h1 h2 h3 hwb
  refine ⟨h1, ?_⟩
  by_cases hs : w ∈ A.sing
  · rw [show w = x from hWs ⟨h2, hs⟩, hN]
    exact ⟨_, hp, disc_pt⟩
  obtain ⟨s, -, t, ht0, ht1, he⟩ := h3 hs
  have htπ := ht1.trans_le hδ₁π
  have hb : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .bdPlus := (mem_regPiece_conePt hφ ht0 htπ (htgt s t ht0 ht1).1).1 (by
    rw [he]; exact hwb.resolve_right fun h => hs (A.singPiece_subset_sing _ h))
  have hB : Causal.Flat.minkB (C.pt : 𝕄) (arcPt C.pt (Δ.vlift s) t : 𝕄) < 0 :=
    minkB_neg_of_mem hp (by rw [closure_hyp]; exact Or.inr hb) (arcPt_ne s ht0 htπ)
  have hB' : Δ.photonB s < 0 := by
    have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne s) t
    rw [arcPt, coe_rayNormalize _ hv, arcVec, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right,
      Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hp.1, mul_zero, zero_add] at hB
    by_contra hc
    push Not at hc
    exact absurd hB (not_lt.2 (mul_nonneg (inv_nonneg.2 (norm_nonneg _))
      (mul_nonneg (Real.sin_pos_of_pos_of_lt_pi ht0 htπ).le hc)))
  obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem z₀ s
  have hs' := hd.mem _ hn (by rw [Δ.photonB_add_int]; exact hB')
  refine ⟨arcPt C.pt (Δ.vlift (s + n)) t, ?_, ?_⟩
  · rw [Δ.vlift_add_int, ← smul_arcPt C.pt _ (Δ.tpMk_vlift_ne s), HS.smul_mem_piece_iff]; exact hb
  · rw [hd.disc_arcPt hs' ht0 htπ, conePt, Δ.periodic.add_int, ← he, φ.right_inv (htgt s t ht0 ht1).1]
    rfl

/-- **The development of the de Sitter side at a light-like apex, with its formula**: the cone is slit along a direction `c` that enters
`ℍ²₊`, and `[E s, t] ↦ [cos t p + sin t w(s)]` for `c < s < c + 1`. The statement and the proof are those of `GX.DeSitterSide.exists_isSideDev_apex`,
with a given `c` and the formula. -/
theorem exists_sideDev_formula (hx : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0)
    (hsd : ∃ W ∈ 𝓝 x, W ∩ A.sing ⊆ {x}) (hp : C.pt ∈ HS.piece 2 .bdPlus) {c : ℝ} (hc : Δ.photonB c < 0) :
    ∃ V ∈ 𝓝 x, ∃ dev : M → HS 2, IsSideDev A V dev ∧ dev x = C.pt ∧
      ∀ w s t, s ∈ Ioo c (c + 1) → t ∈ Ioo 0 Real.pi → φ w = conePt Δ s t → dev w = arcPt C.pt (Δ.vlift s) t := by
  classical
  haveI := C.nonempty
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := hp.1
  obtain ⟨W, hW, hWs⟩ := hsd
  -- the slit is in `ℍ²` near the apex
  obtain ⟨δc, hδc, hslit⟩ : ∃ δc > 0, ∀ t, 0 < t → t < δc → arcPt C.pt (Δ.vlift c) t ∉ HS.closedDS := by
    have h1 : Continuous fun t : ℝ => 2 * Real.cos t * Δ.photonB c + Real.sin t * Δ.photonQ c := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, 2 * Real.cos t * Δ.photonB c + Real.sin t * Δ.photonQ c < 0 :=
      h1.continuousAt.eventually (gt_mem_nhds (by simp; linarith))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h2
    refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, fun t ht0 ht hcl => ?_⟩
    have h3 := hball (y := t) (by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; exact ht.trans_le (min_le_left _ _))
    have hs := Real.sin_pos_of_pos_of_lt_pi ht0 (ht.trans_le (min_le_right _ _))
    have hv := arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne c) t
    have h4 : Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift c) t : HS 2) : 𝕄) < 0 := by
      rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul, minkQ_arcVec_of_null hq]
      exact mul_neg_of_pos_of_neg (pow_pos (inv_pos.2 (norm_pos_iff.2 hv)) 2) (mul_neg_of_pos_of_neg hs h3)
    rcases HS.mem_closedDS_iff.1 hcl with h | h
    · exact absurd (minkQ_pos_of_mem_deSitter h) (by linarith)
    · have := (HS.minkQ_eq_zero_iff_mem_bd _).2 h
      linarith
  obtain ⟨δ₁, hδ₁, hδ₁π, -, htgt, hrep⟩ := RegionAnnulus.exists_rep hx hφ h0 (univ_mem (f := 𝓝 x)) (univ_mem (f := 𝓝 C.pt))
  set S : Set M := A.regDeSitter ∪ PhotonSides.bdPart A true with hS
  set dev : M → HS 2 := fun w => if h : ∃ q : ℝ × ℝ, q.1 ∈ Ioo c (c + 1) ∧ q.2 ∈ Ioo 0 Real.pi ∧ φ w = conePt Δ q.1 q.2
    then arcPt C.pt (Δ.vlift h.choose.1) h.choose.2 else C.pt with hdev
  have hdevv : ∀ w s t, s ∈ Ioo c (c + 1) → t ∈ Ioo 0 Real.pi → φ w = conePt Δ s t →
      dev w = arcPt C.pt (Δ.vlift s) t := by
    intro w s t hs ht hw
    have hex : ∃ q : ℝ × ℝ, q.1 ∈ Ioo c (c + 1) ∧ q.2 ∈ Ioo 0 Real.pi ∧ φ w = conePt Δ q.1 q.2 := ⟨(s, t), hs, ht, hw⟩
    simp only [hdev]
    rw [dif_pos hex]
    obtain ⟨h1, h2, h3⟩ := hex.choose_spec
    replace h3 := hw.symm.trans h3
    obtain ⟨h4, h5⟩ := BiSusp.eq_of_mk_eq_mk_of_pos (by rw [coe_proj ht.1 ht.2]; exact ht.1)
      (by rw [coe_proj ht.1 ht.2]; exact ht.2) h3
    have h6 := congrArg Subtype.val h5
    rw [coe_proj ht.1 ht.2, coe_proj h2.1 h2.2] at h6
    obtain ⟨n, hn⟩ := Δ.periodic.fiber _ _ h4
    have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (abs_lt.2
      ⟨by linarith [h1.1, h1.2, hs.1, hs.2], by linarith [h1.1, h1.2, hs.1, hs.2]⟩)
    rw [this, Int.cast_zero, add_zero] at hn
    rw [hn, ← h6]
  -- the points near `x`
  set δ := min δ₁ δc with hδ
  have hopen : {w | BiSusp.ht (φ w) < δ} ∈ 𝓝 x :=
    (φ.continuousAt hx).preimage_mem_nhds ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
      show BiSusp.ht (φ x) < _; rw [h0]; exact lt_min hδ₁ hδc))
  set V : Set M := {w | (w ∉ A.sing → ∃ s ∈ Icc (0 : ℝ) 1, ∃ t, 0 < t ∧ t < δ₁ ∧ φ.symm (conePt Δ s t) = w) ∧
    BiSusp.ht (φ w) < δ ∧ w ∈ φ.source ∧ w ∈ W} with hV
  have hVx : V ∈ 𝓝 x := by
    filter_upwards [hrep, hopen, φ.open_source.mem_nhds hx, hW] with w h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have hns : ∀ w ∈ V, w ≠ x → w ∉ A.sing := fun w hw hne hs => hne (hWs ⟨hw.2.2.2, hs⟩)
  have hcone : ∀ w ∈ V, w ∈ S → w ≠ x → ∃ s ∈ Ioo c (c + 1), ∃ t, 0 < t ∧ t < δ₁ ∧ w = φ.symm (conePt Δ s t) := by
    intro w hw hwS hne
    have hsg := hns w hw hne
    obtain ⟨s', -, t, ht0, ht1, he⟩ := hw.1 hsg
    obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem c s'
    have hcp : conePt Δ (s' + n) t = conePt Δ s' t := by rw [conePt, conePt, Δ.periodic.add_int]
    rw [← hcp] at he
    refine ⟨s' + n, ⟨hn.1.lt_of_ne ?_, hn.2⟩, t, ht0, ht1, he.symm⟩
    intro hcs
    rw [← hcs] at he
    have htg := (htgt c t ht0 ht1).1
    have hht := hw.2.1
    rw [← he, φ.right_inv htg, ht_conePt Δ c ht0 (ht1.trans_le hδ₁π)] at hht
    refine hslit t ht0 (hht.trans_le (min_le_right _ _)) ?_
    have key : ∀ P, w ∈ A.regPiece P → arcPt C.pt (Δ.vlift c) t ∈ HS.piece 2 P := fun P h =>
      (mem_regPiece_conePt (P := P) hφ ht0 (ht1.trans_le hδ₁π) htg).1 (by rw [he]; exact h)
    rcases hwS with h | h
    · exact HS.mem_closedDS_iff.2 (Or.inl (key .deSitter h))
    · exact HS.mem_closedDS_iff.2 (Or.inr (Or.inl (key .bdPlus (h.resolve_right fun h => hsg (A.singPiece_subset_sing _ h)))))
  -- the reading at a point of the slit cone
  have hread : ∀ s ∈ Ioo c (c + 1), ∀ t, 0 < t → t < δ₁ → ∃ e ∈ A.atlas, φ.symm (conePt Δ s t) ∈ e.source ∧
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 (φ.symm (conePt Δ s t)), e w' = g • dev w' := by
    intro s hs t ht0 ht1
    have htπ := ht1.trans_le hδ₁π
    have htg := (htgt s t ht0 ht1).1
    set w := φ.symm (conePt Δ s t) with hw
    have hws : w ∈ φ.source := φ.map_target htg
    have hφw : φ w = conePt Δ s t := φ.right_inv htg
    have hnp := conePt_notMem_poles Δ s ht0 htπ
    have hwn : w ∉ A.sing := fun h => hnp (by have := (hφ.1 _ hws).2 h; rwa [hφw] at this)
    obtain ⟨e, he, hwe⟩ := A.exists_chart hwn
    obtain ⟨e', he', hwe'⟩ := Δ.suspStructure.exists_chart hnp
    obtain ⟨g, hg⟩ := hφ.2 _ hws hwn e he hwe e' he' (by rw [hφw]; exact hwe')
    obtain ⟨g', hg'⟩ := Δ.eventually_chart_lift' (X := ℝ × ℝ) he' (ŝ := Prod.fst) continuous_fst
      (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.2) (x₀ := (s, t))
      (by rw [coe_proj ht0 htπ]; exact ht0) (by rw [coe_proj ht0 htπ]; exact htπ) hwe'
    have hP : {q : ℝ × ℝ | q.1 ∈ Ioo c (c + 1)} ∈ 𝓝 (s, t) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hs.1 hs.2)
    have h1 := (φ.continuousAt hws).preimage_mem_nhds
      (by rw [hφw]; exact DeSitterSide.image_conePt_mem_nhds Δ ht0 htπ (inter_mem hg' hP))
    refine ⟨e, he, hwe, g⁻¹ * (g' : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hg, h1] with w' h2 ⟨q, ⟨⟨h3, h4⟩, h5⟩, h6⟩
    have h6' : φ w' = conePt Δ q.1 q.2 := h6.symm
    rw [hdevv w' q.1 q.2 h4 h5 h6', mul_smul, eq_inv_smul_iff, ← h2, h6']
    have h3' := h3
    simp only [mem_setOf_eq] at h3'
    rw [coe_proj h5.1 h5.2] at h3'
    exact h3'
  have hxp : dev x = C.pt := by
    simp only [hdev]
    rw [dif_neg]
    rintro ⟨q, -, h2, h3⟩
    have := congrArg BiSusp.ht h3
    rw [h0, ht_conePt Δ _ h2.1 h2.2] at this
    exact h2.1.ne this
  refine ⟨V, hVx, dev, ⟨?_, ?_, ?_⟩, hxp, hdevv⟩
  · rintro w ⟨hw, hwS⟩
    by_cases hwx : w = x
    · rw [hwx, ContinuousWithinAt, hxp]
      intro N hN
      obtain ⟨δ', hδ', hδN⟩ := LeafSinkLight.exists_height_of_nhds Δ c (c + 1) hN
      have h1 : {w | BiSusp.ht (φ w) < δ'} ∈ 𝓝 x :=
        (φ.continuousAt hx).preimage_mem_nhds ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by
          show BiSusp.ht (φ x) < _; rw [h0]; exact hδ'))
      show ∀ᶠ w' in 𝓝[_] x, dev w' ∈ N
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, self_mem_nhdsWithin] with w' h2 h3
      by_cases hwx' : w' = x
      · rw [hwx', hxp]; exact mem_of_mem_nhds hN
      · obtain ⟨s, hs, t, ht0, ht1, he⟩ := hcone w' h3.1 h3.2 hwx'
        have hφw : φ w' = conePt Δ s t := by rw [he]; exact φ.right_inv (htgt s t ht0 ht1).1
        have htπ := ht1.trans_le hδ₁π
        rw [hdevv w' s t hs ⟨ht0, htπ⟩ hφw]
        refine hδN s (Ioo_subset_Icc_self hs) t ht0 ?_
        have h2' : BiSusp.ht (φ w') < δ' := h2
        rwa [hφw, ht_conePt Δ s ht0 htπ] at h2'
    · obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw hwS hwx
      obtain ⟨e, he, hwe, g, hg⟩ := hread s hs t ht0 ht1
      refine ContinuousAt.continuousWithinAt ?_
      refine (((continuous_const_smul g⁻¹).continuousAt.comp (e.continuousAt hwe)).congr ?_)
      filter_upwards [hg] with w' h1
      show g⁻¹ • e w' = _
      rw [h1, inv_smul_smul]
  · intro w hw hwd
    have hwx : w ≠ x := by
      rintro rfl
      have hxs : w ∈ A.sing := (hφ.1 w hx).1 (by rw [BiSusp.eq_north_of_ht h0]; exact Or.inl rfl)
      exact (A.mem_regDeSitter_iff.1 hwd).1 hxs
    obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw (Or.inl hwd) hwx
    exact hread s hs t ht0 ht1
  · intro w hw hwb
    by_cases hwx : w = x
    · rw [hwx, hxp]; exact hp
    · have hsg := hns w hw hwx
      obtain ⟨s, hs, t, ht0, ht1, rfl⟩ := hcone w hw (Or.inr hwb) hwx
      obtain ⟨e, he, hwe, g, hg⟩ := hread s hs t ht0 ht1
      have := (A.mem_regPiece_iff.1 (hwb.resolve_right fun h => hsg (A.singPiece_subset_sing _ h))).2 e he hwe
      rw [hg.self_of_nhds] at this
      exact (HS.smul_mem_piece_iff g).1 this

end Apex

/-! ## 6. The comparison at one light-like apex -/

section Compare

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {z₀ z₁ : ℝ} {D : ℝ → ℝ}

/-- There is one null point on the open arc from `p` to `−p` in a direction that enters `ℍ²`. -/
theorem null_unique {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄} (hw : tpMk p w ≠ 0)
    (hB : Causal.Flat.minkB (p : 𝕄) w < 0) {t t' : ℝ} (h0 : 0 < t) (hπ : t < Real.pi) (h0' : 0 < t') (hπ' : t' < Real.pi)
    (h : Causal.Flat.minkQ (arcPt p w t : 𝕄) = 0) (h' : Causal.Flat.minkQ (arcPt p w t' : 𝕄) = 0) : t = t' := by
  have key : ∀ {t : ℝ}, 0 < t → t < Real.pi → Causal.Flat.minkQ (arcPt p w t : 𝕄) = 0 →
      2 * Real.cos t * Causal.Flat.minkB (p : 𝕄) w + Real.sin t * Causal.Flat.minkQ w = 0 := by
    intro t h0 hπ h
    have hv := arcVec_ne_zero p hw t
    rw [arcPt, coe_rayNormalize _ hv, Causal.Flat.minkQ_smul, minkQ_arcVec_of_null hp] at h
    have h1 := (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.2 hv)))
    exact (mul_eq_zero.1 h1).resolve_left (Real.sin_pos_of_pos_of_lt_pi h0 hπ).ne'
  have e1 := key h0 hπ h
  have e2 := key h0' hπ' h'
  have e3 : 2 * Causal.Flat.minkB (p : 𝕄) w * Real.sin (t - t') = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin t * e2 - Real.sin t' * e1
  have e4 : Real.sin (t - t') = 0 := (mul_eq_zero.1 e3).resolve_left (by linarith : 2 * Causal.Flat.minkB (p : 𝕄) w < 0).ne
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)).ne e4
  · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne' e4

theorem continuous_minkB_right (m : 𝕄) : Continuous fun v : 𝕄 => Causal.Flat.minkB v m := by
  simp only [Causal.Flat.minkB]; fun_prop

/-- An element of `G̃` over `g`, fixing a point over a fixed point of `g`. -/
theorem exists_lift_fixed {g : Causal.Flat.lorentz 2} {x₀ : ℝ} (h : g • bdPt true x₀ = bdPt true x₀) :
    ∃ γ : GTilde, lor γ = g ∧ γ x₀ = x₀ := by
  obtain ⟨γ₀, rfl⟩ := lor_surjective g
  rw [← bdPt_apply, bdPt_eq_iff] at h
  obtain ⟨n, hn⟩ := h
  refine ⟨GTilde.delta ^ (-n) * γ₀, ?_, ?_⟩
  · rw [lor, map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul]; rfl
  · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; linarith

/-- An inequality on a period beside a fixed point is an inequality everywhere. -/
theorem le_of_period {b : Bool} {γ : GTilde} {x₀ : ℝ} (h0 : γ x₀ = x₀) (h : ∀ y ∈ Ioo x₀ (x₀ + 1), Le b (γ y) y) (y : ℝ) :
    Le b (γ y) y := by
  obtain ⟨n, hn⟩ := PhotonSides.exists_int_add_mem x₀ y
  have h1 : Le b (γ (y + n)) (y + n) := by
    rcases hn.1.eq_or_lt with h' | h'
    · rw [← h', h0]; exact Le.refl b _
    · exact h _ ⟨h', hn.2⟩
  rw [GTilde.map_add_int] at h1
  have := h1.add (-(n : ℝ))
  simpa using this

/-- As `le_of_period`, for the reverse inequality. -/
theorem ge_of_period {b : Bool} {γ : GTilde} {x₀ : ℝ} (h0 : γ x₀ = x₀) (h : ∀ y ∈ Ioo x₀ (x₀ + 1), Le b y (γ y)) (y : ℝ) :
    Le b y (γ y) := by
  have key : ∀ {x y : ℝ}, Le b x y ↔ Le (!b) y x := by intro x y; cases b <;> exact Iff.rfl
  exact key.2 (le_of_period h0 (fun y hy => key.1 (h y hy)) y)

/-- **The comparison at a light-like apex.** `x₀ ∈ ℝP̃¹` is over `p`. The photons near the apex are `disc (bdPt y)`; the de Sitter side reads them by
`γ₋` for `y ≤ x₀` and by `γ₊` for `y ≥ x₀`, applied to `bdPt y`, where one of `γ₋`, `γ₊` is `1` and the other lifts the holonomy of the link and fixes `x₀`.
For the convention of record `γ₊ ≤ γ₋` on `ℝP̃¹`, whichever arc the holonomy moves. -/
theorem ArcData.exists_compare (hd : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) :
    ∃ (x₀ c : ℝ) (γm γp : GTilde), bdPt true x₀ = C.pt ∧ c ∈ Ioo z₀ z₁ ∧ γm x₀ = x₀ ∧ γp x₀ = x₀ ∧
      ((lor γm = 1 ∧ lor γp = Δ.hol) ∨ (lor γm = Δ.hol ∧ lor γp = 1)) ∧
      (∀ b, LightSign b C → ∀ y, Le b (γp y) (γm y)) ∧
      ∀ s ∈ Ioo z₀ z₁, ∀ t, 0 < t → t < Real.pi → ∀ y, bdPt true y = arcPt C.pt (Δ.vlift s) t →
        (x₀ - 1 / 2 < y → y < x₀ → (s < c ∧ lor γm = Δ.hol) ∨ (c < s ∧ lor γm = 1)) ∧
        (x₀ < y → y < x₀ + 1 / 2 → (s < c ∧ lor γp = Δ.hol) ∨ (c < s ∧ lor γp = 1)) := by
  obtain ⟨x₀, hx₀⟩ := exists_bdPt (b := true) hp
  set p : HS 2 := C.pt with hpdef
  set m := Δ.vlift z₀ with hm
  have hBm : Causal.Flat.minkB (p : 𝕄) m = 0 := hd.zero₀
  set F : ℝ → ℝ := fun y => slope p m (bdPt true y : 𝕄) with hF
  have hbd : ∀ y, bdPt true y ∈ HS.piece 2 .bdPlus := fun y => bdPt_mem true y
  have hne : ∀ y ∈ Ioo x₀ (x₀ + 1), bdPt true y ≠ p := fun y hy h => by
    rw [← hx₀, bdPt_eq_iff] at h
    obtain ⟨n, hn⟩ := h
    have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (by rw [← hn, abs_lt]; constructor <;> linarith [hy.1, hy.2])
    rw [this, Int.cast_zero] at hn; linarith [hy.1]
  have hsl : ∀ s ∈ Ioo z₀ z₁, ∀ t, 0 < t → t < Real.pi → ∀ y, bdPt true y = arcPt p (Δ.vlift s) t → F y = slope p m (Δ.vlift s) := by
    intro s _ t h0 hπ y hy
    simp only [hF]; rw [hy, slope_arcPt hp.1 hBm (Δ.tpMk_vlift_ne s) h0 hπ]
  have hcone : ∀ y ∈ Ioo x₀ (x₀ + 1), ∃ s ∈ Ioo z₀ z₁, ∃ t, 0 < t ∧ t < Real.pi ∧ bdPt true y = arcPt p (Δ.vlift s) t := by
    intro y hy
    obtain ⟨s, hs, t, h0, hπ, h1, -⟩ := hd.exists_eq hp (bdPt_mem_closure true y) (hne y hy)
    exact ⟨s, hs, t, h0, hπ, h1.symm⟩
  have hinj : InjOn F (Ioo x₀ (x₀ + 1)) := by
    intro y hy y' hy' he
    obtain ⟨s, hs, t, h0, hπ, h1⟩ := hcone y hy
    obtain ⟨s', hs', t', h0', hπ', h1'⟩ := hcone y' hy'
    rw [hsl s hs t h0 hπ y h1, hsl s' hs' t' h0' hπ' y' h1'] at he
    obtain rfl := hd.slope_anti.injOn hs hs' he
    have h2 : t = t' := null_unique hp.1 (Δ.tpMk_vlift_ne s) (hd.neg s hs) h0 hπ h0' hπ' (by rw [← h1]; exact (hbd y).1)
      (by rw [← h1']; exact (hbd y').1)
    rw [← h2, ← h1, bdPt_eq_iff] at h1'
    obtain ⟨n, hn⟩ := h1'
    have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (by rw [← hn, abs_lt]; constructor <;> linarith [hy.1, hy.2, hy'.1, hy'.2])
    rw [this, Int.cast_zero] at hn; linarith
  have hcont : ContinuousOn F (Ioo x₀ (x₀ + 1)) := by
    have h1 : Continuous fun y => ((bdPt true y : HS 2) : 𝕄) := continuous_subtype_val.comp (continuous_bdPt true)
    refine ContinuousOn.div ((continuous_minkB_right m).comp h1).continuousOn ((continuous_minkB_right p).comp h1).neg.continuousOn fun y hy => ?_
    have := minkB_neg_of_mem hp (bdPt_mem_closure true y) (hne y hy)
    rw [Causal.Flat.minkB_comm] at this
    show -Causal.Flat.minkB (bdPt true y : 𝕄) p ≠ 0
    exact (by linarith : (0 : ℝ) < -Causal.Flat.minkB (bdPt true y : 𝕄) p).ne'
  -- the lift of the holonomy
  obtain ⟨γ, hγ, hγ0⟩ := exists_lift_fixed (g := (Δ.hol : Causal.Flat.lorentz 2)) (x₀ := x₀) (by rw [hx₀]; exact gammaP_smul_pt _)
  have hγI : ∀ y ∈ Ioo x₀ (x₀ + 1), γ y ∈ Ioo x₀ (x₀ + 1) := fun y hy => by
    have h1 := GTilde.strictMono γ hy.1
    have h2 := GTilde.strictMono γ hy.2
    have h3 := GTilde.map_add_int γ x₀ 1
    rw [Int.cast_one] at h3
    rw [hγ0] at h1; rw [h3, hγ0] at h2
    exact ⟨h1, h2⟩
  have hγF : ∀ b, LightSign b C → ∀ y ∈ Ioo x₀ (x₀ + 1), Le b (F y) (F (γ y)) := by
    intro b hb y hy
    obtain ⟨s, hs, t, h0, hπ, h1⟩ := hcone y hy
    have h2 : bdPt true (γ y) = arcPt p (Δ.vlift (s + 1)) t := by
      rw [bdPt_apply, hγ, h1, smul_arcPt p _ (Δ.tpMk_vlift_ne s), Δ.vlift_add_one]
    have h3 : F (γ y) = slope p m (Δ.vlift (s + 1)) := by
      simp only [hF]; rw [h2, slope_arcPt hp.1 hBm (Δ.tpMk_vlift_ne _) h0 hπ]
    rw [h3, hsl s hs t h0 hπ y h1]
    exact hd.slope_succ hb hs
  -- the direction of the slit
  have hyc : x₀ + 1 / 2 ∈ Ioo x₀ (x₀ + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨c, hc, tc, hc0, hcπ, hc1⟩ := hcone _ hyc
  have hFc := hsl c hc tc hc0 hcπ _ hc1
  have hup : ∀ s ∈ Ioo z₀ z₁, slope p m (Δ.vlift c) < slope p m (Δ.vlift s) → s < c := fun s hs h =>
    (hd.slope_anti.lt_iff_gt hc hs).1 h
  have hdown : ∀ s ∈ Ioo z₀ z₁, slope p m (Δ.vlift s) < slope p m (Δ.vlift c) → c < s := fun s hs h =>
    (hd.slope_anti.lt_iff_gt hs hc).1 h
  have hshift : ∀ s ∈ Ioo z₀ z₁, ∀ t, 0 < t → t < Real.pi → ∀ y, bdPt true y = arcPt p (Δ.vlift s) t →
      F (y + 1) = slope p m (Δ.vlift s) := fun s hs t h0 hπ y hy => by
    have := bdPt_add_int true y 1
    rw [Int.cast_one] at this
    exact hsl s hs t h0 hπ (y + 1) (this.trans hy)
  have hone : lor (1 : GTilde) = 1 := by rw [lor, map_one, map_one]
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (by linarith) hcont hinj with hmono | hanti
  · refine ⟨x₀, c, γ, 1, hx₀, hc, hγ0, rfl, Or.inr ⟨hγ, hone⟩, fun b hb y => ?_, fun s hs t h0 hπ y hy => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
    · rw [GTilde.one_apply]
      refine ge_of_period hγ0 (fun y hy => ?_) y
      have := hγF b hb y hy
      cases b
      · exact (hmono.le_iff_le (hγI y hy) hy).1 this
      · exact (hmono.le_iff_le hy (hγI y hy)).1 this
    · refine Or.inl ⟨hup s hs ?_, hγ⟩
      rw [← hFc, ← hshift s hs t h0 hπ y hy]
      exact hmono hyc ⟨by linarith, by linarith⟩ (by linarith)
    · refine Or.inr ⟨hdown s hs ?_, hone⟩
      rw [← hFc, ← hsl s hs t h0 hπ y hy]
      exact hmono ⟨h1, by linarith⟩ hyc h2
  · refine ⟨x₀, c, 1, γ, hx₀, hc, rfl, hγ0, Or.inl ⟨hone, hγ⟩, fun b hb y => ?_, fun s hs t h0 hπ y hy => ⟨fun h1 h2 => ?_, fun h1 h2 => ?_⟩⟩
    · rw [GTilde.one_apply]
      refine le_of_period hγ0 (fun y hy => ?_) y
      have := hγF b hb y hy
      cases b
      · exact (hanti.le_iff_ge (hγI y hy) hy).1 this
      · exact (hanti.le_iff_ge hy (hγI y hy)).1 this
    · refine Or.inr ⟨hdown s hs ?_, hone⟩
      rw [← hFc, ← hshift s hs t h0 hπ y hy]
      exact hanti hyc ⟨by linarith, by linarith⟩ (by linarith)
    · refine Or.inl ⟨hup s hs ?_, hγ⟩
      rw [← hFc, ← hsl s hs t h0 hπ y hy]
      exact hanti ⟨h1, by linarith⟩ hyc h2

end Compare

/-! ## 7. The labels of the photons from the two sides -/

section Labels

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M}

/-- **The label of the photons from the hyperbolic side at `z`**: `ℓ` takes the photons near `z` to `∂ℍ²₊`, and `k` is a map from the closed disc near `ℓ z`,
continuous and injective, an HS-map on `ℍ²₊` with values in `H`, inverse to `ℓ` on the photons. -/
structure IsLabel (A : SingularHSStructure M) (H : Set M) {Z : Set M} (z : Z) (ℓ : Z → HS 2) (N : Set (HS 2)) (k : HS 2 → M) : Prop where
  isOpen : IsOpen N
  mem : ℓ z ∈ N
  cont : ContinuousOn k (N ∩ closure (HS.piece 2 (hypPiece true)))
  inj : InjOn k (N ∩ closure (HS.piece 2 (hypPiece true)))
  hs : IsHSMap A (N ∩ HS.piece 2 (hypPiece true)) k
  maps : MapsTo k (N ∩ HS.piece 2 (hypPiece true)) H
  near : ∀ᶠ z' in 𝓝 z, ContinuousAt ℓ z' ∧ ℓ z' ∈ HS.piece 2 .bdPlus ∧ k (ℓ z') = z'

/-- **The sign of a photon `x`**: every link of `x` at a light-like point has the sign `b`. A regular `x` has none. -/
def SignAt (b : Bool) (A : SingularHSStructure M) (x : M) : Prop :=
  ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C → Causal.Flat.minkQ (C.pt : 𝕄) = 0 → LightSign b C

/-- `x` has a link of non-trivial holonomy at a light-like point of degree `2`. -/
def Twisted (A : SingularHSStructure M) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ ∃ b c, C.HasType (.lightlike b c 2)

/-- **The two readings of the photons near `z`**, `ℓ` from the side of `H` and `dev` from the de Sitter side. `x₀ ∈ ℝP̃¹` is over `ℓ z`: on one side of `z`
`dev = γ₋ • ℓ`, on the other `dev = γ₊ • ℓ`. -/
def Compared (A : SingularHSStructure M) {Z : Set M} (z : Z) (ℓ : Z → HS 2) (dev : M → HS 2) : Prop :=
  ∃ (x₀ : ℝ) (γm γp : GTilde), bdPt true x₀ = ℓ z ∧ γm x₀ = x₀ ∧ γp x₀ = x₀ ∧ ((z : M) ∉ A.sing → γm = 1 ∧ γp = 1) ∧
    (∀ b, SignAt b A z → ∀ y, Le b (γp y) (γm y)) ∧ (Twisted A z → γm ≠ γp) ∧
    ∀ᶠ z' : Z in 𝓝 z, ∀ y, bdPt true y = ℓ z' →
      (x₀ - 1 / 2 < y → y ≤ x₀ → dev z' = lor γm • ℓ z') ∧ (x₀ ≤ y → y < x₀ + 1 / 2 → dev z' = lor γp • ℓ z')

theorem lor_one : lor (1 : GTilde) = 1 := by rw [lor, map_one, map_one]

/-- **At a regular photon the two readings are one chart.** -/
theorem exists_label_regular {z : Z} (hs : (z : M) ∉ A.sing) (hZ : Z ⊆ PhotonSides.bdPart A true) {W : Set M} (hW : IsOpen W)
    (hzW : (z : M) ∈ W) (hWH : W ∩ A.hypPart true ⊆ H) :
    ∃ ℓ N k, IsLabel A H z ℓ N k ∧ ∃ V ∈ 𝓝 (z : M), ∃ dev, IsSideDev A V dev ∧ Compared A z ℓ dev := by
  obtain ⟨e, he, hze⟩ := A.exists_chart hs
  have hreg : ∀ w ∈ Z, w ∈ e.source → e w ∈ HS.piece 2 .bdPlus := fun w hw hwe => by
    have hns : w ∉ A.sing := by
      have : w ∈ support A.atlas := mem_support.2 ⟨e, he, hwe⟩
      rwa [A.support_eq] at this
    exact (A.mem_regPiece_iff.1 ((hZ hw).resolve_right fun h => hns (A.singPiece_subset_sing _ h))).2 e he hwe
  have hsrc : ∀ᶠ z' : Z in 𝓝 z, (z' : M) ∈ e.source :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hze)
  refine ⟨fun z' => e z', e.target ∩ e.symm ⁻¹' W, e.symm, ⟨e.symm.isOpen_inter_preimage hW, ⟨e.map_source hze, ?_⟩,
    e.continuousOn_symm.mono (inter_subset_left.trans inter_subset_left), e.symm.injOn.mono (inter_subset_left.trans inter_subset_left),
    HypFirstCone.isHSMap_symm he (inter_subset_left.trans inter_subset_left), fun σ hσ => ?_, ?_⟩, e.source, e.open_source.mem_nhds hze, e,
    DeSitterSide.isSideDev_chart he, ?_⟩
  · rw [mem_preimage, e.left_inv hze]; exact hzW
  · refine hWH ⟨hσ.1.2, Or.inl ⟨e, he, e.map_target hσ.1.1, ?_⟩⟩
    rw [e.right_inv hσ.1.1]; exact hσ.2
  · filter_upwards [hsrc] with z' h1
    exact ⟨(e.continuousAt h1).comp continuous_subtype_val.continuousAt, hreg z' z'.2 h1, e.left_inv h1⟩
  · obtain ⟨x₀, hx₀⟩ := exists_bdPt (b := true) (hreg z z.2 hze)
    refine ⟨x₀, 1, 1, hx₀, rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun b _ y => Le.refl b _, fun ⟨L, _, C, hC, _⟩ => absurd hC.mem_sing hs,
      Eventually.of_forall fun z' y _ => ⟨fun _ _ => ?_, fun _ _ => ?_⟩⟩ <;> rw [lor_one, one_smul]

/-- A circle of type `.lightlike` has non-trivial holonomy. -/
theorem hol_ne_one {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b c : Bool}
    (hC : C.HasType (.lightlike b c 2)) : (Δ.hol : Causal.Flat.lorentz 2) ≠ 1 := by
  intro h1
  have hh : Δ.hol = 1 := Subtype.ext h1
  have hdeg : C.linkType.degree = 2 := by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl
  have ht := GammaLinkCircle.hasType_iff.1 hC
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent (p := C.pt)
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have hd : ∀ s, linkCover C.pt θ (D (s + 1)) = linkCover C.pt θ (D s) := fun s => by rw [hD, hD, Δ.d_add_one, hh, one_smul]
  -- a lifted pair whose holonomy is `δ² g`, `g` with a fixed point, `g` over the identity
  have key : ∀ {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}, C.IsLiftedDev θ E D f → (∀ s, linkCover C.pt θ (D (s + 1)) = linkCover C.pt θ (D s)) → False := by
    intro E D f h hd
    obtain ⟨g, hg, hfg, -, -⟩ := h.exists_of_one_le_degree hθ (by rw [hdeg]; norm_num)
    have hr := range_eq_univ.1 (h.range_eq_univ (by omega) hg hfg)
    have hg1 : g = 1 := by
      refine GTilde.ext' fun x => ?_
      obtain ⟨s, rfl⟩ := hr x
      obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 (hd s)
      rw [h.2.2.2.2, hfg, hdeg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply] at hn
      have h2 := GammaLinkCircle.DevData.gtilde_two_mul_eq_zero hg (y := D s) (m := -n - 1) (by push_cast at hn ⊢; linarith)
      rw [GTilde.one_apply]
      have h3 : (n : ℝ) = -1 := by exact_mod_cast (by omega : n = -1)
      rw [h3] at hn; push_cast at hn; linarith
    have h4 : C.HasType (.trivialHolonomy C.linkType.degree) := by
      obtain ⟨-, -, -, h5, h6⟩ := h.exists_of_one_le_degree hθ (by rw [hdeg]; norm_num)
      exact ⟨θ, hθ, E, D, f, h, h5, h6, by rw [hfg, hg1, mul_one]⟩
    rw [GammaLinkCircle.hasType_iff, ht] at h4
    cases h4
  rcases Δ.isLiftedDev_or hDc hD hf with h | h
  · exact key h hd
  · refine key h fun s => ?_
    simp only [Function.comp_apply]
    rw [show -s = -(s + 1) + 1 by ring, hd]

/-- **At a light-like apex of degree `2`**: the two readings, compared by the holonomy of the link on one of the two arcs. -/
theorem exists_label_apex {z : Z} (hZ : Z ⊆ PhotonSides.bdPart A true) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (hC : A.IsApexLink (z : M) C) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hdeg : C.linkType.degree = 2)
    (hsd : ∃ W ∈ 𝓝 (z : M), W ∩ A.sing ⊆ {(z : M)}) {W : Set M} (hW : W ∈ 𝓝 (z : M)) (hWH : W ∩ A.hypPart true ⊆ H) :
    ∃ ℓ N k, IsLabel A H z ℓ N k ∧ ∃ V ∈ 𝓝 (z : M), ∃ dev, IsSideDev A V dev ∧ Compared A z ℓ dev := by
  classical
  haveI := C.nonempty
  haveI := C.t2Space_susp
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := id hC
  obtain ⟨z₀, z₁, D, hd⟩ := exists_arcData Δ hp.1 hdeg
  obtain ⟨N, hNo, hpN, hNt, hkc, hki, hks, hkm⟩ := hd.exists_side hp hx hφ h0 hW hWH
  have hph := hd.photon_disc hp hx hφ h0 hsd
  have hcl : IsCompact (closure (HS.piece 2 (hypPiece true))) := isClosed_closure.isCompact
  have hbc : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .bdPlus → σ ∈ closure (HS.piece 2 (hypPiece true)) := fun h => by
    rw [closure_hyp]; exact Or.inr h
  set K := disc Δ z₀ z₁ with hK
  have hKi := hd.disc_injOn hp
  have hKc := hd.disc_continuousOn hp
  set J : BiSusp L → HS 2 := Function.invFunOn K (closure (HS.piece 2 (hypPiece true))) with hJ
  have hJK : ∀ σ ∈ closure (HS.piece 2 (hypPiece true)), J (K σ) = σ := fun σ hσ => hKi.leftInvOn_invFunOn hσ
  have hJc : ContinuousOn J (K '' closure (HS.piece 2 (hypPiece true))) := by
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨K '' (closure (HS.piece 2 (hypPiece true)) ∩ F), ((hcl.inter_right hF).image_of_continuousOn
      (hKc.mono inter_subset_left)).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨h1, σ, hσ, rfl⟩
      rw [mem_preimage, hJK σ hσ] at h1
      exact ⟨⟨σ, ⟨hσ, h1⟩, rfl⟩, ⟨σ, hσ, rfl⟩⟩
    · rintro ⟨⟨σ, ⟨hσ, h1⟩, rfl⟩, h2⟩
      exact ⟨by rw [mem_preimage, hJK σ hσ]; exact h1, h2⟩
  have hℓ : ∀ᶠ z' : Z in 𝓝 z, (z' : M) ∈ φ.source ∧ J (φ z') ∈ HS.piece 2 .bdPlus ∧ K (J (φ z')) = φ z' := by
    filter_upwards [continuous_subtype_val.continuousAt.eventually hph] with z' h1
    obtain ⟨h2, σ, h3, h4⟩ := h1 (hZ z'.2)
    rw [← h4, hJK σ (hbc h3)]
    exact ⟨h2, h3, rfl⟩
  have hJz : J (φ z) = C.pt := by
    rw [BiSusp.eq_north_of_ht h0, ← disc_pt (Δ := Δ) (z₀ := z₀) (z₁ := z₁)]; exact hJK _ (hbc hp)
  have hℓc : ∀ᶠ z' : Z in 𝓝 z, ContinuousAt (fun z' : Z => J (φ z')) z' := by
    filter_upwards [eventually_eventually_nhds.2 hℓ] with z' h1
    have h2 := h1.self_of_nhds
    refine (hJc _ ⟨_, hbc h2.2.1, h2.2.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(φ.continuousAt h2.1).comp continuous_subtype_val.continuousAt, ?_⟩)
    filter_upwards [h1] with z'' h3
    exact ⟨_, hbc h3.2.1, h3.2.2⟩
  refine ⟨fun z' => J (φ z'), N, fun σ => φ.symm (K σ), ⟨hNo, by show J (φ z) ∈ N; rw [hJz]; exact hpN, hkc, hki, hks, hkm, ?_⟩, ?_⟩
  · filter_upwards [hℓ, hℓc] with z' h1 h2
    exact ⟨h2, h1.2.1, by rw [h1.2.2, φ.left_inv h1.1]⟩
  obtain ⟨x₀, c, γm, γp, hx₀, hc, hm0, hp0, hone, hsign, hside⟩ := hd.exists_compare hp
  obtain ⟨V, hV, dev, hdev, hdevx, hform⟩ := exists_sideDev_formula hx hφ h0 hsd hp (hd.neg c hc)
  refine ⟨V, hV, dev, hdev, x₀, γm, γp, by rw [hx₀]; exact hJz.symm, hm0, hp0, fun h => absurd hC.mem_sing h,
    fun b hb y => hsign b (hb L inferInstance C hC hp.1) y, ?_, ?_⟩
  · rintro ⟨L', _, C', hC', b, c', ht⟩ he
    have h1 : C.HasType (.lightlike b c' 2) := by
      rw [GammaLinkCircle.hasType_iff, ← hC.linkType_eq hC', ← GammaLinkCircle.hasType_iff]; exact ht
    refine hol_ne_one Δ h1 ?_
    rcases hone with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h3, ← he, h2]
    · rw [← h2, he, h3]
  · have hlt := hd.lt
    filter_upwards [hℓ] with z' ⟨h1, h2, h3⟩ y hy
    have h2' : J (φ z') = bdPt true y := hy.symm
    by_cases hσ : J (φ z') = C.pt
    · have h4 : (z' : M) = z := φ.injOn h1 hx (by rw [← h3, hσ, hK, disc_pt, BiSusp.eq_north_of_ht h0])
      have h5 : ∀ γ : GTilde, γ x₀ = x₀ → lor γ • C.pt = C.pt := fun γ hγ => by rw [← hx₀, ← bdPt_apply, hγ]
      have h6 : dev z' = C.pt := by rw [h4, hdevx]
      exact ⟨fun _ _ => by rw [h6, hσ, h5 γm hm0], fun _ _ => by rw [h6, hσ, h5 γp hp0]⟩
    · obtain ⟨s, hs, t, ht0, htπ, h4, h5⟩ := hd.exists_eq hp (hbc h2) hσ
      have h6 : φ z' = conePt Δ s t := h3.symm.trans h5
      have hyx : y ≠ x₀ := fun h => hσ (by rw [h2', h, hx₀])
      have hl : s < c → dev z' = (Δ.hol : Causal.Flat.lorentz 2) • J (φ z') := fun h => by
        have h7 := hform z' (s + 1) t ⟨by linarith [hs.1, hc.2], by linarith⟩ ⟨ht0, htπ⟩ (by
          rw [h6, conePt, conePt, Δ.periodic.add_one])
        rw [h7, ← h4, smul_arcPt C.pt _ (Δ.tpMk_vlift_ne s), Δ.vlift_add_one]
      have hr : c < s → dev z' = J (φ z') := fun h => by
        rw [hform z' s t ⟨h, by linarith [hs.2, hc.1]⟩ ⟨ht0, htπ⟩ h6, h4]
      have h8 := hside s hs t ht0 htπ y (by rw [h4, h2'])
      refine ⟨fun h9 h10 => ?_, fun h9 h10 => ?_⟩
      · rcases h8.1 h9 (lt_of_le_of_ne h10 hyx) with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h']; exact hl h
        · rw [h', one_smul]; exact hr h
      · rcases h8.2 (lt_of_le_of_ne h9 hyx.symm) h10 with ⟨h, h'⟩ | ⟨h, h'⟩
        · rw [h']; exact hl h
        · rw [h', one_smul]; exact hr h

end Labels

/-! ## 8. One development for the whole circle -/

section Glue

/-- **Gluing labels on a circle.** `lab z` is a label of the points near `z` in `∂ℍ²₊`; near `z` it differs from `lab z'` by one element of `SO₀(1,2)`.
Then along every periodic covering there is one development in `ℝP̃¹`. -/
theorem exists_development {Z : Type*} [TopologicalSpace Z] (hZ : IsCircle Z) {lab : Z → Z → HS 2}
    (h1 : ∀ z, ∀ᶠ z' in 𝓝 z, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z'' in 𝓝 z', lab z z'' = G • lab z' z'')
    (h2 : ∀ z, ∀ᶠ z' in 𝓝 z, ContinuousAt (lab z) z' ∧ lab z z' ∈ HS.piece 2 .bdPlus) (h3 : ∀ z, ∃ N ∈ 𝓝 z, InjOn (lab z) N)
    {E : ℝ → Z} (hE : IsPeriodicCover E) :
    ∃ D : ℝ → ℝ, Continuous D ∧ ∀ a, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ s in 𝓝 a, bdPt true (D s) = G • lab (E a) (E s) := by
  classical
  set at' : Set (OpenPartialHomeomorph Z RP1) := {c | ∀ z ∈ c.source, ∃ G : Causal.Flat.lorentz 2,
    ∀ᶠ z' in 𝓝 z, (rp1ToBdPlus (c z') : HS 2) = G • lab z z'} with hat
  have hex : ∀ z, ∃ c ∈ at', z ∈ c.source := by
    intro z
    obtain ⟨N, hN, hNi⟩ := h3 z
    set I : Set Z := interior ({z' | ContinuousAt (lab z) z' ∧ lab z z' ∈ HS.piece 2 .bdPlus} ∩
      ({z' | ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z'' in 𝓝 z', lab z z'' = G • lab z' z''} ∩ N)) with hI
    have hzI : z ∈ I := mem_interior_iff_mem_nhds.2 (inter_mem (h2 z) (inter_mem (h1 z) hN))
    have hIs : ∀ z' ∈ I, _ := fun z' hz' => interior_subset hz'
    set F : Z → HS.piece 2 .bdPlus := fun z' => if hb : lab z z' ∈ HS.piece 2 .bdPlus then ⟨lab z z', hb⟩ else
      ⟨lab z z, (hIs z hzI).1.2⟩ with hF
    have hFv : ∀ z' ∈ I, (F z' : HS 2) = lab z z' := fun z' hz' => by
      simp only [hF]; rw [dif_pos (hIs z' hz').1.2]
    have hFc : ContinuousOn F I := by
      refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
      exact ContinuousOn.congr (f := lab z) (fun z' hz' => (hIs z' hz').1.1.continuousWithinAt) fun z' hz' => hFv z' hz'
    have hFi : InjOn F I := fun z₁ h1 z₂ h2 he => hNi (hIs z₁ h1).2.2 (hIs z₂ h2).2.2 (by rw [← hFv z₁ h1, ← hFv z₂ h2, he])
    obtain ⟨φ⟩ := id hZ
    obtain ⟨f, hzf, hfI, hfF⟩ := RegionAnnulus.exists_localHomeo_of_injOn isOpen_interior hFc hFi hzI
      (.of_homeomorph (φ.trans rp1ToBdPlus) (RegionAnnulus.locallyRealAt_bdPlus _)) (RegionAnnulus.locallyRealAt_bdPlus _)
    refine ⟨f.trans rp1ToBdPlus.symm.toOpenPartialHomeomorph, fun z' hz' => ?_, by simpa using hzf⟩
    replace hz' : z' ∈ f.source := by simpa using hz'
    obtain ⟨G, hG⟩ := (hIs z' (hfI hz')).2.1
    refine ⟨G, ?_⟩
    filter_upwards [f.open_source.mem_nhds hz', hG] with z'' hz'' h4
    show (rp1ToBdPlus (rp1ToBdPlus.symm (f z'')) : HS 2) = _
    rw [Homeomorph.apply_symm_apply, hfF _ hz'', hFv _ (hfI hz''), h4]
  letI cs : ChartedSpace RP1 Z :=
    { atlas := at'
      chartAt := fun z => (hex z).choose
      mem_chart_source := fun z => (hex z).choose_spec.2
      chart_mem_atlas := fun z => (hex z).choose_spec.1 }
  haveI : HasGroupoid Z (gxGroupoid PSL(2, ℝ) RP1) := by
    refine ⟨fun {c c'} hc hc' => symm_trans_mem_gxGroupoid fun z hz => ?_⟩
    obtain ⟨G, hG⟩ := hc z hz.1
    obtain ⟨G', hG'⟩ := hc' z hz.2
    refine ⟨pslEquivLorentz.symm (G' * G⁻¹), ?_⟩
    filter_upwards [hG, hG'] with z' h4 h5
    have h6 : (rp1ToBdPlus (c' z') : HS 2) = (G' * G⁻¹) • (rp1ToBdPlus (c z') : HS 2) := by
      rw [h4, h5, mul_smul, inv_smul_smul]
    rw [smul_rp1ToBdPlus] at h6
    exact rp1ToBdPlus.injective (Subtype.ext h6)
  obtain ⟨E₀, D₀, hE₀, hD₀c, hD₀⟩ := AnnulusFullTurn.exists_isDevPair hZ
  obtain ⟨e₀, he₀⟩ := hE₀.surjective (E 0)
  obtain ⟨ψ, ⟨-, hψ0⟩, -⟩ := hE₀.isCoveringMap.existsUnique_continuousMap_lifts ⟨E, hE.isCoveringMap.continuous⟩ 0 e₀ he₀
  have hψ : ∀ s, E₀ (ψ s) = E s := fun s => congrFun hψ0 s
  refine ⟨D₀ ∘ ψ, hD₀c.comp ψ.continuous, fun a => ?_⟩
  obtain ⟨g, hg⟩ := hD₀ (ψ a)
  obtain ⟨G, hG⟩ := (chart_mem_atlas RP1 (E a) : chartAt RP1 (E a) ∈ at') (E a) (mem_chart_source RP1 (E a))
  refine ⟨pslEquivLorentz g * G, ?_⟩
  filter_upwards [ψ.continuous.continuousAt.eventually hg, hE.isCoveringMap.continuous.continuousAt.eventually hG] with s h4 h5
  rw [hψ, hψ] at h4
  show (rp1ToBdPlus (RP1.proj (D₀ (ψ s))) : HS 2) = _
  rw [show RP1.proj (D₀ (ψ s)) = g • chartAt RP1 (E a) (E s) from h4, mul_smul, ← h5, smul_rp1ToBdPlus, MulEquiv.symm_apply_apply]

end Glue

/-! ## 9. The hyperbolic-side pair, and the comparison at every photon -/

section Global

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H T Z : Set M}

theorem IsLabel.eventually {z : Z} {ℓ : Z → HS 2} {N : Set (HS 2)} {k : HS 2 → M} (h : IsLabel A H z ℓ N k) :
    ∀ᶠ z' in 𝓝 z, IsLabel A H z' ℓ N k := by
  filter_upwards [h.near.self_of_nhds.1.preimage_mem_nhds (h.isOpen.mem_nhds h.mem), eventually_eventually_nhds.2 h.near] with z' h1 h2
  exact ⟨h.isOpen, h1, h.cont, h.inj, h.hs, h.maps, h2⟩

/-- At a regular photon a label is a chart, up to `SO₀(1,2)`. -/
theorem IsLabel.exists_chart_eq {z : Z} {ℓ : Z → HS 2} {N : Set (HS 2)} {k : HS 2 → M} (h : IsLabel A H z ℓ N k)
    {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hze : (z : M) ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z' : Z in 𝓝 z, e z' = G • ℓ z' := by
  obtain ⟨hc, hb, hk⟩ := h.near.self_of_nhds
  obtain ⟨x, hx⟩ := exists_bdPt (b := true) hb
  have hS : IsSideMap A H true (fun _ => (z : M)) (fun _ => x) 0 N k :=
    ⟨h.isOpen, by show bdPt true x ∈ N; rw [hx]; exact h.mem, h.cont, h.inj, h.hs, h.maps, Eventually.of_forall fun _ => by
      show k (bdPt true x) = z; rw [hx]; exact hk⟩
  obtain ⟨W, hWo, hxW, -, -, G, hG⟩ := hS.exists_chart_eq he hze univ_mem
  rw [hx] at hxW
  refine ⟨G, ?_⟩
  filter_upwards [hc.preimage_mem_nhds (hWo.mem_nhds hxW), h.near] with z' h1 ⟨_, h2, h3⟩
  have := (hG (ℓ z') ⟨h1, by rw [closure_hyp]; exact Or.inr h2⟩).2
  rwa [h3] at this

/-- **The comparison at `a`** of a development `D` from the hyperbolic side and a development `D_S` from the de Sitter side: on the two sides of `D a`,
`D_S = Λ₋ ∘ D` and `D_S = Λ₊ ∘ D`, `Λ₋`, `Λ₊ ∈ G̃` equal at `D a`; they are equal at a regular photon, different at a light-like point of non-trivial
holonomy, and ordered by the sign of the point. -/
def PointCompare (A : SingularHSStructure M) (E : ℝ → M) (D DS : ℝ → ℝ) (a : ℝ) : Prop :=
  ∃ Λm Λp : GTilde, Λm (D a) = Λp (D a) ∧ (E a ∉ A.sing → Λm = Λp) ∧ (∀ b, SignAt b A (E a) → ∀ y, Le b (Λp y) (Λm y)) ∧
    (Twisted A (E a) → Λm ≠ Λp) ∧ ∀ᶠ s in 𝓝 a, (D s ≤ D a → DS s = Λm (D s)) ∧ (D a ≤ D s → DS s = Λp (D s))

theorem PointCompare.comp {E : ℝ → M} {D DS : ℝ → ℝ} {a : ℝ} (h : PointCompare A E D DS a) (γ : GTilde) :
    PointCompare A E (fun s => γ (D s)) DS a := by
  obtain ⟨Λm, Λp, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Λm * γ⁻¹, Λp * γ⁻¹, ?_, fun h => by rw [h2 h], fun b hb y => h3 b hb _, fun h he => h4 h (mul_right_cancel he), ?_⟩
  · simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply, h1]
  · filter_upwards [h5] with s hs
    simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply, (GTilde.strictMono γ).le_iff_le]
    exact hs

/-- Two continuous developments that are over one another on a set near `a` agree there, if they agree at `a`. -/
theorem eventually_eq_of_bdPt {F G : ℝ → ℝ} (hF : Continuous F) (hG : Continuous G) {a : ℝ} (h : F a = G a) :
    ∀ᶠ s in 𝓝 a, bdPt true (F s) = bdPt true (G s) → F s = G s := by
  have hc : Continuous fun s => |F s - G s| := (hF.sub hG).abs
  filter_upwards [hc.continuousAt.eventually (gt_mem_nhds (show |F a - G a| < 1 by rw [h, sub_self, abs_zero]; exact one_pos))] with s hs he
  obtain ⟨n, hn⟩ := bdPt_eq_iff.1 he
  rw [hn] at hs
  rw [AnnulusFullTurn.int_eq_zero_of_abs hs, Int.cast_zero, sub_eq_zero] at hn
  exact hn

/-- The readings at every photon of `Z`, from the two sides. -/
def LocalSides (A : SingularHSStructure M) (H Z : Set M) : Prop :=
  ∀ z : Z, ∃ ℓ N k, IsLabel A H z ℓ N k ∧ ∃ V ∈ 𝓝 (z : M), ∃ dev, IsSideDev A V dev ∧ Compared A z ℓ dev

/-- **The hyperbolic-side pair exists, light-like points allowed, and it is compared with the de Sitter side at every photon**: along every periodic
covering `E` of `Z` there is `D` such that `(E, D)` is a hyperbolic-side pair, and `D` is compared with every `D_S` that reads the ends of the leaves of `T`. -/
theorem exists_pair_of_local (hA : IsSingularHSSurface M A) (hZ : IsCircle Z) (hS : DeSitterSide.Side A T Z) (hloc : LocalSides A H Z)
    {E : ℝ → Z} (hE : IsPeriodicCover E) :
    ∃ D, IsHypSidePair A Z H true (fun s => (E s : M)) D ∧
      ∀ DS, Continuous DS → DeSitterSide.ReadsEnds A T E DS 1 → ∀ a, PointCompare A (fun s => (E s : M)) D DS a := by
  haveI := hA.1.t2Space
  choose lab N k hlab V hV dev hdev hcomp using hloc
  have hreg : ∀ z : Z, ∀ᶠ z' : Z in 𝓝 z, z' = z ∨ (z' : M) ∉ A.sing := fun z => by
    by_cases hs : (z : M) ∈ A.sing
    · haveI := hA.2.1
      obtain ⟨W, hW, hWs⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨z, hs⟩} : Set A.sing)).mem_nhds rfl)
      filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hW] with z' h1
      by_cases h2 : (z' : M) ∈ A.sing
      · have h3 : (⟨z', h2⟩ : A.sing) ∈ ({⟨z, hs⟩} : Set A.sing) := hWs h1
        exact Or.inl (Subtype.ext (congrArg (fun w : A.sing => (w : M)) (mem_singleton_iff.1 h3)))
      · exact Or.inr h2
    · filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (A.isOpen_compl_sing.mem_nhds hs)] with z' h1
      exact Or.inr h1
  have h1 : ∀ z, ∀ᶠ z' in 𝓝 z, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z'' in 𝓝 z', lab z z'' = G • lab z' z'' := fun z => by
    filter_upwards [hreg z, (hlab z).eventually] with z' h2 h3
    rcases h2 with rfl | h2
    · exact ⟨1, Eventually.of_forall fun _ => (one_smul _ _).symm⟩
    · obtain ⟨e, he, hze⟩ := A.exists_chart h2
      obtain ⟨G, hG⟩ := h3.exists_chart_eq he hze
      obtain ⟨G', hG'⟩ := (hlab z').exists_chart_eq he hze
      refine ⟨G⁻¹ * G', ?_⟩
      filter_upwards [hG, hG'] with z'' h4 h5
      rw [mul_smul, ← h5, h4, inv_smul_smul]
  have h2 : ∀ z, ∀ᶠ z' in 𝓝 z, ContinuousAt (lab z) z' ∧ lab z z' ∈ HS.piece 2 .bdPlus := fun z =>
    (hlab z).near.mono fun z' h => ⟨h.1, h.2.1⟩
  have h3 : ∀ z, ∃ N ∈ 𝓝 z, InjOn (lab z) N := fun z => ⟨_, (hlab z).near, fun z₁ h4 z₂ h5 he =>
    Subtype.ext (by rw [← (mem_setOf.1 h4).2.2, ← (mem_setOf.1 h5).2.2, he])⟩
  obtain ⟨D, hDc, hD⟩ := exists_development hZ h1 h2 h3 hE
  have hEc : Continuous E := hE.isCoveringMap.continuous
  -- `D` normalised at `a`
  have hnorm : ∀ a, ∃ Γ : GTilde, ∀ᶠ s in 𝓝 a, bdPt true (Γ⁻¹ (D s)) = lab (E a) (E s) := fun a => by
    obtain ⟨G, hG⟩ := hD a
    obtain ⟨Γ, rfl⟩ := lor_surjective G
    refine ⟨Γ, ?_⟩
    filter_upwards [hG] with s hs
    rw [bdPt_apply, hs, lor_inv, inv_smul_smul]
  refine ⟨D, ⟨continuous_subtype_val.comp hEc, ?_, fun s t => ⟨fun h => ?_, ?_⟩, hDc, fun a => ?_⟩, fun DS hDSc hR a => ?_⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩; exact (E s).2
    · intro hx
      obtain ⟨s, hs⟩ := hE.surjective ⟨x, hx⟩
      exact ⟨s, congrArg Subtype.val hs⟩
  · obtain ⟨n, hn⟩ := hE.fiber s t (Subtype.ext h)
    exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    show (E s : M) = E t
    rw [show s = t + n by linarith, hE.add_int]
  · obtain ⟨Γ, hΓ⟩ := hnorm a
    have hk := hlab (E a)
    have h4 : IsSideMap A H true (fun s => (E s : M)) (fun s => Γ⁻¹ (D s)) a (N (E a)) (k (E a)) := by
      refine ⟨hk.isOpen, ?_, hk.cont, hk.inj, hk.hs, hk.maps, ?_⟩
      · show bdPt true (Γ⁻¹ (D a)) ∈ _
        rw [hΓ.self_of_nhds]; exact hk.mem
      · filter_upwards [hΓ, hEc.continuousAt.eventually hk.near] with s h5 h6
        show k (E a) (bdPt true (Γ⁻¹ (D s))) = _
        rw [h5]; exact h6.2.2
    exact ⟨_, _, isSideMap_smul h4 Γ (Eventually.of_forall fun s => (GTilde.apply_inv_apply Γ (D s)).symm)⟩
  · obtain ⟨Γ, hΓ⟩ := hnorm a
    obtain ⟨x₀, γm, γp, hx₀, hm0, hp0, hr, hsign, htw, hev⟩ := hcomp (E a)
    obtain ⟨GS, hGS⟩ := (hS.reads_iff (one_pow 2) hEc (hS.labels_dev (hV (E a)) (hdev (E a)) (one_pow 2))).1 (hR a)
    -- `D`, moved so that its value at `a` is `x₀`
    obtain ⟨Γ', hΓ', hΓ0⟩ : ∃ Γ' : GTilde, (∀ᶠ s in 𝓝 a, bdPt true (Γ' (D s)) = lab (E a) (E s)) ∧ Γ' (D a) = x₀ := by
      obtain ⟨n, hn⟩ := bdPt_eq_iff.1 (hx₀.trans hΓ.self_of_nhds.symm)
      refine ⟨GTilde.delta ^ n * Γ⁻¹, ?_, ?_⟩
      · filter_upwards [hΓ] with s hs
        rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, bdPt_add_int, hs]
      · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; linarith
    have hev' := hEc.continuousAt.eventually hev
    have hat : dev (E a) (E a) = lab (E a) (E a) := by
      have := (hev.self_of_nhds x₀ hx₀).1 (by linarith) le_rfl
      rw [this, ← hx₀, ← bdPt_apply, hm0]
    obtain ⟨Λ, hΛ, hΛ0⟩ : ∃ Λ : GTilde, lor Λ = GS ∧ Λ x₀ = DS a := by
      obtain ⟨Λ₀, rfl⟩ := lor_surjective GS
      have h4 : bdPt true (DS a) = bdPt true (Λ₀ x₀) := by
        rw [bdPt_apply, hx₀, ← hat]; exact hGS.self_of_nhds
      obtain ⟨n, hn⟩ := bdPt_eq_iff.1 h4
      refine ⟨GTilde.delta ^ n * Λ₀, ?_, ?_⟩
      · rw [lor, map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul]; rfl
      · rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; linarith
    have hΓc : Continuous fun s => Γ' (D s) := (GTilde.continuous Γ').comp hDc
    have hgerm : ∀ γ : GTilde, γ x₀ = x₀ → ∀ᶠ s in 𝓝 a, dev (E a) (E s) = lor γ • lab (E a) (E s) → DS s = (Λ * γ * Γ') (D s) := by
      intro γ hγ
      have h5 := eventually_eq_of_bdPt hDSc (G := fun s => (Λ * γ * Γ') (D s)) ((GTilde.continuous (Λ * γ * Γ')).comp hDc) (a := a) (by
        simp only [GTilde.coe_mul_apply, hΓ0, hγ, hΛ0])
      filter_upwards [h5, hGS, hΓ'] with s h6 h7 h8 h9
      refine h6 ?_
      rw [show (Λ * γ * Γ') (D s) = Λ (γ (Γ' (D s))) from rfl, bdPt_apply, bdPt_apply, h8, hΛ, ← h9]
      exact h7
    refine ⟨Λ * γm * Γ', Λ * γp * Γ', ?_, fun h => by rw [(hr h).1, (hr h).2], fun b hb y => ?_, fun h he => htw h ?_, ?_⟩
    · simp only [GTilde.coe_mul_apply, hΓ0, hm0, hp0]
    · exact (hsign b hb (Γ' y)).map (GTilde.strictMono Λ).monotone
    · exact mul_left_cancel (mul_right_cancel he)
    · have hn1 : ∀ᶠ s in 𝓝 a, Γ' (D s) ∈ Ioo (x₀ - 1 / 2) (x₀ + 1 / 2) := by
        refine hΓc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds ?_ ?_) <;> rw [hΓ0] <;> linarith
      filter_upwards [hn1, hgerm γm hm0, hgerm γp hp0, hΓ', hev'] with s h5 h6 h7 h8 h9
      refine ⟨fun h => h6 ((h9 _ h8).1 h5.1 ?_), fun h => h7 ((h9 _ h8).2 ?_ h5.2)⟩
      · rw [← hΓ0]; exact (GTilde.strictMono Γ').monotone h
      · rw [← hΓ0]; exact (GTilde.strictMono Γ').monotone h

end Global

/-! ## 10. From one photon to the circle -/

section Real

variable {b : Bool} {D DS : ℝ → ℝ} {f fS : GTilde}

/-- `PointCompare`, for one sign and without the surface: near `a`, `D_S = Λ₋ ∘ D` where `D ≤ D a` and `D_S = Λ₊ ∘ D` where `D ≥ D a`, with `Λ₊ ≤ Λ₋`
(`b = true`) or `Λ₋ ≤ Λ₊` (`b = false`). -/
def Steps (b : Bool) (D DS : ℝ → ℝ) : Prop := ∀ a, ∃ Λm Λp : GTilde, (∀ y, Le b (Λp y) (Λm y)) ∧
  ∀ᶠ s in 𝓝 a, (D s ≤ D a → DS s = Λm (D s)) ∧ (D a ≤ D s → DS s = Λp (D s))

theorem Steps.reverse (h : Steps b D DS) : Steps b (fun s => D (-s)) fun s => DS (-s) := fun a => by
  obtain ⟨Λm, Λp, h1, h2⟩ := h (-a)
  exact ⟨Λm, Λp, h1, (continuous_neg.tendsto a).eventually h2⟩

/-- Two elements of `G̃` that agree along an arc of `D` are equal. -/
theorem eq_of_arc (hDc : Continuous D) (hD : StrictMono D) {Λ Λ' : GTilde} {u v : ℝ} (huv : u < v)
    (h : ∀ s ∈ Ioo u v, Λ (D s) = Λ' (D s)) : Λ = Λ' := by
  refine GTilde.eq_of_eqOn (U := Ioo (D u) (D v)) isOpen_Ioo (nonempty_Ioo.2 (hD huv)) fun y hy => ?_
  obtain ⟨s, -, rfl⟩ := intermediate_value_Icc huv.le hDc.continuousOn (Ioo_subset_Icc_self hy)
  exact h s ⟨hD.lt_iff_lt.1 hy.1, hD.lt_iff_lt.1 hy.2⟩

/-- **The element of `G̃` that takes `D` to `D_S` on the left of `s` moves in one sense with `s`.** -/
theorem Steps.exists_germs (h : Steps b D DS) (hDc : Continuous D) (hD : StrictMono D) :
    ∃ Λ : ℝ → GTilde, (∀ s, ∀ᶠ t in 𝓝[≤] s, DS t = Λ s (D t)) ∧ ∀ y s s', s ≤ s' → Le b (Λ s' y) (Λ s y) := by
  have hex : ∀ s, ∃ Λ : GTilde, ∀ᶠ t in 𝓝[≤] s, DS t = Λ (D t) := fun s => by
    obtain ⟨Λm, _, -, h2⟩ := h s
    refine ⟨Λm, ?_⟩
    filter_upwards [nhdsWithin_le_nhds h2, self_mem_nhdsWithin] with t h3 h4
    exact h3.1 (hD.monotone h4)
  choose Λ hΛ using hex
  refine ⟨Λ, hΛ, fun y => ?_⟩
  have huniq : ∀ {s : ℝ} {Λ' : GTilde}, (∃ u < s, ∀ t ∈ Ioo u s, DS t = Λ' (D t)) → Λ s = Λ' := by
    rintro s Λ' ⟨u, hu, h1⟩
    obtain ⟨v, hv, h2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset).1 (hΛ s)
    have hv' : v < s := hv
    refine eq_of_arc hDc hD (max_lt hu hv') fun t ht => ?_
    rw [← h1 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩]
    exact (h2 ⟨(le_max_right _ _).trans_lt ht.1, ht.2.le⟩ : DS t = _).symm
  have hloc : ∀ a, ∃ ε > 0, ∀ s₁ ∈ Ioo (a - ε) (a + ε), ∀ s₂ ∈ Ioo (a - ε) (a + ε), s₁ ≤ s₂ → Le b (Λ s₂ y) (Λ s₁ y) := by
    intro a
    obtain ⟨Λm, Λp, h1, h2⟩ := h a
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    have h3' : ∀ t ∈ Ioo (a - ε) (a + ε), (D t ≤ D a → DS t = Λm (D t)) ∧ (D a ≤ D t → DS t = Λp (D t)) := fun t ht =>
      h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    have hl : ∀ s ∈ Ioo (a - ε) (a + ε), s ≤ a → Λ s = Λm := fun s hs hsa => huniq ⟨a - ε, hs.1, fun t ht =>
      (h3' t ⟨ht.1, ht.2.trans hs.2⟩).1 (hD.monotone (ht.2.le.trans hsa))⟩
    have hr : ∀ s ∈ Ioo (a - ε) (a + ε), a < s → Λ s = Λp := fun s hs hsa => huniq ⟨a, hsa, fun t ht =>
      (h3' t ⟨by linarith [ht.1], ht.2.trans hs.2⟩).2 (hD.monotone ht.1.le)⟩
    refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
    rcases le_or_gt s₂ a with h4 | h4
    · rw [hl s₂ hs₂ h4, hl s₁ hs₁ (h12.trans h4)]; exact Le.refl b _
    · rw [hr s₂ hs₂ h4]
      rcases le_or_gt s₁ a with h5 | h5
      · rw [hl s₁ hs₁ h5]; exact h1 y
      · rw [hr s₁ hs₁ h5]; exact Le.refl b _
  cases b
  · exact fun s s' hss => monotone_of_local (f := fun s => Λ s y) hloc hss
  · refine fun s s' hss => ?_
    have := monotone_of_local (f := fun s => -Λ s y) (fun a => by
      obtain ⟨ε, hε, h1⟩ := hloc a
      exact ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 => neg_le_neg (h1 s₁ hs₁ s₂ hs₂ h12)⟩) hss
    exact neg_le_neg_iff.1 this

/-- **The two developments, and the two holonomies.** After a normalisation `Γ ∈ G̃`, for `b = true`: `D_S ≤ Γ ∘ D` on `[0, ∞[`, `D_S ≥ Γ ∘ D` on
`]−∞, 0]`, and `f_S ≤ Γ f Γ⁻¹`: the turn seen from the de Sitter side is the smaller one. All reversed for `b = false`. -/
theorem Steps.exists_normal (h : Steps b D DS) (hDc : Continuous D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s))
    (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    ∃ Γ : GTilde, (∀ᶠ s in 𝓝[≤] 0, DS s = Γ (D s)) ∧ (∀ s, 0 ≤ s → Le b (DS s) (Γ (D s))) ∧ (∀ s, s ≤ 0 → Le b (Γ (D s)) (DS s)) ∧
      ∀ y, Le b (fS y) (Γ (f (Γ⁻¹ y))) := by
  obtain ⟨Λ, hΛ, hmon⟩ := h.exists_germs hDc hD
  have hval : ∀ s, DS s = Λ s (D s) := fun s => (hΛ s).self_of_nhdsWithin (mem_Iic.2 le_rfl)
  refine ⟨Λ 0, hΛ 0, fun s hs => by rw [hval s]; exact hmon _ _ _ hs, fun s hs => by rw [hval s]; exact hmon _ _ _ hs, fun y => ?_⟩
  -- `f_S Λ(0) = Λ(1) f`
  have key : fS * Λ 0 = Λ 1 * f := by
    obtain ⟨u, hu, h1⟩ := (mem_nhdsLE_iff_exists_Ioc_subset).1 (hΛ 0)
    obtain ⟨v, hv, h2⟩ := (mem_nhdsLE_iff_exists_Ioc_subset).1 (hΛ 1)
    have hu' : u < 0 := hu
    have hv' : v < 1 := hv
    refine eq_of_arc hDc hD (u := max u (v - 1)) (v := 0) (max_lt hu' (by linarith)) fun s hs => ?_
    have h3 := (le_max_left _ _).trans_lt hs.1
    have h4 := (le_max_right _ _).trans_lt hs.1
    have h5 : DS s = Λ 0 (D s) := h1 ⟨h3, hs.2.le⟩
    have h6 : DS (s + 1) = Λ 1 (D (s + 1)) := h2 ⟨by linarith, by linarith [hs.2]⟩
    rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, ← h5, ← hfS, h6, hf]
  have h7 : fS y = Λ 1 (f ((Λ 0)⁻¹ y)) := by
    rw [← GTilde.coe_mul_apply, ← key, GTilde.coe_mul_apply, GTilde.apply_inv_apply]
  rw [h7]
  exact hmon _ _ _ zero_le_one

theorem Steps.strictMono (h : Steps b D DS) (hD : StrictMono D) (hinj : Function.Injective DS) : StrictMono DS := by
  refine (monotone_of_local fun a => ?_).strictMono_of_injective hinj
  obtain ⟨Λm, Λp, -, h2⟩ := h a
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  have h3' : ∀ t ∈ Ioo (a - ε) (a + ε), (D t ≤ D a → DS t = Λm (D t)) ∧ (D a ≤ D t → DS t = Λp (D t)) := fun t ht =>
    h3 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  have ha := h3' a ⟨by linarith, by linarith⟩
  refine ⟨ε, hε, fun s hs t ht hst => ?_⟩
  have hm := (GTilde.strictMono Λm).monotone
  have hp := (GTilde.strictMono Λp).monotone
  rcases le_total t a with h4 | h4
  · rw [(h3' s hs).1 (hD.monotone (hst.trans h4)), (h3' t ht).1 (hD.monotone h4)]
    exact hm (hD.monotone hst)
  · rcases le_total s a with h5 | h5
    · rw [(h3' s hs).1 (hD.monotone h5), (h3' t ht).2 (hD.monotone h4)]
      calc Λm (D s) ≤ Λm (D a) := hm (hD.monotone h5)
        _ = Λp (D a) := (ha.1 le_rfl).symm.trans (ha.2 le_rfl)
        _ ≤ Λp (D t) := hp (hD.monotone h4)
    · rw [(h3' s hs).2 (hD.monotone h5), (h3' t ht).2 (hD.monotone h4)]
      exact hp (hD.monotone hst)

/-- **« Onto » passes from the smaller turn to the larger one**: for `b = true` from `D_S` to `D`, for `b = false` from `D` to `D_S`; `D` increasing or
decreasing. -/
theorem Steps.surjective (h : Steps b D DS) (hDc : Continuous D) (hD : StrictMono D ∨ StrictAnti D) (hDSc : Continuous DS)
    (hinj : Function.Injective DS) (hf : ∀ s, D (s + 1) = f (D s)) (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    if b then Function.Surjective DS → Function.Surjective D else Function.Surjective D → Function.Surjective DS := by
  have key : ∀ {D DS : ℝ → ℝ} {f fS : GTilde}, Steps b D DS → Continuous D → StrictMono D → Continuous DS → Function.Injective DS →
      (∀ s, D (s + 1) = f (D s)) → (∀ s, DS (s + 1) = fS (DS s)) →
      if b then Function.Surjective DS → Function.Surjective D else Function.Surjective D → Function.Surjective DS := by
    intro D DS f fS h hDc hD hDSc hinj hf hfS
    obtain ⟨Γ, -, -, -, h1⟩ := h.exists_normal hDc hD hf hfS
    cases b
    · intro hs
      have h2 := ConeRecutCircle.lt_apply_of_surjective hD hf hs
      refine ConeRecutCircle.surjective_of_lt hDSc hfS fun y => lt_of_lt_of_le ?_ (h1 y)
      have := GTilde.strictMono Γ (h2 (Γ⁻¹ y))
      rwa [GTilde.apply_inv_apply] at this
    · intro hs
      have h2 := ConeRecutCircle.lt_apply_of_surjective (h.strictMono hD hinj) hfS hs
      refine ConeRecutCircle.surjective_of_lt hDc hf fun x => (GTilde.strictMono Γ).lt_iff_lt.1 ?_
      have h3 : fS (Γ x) ≤ Γ (f (Γ⁻¹ (Γ x))) := h1 (Γ x)
      rw [GTilde.inv_apply_apply] at h3
      exact (h2 (Γ x)).trans_le h3
  rcases hD with hD | hD
  · exact key h hDc hD hDSc hinj hf hfS
  · have := key h.reverse (hDc.comp continuous_neg) (fun s t h => hD (neg_lt_neg h)) (hDSc.comp continuous_neg)
      (hinj.comp neg_injective) (ConeRecutCircle.apply_neg_add_one hf) (ConeRecutCircle.apply_neg_add_one hfS)
    rwa [ConeRecutCircle.surjective_reverse_iff (D := D), ConeRecutCircle.surjective_reverse_iff (D := DS)] at this

end Real

/-! ## 11. The antipodal structure -/

section Neg

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {x : M}

theorem lightSign_of_neg {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b : Bool} (h : LightSign b C.neg) : LightSign b C := by
  intro θ hθ E D f hf k g hg hfg hk y
  obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
  have h1 := h _ (isOrientedTangent_tangentNeg C.pt hθ) _ _ _ hf.neg k (GTilde.mirror g⁻¹) hg' hf' hk (-g y)
  rw [GTilde.mirror_apply, neg_neg, GTilde.inv_apply_apply] at h1
  have := h1.map_anti (F := fun x => -x) fun _ _ h => neg_le_neg h
  simpa only [neg_neg] using this

theorem hasType_lightlike_neg {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {b c : Bool} (h : C.HasType (.lightlike b c 2)) :
    C.neg.HasType (.lightlike (!b) c 2) := by
  obtain ⟨θ, hθ, E, D, f, hf, hP⟩ := h
  have hr : ∀ {b : Bool}, HS.region C.pt = bdPiece b → HS.region C.neg.pt = bdPiece (!b) := fun {b} hr => by
    have h1 : C.pt ∈ HS.piece 2 (bdPiece b) := by rw [← hr]; exact HS.mem_piece_region C.pt
    refine HS.region_eq_of_mem ?_
    show -C.pt ∈ _
    cases b
    · exact neg_mem_bdPlus_iff'.2 h1
    · exact HS.neg_mem_bdMinus_iff.2 h1
  refine ⟨_, isOrientedTangent_tangentNeg C.pt hθ, _, _, _, hf.neg, ?_⟩
  cases c
  · obtain ⟨h1, h2, g, hg, hpar, hfg, hs⟩ := hP
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    exact ⟨hr h1, h2, _, hg', (GTilde.isParabolic_mirror_inv_iff g).2 hpar, hf', GTilde.mirror_inv_apply_le hs⟩
  · obtain ⟨h1, h2, g, hg, hpar, hfg, hs⟩ := hP
    obtain ⟨hf', hg'⟩ := GTilde.mirror_inv_degree hfg hg
    exact ⟨hr h1, h2, _, hg', (GTilde.isParabolic_mirror_inv_iff g).2 hpar, hf', GTilde.le_mirror_inv_apply hs⟩

theorem signAt_signed {b : Bool} (h : SignAt b A x) (b' : Bool) : SignAt b (signed A b') x := by
  cases b'
  · intro L _ C hC hp
    exact lightSign_of_neg (h L inferInstance C.neg (SingularHSStructure.IsApexLink.of_neg hC) (by rw [C.minkQ_neg_pt]; exact hp))
  · exact h

theorem twisted_signed (h : Twisted A x) (b' : Bool) : Twisted (signed A b') x := by
  cases b'
  · obtain ⟨L, _, C, hC, b, c, ht⟩ := h
    exact ⟨L, inferInstance, C.neg, hC.neg, !b, c, hasType_lightlike_neg ht⟩
  · exact h

theorem bdPt_false (y : ℝ) : bdPt false y = -bdPt true y := rfl

/-- **A pair for the antipodal structure is a pair for `A`**, with `σ ↦ k (−σ)`. -/
theorem isHypSidePair_of_signed {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} (h : IsHypSidePair (signed A b) Z H true E D) :
    IsHypSidePair A Z H b E D := by
  cases b
  swap
  · exact h
  refine ⟨h.contE, h.range, h.fiber, h.contD, fun a => ?_⟩
  obtain ⟨N, k, hk⟩ := h.side a
  have hn : Continuous fun σ : HS 2 => -σ := continuous_neg
  have hy : ∀ {σ : HS 2}, σ ∈ HS.piece 2 (hypPiece false) → -σ ∈ HS.piece 2 (hypPiece true) := fun h => neg_mem_hypPlus_iff'.2 h
  have hcl : ∀ {σ : HS 2}, σ ∈ closure (HS.piece 2 (hypPiece false)) → -σ ∈ closure (HS.piece 2 (hypPiece true)) := fun {σ} h => by
    rw [closure_hyp] at h ⊢
    exact h.imp hy fun h => neg_mem_bdPlus_iff'.2 h
  refine ⟨(fun σ => -σ) ⁻¹' N, fun σ => k (-σ), hk.isOpen.preimage hn, ?_, hk.cont.comp hn.continuousOn fun σ hσ => ⟨hσ.1, hcl hσ.2⟩,
    fun σ hσ τ hτ he => neg_injective (hk.inj ⟨hσ.1, hcl hσ.2⟩ ⟨hτ.1, hcl hτ.2⟩ he),
    ⟨hk.hs.1.comp hn.continuousOn fun σ hσ => ⟨hσ.1, hy hσ.2⟩, fun σ hσ => ⟨(hk.hs.2 _ ⟨hσ.1, hy hσ.2⟩).1, fun e he hσe => ?_⟩⟩,
    fun σ hσ => hk.maps ⟨hσ.1, hy hσ.2⟩, ?_⟩
  · show -bdPt false (D a) ∈ N
    rw [bdPt_false, neg_neg]; exact hk.mem
  · obtain ⟨G, hG⟩ := hk.hs.reading (hk.isOpen.inter (isOpen_hyp true)) ⟨hσ.1, hy hσ.2⟩ (SingularHSStructure.negChart_mem_neg he)
      (by rw [SingularHSStructure.negChart_source]; exact hσe)
    refine ⟨G, nhdsWithin_le_nhds ?_⟩
    filter_upwards [hn.continuousAt.eventually hG] with τ h1
    rw [SingularHSStructure.negChart_apply, hs_smul_neg] at h1
    exact neg_injective h1
  · filter_upwards [hk.eq] with s hs
    show k (-bdPt false (D s)) = _
    rw [bdPt_false, neg_neg]; exact hs

end Neg

/-! ## 12. The theorems -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool} {E : ℝ → Z} {D DS : ℝ → ℝ}

/-- **The hypotheses**: those of `GX.DeSitterSide.Hyps` on the de Sitter side `T` of the circle `Z`, and a hyperbolic region `H` of the sign `b` with
`Z ⊆ closure H`. -/
structure TwoSides (A : SingularHSStructure M) (T H Z : Set M) (b : Bool) : Prop where
  hyps : DeSitterSide.Hyps A T Z b
  mem : H ∈ A.hypRegions b
  adj : Z ⊆ closure H

theorem TwoSides.localSides (h : TwoSides A T H Z b) : LocalSides (signed A b) H Z := by
  have hA := h.hyps.surface
  haveI := hA.1.t2Space
  have hS := h.hyps.side
  obtain ⟨hZT, hZb⟩ := h.hyps.photon
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, -⟩ := h.hyps.adjacent
  obtain ⟨b', H', hs⟩ := ThierryAssembly.sides_of_meets hA h.hyps.degrees h.hyps.region h.hyps.component ⟨z₀, hz₀, hz₀T⟩
  obtain ⟨rfl, rfl⟩ := hs.hyp_unique b H h.mem ⟨z₀, hz₀, h.adj hz₀⟩
  obtain ⟨W, hWo, hZW, -, hWH⟩ := hs.collar
  have hT' : T ∈ (signed A b).dsRegions := by
    cases b
    · show T ∈ A.neg.dsRegions
      rw [SingularHSStructure.dsRegions_neg]; exact h.hyps.region
    · exact h.hyps.region
  have hWH' : W ∩ (signed A b).hypPart true ⊆ H := by
    refine Subset.trans (inter_subset_inter_right W ?_) hWH
    cases b
    · show A.neg.hypPart true ⊆ _
      rw [SingularHSStructure.hypPart_neg]; exact PhotonSides.hypPart_subset_hypAll _
    · exact PhotonSides.hypPart_subset_hypAll _
  have hsing : (signed A b).sing = A.sing := by cases b <;> rfl
  have hhd : ∀ x ∈ Z, ¬ (signed A b).HasHighDegreeAt x := fun x hx hh => by
    have h1 : A.HasHighDegreeAt x := by
      cases b
      · exact (SingularHSStructure.hasHighDegreeAt_neg_iff x).1 hh
      · exact hh
    obtain ⟨L, _, C, hC, -⟩ := id h1
    obtain ⟨y, hy, he⟩ := h.hyps.component
    rw [he] at hx
    exact h.hyps.degrees x hC.mem_sing (connectedComponentIn_subset _ _ hx).1 h1
  have hni : ∀ z ∈ Z, ¬ IsIsolatedPt (signed A b).photonPart z := fun z hz hi => by
    have hP : (signed A b).photonPart = A.photonPart := by
      cases b
      · exact RegionAnnulus.photonPart_neg
      · rfl
    rw [hP] at hi
    obtain ⟨x, hx, he⟩ := h.hyps.component
    rw [he] at hz
    exact (connectedComponentIn_subset _ _ hz).2 ⟨(connectedComponentIn_subset _ _ hz).1, hi⟩
  intro z
  rcases LeafEndsNoTachyon.photon_types hT' (hZT z.2) (hS.photon z.2) with h1 | ⟨L, _, C, hC, hp, h1 | ⟨k, -, -, hk, hk2, -⟩⟩
  · exact exists_label_regular (((signed A b).mem_regPiece_iff.1 h1).1) hS.photon hWo (hZW z.2) hWH'
  · exact absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h1) (hni z z.2)
  · refine exists_label_apex hS.photon hC hp (by rw [hk, hk2 (hhd z z.2)]) ?_ (hWo.mem_nhds (hZW z.2)) hWH'
    haveI := hA.2.1
    rw [hsing]
    obtain ⟨W', hW', h⟩ := (mem_nhds_subtype _ _ _).1
      ((isOpen_discrete ({⟨(z : M), hsing ▸ hC.mem_sing⟩} : Set A.sing)).mem_nhds rfl)
    exact ⟨W', hW', fun y hy => congrArg Subtype.val (h (show (⟨y, hy.2⟩ : A.sing) ∈ _ from hy.1))⟩

theorem isSingularHSSurface_signed (hA : IsSingularHSSurface M A) (b : Bool) : IsSingularHSSurface M (signed A b) := by
  cases b
  · exact hA.neg
  · exact hA

/-- **The hyperbolic-side pair exists, light-like points allowed**, along every periodic covering of `Z`. -/
theorem TwoSides.exists_isHypSidePair (h : TwoSides A T H Z b) (hE : IsPeriodicCover E) :
    ∃ D, IsHypSidePair A Z H b (fun s => (E s : M)) D := by
  haveI := h.hyps.surface.1.t2Space
  obtain ⟨D, hD, -⟩ := exists_pair_of_local (isSingularHSSurface_signed h.hyps.surface b) h.hyps.circle h.hyps.side h.localSides hE
  exact ⟨D, isHypSidePair_of_signed hD⟩

/-- **The comparison at every photon of `Z`**, for all pairs `(E, D)` from the hyperbolic side and `(E, D_S)` from the de Sitter side. -/
theorem TwoSides.pointCompare (h : TwoSides A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D)
    (a : ℝ) : PointCompare A (fun s => (E s : M)) D DS a := by
  haveI := h.hyps.surface.1.t2Space
  obtain ⟨D₀, hD₀, hc⟩ := exists_pair_of_local (isSingularHSSurface_signed h.hyps.surface b) h.hyps.circle h.hyps.side h.localSides hP.cover
  obtain ⟨γ, hγ⟩ := ConeRecutCircle.exists_eq_comp h.hyps.surface (isHypSidePair_of_signed hD₀) hH
  obtain ⟨Λm, Λp, h1, h2, h3, h4, h5⟩ := (hc DS hP.cont (hP.reads 1 (one_pow 2)) a).comp γ
  have e : (fun s => γ (D₀ s)) = D := (funext hγ).symm
  have hsing : (signed A b).sing = A.sing := by cases b <;> rfl
  simp only [← hγ] at h1 h5
  exact ⟨Λm, Λp, h1, fun h => h2 (by rw [hsing]; exact h), fun b' hb => h3 b' (signAt_signed hb b), fun h => h4 (twisted_signed h b), h5⟩

/-- A de Sitter-side pair exists along every periodic covering. -/
theorem exists_isSidePair_along (h : DeSitterSide.Hyps A T Z b) (hE : IsPeriodicCover E) : ∃ DS, IsSidePair A T Z b E DS := by
  letI := DeSitterSide.sideChartedSpace h
  haveI := DeSitterSide.side_hasGroupoid h
  obtain ⟨E₀, D₀, h₀⟩ := DeSitterSide.exists_isSidePair h
  obtain ⟨hE₀, hD₀c, hD₀⟩ := (DeSitterSide.isSidePair_iff_isDevPair h).1 h₀
  obtain ⟨e₀, he₀⟩ := hE₀.surjective (E 0)
  obtain ⟨ψ, ⟨-, hψ0⟩, -⟩ := hE₀.isCoveringMap.existsUnique_continuousMap_lifts ⟨E, hE.isCoveringMap.continuous⟩ 0 e₀ he₀
  have hψ : E₀ ∘ ψ = E := hψ0
  refine ⟨D₀ ∘ ψ, (DeSitterSide.isSidePair_iff_isDevPair h).2 ⟨hE, hD₀c.comp ψ.continuous, ?_⟩⟩
  have := hD₀.comp_continuous ψ.continuous
  rwa [hψ] at this

/-- **The lifted holonomy from the de Sitter side**: `D_S (s + 1) = f_S (D_S s)` for one and only one `f_S ∈ G̃`. -/
theorem existsUnique_holonomy_side (h : DeSitterSide.Hyps A T Z b) (hP : IsSidePair A T Z b E DS) :
    ∃! f : GTilde, ∀ s, DS (s + 1) = f (DS s) := by
  letI := DeSitterSide.sideChartedSpace h
  haveI := DeSitterSide.side_hasGroupoid h
  have hopen := (hP.isLocalHomeomorph h).isOpenMap
  obtain ⟨hE, hDc, hD⟩ := (DeSitterSide.isSidePair_iff_isDevPair h).1 hP
  have hshift : Continuous fun s : ℝ => s + 1 := by fun_prop
  have h1 := hD.comp_continuous hshift
  have h2 : E ∘ (fun s => s + 1) = E := funext fun s => hE.add_one s
  rw [h2] at h1
  obtain ⟨g, hg⟩ := hD.exists_eq_smul hE.isCoveringMap.isLocalHomeomorph h1
  obtain ⟨f₀, rfl⟩ := GTilde.toPSL_surjective g
  have hg' : ∀ s, RP1.proj (DS (s + 1)) = RP1.proj (f₀ (DS s)) := fun s => by rw [GTilde.proj_apply]; exact hg s
  obtain ⟨n, hn⟩ := RP1.proj_eq_proj_iff.1 (hg' 0)
  have heq : ∀ s, DS (s + 1) = f₀ (DS s) + n := fun s => congrFun
    (RP1.isCoveringMap_proj.eq_of_comp_eq (g₁ := fun s => DS (s + 1)) (g₂ := fun s => f₀ (DS s) + n) (hDc.comp hshift)
      (((GTilde.continuous f₀).comp hDc).add continuous_const)
      (funext fun s => by simp only [Function.comp_apply, RP1.proj_add_int]; exact hg' s) 0 hn) s
  have hf : ∀ s, DS (s + 1) = (GTilde.delta ^ n * f₀) (DS s) := fun s => by
    rw [heq, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
  refine ⟨_, hf, fun f' hf' => GTilde.eq_of_eqOn (hopen univ isOpen_univ) ⟨_, mem_image_of_mem DS (mem_univ 0)⟩ ?_⟩
  rintro _ ⟨s, -, rfl⟩
  rw [← hf' s, ← hf s]

theorem TwoSides.steps (h : TwoSides A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D)
    {b' : Bool} (hs : ∀ z ∈ Z, z ∈ A.sing → SignAt b' A z) : Steps b' D DS := fun a => by
  obtain ⟨Λm, Λp, -, -, h3, -, h5⟩ := h.pointCompare hP hH a
  refine ⟨Λm, Λp, h3 b' ?_, h5⟩
  by_cases hsg : (E a : M) ∈ A.sing
  · exact hs _ (E a).2 hsg
  · exact fun L _ C hC _ => absurd hC.mem_sing hsg

/-- A photon that is positive in the convention of record has the sign `true`. -/
theorem signAt_true {x : M} (h : A.IsPositiveGlueAt x) : SignAt true A x := fun L _ C hC hp => by
  obtain ⟨L₁, _, C₁, h₁, hC₁⟩ := h
  exact lightSign_true hp (h₁.isPositiveGlue hC hC₁)

/-- A photon that is positive in the literal reading of l.919–920 on the library's holonomy has the sign `false`. -/
theorem signAt_false {x : M} (h : A.IsPositiveAt x) : SignAt false A x := fun L _ C hC hp => by
  obtain ⟨L₁, _, C₁, h₁, hC₁⟩ := h
  exact lightSign_false hp (h₁.isPositive hC hC₁)

/-- **The two holonomies of the circle, compared.** `D` increasing, `D (s + 1) = f (D s)`, `D_S (s + 1) = f_S (D_S s)`. If every singular point of `Z` is
positive in the convention of record, then for one `Γ ∈ G̃`, `D_S = Γ ∘ D` just before `0`, `D_S ≤ Γ ∘ D` after `0`, `D_S ≥ Γ ∘ D` before, and
`f_S ≤ Γ f Γ⁻¹` on `ℝP̃¹`. -/
theorem TwoSides.holonomy_le (h : TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (hD : StrictMono D) {f fS : GTilde} (hf : ∀ s, D (s + 1) = f (D s))
    (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    ∃ Γ : GTilde, (∀ᶠ s in 𝓝[≤] 0, DS s = Γ (D s)) ∧ (∀ s, 0 ≤ s → DS s ≤ Γ (D s)) ∧ (∀ s, s ≤ 0 → Γ (D s) ≤ DS s) ∧
      ∀ y, fS y ≤ (Γ * f * Γ⁻¹) y :=
  (h.steps hP hH fun z hz hz' => signAt_true (hs z hz hz')).exists_normal hH.contD hD hf hfS

/-- **The other sign**: if every singular point of `Z` is positive in the literal reading (`GX.SingularHSStructure.IsPositiveAt`), all the inequalities are
reversed. -/
theorem TwoSides.holonomy_ge (h : TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveAt z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) (hD : StrictMono D) {f fS : GTilde} (hf : ∀ s, D (s + 1) = f (D s))
    (hfS : ∀ s, DS (s + 1) = fS (DS s)) :
    ∃ Γ : GTilde, (∀ᶠ s in 𝓝[≤] 0, DS s = Γ (D s)) ∧ (∀ s, 0 ≤ s → Γ (D s) ≤ DS s) ∧ (∀ s, s ≤ 0 → DS s ≤ Γ (D s)) ∧
      ∀ y, (Γ * f * Γ⁻¹) y ≤ fS y :=
  (h.steps hP hH fun z hz hz' => signAt_false (hs z hz hz')).exists_normal hH.contD hD hf hfS

theorem TwoSides.surjective_aux (h : TwoSides A T H Z b) {b' : Bool} (hs : ∀ z ∈ Z, z ∈ A.sing → SignAt b' A z) (hP : IsSidePair A T Z b E DS)
    (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D) :
    if b' then Function.Surjective DS → Function.Surjective D else Function.Surjective D → Function.Surjective DS := by
  obtain ⟨f, hf, -⟩ := ConeRecutCircle.existsUnique_holonomy h.hyps.surface hH
  obtain ⟨fS, hfS, -⟩ := existsUnique_holonomy_side h.hyps hP
  exact (h.steps hP hH hs).surjective hH.contD (ConeRecutCircle.strictMono_or_strictAnti hH) hP.cont
    (injective_of_isOpenMap_real hP.cont (hP.isLocalHomeomorph h.hyps).isOpenMap) hf hfS

/-- The first map of a hyperbolic-side pair is a periodic covering of `Z`. -/
theorem isPeriodicCover_of_pair [T2Space M] {E' : ℝ → M} (hH : IsHypSidePair A Z H b E' D) :
    ∃ E : ℝ → Z, IsPeriodicCover E ∧ (fun s => (E s : M)) = E' := by
  have hmem : ∀ s, E' s ∈ Z := fun s => hH.range ▸ mem_range_self s
  set E : ℝ → Z := fun s => ⟨E' s, hmem s⟩ with hE
  have hEc : Continuous E := hH.contE.subtype_mk hmem
  have hq : IsQuotientMap RP1.proj := RP1.isOpenMap_proj.isQuotientMap RP1.continuous_proj RP1.proj_surjective
  have hfac : ∀ s t, RP1.proj s = RP1.proj t ↔ E s = E t := fun s t => by
    rw [RP1.proj_eq_proj_iff, Subtype.ext_iff]
    show _ ↔ E' s = E' t
    rw [hH.fiber]
    exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩
  set g : RP1 → Z := fun x => E (Function.surjInv RP1.proj_surjective x) with hg
  have hgE : g ∘ RP1.proj = E := funext fun s => (hfac _ _).1 (Function.surjInv_eq RP1.proj_surjective _)
  have hgc : Continuous g := hq.continuous_iff.2 (by rw [hgE]; exact hEc)
  have hgb : Function.Bijective g := by
    constructor
    · intro x y hxy
      have h1 := (hfac _ _).2 hxy
      have h2 := Function.surjInv_eq RP1.proj_surjective
      rwa [h2 x, h2 y] at h1
    · rintro ⟨z, hz⟩
      rw [← hH.range] at hz
      obtain ⟨s, rfl⟩ := hz
      exact ⟨RP1.proj s, congrFun hgE s⟩
  haveI : CompactSpace RP1 := inferInstanceAs (CompactSpace Circle)
  set φ : RP1 ≃ₜ Z := hgc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb) with hφ
  have h1 : IsPeriodicCover (φ.symm.symm ∘ RP1.proj) := isPeriodicCover_of_homeomorph φ.symm
  have h2 : (φ.symm.symm ∘ RP1.proj : ℝ → Z) = E := hgE
  rw [h2] at h1
  exact ⟨E, h1, rfl⟩

/-- **« Onto » from the de Sitter side gives « onto » from the hyperbolic side**, if every singular point of `Z` is positive in the convention of record:
if the `D_S` of one de Sitter-side pair is onto, the `D` of every hyperbolic-side pair is onto. The two pairs need not have the same covering. -/
theorem TwoSides.surjective_of_positiveGlue (h : TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z)
    (hP : IsSidePair A T Z b E DS) (hon : Function.Surjective DS) {E' : ℝ → M} (hH : IsHypSidePair A Z H b E' D) : Function.Surjective D := by
  haveI := h.hyps.surface.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := isPeriodicCover_of_pair hH
  obtain ⟨DS₁, hP₁⟩ := exists_isSidePair_along h.hyps hE₁
  exact h.surjective_aux (b' := true) (fun z hz hz' => signAt_true (hs z hz hz')) hP₁ hH ((hP.surjective_iff h.hyps hP₁).1 hon)

/-- **The other sign: the implication is reversed**, from the hyperbolic side to the de Sitter side. -/
theorem TwoSides.surjective_of_positive (h : TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveAt z)
    {E' : ℝ → M} (hH : IsHypSidePair A Z H b E' D) (hon : Function.Surjective D) (hP : IsSidePair A T Z b E DS) : Function.Surjective DS := by
  haveI := h.hyps.surface.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := isPeriodicCover_of_pair hH
  obtain ⟨DS₁, hP₁⟩ := exists_isSidePair_along h.hyps hE₁
  exact (hP₁.surjective_iff h.hyps hP).1 (h.surjective_aux (b' := false) (fun z hz hz' => signAt_false (hs z hz hz')) hP₁ hH hon)

/-- **The planned statement** (N65 § 5, case 2): a hyperbolic-side pair exists, and, if every singular point of `Z` is positive in the convention of record
and the `D_S` of one de Sitter-side pair is onto, every hyperbolic-side pair has `D` onto. -/
theorem lightlike_two_sides (h : TwoSides A T H Z b) (hs : ∀ z ∈ Z, z ∈ A.sing → A.IsPositiveGlueAt z) :
    (∃ E D, IsHypSidePair A Z H b E D) ∧ ∀ (E : ℝ → Z) (DS : ℝ → ℝ), IsSidePair A T Z b E DS → Function.Surjective DS →
      ∀ (E' : ℝ → M) (D : ℝ → ℝ), IsHypSidePair A Z H b E' D → Function.Surjective D := by
  obtain ⟨E, DS, hP⟩ := DeSitterSide.exists_isSidePair h.hyps
  obtain ⟨D, hD⟩ := h.exists_isHypSidePair hP.cover
  exact ⟨⟨_, D, hD⟩, fun E DS hP hon E' D hH => h.surjective_of_positiveGlue hs hP hon hH⟩

/-- An element of `G̃`, not `1`, with a fixed point, that moves every point in one sense, is parabolic. -/
theorem isParabolic_of_sign {κ : GTilde} (h1 : κ ≠ 1) (h2 : ∃ y, κ y = y) {b : Bool} (h3 : ∀ y, Le b (κ y) y) : GTilde.IsParabolic κ := by
  rcases PSL2.trichotomy (GTilde.toPSL κ) with h | h | h | h
  · obtain ⟨n, rfl⟩ := GTilde.exists_eq_delta_zpow h
    obtain ⟨y, hy⟩ := h2
    rw [GTilde.delta_zpow_apply] at hy
    have h4 : (n : ℝ) = 0 := by linarith
    have h5 : n = 0 := by exact_mod_cast h4
    exact absurd (by rw [h5, zpow_zero]) h1
  · obtain ⟨y, hy⟩ := h2
    exact absurd hy (GTilde.IsElliptic.apply_ne h y)
  · exact h
  · have h : GTilde.IsHyperbolic κ := h
    cases b
    · exact absurd h3 (h.not_forall_le h2)
    · exact absurd h3 (h.not_forall_ge h2)

/-- **One singular point on the circle** (l.1924–1925): `E s` is regular for `a < s < a + 1`. The holonomy from the de Sitter side is that from the
hyperbolic side, up to conjugation in `G̃`, composed with one `κ ∈ G̃` that has a fixed point; `κ ≤ 1` for the convention of record, `κ ≥ 1` for the other
sign; `κ` is parabolic if the light-like point has non-trivial holonomy and a sign. -/
theorem TwoSides.one_point (h : TwoSides A T H Z b) (hP : IsSidePair A T Z b E DS) (hH : IsHypSidePair A Z H b (fun s => (E s : M)) D)
    (hD : StrictMono D) {f fS : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) (hfS : ∀ s, DS (s + 1) = fS (DS s)) {a : ℝ}
    (hreg : ∀ s ∈ Ioo a (a + 1), (E s : M) ∉ A.sing) :
    ∃ κ Γ : GTilde, fS = κ * (Γ * f * Γ⁻¹) ∧ (∃ y, κ y = y) ∧ (∀ b', SignAt b' A (E a) → ∀ y, Le b' (κ y) y) ∧
      (Twisted A (E a) → κ ≠ 1) ∧ ∀ b', SignAt b' A (E a) → Twisted A (E a) → GTilde.IsParabolic κ := by
  have hopen : IsOpenMap D := hH.isOpenMap
  obtain ⟨Λm, Λp, h1, -, h3, h4, h5⟩ := h.pointCompare hP hH a
  obtain ⟨Λ, hΛ⟩ := ConeRecutCircle.exists_forall_germ (D₁ := DS) hopen (isPreconnected_Ioo (a := a) (b := a + 1)) (fun s hs => by
    obtain ⟨Λm, Λp, -, h2, -, -, h5⟩ := h.pointCompare hP hH s
    obtain rfl := h2 (hreg s hs)
    refine ⟨Λm, ?_⟩
    filter_upwards [h5] with t ht
    rcases le_total (D t) (D s) with h6 | h6
    · exact ht.1 h6
    · exact ht.2 h6) (w₀ := a + 1 / 2) ⟨by linarith, by linarith⟩
  replace hΛ : ∀ s ∈ Ioo a (a + 1), DS s = Λ (D s) := fun s hs => (hΛ s hs).self_of_nhds
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h6' : ∀ t ∈ Ioo (a - ε) (a + ε), (D t ≤ D a → DS t = Λm (D t)) ∧ (D a ≤ D t → DS t = Λp (D t)) := fun t ht =>
    h6 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  obtain rfl : Λ = Λp := eq_of_arc hH.contD hD (u := a) (v := min (a + ε) (a + 1)) (lt_min (by linarith) (by linarith)) fun s hs => by
    have h7 := hs.2.trans_le (min_le_left _ _)
    have h8 := hs.2.trans_le (min_le_right _ _)
    rw [← hΛ s ⟨hs.1, h8⟩, ← (h6' s ⟨by linarith [hs.1], h7⟩).2 (hD.monotone hs.1.le)]
  have key : fS * Λm = Λ * f := eq_of_arc hH.contD hD (u := max (a - ε) (a - 1)) (v := a) (max_lt (by linarith) (by linarith)) fun s hs => by
    have h7 := (le_max_left _ _).trans_lt hs.1
    have h8 := (le_max_right _ _).trans_lt hs.1
    rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, ← (h6' s ⟨h7, by linarith [hs.2]⟩).1 (hD.monotone hs.2.le), ← hfS, ← hf,
      hΛ (s + 1) ⟨by linarith, by linarith [hs.2]⟩]
  have h7 : ∃ y, (Λ * Λm⁻¹) y = y := ⟨Λm (D a), by rw [GTilde.coe_mul_apply, GTilde.inv_apply_apply, h1]⟩
  have h8 : Twisted A (E a) → Λ * Λm⁻¹ ≠ 1 := fun ht he => h4 ht (mul_inv_eq_one.1 he).symm
  have h9 : ∀ b', SignAt b' A (E a) → ∀ y, Le b' ((Λ * Λm⁻¹) y) y := fun b' hb y => by
    have := h3 b' hb (Λm⁻¹ y)
    rwa [GTilde.apply_inv_apply] at this
  refine ⟨Λ * Λm⁻¹, Λm, ?_, h7, h9, h8, fun b' hb ht => isParabolic_of_sign (h8 ht) h7 (h9 b' hb)⟩
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right, ← key, mul_inv_cancel_right]

end Main

/-! ## 13. Points of trivial holonomy, and the instances -/

section Instances

/-- **A circle of trivial holonomy at a light-like point has both signs**: a photon declared singular satisfies `IsPositiveGlue` and `IsPositive`. -/
theorem trivialHolonomy_positive {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) {n : ℤ}
    (hC : C.HasType (.trivialHolonomy n)) : C.IsPositiveGlue ∧ C.IsPositive := by
  have hs : C.pt ∉ HS.piece 2 .deSitter := fun h => (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from h).ne' hp
  have key : ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ → ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f →
      ∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) → f = GTilde.delta ^ k * g → g = 1 := by
    intro θ hθ E D f h k g hg hfg
    obtain ⟨-, -, h1⟩ := hC.pairType hθ h
    have h2 : GTilde.delta ^ k * g = GTilde.delta ^ n * 1 := by rw [← hfg, h1, mul_one]
    have h3 := GTilde.delta_zpow_mul_unique hg ⟨0, rfl⟩ h2
    rw [h3] at h2
    exact mul_left_cancel h2
  refine ⟨⟨fun h => absurd hp h.ne, fun h => absurd h hs, fun _ θ hθ E D f h k g hg hfg _ x => ?_⟩,
    ⟨fun h => absurd hp h.ne, fun h => absurd h hs, fun _ θ hθ E D f h k g hg hfg _ x => ?_⟩⟩
  · rw [key θ hθ E D f h k g hg hfg, inv_one, GTilde.one_apply]
  · rw [key θ hθ E D f h k g hg hfg, GTilde.one_apply]

/-- A continuous map from `ℝ` to a circle that is injective modulo `ℤ` is onto. -/
theorem surjective_of_fiber {Z : Type*} [TopologicalSpace Z] (hZ : IsCircle Z) {F : ℝ → Z} (hFc : Continuous F)
    (hF : ∀ s t, F s = F t ↔ ∃ n : ℤ, s - t = n) : Function.Surjective F := by
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZ
  obtain ⟨e₀, he₀⟩ := hE.surjective (F 0)
  obtain ⟨ψ, ⟨-, hψ0⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts ⟨F, hFc⟩ 0 e₀ he₀
  have hψ : ∀ s, E (ψ s) = F s := fun s => congrFun hψ0 s
  have hinj : ∀ s t, ψ s = ψ t → ∃ n : ℤ, s - t = n := fun s t h => (hF s t).1 (by rw [← hψ, ← hψ, h])
  -- `ψ (s + 1) = ψ s + m`
  obtain ⟨m, hm⟩ := hE.fiber (ψ 0) (ψ (0 + 1)) (by rw [hψ, hψ]; exact (hF _ _).2 ⟨-1, by push_cast; ring⟩)
  have hper : ∀ s, ψ (s + 1) = ψ s + m := fun s => congrFun
    (hE.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (s + 1)) (g₂ := fun s => ψ s + m) (ψ.continuous.comp (by fun_prop))
      (ψ.continuous.add continuous_const) (funext fun s => by
        simp only [Function.comp_apply]
        rw [hE.add_int, hψ, hψ]; exact (hF _ _).2 ⟨1, by push_cast; ring⟩) 0 hm) s
  have hm0 : m ≠ 0 := by
    rintro rfl
    have hc : Continuous fun s : ℝ => ψ (s + 1 / 2) - ψ s := (ψ.continuous.comp (by fun_prop)).sub ψ.continuous
    have h1 : ψ (1 / 2 + 1 / 2) - ψ (1 / 2) = -(ψ (0 + 1 / 2) - ψ 0) := by
      have := hper 0
      rw [zero_add, Int.cast_zero, add_zero] at this
      rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, this, zero_add]; ring
    obtain ⟨s, hs⟩ : (0 : ℝ) ∈ range fun s : ℝ => ψ (s + 1 / 2) - ψ s := by
      rcases le_total (ψ (0 + 1 / 2) - ψ 0) 0 with h | h
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨0, h⟩ ⟨1 / 2, by simp only [h1]; linarith⟩
      · exact mem_range_of_exists_le_of_exists_ge hc ⟨1 / 2, by simp only [h1]; linarith⟩ ⟨0, h⟩
    obtain ⟨n, hn⟩ := hinj _ _ (sub_eq_zero.1 hs)
    rw [add_sub_cancel_left] at hn
    have h2 : (1 : ℤ) = 2 * n := by
      have : (1 : ℝ) = 2 * n := by linarith
      exact_mod_cast this
    omega
  have hperZ : ∀ (n : ℤ) (s : ℝ), ψ (s + n) = ψ s + n * m := by
    intro n
    induction n using Int.induction_on with
    | zero => intro s; simp
    | succ n ih => intro s; push_cast; rw [← add_assoc, hper]; have := ih s; push_cast at this; rw [this]; ring
    | pred n ih =>
      intro s
      have h1 := hper (s + (-(n : ℝ) - 1))
      have h2 := ih s
      push_cast at h2 ⊢
      rw [show s + (-(n : ℝ) - 1) + 1 = s + -(n : ℝ) by ring, h2] at h1
      linarith
  have honto : Function.Surjective ψ := by
    intro y
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm0
    obtain ⟨n, hn⟩ := exists_int_gt ((y - ψ 0) / m)
    obtain ⟨n', hn'⟩ := exists_int_lt ((y - ψ 0) / m)
    have e1 := hperZ n 0
    have e2 := hperZ n' 0
    rcases lt_or_gt_of_ne hm' with h | h
    · rw [div_lt_iff_of_neg h] at hn
      rw [lt_div_iff_of_neg h] at hn'
      exact mem_range_of_exists_le_of_exists_ge ψ.continuous ⟨_, by rw [e1]; linarith⟩ ⟨_, by rw [e2]; linarith⟩
    · rw [div_lt_iff₀ h] at hn
      rw [lt_div_iff₀ h] at hn'
      exact mem_range_of_exists_le_of_exists_ge ψ.continuous ⟨_, by rw [e2]; linarith⟩ ⟨_, by rw [e1]; linarith⟩
  intro z
  obtain ⟨t, rfl⟩ := hE.surjective z
  obtain ⟨s, rfl⟩ := honto t
  exact ⟨s, (hψ s).symm⟩

section Disc

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {x : M}
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}
  {z₀ z₁ : ℝ} {D : ℝ → ℝ}

/-- **When the whole cone is in `M`, the circle through the apex is developed by the identity** from the side of `H`: `s ↦` the point of the disc over
`bdPt s`. So its holonomy is `δ`, whatever the holonomy of the link. -/
theorem ArcData.isHypSidePair_disc [T2Space M] (hd : ArcData Δ z₀ z₁ D) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hx : x ∈ φ.source)
    (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0) (hφt : φ.target = univ) (hH : H ∈ A.hypRegions true) (hZ : IsCircle Z) {y : M}
    (hZy : Z = connectedComponentIn A.photonPart y) (hxZ : x ∈ Z) {W : Set M} (hW : W ∈ 𝓝 x) (hWH : W ∩ A.hypPart true ⊆ H) :
    IsHypSidePair A Z H true (fun s => φ.symm (disc Δ z₀ z₁ (bdPt true s))) fun s => s := by
  haveI := C.nonempty
  have htg : ∀ q, q ∈ φ.target := fun q => hφt ▸ mem_univ q
  set k : HS 2 → M := fun σ => φ.symm (disc Δ z₀ z₁ σ) with hk
  have hkc : ContinuousOn k (closure (HS.piece 2 (hypPiece true))) :=
    φ.continuousOn_symm.comp (hd.disc_continuousOn hp) fun σ _ => htg _
  have hki : InjOn k (closure (HS.piece 2 (hypPiece true))) := fun σ hσ τ hτ he =>
    hd.disc_injOn hp hσ hτ (φ.symm.injOn (htg _) (htg _) he)
  have hks : IsHSMap A (HS.piece 2 (hypPiece true)) k := (hd.isHSMap_disc hp hφ).mono fun σ hσ => ⟨htg _, hσ⟩
  have hkp : k C.pt = x := by
    simp only [hk]; rw [disc_pt, ← BiSusp.eq_north_of_ht h0, φ.left_inv hx]
  set F : ℝ → M := fun s => k (bdPt true s) with hF
  have hFc : Continuous F := hkc.comp_continuous (continuous_bdPt true) fun s => bdPt_mem_closure true s
  have hFf : ∀ s t, F s = F t ↔ ∃ n : ℤ, s - t = n := fun s t => by
    rw [← bdPt_eq_iff (b := true)]
    exact ⟨fun h => hki (bdPt_mem_closure true s) (bdPt_mem_closure true t) h, fun h => by simp only [hF, h]⟩
  obtain ⟨x₀, hx₀⟩ := exists_bdPt (b := true) hp
  have hFx : F x₀ = x := by simp only [hF]; rw [hx₀, hkp]
  have hFP : range F ⊆ A.photonPart := by
    rintro _ ⟨s, rfl⟩
    by_cases hs : bdPt true s = C.pt
    · simp only [hF]; rw [hs, hkp]
      exact connectedComponentIn_subset _ _ (hZy ▸ hxZ)
    · obtain ⟨s', -, t, ht0, htπ, h1, h2⟩ := hd.exists_eq hp (bdPt_mem_closure true s) hs
      have h3 : F s ∈ A.regPiece (bdPiece true) := by
        simp only [hF, hk]; rw [h2]
        exact (mem_regPiece_conePt hφ ht0 htπ (htg _)).2 (by rw [h1]; exact bdPt_mem true s)
      exact AnnulusFullTurn.mem_photonPart_of_regPiece h3
  have hFZ : ∀ s, F s ∈ Z := fun s => by
    rw [hZy, connectedComponentIn_eq (hZy ▸ hxZ)]
    exact (isPreconnected_range hFc).subset_connectedComponentIn ⟨x₀, hFx⟩ hFP (mem_range_self s)
  have hr : range F = Z := by
    refine Subset.antisymm (range_subset_iff.2 hFZ) fun z hz => ?_
    obtain ⟨s, hs⟩ := surjective_of_fiber hZ (F := fun s => ⟨F s, hFZ s⟩) (hFc.subtype_mk hFZ) (fun s t => by
      rw [Subtype.mk.injEq]; exact hFf s t) ⟨z, hz⟩
    exact ⟨s, congrArg Subtype.val hs⟩
  obtain ⟨N, hNo, hpN, -, hNc, hNi, hNs, hNm⟩ := hd.exists_side hp hx hφ h0 hW hWH
  have hmaps : MapsTo k (HS.piece 2 (hypPiece true)) H := HypExpDisc.mapsTo_of_side (E := F) (D := fun s => s) hH hks
    ⟨x₀, N, k, ⟨hNo, by show bdPt true x₀ ∈ N; rw [hx₀]; exact hpN, hNc, hNi, hNs, hNm, Eventually.of_forall fun _ => rfl⟩, fun _ _ => rfl⟩
  exact ⟨hFc, hr, hFf, continuous_id, fun a => ⟨univ, k, isOpen_univ, trivial, by rwa [univ_inter], by rwa [univ_inter],
    by rwa [univ_inter], by rwa [univ_inter], Eventually.of_forall fun _ => rfl⟩⟩

end Disc

/-- The hyperbolic region of the circle. -/
theorem exists_twoSides {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool} (h : DeSitterSide.Hyps A T Z b) :
    ∃ H, TwoSides A T H Z b := by
  obtain ⟨z₀, ⟨hz₀, hz₀T⟩, hz₀b⟩ := h.adjacent
  haveI := h.surface.1.t2Space
  obtain ⟨b', H, hS⟩ := ThierryAssembly.sides_of_meets h.surface h.degrees h.region h.component ⟨z₀, hz₀, hz₀T⟩
  obtain ⟨x, hx, hZ⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.component
  obtain rfl := PhotonSides.bdPart_sign_unique ((hZ ▸ connectedComponentIn_subset _ _ : Z ⊆ A.photonPart) hz₀) (hS.sign hz₀) hz₀b
  exact ⟨H, h, hS.mem_hyp, hS.closure_hyp⟩

/-- **In the suspension of a circle of degree `2` over a point of `∂ℍ²±`, the circle of photons through `p̄` is developed by the identity from the
hyperbolic side**, and `p̄` is its only singular point. -/
theorem exists_pair_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool} (hp : C.pt ∈ HS.piece 2 (bdPiece b))
    (hdeg : C.linkType.degree = 2) {T H Z : Set (BiSusp L)} (h : TwoSides Δ.suspStructure T H Z b) (hN : @BiSusp.north L C.nonempty ∈ Z) :
    ∃ E : ℝ → BiSusp L, IsHypSidePair Δ.suspStructure Z H b E (fun s => s) ∧ ∀ s, E s ∈ Δ.suspStructure.sing → E s = @BiSusp.north L C.nonempty := by
  haveI := C.nonempty
  haveI := h.hyps.surface.1.t2Space
  -- a link `C'` over `∂ℍ²₊` for the structure `signed A b`
  obtain ⟨C', Δ', hp', hdeg', hφ⟩ : ∃ (C' : GammaLinkCircle L) (Δ' : C'.DevData), C'.pt ∈ HS.piece 2 .bdPlus ∧ C'.linkType.degree = 2 ∧
      (signed Δ.suspStructure b).IsIso Δ'.suspStructure (OpenPartialHomeomorph.refl (BiSusp L)) := by
    cases b
    · exact ⟨C.neg, Δ.neg, neg_mem_bdPlus_iff'.2 hp, by rw [C.linkType_degree_neg (by rw [hdeg]; norm_num), hdeg], Δ.isIso_neg⟩
    · exact ⟨C, Δ, hp, hdeg, Δ.suspStructure.isIso_refl⟩
  obtain ⟨z₀, z₁, D, hd⟩ := exists_arcData Δ' hp'.1 hdeg'
  obtain ⟨ℓ, N, k, hl, -⟩ := h.localSides ⟨_, hN⟩
  obtain ⟨y, -, hZy⟩ := RegionGraph.component_of_mem_nonisolatedComponents h.hyps.component
  -- the collar
  obtain ⟨W, hW, hWH⟩ : ∃ W ∈ 𝓝 (BiSusp.north L), W ∩ (signed Δ.suspStructure b).hypPart true ⊆ H := by
    obtain ⟨z, ⟨hz, hzT⟩, -⟩ := h.hyps.adjacent
    obtain ⟨b', H', hs⟩ := ThierryAssembly.sides_of_meets h.hyps.surface h.hyps.degrees h.hyps.region h.hyps.component ⟨z, hz, hzT⟩
    obtain ⟨rfl, rfl⟩ := hs.hyp_unique b H h.mem ⟨z, hz, h.adj hz⟩
    obtain ⟨W, hWo, hZW, -, hWH⟩ := hs.collar
    refine ⟨W, hWo.mem_nhds (hZW hN), Subset.trans (inter_subset_inter_right W ?_) hWH⟩
    cases b
    · show Δ.suspStructure.neg.hypPart true ⊆ _
      rw [SingularHSStructure.hypPart_neg]; exact PhotonSides.hypPart_subset_hypAll _
    · exact PhotonSides.hypPart_subset_hypAll _
  have hH' : H ∈ (signed Δ.suspStructure b).hypRegions true := by
    cases b
    · show H ∈ Δ.suspStructure.neg.hypRegions true
      rw [SingularHSStructure.hypRegions_neg]; exact h.mem
    · exact h.mem
  have hZy' : Z = connectedComponentIn (signed Δ.suspStructure b).photonPart y := by
    cases b
    · show Z = connectedComponentIn Δ.suspStructure.neg.photonPart y
      rw [RegionAnnulus.photonPart_neg]; exact hZy
    · exact hZy
  have key := hd.isHypSidePair_disc hp' (x := BiSusp.north L) (φ := OpenPartialHomeomorph.refl (BiSusp L)) (mem_univ _) hφ rfl rfl hH' h.hyps.circle hZy' hN hW hWH
  refine ⟨_, isHypSidePair_of_signed key, fun s hs => ?_⟩
  by_cases hs' : bdPt true s = C'.pt
  · show disc Δ' z₀ z₁ (bdPt true s) = _
    rw [hs', disc_pt]
  · obtain ⟨s', -, t, ht0, htπ, h1, h2⟩ := hd.exists_eq hp' (bdPt_mem_closure true s) hs'
    refine absurd (show conePt Δ' s' t ∈ BiSusp.poles L from ?_) (conePt_notMem_poles Δ' s' ht0 htπ)
    rw [← h2]; exact hs

/-- **The instances with a light-like point on the circle**, `b` the sign of the photon, `c = false`: the circle of type `.lightlike b false 2`, positive in the
convention of record; `c = true`: its mirror. All the hypotheses hold, the light-like apex `p̄` is on `Z`; from the hyperbolic side the holonomy is
`δ` (`D (s + 1) = D s + 1`), from the de Sitter side it is `κ δ` with `κ ∈ G̃` parabolic, with a fixed point; `κ y ≤ y` for `c = false`, `κ y ≥ y` for
`c = true`; both `D` and `D_S` are onto; `κ δ` is not conjugate to `δ` in `G̃`. -/
theorem instance_lightlike (b c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.lightlike b c 2) ∧
      (c = false → Δ.suspStructure.IsPositiveGlue ∧ ¬ Δ.suspStructure.IsPositive) ∧
      (c = true → Δ.suspStructure.IsPositive ∧ ¬ Δ.suspStructure.IsPositiveGlue) ∧
      ∃ T H Z : Set (BiSusp L), TwoSides Δ.suspStructure T H Z b ∧ @BiSusp.north L C.nonempty ∈ Z ∩ Δ.suspStructure.sing ∧
        ∃ (E : ℝ → Z) (D DS : ℝ → ℝ) (κ : GTilde), IsHypSidePair Δ.suspStructure Z H b (fun s => (E s : BiSusp L)) D ∧
          IsSidePair Δ.suspStructure T Z b E DS ∧ Function.Surjective D ∧ Function.Surjective DS ∧ (∀ s, D (s + 1) = GTilde.delta (D s)) ∧
          (∀ s, DS (s + 1) = (κ * GTilde.delta) (DS s)) ∧ GTilde.IsParabolic κ ∧ (∃ y, κ y = y) ∧ (∀ y, Le (!c) (κ y) y) ∧
          ∀ Γ : GTilde, κ * GTilde.delta ≠ Γ * GTilde.delta * Γ⁻¹ := by
  obtain ⟨L, _, C, Δ, hC, hdeg, T, Z, hyp, hN, -⟩ := DeSitterSide.instance_singular_photon b (.lightlike b c 2) (Or.inl ⟨c, rfl⟩)
  haveI := C.nonempty
  haveI := hyp.surface.1.t2Space
  obtain ⟨H, h⟩ := exists_twoSides hyp
  have hp : C.pt ∈ HS.piece 2 (bdPiece b) := by
    obtain ⟨θ, hθ, E, D, f, hf, hP⟩ := id hC
    have : HS.region C.pt = bdPiece b := by cases c <;> exact hP.1
    rw [← this]; exact HS.mem_piece_region C.pt
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := by cases b <;> exact hp.1
  have hs0 : c = false → C.IsPositiveGlue ∧ ¬ C.IsPositive := by
    rintro rfl
    obtain ⟨θ, hθ, E, D, f, hf, -, hk, g, hg, hpar, hfg, hs⟩ := id hC
    have h1 : C.IsPositiveGlue := GammaLinkCircle.IsLightlikeNegative.isPositiveGlue ⟨hq, θ, hθ, E, D, f, 2, g, hf, hk, hg, hpar, hfg, hs⟩
    exact ⟨h1, (GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null hq hθ hf hk hg hpar hfg).1 h1⟩
  have hs1 : c = true → C.IsPositive ∧ ¬ C.IsPositiveGlue := by
    rintro rfl
    obtain ⟨θ, hθ, E, D, f, hf, -, hk, g, hg, hpar, hfg, hs⟩ := id hC
    have h1 : C.IsLightlikePositive := ⟨hq, θ, hθ, E, D, f, 2, g, hf, hk, hg, hpar, hfg, hs⟩
    exact ⟨h1.isPositive, h1.not_isPositiveGlue⟩
  refine ⟨L, inferInstance, C, Δ, hC, fun hc => ?_, fun hc => ?_, T, H, Z, h, hN, ?_⟩
  · rw [Δ.isPositiveGlue_iff, Δ.isPositive_iff]; exact hs0 hc
  · rw [Δ.isPositiveGlue_iff, Δ.isPositive_iff]; exact hs1 hc
  obtain ⟨E', hH, hsing⟩ := exists_pair_susp Δ hp hdeg h hN.1
  obtain ⟨E, hE, rfl⟩ := isPeriodicCover_of_pair hH
  obtain ⟨DS, hP⟩ := exists_isSidePair_along hyp hE
  obtain ⟨fS, hfS, -⟩ := existsUnique_holonomy_side hyp hP
  obtain ⟨a, ha⟩ := hE.surjective ⟨_, hN.1⟩
  have ha' : (E a : BiSusp L) = BiSusp.north L := congrArg Subtype.val ha
  obtain ⟨κ, Γ, h1, h2, h4, h3, -⟩ := h.one_point hP hH strictMono_id (f := GTilde.delta) (fun s => (GTilde.delta_apply s).symm) hfS (a := a)
    fun s hs hsg => by
      obtain ⟨n, hn⟩ := hE.fiber a s (Subtype.ext (ha'.trans (hsing s hsg).symm))
      have : n = 0 ∨ n ≤ -1 ∨ 1 ≤ n := by omega
      rcases this with rfl | hn1 | hn1
      · rw [Int.cast_zero, add_zero] at hn; linarith [hs.1]
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
        linarith [hs.1]
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
        linarith [hs.2]
  have hfS' : fS = κ * GTilde.delta := by
    rw [h1, Subgroup.mem_center_iff.1 GTilde.delta_mem_center Γ, mul_inv_cancel_right]
  have hsign : ∀ y, Le (!c) (κ y) y := by
    have h5 := h4 (!c)
    rw [ha'] at h5
    cases c
    · exact h5 (signAt_true ⟨L, inferInstance, C, Δ.isApexLink_north, (hs0 rfl).1⟩)
    · exact h5 (signAt_false ⟨L, inferInstance, C, Δ.isApexLink_north, (hs1 rfl).1⟩)
  have hκ : κ ≠ 1 := h3 (by rw [ha']; exact ⟨L, inferInstance, C, Δ.isApexLink_north, b, c, hC⟩)
  refine ⟨E, fun s => s, DS, κ, hH, hP, Function.surjective_id, ConeRecutCircle.surjective_of_lt hP.cont hfS fun y => ?_,
    fun s => (GTilde.delta_apply s).symm, fun s => by rw [hfS, hfS'], isParabolic_of_sign hκ h2 hsign, h2, hsign, fun Γ' he => hκ ?_⟩
  swap
  · rw [Subgroup.mem_center_iff.1 GTilde.delta_mem_center Γ', mul_inv_cancel_right] at he
    exact mul_eq_right.1 he
  rw [hfS', GTilde.coe_mul_apply, GTilde.delta_apply]
  linarith [(CutGlue.GTilde.sub_lt_one_of_fixed h2 (y + 1)).1]

/-- **The instance of trivial holonomy**: a photon declared singular. All the hypotheses hold, with the apex on `Z`, positive in both senses; so `D_S` and `D`
are onto together. -/
theorem instance_trivial (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.trivialHolonomy 2) ∧
      Δ.suspStructure.IsPositiveGlue ∧ Δ.suspStructure.IsPositive ∧
      ∃ T H Z : Set (BiSusp L), TwoSides Δ.suspStructure T H Z b ∧ @BiSusp.north L C.nonempty ∈ Z ∩ Δ.suspStructure.sing ∧
        (∃ E D, IsHypSidePair Δ.suspStructure Z H b E D ∧ Function.Surjective D) ∧
        ∃ E DS, IsSidePair Δ.suspStructure T Z b E DS ∧ Function.Surjective DS := by
  obtain ⟨L, _, C, Δ, hC, hdeg, T, Z, hyp, hN, E, DS, hP⟩ := DeSitterSide.instance_singular_photon b (.trivialHolonomy 2) (Or.inr rfl)
  haveI := C.nonempty
  obtain ⟨H, h⟩ := exists_twoSides hyp
  haveI := hyp.surface.1.t2Space
  have hNP : BiSusp.north L ∈ Δ.suspStructure.photonPart := by
    obtain ⟨y, -, hZy⟩ := RegionGraph.component_of_mem_nonisolatedComponents hyp.component
    exact connectedComponentIn_subset _ _ (hZy ▸ hN.1)
  have hq : Causal.Flat.minkQ (C.pt : 𝕄) = 0 := (HS.minkQ_eq_zero_iff_mem_bd _).2
    ((SingularHSStructure.mem_photonPart_iff_of_mem_sing hN.2).1 hNP L inferInstance C Δ.isApexLink_north)
  have hp : C.pt ∈ HS.piece 2 (bdPiece b) := by
    obtain ⟨b', hb'⟩ : ∃ b', C.pt ∈ HS.piece 2 (bdPiece b') := by
      rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hq with h1 | h1
      · exact ⟨true, h1⟩
      · exact ⟨false, h1⟩
    obtain rfl := PhotonSides.bdPart_sign_unique hNP (Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hb'⟩) (hyp.photon.2 hN.1)
    exact hb'
  obtain ⟨h1, h2⟩ := trivialHolonomy_positive hq hC
  obtain ⟨E', hH, -⟩ := exists_pair_susp Δ hp hdeg h hN.1
  exact ⟨L, inferInstance, C, Δ, hC, Δ.isPositiveGlue_iff.2 h1, Δ.isPositive_iff.2 h2, T, H, Z, h, hN, ⟨E', _, hH, Function.surjective_id⟩,
    E, DS, hP, h.surjective_of_positive (fun z _ hz => Δ.isPositive_iff.2 h2 z hz) hH Function.surjective_id hP⟩

end Instances

end GX.LightlikeSides
