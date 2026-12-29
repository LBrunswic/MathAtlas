import GX.BBS.GottBlackHole
import GX.BBS.PhotonPairHole
import GX.BBS.HSHypDegreeHyperbolic
import GX.BBS.PSL2NormalForms
import GX.Spread.Completion
import GXScaffold.Interaction.TheoremGEnds

/-!
# Theorem G, the outcome column: a hyperbolic or parabolic total momentum ends in a black hole, and a future hyperbolic region forces an elliptic or a trivial one

Research target `T-3p1-theorem-g-outcome` (`roadmap/roadmap.toml`); `papers/bbs/NOTES-3+1.md` N5 (Theorem G, `:470–478`), N4 (Conjecture G, `:381–391`), N75 § 1. Scaffold: the author has not read the 3+1 modules. No ledger label, no row closes. 0 `sorry`, standard axioms only.

> **no outgoing hyperbolic region through T.** T is a disc carrying **one future BTZ-like singularity**, […] or T ends at an extreme BTZ-like singularity. (N5, hyperbolic row)
>
> Suppose Σ is causal and causally regular, but with C_± allowed to be non-elliptic. Then C_± is elliptic or parabolic (N4, Conjecture G)

## The hypotheses

`G : GX.TheoremGData M`: a positive, causal singular HS-sphere, `D₋`, `C₋`, the lifted holonomy `G.hol` of `C₋` (`P_in`), the singularities of `D̄₋` with lifted local holonomies `P j`, and **the relation (N)**, `G.relationN`, carried. **Added**, `hh`: the points of `Σ` of degree `2` over `dS²` (`GX.LeafExtended.sTwo`) have non-trivial holonomy (DEC-323).

## Main declarations

* **`TheoremGData.outcome`**: `hh`, `P_in` hyperbolic or parabolic. One de Sitter region `T` is beside `D₋` along `C₋`, and `EndsInFutureHole G.A T G.circle`: `T` is a disc with one future BTZ-like point, or an annulus that ends at one future extreme BTZ-like point. `Σ` has no future hyperbolic region, one past one, and all its de Sitter regions end so. `outcome_adjacent`: `hh` on the points of `T` only.
* **`TheoremGData.of_future`** (Conjecture G, corrected): `hh`, a future hyperbolic region. `P_in` is elliptic, of angle in `]0, 2π[`; or `G.a = 0` and `P_in = δ`. Against « elliptic or parabolic »: parabolic does not occur, trivial does.
* **The steps.** `pastRegion_mem`: `D₋` without its cusps is a component of `ℍ²₋(Σ)`; `exists_adjacent`; `circleOfDegreeZero`; `hol_cases`.
* **(N) is not needed for the outcome.** `lt_delta_aux`: (F1) for a pair that is onto, by the re-cuts of `GX.ConeRecutCircle`. `types_of_pair`: for any pair of a hyperbolic region of cone angles `≤ 2π`, `f` is hyperbolic or parabolic with a fixed point; or elliptic, `0 < angle f < 2π`; or `δ`. `outcome_of_pair`, `outcome_of_lifted`: the two statements without (N), the `P j`, the sphere or the disc,
  for both signs, singular points on `C` allowed in the first.
* **The sphere of two photons** (`GX.PhotonPair`). `ne_double`: it is not a `GX.TheoremGData`. The field `photon`, `C₋ ⊆ Σ ∖ 𝒮`, excludes it (`no_regular_circle`), its circle of photons going through the two light-like points; so do `sing_eq` with `cone`, `cusp` (`outside`), these points being neither. It satisfies the hypotheses of `outcome_of_pair`, with `f = δ` and a hole. So the two implications are true of it, both by a false premise (`δ` is neither hyperbolic nor parabolic; no future region),
  and their converses false: a trivial `P_in` does not give a future hyperbolic region, nor a hole a hyperbolic or parabolic `P_in`.
* **Instances**, all the hypotheses at once. `GottHole.exists_data`: every `GX.GottHole.HoleTriangle` whose two particles have cone angle `π`; there (N) is proved (`relationN_of_half`). `GottHole.instance_gott`: Gott's pair, every `η > 0`, `P_in` over a boost of rapidity `2η`. `instance_parabolic`: the parabolic row, one cusp. `instance_cone`, `instance_vacuum`: the two cases of `of_future`.

## Hypothesis checklist

| N5 | here |
|---|---|
| « positive, causal HS-sphere » | ✓ the fields of `GX.TheoremGData`, readings of record |
| « assume D₋ is a disc » | ✓ carried; used only to see that `D₋` is a component |
| the relation (N) | ⚠ a field of `GX.TheoremGData`, so carried in `outcome`, whose proof does not use it, and in `of_future`, whose proof does (`hol_cases`); absent from `outcome_of_pair`, `outcome_of_lifted` |
| — | ✗ **added**: `hh` (DEC-323) |
| « absent tachyons and photons in the adjacent T » | ✓ not asked |
| « T is a disc […] or T ends at […] » | ✓ `EndsInFutureHole`; which of the two, by the type of `P_in`, is not said here: `GX.HoleHolonomy.table`, for `T ∩ S₂ = ∅` |
| « whose holonomy is P_in⁻¹ » (« P_in », DEC-176) | ✗ not stated here; up to conjugation it is `GX.HoleHolonomy.table`, `hole_btz` (`GX.BBS.HSHoleHolonomy`), for `T ∩ S₂ = ∅` |
| Conjecture G, « elliptic or parabolic » | ⚠ corrected, `of_future` |

## SCOPE (disclosed)

* **(a) `D₋` and its cusps.** `GX.TheoremGData` does not say that a cusp is not in `D₋`; the region is `pastRegion = D₋ ∖ {cusps}`, equal to `D₋` if no cusp is in it (`pastRegion_eq`).
* **(b) (N) as a field** ties `P_in` to some `P j` of the right classes, not to loops around the `pts j`. `exists_data` proves it in this form. For cone angles `≠ π` the structure is not filled here: one must know that the momenta turn in the sense of `C₋`; for half-turns the two senses agree.
* **(c)** In `outcome_of_pair` the case `δ` allows removable singular points of `H`, of cone angle `2π`; a `GX.TheoremGData` has none.
* **(d) Not here**: the rest of the elliptic row (« one particle of angle Θ »); the holonomy at the BTZ-like point, for which see `GX.BBS.HSHoleHolonomy`, where it is not written for a `GX.TheoremGData`. Whether `hh` is needed is not decided; no instance here has a point of degree `2` over `dS²`, so `hh` is empty in all of them, and none has a tachyon. « Causal » is used: for `outcome_of_pair`, by a torus, `GX.BlackHole.causal_needed`; for the sphere of `GX.TheoremGData`, only by hand, on the positive, not causal sphere of `GX.TorusPillow.pillow_sphere_spec` (N61 § 6).
* **(e)** (N) itself, for `C₋` hyperbolic and general cone angles, is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSBlackHole`, `HSHypDegreeHyperbolic`, `GottBlackHole`, `PhotonPairHole` and the scaffold `Interaction.TheoremGEnds`, unedited. `lt_delta_aux` follows `GX.HypDegreeHyperbolic.parabolic_aux`.
-/

noncomputable section

open Set Filter Topology Real
open scoped MatrixGroups

namespace GX

open GX.PhotonSides GX.RegionGraph GX.HyphypNonPositive GX.LeafExtended
open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.CycleReturn (HasHolonomyAt)
open GX.HypExpDisc (IsHypSidePair)
open GX.Thierry (HolePicture)
open GX.ConeRecutCircle (lor lor_mul lor_inv)
open GX.HSTri (Dbl vertex SideTriangle)

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A regular point in every non-empty open set -/

section General

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **The regular points are dense** in a singular HS-surface: a non-empty open set has one. -/
theorem exists_regular_of_isOpen (hA : IsSingularHSSurface M A) {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, x ∉ A.sing := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨W, hW, hWs⟩ := HypDegreeLightlike.exists_nhds_inter_sing hA x
  by_contra hno
  push Not at hno
  refine RegionShapesTachyon.singleton_notOpen_of_surface hA.1 x (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  obtain rfl := hy
  filter_upwards [hU.mem_nhds hx, hW] with y h1 h2 using hWs ⟨h2, hno y h1⟩

/-- A cuspidal singularity is a photon. -/
theorem SingularHSStructure.IsCuspPoint.mem_photonPart {x : M} (h : A.IsCuspPoint x) : x ∈ A.photonPart := by
  obtain ⟨L, _, C, b, hC, ht⟩ := h
  exact (cuspidal_germ hC ht).1

theorem SingularHSStructure.mem_regPiece_iff_regRegion (x : A.regOpens) (P : HSPiece) : (x : M) ∈ A.regPiece P ↔ A.regRegion x = P :=
  A.mem_regPiece_iff_region (A.chartFor_mem x) (A.mem_chartFor_source x)

/-- An open disc without a countable set of points is connected. -/
theorem IsOpenDisc.isPreconnected_diff {W S : Set M} (hW : IsOpenDisc W) (hS : S.Countable) : IsPreconnected (W \ S) := by
  obtain ⟨r, -, ⟨φ⟩⟩ := hW
  set j : Metric.ball (0 : ℂ) r → M := fun z => (φ.symm z : M)
  have hj : Continuous j := continuous_subtype_val.comp φ.symm.continuous
  have hji : Function.Injective j := Subtype.val_injective.comp φ.symm.injective
  have hc : ((Subtype.val : Metric.ball (0 : ℂ) r → ℂ) '' (j ⁻¹' S)).Countable := (hS.preimage hji).image _
  have h1 : IsPreconnected (j ⁻¹' S)ᶜ := by
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
    convert isPreconnected_ball_diff_countable_complex hc 0 r using 1
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z.2, fun ⟨w, hw, h⟩ => hz (Subtype.val_injective h ▸ hw)⟩
    · rintro ⟨hz, h⟩
      exact ⟨⟨z, hz⟩, fun h' => h ⟨_, h', rfl⟩, rfl⟩
  convert h1.image j hj.continuousOn using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    have e : j (φ ⟨x, hx⟩) = x := by show ((φ.symm (φ ⟨x, hx⟩) : W) : M) = x; rw [φ.symm_apply_apply]
    exact ⟨φ ⟨x, hx⟩, fun h => hxS (by rwa [mem_preimage, e] at h), e⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨(φ.symm z).2, hz⟩

end General

/-! ## 2. The holonomy of a circle of photons that develops onto `ℝP̃¹`, without the relation (N) -/

section NoRelation

universe u

/-- The region without cone point: if the pair is onto, `D` increasing, and a chart at the circle continues to all of `ℍ²_b`, the lifted holonomy is `δ`. -/
theorem eq_delta_of_full {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
    {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {j : HS 2 → M} (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hP : IsHypSidePair A Z H b E D) (hD : StrictMono D) (hs : Function.Surjective D) (hf : ∀ s, D (s + 1) = f (D s))
    (hj : HypExpDisc.IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, HypExpDisc.IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) : f = GTilde.delta ∧ H ∩ A.sing = ∅ := by
  obtain ⟨hinj, -, hsing, -⟩ := HypExpDisc.exp_disc hA hH hP hs hj h₀
  have hinv := HypDegreeHyperbolic.invariant hA hP hf hj h₀
  have h1 : lor f = 1 := by
    obtain ⟨σ, hσ⟩ := (HypExpDisc.isConnected_hyp b).nonempty
    refine HypExpDisc.lorentz_eq_of_eventually (σ := σ) ?_
    filter_upwards [(HypExpDisc.isOpen_hyp b).mem_nhds hσ] with τ hτ
    rw [one_smul]
    exact hinj ((HS.smul_mem_piece_iff _).2 hτ) hτ (hinv τ hτ)
  have hk : f ∈ GTilde.toPSL.ker := pslEquivLorentz.map_eq_one_iff.1 h1
  rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
  obtain ⟨n, rfl⟩ := hk
  refine ⟨?_, hsing⟩
  obtain ⟨t, ht⟩ := hs (D 0 + 1)
  have hE : E t = E 0 := hP.eq_of_bdPt_eq hA hj h₀ (HypExpDisc.bdPt_eq_iff.2 ⟨1, by rw [ht]; push_cast; ring⟩)
  obtain ⟨m, hm⟩ := (hP.fiber _ _).1 hE
  have h2 := HypDegreeHyperbolic.zpow_dev hf m 0
  rw [show (0 : ℝ) + m = t by linarith, ht, ← zpow_mul, GTilde.delta_zpow_apply] at h2
  have h3 : n * m = 1 := by have : (1 : ℝ) = ((n * m : ℤ) : ℝ) := by linarith
                            exact_mod_cast this.symm
  have h4 : 0 < n := by
    have h5 := hD (show (0 : ℝ) < 0 + 1 by norm_num)
    rw [hf, GTilde.delta_zpow_apply] at h5
    exact_mod_cast (by linarith : (0 : ℝ) < n)
  obtain rfl : n = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h3 with h | h <;> omega
  exact zpow_one _

/-- **The bound (F1), without (N)**, by induction on the number of singular points of `H`. `closure H` compact, cone angles `≤ 2π`; `(E, D)` a hyperbolic-side pair, `D` increasing and onto. Then `f = δ`, and `H` has no singular point or has one of cone angle `2π`; or `f y < δ y` for every `y`.
At a cone point of angle `θ` the re-cut composes `f` with a conjugate of `R̃(2π − θ)`. -/
theorem lt_delta_aux (b : Bool) (n : ℕ) : ∀ {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M}
    {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}, IsSingularHSSurface M A → H ∈ A.hypRegions b → IsCompact (closure H) →
    HypDegreeZero.AnglesLe A H → IsHypSidePair A Z H b E D → StrictMono D → Function.Surjective D → (∀ s, D (s + 1) = f (D s)) →
    (H ∩ A.sing).ncard = n →
    (f = GTilde.delta ∧ (H ∩ A.sing = ∅ ∨ ∃ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.coneAngle = 2 * π)) ∨
      ∀ y, f y < GTilde.delta y := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ A H Z E D f hA hH hcpt hang hP hD hs hf hn
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨a, ha, -⟩ : ∃ a, E a ∉ A.sing ∧ E a ≠ E 0 := (hP.eventually_regular hA 0).exists
  have hz : E a ∈ closure H := ConeRecutCircle.IsCircleRecut.mem_closure_of_pair hP a
  obtain ⟨N, k, hk⟩ := hP.side a
  have hzp : E a ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha)
  obtain ⟨e, he, hae⟩ := A.exists_chart ha
  rcases HypFirstCone.first_cone hA hH hcpt hz hzp ha he hae with ⟨j, hj, -, hnear⟩ | ⟨c, j, X, x, h⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨h1, h2⟩ := eq_delta_of_full hA hH hP hD hs hf hG ⟨a, W, k, hW, hWj⟩
    exact Or.inl ⟨h1, Or.inl h2⟩
  obtain ⟨L, _, C, hC, hθ⟩ := hang x h.mem_sing
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece h.mem_hyp)
  obtain ⟨ε, hε, hwid⟩ := HypDegreeZero.exists_width F (HypDegreeZero.eventually_mem_Z hP he hae h.near)
  obtain ⟨φ₀, a', a₁, b₁, b', t₁, t₂, hφ, h1, h2, h3, h4, h5, h6, h7, h8, hj, hi, U, A', η, hR⟩ :=
    h.exists_isConeRecut hA hH hC hθ F hε
  have S : ConeRecutCircle.IsCircleRecut A Z H b x F C.coneAngle a' a₁ b₁ b' t₁ t₂ j U A' η :=
    ⟨hA, h.mem_hyp, hH, h.mem_sing.1, hθ, h1, h2.1.trans h2.2, h3, h5, h6, by linarith, h7, by linarith, hj, hi,
      fun φ hφ' => hwid φ₀ φ hφ (by rw [abs_lt]; constructor <;> linarith [hφ'.1, hφ'.2, h2.1, h2.2])
        ((ConeRecut.pol_mem_bdPiece_iff F h.mem_hyp (by positivity) (by linarith) φ).2 rfl), hR⟩
  obtain ⟨hcpt', hang', hlt, -⟩ := HypDegreeHyperbolic.recut_keeps S hcpt h.mem_sing.2 hang
  obtain ⟨E', D', κ, h9, hP', hD', hf', -⟩ := S.exists_pair_of_strictMono hP hD hf
  have hs' := S.surjective_of_pair hP hs h9 hP'
  have hrec := ih _ (hn ▸ hlt) hR.isSingularHSSurface S.mem_hypRegions hcpt' hang' hP' hD' hs' hf' rfl
  rcases hθ.lt_or_eq with hlt' | heq
  · right
    intro y
    have hle : (κ * GTilde.rot (2 * π - C.coneAngle) * κ⁻¹ * f) y ≤ GTilde.delta y := by
      rcases hrec with ⟨h, -⟩ | h
      · rw [h]
      · exact (h y).le
    refine lt_of_lt_of_le ?_ hle
    have h10 : 0 < (2 * π - C.coneAngle) / (2 * π) := div_pos (by linarith) (by positivity)
    rw [GTilde.coe_mul_apply _ f, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
    conv_lhs => rw [← GTilde.apply_inv_apply κ (f y)]
    exact GTilde.strictMono κ (by linarith)
  · have hf'' : κ * GTilde.rot (2 * π - C.coneAngle) * κ⁻¹ * f = f := by
      rw [heq, sub_self, GTilde.rot_zero, mul_one, mul_inv_cancel, one_mul]
    rw [hf''] at hrec
    exact hrec.imp (fun h' => ⟨h'.1, Or.inr ⟨x, h.mem_sing, L, inferInstance, C, hC, heq⟩⟩) id

/-- **The types of the total momentum, without (N).** `A` a singular HS-surface, `H` a hyperbolic region of sign `b` with compact closure, whose singular points have cone angles `≤ 2π`; `(E, D)` a hyperbolic-side pair of a circle `Z`, `D` increasing (the canonical orientation), `f ∈ G̃` its lifted holonomy; singular points on `Z` are allowed. One of three:
`f` is hyperbolic or parabolic, with a fixed point, and `D` is not onto; `f` is elliptic, `0 < angle f < 2π`, and `D` is onto; `f = δ`, `D` is onto, and `H` has no singular point, or one of cone angle `2π`. -/
theorem types_of_pair {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}
    (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H)) (hang : HypDegreeZero.AnglesLe A H)
    (hP : IsHypSidePair A Z H b E D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) :
    ((GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f) ∧ (∃ y, f y = y) ∧ ¬ Function.Surjective D) ∨
      (GTilde.IsElliptic f ∧ (0 < GTilde.angle f ∧ GTilde.angle f < 2 * π) ∧ Function.Surjective D) ∨
      (f = GTilde.delta ∧ Function.Surjective D ∧
        (H ∩ A.sing = ∅ ∨ ∃ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.coneAngle = 2 * π)) := by
  by_cases hs : Function.Surjective D
  swap
  · obtain ⟨h1, h2⟩ := (BlackHole.hyperbolic_or_parabolic_iff hP hf).1 hs
    exact Or.inl ⟨h1, h2, hs⟩
  rcases lt_delta_aux b _ hA hH hcpt hang hP hD hs hf rfl with ⟨h1, h2⟩ | h1
  · exact Or.inr (Or.inr ⟨h1, hs, h2⟩)
  have h0 : ∀ y, y < f y := ConeRecutCircle.lt_apply_of_surjective hD hf hs
  have hell : GTilde.IsElliptic f := by
    by_contra hne
    obtain ⟨k, g, ⟨x, hx⟩, rfl⟩ := GTilde.exists_delta_zpow_mul_of_not_isElliptic hne
    have a1 := h0 x
    have a2 := h1 x
    rw [GTilde.coe_mul_apply, hx, GTilde.delta_zpow_apply] at a1 a2
    rw [GTilde.delta_apply] at a2
    have a3 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have a4 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have h2 : 0 < GTilde.tau f := CircleDeg1Lift.lt_translationNumber_of_forall_add_lt ((f : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous f) (z := 0)
    fun x => by rw [add_zero]; exact h0 x
  have h3 : GTilde.tau f < 1 := CircleDeg1Lift.translationNumber_lt_of_forall_lt_add ((f : CircleDeg1Liftˣ) : CircleDeg1Lift) (GTilde.continuous f) (z := 1)
    fun x => by have := h1 x; rwa [GTilde.delta_apply] at this
  refine Or.inr (Or.inl ⟨hell, ?_, hs⟩)
  rw [GTilde.angle_eq_two_pi_mul_tau]
  have hπ : (0 : ℝ) < 2 * π := by positivity
  exact ⟨by positivity, by nlinarith⟩

end NoRelation

/-! ## 3. The outcome, without (N) -/

section Outcome

universe u

/-- **« Σ has a hole beyond `C` »**: the de Sitter region `T` is an open disc with frontier `C` and exactly one BTZ-like point, future; or an open annulus without BTZ-like point, whose frontier is the disjoint union of `C` and one future extreme BTZ-like point `x`, `T ∪ {x}` being an open disc. -/
def EndsInFutureHole {M : Type u} [TopologicalSpace M] (A : SingularHSStructure M) (T C : Set M) : Prop :=
  (IsOpenDisk T ∧ frontier T = C ∧ (∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∧ ∀ x ∈ T, A.IsBTZLikeAt x → ExtLeafProduct.IsBTZOfSign A true x) ∨
    (IsOpenAnnulus T ∧ (∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∧ ∃ x, x ∉ T ∧ x ∉ C ∧ frontier T = insert x C ∧ IsOpenDisk (insert x T) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K ∧ K.HasType (.extremeBTZ true))

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H C : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}

/-- **The outcome column of Theorem G for a pair, without (N)**, both signs `b`, singular points on `C` allowed. `Σ` closed, connected, causal, `A.IsPositiveGlue`; the points of `S₂`, those of degree `2` over `dS²`, of non-trivial holonomy; `T` a de Sitter region adjacent to a hyperbolic region `H` of sign `b` along the circle of photons `C`;
`(E, D)` a pair of `C` from the side of `H`, `D` increasing, `f` its lifted holonomy. (i) If `f` is hyperbolic or parabolic, `T` ends in a hole of the sign `!b`, `H` is the only hyperbolic region of `Σ`, there is none of the other sign, and every de Sitter region ends in such a hole beside `H`.
(ii) If `Σ` has a hyperbolic region of the other sign, `f` is elliptic, `0 < angle f < 2π`, or `f = δ`, no cusp is in `closure H` (`H̄ = H`), and `H` has no singular point, or one of cone angle `2π`. No disc is assumed, nor (N). -/
theorem outcome_of_pair (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hT : T ∈ A.dsRegions)
    (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C) (hP : IsHypSidePair A C H b E D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) :
    (GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f → HolePicture A b T H C ∧ A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ ∀ T' ∈ A.dsRegions, ∃ C', HolePicture A b T' H C') ∧
      ((A.hypRegions (!b)).Nonempty → (GTilde.IsElliptic f ∧ 0 < GTilde.angle f ∧ GTilde.angle f < 2 * π) ∨
        (f = GTilde.delta ∧ hypCompletion A H = H ∧
          (H ∩ A.sing = ∅ ∨ ∃ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K ∧ K.coneAngle = 2 * π))) := by
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  have hcpt : IsCompact (closure H) := isClosed_closure.isCompact
  have hang := HypDegreeZero.anglesLe_of_isPositive hH (Or.inr hp)
  have key : ¬ Function.Surjective D → HolePicture A b T H C ∧ A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ ∀ T' ∈ A.dsRegions, ∃ C', HolePicture A b T' H C' := fun hs => by
    obtain ⟨-, h1, -⟩ := BlackHole.black_hole hS hp hT (fun x hx => hh x hx.2) hH hadj hP hs
    exact ⟨h1, BlackHole.whole_surface hS hp hT hh hH hadj hP hs⟩
  rcases types_of_pair hA hH hcpt hang hP hD hf with ⟨-, -, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact ⟨fun _ => key h3, fun ⟨K, hK⟩ => by rw [(key h3).2.2.1] at hK; exact absurd hK (notMem_empty _)⟩
  · exact ⟨fun h => h.elim (fun h => absurd h1 h.not_isElliptic) fun h => absurd h1 h.not_isElliptic, fun _ => Or.inl ⟨h1, h2⟩⟩
  · refine ⟨fun h => ?_, fun _ => Or.inr ⟨h1, (HypDegreeZero.isOpenDisk_of_surjective hA hH hcpt hang hP h2).2.2, h3⟩⟩
    have h4 : GTilde.toPSL f = 1 := by rw [h1, GTilde.toPSL_delta]
    exact h.elim (fun h => absurd h4 h.toPSL_ne_one) fun h => absurd h4 h.2

/-- A lifted holonomy of a circle of photons without singular point, for the charts of `A` (`GX.HasLiftedHolonomy`), is the one of a hyperbolic-side pair with `D` increasing. -/
theorem exists_pair_of_lifted (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hCc : ∃ x ∈ A.photonPart, C = connectedComponentIn A.photonPart x)
    (hCi : IsCircle C) (hns : ∀ z ∈ C, z ∉ A.sing) (hCH : C ⊆ closure H) (hC : A.IsRegPhotonCircle (AnnulusFullTurn.regSet A C))
    (hf : @HasLiftedHolonomy _ _ hC.rp1 f) : ∃ (E : ℝ → M) (D : ℝ → ℝ), IsHypSidePair A C H b E D ∧ StrictMono D ∧ ∀ s, D (s + 1) = f (D s) := by
  obtain ⟨E, D, h1, h2, h3, h4, h5⟩ := hf
  obtain ⟨z₀, hz₀, rfl⟩ := hCc
  exact ⟨_, D, (HypDegreeZero.isDev_iff_isHypSidePair hA hH hz₀ hCi hns hCH).1 ⟨hC, h1, h2, h4⟩, h3, h5⟩

/-- **The same on the charts of `A`, without (N)**: `C` a circle of photons without singular point, `f` a lifted holonomy of its `ℝP¹`-structure from the hyperbolic side (`GX.HasLiftedHolonomy`), as in `GX.TheoremGData`. -/
theorem outcome_of_lifted (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hh : ∀ x ∈ sTwo A, HasHolonomyAt A x) (hT : T ∈ A.dsRegions)
    (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H C) (hns : ∀ z ∈ C, z ∉ A.sing) (hC : A.IsRegPhotonCircle (AnnulusFullTurn.regSet A C))
    (hf : @HasLiftedHolonomy _ _ hC.rp1 f) :
    (GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f → HolePicture A b T H C ∧ A.hypRegions b = {H} ∧ A.hypRegions (!b) = ∅ ∧ ∀ T' ∈ A.dsRegions, ∃ C', HolePicture A b T' H C') ∧
      ((A.hypRegions (!b)).Nonempty → (GTilde.IsElliptic f ∧ 0 < GTilde.angle f ∧ GTilde.angle f < 2 * π) ∨
        (f = GTilde.delta ∧ hypCompletion A H = H ∧
          (H ∩ A.sing = ∅ ∨ ∃ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K ∧ K.coneAngle = 2 * π))) := by
  obtain ⟨E, D, hP, hD, hf'⟩ := exists_pair_of_lifted hS.isSingularHSSurface hH hadj.component hadj.circle hns (fun z hz => (hadj.subset hz).2) hC hf
  exact outcome_of_pair hS hp hh hT hH hadj hP hD hf'

/-- Conversely, a pair, for a circle without singular point, gives a lifted holonomy, `f` or `f⁻¹` according to the sense of `D`. -/
theorem lifted_of_pair (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hCc : ∃ x ∈ A.photonPart, C = connectedComponentIn A.photonPart x)
    (hCi : IsCircle C) (hns : ∀ z ∈ C, z ∉ A.sing) (hCH : C ⊆ closure H) (hP : IsHypSidePair A C H b E D) (hf : ∀ s, D (s + 1) = f (D s)) :
    ∃ hC : A.IsRegPhotonCircle (AnnulusFullTurn.regSet A C), @HasLiftedHolonomy _ _ hC.rp1 f ∨ @HasLiftedHolonomy _ _ hC.rp1 f⁻¹ := by
  obtain ⟨z₀, hz₀, rfl⟩ := hCc
  have hE : ∀ s, E s ∈ connectedComponentIn A.photonPart z₀ := fun s => hP.range ▸ mem_range_self s
  exact HypDegreeHyperbolic.hasLiftedHolonomy_of_isDev ((HypDegreeZero.isDev_iff_isHypSidePair hA hH hz₀ hCi hns hCH
    (E := fun s => ⟨⟨E s, hns _ (hE s)⟩, hE s⟩)).2 hP) (ConeRecutCircle.strictMono_or_strictAnti hP) hf

end Outcome

namespace TheoremGData

variable {M : Type*} [TopologicalSpace M] (G : TheoremGData M)

/-! ## 4. `D₋` without its cusps is a past hyperbolic region -/

theorem surface : IsClosedCausalHSSurface G.A := Thierry.surface_of_sphere G.isSingular G.causal G.sphere

/-- The cusps of the family. -/
def cusps : Set M := {x | ∃ j, G.kind j = .cusp ∧ G.pts j = x}

/-- **The past hyperbolic region of Theorem G**: `D₋`, without the cusps of the family. `GX.TheoremGData` does not say that a cusp is not in `D₋`; without cusp in `D₋` this is `D₋` (`pastRegion_eq`). -/
def pastRegion : Set M := G.dMinus \ G.cusps

theorem finite_cusps : G.cusps.Finite := (finite_range G.pts).subset fun _ ⟨j, _, h⟩ => ⟨j, h⟩

theorem cusps_subset_photonPart : G.cusps ⊆ G.A.photonPart := by
  rintro _ ⟨j, hj, rfl⟩; exact (G.cusp j hj).mem_photonPart

theorem pts_mem (j : Fin G.a) : G.pts j ∈ G.A.sing ∧ G.pts j ∈ closure G.dMinus := by
  have : G.pts j ∈ G.A.sing ∩ closure G.dMinus := by rw [G.sing_eq]; exact ⟨j, rfl⟩
  exact this

/-- If no cusp of the family is in `D₋`, in particular if there is none, the region is `D₋`. -/
theorem pastRegion_eq (h : ∀ j, G.kind j = .cusp → G.pts j ∉ G.dMinus) : G.pastRegion = G.dMinus :=
  sdiff_eq_left.2 (disjoint_left.2 fun _ hx ⟨j, hj, he⟩ => h j hj (he ▸ hx))

theorem isOpen_pastRegion : IsOpen G.pastRegion := by
  haveI := G.isSingular.1.t2Space
  exact G.isOpen_dMinus.sdiff G.finite_cusps.isClosed

theorem regular_mem {x : M} (hx : x ∈ G.dMinus) (hs : x ∉ G.A.sing) : x ∈ G.pastRegion ∧ x ∈ G.A.regPiece .hypMinus :=
  ⟨⟨hx, fun ⟨j, _, h⟩ => hs (h ▸ (G.pts_mem j).1)⟩, (G.A.mem_regPiece_iff_regRegion ⟨x, hs⟩ _).2 (G.past ⟨x, hs⟩ hx)⟩

theorem pastRegion_subset : G.pastRegion ⊆ G.A.hypPart false := by
  rintro x ⟨hx, hc⟩
  by_cases hs : x ∈ G.A.sing
  · obtain ⟨j, rfl⟩ : x ∈ range G.pts := G.sing_eq ▸ ⟨hs, subset_closure hx⟩
    cases hk : G.kind j with
    | cusp => exact absurd ⟨j, hk, rfl⟩ hc
    | cone θ =>
      obtain ⟨L, _, C, hC, hq, -, -⟩ := (G.cone j θ hk).2
      obtain ⟨b, hb⟩ := PhotonSides.region_eq_hypPiece_iff.2 hq
      have hm : G.pts j ∈ G.A.hypPart b := Or.inr ⟨L, inferInstance, C, hC, HS.mem_piece_iff_region.2 hb⟩
      cases b
      · exact hm
      · exfalso
        obtain ⟨y, hy, hys⟩ := exists_regular_of_isOpen G.isSingular (G.isOpen_dMinus.inter (G.A.isOpen_hypPart true)) ⟨_, hx, hm⟩
        exact disjoint_left.1 G.A.disjoint_hypPart hy.2 (Or.inl (G.regular_mem hy.1 hys).2)
  · exact Or.inl (G.regular_mem hx hs).2

/-- **`C₋` in `Σ`.** -/
def circle : Set M := Subtype.val '' G.cMinus

theorem circle_regular {z : M} (hz : z ∈ G.circle) : z ∉ G.A.sing := by
  obtain ⟨x, -, rfl⟩ := hz; exact x.2

theorem regSet_circle : AnnulusFullTurn.regSet G.A G.circle = G.cMinus := by
  ext x
  exact ⟨fun ⟨y, hy, h⟩ => Subtype.val_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩

theorem isCircle_circle : IsCircle G.circle := by
  letI := G.A.regChartedSpace
  obtain ⟨φ⟩ := G.photon.isCircle
  exact ⟨(AnnulusFullTurn.regSetHomeo fun _ => G.circle_regular).symm.trans ((Homeomorph.setCongr G.regSet_circle).trans φ)⟩

theorem circle_subset_photonPart : G.circle ⊆ G.A.photonPart := by
  rintro _ ⟨x, hx, rfl⟩
  exact AnnulusFullTurn.mem_photonPart_of_regPiece (b := false) ((G.A.mem_regPiece_iff_regRegion x _).2 (G.pastPhotons x hx))

theorem circle_nonempty : G.circle.Nonempty := by
  obtain ⟨φ⟩ := G.isCircle_circle; exact ⟨_, (φ.symm 1).2⟩

theorem circle_subset_closure : G.circle ⊆ closure G.pastRegion := by
  rintro _ ⟨x, hx, rfl⟩
  refine mem_closure_iff_nhds.2 fun U hU => ?_
  obtain ⟨y, ⟨hyU, hys⟩, hyD⟩ := mem_closure_iff_nhds.1 (G.adjacent x hx) _ (inter_mem hU (G.A.isOpen_compl_sing.mem_nhds x.2))
  exact ⟨y, hyU, (G.regular_mem hyD hys).1⟩

/-- **`D₋`, without its cusps, is a past hyperbolic region of `Σ`** (l.1875–1877): a component of `ℍ²₋(Σ)`. -/
theorem pastRegion_mem : G.pastRegion ∈ G.A.hypRegions false := by
  obtain ⟨z, hz⟩ := G.circle_nonempty
  obtain ⟨x, hx⟩ : G.pastRegion.Nonempty := closure_nonempty_iff.1 ⟨z, G.circle_subset_closure hz⟩
  have hxP := G.pastRegion_subset hx
  refine ⟨x, hxP, subset_antisymm (IsPreconnected.subset_connectedComponentIn ?_ hx G.pastRegion_subset) ?_⟩
  · have := G.disc.isPreconnected_diff G.finite_cusps.countable
    rwa [show (G.dMinus ∪ {x | ∃ j, G.kind j = .cusp ∧ G.pts j = x}) \ G.cusps = G.pastRegion from union_sdiff_right] at this
  · refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset G.isOpen_pastRegion ⟨x, mem_connectedComponentIn hxP, hx⟩ ?_
    rintro y ⟨hy, hy'⟩
    have hyP := connectedComponentIn_subset _ _ hy'
    have hyc := closure_mono sdiff_subset hy
    have hno : y ∉ G.A.photonPart := fun h => h (Or.inl (Or.inr hyP))
    refine ⟨?_, fun h => hno (G.cusps_subset_photonPart h)⟩
    by_cases hs : y ∈ G.A.sing
    · obtain ⟨j, rfl⟩ : y ∈ range G.pts := G.sing_eq ▸ ⟨hs, hyc⟩
      cases hk : G.kind j with
      | cusp => exact absurd (G.cusp j hk).mem_photonPart hno
      | cone θ => exact (G.cone j θ hk).1
    · exact G.maximal ⟨y, hs⟩ hyc ((G.A.mem_regPiece_iff_regRegion ⟨y, hs⟩ _).1 (hyP.resolve_right fun h => hs (G.A.singPiece_subset_sing _ h)))

/-! ## 5. The de Sitter region beside `C₋` -/

/-- **« The de Sitter region adjacent to `D₋` along `C₋` »**: there is one, and only one de Sitter region has a point of `C₋` in its closure. -/
theorem exists_adjacent : ∃ T ∈ G.A.dsRegions, IsAdjacentAlong G.A T G.pastRegion G.circle ∧
    ∀ T' ∈ G.A.dsRegions, (G.circle ∩ closure T').Nonempty → T' = T := by
  have hhd := not_highDegree_of_isCausal G.causal
  obtain ⟨z, hz⟩ := G.circle_nonempty
  obtain ⟨h1, h2⟩ := HypDegreeLightlike.photonCircle_eq_component G.isSingular hhd G.circle_subset_photonPart G.isCircle_circle hz
  obtain ⟨b, T, H, hS⟩ := component_sides G.isSingular hhd h2
  obtain ⟨-, rfl⟩ := hS.hyp_unique false _ G.pastRegion_mem ⟨z, hz, G.circle_subset_closure hz⟩
  exact ⟨T, hS.mem_ds, ⟨⟨z, G.circle_subset_photonPart hz, h1⟩, G.isCircle_circle, subset_inter hS.closure_ds hS.closure_hyp⟩, hS.ds_unique⟩

/-- **`P_in` hyperbolic or parabolic: `C₋` is of degree `0`** (l.705–710), on the charts of `A`: `end_hyperbolic`, `end_parabolic`. Here (N) and the positivity are used. -/
theorem circleOfDegreeZero (h : GTilde.IsHyperbolic G.hol ∨ GTilde.IsParabolic G.hol) : AnnulusFullTurn.CircleOfDegreeZero G.A G.circle := by
  have h0 : GTilde.HasDegree G.hol 0 := h.elim (fun h => (G.end_hyperbolic h G.hasLiftedHolonomy).1) fun h => (G.end_parabolic h G.hasLiftedHolonomy).1
  unfold AnnulusFullTurn.CircleOfDegreeZero
  rw [G.regSet_circle]
  exact ⟨G.photon, G.hol, G.hasLiftedHolonomy, GTilde.hasDegree_zero_iff.1 h0⟩

/-- **The types of `P_in`** in Theorem G, with (N): hyperbolic, parabolic, elliptic, or trivial, and then `D̄₋` has no singularity and `P_in` is `δ`. -/
theorem hol_cases : (GTilde.IsHyperbolic G.hol ∨ GTilde.IsParabolic G.hol) ∨ GTilde.IsElliptic G.hol ∨ (G.a = 0 ∧ G.hol = GTilde.delta) := by
  rcases PSL2.trichotomy (GTilde.toPSL G.hol) with h | h | h | h
  · refine Or.inr (Or.inr ?_)
    have ha : G.a = 0 := by
      by_contra ha
      have hk : G.hol ∈ GTilde.toPSL.ker := h
      rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
      obtain ⟨n, hn⟩ := hk
      letI := G.photon.rp1
      haveI := G.photon.rp1_hasGroupoid
      obtain ⟨h1, h2, -⟩ := funnel_F4_wide (Nat.one_le_iff_ne_zero.2 ha) G.kind_isPositive G.isLift G.relationN G.hasLiftedHolonomy.lt_apply (Or.inr h)
      rw [← hn, GTilde.delta_zpow_eq_rot, GTilde.tau_rot, mul_div_cancel_left₀ _ (by positivity : (2 * π : ℝ) ≠ 0)] at h1 h2
      have h1' : 0 < n := by exact_mod_cast h1
      have h2' : n < 1 := by exact_mod_cast h2
      omega
    refine ⟨ha, ?_⟩
    have hN := G.relationN
    rw [RelationN, show List.ofFn G.P = [] from List.ofFn_eq_nil_iff.2 ha, List.prod_nil, mul_one, ha] at hN
    simpa using hN
  · exact Or.inr (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl h)

/-! ## 6. Theorem G, the outcome column -/

/-- The hyperbolic-side pair of `C₋` with lifted holonomy `P_in`. -/
theorem exists_pair (hT : ∃ T ∈ G.A.dsRegions, IsAdjacentAlong G.A T G.pastRegion G.circle) :
    ∃ (E : ℝ → M) (D : ℝ → ℝ), IsHypSidePair G.A G.circle G.pastRegion false E D ∧ StrictMono D ∧ ∀ s, D (s + 1) = G.hol (D s) := by
  obtain ⟨T, -, hadj⟩ := hT
  have key : ∀ (S : Set G.A.regOpens) (hS : S = G.cMinus), ∃ h : G.A.IsRegPhotonCircle S, @HasLiftedHolonomy S _ h.rp1 G.hol := by
    rintro _ rfl; exact ⟨G.photon, G.hasLiftedHolonomy⟩
  obtain ⟨hC, hf⟩ := key _ G.regSet_circle
  exact exists_pair_of_lifted G.isSingular G.pastRegion_mem hadj.component hadj.circle (fun _ => G.circle_regular) G.circle_subset_closure hC hf

/-- **Theorem G, the outcome column, hyperbolic and parabolic rows** (N5, `NOTES-3+1.md:470–478`). `G : GX.TheoremGData M`, which carries the relation (N) and the lifted local holonomies as named hypotheses, not used in this proof; added hypothesis `hh`: the points of `Σ` of degree `2` over `dS²` have non-trivial holonomy.
If `P_in` is hyperbolic or parabolic, the de Sitter region `T` adjacent to `D₋` along `C₋`, the only one with a point of `C₋` in its closure, ends in a future hole: a disc with one future BTZ-like point, or an annulus that ends at one future extreme BTZ-like point. `Σ` has no future hyperbolic region, `D₋` (without its cusps) is the only past one, and every de Sitter region
of `Σ` ends in a future hole beside it. Tachyons in `T` are allowed. -/
theorem outcome (hh : ∀ x ∈ sTwo G.A, HasHolonomyAt G.A x) (hin : GTilde.IsHyperbolic G.hol ∨ GTilde.IsParabolic G.hol) :
    ∃ T ∈ G.A.dsRegions, IsAdjacentAlong G.A T G.pastRegion G.circle ∧ (∀ T' ∈ G.A.dsRegions, (G.circle ∩ closure T').Nonempty → T' = T) ∧
      EndsInFutureHole G.A T G.circle ∧ G.A.hypRegions true = ∅ ∧ G.A.hypRegions false = {G.pastRegion} ∧
      ∀ T' ∈ G.A.dsRegions, ∃ C', IsAdjacentAlong G.A T' G.pastRegion C' ∧ EndsInFutureHole G.A T' C' := by
  obtain ⟨T, hT, hadj, hu⟩ := G.exists_adjacent
  obtain ⟨E, D, hP, hD, hf⟩ := G.exists_pair ⟨T, hT, hadj⟩
  obtain ⟨h1, h2, h3, h4⟩ := (outcome_of_pair G.surface G.positive hh hT G.pastRegion_mem hadj hP hD hf).1 hin
  exact ⟨T, hT, hadj, hu, h1.hole, h3, h2, fun T' hT' => (h4 T' hT').imp fun _ h => ⟨h.adj, h.hole⟩⟩

/-- The same for the region beside `D₋` alone: the condition on the holonomies is asked only of the points of `T`. `T` reaches no other hyperbolic region, of either sign. -/
theorem outcome_adjacent {T : Set M} (hT : T ∈ G.A.dsRegions) (hadj : IsAdjacentAlong G.A T G.pastRegion G.circle) (hh : ∀ x ∈ T ∩ sTwo G.A, HasHolonomyAt G.A x)
    (hin : GTilde.IsHyperbolic G.hol ∨ GTilde.IsParabolic G.hol) :
    EndsInFutureHole G.A T G.circle ∧ ∀ b, ∀ H ∈ G.A.hypRegions b, (closure T ∩ closure H).Nonempty → b = false ∧ H = G.pastRegion := by
  obtain ⟨-, h1, h2, -⟩ := BlackHole.black_hole_of_circleOfDegreeZero G.surface G.positive hT hh G.pastRegion_mem hadj (fun _ => G.circle_regular) (G.circleOfDegreeZero hin)
  exact ⟨h1.hole, h2⟩

/-- **Conjecture G of N4, corrected** (`NOTES-3+1.md:381–391`, `:498–499`). `G : GX.TheoremGData M`, with (N) carried, and `hh`: the points of `Σ` of degree `2` over `dS²` have non-trivial holonomy. If `Σ` has a future hyperbolic region, `P_in` is elliptic, of angle in `]0, 2π[`; or `D̄₋` has no singularity, `a = 0`, and `P_in` is trivial, lifted to `δ`.
Both occur: `instance_cone`, `instance_vacuum`. -/
theorem of_future (hh : ∀ x ∈ sTwo G.A, HasHolonomyAt G.A x) (hF : (G.A.hypRegions true).Nonempty) :
    (GTilde.IsElliptic G.hol ∧ 0 < GTilde.angle G.hol ∧ GTilde.angle G.hol < 2 * π) ∨ (G.a = 0 ∧ G.hol = GTilde.delta) := by
  obtain ⟨T, hT, hadj, -⟩ := G.exists_adjacent
  obtain ⟨E, D, hP, hD, hf⟩ := G.exists_pair ⟨T, hT, hadj⟩
  rcases (outcome_of_pair G.surface G.positive hh hT G.pastRegion_mem hadj hP hD hf).2 hF with h | ⟨h, -⟩
  · exact Or.inl h
  · rcases G.hol_cases with h' | h' | h'
    · have h4 : GTilde.toPSL G.hol = 1 := by rw [h, GTilde.toPSL_delta]
      exact h'.elim (fun h' => absurd h4 h'.toPSL_ne_one) fun h' => absurd h4 h'.2
    · exact absurd h' (GTilde.not_isElliptic_of_toPSL_eq_one (by rw [h, GTilde.toPSL_delta]))
    · exact Or.inr h'

end TheoremGData

/-! ## 7. The sphere of two photons is not a `GX.TheoremGData` -/

namespace PhotonPair.PhotonTriangle

variable (T : PhotonTriangle)

/-- **The sphere of two photons has no circle of photons without singular point**: its photons are one circle, which goes through the light-like points `v₁`, `v₂`. -/
theorem no_regular_circle (C : Set T.double.regOpens) : ¬ T.double.IsRegPhotonCircle C := by
  intro hC
  letI := T.double.regChartedSpace
  haveI := T.double.hasGroupoid_reg
  have hhd := not_highDegree_of_isCausal T.surface.isCausal
  have hreg : AnnulusFullTurn.regSet T.double (Subtype.val '' C) = C := by
    ext x; exact ⟨fun ⟨y, hy, h⟩ => Subtype.val_injective h ▸ hy, fun h => ⟨x, h, rfl⟩⟩
  have hsub : Subtype.val '' C ⊆ T.double.photonPart := by
    rintro _ ⟨x, hx, rfl⟩; exact (T.double.mem_photonPart_iff_isPhoton x).2 (hC.isPhoton x hx)
  obtain ⟨φ⟩ := hC.isCircle
  have hc : IsCircle (Subtype.val '' C : Set Dbl) :=
    ⟨(AnnulusFullTurn.regSetHomeo (by rintro _ ⟨x, -, rfl⟩; exact x.2)).symm.trans ((Homeomorph.setCongr hreg).trans φ)⟩
  have hz : ((φ.symm 1 : C) : Dbl) ∈ Subtype.val '' C := ⟨_, (φ.symm 1).2, rfl⟩
  have h1 := T.eq_photons_of_component ⟨_, hsub hz, (HypDegreeLightlike.photonCircle_eq_component T.isSingularHSSurface hhd hsub hc hz).1⟩
  obtain ⟨x, -, hx⟩ : vertex 1 ∈ Subtype.val '' C := h1 ▸ (T.vertex_mem_photons_iff 1).2 (by decide)
  exact x.2 (hx ▸ ⟨1, rfl⟩)

/-- **The sphere of two photons is not an instance of Theorem G**: no `GX.TheoremGData` has it for `Σ`. -/
theorem ne_double (G : TheoremGData Dbl) : G.A ≠ T.double := by
  intro h
  have := G.photon
  revert this
  generalize G.cMinus = C
  revert C
  rw [h]
  exact fun C => T.no_regular_circle C

/-- **Which hypotheses exclude it, and what is true of it.** It is closed, connected, causal, positive, without point of degree `2` over `dS²` of trivial holonomy. What excludes it is the field `photon` (`C₋ ⊆ Σ ∖ 𝒮`), whatever `C₋` is; and, apart from it, `sing_eq` with `cone` and `cusp`: `v₁`, `v₂` are in `𝒮 ∩ closure D₋`, `D₋ = ℍ²₋(Σ)`, and are neither cone points nor cusps.
The circle of photons, read from the side of `D₋`, has the lifted holonomy `δ`: a trivial `P_in`, and no singularity in `D₋`. There is no future hyperbolic region, and the de Sitter region ends in a future hole. So `outcome_of_pair`, whose hypotheses it satisfies, says nothing of it: the premises of its two implications are both false;
what fails is their converse: a trivial `P_in` does not give a future hyperbolic region, and a hole does not give a hyperbolic or parabolic `P_in`. -/
theorem outside : (IsClosedCausalHSSurface T.double ∧ T.double.IsPositiveGlue ∧ (∀ x ∈ sTwo T.double, HasHolonomyAt T.double x) ∧ IsAdjacentAlong T.double T.D T.H T.photons) ∧
    (∀ C, ¬ T.double.IsRegPhotonCircle C) ∧
    (∀ i, i ≠ 0 → vertex i ∈ T.double.sing ∩ closure T.H ∧ (∀ θ, ¬ T.double.IsConePoint (vertex i) θ) ∧ ¬ T.double.IsCuspPoint (vertex i)) ∧
    (T.H ∈ T.double.hypRegions false ∧ T.H ∩ T.double.sing = ∅ ∧
      ∃ E, IsHypSidePair T.double T.photons T.H false E id ∧ ∀ s : ℝ, id (s + 1) = GTilde.delta (id s)) ∧
    T.double.hypRegions true = ∅ ∧ T.double.dsRegions = {T.D} ∧ EndsInFutureHole T.double T.D T.photons := by
  obtain ⟨p1, p2, -, -⟩ := T.picture
  refine ⟨⟨T.surface, T.isPositiveGlue, T.holonomy, p2.adj⟩, T.no_regular_circle, fun i hi => ?_, ⟨by rw [T.hypRegions_eq.1]; rfl, disjoint_iff_inter_eq_empty.1 T.whole_plane.regular, _, T.circ_pair, fun s => (GTilde.delta_apply s).symm⟩, T.hypRegions_eq.2, p1, p2.hole⟩
  obtain ⟨L, _, C, hC, hpt, hty, -⟩ := T.isApexLink hi
  have hph : vertex i ∈ T.photons := (T.vertex_mem_photons_iff i).2 hi
  have hphP : vertex i ∈ T.double.photonPart := T.photonPart_eq ▸ hph
  refine ⟨⟨⟨i, rfl⟩, (p2.adj.subset hph).2⟩, ?_, ?_⟩
  · rintro θ ⟨L', _, C', hC', hq, -⟩
    have := hC'.mem_photonPart_iff_minkQ.1 hphP
    exact hq.ne this
  · rintro ⟨L', _, C', b, hC', hty'⟩
    have := hC.linkType_eq hC'
    rw [GammaLinkCircle.hasType_iff.1 hty, GammaLinkCircle.hasType_iff.1 hty'] at this
    exact absurd this (by simp)

end PhotonPair.PhotonTriangle

/-! ## 8. Filling the hypotheses -/

section Fill

variable {M : Type*} [TopologicalSpace M]

/-- **A `GX.TheoremGData` from a past hyperbolic region** `H` and a circle of photons `C` without singular point in `closure H`: the fields on `D₋ = H` and `C₋ = C` follow from « `H` is a component of `ℍ²₋(Σ)` » and « the photons of `C` are past ». -/
def TheoremGData.ofRegion (A : SingularHSStructure M) (hA : IsSingularHSSurface M A) (hs : Nonempty (M ≃ₜ Sph2)) (hp : A.IsPositiveGlue) (hc : A.IsCausal)
    {H C : Set M} (hH : H ∈ A.hypRegions false) (hC : A.IsRegPhotonCircle (AnnulusFullTurn.regSet A C)) (hsign : C ⊆ bdPart A false) (hCH : C ⊆ closure H)
    {a : ℕ} (pts : Fin a → M) (hinj : Function.Injective pts) (kind : Fin a → SingKind) (hsing : A.sing ∩ closure H = range pts)
    (hcone : ∀ j θ, kind j = .cone θ → pts j ∈ H ∧ A.IsConePoint (pts j) θ) (hcusp : ∀ j, kind j = .cusp → A.IsCuspPoint (pts j))
    (hdisc : IsOpenDisc (H ∪ {x | ∃ j, kind j = .cusp ∧ pts j = x})) (P : Fin a → GTilde) (hlift : ∀ j, (kind j).IsLift (P j)) (hol : GTilde)
    (hhol : @HasLiftedHolonomy _ _ hC.rp1 hol) (hN : RelationN hol P) : TheoremGData M where
  A := A
  isSingular := hA
  sphere := hs
  positive := hp
  causal := hc
  dMinus := H
  isOpen_dMinus := hA.isOpen_of_mem_hypRegions hH
  past x hx := (A.mem_regPiece_iff_regRegion x _).1 ((hypRegions_subset hH hx).resolve_right fun h => x.2 (A.singPiece_subset_sing _ h))
  maximal x hx hr := by
    have hxP : (x : M) ∈ A.hypPart false := Or.inl ((A.mem_regPiece_iff_regRegion x _).2 hr)
    haveI := hA.1.locallyConnectedSpace
    obtain ⟨y, hy, rfl⟩ := hH
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hx _ (A.isOpen_hypPart false).connectedComponentIn (mem_connectedComponentIn hxP)
    rw [connectedComponentIn_eq hz2, ← connectedComponentIn_eq hz1]
    exact mem_connectedComponentIn hxP
  cMinus := AnnulusFullTurn.regSet A C
  photon := hC
  pastPhotons x hx := (A.mem_regPiece_iff_regRegion x _).1 ((hsign hx).resolve_right fun h => x.2 (A.singPiece_subset_sing _ h))
  adjacent x hx := hCH hx
  a := a
  pts := pts
  pts_injective := hinj
  kind := kind
  sing_eq := hsing
  cone := hcone
  cusp := hcusp
  disc := hdisc
  P := P
  isLift := hlift
  hol := hol
  hasLiftedHolonomy := hhol
  relationN := hN

theorem isOpenDisc_of_isOpenDisk {U : Set M} (h : IsOpenDisk U) : IsOpenDisc U := by
  obtain ⟨-, ⟨φ⟩⟩ := h
  exact ⟨1, one_pos, ⟨(φ.trans Vacuum.cRepr.toHomeomorph.symm).trans Homeomorph.unitBall⟩⟩

end Fill

/-! ### 8.1. Two elements of order two -/

section HalfTurns

/-- An element `P ∈ G̃` with `P² = δ` moves every point by more than `0` and less than `1`. -/
theorem between_of_sq {P : GTilde} (h : P * P = GTilde.delta) (y : ℝ) : y < P y ∧ P y < y + 1 := by
  have h2 : P (P y) = y + 1 := by rw [← GTilde.coe_mul_apply, h, GTilde.delta_apply]
  constructor
  · by_contra hle
    have := (GTilde.strictMono P).monotone (not_lt.1 hle)
    linarith [not_lt.1 hle]
  · by_contra hle
    have h1 := (GTilde.strictMono P).monotone (not_lt.1 hle)
    have h3 := GTilde.map_add_int P y 1
    rw [Int.cast_one] at h3
    linarith [not_lt.1 hle]

/-- **An element of order two of `SO₀(1,2)` is lifted by a conjugate of `R̃(π)`**, of square `δ`. -/
theorem exists_half {a : Causal.Flat.lorentz 2} (ha : a * a = 1) (ha1 : a ≠ 1) : ∃ P : GTilde, lor P = a ∧ P * P = GTilde.delta ∧ GTilde.IsRotLift π P := by
  obtain ⟨Q, hQ⟩ := ConeRecutCircle.lor_surjective a
  have hd : ∀ n : ℤ, lor (GTilde.delta ^ n) = 1 := fun n => by
    rw [lor, GTilde.toPSL_delta_zpow]; exact map_one _
  have hk : Q * Q ∈ GTilde.toPSL.ker := by
    have : lor (Q * Q) = 1 := by rw [lor_mul, hQ, ha]
    exact pslEquivLorentz.map_eq_one_iff.1 this
  rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
  obtain ⟨n, hn⟩ := hk
  have hcomm : ∀ m : ℤ, Q * GTilde.delta ^ m = GTilde.delta ^ m * Q := fun m => Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center m) Q
  have hsq : ∀ m : ℤ, (GTilde.delta ^ (-m) * Q) * (GTilde.delta ^ (-m) * Q) = GTilde.delta ^ (n - 2 * m) := fun m => by
    rw [mul_assoc, ← mul_assoc Q, hcomm, mul_assoc, ← hn, ← zpow_add, ← zpow_add]; congr 1; ring
  have hodd : ∃ m, n = 2 * m + 1 := by
    rcases Int.even_or_odd' n with ⟨m, h | h⟩
    · exfalso
      have h1 := hsq m
      rw [h, sub_self, zpow_zero] at h1
      set g := GTilde.delta ^ (-m) * Q with hg
      have h2 : g = 1 := GTilde.ext' fun y => by
        have h3 : g (g y) = y := by rw [← GTilde.coe_mul_apply, h1, GTilde.one_apply]
        rw [GTilde.one_apply]
        rcases lt_trichotomy (g y) y with h4 | h4 | h4
        · have := GTilde.strictMono g h4; linarith
        · exact h4
        · have := GTilde.strictMono g h4; linarith
      apply ha1
      have : lor g = 1 := by rw [h2, lor, map_one, map_one]
      rwa [hg, lor_mul, hd, one_mul, hQ] at this
    · exact ⟨m, h⟩
  obtain ⟨m, rfl⟩ := hodd
  have hP : (GTilde.delta ^ (-m) * Q) * (GTilde.delta ^ (-m) * Q) = GTilde.delta := by rw [hsq]; simp
  refine ⟨GTilde.delta ^ (-m) * Q, by rw [lor_mul, hd, one_mul, hQ], hP, ?_⟩
  set P := GTilde.delta ^ (-m) * Q
  have hell : GTilde.IsElliptic P := by
    by_contra hne
    obtain ⟨k, g, ⟨x, hx⟩, hk⟩ := GTilde.exists_delta_zpow_mul_of_not_isElliptic hne
    obtain ⟨h1, h2⟩ := between_of_sq hP x
    rw [hk, GTilde.coe_mul_apply, hx, GTilde.delta_zpow_apply] at h1 h2
    have a3 : 0 < k := by exact_mod_cast (by linarith : (0 : ℝ) < k)
    have a4 : k < 1 := by exact_mod_cast (by linarith : (k : ℝ) < 1)
    omega
  have hr := GTilde.isRotLift_angle (Or.inl hell)
  have hang : GTilde.angle P = π := by
    obtain ⟨h, hh⟩ := hr
    have h1 : h * GTilde.rot (GTilde.angle P + GTilde.angle P) * h⁻¹ = GTilde.delta := by
      rw [GTilde.rot_add, ← hP]; conv_rhs => rw [hh]
      group
    have h2 := congrArg GTilde.angle h1
    rw [GTilde.angle_conj, GTilde.angle_rot, GTilde.angle_delta] at h2
    linarith
  rwa [hang] at hr

/-- **The relation (N) for two half-turns**: if `f ∈ G̃` has a fixed point and lies over a product `a b` of two elements of order two, `f = δ⁻¹ P₁ P₂` with `P₁`, `P₂` conjugates of `R̃(π)` over `a`, `b`. -/
theorem relationN_of_half {f : GTilde} {a b : Causal.Flat.lorentz 2} (hfix : ∃ y, f y = y) (hf : lor f = a * b) (ha : a * a = 1) (ha1 : a ≠ 1)
    (hb : b * b = 1) (hb1 : b ≠ 1) : ∃ P : Fin 2 → GTilde, (∀ j, GTilde.IsRotLift π (P j)) ∧ lor (P 0) = a ∧ lor (P 1) = b ∧ RelationN f P := by
  obtain ⟨P, h1, h2, h3⟩ := exists_half ha ha1
  obtain ⟨Q, k1, k2, k3⟩ := exists_half hb hb1
  obtain ⟨y, hy⟩ := hfix
  have hk : (P * Q)⁻¹ * f ∈ GTilde.toPSL.ker := by
    have : lor ((P * Q)⁻¹ * f) = 1 := by rw [lor_mul, lor_inv, lor_mul, h1, k1, hf, inv_mul_cancel]
    exact pslEquivLorentz.map_eq_one_iff.1 this
  rw [GTilde.ker_toPSL, Subgroup.mem_zpowers_iff] at hk
  obtain ⟨n, hn⟩ := hk
  have hfe : f = P * Q * GTilde.delta ^ n := by rw [hn, mul_inv_cancel_left]
  -- `y = P (Q y) + n` and `y < P (Q y) < y + 2`
  have h4 : P (Q y) + n = y := by
    have := hy
    rw [hfe, GTilde.coe_mul_apply, GTilde.delta_zpow_apply, GTilde.map_add_int, GTilde.coe_mul_apply] at this
    exact this
  obtain ⟨a1, a2⟩ := between_of_sq k2 y
  obtain ⟨b1, b2⟩ := between_of_sq h2 (Q y)
  have hn1 : n = -1 := by
    have c1 : (n : ℝ) < 0 := by linarith
    have c2 : (-2 : ℝ) < n := by linarith
    have c1' : n < 0 := by exact_mod_cast c1
    have c2' : -2 < n := by exact_mod_cast c2
    omega
  refine ⟨![P, Q], fun j => by fin_cases j; exacts [h3, k3], h1, k1, ?_⟩
  have hc : P * Q * GTilde.delta ^ (-1 : ℤ) = GTilde.delta ^ (-1 : ℤ) * (P * Q) :=
    Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center _) _
  rw [RelationN, hfe, hn1, hc]
  simp

end HalfTurns

/-! ### 8.2. Two particles of cone angle `π`: the triangles of `GX.GottHole` -/

namespace GottHole

open GX.GottHole (gottTriangle)

section Data

variable (T : HoleTriangle)

/-- Two reflections in orthogonal planes: their product has order two. -/
theorem chg_sq (t : SideTriangle) {k l : Fin 3} (hkl : Causal.Flat.minkB (t.n k) (t.n l) = 0) : t.chg k l * t.chg k l = 1 ∧ t.chg k l ≠ 1 := by
  have hkk : Causal.Flat.minkB (t.n k) (t.n k) = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact t.unit k
  have hlk : Causal.Flat.minkB (t.n l) (t.n k) = 0 := by rw [Causal.Flat.minkB_comm]; exact hkl
  have hσ : ∀ x : 𝕄, t.σ l (t.σ k x) = t.σ k (t.σ l x) := fun x => by
    simp only [t.σ_apply, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_smul_right, hkl, hlk]
    module
  constructor
  · refine Subtype.ext (LinearEquiv.ext fun x => ?_)
    show t.σ l (t.σ k (t.σ l (t.σ k x))) = x
    rw [hσ x, t.σ_σ, t.σ_σ]
  · intro h
    have h1 : t.σ l (t.σ k (t.n k)) = t.n k := congrArg (fun g : Causal.Flat.lorentz 2 => (g : 𝕄 ≃ₗ[ℝ] 𝕄) (t.n k)) h
    have h2 : t.σ k (t.n k) = -t.n k := by rw [t.σ_apply, hkk]; module
    rw [h2, map_neg, t.σ_of_minkB_eq_zero hlk] at h1
    have h3 := congrArg (Causal.Flat.minkB (t.n k)) h1
    rw [Causal.Flat.minkB_neg_right, hkk] at h3
    norm_num at h3

theorem isConePoint {i : Fin 3} (hi : i ≠ 0) (h : T.angle i = π / 2) : T.double.IsConePoint (vertex i) π := by
  haveI hF := T.fact hi
  have e : 2 * T.angle i = π := by rw [h]; ring
  exact ⟨_, _, _, T.isApexLink hi hF, HSTri.minkQ_ellLink _ _, HSTri.ellLink_not_isRegular _ _ (by rw [e]; linarith [pi_pos]), by rw [HSTri.coneAngle_ellLink, e]⟩

theorem sing_inter_closure : T.double.sing ∩ closure T.H = range ![vertex 1, vertex 2] := by
  have h0 : vertex 0 ∉ closure T.H := fun h => by
    obtain ⟨y, hy, hyH⟩ := mem_closure_iff.1 h _ T.double.isOpen_dsPart (Or.inr T.vertex_zero_mem)
    exact disjoint_left.1 (T.double.disjoint_hypPart_dsPart false) (T.hypPart_false ▸ hyH) hy
  ext y
  constructor
  · rintro ⟨⟨i, rfl⟩, hy⟩
    fin_cases i
    exacts [absurd hy h0, ⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨j, rfl⟩
    fin_cases j
    exacts [⟨⟨1, rfl⟩, subset_closure (T.foldV_vertex_hyp (by decide))⟩, ⟨⟨2, rfl⟩, subset_closure (T.foldV_vertex_hyp (by decide))⟩]

/-- **`GX.TheoremGData` filled**, for every triangle of `GX.GottHole` whose two particles have cone angle `π`: `Σ` its double, `D₋ = ℍ²₋(Σ)`, a disc with the cone points `v₁`, `v₂`, `C₋` the circle of photons, `P_in` hyperbolic. **(N) is proved here**, not assumed: `P_in = δ⁻¹ P₁ P₂`, `P₁`, `P₂` conjugates of `R̃(π)`. -/
theorem exists_data (h1 : T.angle 1 = π / 2) (h2 : T.angle 2 = π / 2) : ∃ G : TheoremGData Dbl, G.A = T.double ∧ G.a = 2 ∧ (∀ j, G.kind j = .cone π) ∧
    range G.pts = {vertex 1, vertex 2} ∧ G.pastRegion = T.H ∧ G.circle = T.photons ∧ GTilde.IsHyperbolic G.hol ∧ ∃ g : Causal.Flat.lorentz 2, lor G.hol = g * T.chg 2 1 * g⁻¹ ∨ lor G.hol = g * T.chg 1 2 * g⁻¹ := by
  obtain ⟨E, D, f, g, hP, hf, -, hfix, hhyp, hlor⟩ := T.exists_pair
  obtain ⟨-, hpic, -, -⟩ := T.picture'
  have hH : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  have hns : ∀ z ∈ T.photons, z ∉ T.double.sing := by
    rintro z hz ⟨i, rfl⟩
    exact T.notMem_photonPart (T.photonPart_eq ▸ hz)
  have hCH : T.photons ⊆ closure T.H := fun z hz => (hpic.adj.subset hz).2
  obtain ⟨hC, hhol⟩ := lifted_of_pair T.isSingularHSSurface hH hpic.adj.component hpic.adj.circle hns hCH hP hf
  -- the two momenta are of order two
  have o1 : Causal.Flat.minkB (T.n 2) (T.n 0) = 0 := by
    have : arccos (-Causal.Flat.minkB (T.n 2) (T.n 0)) = π / 2 := h1
    rw [arccos_eq_pi_div_two] at this; linarith
  have o2 : Causal.Flat.minkB (T.n 0) (T.n 1) = 0 := by
    have : arccos (-Causal.Flat.minkB (T.n 0) (T.n 1)) = π / 2 := h2
    rw [arccos_eq_pi_div_two] at this; linarith
  have o1' : Causal.Flat.minkB (T.n 0) (T.n 2) = 0 := by rw [Causal.Flat.minkB_comm]; exact o1
  have o2' : Causal.Flat.minkB (T.n 1) (T.n 0) = 0 := by rw [Causal.Flat.minkB_comm]; exact o2
  have conj_sq : ∀ {a : Causal.Flat.lorentz 2}, a * a = 1 ∧ a ≠ 1 → (g * a * g⁻¹) * (g * a * g⁻¹) = 1 ∧ g * a * g⁻¹ ≠ 1 := fun {a} h =>
    ⟨by rw [show (g * a * g⁻¹) * (g * a * g⁻¹) = g * (a * a) * g⁻¹ by group, h.1]; group, fun h' => h.2 (by
      rw [mul_inv_eq_one] at h'; exact mul_eq_left.1 h')⟩
  -- the lifted holonomy of `C₋` and its relation (N)
  obtain ⟨hol, hhol', hfix', hhyp', hl⟩ : ∃ hol : GTilde, @HasLiftedHolonomy _ _ hC.rp1 hol ∧ (∃ y, hol y = y) ∧ GTilde.IsHyperbolic hol ∧
      (lor hol = g * T.chg 2 1 * g⁻¹ ∨ lor hol = g * T.chg 1 2 * g⁻¹) := by
    rcases hhol with h | h
    · exact ⟨f, h, hfix, hhyp, Or.inl hlor⟩
    · obtain ⟨y, hy⟩ := hfix
      refine ⟨f⁻¹, h, ⟨y, by conv_lhs => rw [← hy, GTilde.inv_apply_apply]⟩, ?_, Or.inr ?_⟩
      · show 4 < PSL2.trSq (GTilde.toPSL f⁻¹)
        rw [map_inv, GTilde.trSq_inv]; exact hhyp
      · rw [lor_inv, hlor, mul_inv_rev, mul_inv_rev, inv_inv, T.chg_inv, mul_assoc]
  have hN : ∃ P : Fin 2 → GTilde, (∀ j, GTilde.IsRotLift π (P j)) ∧ RelationN hol P := by
    rcases hl with hl | hl
    · obtain ⟨a1, a2⟩ := conj_sq (chg_sq T.toSideTriangle o2)
      obtain ⟨b1, b2⟩ := conj_sq (chg_sq T.toSideTriangle o1)
      obtain ⟨P, p1, -, -, p2⟩ := relationN_of_half hfix' (by rw [hl, T.momentum.1]; group) a1 a2 b1 b2
      exact ⟨P, p1, p2⟩
    · obtain ⟨a1, a2⟩ := conj_sq (chg_sq T.toSideTriangle o1')
      obtain ⟨b1, b2⟩ := conj_sq (chg_sq T.toSideTriangle o2')
      have : T.chg 1 2 = T.chg 0 2 * T.chg 1 0 := by
        rw [← T.chg_inv 2 1, T.momentum.1, mul_inv_rev, T.chg_inv, T.chg_inv]
      obtain ⟨P, p1, -, -, p2⟩ := relationN_of_half hfix' (by rw [hl, this]; group) a1 a2 b1 b2
      exact ⟨P, p1, p2⟩
  obtain ⟨P, hlift, hrel⟩ := hN
  have hk : ∀ j : Fin 2, (fun _ : Fin 2 => SingKind.cone π) j ≠ .cusp := fun j => by simp
  let G : TheoremGData Dbl := TheoremGData.ofRegion T.double T.isSingularHSSurface ⟨HSTri.homeoSph2⟩ T.isPositiveGlue T.isCausal hH hC hpic.sign hCH
    ![vertex 1, vertex 2] (by
      intro i j h
      fin_cases i <;> fin_cases j <;> first | rfl | exact absurd (HSTri.vertex_injective h) (by decide)) (fun _ => .cone π) (sing_inter_closure T)
    (fun j θ hj => by
      obtain rfl : π = θ := by injection hj
      fin_cases j
      exacts [⟨T.foldV_vertex_hyp (by decide), isConePoint T (by decide) h1⟩, ⟨T.foldV_vertex_hyp (by decide), isConePoint T (by decide) h2⟩])
    (fun j hj => absurd hj (hk j))
    (by
      rw [show {x | ∃ j : Fin 2, (fun _ : Fin 2 => SingKind.cone π) j = .cusp ∧ (![vertex 1, vertex 2] : Fin 2 → Dbl) j = x} = ∅ from
        eq_empty_of_forall_notMem fun _ ⟨j, hj, _⟩ => hk j hj, union_empty]
      exact isOpenDisc_of_isOpenDisk T.isOpenDisk_H) P hlift hol hhol' hrel
  refine ⟨G, rfl, rfl, fun _ => rfl, ?_, G.pastRegion_eq fun j hj => absurd hj (hk j), ?_, hhyp', g, hl⟩
  · show range ![vertex 1, vertex 2] = _
    rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, union_empty, singleton_union]
  · ext z
    exact ⟨fun ⟨x, hx, h⟩ => h ▸ hx, fun hz => ⟨⟨z, hns z hz⟩, hz, rfl⟩⟩

end Data

/-- **The hyperbolic row is not empty**: for every `η > 0`, Gott's pair, two particles of cone angle `π` and relative rapidity `η` (`GX.GottHole.gottTriangle`), is a `GX.TheoremGData` with `P_in` hyperbolic, over a boost of rapidity `2η`, and all the hypotheses of `GX.TheoremGData.outcome` hold: it has no point of degree `2` over `dS²`.
The conclusion: its de Sitter region ends in a future hole, and there is no future hyperbolic region. -/
theorem instance_gott {η : ℝ} (hη : 0 < η) : ∃ G : TheoremGData Dbl, G.A = (gottTriangle η hη).double ∧ G.a = 2 ∧ (∀ j, G.kind j = .cone π) ∧
    GTilde.IsHyperbolic G.hol ∧ (∃ g : Causal.Flat.lorentz 2, lor G.hol = g * HS.boost (d := 2) 1 (2 * η) * g⁻¹) ∧ sTwo G.A = ∅ ∧
    G.pastRegion = (gottTriangle η hη).H ∧ EndsInFutureHole G.A (gottTriangle η hη).D (gottTriangle η hη).photons ∧ G.A.hypRegions true = ∅ := by
  obtain ⟨a1, a2, a3⟩ := GX.GottHole.gottTriangle_angles hη
  set T := gottTriangle η hη
  obtain ⟨G, h1, h2, h3, -, h5, h6, h7, g, h8⟩ := exists_data T a1 a2
  have hs : sTwo G.A = ∅ := by rw [h1]; exact T.sTwo_eq
  obtain ⟨V, hV, -, -, hole, hF, -⟩ := G.outcome (fun x hx => by rw [hs] at hx; exact absurd hx (notMem_empty x)) (Or.inl h7)
  obtain rfl : V = T.D := by rw [h1, T.picture'.1] at hV; exact hV
  rw [h6] at hole
  refine ⟨G, h1, h2, h3, h7, ?_, hs, h5, hole, hF⟩
  obtain ⟨g', h9⟩ := T.momentum_boost
  rw [a3] at h9
  rcases h8 with h8 | h8
  · exact ⟨g * g', by rw [h8, h9]; group⟩
  · refine ⟨g * g' * FlatHalfCone.halfRot, ?_⟩
    have hb : (HS.boost (d := 2) 1 (2 * η))⁻¹ = FlatHalfCone.halfRot * HS.boost (d := 2) 1 (2 * η) * FlatHalfCone.halfRot⁻¹ := by
      rw [GX.GottHole.HoleTriangle.halfRot_boost, inv_eq_iff_mul_eq_one]
      refine Subtype.ext (LinearEquiv.ext fun x => ?_)
      show (HS.boost (d := 2) 1 (2 * η) : 𝕄 ≃ₗ[ℝ] 𝕄) ((HS.boost (d := 2) 1 (-(2 * η)) : 𝕄 ≃ₗ[ℝ] 𝕄) x) = x
      have hcs := cosh_sq_sub_sinh_sq (2 * η)
      rw [HS.boost_apply, HS.boost_apply, cosh_neg, sinh_neg]
      apply mink3_ext
      · simp; linear_combination x.1 * hcs
      · simp
      · simp; linear_combination x.2 1 * hcs
    rw [h8, ← T.chg_inv, h9, mul_inv_rev, mul_inv_rev, inv_inv, hb]; group

end GottHole

/-! ### 8.3. The parabolic row, and the two cases of `GX.TheoremGData.of_future` -/

section Rows

/-- **The parabolic row is not empty**: the suspension of an extreme BTZ-like circle is a `GX.TheoremGData` with `D₋` a disc without its cusp, `a = 1`, `P_in` parabolic, and no point of degree `2` over `dS²`; its de Sitter region ends in a future hole. -/
theorem instance_parabolic : ∃ (L : Type) (_ : TopologicalSpace L) (G : TheoremGData (BiSusp L)), G.a = 1 ∧ (∀ j, G.kind j = .cusp) ∧ GTilde.IsParabolic G.hol ∧
    sTwo G.A = ∅ ∧ (∃ T ∈ G.A.dsRegions, EndsInFutureHole G.A T G.circle) ∧ G.A.hypRegions true = ∅ := by
  obtain ⟨L, _, C, Δ, H, Z, hC, hS, -, hp, hyp, -, ⟨E, D, f, hP, hf, hfix, hpar⟩, -⟩ := HypDegreeHyperbolic.completion_needed false
  haveI := C.nonempty
  have hA := hS.isSingularHSSurface
  haveI := hA.1.t2Space
  haveI := hS.compactSpace
  have hhd := not_highDegree_of_isCausal hS.isCausal
  obtain ⟨-, -, -, T, H', Z', hT, ⟨hH', -⟩, hadj, ⟨hNZ, hext, hfr⟩, -, hSH, ⟨C', hC', hcu⟩, hbar, hdisc⟩ := HyphypNonPositive.extreme_hyphyp Δ hC
  rw [Bool.not_not] at hH' hcu
  obtain rfl : H = H' := by have := hyp.region; rw [hH'] at this; exact this
  -- the two poles: `p̄` is not in `closure H`, `−p̄` is
  have hN : BiSusp.north L ∉ closure H := fun h => by
    obtain ⟨L', _, K, hK, b, hb⟩ := hext
    obtain ⟨h1, -, -, V, hV, hVd⟩ := extremeBTZ_germ hK hb
    obtain ⟨y, hyV, hyH⟩ := mem_closure_iff_nhds.1 h V hV
    have hyP := hypRegions_subset hyp.region hyH
    by_cases hyn : y = BiSusp.north L
    · exact h1 (Or.inl (Or.inr (hyn ▸ hyP)))
    · exact disjoint_left.1 (Δ.suspStructure.disjoint_hypPart_dsPart false) hyP (hVd ⟨hyV, hyn⟩)
  have hSc : BiSusp.south L ∈ closure H := by
    have h1 : BiSusp.south L ∈ hypCompletion Δ.suspStructure H := by rw [hbar]; exact mem_insert _ _
    exact (h1.resolve_left hSH).1
  have hsing : Δ.suspStructure.sing ∩ closure H = range ![BiSusp.south L] := by
    ext x
    constructor
    · rintro ⟨hx, hx'⟩
      have h1 : x ∈ BiSusp.poles L := hx
      rw [BiSusp.poles_eq] at h1
      rcases h1 with rfl | rfl
      exacts [absurd hx' hN, ⟨0, rfl⟩]
    · rintro ⟨j, rfl⟩
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨hC'.mem_sing, hSc⟩
  -- the circle
  have hZP : Z ⊆ Δ.suspStructure.photonPart := by obtain ⟨z, -, hz⟩ := hyp.component; rw [hz]; exact connectedComponentIn_subset _ _
  obtain ⟨z, hz, -⟩ := id hyp.component
  obtain ⟨φ⟩ := id hyp.circle
  obtain ⟨b, T', K, hsd⟩ := component_sides hA hhd (HypDegreeLightlike.photonCircle_eq_component hA hhd hZP hyp.circle (φ.symm 1).2).2
  obtain ⟨rfl, rfl⟩ := hsd.hyp_unique false H hyp.region ⟨_, (φ.symm 1).2, hyp.subset (φ.symm 1).2⟩
  obtain ⟨hZC, hhol⟩ := lifted_of_pair hA hyp.region hyp.component hyp.circle hyp.regular hyp.subset hP hf
  obtain ⟨hol, hhol', hfix', hpar'⟩ : ∃ hol : GTilde, @HasLiftedHolonomy _ _ hZC.rp1 hol ∧ (∃ y, hol y = y) ∧ GTilde.IsParabolic hol := by
    rcases hhol with h | h
    · exact ⟨f, h, hfix, hpar⟩
    · obtain ⟨y, hy⟩ := hfix
      exact ⟨f⁻¹, h, ⟨y, by conv_lhs => rw [← hy, GTilde.inv_apply_apply]⟩, HypDegreeHyperbolic.isParabolic_inv hpar⟩
  let G : TheoremGData (BiSusp L) := TheoremGData.ofRegion Δ.suspStructure hA ⟨BiSusp.homeomorphSph2 (Classical.choice C.isCircle)⟩ hp hS.isCausal hyp.region hZC hsd.sign hyp.subset
    ![BiSusp.south L] (Function.injective_of_subsingleton _) (fun _ => .cusp) hsing (fun j θ hj => by cases hj)
    (fun j _ => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact ⟨L, inferInstance, C', false, hC', hcu⟩)
    (by
      rw [show {x | ∃ j : Fin 1, (fun _ : Fin 1 => SingKind.cusp) j = .cusp ∧ (![BiSusp.south L] : Fin 1 → BiSusp L) j = x} = {BiSusp.south L} from
        ext fun x => ⟨fun ⟨j, _, h⟩ => by rw [← h, Subsingleton.elim j 0]; rfl, fun h => ⟨0, rfl, h.symm⟩⟩, union_singleton, ← hbar]
      exact isOpenDisc_of_isOpenDisk hdisc) ![hol] (fun j => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        exact ⟨hpar', hfix'⟩) hol hhol' (relationN_one hol)
  have h2 : sTwo G.A = ∅ := Thierry.sTwo_eq_empty fun x hx hd => by
    exfalso
    have h1 : x ∈ BiSusp.poles L := hx
    rw [BiSusp.poles_eq] at h1
    have h3 : x ∈ Δ.suspStructure.photonPart := by
      rcases h1 with rfl | rfl
      · exact ThierryAssembly.mem_photonPart_of_isExtremeBTZLikeAt hext
      · exact (cuspidal_germ hC' hcu).1
    exact h3 (Or.inr hd)
  obtain ⟨V, hV, -, -, hole, hF, -⟩ := G.outcome (fun x hx => by rw [h2] at hx; exact absurd hx (notMem_empty x)) (Or.inr hpar')
  exact ⟨L, inferInstance, G, rfl, fun _ => rfl, hpar', h2, ⟨V, hV, hole⟩, hF⟩

/-- **« Elliptic » occurs with a future hyperbolic region**: the instance `GX.ConeInst.coneG`, one particle of cone angle `π`, and the opposite one. -/
theorem instance_cone : ∃ (L : Type) (_ : TopologicalSpace L) (G : TheoremGData (BiSusp L)), G.a = 1 ∧ GTilde.IsElliptic G.hol ∧ sTwo G.A = ∅ ∧ (G.A.hypRegions true).Nonempty := by
  obtain ⟨L, _, cs, hcs, hL, E, ψ, hE, hψc, hψm, hψf, hdev⟩ := ConeInst.exists_link
  have h : ConeInst.LinkHyp cs hcs hL E ψ := ⟨hE, hψc, hψm, hψf, hdev⟩
  haveI := (GammaLinkCircle.mk (HS.pole 2) cs hcs hL).nonempty
  have hN := (ConeInst.Δ h).isApexLink_north
  have hSo := (ConeInst.Δ h).isApexLink_south
  refine ⟨L, inferInstance, ConeInst.coneG h, rfl, ConeInst.isElliptic_rot_pi, Thierry.sTwo_eq_empty fun x hx hd => ?_, _, BiSusp.north L, Or.inr ⟨L, inferInstance, _, hN, HS.pole_mem_hypPlus⟩, rfl⟩
  exfalso
  have hd' := hd.resolve_left fun h' => (ConeInst.coneG h).A.regPiece_subset_compl_sing _ h' hx
  have hx' : x ∈ BiSusp.poles L := hx
  rw [BiSusp.poles_eq] at hx'
  rcases hx' with rfl | rfl
  · exact (ConeInst.coneG h).A.singPiece_deSitter_not_timelike hd' hN minkQ_pole_lt_zero
  · exact (ConeInst.coneG h).A.singPiece_deSitter_not_timelike hd' hSo (by rw [GammaLinkCircle.minkQ_antipode_pt]; exact minkQ_pole_lt_zero)

/-- **« Trivial, lifted to `δ` » occurs**: the vacuum `HS²`, without singularity, whose future hyperbolic region is `ℍ²₊`. -/
theorem instance_vacuum : vacuum.a = 0 ∧ vacuum.hol = GTilde.delta ∧ sTwo vacuum.A = ∅ ∧ (vacuum.A.hypRegions true).Nonempty := by
  refine ⟨rfl, rfl, Thierry.sTwo_eq_empty fun x hx => absurd hx (notMem_empty x), _, HS.pole 2, Or.inl ?_, rfl⟩
  refine (vacuum.A.mem_regPiece_iff_regRegion ⟨HS.pole 2, notMem_empty _⟩ _).2 ?_
  exact (Vacuum.regRegion_eq ⟨HS.pole 2, notMem_empty _⟩).trans (HS.region_eq_of_mem HS.pole_mem_hypPlus)

end Rows

end GX
