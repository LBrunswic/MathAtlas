import GX.BBS.HSHyphypRegular
import GX.BBS.HSDeSitterSideFullTurn
import GX.BBS.HSRegionAnnulus
import GX.BBS.HSLightlikeSides

/-!
# « Hyperbolic » and not parabolic: a circle of photons beside a hyperbolic region whose completion is not a disc

**What of `bbsprop:hypdegree0` is proved here, and what is not** (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944). Proved: for a circle of photons `C` **without singular point**, « `H̄` is not homeomorphic to
the disk » implies that `C` is **hyperbolic of degree `0`** (`circleHyperbolicOfDegreeZero_of_isPositive`, under hypotheses which l.1862 contains). For a `C` **with light-like points**, which the paper allows
(l.1895–1896), the same is proved of every pair that develops `C` from the side of `H` (`isHyperbolic_of_pair`), and such a pair is proved to exist here only under hypotheses on the de Sitter side
(`isHyperbolic_of_twoSides`). On a singular HS-surface no photon of which has degree `≥ 4` it exists for every circle of photons, and the whole proposition is `GX.HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle`. **No label is marked** in this file. 0 `sorry`, standard axioms only. Research target
`T-bbs-hypdegree0-hyperbolic` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 3); « of degree `0` » is `GX.BBS.HSHypDegreeZero`.

**The proof is not the printed one** (l.1946–2016): no shortest loop, no closed geodesic, no metric on `H`. No error of the printed proof is claimed here.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$.
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)
>
> Finally, let $g$ be a parabolic or hyperbolic element of $\tilde{G}$ fixing a point $x_0$
> in $\widetilde{\R\PP}^1$. […] Then the action of $g$ on $]x_0, x_1[$ is free and properly discontinuous, the quotient space
> is a \textit{parabolic} or \textit{hyperbolic circle of degree $0$.} (l.705–710)

## The proof

Let `D : ℝ → ℝP̃¹ = ℝ` develop `C` from the side of `H`, `D (s + 1) = f (D s)`, `f ∈ G̃`. As `H̄` is not a disc, `f` has a fixed point (`GX.HypDegreeZero.exists_fixed_of_pair`). So `f` is not elliptic, and `f ≠ 1` because `D` is strictly
monotone. It remains to see that `H̄` is a disc if `f` is parabolic. Run `C` so that `D` increases (this replaces `f` by `f⁻¹` if `D` decreases); then `f y ≥ y` for all `y`, since `f (D 0) > D 0`: a parabolic `f` with `f y ≤ y` does not occur.
* **A first cone point** `x ∈ H`, of angle `θ ≤ 2π`. The charts are changed in a thin sector at `x`; `x` becomes regular, `f` becomes `ρ f`, `ρ` conjugate to the lift of the rotation of angle `2π − θ`. If `θ < 2π`, `ρ f y > y` for all `y`, so the new development
  is onto and `H = H̄` is a disc (`GX.HypDegreeZero.isOpenDisk_of_surjective`). If `θ = 2π`, `f` has not changed and `H` has one singular point less: induction.
* **No cone point.** A chart at a photon of `C` is continued to an HS-map `j` on all of `ℍ²_b`. `f` gives a parabolic `g ∈ SO₀(1,2)`, `j ∘ g = j`, and `D` develops `C` onto `∂ℍ²_b` without the fixed point `q` of `g`. If `j σ = j τ` there is `h ∈ SO₀(1,2)` with
  `h σ = τ`, `j ∘ h = j`; at a point of `∂ℍ²_b` other than `q`, `h` agrees with a power of `g`; so `τ = gⁿ σ`. `j` is onto `H`: near a singular point `x ∈ H` in the closure of the image, `j` would be radial and tend to `x` at a point of `ℍ²_b`, where its value is regular.
  So `H = ℍ²_b/⟨g⟩` is an open annulus.
* **The other end of `H` is one cuspidal photon.** In horocyclic coordinates `(u, v)` at `q`, `g (u, v) = (u + t, v)`, and `H` is the image of `ℝ²`. By compactness there is a point `x` in the closures of all the `j {v > c}`. It is not in `H`. It is not a regular photon: at a
  regular photon `y ∈ closure H` the inverse of a chart is `j ∘ G` on one side of `y`. If `G` sends the point to `q`, a parabolic element fixes the point and leaves invariant an injective map; if not, `v → −∞` at `y`. So `x` is singular. A
  small disc about `x` avoids the other singular points and the compact circle `j {v = 0}`; without `x` it is connected, so it is contained in `j {v > 0} ⊆ H`. Hence `x` is cuspidal.
* **`H̄` is a disc**, since `H` is an annulus and exactly one point of `closure H` is cuspidal (`GX.HSAnnulusFill.hypCompletion_isOpenDisk_iff`): with two, `closure H` would be `H` and these two points, but it contains `C`.

## Main declarations

`A` is the HS-structure on `M`, `𝒮 = A.sing`; `b` a sign, `false` past, `true` future; `H ∈ A.hypRegions b`; `H̄ = GX.HyphypNonPositive.hypCompletion A H`; `AnglesLe A H`: the singular points of `H` have cone angles `≤ 2π`
(`GX.HypDegreeZero.AnglesLe`). A hyperbolic-side pair `(E, D)` is `GX.HypExpDisc.IsHypSidePair A Z H b E D`.

* **« Hyperbolic of degree `0` »** `IsHyperbolicOfDegreeZero L`, for an `ℝP¹`-circle `L`: there is a lifted holonomy (`GX.HasLiftedHolonomy`), and every lifted holonomy has a fixed point and is hyperbolic; one is enough
  (`isHyperbolicOfDegreeZero_iff`). `CircleHyperbolicOfDegreeZero A Z`: the same for a circle of photons `Z` and the structure given by the charts of `A`, as in `GX.AnnulusFullTurn.CircleOfDegreeZero`, which it implies.
* **The theorem** `holonomy_hyperbolic`, in the words of the roadmap: `Z` a component of the photons, homeomorphic to `Circle`, without singular point, `Z ⊆ closure H`, `closure H` compact, `AnglesLe A H`; if `H̄` is not homeomorphic to the plane, every
  lifted holonomy of `Z` has a fixed point and is hyperbolic. `circleHyperbolicOfDegreeZero`: the same with the predicate. `circleHyperbolicOfDegreeZero_of_isPositive`: `M` compact, `A` positive in either convention; closest to the printed form.
* **Light-like points on `Z` allowed.** `isHyperbolic_of_pair`: the same for the holonomy of every hyperbolic-side pair. `isHyperbolic_of_twoSides`: under the hypotheses of `GX.LightlikeSides.TwoSides`, with `AnglesLe A H` and `H̄` not
  homeomorphic to the plane, such a pair exists, and all of them have this property.
* **The parabolic case** `isOpenDisk_of_parabolic`: `closure H` compact, `AnglesLe A H`; if the holonomy of a hyperbolic-side pair is parabolic with a fixed point, `H̄` is an open disc. `isOpenDisk_of_full`: if moreover `D` is increasing and a chart at `Z` continues
  to all of `ℍ²_b`, `H` has no singular point and is an open annulus; `AnglesLe` is not used there.
* **The steps.** `exists_horo`, horocyclic coordinates for an element of `SO₀(1,2)` with one fixed point on `∂ℍ²_b`; `developed`, `invariant`, `fibres`; `IsCuspMap`, with `IsCuspMap.onto`, `.annulus`, `.photon_notMem`, `.exists_cuspidal`, `.isOpenDisk`;
  `isCuspidalAt_of_punctured`, a singular photon with a punctured neighbourhood in a hyperbolic region is cuspidal, whatever its degree; `recut_keeps`, what the change of charts at a cone point keeps.
* **`H̄` cannot be replaced by `H`** `completion_needed`: on the suspension of an extreme BTZ-like circle, both signs, which has every printed hypothesis on `Σ`, `H` is not homeomorphic to the plane and all the other hypotheses hold, but `H̄` is a disc, the holonomy is parabolic, and `Z` is of degree `0` and
  not hyperbolic of degree `0`. It is also the instance of `isOpenDisk_of_parabolic`.
* **Instances**, each with all the hypotheses at once. `instance_btz`: the suspension of a BTZ-like circle, both signs, every printed hypothesis (closed, connected, causal, positive in both conventions, `H̄` not a disc). `instance_torus`: the regular HS-torus, every `ζ > 0`, not
  causal (`GX.hsTorusQuotient_not_isCausal`); `instance_torus_declared`: the same with one regular point of `H` declared singular, so `AnglesLe` is not vacuous. **`instance_lightlike`**, for `isHyperbolic_of_twoSides`: the completed double `S̄₂`, closed, connected, causal; every circle between two adjacent regions has a singular point.

## Hypothesis checklist

| BBS / roadmap (T-bbs-hypdegree0-hyperbolic) | here |
|---|---|
| « closed (compact without boundary) » (l.1862) | ⚠ weakened to `closure H` compact; without boundary in `IsSingularHSSurface`; `CompactSpace M` in the forms `_of_isPositive` and `_of_twoSides` |
| « connected », « causal » (l.1862) | ⚠ weakened: not used; in particular no hypothesis on the degrees of the photons, except in `TwoSides` |
| « positive » (l.1862) | ⚠ weakened to « cone angles `≤ 2π` » at the singular points of `H`, which both conventions give (`GX.HypDegreeZero.anglesLe_of_isPositive`) |
| « $C$ a circle of photons » | ✓ `Z` a component of `A.photonPart` homeomorphic to `Circle` ⚠ **added**: without singular point; in `isHyperbolic_of_pair`, `Z` is the range of `E`, and singular photons are allowed |
| « $H$ the hyperbolic region adjacent to $C$ » | ✓ `H ∈ A.hypRegions b`, `Z ⊆ closure H`, either sign |
| « $\bar{H}$ », « not homeomorphic to the disk » | ✓ `hypCompletion` (DEC-314 (b)), `¬ Nonempty (H̄ ≃ₜ EuclideanSpace ℝ (Fin 2))`; not droppable to `H`: `completion_needed` |
| « as a $\R\PP^1$-circle defined by the hyperbolic side » | ✓ the structure of the charts of `A` along `Z` (DEC-321 (b)); for a pair, DEC-321 (a) |
| « hyperbolic of degree 0 » | ✓ every lifted holonomy `f` has a fixed point and `GX.GTilde.IsHyperbolic f` |

## SCOPE (disclosed)

* **(a) Light-like points on `C`.** `CircleHyperbolicOfDegreeZero` is for a circle without singular point: it implies `GX.AnnulusFullTurn.CircleOfDegreeZero`, which is false for a circle through one. For the others the statement is on pairs. That a pair exists is proved, for the theorems of this file, for a compact surface no
  photon of which has degree `≥ 4`, if the de Sitter region on the other side of `C` contains no closed causal curve and its singular points are BTZ-like (`GX.LightlikeSides.TwoSides.exists_isHypSidePair`); beside a de Sitter region with a singular point that is not BTZ-like, first a space-like point of degree `2`, it is not proved here: `GX.HypDegreeLightlike.exists_isHypSidePair` asks nothing of the de Sitter region.
* **(b) `H̄` and `H`.** The word « of degree `0` » needs only that `H` is not a disc (`GX.HypDegreeZero.circleOfDegreeZero`); the word « hyperbolic » needs `H̄`.
* **(c) Not claimed**: the converse, that `C` is not hyperbolic of degree `0` when `H̄` is a disc; that every cone angle of `H` is `2π` when `f` is parabolic (the proof gives « or `H` is a disc »); that `≤ 2π` is needed.
* **(d) Instances.** None has a singular point of cone angle `< 2π` in an `H` such that `H̄` is not a disc; the link of the singular point of `instance_torus_declared` is regular. The surface of `instance_lightlike` is `IsPositive` and not `IsPositiveGlue`: the author means the latter
  (OQ-179, DEC-388).
* **(e) « An oriented surface »** (l.949) is not a clause of `IsSingularHSSurface`; as in `GX.BBS.HSHyphypNonPositive` it is argued and not formalized, for the instances too.
* **(f)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHypDegreeZero` (and through it `HSHypFirstCone`, `HSConeRecutCircle`, `HSHypExpDisc`), `GX.BBS.HSAnnulusFill`, `HSRegionAnnulus`, `HSHyphypRegular`, `HSDeSitterSideFullTurn`,
`HSLightlikeSides`; `recut_keeps` and the first lines of `parabolic_aux` repeat steps of the proof of `GX.HypDegreeZero.disc_aux`, `photon_not_isolated_of_zero` repeats the end of `GX.SingularHSStructure.IsApexLink.photon_not_isolated_of_lightlike`, and `extreme_dev` follows
`GX.DeSitterSideFullTurn.extreme_pair`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open scoped MatrixGroups
open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt continuous_bdPt bdPt_mem bdPt_mem_closure closure_hyp isOpen_hyp isConnected_hyp
  lorentz_eq_of_eventually exists_nhds_isPreconnected)
open GX.ConeRecutCircle (lor bdPt_apply)
open GX.ConeRecut (IsConeRecut pol)

namespace GX.HypDegreeHyperbolic

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2
/-- The Lorentzian bilinear form of `ℝ^{1,2}`. -/
local notation "Bm" => Causal.Flat.minkB (d := 2)
/-- The Lorentzian quadratic form of `ℝ^{1,2}`. -/
local notation "Qm" => Causal.Flat.minkQ (d := 2)

/-! ## 1. The model: a parabolic element in horocyclic coordinates -/

section Model

variable {b : Bool}

/-- **A frame at a null vector `q ≠ 0`**: `m`, `n` with `Q m = 1`, `Q n = 0`, `B(q, m) = B(m, n) = 0`, `B(q, n) = −1`, and the coordinates of every vector in `n`, `m`, `q`. -/
theorem exists_frame {q : 𝕄} (h0 : q ≠ 0) (hq : Qm q = 0) :
    ∃ m n : 𝕄, Qm m = 1 ∧ Bm q m = 0 ∧ Qm n = 0 ∧ Bm q n = -1 ∧ Bm m n = 0 ∧
      ∀ w : 𝕄, w = (-Bm w q) • n + (Bm w m) • m + (-Bm w n) • q := by
  have hq' : -q.1 ^ 2 + q.2 0 ^ 2 + q.2 1 ^ 2 = 0 := by rw [← minkQ_two]; exact hq
  have hr : q.1 ≠ 0 := fun h => h0 (by
    rw [h] at hq'
    have h1 : q.2 0 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    have h2 : q.2 1 = 0 := by nlinarith [sq_nonneg (q.2 0), sq_nonneg (q.2 1)]
    refine Prod.ext h (PiLp.ext fun i => ?_)
    fin_cases i
    · exact h1
    · exact h2)
  set r := q.1
  set x := q.2 0
  set y := q.2 1
  have hy : y ^ 2 = r ^ 2 - x ^ 2 := by linarith
  refine ⟨mink3 0 (-y / r) (x / r), mink3 (1 / (2 * r)) (-x / (2 * r ^ 2)) (-y / (2 * r ^ 2)), ?_, ?_, ?_, ?_, ?_, fun w => ?_⟩
  · rw [minkQ_two]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; field_simp; linarith
  · rw [minkB_two]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; field_simp; ring
  · rw [minkQ_two]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; field_simp; linarith
  · rw [minkB_two]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; field_simp; linarith
  · rw [minkB_two]; simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]; field_simp; ring
  · refine Prod.ext ?_ (PiLp.ext fun i => ?_)
    · simp only [minkB_two, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mink3_fst, mink3_snd_zero, mink3_snd_one]
      change w.1 = _ * (1 / (2 * r)) + _ * 0 + _ * r
      field_simp; ring
    · fin_cases i
      · show w.2 0 = (_ • mink3 _ _ _ + _ • mink3 _ _ _ + _ • q).2 0
        simp only [minkB_two, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mink3_fst, mink3_snd_zero, mink3_snd_one]
        change w.2 0 = -(-(w.1 * r) + w.2 0 * x + w.2 1 * y) * _ + _ + _ * x
        field_simp; linear_combination (-2 * w.2 0) * hy
      · show w.2 1 = (_ • mink3 _ _ _ + _ • mink3 _ _ _ + _ • q).2 1
        simp only [minkB_two, Prod.snd_add, Prod.smul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mink3_fst, mink3_snd_zero, mink3_snd_one]
        change w.2 1 = -(-(w.1 * r) + w.2 0 * x + w.2 1 * y) * _ + _ + _ * y
        field_simp; linear_combination (-2 * w.2 1) * hy

/-- The vector `n + u m + ((u² + eᵛ)/2) q`, `(u, v) = z`, of square `−eᵛ` for the frame of `exists_frame`. -/
def horoVec (m n q : 𝕄) (z : ℝ × ℝ) : 𝕄 := n + z.1 • m + ((z.1 ^ 2 + Real.exp z.2) / 2) • q

/-- A time-like `v` with `B(q, v) < 0`, `q ∈ ∂ℍ²_b`, is in `ℍ²_b`. -/
theorem mem_hyp_of_neg {q v : HS 2} (hq : q ∈ HS.piece 2 (bdPiece b)) (h1 : Qm (v : 𝕄) < 0) (h2 : Bm (q : 𝕄) (v : 𝕄) < 0) :
    v ∈ HS.piece 2 (hypPiece b) := by
  obtain ⟨b', hb'⟩ := PhotonSides.region_eq_hypPiece_iff.2 h1
  by_cases h : b' = b
  · subst h; exact HS.mem_piece_iff_region.2 hb'
  exfalso
  have h3 : v ∈ HS.piece 2 (hypPiece b') := HS.mem_piece_iff_region.2 hb'
  have h4 : -v ∈ HS.piece 2 (hypPiece b) := by
    cases b <;> cases b'
    · exact absurd rfl h
    · exact HS.neg_mem_hypMinus_iff.2 h3
    · show -v ∈ HS.piece 2 .hypPlus
      rw [← HS.neg_mem_hypMinus_iff, neg_neg]; exact h3
    · exact absurd rfl h
  have := HypFirstCone.minkB_neg hq h4
  rw [coe_neg_sphere, Causal.Flat.minkB_neg_right] at this
  linarith

/-- **Horocyclic coordinates.** `g ≠ 1` in `SO₀(1,2)` with one and only one fixed point `q` on `∂ℍ²_b`. There are `t ≠ 0` and a homeomorphism `P` of `ℝ²` onto `ℍ²_b`, of inverse `U`, with `g P(u, v) = P(u + t, v)`;
and `v → −∞` at every point of `∂ℍ²_b` other than `q`. -/
theorem exists_horo {g : Causal.Flat.lorentz 2} {q : HS 2} (hq : q ∈ HS.piece 2 (bdPiece b)) (hg1 : g ≠ 1) (hgq : g • q = q)
    (huniq : ∀ q' ∈ HS.piece 2 (bdPiece b), g • q' = q' → q' = q) :
    ∃ (t : ℝ) (P : ℝ × ℝ → HS 2) (U : HS 2 → ℝ × ℝ), t ≠ 0 ∧ Continuous P ∧ (∀ z, P z ∈ HS.piece 2 (hypPiece b)) ∧
      ContinuousOn U (HS.piece 2 (hypPiece b)) ∧ (∀ z, U (P z) = z) ∧ (∀ σ ∈ HS.piece 2 (hypPiece b), P (U σ) = σ) ∧
      (∀ z, g • P z = P (z.1 + t, z.2)) ∧
      ∀ p ∈ HS.piece 2 (bdPiece b), p ≠ q → ∀ c, ∀ᶠ σ in 𝓝 p, σ ∈ HS.piece 2 (hypPiece b) → (U σ).2 < c := by
  have hQq := HypFirstCone.minkQ_bd hq
  have hq0 := raySphere_ne_zero q
  obtain ⟨m, n, hm, hqm, hn, hqn, hmn, hdec⟩ := exists_frame hq0 hQq
  have hmq : Bm m (q : 𝕄) = 0 := by rw [Causal.Flat.minkB_comm]; exact hqm
  have hnq : Bm n (q : 𝕄) = -1 := by rw [Causal.Flat.minkB_comm]; exact hqn
  have hnm : Bm n m = 0 := by rw [Causal.Flat.minkB_comm]; exact hmn
  have hmm : Bm m m = 1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hm
  have hnn : Bm n n = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hn
  have hqq : Bm (q : 𝕄) (q : 𝕄) = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hQq
  have hcomb : ∀ x y z x' y' z' : ℝ, Bm (x • n + y • m + z • (q : 𝕄)) (x' • n + y' • m + z' • (q : 𝕄)) =
      y * y' - x * z' - z * x' := fun x y z x' y' z' => by
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_right, hmq, hnq, hnm, hmm, hnn, hqq, hqn, hqm, hmn]; ring
  have hcombQ : ∀ x y z : ℝ, Qm (x • n + y • m + z • (q : 𝕄)) = y ^ 2 - 2 * x * z := fun x y z => by
    rw [Causal.Flat.minkQ_eq_minkB, hcomb]; ring
  have hcq : ∀ x y z : ℝ, Bm (x • n + y • m + z • (q : 𝕄)) q = -x := fun x y z => by
    have := hcomb x y z 0 0 1
    rw [zero_smul, zero_smul, one_smul, zero_add, zero_add] at this; rw [this]; ring
  have hcm : ∀ x y z : ℝ, Bm (x • n + y • m + z • (q : 𝕄)) m = y := fun x y z => by
    have := hcomb x y z 0 1 0
    rw [zero_smul, zero_smul, one_smul, zero_add, add_zero] at this; rw [this]; ring
  -- the action of `g`
  set G : 𝕄 ≃ₗ[ℝ] 𝕄 := (g : 𝕄 ≃ₗ[ℝ] 𝕄) with hG
  have hGB : ∀ v w : 𝕄, Bm (G v) (G w) = Bm v w := Causal.Flat.lorentz.minkB_apply g.2
  obtain ⟨l, hl, hGq⟩ : ∃ l : ℝ, 0 < l ∧ G (q : 𝕄) = l • (q : 𝕄) := by
    have := hgq
    rw [hs_smul_def, linRaySmul_eq_iff] at this
    exact this
  have hBGq : ∀ v, Bm (G v) q = l⁻¹ * Bm v q := fun v => by
    have := hGB v q
    rw [hGq, Causal.Flat.minkB_smul_right] at this
    rw [← this]; field_simp
  -- `G m = ε m + c q`, `G n = l⁻¹ n + y m + z q`
  obtain ⟨ε, c, hε, hGm⟩ : ∃ ε c : ℝ, ε ^ 2 = 1 ∧ G m = ε • m + c • (q : 𝕄) := by
    have h1 := hdec (G m)
    rw [hBGq, hmq, mul_zero, neg_zero, zero_smul, zero_add] at h1
    refine ⟨_, _, ?_, h1⟩
    have h2 := hGB m m
    rw [hmm, h1] at h2
    have h3 := hcomb 0 (Bm (G m) m) (-Bm (G m) n) 0 (Bm (G m) m) (-Bm (G m) n)
    rw [zero_smul, zero_add] at h3
    rw [h3] at h2; linarith
  obtain ⟨y, z, hyz, hGn⟩ : ∃ y z : ℝ, y ^ 2 = 2 * l⁻¹ * z ∧ G n = l⁻¹ • n + y • m + z • (q : 𝕄) := by
    have h1 := hdec (G n)
    rw [hBGq, hnq, mul_neg, mul_one, neg_neg] at h1
    refine ⟨_, _, ?_, h1⟩
    have h2 := hGB n n
    rw [hnn, h1, hcomb] at h2; linarith
  have hyc : c = l * ε * y := by
    have h2 := hGB m n
    have h3 := hcomb 0 ε c l⁻¹ y z
    rw [zero_smul, zero_add] at h3
    rw [hGm, hGn, h3, hmn] at h2
    field_simp at h2; linarith
  -- the points of the circle other than `q`
  have hnull : ∀ u : ℝ, ∃ N : HS 2, N ∈ HS.piece 2 (bdPiece b) ∧ N ≠ q ∧ ∃ k : ℝ, 0 < k ∧
      (N : 𝕄) = k • ((1 : ℝ) • n + u • m + (u ^ 2 / 2) • (q : 𝕄)) := fun u => by
    set v : 𝕄 := (1 : ℝ) • n + u • m + (u ^ 2 / 2) • (q : 𝕄) with hv
    have hvq : Bm v q = -1 := hcq _ _ _
    have hv0 : v ≠ 0 := fun h => by rw [h] at hvq; simp [Causal.Flat.minkB] at hvq
    have hvn := norm_pos_iff.2 hv0
    refine ⟨rayNormalize (HS.pole 2) v, ?_, fun h => ?_, ‖v‖⁻¹, inv_pos.2 hvn, coe_rayNormalize _ hv0⟩
    · have hQ : Qm ((rayNormalize (HS.pole 2) v : HS 2) : 𝕄) = 0 := by
        rw [coe_rayNormalize _ hv0, Causal.Flat.minkQ_smul, hcombQ]; ring
      -- limit of points of `ℍ²_b`
      have hcl : rayNormalize (HS.pole 2) v ∈ closure (HS.piece 2 (hypPiece b)) := by
        have h1 : Tendsto (fun s : ℝ => rayNormalize (HS.pole 2) (v + s • (q : 𝕄))) (𝓝[>] 0) (𝓝 (rayNormalize (HS.pole 2) v)) := by
          have h2 : ContinuousAt (fun s : ℝ => rayNormalize (HS.pole 2) (v + s • (q : 𝕄))) 0 :=
            ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (f := fun s : ℝ => v + s • (q : 𝕄))
              (continuousAt_rayNormalize _ (by simpa using hv0)) (by fun_prop)
          have h3 := h2.tendsto
          simp only [zero_smul, add_zero] at h3
          exact h3.mono_left nhdsWithin_le_nhds
        refine mem_closure_of_tendsto h1 ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        have hs' : 0 < s := hs
        have e : v + s • (q : 𝕄) = (1 : ℝ) • n + u • m + (u ^ 2 / 2 + s) • (q : 𝕄) := by rw [hv]; module
        have h4 : Bm (v + s • (q : 𝕄)) q = -1 := by rw [e, hcq]
        have h5 : v + s • (q : 𝕄) ≠ 0 := fun h => by rw [h] at h4; simp [Causal.Flat.minkB] at h4
        have h6 := inv_pos.2 (norm_pos_iff.2 h5)
        refine mem_hyp_of_neg hq ?_ ?_
        · rw [coe_rayNormalize _ h5, Causal.Flat.minkQ_smul, e, hcombQ]
          rw [← e]; have := sq_pos_of_pos h6; nlinarith
        · rw [coe_rayNormalize _ h5, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, h4]; linarith
      rw [closure_hyp] at hcl
      exact hcl.resolve_left fun h => (minkQ_lt_zero_of_mem_hypPiece h).ne hQ
    · have h1 : Bm (((rayNormalize (HS.pole 2) v : HS 2) : 𝕄)) q = 0 := by rw [h, hqq]
      rw [coe_rayNormalize _ hv0, Causal.Flat.minkB_smul_left, hvq] at h1
      have := inv_pos.2 hvn; linarith
  -- the affine action has no fixed point
  have hlε : l * ε = 1 := by
    by_contra hne
    set u := l * y / (1 - l * ε) with hu
    have h1 : (1 - l * ε) ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    have hu1 : u = l * (y + u * ε) := by rw [hu]; field_simp; ring
    obtain ⟨N, hN, hNq, k, hk, hNk⟩ := hnull u
    refine hNq (huniq N hN ?_)
    rw [hs_smul_def, linRaySmul_eq_iff]
    refine ⟨l⁻¹, inv_pos.2 hl, ?_⟩
    show G (N : 𝕄) = _
    have h3 : z + u * c + u ^ 2 / 2 * l = l⁻¹ * (u ^ 2 / 2) := by
      have hz : z = l * y ^ 2 / 2 := by rw [hyz]; field_simp
      rw [hz, hyc]
      have h4 : u ^ 2 = l ^ 2 * (y + u * ε) ^ 2 := by rw [← mul_pow, ← hu1]
      field_simp
      linear_combination -h4 - l ^ 2 * u ^ 2 * hε
    have h2 : y + u * ε = l⁻¹ * u := by rw [eq_inv_mul_iff_mul_eq₀ hl.ne']; exact hu1.symm
    rw [hNk, map_smul, map_add, map_add, map_smul, map_smul, map_smul, hGn, hGm, hGq]
    have : (1 : ℝ) • (l⁻¹ • n + y • m + z • (q : 𝕄)) + u • (ε • m + c • (q : 𝕄)) + (u ^ 2 / 2) • l • (q : 𝕄) =
        l⁻¹ • n + (y + u * ε) • m + (z + u * c + u ^ 2 / 2 * l) • (q : 𝕄) := by module
    rw [this, h2, h3]; module
  have hl1 : l = 1 := by
    have : l ^ 2 = 1 := by
      have := congrArg (· ^ 2) hlε
      simp only [mul_pow, hε, mul_one, one_pow] at this; exact this
    nlinarith
  have hε1 : ε = 1 := by rw [hl1, one_mul] at hlε; exact hlε
  subst hl1; subst hε1
  have hcy : c = y := by rw [hyc]; ring
  have hz : z = y ^ 2 / 2 := by rw [hyz]; ring
  subst hcy
  have hvec : ∀ w : ℝ × ℝ, horoVec m n q w = (1 : ℝ) • n + w.1 • m + ((w.1 ^ 2 + Real.exp w.2) / 2) • (q : 𝕄) := fun w => by
    rw [horoVec, one_smul]
  have hvq : ∀ w, Bm (horoVec m n q w) q = -1 := fun w => by rw [hvec, hcq]
  have hvm : ∀ w, Bm (horoVec m n q w) m = w.1 := fun w => by rw [hvec, hcm]
  have hvQ : ∀ w, Qm (horoVec m n q w) = -Real.exp w.2 := fun w => by rw [hvec, hcombQ]; ring
  have hv0 : ∀ w, horoVec m n q w ≠ 0 := fun w h => by
    have := hvq w; rw [h] at this; simp [Causal.Flat.minkB] at this
  have hGv : ∀ w, G (horoVec m n q w) = horoVec m n q (w.1 + c, w.2) := fun w => by
    rw [hvec, hvec, map_add, map_add, map_smul, map_smul, map_smul, hGn, hGm, hGq, hz]; module
  have hBq : ∀ σ ∈ HS.piece 2 (hypPiece b), Bm (σ : 𝕄) q < 0 := fun σ hσ => by
    rw [Causal.Flat.minkB_comm]; exact HypFirstCone.minkB_neg hq hσ
  have hQσ : ∀ σ ∈ HS.piece 2 (hypPiece b), Qm (σ : 𝕄) < 0 := fun σ hσ => minkQ_lt_zero_of_mem_hypPiece hσ
  have hval : Continuous fun σ : HS 2 => (σ : 𝕄) := continuous_subtype_val
  have hcB : ∀ v : 𝕄, Continuous fun σ : HS 2 => Bm (σ : 𝕄) v := fun v => by
    simp only [minkB_two]; fun_prop
  have hcQ : Continuous fun σ : HS 2 => Qm (σ : 𝕄) := by simp only [minkQ_two]; fun_prop
  set P : ℝ × ℝ → HS 2 := fun w => rayNormalize (HS.pole 2) (horoVec m n q w) with hP
  set U : HS 2 → ℝ × ℝ := fun σ => (Bm (σ : 𝕄) m / -Bm (σ : 𝕄) q, Real.log (-Qm (σ : 𝕄) / Bm (σ : 𝕄) q ^ 2)) with hU
  have hPc : Continuous P := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    have h1 : Continuous fun w : ℝ × ℝ => horoVec m n q w := by unfold horoVec; fun_prop
    exact ContinuousAt.comp (g := rayNormalize (HS.pole 2)) (continuousAt_rayNormalize _ (hv0 w)) h1.continuousAt
  have hPH : ∀ w, P w ∈ HS.piece 2 (hypPiece b) := fun w => by
    have h6 := inv_pos.2 (norm_pos_iff.2 (hv0 w))
    refine mem_hyp_of_neg hq ?_ ?_
    · rw [hP]; simp only; rw [coe_rayNormalize _ (hv0 w), Causal.Flat.minkQ_smul, hvQ]
      have := sq_pos_of_pos h6; have := Real.exp_pos w.2; nlinarith
    · rw [hP]; simp only; rw [coe_rayNormalize _ (hv0 w), Causal.Flat.minkB_smul_right, Causal.Flat.minkB_comm, hvq]; linarith
  refine ⟨c, P, U, fun hc0 => hg1 ?_, hPc, hPH, ?_, fun w => ?_, fun σ hσ => ?_, fun w => ?_, fun p hp hpq c' => ?_⟩
  · refine Subtype.ext (LinearEquiv.ext fun w => ?_)
    show G w = w
    rw [hdec w, map_add, map_add, map_smul, map_smul, map_smul, hGn, hGm, hGq, hz, hc0]; module
  · refine ContinuousOn.prodMk ((hcB m).continuousOn.div (hcB q).neg.continuousOn fun σ hσ => (neg_pos.2 (hBq σ hσ)).ne') ?_
    refine ContinuousOn.log (hcQ.neg.continuousOn.div ((hcB q).pow 2).continuousOn fun σ hσ => (sq_pos_of_neg (hBq σ hσ)).ne') fun σ hσ => ?_
    exact (div_pos (neg_pos.2 (hQσ σ hσ)) (sq_pos_of_neg (hBq σ hσ))).ne'
  · have h6 := norm_ne_zero_iff.2 (hv0 w)
    simp only [hU, hP]
    rw [coe_rayNormalize _ (hv0 w), Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, hvq, hvm, hvQ]
    refine Prod.ext ?_ ?_
    · show ‖horoVec m n q w‖⁻¹ * w.1 / -(‖horoVec m n q w‖⁻¹ * -1) = w.1
      field_simp
    · show Real.log (-(‖horoVec m n q w‖⁻¹ ^ 2 * -Real.exp w.2) / (‖horoVec m n q w‖⁻¹ * -1) ^ 2) = w.2
      rw [show -(‖horoVec m n q w‖⁻¹ ^ 2 * -Real.exp w.2) / (‖horoVec m n q w‖⁻¹ * -1) ^ 2 = Real.exp w.2 by field_simp, Real.log_exp]
  · have hB := hBq σ hσ
    have hQ := hQσ σ hσ
    simp only [hP]
    conv_rhs => rw [← rayNormalize_raySphere (HS.pole 2) σ]
    rw [rayNormalize_eq_rayNormalize_iff (hv0 _) (raySphere_ne_zero σ)]
    refine ⟨(-Bm (σ : 𝕄) q)⁻¹, inv_pos.2 (neg_pos.2 hB), ?_⟩
    have h1 := hdec (σ : 𝕄)
    have h2 : Qm (σ : 𝕄) = Bm (σ : 𝕄) m ^ 2 - 2 * (-Bm (σ : 𝕄) q) * (-Bm (σ : 𝕄) n) := by
      conv_lhs => rw [h1, hcombQ]
    rw [hvec]
    simp only [hU]
    rw [Real.exp_log (div_pos (neg_pos.2 hQ) (sq_pos_of_neg hB))]
    refine Eq.trans ?_ (congrArg (fun v : 𝕄 => (-Bm (σ : 𝕄) q)⁻¹ • v) h1).symm
    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul]
    have hB' : Bm (σ : 𝕄) q ≠ 0 := hB.ne
    congr 1
    · congr 1
      · congr 1; field_simp
      · congr 1; field_simp
    · congr 1; rw [h2]; field_simp; ring
  · simp only [hP]
    rw [smul_rayNormalize g (hv0 w)]
    exact congrArg _ (hGv w)
  · have h0 : Bm (p : 𝕄) q ≠ 0 := fun h => hpq (HypFirstCone.eq_of_null hq hp (by rw [Causal.Flat.minkB_comm]; exact h))
    have h1 : ContinuousAt (fun σ : HS 2 => -Qm (σ : 𝕄) / Bm (σ : 𝕄) q ^ 2) p :=
      hcQ.neg.continuousAt.div ((hcB q).pow 2).continuousAt (pow_ne_zero 2 h0)
    have h2 : -Qm (p : 𝕄) / Bm (p : 𝕄) q ^ 2 < Real.exp c' := by
      rw [HypFirstCone.minkQ_bd hp, neg_zero, zero_div]; exact Real.exp_pos _
    filter_upwards [h1.eventually (isOpen_Iio.mem_nhds h2)] with σ h3 hσ
    show Real.log _ < c'
    rw [Real.log_lt_iff_lt_exp (div_pos (neg_pos.2 (hQσ σ hσ)) (sq_pos_of_neg (hBq σ hσ)))]
    exact h3

end Model
/-! ## 2. The developed circle, for a parabolic holonomy with a fixed point -/

section Cover

variable {b : Bool} {D : ℝ → ℝ} {f : GTilde} {y₀ : ℝ}

/-- `f` parabolic with the fixed point `y₀`: `lor f ≠ 1` has one and only one fixed point on `∂ℍ²_b`, the point over `y₀`. -/
theorem fixed_bd (hpar : GTilde.IsParabolic f) (hy₀ : f y₀ = y₀) :
    lor f ≠ 1 ∧ lor f • bdPt b y₀ = bdPt b y₀ ∧ ∀ q ∈ HS.piece 2 (bdPiece b), lor f • q = q → q = bdPt b y₀ := by
  have key : ∀ y, lor f • bdPt b y = bdPt b y → ∃ n : ℤ, y - y₀ = n := fun y hy => by
    rw [← bdPt_apply] at hy
    obtain ⟨n, hn⟩ := HypExpDisc.bdPt_eq_iff.1 hy
    have h1 : GTilde.toPSL f • RP1.proj y = RP1.proj y := by
      rw [← GTilde.proj_apply]; exact RP1.proj_eq_proj_iff.2 ⟨n, by linarith⟩
    have h2 : GTilde.toPSL f • RP1.proj y₀ = RP1.proj y₀ := by rw [← GTilde.proj_apply, hy₀]
    obtain ⟨m, hm⟩ := RP1.proj_eq_proj_iff.1 (PSL2.IsParabolic.eq_of_smul_eq hpar h1 h2)
    exact ⟨m, by linarith⟩
  refine ⟨fun h => ?_, by rw [← bdPt_apply, hy₀], fun q hq hfq => ?_⟩
  · obtain ⟨n, hn⟩ := key (y₀ + 1 / 2) (by rw [h, one_smul])
    have h1 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h1
    omega
  · obtain ⟨y, rfl⟩ := HypExpDisc.exists_bdPt hq
    exact HypExpDisc.bdPt_eq_iff.2 (key y hfq)

/-- **The developed circle is `∂ℍ²_b` without the fixed point**, for `D` increasing. -/
theorem developed (hc : Continuous D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) (hpar : GTilde.IsParabolic f) (hy₀ : f y₀ = y₀) :
    (∀ s, bdPt b (D s) ≠ bdPt b y₀) ∧ ∀ p ∈ HS.piece 2 (bdPiece b), p ≠ bdPt b y₀ → ∃ s, bdPt b (D s) = p := by
  have hfix : ∀ y, f y = y → ∃ n : ℤ, y = y₀ + n := fun y hy => GTilde.IsParabolic.eq_add_int_of_fixed hpar hy₀ hy
  have hne : ∀ s, ¬ ∃ n : ℤ, D s = y₀ + n := fun s ⟨n, hn⟩ => by
    have h1 := hf s
    rw [hn, GTilde.map_add_int, hy₀, ← hn] at h1
    have := hD (show s < s + 1 by linarith)
    linarith
  refine ⟨fun s h => hne s ?_, fun p hp hpq => ?_⟩
  · obtain ⟨n, hn⟩ := HypExpDisc.bdPt_eq_iff.1 h
    exact ⟨n, by linarith⟩
  obtain ⟨x, rfl⟩ := HypExpDisc.exists_bdPt hp
  set k := ⌊D 0 - y₀⌋ with hk
  have hk1 : y₀ + k ≤ D 0 := by linarith [Int.floor_le (D 0 - y₀)]
  have hk2 : D 0 < y₀ + k + 1 := by linarith [Int.lt_floor_add_one (D 0 - y₀)]
  set x' := x + ((k - ⌊x - y₀⌋ : ℤ) : ℝ) with hx'
  have hx1 : y₀ + k ≤ x' := by rw [hx']; push_cast; linarith [Int.floor_le (x - y₀)]
  have hx2 : x' < y₀ + k + 1 := by rw [hx']; push_cast; linarith [Int.lt_floor_add_one (x - y₀)]
  have hxb : bdPt b x' = bdPt b x := ConeRecutCircle.bdPt_add_int b x _
  have hx3 : y₀ + k < x' := hx1.lt_of_ne fun h => hpq (by rw [← hxb, ← h, ConeRecutCircle.bdPt_add_int])
  have hk1' : y₀ + k < D 0 := hk1.lt_of_ne fun h => hne 0 ⟨k, h.symm⟩
  have hbet : ∀ L, f L = L → y₀ + k < L → L < y₀ + k + 1 → False := fun L hL h1 h2 => by
    obtain ⟨n, rfl⟩ := hfix L hL
    have h3 : k < n := by exact_mod_cast (by linarith : (k : ℝ) < n)
    have h4 : n < k + 1 := by exact_mod_cast (by linarith : (n : ℝ) < k + 1)
    omega
  suffices h : x' ∈ range D by
    obtain ⟨s, hs⟩ := h
    exact ⟨s, by rw [hs, hxb]⟩
  by_contra hno
  have hside : (∃ s, x' ≤ D s) → (∃ s, D s ≤ x') → False := fun h1 h2 =>
    hno (mem_range_of_exists_le_of_exists_ge hc h2 h1)
  by_cases hup : ∃ s, x' ≤ D s
  · -- all the values are above `x'`
    have hall : ∀ s, x' < D s := fun s => not_le.1 fun h => hside hup ⟨s, h⟩
    have hbb : BddBelow (range D) := ⟨x', by rintro _ ⟨s, rfl⟩; exact (hall s).le⟩
    have h1 := tendsto_atBot_ciInf hD.monotone hbb
    set L := ⨅ s, D s
    have h2 : Tendsto (fun s => D (s + 1)) atBot (𝓝 L) := h1.comp (tendsto_atBot_add_const_right _ 1 tendsto_id)
    have h3 : Tendsto (fun s => D (s + 1)) atBot (𝓝 (f L)) := by
      simp only [hf]; exact ((GTilde.continuous f).tendsto L).comp h1
    refine hbet L (tendsto_nhds_unique h3 h2) (hx3.trans_le (le_ciInf fun s => (hall s).le)) ((ciInf_le hbb 0).trans_lt hk2)
  · have hall : ∀ s, D s < x' := fun s => not_le.1 fun h => hup ⟨s, h⟩
    have hbb : BddAbove (range D) := ⟨x', by rintro _ ⟨s, rfl⟩; exact (hall s).le⟩
    have h1 := tendsto_atTop_ciSup hD.monotone hbb
    set L := ⨆ s, D s
    have h2 : Tendsto (fun s => D (s + 1)) atTop (𝓝 L) := h1.comp (tendsto_atTop_add_const_right _ 1 tendsto_id)
    have h3 : Tendsto (fun s => D (s + 1)) atTop (𝓝 (f L)) := by
      simp only [hf]; exact ((GTilde.continuous f).tendsto L).comp h1
    refine hbet L (tendsto_nhds_unique h3 h2) (hk1'.trans_le (le_ciSup hbb 0)) ((ciSup_le fun s => (hall s).le).trans_lt hx2)

end Cover

/-! ## 3. The fibres of the continued chart -/

section Quotient

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {j : HS 2 → M} {y₀ : ℝ}

/-- **`j ∘ g = j`**, `g = lor f` the holonomy: `j` an HS-map on `ℍ²_b` that continues a side map of the pair. No type is asked of `f`. -/
theorem invariant (hA : IsSingularHSSurface M A) (hP : IsHypSidePair A Z H b E D) (hf : ∀ s, D (s + 1) = f (D s))
    (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) :
    ∀ σ ∈ HS.piece 2 (hypPiece b), j (lor f • σ) = j σ := by
  haveI := hA.1.t2Space
  set g := lor f
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  have hgH : ∀ σ ∈ HS.piece 2 (hypPiece b), g • σ ∈ HS.piece 2 (hypPiece b) := fun σ hσ => (HS.smul_mem_piece_iff g).2 hσ
  obtain ⟨N, k, hk⟩ := hP.side (0 + 1)
  have h1 : j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D (0 + 1))] k := hP.germ_all hA hj h₀ _ hk
  have hk' : IsSideMap A H b E (fun s => D (s + 1)) 0 N k :=
    ConeRecutCircle.isSideMap_reparam (φ := fun s : ℝ => s + 1) (by fun_prop) hk (Eventually.of_forall fun s => by
      have := ConeRecutCircle.apply_add_int hP s 1
      rw [Int.cast_one] at this; exact this.symm) (Eventually.of_forall fun _ => rfl)
  have hk2 := ConeRecutCircle.isSideMap_smul (D₂ := D) hk' f⁻¹ (Eventually.of_forall fun s => by
    rw [hf, GTilde.inv_apply_apply])
  rw [ConeRecutCircle.lor_inv, inv_inv] at hk2
  have h2 : j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0)] fun σ => k (g • σ) := hP.germ_all hA hj h₀ _ hk2
  have h3 : Tendsto (fun σ : HS 2 => g • σ) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D (0 + 1))) := by
    rw [hf, bdPt_apply]
    exact tendsto_nhdsWithin_iff.2 ⟨(hc.tendsto _).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with σ hσ using hgH σ hσ⟩
  have h4 : j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0)] fun σ => j (g • σ) := by
    filter_upwards [h2, h3.eventually h1] with σ a1 a2
    rw [a1, a2]
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h4
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨τ, hτV, hτ⟩ := mem_closure_iff.1 (bdPt_mem_closure b (D 0)) _ hV'o hwV'
  have h5 : j =ᶠ[𝓝 τ] fun σ => j (g • σ) := by
    filter_upwards [hV'o.mem_nhds hτV, (isOpen_hyp b).mem_nhds hτ] with σ a1 a2 using hVV ⟨hV'V a1, a2⟩
  exact fun σ hσ => (hj.eqOn (hj.comp_smul (isOpen_hyp b) g hgH) (isOpen_hyp b) (isConnected_hyp b).isPreconnected hτ h5 hσ).symm

omit [TopologicalSpace M] in
/-- Invariance under all the powers. -/
theorem invariant_zpow {g : Causal.Flat.lorentz 2} (h : ∀ σ ∈ HS.piece 2 (hypPiece b), j (g • σ) = j σ) (n : ℤ) :
    ∀ σ ∈ HS.piece 2 (hypPiece b), j (g ^ n • σ) = j σ := by
  let S : Subgroup (Causal.Flat.lorentz 2) :=
    { carrier := {h | ∀ σ ∈ HS.piece 2 (hypPiece b), j (h • σ) = j σ}
      one_mem' := fun σ _ => by rw [one_smul]
      mul_mem' := fun {x y} hx hy σ hσ => by rw [mul_smul, hx _ ((HS.smul_mem_piece_iff y).2 hσ), hy σ hσ]
      inv_mem' := fun {x} hx σ hσ => by
        have := hx (x⁻¹ • σ) ((HS.smul_mem_piece_iff _).2 hσ)
        rw [smul_inv_smul] at this; exact this.symm }
  exact S.zpow_mem (show g ∈ S from h) n

/-- `lor` of a power. -/
theorem lor_zpow (f : GTilde) (n : ℤ) : lor (f ^ n) = lor f ^ n := by
  rw [lor, map_zpow, map_zpow]; rfl

/-- The development after `n` periods. -/
theorem zpow_dev (hf : ∀ s, D (s + 1) = f (D s)) (n : ℤ) : ∀ s, D (s + n) = (f ^ n) (D s) := by
  have h1 : ∀ (n : ℕ) s, D (s + n) = (f ^ n) (D s) := fun n => by
    induction n with
    | zero => intro s; simp
    | succ n ih =>
      intro s
      rw [show s + ((n + 1 : ℕ) : ℝ) = s + n + 1 by push_cast; ring, hf, ih, pow_succ', GTilde.coe_mul_apply f (f ^ n)]
  intro s
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast h1 n s
  · have h2 := h1 n (s + ((-(n : ℤ) : ℤ) : ℝ))
    rw [show s + ((-(n : ℤ) : ℤ) : ℝ) + (n : ℝ) = s by push_cast; ring] at h2
    rw [h2, zpow_neg, zpow_natCast, GTilde.inv_apply_apply]

/-- **The fibres of `j` are orbits of `g = lor f`**, for `f` parabolic with a fixed point and `D` increasing: `j P₁ = j P₂` gives `P₂ = gⁿ P₁`. -/
theorem fibres (hA : IsSingularHSSurface M A) (hP : IsHypSidePair A Z H b E D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s))
    (hpar : GTilde.IsParabolic f) (hy₀ : f y₀ = y₀) (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b)))
    {P₁ P₂ : HS 2} (h₁ : P₁ ∈ HS.piece 2 (hypPiece b)) (h₂ : P₂ ∈ HS.piece 2 (hypPiece b)) (h12 : j P₁ = j P₂) :
    ∃ n : ℤ, P₂ = lor f ^ n • P₁ := by
  haveI := hA.1.t2Space
  have hdev := developed (b := b) hP.contD hD hf hpar hy₀
  have hHo := isOpen_hyp b
  obtain ⟨g', hg', hgj⟩ := HypFirstCone.exists_smul_of_eq hj hHo h₁ h₂ h12
  have hinv : ∀ g : Causal.Flat.lorentz 2, ∀ σ ∈ HS.piece 2 (hypPiece b), g • σ ∈ HS.piece 2 (hypPiece b) := fun g σ hσ =>
    (HS.smul_mem_piece_iff g).2 hσ
  have hall : ∀ σ ∈ HS.piece 2 (hypPiece b), j (g' • σ) = j σ :=
    fun σ hσ => (hj.comp_smul hHo g' (hinv g')).eqOn hj hHo (isConnected_hyp b).isPreconnected h₁ hgj hσ
  have htend : ∀ s, Tendsto j (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)) (𝓝 (E s)) := fun s => by
    obtain ⟨N, k, hk⟩ := hP.side s
    exact (hk.tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' (hP.germ_all hA hj h₀ s hk).symm
  have hsm : ∀ (g : Causal.Flat.lorentz 2) (p : HS 2),
      Tendsto (fun σ : HS 2 => g • σ) (𝓝[HS.piece 2 (hypPiece b)] p) (𝓝[HS.piece 2 (hypPiece b)] (g • p)) := fun g p =>
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const_smul g).tendsto p).mono_left nhdsWithin_le_nhds, by
      filter_upwards [self_mem_nhdsWithin] with σ hσ using hinv g σ hσ⟩
  have hNB : ∀ s, (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)).NeBot := fun s =>
    mem_closure_iff_nhdsWithin_neBot.1 (bdPt_mem_closure b _)
  -- a point of the circle not sent to the fixed point
  obtain ⟨s, hs⟩ : ∃ s, g' • bdPt b (D s) ≠ bdPt b y₀ := by
    by_contra hcon
    push Not at hcon
    have h3 : bdPt b (D (1 / 2)) = bdPt b (D 0) := smul_left_cancel g' ((hcon _).trans (hcon 0).symm)
    obtain ⟨n, hn⟩ := (hP.fiber _ _).1 (hP.eq_of_bdPt_eq hA hj h₀ h3)
    have h4 : ((2 * n : ℤ) : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := Int.cast_injective h4
    omega
  obtain ⟨s', hs'⟩ := hdev.2 _ ((HS.smul_mem_piece_iff g').2 (bdPt_mem b (D s))) hs
  have hE : E s = E s' := by
    haveI := hNB s
    refine tendsto_nhds_unique (htend s) (((htend s').comp (hs' ▸ hsm g' _)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with σ hσ using hall σ hσ
  obtain ⟨n, hn⟩ := (hP.fiber s' s).1 hE.symm
  have hs'' : bdPt b (D s') = lor f ^ n • bdPt b (D s) := by
    rw [show s' = s + n by linarith, zpow_dev hf, bdPt_apply, lor_zpow]
  set h := (lor f ^ n)⁻¹ * g' with hh
  have hhw : h • bdPt b (D s) = bdPt b (D s) := by rw [hh, mul_smul, ← hs', hs'', inv_smul_smul]
  have hhj : ∀ σ ∈ HS.piece 2 (hypPiece b), j (h • σ) = j σ := fun σ hσ => by
    rw [hh, mul_smul, ← zpow_neg, invariant_zpow (invariant hA hP hf hj h₀) _ _ (hinv g' σ hσ), hall σ hσ]
  -- `h = 1`
  obtain ⟨N, k, hk⟩ := hP.side s
  have h5 := hP.germ_all hA hj h₀ s hk
  have h6 : ∀ᶠ σ in 𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s), h • σ = σ := by
    have h7 : Tendsto (fun σ : HS 2 => h • σ) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)) := by
      have := hsm h (bdPt b (D s)); rwa [hhw] at this
    have hNn : ∀ᶠ σ in 𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s), σ ∈ N := nhdsWithin_le_nhds (hk.isOpen.mem_nhds hk.mem)
    filter_upwards [h5, h7.eventually h5, hNn, h7.eventually hNn, self_mem_nhdsWithin] with σ a1 a2 a3 a4 a5
    exact hk.inj ⟨a4, subset_closure (hinv h σ a5)⟩ ⟨a3, subset_closure a5⟩ (by rw [← a1, ← a2, hhj σ a5])
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h6
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨τ, hτV, hτ⟩ := mem_closure_iff.1 (bdPt_mem_closure b (D s)) _ hV'o hwV'
  have h8 : h = 1 := lorentz_eq_of_eventually (σ := τ) (by
    filter_upwards [hV'o.mem_nhds hτV, hHo.mem_nhds hτ] with σ a1 a2
    rw [one_smul]; exact hVV ⟨hV'V a1, a2⟩)
  refine ⟨n, ?_⟩
  rw [hh, inv_mul_eq_one] at h8
  rw [h8, hg']

end Quotient

/-! ## 4. The region is `ℍ²_b/⟨g⟩` -/

section CuspMap

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {j : HS 2 → M} {g : Causal.Flat.lorentz 2} {q : HS 2} {P : ℝ × ℝ → HS 2} {U : HS 2 → ℝ × ℝ} {t : ℝ} {x : M}

/-- **The parabolic case without cone point.** `j` is an HS-map from `ℍ²_b` to `H`, invariant by `g`, whose fibres are orbits of `g`; `g ≠ 1` fixes `q`; `P`, `U`, `t` are horocyclic coordinates for `g`
(`exists_horo`). -/
structure IsCuspMap (A : SingularHSStructure M) (H : Set M) (b : Bool) (j : HS 2 → M) (g : Causal.Flat.lorentz 2) (q : HS 2)
    (P : ℝ × ℝ → HS 2) (U : HS 2 → ℝ × ℝ) (t : ℝ) : Prop where
  hs : IsHSMap A (HS.piece 2 (hypPiece b)) j
  maps : MapsTo j (HS.piece 2 (hypPiece b)) H
  inv : ∀ σ ∈ HS.piece 2 (hypPiece b), j (g • σ) = j σ
  fib : ∀ σ ∈ HS.piece 2 (hypPiece b), ∀ τ ∈ HS.piece 2 (hypPiece b), j σ = j τ → ∃ n : ℤ, τ = g ^ n • σ
  ne_one : g ≠ 1
  fix : g • q = q
  t_ne : t ≠ 0
  contP : Continuous P
  memP : ∀ z, P z ∈ HS.piece 2 (hypPiece b)
  contU : ContinuousOn U (HS.piece 2 (hypPiece b))
  UP : ∀ z, U (P z) = z
  PU : ∀ σ ∈ HS.piece 2 (hypPiece b), P (U σ) = σ
  smulP : ∀ z, g • P z = P (z.1 + t, z.2)
  far : ∀ p ∈ HS.piece 2 (bdPiece b), p ≠ q → ∀ c, ∀ᶠ σ in 𝓝 p, σ ∈ HS.piece 2 (hypPiece b) → (U σ).2 < c

namespace IsCuspMap

variable (h : IsCuspMap A H b j g q P U t)
include h

/-- The powers of `g` in the coordinates. -/
theorem zpowP (n : ℤ) : ∀ z, g ^ n • P z = P (z.1 + n * t, z.2) := by
  have h1 : ∀ (n : ℕ) z, g ^ n • P z = P (z.1 + n * t, z.2) := fun n => by
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [pow_succ', mul_smul, ih, h.smulP]
      congr 2; push_cast; ring
  intro z
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact_mod_cast h1 n z
  · rw [zpow_neg, zpow_natCast, inv_smul_eq_iff, h1]
    congr 1
    refine Prod.ext ?_ rfl
    push_cast; ring

/-- The fibres in the coordinates. -/
theorem eq_iff (z w : ℝ × ℝ) : j (P z) = j (P w) ↔ z.2 = w.2 ∧ ∃ n : ℤ, w.1 = z.1 + n * t := by
  constructor
  · intro h1
    obtain ⟨n, hn⟩ := h.fib _ (h.memP z) _ (h.memP w) h1
    have h2 := congrArg U hn
    rw [h.zpowP, h.UP, h.UP] at h2
    rw [h2]; exact ⟨rfl, n, rfl⟩
  · rintro ⟨h1, n, hn⟩
    have : w = (z.1 + n * t, z.2) := Prod.ext hn h1.symm
    rw [this, ← h.zpowP, invariant_zpow h.inv n _ (h.memP z)]

/-- `j ∘ P` is continuous. -/
theorem cont : Continuous fun z => j (P z) :=
  h.hs.1.comp_continuous h.contP h.memP

/-- `j ∘ P` is open. -/
theorem isOpenMap : IsOpenMap fun z => j (P z) := by
  rw [isOpenMap_iff_nhds_le]
  intro z V hV
  have h1 : (fun z => j (P z)) ⁻¹' V ∈ 𝓝 z := hV
  have h2 : HS.piece 2 (hypPiece b) ∩ U ⁻¹' ((fun z => j (P z)) ⁻¹' V) ∈ 𝓝 (P z) :=
    inter_mem ((isOpen_hyp b).mem_nhds (h.memP z))
      ((h.contU.continuousAt ((isOpen_hyp b).mem_nhds (h.memP z))).preimage_mem_nhds (by rw [h.UP]; exact h1))
  refine mem_of_superset (h.hs.image_mem_nhds (isOpen_hyp b) (h.memP z) h2) ?_
  rintro _ ⟨σ, ⟨hσ, hσV⟩, rfl⟩
  have h3 : j (P (U σ)) ∈ V := hσV
  rwa [h.PU σ hσ] at h3

/-- `j` and `j ∘ P` have the same image. -/
theorem image_eq : j '' HS.piece 2 (hypPiece b) = range fun z => j (P z) := by
  ext y
  constructor
  · rintro ⟨σ, hσ, rfl⟩; exact ⟨U σ, by simp only [h.PU σ hσ]⟩
  · rintro ⟨z, rfl⟩; exact ⟨P z, h.memP z, rfl⟩

/-- **At a point `x` of the closure of the image, the inverse of a chart `e` is `j ∘ G`**, one `G ∈ SO₀(1,2)`, on the points of `ℍ²_b` near `e x`. -/
theorem chart_eq [T2Space M] {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hxe : x ∈ e.source)
    (hx : x ∈ closure (j '' HS.piece 2 (hypPiece b))) {V : Set (HS 2)} (hV : V ∈ 𝓝 (e x)) :
    ∃ W, IsOpen W ∧ e x ∈ W ∧ W ⊆ e.target ∩ V ∧ ∃ G : Causal.Flat.lorentz 2, ∀ τ ∈ W ∩ HS.piece 2 (hypPiece b), e.symm τ = j (G • τ) := by
  obtain ⟨W, hWo, hxW, hWV, hWc⟩ := exists_nhds_isPreconnected b (inter_mem (e.open_target.mem_nhds (e.map_source hxe)) hV)
  obtain ⟨_, ⟨hy1, hy2⟩, σ, hσ, rfl⟩ := mem_closure_iff_nhds.1 hx _ (inter_mem (e.open_source.mem_nhds hxe)
    ((e.continuousAt hxe).preimage_mem_nhds (hWo.mem_nhds hxW)))
  obtain ⟨G, hG⟩ := h.hs.reading (isOpen_hyp b) hσ he hy1
  have hHo := isOpen_hyp b
  refine ⟨W, hWo, hxW, hWV, G⁻¹, ?_⟩
  have hGσ : e (j σ) = G • σ := hG.self_of_nhds
  have hc : Continuous fun τ : HS 2 => G⁻¹ • τ := continuous_const_smul G⁻¹
  refine (HypFirstCone.isHSMap_symm he (inter_subset_left.trans (hWV.trans inter_subset_left))).eqOn
    ((h.hs.comp_smul hHo G⁻¹ fun τ hτ => (HS.smul_mem_piece_iff _).2 hτ).mono inter_subset_right) (hWo.inter hHo) hWc
    (σ₀ := G • σ) ⟨hGσ ▸ hy2, (HS.smul_mem_piece_iff G).2 hσ⟩ ?_
  have h1 : Tendsto (fun τ : HS 2 => G⁻¹ • τ) (𝓝 (G • σ)) (𝓝 σ) := by
    have := hc.tendsto (G • σ); rwa [inv_smul_smul] at this
  filter_upwards [h1.eventually hG, h1.eventually ((h.hs.continuousAt hHo hσ).preimage_mem_nhds (e.open_source.mem_nhds hy1))] with τ a1 a2
  rw [smul_inv_smul] at a1
  exact (congrArg e.symm a1.symm).trans (e.left_inv a2)

/-- **No singular point of `H` is in the closure of the image**: `j` would be radial about it, with a regular limit. -/
theorem sing_notMem [T2Space M] (hH : H ∈ A.hypRegions b) (hx : x ∈ H ∩ A.sing) : x ∉ closure (j '' HS.piece 2 (hypPiece b)) := by
  intro hcl
  have hπ := Real.pi_pos
  obtain ⟨⟨L, _, C, hC, hp⟩, -⟩ := HypFirstCone.exists_link hH hx
  obtain ⟨X, hX⟩ := (isConnected_hyp b).nonempty
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece hX)
  obtain ⟨δ, Q, hQ⟩ := ConeRecut.exists_conePolar hC hp hX F
  set r := min δ (Real.pi / 4) with hr
  have hr0 : 0 < r := lt_min hQ.δ_pos (by positivity)
  obtain ⟨y, hy, σ, hσ, rfl⟩ := mem_closure_iff_nhds.1 hcl _ (hQ.nhds r hr0 (min_le_left _ _))
  have hreg := (h.hs.2 σ hσ).1
  obtain ⟨v, hv, hvy⟩ : j σ ∈ Q '' {v | v.1 ∈ Ioo 0 r} := hy.resolve_left fun h' => hreg (by rw [show j σ = x from h']; exact hx.2)
  have hrδ : ∀ {w : ℝ × ℝ}, w.1 ∈ Ioo 0 r → w.1 ∈ Ioo 0 δ := fun hw => ⟨hw.1, hw.2.trans_le (min_le_left _ _)⟩
  have hr4 : ∀ {w : ℝ × ℝ}, w.1 ∈ Ioo 0 r → w.1 < Real.pi / 4 := fun hw => hw.2.trans_le (min_le_right _ _)
  have hR := hQ.reads v (hrδ hv)
  obtain ⟨e, he, hye⟩ := A.exists_chart hreg
  obtain ⟨G, hG⟩ := h.hs.reading (isOpen_hyp b) hσ he hye
  obtain ⟨g', hg'⟩ := hR.read e he (hvy ▸ hye)
  have hHo := isOpen_hyp b
  have hinv : ∀ k : Causal.Flat.lorentz 2, ∀ σ ∈ HS.piece 2 (hypPiece b), k • σ ∈ HS.piece 2 (hypPiece b) := fun k σ hσ =>
    (HS.smul_mem_piece_iff k).2 hσ
  have hpol : ∀ {w : ℝ × ℝ}, 0 ≤ w.1 → w.1 < Real.pi / 4 → pol F w ∈ HS.piece 2 (hypPiece b) := fun {w} h1 h2 =>
    (ConeRecut.pol_mem_hypPiece_iff F hX h1 (by linarith) w.2).2 h2
  set k := G⁻¹ * g' with hk
  have hkv : k • pol F v = σ := by
    rw [hk, mul_smul, ← hg'.self_of_nhds, hvy, hG.self_of_nhds, inv_smul_smul]
  have hnear : Q =ᶠ[𝓝 v] fun w => j (k • pol F w) := by
    have h1 : Tendsto (fun w => k • pol F w) (𝓝 v) (𝓝 σ) := by
      have := ((continuous_const_smul k).comp (ConeRecut.continuous_pol F)).tendsto v
      rwa [Function.comp_apply, hkv] at this
    filter_upwards [hg', h1.eventually hG, hR.cont.preimage_mem_nhds (e.open_source.mem_nhds (hvy ▸ hye)),
      h1.eventually ((h.hs.continuousAt hHo hσ).preimage_mem_nhds (e.open_source.mem_nhds hye))] with w a1 a2 a3 a4
    refine e.injOn a3 a4 ?_
    rw [a1, a2, hk, mul_smul, smul_inv_smul]
  have hW : IsPreconnected (Ioo 0 r ×ˢ (univ : Set ℝ)) := isPreconnected_Ioo.prod isPreconnected_univ
  have hall := ConeRecut.eqOn_of_reads (A := A) (F := F) (J := Q) (J' := fun w => j (k • pol F w)) hW
    (fun w hw => hQ.lt_pi (hrδ hw.1)) (fun w hw => hQ.reads w (hrδ hw.1))
    (fun w hw => ConeRecut.reads_of_isHSMap (h.hs.comp_smul hHo k (hinv k)) hHo (hpol hw.1.1.le (hr4 hw.1)))
    (v₀ := v) ⟨hv, trivial⟩ hnear
  -- along a direction
  have h1 : Tendsto (fun s : ℝ => Q (s, 0)) (𝓝[>] 0) (𝓝 x) := fun N hN => by
    obtain ⟨ε, hε, -, hsub⟩ := hQ.small N hN
    rw [mem_map]
    filter_upwards [Ioo_mem_nhdsGT hε] with s hs using hsub (s, 0) hs
  have hkX : k • X ∈ HS.piece 2 (hypPiece b) := hinv k X hX
  have h2 : Tendsto (fun s : ℝ => Q (s, 0)) (𝓝[>] 0) (𝓝 (j (k • X))) := by
    have h3 : Tendsto (fun s : ℝ => k • pol F (s, 0)) (𝓝 0) (𝓝 (k • X)) := by
      have := ((continuous_const_smul k).comp ((ConeRecut.continuous_pol F).comp
        (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))).tendsto (0 : ℝ)
      simp only [Function.comp_apply, id] at this
      rwa [ConeRecut.pol_zero] at this
    refine (((h.hs.continuousAt hHo hkX).tendsto.comp h3).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr0] with s hs
    exact ((hall (s, 0) ⟨hs, trivial⟩).self_of_nhds).symm
  exact (h.hs.2 _ hkX).1 (tendsto_nhds_unique h2 h1 ▸ hx.2)

/-- **`j` is onto `H`.** -/
theorem onto [T2Space M] (hH : H ∈ A.hypRegions b) : j '' HS.piece 2 (hypPiece b) = H := by
  refine Subset.antisymm h.maps.image_subset ?_
  refine (SingularHSStructure.isConnected_of_mem_hypRegions hH).isPreconnected.subset_of_closure_inter_subset
    (by rw [h.image_eq]; exact h.isOpenMap.isOpen_range) ?_ ?_
  · obtain ⟨σ, hσ⟩ := (isConnected_hyp b).nonempty
    exact ⟨j σ, h.maps hσ, σ, hσ, rfl⟩
  · rintro x ⟨hx, hxH⟩
    have hs : x ∉ A.sing := fun hs => h.sing_notMem hH ⟨hxH, hs⟩ hx
    obtain ⟨e, he, hxe⟩ := A.exists_chart hs
    obtain ⟨W, -, hxW, -, G, hG⟩ := h.chart_eq he hxe hx univ_mem
    have hex : e x ∈ HS.piece 2 (hypPiece b) := by
      rw [HS.mem_piece_iff_region]
      exact (A.mem_regPiece_iff_region he hxe).1 ((PhotonSides.hypRegions_subset hH hxH).resolve_right fun h' => hs (A.singPiece_subset_sing _ h'))
    have := hG _ ⟨hxW, hex⟩
    rw [e.left_inv hxe] at this
    exact ⟨G • e x, (HS.smul_mem_piece_iff G).2 hex, this.symm⟩

/-- `H` has no singular point. -/
theorem sing_eq [T2Space M] (hH : H ∈ A.hypRegions b) : H ∩ A.sing = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => h.sing_notMem hH hx (subset_closure ?_)
  rw [h.onto hH]; exact hx.1

/-- **`H` is an open annulus.** -/
theorem annulus [T2Space M] (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) : IsOpenAnnulus H := by
  refine ⟨hA.isOpen_of_mem_hypRegions hH, ?_⟩
  have hπ := Real.pi_pos
  have ht := h.t_ne
  let ψ : ℝ × ℝ → H := fun z => ⟨j (P z), h.maps (h.memP z)⟩
  have hψc : Continuous ψ := h.cont.subtype_mk _
  have hψo : IsOpenMap ψ := fun O hO => by
    have := (h.isOpenMap O hO).preimage (continuous_subtype_val : Continuous (Subtype.val : H → M))
    convert this using 1
    ext y
    exact ⟨fun ⟨z, hz, hy⟩ => ⟨z, hz, congrArg Subtype.val hy⟩, fun ⟨z, hz, hy⟩ => ⟨z, hz, Subtype.ext hy⟩⟩
  have hψs : Function.Surjective ψ := fun y => by
    have : (y : M) ∈ range fun z => j (P z) := by rw [← h.image_eq, h.onto hH]; exact y.2
    obtain ⟨z, hz⟩ := this
    exact ⟨z, Subtype.ext hz⟩
  let π : ℝ × ℝ → Circle × ℝ := Prod.map (fun u => Circle.exp (u * (2 * Real.pi / t))) id
  have hc : (2 * Real.pi / t) ≠ 0 := by positivity
  have hπc : Continuous π := ((map_continuous Circle.exp).comp (by fun_prop)).prodMap continuous_id
  have hπo : IsOpenMap π :=
    (isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulRight₀ _ hc).isOpenMap).prodMap IsOpenMap.id
  have hπs : Function.Surjective π := Function.Surjective.prodMap (fun w => by
    refine ⟨Complex.arg w / (2 * Real.pi / t), ?_⟩
    show Circle.exp (Complex.arg w / (2 * Real.pi / t) * (2 * Real.pi / t)) = w
    rw [div_mul_cancel₀ _ hc, Circle.exp_arg]) Function.surjective_id
  have hker : Setoid.ker ψ = Setoid.ker π := by
    ext z w
    rw [Setoid.ker_def, Setoid.ker_def]
    have h1 : ψ z = ψ w ↔ j (P z) = j (P w) := Subtype.ext_iff
    have h2 : π z = π w ↔ Circle.exp (z.1 * (2 * Real.pi / t)) = Circle.exp (w.1 * (2 * Real.pi / t)) ∧ z.2 = w.2 := Prod.ext_iff
    rw [h1, h2, h.eq_iff, Circle.exp_eq_exp, and_comm]
    refine and_congr_left fun _ => ⟨fun ⟨n, hn⟩ => ⟨-n, ?_⟩, fun ⟨n, hn⟩ => ⟨-n, ?_⟩⟩
    · rw [hn]; push_cast; field_simp; ring
    · field_simp at hn; push_cast; linarith
  have h1 : Nonempty (Quotient (Setoid.ker ψ) ≃ₜ Circle × ℝ) := by
    rw [hker]; exact ⟨Topology.IsQuotientMap.homeomorph (f := ⟨π, hπc⟩) (hπo.isQuotientMap hπc hπs)⟩
  obtain ⟨k⟩ := h1
  exact ⟨(Topology.IsQuotientMap.homeomorph (f := ⟨ψ, hψc⟩) (hψo.isQuotientMap hψc hψs)).symm.trans k⟩

end IsCuspMap

end CuspMap

/-! ## 5. The other end of `H`, and `H̄` -/

section End

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {x : M}

/-- A light-like apex with a direction tangent to `∂ℍ²` is not an isolated photon. -/
theorem photon_not_isolated_of_zero {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (BiSusp L)} (hxφ : x ∈ φ.source) (hφ : A.IsIso Δ.suspStructure φ) (h0 : BiSusp.ht (φ x) = 0)
    (hp : Qm (C.pt : 𝕄) = 0) {z : ℝ} (hz : Δ.photonB z = 0) {O : Set M} (hO : O ∈ 𝓝 x) : ∃ y ∈ O ∩ A.photonPart, y ≠ x := by
  haveI := C.nonempty
  have hφx : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have hV : φ '' (O ∩ φ.source) ∩ {q | BiSusp.ht q < 1} ∈ 𝓝 (BiSusp.north L) := by
    refine inter_mem ?_ ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds
      (show BiSusp.ht (BiSusp.north L) < 1 from by
        rw [show BiSusp.ht (BiSusp.north L) = 0 from rfl]; exact one_pos))
    rw [← hφx]
    exact φ.image_mem_nhds hxφ (inter_mem hO (φ.open_source.mem_nhds hxφ))
  obtain ⟨_, ⟨⟨⟨y, ⟨hyU, hyφ⟩, rfl⟩, hq1⟩, hqph⟩, hqN⟩ := Δ.north_photon_not_isolated hp hz _ hV
  have hq1' : BiSusp.ht (φ y) < 1 := hq1
  have hqp : φ y ∉ BiSusp.poles L := by
    rintro (h' | h')
    · exact hqN (BiSusp.eq_north_of_ht h')
    · rw [show BiSusp.ht (φ y) = Real.pi from h'] at hq1'; linarith [Real.pi_gt_three]
  have hys : y ∉ A.sing := fun hs => hqp ((hφ.1 y hyφ).2 hs)
  refine ⟨y, ⟨hyU, ?_⟩, fun hyx => hqN (by rw [hyx, hφx])⟩
  refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hys).2 fun e he hye => ?_
  have hsupp : φ y ∈ support Δ.suspAtlas := by rw [Δ.support_suspAtlas]; exact hqp
  obtain ⟨e', he', hye'⟩ := mem_support.1 hsupp
  obtain ⟨g, hg⟩ := hφ.2 y hyφ hys e he hye e' he' hye'
  have hbd := (SingularHSStructure.mem_photonPart_iff_of_notMem_sing (A := Δ.suspStructure) hqp).1 hqph e' he' hye'
  rw [hg.self_of_nhds] at hbd
  rcases hbd with hb | hb
  · exact Or.inl ((HS.smul_mem_piece_iff _).1 hb)
  · exact Or.inr ((HS.smul_mem_piece_iff _).1 hb)

/-- **A singular photon with a punctured neighbourhood inside a hyperbolic region is cuspidal.** No hypothesis on degrees. -/
theorem isCuspidalAt_of_punctured (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hxs : x ∈ A.sing) (hxp : x ∈ A.photonPart)
    (hxH : x ∈ closure H) {V : Set M} (hV : V ∈ 𝓝 x) (hVH : V \ {x} ⊆ H) : HSAnnulusFill.IsCuspidalAt A x := by
  obtain ⟨L, _, C, hC⟩ := hA.hasApexLinks x hxs
  have hp := hC.mem_photonPart_iff_minkQ.1 hxp
  have hb : ∃ b', C.pt ∈ HS.piece 2 (bdPiece b') := by
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨b', hb'⟩ := hb
  have hxH' : x ∉ H := HSAnnulusFill.notMem_of_isRegion (Or.inr ⟨b, hH⟩) hxp
  have hno : ∀ {k : ℤ}, 2 ≤ k → (∀ Δ : C.DevData, ((({z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}.ncard : ℕ)) : ℤ) = k) → False := fun {k} hk hn => by
    obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := id hC
    have hk0 : ({z ∈ Ico (0 : ℝ) 1 | Δ.photonB z = 0}).ncard ≠ 0 := by have := hn Δ; omega
    obtain ⟨z, -, hz⟩ := Set.nonempty_of_ncard_ne_zero hk0
    obtain ⟨y, ⟨hyV, hyP⟩, hyx⟩ := photon_not_isolated_of_zero hxφ hφ h0 hp hz hV
    exact Set.disjoint_left.1 (RegionFrontier.disjoint_photonPart_of_mem_hypRegions hH) (hVH ⟨hyV, hyx⟩) hyP
  rcases LeafEndsNoTachyon.link_types hb' with h | h | ⟨k, -, hk, -, ⟨c, h⟩ | h⟩
  · exact ⟨L, inferInstance, C, hC, b', h⟩
  · exfalso
    obtain ⟨-, -, -, V', hV', hVd⟩ := PhotonSides.extremeBTZ_germ hC h
    obtain ⟨y, ⟨hy, hy'⟩, hyH⟩ := mem_closure_iff_nhds.1 hxH _ (inter_mem hV hV')
    exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) (PhotonSides.hypRegions_subset hH hyH) (hVd ⟨hy', fun h' => hxH' (h' ▸ hyH)⟩)
  · exact (hno hk fun Δ => (Δ.ncard_zeros_of_lightlike h).2).elim
  · exact (hno hk fun Δ => Δ.ncard_zeros_of_trivialHolonomy hp h).elim

variable {j : HS 2 → M} {g : Causal.Flat.lorentz 2} {q : HS 2} {P : ℝ × ℝ → HS 2} {U : HS 2 → ℝ × ℝ} {t : ℝ}

namespace IsCuspMap

variable (h : IsCuspMap A H b j g q P U t)
include h

/-- A point of `H` in the closure of the part of height `> c` has height `≥ c`. -/
theorem le_of_mem_closure {c : ℝ} {z : ℝ × ℝ} (hz : j (P z) ∈ closure ((fun z => j (P z)) '' {z | c < z.2})) : c ≤ z.2 := by
  by_contra hlt
  have h1 : (fun z => j (P z)) '' {w : ℝ × ℝ | w.2 < c} ∈ 𝓝 (j (P z)) :=
    (h.isOpenMap _ (isOpen_lt continuous_snd continuous_const)).mem_nhds ⟨z, not_le.1 hlt, rfl⟩
  obtain ⟨_, ⟨w, hw, rfl⟩, w', hw', he⟩ := mem_closure_iff_nhds.1 hz _ h1
  have h2 := ((h.eq_iff _ _).1 he).1
  have h3 : w.2 < c := hw
  have h4 : c < w'.2 := hw'
  linarith

/-- **No regular photon is in the closure of a part of height `> c`.** -/
theorem photon_notMem [T2Space M] (hH : H ∈ A.hypRegions b)
    (hx : x ∈ A.photonPart) (hs : x ∉ A.sing) (c : ℝ) : x ∉ closure ((fun z => j (P z)) '' {z | c < z.2}) := by
  intro hcl
  have hsub : (fun z => j (P z)) '' {z | c < z.2} ⊆ j '' HS.piece 2 (hypPiece b) := by
    rintro _ ⟨z, -, rfl⟩; exact ⟨P z, h.memP z, rfl⟩
  have hxim := closure_mono hsub hcl
  have hxH : x ∈ closure H := by rw [← h.onto hH]; exact hxim
  obtain ⟨e, he, hxe⟩ := A.exists_chart hs
  have hp := HypFirstCone.apply_mem_bd hH hxH hx hs he hxe
  obtain ⟨W, hWo, hxW, hWt, G, hG⟩ := h.chart_eq he hxe hxim univ_mem
  have hGc : Continuous fun τ : HS 2 => G • τ := continuous_const_smul G
  by_cases hGp : G • e x = q
  · -- then `e.symm` is invariant by a parabolic element fixing `e x`
    set k := G⁻¹ * g * G with hk
    have hkp : k • e x = e x := by
      rw [hk, mul_smul, mul_smul, hGp, h.fix, ← hGp, inv_smul_smul]
    have hkc : Tendsto (fun τ : HS 2 => k • τ) (𝓝 (e x)) (𝓝 (e x)) := by
      have := (continuous_const_smul k : Continuous fun τ : HS 2 => k • τ).tendsto (e x); rwa [hkp] at this
    obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 (inter_mem (hWo.mem_nhds hxW) (hkc.eventually (hWo.mem_nhds hxW)))
    obtain ⟨τ, hτV, hτ⟩ := mem_closure_iff.1 (by rw [closure_hyp]; exact Or.inr hp : e x ∈ closure (HS.piece 2 (hypPiece b))) V hVo hxV
    have hk1 : k = 1 := lorentz_eq_of_eventually (σ := τ) (by
      filter_upwards [hVo.mem_nhds hτV, (isOpen_hyp b).mem_nhds hτ] with σ a1 a2
      have a3 : k • σ ∈ HS.piece 2 (hypPiece b) := (HS.smul_mem_piece_iff k).2 a2
      rw [one_smul]
      refine e.symm.injOn (hWt (hVW a1).2).1 (hWt (hVW a1).1).1 ?_
      rw [hG _ ⟨(hVW a1).2, a3⟩, hG _ ⟨(hVW a1).1, a2⟩, hk, mul_smul, mul_smul, smul_inv_smul,
        h.inv _ ((HS.smul_mem_piece_iff G).2 a2)])
    refine h.ne_one ?_
    have : g = G * k * G⁻¹ := by rw [hk]; group
    rw [this, hk1, mul_one, mul_inv_cancel]
  · have h1 := h.far _ ((HS.smul_mem_piece_iff G).2 hp) hGp c
    obtain ⟨_, ⟨⟨a1, a2⟩, a3⟩, z, hz, rfl⟩ := mem_closure_iff_nhds.1 hcl _ (inter_mem (inter_mem (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).preimage_mem_nhds (hWo.mem_nhds hxW)))
      ((hGc.continuousAt.comp (e.continuousAt hxe)).eventually h1))
    have h2 : e (j (P z)) ∈ HS.piece 2 (hypPiece b) := by
      rw [HS.mem_piece_iff_region]
      exact (A.mem_regPiece_iff_region he a1).1 ((PhotonSides.hypRegions_subset hH (h.maps (h.memP z))).resolve_right fun h' =>
        (h.hs.2 _ (h.memP z)).1 (A.singPiece_subset_sing _ h'))
    have h3 := hG _ ⟨a2, h2⟩
    have h4 : G • e (j (P z)) ∈ HS.piece 2 (hypPiece b) := (HS.smul_mem_piece_iff G).2 h2
    rw [e.left_inv a1, ← h.PU _ h4, h.eq_iff] at h3
    have h5 : (U (G • e (j (P z)))).2 < c := a3 h4
    have h6 : c < z.2 := hz
    linarith [h3.1]

/-- **There is a cuspidal photon in `closure H`**, `closure H` compact. That there is only one is in the proof of `isOpenDisk`. -/
theorem exists_cuspidal (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H)) :
    ∃ x ∈ closure H, HSAnnulusFill.IsCuspidalAt A x := by
  haveI := hA.1.t2Space
  have hHo := hA.isOpen_of_mem_hypRegions hH
  set ψ : ℝ × ℝ → M := fun z => j (P z) with hψ
  have hψH : ∀ z, ψ z ∈ H := fun z => h.maps (h.memP z)
  have hψs : ∀ y ∈ H, ∃ z, ψ z = y := fun y hy => by
    have : y ∈ range ψ := by rw [← h.image_eq, h.onto hH]; exact hy
    exact this
  set K : ℝ → Set M := fun c => closure (ψ '' {z | c < z.2}) with hK
  have hKH : ∀ c, K c ⊆ closure H := fun c => closure_mono (by rintro _ ⟨z, -, rfl⟩; exact hψH z)
  obtain ⟨x, hx⟩ : (⋂ n : ℕ, K n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun n : ℕ => K n) (fun n => ?_) (fun n => ?_)
      (hcpt.of_isClosed_subset isClosed_closure (hKH _)) fun n => isClosed_closure
    · refine closure_mono (image_mono fun z hz => ?_)
      have : ((n + 1 : ℕ) : ℝ) < z.2 := hz
      push_cast at this
      show (n : ℝ) < z.2
      linarith
    · exact ⟨ψ (0, n + 1), subset_closure ⟨_, by show (n : ℝ) < n + 1; linarith, rfl⟩⟩
  rw [mem_iInter] at hx
  have hxcl : x ∈ closure H := hKH _ (hx 0)
  have hxH : x ∉ H := fun hxH => by
    obtain ⟨z, rfl⟩ := hψs x hxH
    obtain ⟨n, hn⟩ := exists_nat_gt z.2
    linarith [h.le_of_mem_closure (hx n)]
  have hfront : ∀ y ∈ closure H, y ∉ H → y ∈ A.photonPart := fun y hy hyH =>
    RegionFrontier.IsRegion.frontier_subset hA (Or.inr ⟨b, hH⟩) (by rw [hHo.frontier_eq]; exact ⟨hy, hyH⟩)
  have hxp := hfront x hxcl hxH
  have hxs : x ∈ A.sing := by
    by_contra hs
    exact h.photon_notMem hH hxp hs _ (hx 0)
  -- the circle of height `0`
  set S := ψ '' (Icc 0 |t| ×ˢ {(0 : ℝ)}) with hS
  have hSc : IsCompact S := (isCompact_Icc.prod isCompact_singleton).image h.cont
  have hSall : ∀ z : ℝ × ℝ, z.2 = 0 → ψ z ∈ S := fun z hz => by
    have ht : 0 < |t| := abs_pos.2 h.t_ne
    obtain ⟨n, hn, -⟩ := existsUnique_zsmul_near_of_pos ht z.1
    rw [zsmul_eq_mul, zsmul_eq_mul] at hn
    push_cast at hn
    refine ⟨(z.1 - n * |t|, 0), ⟨⟨by simp only; linarith [hn.1], by simp only; linarith [hn.2]⟩, rfl⟩, ?_⟩
    refine (h.eq_iff _ _).2 ⟨hz.symm, ?_⟩
    rcases abs_choice t with h' | h'
    · exact ⟨n, by simp only [h']; ring⟩
    · exact ⟨-n, by simp only [h']; push_cast; ring⟩
  have hxS : x ∉ S := by rintro ⟨z, -, rfl⟩; exact hxH (hψH z)
  haveI := hA.2.1
  obtain ⟨V₁, hV₁, hV₁s⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨x, hxs⟩} : Set A.sing)).mem_nhds rfl)
  have hV₁' : ∀ y ∈ V₁, y ∈ A.sing → y = x := fun y hy hys =>
    congrArg Subtype.val (hV₁s (show (⟨y, hys⟩ : A.sing) ∈ _ from hy))
  obtain ⟨e₀, he₀⟩ := hA.1.exists_chart x
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
  obtain ⟨V, hV, hVsub, hVc⟩ := exists_isPreconnected_diff_singleton_of_chart hrank e₀ he₀
    (inter_mem hV₁ (hSc.isClosed.isOpen_compl.mem_nhds hxS))
  have hVH : V \ {x} ⊆ ψ '' {z | 0 < z.2} := by
    refine hVc.subset_of_closure_inter_subset (h.isOpenMap _ (isOpen_lt continuous_const continuous_snd)) ?_ ?_
    · obtain ⟨y, hyV, hy⟩ := mem_closure_iff_nhds.1 (hx 0) V hV
      rw [Nat.cast_zero] at hy
      refine ⟨y, ⟨hyV, fun h' => hxH ?_⟩, hy⟩
      obtain ⟨z, -, rfl⟩ := hy
      exact (mem_singleton_iff.1 h') ▸ hψH z
    · rintro y ⟨hy, hyV, hyx⟩
      have hyx' : y ≠ x := hyx
      by_cases hyH : y ∈ H
      · obtain ⟨z, rfl⟩ := hψs y hyH
        refine ⟨z, (h.le_of_mem_closure hy).lt_of_ne fun h0 => (hVsub hyV).2 (hSall z h0.symm), rfl⟩
      · exact absurd hy (h.photon_notMem hH (hfront y (hKH 0 hy) hyH) (fun hs => hyx' (hV₁' y (hVsub hyV).1 hs)) 0)
  exact ⟨x, hxcl, isCuspidalAt_of_punctured hA hH hxs hxp hxcl hV (hVH.trans (by rintro _ ⟨z, -, rfl⟩; exact hψH z))⟩

/-- **`H̄` is an open disc**, if `closure H` is compact and contains a regular photon. -/
theorem isOpenDisk (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hreg : ∃ y ∈ closure H, y ∈ A.photonPart ∧ y ∉ A.sing) :
    IsOpenDisk (HyphypNonPositive.hypCompletion A H) := by
  haveI := hA.1.t2Space
  have hR := h.annulus hA hH
  obtain ⟨x, hx, hxc⟩ := h.exists_cuspidal hA hH hcpt
  refine (HSAnnulusFill.hypCompletion_isOpenDisk_iff hA hH hR hcpt).2 ⟨x, ⟨hx, hxc⟩, fun y ⟨hy, hyc⟩ => ?_⟩
  by_contra hne
  obtain ⟨h1, -, -⟩ := (HSAnnulusFill.isPuncture_of_cuspidal hA hH hxc hx).sphere
    (HSAnnulusFill.isPuncture_of_cuspidal hA hH hyc hy) (Ne.symm hne) hcpt hR
  obtain ⟨z, hz, hzp, hzs⟩ := hreg
  rw [h1] at hz
  have hcs : ∀ {w}, HSAnnulusFill.IsCuspidalAt A w → w ∈ A.sing := fun ⟨_, _, _, hC, _⟩ => hC.mem_sing
  rcases hz with rfl | rfl | hz
  · exact hzs (hcs hyc)
  · exact hzs (hcs hxc)
  · exact Set.disjoint_left.1 (RegionFrontier.disjoint_photonPart_of_mem_hypRegions hH) hz hzp

end IsCuspMap

end End

/-! ## 6. The cone points, one after the other -/

section Induction

/-- **The parabolic case, when a chart at `Z` continues to all of `ℍ²_b`** (`j`, alternative (a) of `GX.HypFirstCone.first_cone`): `H` has no singular point, is an open annulus, and `H̄` is an open disc.
`D` increasing. -/
theorem isOpenDisk_of_full {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
    {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {j : HS 2 → M} (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (hcpt : IsCompact (closure H)) (hP : IsHypSidePair A Z H b E D) (hD : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s))
    (hpar : GTilde.IsParabolic f) (hfix : ∃ y, f y = y) (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) :
    H ∩ A.sing = ∅ ∧ IsOpenAnnulus H ∧ IsOpenDisk (HyphypNonPositive.hypCompletion A H) := by
  haveI := hA.1.t2Space
  obtain ⟨y₀, hy₀⟩ := hfix
  obtain ⟨h1, h2, h3⟩ := fixed_bd (b := b) hpar hy₀
  obtain ⟨t, P, U, ht, hPc, hPm, hUc, hUP, hPU, hgP, hfar⟩ := exists_horo (bdPt_mem b y₀) h1 h2 h3
  have h : IsCuspMap A H b j (lor f) (bdPt b y₀) P U t :=
    ⟨hj, HypExpDisc.mapsTo_of_side hH hj h₀, invariant hA hP hf hj h₀, fun σ hσ τ hτ hst =>
      fibres hA hP hD hf hpar hy₀ hj h₀ hσ hτ hst, h1, h2, ht, hPc, hPm, hUc, hUP, hPU, hgP, hfar⟩
  obtain ⟨a, ha, -⟩ := (hP.eventually_regular hA 0).exists
  obtain ⟨N, k, hk⟩ := hP.side a
  exact ⟨h.sing_eq hH, h.annulus hA hH, h.isOpenDisk hA hH hcpt ⟨E a, ConeRecutCircle.IsCircleRecut.mem_closure_of_pair hP a,
    AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha), ha⟩⟩

universe u

/-- **What a re-cut at `x` keeps**: in `U` the closure of `H` is compact, its cone angles are `≤ 2π`, it has fewer singular points, and if its completion for `A′` is an open disc, so is `H̄`. -/
theorem recut_keeps {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {x : M} {X : HS 2}
    {F : TFrame X} {θ a' a₁ b₁ b' t₁ t₂ : ℝ} {j : HS 2 → M} {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {η : ℝ ≃ₜ ℝ}
    (S : ConeRecutCircle.IsCircleRecut A Z H b x F θ a' a₁ b₁ b' t₁ t₂ j U A' η) (hcpt : IsCompact (closure H))
    (hxs : x ∈ A.sing) (hang : HypDegreeZero.AnglesLe A H) :
    IsCompact (closure (Subtype.val ⁻¹' H : Set U)) ∧ HypDegreeZero.AnglesLe A' (Subtype.val ⁻¹' H) ∧
      ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing).ncard < (H ∩ A.sing).ncard ∧
      (IsOpenDisk (HyphypNonPositive.hypCompletion A' (Subtype.val ⁻¹' H)) → IsOpenDisk (HyphypNonPositive.hypCompletion A H)) := by
  have hA := S.isSurface
  have hR := S.recut
  have hj := S.isHSMap
  have hHU := S.closure_subset
  have hHU' : H ⊆ U := subset_closure.trans hHU
  have hoe : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have hcl : closure (Subtype.val ⁻¹' H : Set U) = Subtype.val ⁻¹' closure H :=
    (hoe.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val H).symm
  have himg : ∀ {T : Set M}, T ⊆ U → (Subtype.val '' (Subtype.val ⁻¹' T : Set U) : Set M) = T := fun {T} hT => by
    rw [image_preimage_eq_iff, Subtype.range_coe]; exact hT
  have hlinks : ∀ (z : U), z ∈ A'.sing → ∀ {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L),
      A.IsApexLink (z : M) C ↔ A'.IsApexLink z C := fun z hz L _ C => by
    obtain ⟨ψ, hs, hψ, hiso⟩ := hR.outside
    have hz' := hz
    rw [hR.sing_eq] at hz'
    have hzs : z ∈ ψ.source := by
      rw [hs]
      rintro (h1' | ⟨_, ⟨v, hv, rfl⟩, h1'⟩)
      · exact hz'.2 h1'
      · exact (hj.2 _ ⟨v, ⟨⟨hv.1.1, hv.1.2.trans S.t₁_lt_t₂⟩, Icc_subset_Ioo S.lt_a S.lt_b' hv.2⟩, rfl⟩).1 (h1' ▸ hz'.1)
    have := ConeRecut.isApexLink_iff_of_isIso hiso hzs C
    rwa [hψ] at this
  have hsing : (Subtype.val '' ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing) : Set M) = (H ∩ A.sing) \ {x} := by
    rw [hR.sing_eq, ← preimage_inter, himg (inter_subset_left.trans hHU')]
    ext y; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  refine ⟨by rw [hcl]; exact hoe.isInducing.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hHU) |>.2 hcpt, fun z hz => ?_, ?_, fun hdisc => ?_⟩
  · have h9 : (z : M) ∈ H ∩ A.sing := ⟨hz.1, by have := hz.2; rw [hR.sing_eq] at this; exact this.1⟩
    obtain ⟨L, i, C, hC, hθ⟩ := hang z h9
    exact ⟨L, i, C, (hlinks z hz.2 C).1 hC, hθ⟩
  · rw [← ncard_image_of_injective _ Subtype.val_injective, hsing]
    exact ncard_sdiff_singleton_lt_of_mem ⟨S.mem_H, hxs⟩ (HypDegreeZero.finite_sing hA hcpt)
  · have hbar : HyphypNonPositive.hypCompletion A' (Subtype.val ⁻¹' H) = Subtype.val ⁻¹' HyphypNonPositive.hypCompletion A H := by
      ext y
      constructor
      · rintro (hy | ⟨hy, L, _, C, hC, hb⟩)
        · exact Or.inl hy
        · rw [hcl] at hy
          exact Or.inr ⟨hy, L, inferInstance, C, (hlinks y hC.mem_sing C).2 hC, hb⟩
      · rintro (hy | ⟨hy, L, _, C, hC, hb⟩)
        · exact Or.inl hy
        · by_cases hyx : (y : M) = x
          · refine Or.inl ?_
            show (y : M) ∈ H
            rw [hyx]; exact S.mem_H
          · have hys : y ∈ A'.sing := by rw [hR.sing_eq]; exact ⟨hC.mem_sing, hyx⟩
            exact Or.inr ⟨by rw [hcl]; exact hy, L, inferInstance, C, (hlinks y hys C).1 hC, hb⟩
    have hsub : HyphypNonPositive.hypCompletion A H ⊆ U := (union_subset subset_closure fun z hz => hz.1).trans hHU
    obtain ⟨-, ⟨g⟩⟩ := hdisc
    rw [hbar] at g
    exact ⟨PhotonSides.isOpen_hypCompletion hA S.mem_regions,
      ⟨((Homeomorph.setCongr (himg hsub)).symm.trans (hoe.toIsEmbedding.homeomorphImage _).symm).trans g⟩⟩

/-- **The parabolic case**, by induction on the number of singular points of `H`: at the first cone point, of angle `θ`, the re-cut composes the holonomy with a rotation
of angle `2π − θ`. If `θ < 2π` the new development is onto, and `H` is a disc; if `θ = 2π` the holonomy is the same. -/
theorem parabolic_aux (b : Bool) (n : ℕ) : ∀ {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M}
    {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}, IsSingularHSSurface M A → H ∈ A.hypRegions b → IsCompact (closure H) →
    HypDegreeZero.AnglesLe A H → IsHypSidePair A Z H b E D → StrictMono D → (∀ s, D (s + 1) = f (D s)) → GTilde.IsParabolic f →
    (∃ y, f y = y) → (H ∩ A.sing).ncard = n → IsOpenDisk (HyphypNonPositive.hypCompletion A H) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ A H Z E D f hA hH hcpt hang hP hD hf hpar hfix hn
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨a, ha, -⟩ : ∃ a, E a ∉ A.sing ∧ E a ≠ E 0 := (hP.eventually_regular hA 0).exists
  have hz : E a ∈ closure H := ConeRecutCircle.IsCircleRecut.mem_closure_of_pair hP a
  obtain ⟨N, k, hk⟩ := hP.side a
  have hzp : E a ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha)
  obtain ⟨e, he, hae⟩ := A.exists_chart ha
  rcases HypFirstCone.first_cone hA hH hcpt hz hzp ha he hae with ⟨j, hj, -, hnear⟩ | ⟨c, j, X, x, h⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    exact (isOpenDisk_of_full hA hH hcpt hP hD hf hpar hfix hG ⟨a, W, k, hW, hWj⟩).2.2
  obtain ⟨L, _, C, hC, hθ⟩ := hang x h.mem_sing
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece h.mem_hyp)
  obtain ⟨ε, hε, hwid⟩ := HypDegreeZero.exists_width F (HypDegreeZero.eventually_mem_Z hP he hae h.near)
  obtain ⟨φ₀, a', a₁, b₁, b', t₁, t₂, hφ, h1, h2, h3, h4, h5, h6, h7, h8, hj, hi, U, A', η, hR⟩ :=
    h.exists_isConeRecut hA hH hC hθ F hε
  have S : ConeRecutCircle.IsCircleRecut A Z H b x F C.coneAngle a' a₁ b₁ b' t₁ t₂ j U A' η :=
    ⟨hA, h.mem_hyp, hH, h.mem_sing.1, hθ, h1, h2.1.trans h2.2, h3, h5, h6, by linarith, h7, by linarith, hj, hi,
      fun φ hφ' => hwid φ₀ φ hφ (by rw [abs_lt]; constructor <;> linarith [hφ'.1, hφ'.2, h2.1, h2.2])
        ((ConeRecut.pol_mem_bdPiece_iff F h.mem_hyp (by positivity) (by linarith) φ).2 rfl), hR⟩
  obtain ⟨hcpt', hang', hlt, hback⟩ := recut_keeps S hcpt h.mem_sing.2 hang
  obtain ⟨E', D', κ, -, hP', hD', hf', -⟩ := S.exists_pair_of_strictMono hP hD hf
  apply hback
  rcases hθ.lt_or_eq with hlt' | heq
  · -- the added rotation pushes forward: `D'` is onto
    have hs : Function.Surjective D' := ConeRecutCircle.surjective_of_lt hP'.contD hf' fun y => by
      have h9 : y ≤ f y := GTilde.IsParabolic.le_apply hpar hfix ⟨D 0, by rw [← hf]; exact hD (by linarith)⟩ y
      refine h9.trans_lt ?_
      have h10 : 0 < (2 * Real.pi - C.coneAngle) / (2 * Real.pi) := div_pos (by linarith) (by positivity)
      rw [GTilde.coe_mul_apply _ f, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
      conv_lhs => rw [← GTilde.apply_inv_apply κ (f y)]
      exact GTilde.strictMono κ (by linarith)
    obtain ⟨h9, -, h10⟩ := HypDegreeZero.isOpenDisk_of_surjective hR.isSingularHSSurface S.mem_hypRegions hcpt' hang' hP' hs
    rw [h10]; exact h9
  · have hf'' : ∀ s, D' (s + 1) = f (D' s) := fun s => by
      have := hf' s
      rwa [heq, sub_self, GTilde.rot_zero, mul_one, mul_inv_cancel, one_mul] at this
    exact ih _ (hn ▸ hlt) hR.isSingularHSSurface S.mem_hypRegions hcpt' hang' hP' hD' hf'' hpar hfix rfl

end Induction

/-! ## 7. The theorems -/

section Main

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}

/-- The inverse of a parabolic element is parabolic. -/
theorem isParabolic_inv (h : GTilde.IsParabolic f) : GTilde.IsParabolic f⁻¹ := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun h3 => h2 ?_⟩
  · rw [map_inv, GTilde.trSq_inv]; exact h1
  · rwa [map_inv, inv_eq_one] at h3

/-- **If the holonomy of a hyperbolic-side pair is parabolic with a fixed point, `H̄` is an open disc.** `closure H` compact, cone angles `≤ 2π`; light-like points on `Z` are allowed; `D` increasing or decreasing. -/
theorem isOpenDisk_of_parabolic (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : HypDegreeZero.AnglesLe A H) (hP : IsHypSidePair A Z H b E D) (hf : ∀ s, D (s + 1) = f (D s))
    (hpar : GTilde.IsParabolic f) (hfix : ∃ y, f y = y) : IsOpenDisk (HyphypNonPositive.hypCompletion A H) := by
  rcases ConeRecutCircle.strictMono_or_strictAnti hP with hD | hD
  · exact parabolic_aux b _ hA hH hcpt hang hP hD hf hpar hfix rfl
  · obtain ⟨y, hy⟩ := hfix
    exact parabolic_aux b _ hA hH hcpt hang (ConeRecutCircle.isHypSidePair_reverse hP) (fun s t h => hD (neg_lt_neg h))
      (ConeRecutCircle.apply_neg_add_one hf) (isParabolic_inv hpar) ⟨y, by conv_lhs => rw [← hy, GTilde.inv_apply_apply]⟩ rfl

/-- **« Hyperbolic of degree `0` » from the side of `H`, light-like points on `Z` allowed.** `closure H` compact, cone angles `≤ 2π`, `H̄` not homeomorphic to the plane: the holonomy `f ∈ G̃`, `D (s + 1) = f (D s)`, of every
hyperbolic-side pair has a fixed point and is hyperbolic. That a pair exists is not claimed. -/
theorem isHyperbolic_of_pair (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : HypDegreeZero.AnglesLe A H) (hP : IsHypSidePair A Z H b E D)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) (hf : ∀ s, D (s + 1) = f (D s)) :
    (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  obtain ⟨-, f', ⟨hf', hfix⟩, -⟩ := HypDegreeZero.exists_fixed_of_pair hA hH hcpt hang hP (Or.inr hnd)
  obtain rfl : f = f' := (ConeRecutCircle.existsUnique_holonomy hA hP).unique hf hf'
  refine ⟨hfix, ?_⟩
  rcases PSL2.trichotomy (GTilde.toPSL f) with h | h | h | h
  · exfalso
    rw [GTilde.toPSL_eq_one_iff_of_fixed hfix] at h
    have h1 := hf 0
    rw [h, GTilde.one_apply] at h1
    rcases ConeRecutCircle.strictMono_or_strictAnti hP with hD | hD
    · have := hD.injective h1; linarith
    · have := hD.injective h1; linarith
  · obtain ⟨y, hy⟩ := hfix
    exact absurd hy (GTilde.IsElliptic.apply_ne (f := f) h y)
  · exact absurd (isOpenDisk_of_parabolic hA hH hcpt hang hP hf h hfix).2 hnd
  · exact h

section Structure

variable {L : Type*} [TopologicalSpace L] [ChartedSpace RP1 L] [HasGroupoid L (gxGroupoid PSL(2, ℝ) RP1)]

/-- **A hyperbolic `ℝP¹`-circle of degree `0`** (l.705–710): every lifted holonomy (`GX.HasLiftedHolonomy`, l.733–737) has a fixed point in `ℝP̃¹` and is hyperbolic; that there is one, which holds for every
`ℝP¹`-circle (`GX.exists_hasLiftedHolonomy`), is a clause so that the property is never empty. -/
def IsHyperbolicOfDegreeZero (L : Type*) [TopologicalSpace L] [ChartedSpace RP1 L] : Prop :=
  (∃ f, HasLiftedHolonomy L f) ∧ ∀ f, HasLiftedHolonomy L f → (∃ y, f y = y) ∧ GTilde.IsHyperbolic f

/-- One lifted holonomy is enough: they are conjugate. -/
theorem isHyperbolicOfDegreeZero_iff : IsHyperbolicOfDegreeZero L ↔ ∃ f, HasLiftedHolonomy L f ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  refine ⟨fun ⟨⟨f, hf⟩, h⟩ => ⟨f, hf, h f hf⟩, fun ⟨f, hf, ⟨y, hy⟩, hh⟩ => ⟨⟨f, hf⟩, fun f' hf' => ?_⟩⟩
  obtain ⟨κ, rfl⟩ := hf.conj hf'
  exact ⟨⟨κ y, by rw [GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply, hy]⟩, (GTilde.isHyperbolic_conj_iff κ f).2 hh⟩

omit [HasGroupoid L (gxGroupoid PSL(2, ℝ) RP1)] in
/-- It is of degree `0`. -/
theorem IsHyperbolicOfDegreeZero.isDegreeZero (h : IsHyperbolicOfDegreeZero L) : AnnulusFullTurn.IsDegreeZero L :=
  let ⟨⟨f, hf⟩, h'⟩ := h; ⟨f, hf, (h' f hf).1⟩

end Structure

/-- **The circle of photons `Z` is hyperbolic of degree `0`**, for the structure given by the charts of `A` (as `GX.AnnulusFullTurn.CircleOfDegreeZero`). -/
def CircleHyperbolicOfDegreeZero (A : SingularHSStructure M) (Z : Set M) : Prop :=
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  ∃ hC : IsPhotonCircle (AnnulusFullTurn.regSet A Z), @IsHyperbolicOfDegreeZero _ _ hC.rp1ChartedSpace

/-- It is of degree `0`. -/
theorem CircleHyperbolicOfDegreeZero.circleOfDegreeZero (h : CircleHyperbolicOfDegreeZero A Z) : AnnulusFullTurn.CircleOfDegreeZero A Z := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, h⟩ := h
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  exact ⟨hC, h.isDegreeZero⟩

/-- **The theorem, in the words of the roadmap.** `A` a singular HS-surface on `M`; `H` a hyperbolic region of sign `b` with compact closure, whose singular points have cone angles `≤ 2π`; `Z` a component of the photons, homeomorphic to
the circle, without singular point, contained in `closure H`. If `H̄` is not homeomorphic to the plane, every lifted holonomy of `Z`, for the structure given by the charts of `A`, has a fixed point and is hyperbolic. -/
theorem holonomy_hyperbolic (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : HypDegreeZero.AnglesLe A H) {z₀ : M} (hz₀ : z₀ ∈ A.photonPart) (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing) (hZH : connectedComponentIn A.photonPart z₀ ⊆ closure H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    letI := (AnnulusFullTurn.isPhotonCircle hZ hns).rp1ChartedSpace
    ∀ f : GTilde, HasLiftedHolonomy (AnnulusFullTurn.regSet A (connectedComponentIn A.photonPart z₀)) f →
      (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := (AnnulusFullTurn.isPhotonCircle hZ hns).rp1ChartedSpace
  intro f hf
  obtain ⟨E, D, hE, hDc, -, hdev, hfD⟩ := hf
  exact isHyperbolic_of_pair hA hH hcpt hang (HypExpDisc.isHypSidePair_of_isDev hA hH hz₀ hZ hns hZH
    (D := D) ⟨AnnulusFullTurn.isPhotonCircle hZ hns, hE, hDc, hdev⟩) hnd hfD

/-- **`Z` is hyperbolic of degree `0`**, under the hypotheses of `holonomy_hyperbolic`. -/
theorem circleHyperbolicOfDegreeZero (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : HypDegreeZero.AnglesLe A H) (hZc : ∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀) (hZ : IsCircle Z)
    (hns : ∀ z ∈ Z, z ∉ A.sing) (hZH : Z ⊆ closure H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) : CircleHyperbolicOfDegreeZero A Z := by
  obtain ⟨z₀, hz₀, rfl⟩ := hZc
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  letI := (AnnulusFullTurn.isPhotonCircle hZ hns).rp1ChartedSpace
  haveI := (AnnulusFullTurn.isPhotonCircle hZ hns).rp1_hasGroupoid
  exact ⟨AnnulusFullTurn.isPhotonCircle hZ hns, exists_hasLiftedHolonomy (AnnulusFullTurn.isPhotonCircle hZ hns).isCircle,
    holonomy_hyperbolic hA hH hcpt hang hz₀ hZ hns hZH hnd⟩

/-- **On a compact positive singular HS-surface**, in either convention: no hypothesis on the cone angles nor on `closure H` is left. The hypotheses are those of l.1862 and l.1940–1942, « connected » and « causal » not used, and
« `C` has no singular point » added. -/
theorem circleHyperbolicOfDegreeZero_of_isPositive [CompactSpace M] (hA : IsSingularHSSurface M A) (hpos : A.IsPositive ∨ A.IsPositiveGlue)
    (hH : H ∈ A.hypRegions b) (hZc : ∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀) (hZ : IsCircle Z)
    (hns : ∀ z ∈ Z, z ∉ A.sing) (hZH : Z ⊆ closure H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) : CircleHyperbolicOfDegreeZero A Z :=
  circleHyperbolicOfDegreeZero hA hH isClosed_closure.isCompact (HypDegreeZero.anglesLe_of_isPositive hH hpos) hZc hZ hns hZH hnd

/-- **For a circle that may contain light-like points**, between a de Sitter region `T` and `H` as in `GX.LightlikeSides.TwoSides` (`M` compact, no photon of degree `≥ 4`, no closed causal curve in `T`, the points of `T ∩ 𝒮` BTZ-like): cone
angles `≤ 2π`, `H̄` not homeomorphic to the plane. There is a hyperbolic-side pair, and the holonomy of each has a fixed point and is hyperbolic. -/
theorem isHyperbolic_of_twoSides {T : Set M} (h : LightlikeSides.TwoSides A T H Z b) (hang : HypDegreeZero.AnglesLe A H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    (∃ E D, IsHypSidePair A Z H b E D) ∧ ∀ E D, IsHypSidePair A Z H b E D →
      ∃! f : GTilde, (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  haveI := h.hyps.compact
  have hA := h.hyps.surface
  obtain ⟨φ⟩ := h.hyps.circle
  obtain ⟨D, hD⟩ := h.exists_isHypSidePair (isPeriodicCover_of_homeomorph φ)
  refine ⟨⟨_, D, hD⟩, fun E D hP => ?_⟩
  obtain ⟨f, hf, hu⟩ := ConeRecutCircle.existsUnique_holonomy hA hP
  exact ⟨f, ⟨hf, isHyperbolic_of_pair hA h.mem isClosed_closure.isCompact hang hP hnd hf⟩, fun f' h' => hu f' h'.1⟩

end Main

/-! ## 8. Instances -/

section Instances

/-- **Instance: the regular HS-torus**, every `ζ > 0`, both signs: all the hypotheses at once, and the conclusion. There is no singular point; the surface is not causal (`GX.hsTorusQuotient_not_isCausal`). -/
theorem instance_torus {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let H := A.hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    HypDegreeZero.HypothesesTwo A H Z b ∧ ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      CircleHyperbolicOfDegreeZero A Z := by
  intro A H Z
  obtain ⟨h, h1, -⟩ := HypDegreeZero.instance_torus hζ b
  exact ⟨h, h1, circleHyperbolicOfDegreeZero h.surface h.region h.compact h.angles h.component h.circle h.regular h.subset h1⟩

/-- **Instance with a singular point in `H`**: the regular HS-torus with any one point `x` of `H` declared singular. The link of `x` is regular, of cone angle `2π`: this is by construction and is not in the statement. -/
theorem instance_torus_declared {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) {x : Orbits (Multiplicative ℤ) (HSTorus ζ)} (hx : x ∈ (hsTorusQuotient hζ).hypPart b) :
    haveI := t2Space_hsTorusOrbits hζ
    let A := LeafExtended.declareAt (hsTorusQuotient hζ) x
    let H := (hsTorusQuotient hζ).hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    HypDegreeZero.HypothesesTwo A H Z b ∧ H ∩ A.sing = {x} ∧
      ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧ CircleHyperbolicOfDegreeZero A Z := by
  haveI := t2Space_hsTorusOrbits hζ
  intro A H Z
  obtain ⟨h, h2, h1, -⟩ := HypDegreeZero.instance_torus_declared hζ b hx
  exact ⟨h, h2, h1, circleHyperbolicOfDegreeZero h.surface h.region h.compact h.angles h.component h.circle h.regular h.subset h1⟩

/-- **Instance with every printed hypothesis** (l.1862, l.1940–1942): the suspension of a BTZ-like circle, both signs. No singular point is in `H`. -/
theorem instance_btz (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (H Z : Set (BiSusp L)),
      C.HasType (GammaLinkCircle.btzType ε) ∧ HyphypNonPositive.IsClosedCausalHSSurface Δ.suspStructure ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ H ∈ Δ.suspStructure.hypRegions ε ∧ H ∩ Δ.suspStructure.sing = ∅ ∧
      (∃ z₀ ∈ Δ.suspStructure.photonPart, Z = connectedComponentIn Δ.suspStructure.photonPart z₀) ∧ IsCircle Z ∧
      (∀ z ∈ Z, z ∉ Δ.suspStructure.sing) ∧ Z ⊆ closure H ∧
      ¬ Nonempty (HyphypNonPositive.hypCompletion Δ.suspStructure H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      CircleHyperbolicOfDegreeZero Δ.suspStructure Z := by
  obtain ⟨L, _, C, Δ, H, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, -⟩ := HypDegreeZero.instance_btz ε
  haveI := h2.compactSpace
  exact ⟨L, inferInstance, C, Δ, H, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
    circleHyperbolicOfDegreeZero_of_isPositive h2.isSingularHSSurface (Or.inl h3) h5 h7 h8 h9 h10 h11⟩

/-- If `f` is hyperbolic with a fixed point and `lor f` fixes a null vector, `lor f = 1`; as `f` is hyperbolic, this does not occur. -/
theorem eq_one_of_null {b : Bool} {f : GTilde} {p : HS 2} (hp : p ∈ HS.piece 2 (bdPiece b)) (hh : GTilde.IsHyperbolic f) (hfix : ∃ y, f y = y)
    (hpv : ((lor f : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p) : lor f = 1 := by
  obtain ⟨t, ht⟩ : ∃ t, f t ≠ t := by
    by_contra hcon
    push Not at hcon
    exact hh.toPSL_ne_one ((GTilde.toPSL_eq_one_iff_of_fixed hfix).2 (GTilde.ext' hcon))
  obtain ⟨x₀, x₁, h1, h2, h3, h4, h5, -⟩ := hh.exists_consecutive hfix ht
  have hq : ∀ y, f y = y → lor f • bdPt b y = bdPt b y := fun y hy => by rw [← bdPt_apply, hy]
  have hne : bdPt b x₀ ≠ bdPt b x₁ := fun h => by
    obtain ⟨n, hn⟩ := HypExpDisc.bdPt_eq_iff.1 h
    have h6 : (-1 : ℝ) < n := by linarith
    have h7 : (n : ℝ) < 0 := by linarith
    have h8 : -1 < n := by exact_mod_cast h6
    have h9 : n < 0 := by exact_mod_cast h7
    omega
  obtain ⟨y, hy, hyp⟩ : ∃ y, f y = y ∧ bdPt b y ≠ p := by
    by_cases h : bdPt b x₀ = p
    · exact ⟨x₁, h5, fun h' => hne (h.trans h'.symm)⟩
    · exact ⟨x₀, h4, h⟩
  have hB : Bm (p : 𝕄) (bdPt b y : 𝕄) ≠ 0 := fun h => hyp (HypFirstCone.eq_of_null hp (bdPt_mem b y) h)
  have h6 := hq y hy
  rw [hs_smul_def, linRaySmul_eq_iff] at h6
  obtain ⟨c, -, hc⟩ := h6
  have h7 := Causal.Flat.lorentz.minkB_apply (lor f).2 (p : 𝕄) (bdPt b y : 𝕄)
  rw [hpv, hc, Causal.Flat.minkB_smul_right] at h7
  have hc1 : c = 1 := mul_right_cancel₀ hB (by rw [h7, one_mul])
  rw [hc1, one_smul] at hc
  refine eq_one_of_apply_eq_self_of_linearIndependent ?_ hpv hc
  rw [LinearIndependent.pair_iff' (raySphere_ne_zero p)]
  intro a ha
  exact hB (by rw [← ha, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, HypFirstCone.minkQ_bd hp, mul_zero])

/-- A developing pair gives a lifted holonomy, `f` or `f⁻¹` according to its sense. -/
theorem hasLiftedHolonomy_of_isDev {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {Z : Set M} {E : ℝ → AnnulusFullTurn.regSet A Z}
    {D : ℝ → ℝ} {f : GTilde} (h : AnnulusFullTurn.IsDev A Z E D) (hD : StrictMono D ∨ StrictAnti D) (hf : ∀ s, D (s + 1) = f (D s)) :
    letI := A.regChartedSpace
    haveI := A.hasGroupoid_reg
    ∃ hC : IsPhotonCircle (AnnulusFullTurn.regSet A Z), @HasLiftedHolonomy _ _ hC.rp1ChartedSpace f ∨ @HasLiftedHolonomy _ _ hC.rp1ChartedSpace f⁻¹ := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, hE, hc, hd⟩ := h
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  refine ⟨hC, hD.imp (fun hD => ⟨E, D, hE, hc, hD, hd, hf⟩) fun hD => ?_⟩
  exact ⟨E ∘ Neg.neg, fun s => D (-s), hE.comp_neg, hc.comp continuous_neg, fun s t h => hD (neg_lt_neg h),
    hd.comp_continuous continuous_neg, ConeRecutCircle.apply_neg_add_one hf⟩

/-- If the lifted holonomy of a pair has a fixed point and fixes a null vector, it is parabolic. -/
theorem isParabolic_of_null {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ}
    {f : GTilde} (hP : IsHypSidePair A Z H b E D) (hf : ∀ s, D (s + 1) = f (D s)) (hfix : ∃ y, f y = y) {p : HS 2} (hp : Qm (p : 𝕄) = 0)
    (hpv : ((lor f : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p) : GTilde.IsParabolic f := by
  have hne1 : GTilde.toPSL f ≠ 1 := fun h5 => by
    rw [GTilde.toPSL_eq_one_iff_of_fixed hfix] at h5
    have h6 := hf 0
    rw [h5, GTilde.one_apply] at h6
    have := (ConeRecutCircle.strictMono_or_strictAnti hP).elim (fun hD => hD.injective h6) fun hD => hD.injective h6
    linarith
  rcases PSL2.trichotomy (GTilde.toPSL f) with h | h | h | h
  · exact absurd h hne1
  · obtain ⟨y, hy⟩ := hfix
    exact absurd hy (GTilde.IsElliptic.apply_ne (f := f) h y)
  · exact h
  · have hb : ∃ b', p ∈ HS.piece 2 (bdPiece b') := by
      rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with h | h
      · exact ⟨true, h⟩
      · exact ⟨false, h⟩
    obtain ⟨b', hb'⟩ := hb
    have h5 := eq_one_of_null hb' h hfix hpv
    exact absurd (pslEquivLorentz.injective (h5.trans (map_one _).symm)) hne1

/-- A path of `∂ℍ²_b` lifts to `ℝP̃¹`. -/
theorem exists_dev_lift {b : Bool} {γ : ℝ → HS 2} (hγ : Continuous γ) (hb : ∀ s, γ s ∈ HS.piece 2 (bdPiece b)) :
    ∃ D : ℝ → ℝ, Continuous D ∧ ∀ s, bdPt b (D s) = γ s := by
  let δ : C(ℝ, RP1) := ⟨fun s => (rp1ToBd b).symm ⟨γ s, hb s⟩, (rp1ToBd b).symm.continuous.comp (hγ.subtype_mk _)⟩
  obtain ⟨D₀, hD₀⟩ := RP1.proj_surjective (δ 0)
  obtain ⟨D, ⟨-, hD⟩, -⟩ := RP1.isCoveringMap_proj.existsUnique_continuousMap_lifts δ 0 D₀ hD₀
  refine ⟨D, D.continuous, fun s => ?_⟩
  rw [bdPt, show RP1.proj (D s) = δ s from congrFun hD s]
  show ((rp1ToBd b ((rp1ToBd b).symm _) : HS.piece 2 (bdPiece b)) : HS 2) = _
  rw [Homeomorph.apply_symm_apply]

/-- A periodic covering of a circle without singular point, as a covering of `regSet A Z`. -/
theorem exists_cover_regSet {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {Z Y : Set M} (hns : ∀ z ∈ Z, z ∉ A.sing) (hZ : Z = Y)
    {F : ℝ → Y} (hF : IsPeriodicCover F) : ∃ E : ℝ → AnnulusFullTurn.regSet A Z, IsPeriodicCover E ∧ ∀ s, ((E s : A.regOpens) : M) = F s := by
  subst hZ
  let ι := (AnnulusFullTurn.regSetHomeo hns).symm
  exact ⟨ι ∘ F, ⟨hF.isCoveringMap.homeomorph_comp ι, ι.surjective.comp hF.surjective,
    fun s => congrArg ι (hF.add_one s), fun s t h' => hF.fiber s t (ι.injective h')⟩, fun _ => rfl⟩

section Extreme

open DeSitterSideFullTurn LeafSinkLight

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) {b : Bool} {τ : ℝ → ℝ} {Z : Set (BiSusp L)}

/-- The developed photons are on `∂ℍ²_b`. -/
theorem arc_mem_bd (hτm : ∀ s, τ s ∈ Ioo 0 Real.pi) (hZb : ∀ s, conePt Δ s (τ s) ∈ Δ.suspStructure.regPiece (bdPiece b)) (s : ℝ) :
    HypComplete.arc Δ s (τ s) ∈ HS.piece 2 (bdPiece b) :=
  (mem_regPiece_conePt (φ := OpenPartialHomeomorph.refl _) Δ.suspStructure.isIso_refl (hτm s).1 (hτm s).2 trivial).1 (hZb s)

/-- The charts of the suspension read `s ↦ [E s, τ s]` as `s ↦ 𝔞(s, τ s)`. -/
theorem readsBd_arc (hτm : ∀ s, τ s ∈ Ioo 0 Real.pi) {E : ℝ → AnnulusFullTurn.regSet Δ.suspStructure Z} {D : ℝ → ℝ}
    (hEv : ∀ s, ((E s : Δ.suspStructure.regOpens) : BiSusp L) = conePt Δ s (τ s))
    (hDv : ∀ s, bdPt b (D s) = HypComplete.arc Δ s (τ s)) : AnnulusFullTurn.ReadsBd Δ.suspStructure b E D := by
  intro e he a hae
  rw [hEv] at hae
  obtain ⟨G, hG⟩ := Δ.eventually_chart_lift' (X := ℝ) he (ŝ := id) continuous_id
    (τ := fun s => projIcc 0 Real.pi Real.pi_pos.le (τ s)) (x₀ := a)
    (by rw [coe_proj (hτm a).1 (hτm a).2]; exact (hτm a).1) (by rw [coe_proj (hτm a).1 (hτm a).2]; exact (hτm a).2) hae
  refine ⟨G, hG.mono fun a' h => ?_⟩
  rw [coe_proj (hτm a').1 (hτm a').2] at h
  rw [hEv]
  exact h.trans (congrArg (fun σ : HS 2 => (G : Causal.Flat.lorentz 2) • σ) (hDv a').symm)

/-- The height of the photons has period `1`. -/
theorem height_add_one (hτm : ∀ s, τ s ∈ Ioo 0 Real.pi) (hgE : ∀ s t, conePt Δ s (τ s) = conePt Δ t (τ t) ↔ Δ.E s = Δ.E t) (s : ℝ) :
    τ (s + 1) = τ s := by
  have := congrArg BiSusp.ht ((hgE (s + 1) s).2 (Δ.periodic.add_one s))
  rwa [ht_conePt Δ _ (hτm _).1 (hτm _).2, ht_conePt Δ _ (hτm _).1 (hτm _).2] at this

/-- **A developing pair of the circle of photons of a suspension**, `s ↦ [E s, τ s]`, with the holonomy of the link. -/
theorem extreme_dev (hτc : Continuous τ)
    (hτm : ∀ s, τ s ∈ Ioo 0 Real.pi) (hgE : ∀ s t, conePt Δ s (τ s) = conePt Δ t (τ t) ↔ Δ.E s = Δ.E t)
    (hZg : Z = range fun s => conePt Δ s (τ s)) (hns : ∀ z ∈ Z, z ∉ Δ.suspStructure.sing) (hZb : Z ⊆ Δ.suspStructure.regPiece (bdPiece b))
    (hPC : letI := Δ.suspStructure.regChartedSpace; haveI := Δ.suspStructure.hasGroupoid_reg; IsPhotonCircle (AnnulusFullTurn.regSet Δ.suspStructure Z)) :
    ∃ E D, AnnulusFullTurn.IsDev Δ.suspStructure Z E D ∧ ∀ s, bdPt b (D (s + 1)) = (Δ.hol : Causal.Flat.lorentz 2) • bdPt b (D s) := by
  haveI := C.nonempty
  haveI := Δ.isSingularHSSurface.1.t2Space
  obtain ⟨F, hF, hFv⟩ := exists_cover_range C.isCircle Δ.periodic (continuous_conePt Δ continuous_id hτc) hgE
  obtain ⟨E, hEcov, hEv⟩ := exists_cover_regSet hns hZg hF
  obtain ⟨D, hDc, hDv⟩ := exists_dev_lift ((HypComplete.continuous_arc Δ).comp (continuous_id.prodMk hτc))
    (arc_mem_bd Δ hτm fun s => hZb (by rw [hZg]; exact mem_range_self s))
  refine ⟨E, D, (AnnulusFullTurn.isDev_iff hPC hZb).2 ⟨hEcov, hDc, readsBd_arc Δ hτm (fun s => (hEv s).trans (hFv s)) hDv⟩, fun s => ?_⟩
  have h5 := HypComplete.arc_add_int Δ s (τ s) 1
  rw [Int.cast_one, zpow_one] at h5
  rw [hDv, hDv]
  show HypComplete.arc Δ (s + 1) (τ (s + 1)) = _ • HypComplete.arc Δ s (τ s)
  rw [height_add_one Δ hτm hgE]; exact h5

end Extreme

open DeSitterSideFullTurn LeafSinkLight in
/-- **`H̄` cannot be replaced by `H`**, both signs: the suspension of an extreme BTZ-like circle, which is closed, connected, causal and positive in both conventions. All the other hypotheses hold and `H` is not homeomorphic to the plane; `H̄` is
an open disc, a hyperbolic-side pair has parabolic holonomy with a fixed point, and `Z` is of degree `0` and not hyperbolic of degree `0`. -/
theorem completion_needed (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (H Z : Set (BiSusp L)),
      C.HasType (.extremeBTZ (!b)) ∧ HyphypNonPositive.IsClosedCausalHSSurface Δ.suspStructure ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ HypDegreeZero.HypothesesTwo Δ.suspStructure H Z b ∧
      IsOpenDisk (HyphypNonPositive.hypCompletion Δ.suspStructure H) ∧
      (∃ (E : ℝ → BiSusp L) (D : ℝ → ℝ) (f : GTilde), IsHypSidePair Δ.suspStructure Z H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧
        (∃ y, f y = y) ∧ GTilde.IsParabolic f) ∧
      AnnulusFullTurn.CircleOfDegreeZero Δ.suspStructure Z ∧ ¬ CircleHyperbolicOfDegreeZero Δ.suspStructure Z := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := HyphypNonPositive.exists_extreme_hyphyp (!b)
  haveI := C.nonempty
  have hce : LinkType.IsCuspExtreme (.extremeBTZ (!b)) := ⟨!b, Or.inr rfl⟩
  have hp0 := (GammaLinkCircle.cuspExtreme_data hce hC).1
  obtain ⟨h1, h2, h3, T₀, H, Z₀, -, ⟨hHr, -⟩, -, -, -, hSH, -, hbar, hdisc⟩ := HyphypNonPositive.extreme_hyphyp Δ hC
  obtain ⟨-, T, hT, H', hH', Z, hadj, hone, -⟩ := HyphypRegular.instance_extreme Δ hC
  obtain rfl : H' = H := by rw [hHr] at hH'; exact hH'
  rw [Bool.not_not] at hH'
  have hA := h3.isSingularHSSurface
  haveI := hA.1.t2Space
  haveI := h3.compactSpace
  set A := Δ.suspStructure with hAdef
  have hhd := PhotonSides.not_highDegree_of_isCausal h3.isCausal
  have hS := PhotonSides.sides_of_isAdjacentAlong hA hhd hT hH' hadj
  -- the circle
  obtain ⟨τ, hτc, hτm, hgE, hset⟩ := extreme_photons Δ hC
  set g : ℝ → BiSusp L := fun s => conePt Δ s (τ s) with hg
  have hgc : Continuous g := continuous_conePt Δ continuous_id hτc
  have hgs : ∀ s, g s ∉ A.sing := fun s => conePt_notMem_poles Δ s (hτm s).1 (hτm s).2
  have hZg : Z = range g := by
    have hZ : Z ∈ nonisolatedComponents A.photonPart := by rw [hone]; rfl
    obtain ⟨x, hx, hZx⟩ := hZ
    rw [hZx]
    rw [hset] at hx ⊢
    exact (isPreconnected_range hgc).connectedComponentIn hx
  have hns : ∀ z ∈ Z, z ∉ A.sing := by rw [hZg]; rintro _ ⟨s, rfl⟩; exact hgs s
  have hZb : Z ⊆ A.regPiece (bdPiece b) := fun z hz => (hS.sign hz).resolve_right fun h => hns z hz (A.singPiece_subset_sing _ h)
  have hHs : H' ∩ A.sing = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have h4 : x ∈ BiSusp.poles L := hx.2
    rw [BiSusp.poles_eq] at h4
    rcases h4 with rfl | rfl
    · exact HSAnnulusFill.notMem_of_isRegion (Or.inr ⟨b, hH'⟩) (Δ.isApexLink_north.mem_photonPart_iff_minkQ.2 hp0) hx.1
    · exact hSH hx.1
  have hHo := hA.isOpen_of_mem_hypRegions hH'
  have hnd : ¬ Nonempty (H' ≃ₜ EuclideanSpace ℝ (Fin 2)) := fun hn =>
    HyphypNonPositive.not_isOpenDisk_of_isOpenAnnulus ⟨hHo, AnnulusFill.nonempty_annulus_of_plane hSH (hbar ▸ hdisc.2)⟩ ⟨hHo, hn⟩
  have hyp : HypDegreeZero.HypothesesTwo A H' Z b := ⟨hA, hH', isClosed_closure.isCompact, fun x hx => absurd (hHs ▸ hx : x ∈ (∅ : Set _)) (notMem_empty x),
    hadj.component, hadj.circle, hns, hS.closure_hyp, hnd⟩
  obtain ⟨z₀, hz₀, hZ₀⟩ := id hadj.component
  have hPC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (AnnulusFullTurn.regSet A Z) := by
    have h5 := hadj.circle
    subst hZ₀
    exact AnnulusFullTurn.isPhotonCircle h5 hns
  obtain ⟨E, D, hdev, hhol⟩ := extreme_dev Δ hτc hτm hgE hZg hns hZb hPC
  have hpair : IsHypSidePair A Z H' b (fun s => ((E s : A.regOpens) : BiSusp L)) D := by
    have h5 := hadj.circle
    have h6 := hS.closure_hyp
    subst hZ₀
    exact HypExpDisc.isHypSidePair_of_isDev hA hH' hz₀ h5 hns h6 hdev
  have hmono := ConeRecutCircle.strictMono_or_strictAnti hpair
  obtain ⟨-, f, ⟨hf, hfix⟩, -⟩ := HypDegreeZero.exists_fixed_of_pair hA hH' hyp.compact hyp.angles hpair (Or.inl hnd)
  -- its holonomy is the one of the link
  have hlor : lor f = (Δ.hol : Causal.Flat.lorentz 2) := HypExpDisc.lorentz_eq_of_arc (b := b) (a := 0) hpair.isOpenMap
    (Eventually.of_forall fun s => by rw [← bdPt_apply, ← hf, hhol])
  have hpar := isParabolic_of_null hpair hf hfix hp0 (by rw [hlor]; exact Δ.hol.2)
  refine ⟨L, inferInstance, C, Δ, H', Z, hC, h3, h1, h2, hyp, hdisc, ⟨_, D, f, hpair, hf, hfix, hpar⟩,
    HypDegreeZero.roadmap_two hyp.surface hyp.region hyp.compact hyp.angles hyp.component hyp.circle hyp.regular hyp.subset (Or.inl hnd), ?_⟩
  rintro ⟨hC', -, hall⟩
  obtain ⟨hC'', hh | hh⟩ := hasLiftedHolonomy_of_isDev hdev hmono hf
  · exact (hall f hh).2.ne' hpar.1
  · exact (hall f⁻¹ hh).2.ne' (isParabolic_inv hpar).1

/-- **Instance of `isHyperbolic_of_twoSides` with a singular point on the circle**: the surface `S̄₂` of `GX.HyphypRegular.regular_needed`, closed, connected, causal, `IsPositive` and not `IsPositiveGlue`. For every pair of adjacent regions and every circle
`Z` between them, all the hypotheses hold, `Z` contains a singular point, and there is a hyperbolic-side pair whose holonomy has a fixed point and is hyperbolic. -/
theorem instance_lightlike : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
    HyphypNonPositive.IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ A.dsRegions.Nonempty ∧ (∀ b, (A.hypRegions b).Nonempty) ∧
      ∀ T ∈ A.dsRegions, ∀ b, ∀ H ∈ A.hypRegions b, (∃ Z, PosposBothAssembly.IsAdjacentAlong A T H Z) ∧
        ∀ Z, PosposBothAssembly.IsAdjacentAlong A T H Z → LightlikeSides.TwoSides A T H Z b ∧ HypDegreeZero.AnglesLe A H ∧
          ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧ (Z ∩ A.sing).Nonempty ∧
          ∃ E D f, IsHypSidePair A Z H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  obtain ⟨M, _, A, h1, h2, h3, h4, h5, h6, h7, h8⟩ := HyphypRegular.regular_needed
  refine ⟨M, inferInstance, A, h1, h2, h3, h6, h7, fun T hT b H hH => ⟨(h8 T hT b H hH).1, fun Z hZ => ?_⟩⟩
  obtain ⟨h9, h10⟩ := (h8 T hT b H hH).2 Z hZ
  have hA := h1.isSingularHSSurface
  haveI := hA.1.t2Space
  haveI := h1.compactSpace
  have hhd := PhotonSides.not_highDegree_of_isCausal h1.isCausal
  have hS := PhotonSides.sides_of_isAdjacentAlong hA hhd hT hH hZ
  have hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) := fun h =>
    h9 ⟨PhotonSides.isOpen_hypCompletion hA hH, h⟩
  have hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, h, _⟩ => h1.isCausal.2 ⟨γ, h⟩
  have hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x := fun x hx => h4 x hx.2 (PhotonSides.dsRegions_subset hT hx.1)
  obtain ⟨z, hz⟩ : Z.Nonempty := by obtain ⟨φ⟩ := hZ.circle; exact ⟨_, (φ.symm 1).2⟩
  have hTS : LightlikeSides.TwoSides A T H Z b := ⟨⟨inferInstance, hA, hhd, hT, hc, hs,
    RegionGraph.mem_nonisolatedComponents_of_sides hA hhd hZ.component hS, ⟨z, ⟨hz, hS.closure_ds hz⟩, hS.sign hz⟩, hZ.circle⟩, hH, hS.closure_hyp⟩
  obtain ⟨⟨E, D, hP⟩, hall⟩ := isHyperbolic_of_twoSides hTS (h5 b H hH) hnd
  obtain ⟨f, ⟨hf, hf'⟩, -⟩ := hall E D hP
  refine ⟨hTS, h5 b H hH, hnd, ?_, E, D, f, hP, hf, hf'⟩
  by_contra hno
  rcases HyphypRegular.disc_or_concl hA hhd hT hc hs hH (h5 b H hH) hZ (fun z hz hzs => hno ⟨z, hz, hzs⟩) with h | h
  · exact h9 (by rw [h.2.2]; exact h.1)
  · exact h10 h

end Instances

end GX.HypDegreeHyperbolic
