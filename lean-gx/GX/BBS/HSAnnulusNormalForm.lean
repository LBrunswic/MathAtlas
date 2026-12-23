import GX.BBS.HSEndsProjective
import GX.BBS.HSPhotonCircles

/-!
# A de Sitter annulus is the strip `{x − 1 < y < x}` modulo its holonomy

Research target `T-bbs-ds-annulus-normal-form` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N67 § 4), the first step towards `bbslem:surgery_key` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2950–3011). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> To prove that $e(D)$ embeds in $\mathcal P_\theta$ it is
> sufficient to prove that $D$ is isometric to the de Sitter part of the
> HS sphere $\Sigma_\theta$ that is the link of a singular point of
> $\mathcal P_\theta$. Such de Sitter surface is the quotient of
> $\tilde{dS}_2$ under an elliptic transformation of $\tilde{SO}(2,1)$
> of angle $\theta$. (l.2964–2969)
>
> So the statement is equivalent to proving that  the developing map
> $d:\tilde D\rightarrow \tilde{dS_2}$
> is a diffeomorphism. Since $\tilde{dS_2}$ is simply connected and $d$ is a local
> diffeomorphism, it is sufficient to prove that $d$ is proper. (l.2971–2976)

## Main declarations

`A` is the HS-structure on `Σ = M`, `T` a de Sitter region, `Z` its circle of photons of sign `b` (`true` future), `Z'` the other one, `(E, D)` a de Sitter-side pair of `Z` (`GX.DeSitterSide.IsSidePair`), `f ∈ G̃` its holonomy, `D (a + 1) = f (D a)`. `strip = {(x, y) | x − 1 < y < x}`,
`closedStrip = {(x, y) | x − 1 ≤ y ≤ x}`.

* **The theorem** `annulus_normal_form`: `Σ` compact, no photon of degree `≥ 4`, `T` without singular point nor closed causal curve, no isolated photon in `frontier T`. Then `HasNormalForm A T Z b`: pairs exist, and for every pair `(E, D)`, `D` is a homeomorphism of `ℝ`, there is exactly one `f`, there
  is a second circle `Z'` of sign `!b`, `closure T = T ∪ Z ∪ Z'`, a pair `(E', D)` of `Z'` **with the same `D`**, and a map `Ψ` with `IsAnnulusForm A T b E E' D f Ψ`. `hasNormalForm_of_hyps`: the same from `GX.DeSitterSide.Hyps`, `T ∩ A.sing = ∅` and no isolated photon in `frontier T`. `exists_form`: for a given `Z'`, a given pair `(E, D)` of `Z` and a given `f` with `D (a + 1) = f (D a)`, only that `E'` and `Ψ` exist, if `GX.DeSitterSide.Hyps` holds for `Z`, `b` and for `Z'`, `!b`; then nothing is asked on the singular points of `T`
  but that they are BTZ-like (there is none), nor on isolated photons.
* **The normal form** `IsAnnulusForm`. `Ψ` maps `strip` onto `T` and `closedStrip` onto `closure T`, and both maps are local homeomorphisms; `Ψ (D a, D a) = E a` and `Ψ (D a, D a − 1) = E' a`; for `w = (x, y)`, `w'` in the closed strip, `Ψ w = Ψ w'` if and only if `w' = (fⁿ x, fⁿ y)` for some `n ∈ ℤ` (`eq_iff`);
  for `(x, y)` in the strip and `ε = leafSign b` (`1` for `b = true`, `−1` for `b = false`), the `ε`-leaf through `Ψ (x, y)` has its ends at `E (D⁻¹ x)` and `E' (D⁻¹ x)` (`leaf`), the `(−ε)`-leaf has its end of sign `b` at `E (D⁻¹ y)` (`leaf_neg`), and `y` increases along the `ε`-leaf towards the end of sign `b` (`order`).
* **In the charts** `IsAnnulusForm.reads`: at every `w` of the closed strip and for every chart `e` of `A` at `Ψ w` there is one `G ∈ SO₀(1,2)` with `e (Ψ w') = G • labelPt b w'` for `w'` near `w` in the closed strip; `reads_open`: for `w` in the strip, for all `w'` near `w`.
* **The point `pt(x, y)`** `labelPt b (x, y)`: `(cos π(x − y), cos π(x + y), sin π(x + y))` for `b = true`, the opposite point for `b = false`. `labelPt_spec`, `eq_labelPt`: in the strip it is the only point of `dS²` whose null directions are `bdAngle x` for the foliation `leafSign b` and `bdAngle y` for the other one.
  `labelPt_sides`: at `y = x` it is the photon `± bdAngle x` of sign `b`, at `y = x − 1` the opposite one. `labelPt_apply`: `pt(g x, g y) = lor g • pt(x, y)` for `g ∈ G̃`, on the closed strip.
* **The steps.** `exists_param`: parameters `c : ℝ² → T`, a surjective local homeomorphism, `c (a, ·)` the leaf that ends at `E a`, and one continuous `β : ℝ² → ℝ` that gives the other end. `Param.isOpenEmbedding_labels`: `(a, s) ↦ (D a, D (β (a, s)))` is a homeomorphism of the plane onto the strip (its range is `Param.range_labels`); `Ψ` is `c` read in these
  coordinates. `near_top`, `near_bot`: the leaves near `E a₀` stay near it. `reads_closedStrip`: the reading up to the sides.
* **Instances**, both signs `b`, with all the hypotheses. `instance_hs2`: `HS²`, with a pair whose `D` is the identity and whose holonomy is `δ`. `instance_elliptic`: for every `θ > 0` the suspension of an elliptic circle of cone angle `θ`, with no singular point in `closure T`. `instance_lightlike`: suspensions with a light-like
  singular point, or a photon of trivial holonomy declared singular, on `Z`, and another singular point in `frontier T`.

## The proof

*One branch for all the leaves.* The end of the other leaf through `c (a, s)` is a continuous map of the plane to `Z`; it has a lift `β`. One element of `SO₀(1,2)` reads both labels at one point of the plane, and this property is locally constant, so it holds everywhere, and `D (β (a, s)) − D a` is never an integer; it is in `]−1, 0[` at one
point, hence everywhere. On the leaf over `a` the branch of `GX.DeSitterSideFullTurn.leaf_turn`, which tends to `a` at the end, differs from `β` by an integer `n`; the limits at the two ends give `D (a + n) = D a`, so `n = 0`. No limit in the parameter `a` is taken.

*The sides.* `y → x` forces `s → +∞`, uniformly near `a₀`, and a leaf that is near `E a₀` stays near it (`GX.RegionAnnulus.Sink`); the past side is the same for the antipodal structure. Near a point of a side the points of the strip form a convex set, on which the element of the reading is constant; the equality passes to the limit.

*Local homeomorphism on the closed strip.* The part of it over a period of `D` is compact, so `Ψ` is a quotient map; the powers of `f` act by homeomorphisms, so it is open; it is injective where `D⁻¹ x` stays in an open interval of length `1`.

## Hypothesis checklist

| roadmap (T-bbs-ds-annulus-normal-form) | here |
|---|---|
| « `A` a singular HS-surface on a compact `M` », « no photon of degree `≥ 4` » | ✓ carried |
| « `T ∈ A.dsRegions` with `T ∩ A.sing = ∅` » (l.2991) | ✓ carried; in `exists_form` a consequence of the two circles |
| « no closed causal curve in `T` » | ✓ carried |
| « no isolated photon in `frontier T` » | ✓ carried; `nonisolated_of_closure`: true if `closure T` has no singular point |
| « `Z` a circle of photons on the side `b` of `T` » | ✓ carried, a component of the non-isolated photons |
| « `(E, D)` a de Sitter-side pair, `f` its holonomy » | ✓ every pair; `f` exists and is unique |
| « a sign `ε` » | ✓ `leafSign b`, which is `− turnSign b` (`leafSign_eq`) |
| « `Ψ` continuous and a local homeomorphism » | ✓ as a map `strip → T` |
| « when no singular point is in `closure T`, `Ψ` extends to `{x − 1 ≤ y ≤ x}` » | ⚠ weakened hypothesis: not used. At a singular point of the circles there is no chart, and `reads` says nothing |

## SCOPE (disclosed)

* **(a) What this is not.** `bbslem:surgery_key` is not proved here; it is `GX.SurgeryKey.surgery_key`, for a causal, causally regular HS-sphere whose singular points are all time-like and whose circle `C₊` has an elliptic or central lifted holonomy of real angle `θ`. That two annuli with conjugate holonomies are isomorphic is `GX.AnnulusIso.exists_iso`; that for the suspension of a circle of cone angle `θ` over a time-like point `x ↦ x + θ/2π`, of real angle `θ` (elliptic, or central if `θ ∈ 2πℤ`), is a lifted holonomy of the circles of photons is `GX.AnnulusIso.hasSideHolonomy_susp`. The suspension of `Ψ` is not stated.
* **(b) The labels.** `f` is not oriented: `D` may increase or decrease, and `holonomy_sign` gives `x < f x`, respectively `f x < x`. The labels of a point are those of the ends on `Z` in the developed coordinate; modulo `1` they are read by a chart up to one element of `SO₀(1,2)`.
* **(c) The ends do not determine the point.** If `f y` is in the window `]x − 1, x[` with `y`, which happens (argued, not proved here) for the suspension of an elliptic circle of cone angle `< 2π`, then `Ψ (x, y)` and `Ψ (x, f y)` have the same two ends on `Z`; they are different points, by `eq_iff`, since `x` is not a fixed point of a non-zero power of `f`. Hence the branch `β`. The
  end of the second leaf on `Z'` is not stated.
* **(d) `d̃S₂` and `d`** (l.2968–2976). The universal coverings of `dS²` and of `T`, and the developing map `d`, are not built; that `Ψ` is a covering map is not stated. The strip with its points `pt` is used in the place of `d̃S₂`. Properness (l.2989–3010) is not used.
* **(e) One `Ψ` exists**; whether it is unique on the closed strip is not stated. Outside the closed strip its values mean nothing.
* **(f)** Positivity is not used, so neither convention (OQ-179) matters. The cone angles may exceed `2π` (`instance_elliptic`).
* **(g)** The isometry of l.2965 is in the charts: `G` is an isometry of `dS²`; no metric is written.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSEndsProjective` (and through it on `GX.BBS.HSDeSitterSideFullTurn`, `GX.BBS.HSSideLocal`, `GX.BBS.HSLabelPair`) and `GX.BBS.HSPhotonCircles`.
-/

noncomputable section

open Set Filter Topology
open GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionAnnulus GX.DeSitterSide GX.DeSitterSideFullTurn
open GX.AnnulusFullTurn (Reads ReadsBoth LeafPath signed turnSign eq_of_eventually_smul)
open GX.SingularHSStructure (negChart negChart_apply negChart_source)

namespace GX.AnnulusNormalForm

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The strip and its points of `HS²` -/

section Strip

/-- **The strip** `W = {(x, y) | x − 1 < y < x}` of the plane of labels. -/
def strip : Set (ℝ × ℝ) := {w | w.1 - 1 < w.2 ∧ w.2 < w.1}

/-- **The closed strip** `{(x, y) | x − 1 ≤ y ≤ x}`. -/
def closedStrip : Set (ℝ × ℝ) := {w | w.1 - 1 ≤ w.2 ∧ w.2 ≤ w.1}

theorem strip_subset : strip ⊆ closedStrip := fun _ h => ⟨h.1.le, h.2.le⟩

theorem isOpen_strip : IsOpen strip :=
  (isOpen_lt (f := fun w : ℝ × ℝ => w.1 - 1) (g := fun w => w.2) (by fun_prop) (by fun_prop)).inter
    (isOpen_lt (f := fun w : ℝ × ℝ => w.2) (g := fun w => w.1) (by fun_prop) (by fun_prop))

theorem convex_strip : Convex ℝ strip := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩ ⟨x', y'⟩ ⟨h3, h4⟩ a b ha hb hab
  simp only [strip, mem_setOf_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    constructor <;> linarith
  · constructor <;> nlinarith

theorem closedStrip_subset_closure : closedStrip ⊆ closure strip := by
  rintro ⟨x, y⟩ ⟨h1, h2⟩
  simp only at h1 h2
  have h3 : Tendsto (fun t : ℝ => (x, y + t * (x - 1 / 2 - y))) (𝓝[>] 0) (𝓝 (x, y)) := by
    have : Continuous fun t : ℝ => (x, y + t * (x - 1 / 2 - y)) := by fun_prop
    simpa using (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine mem_closure_of_tendsto h3 ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
  constructor
  · show x - 1 < y + t * (x - 1 / 2 - y); nlinarith [ht.1, ht.2]
  · show y + t * (x - 1 / 2 - y) < x; nlinarith [ht.1, ht.2]

/-- The point of `HS²` with the coordinates `(cos π(x − y), cos π(x + y), sin π(x + y))`. -/
def futPt (w : ℝ × ℝ) : HS 2 :=
  ⟨mink3 (Real.cos (Real.pi * (w.1 - w.2))) (Real.cos (Real.pi * (w.1 + w.2))) (Real.sin (Real.pi * (w.1 + w.2))), mem_sphere_zero_iff_norm.2 (by
    rw [mink3, Prod.norm_def, EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    simp [Real.abs_cos_le_one])⟩

theorem coe_futPt (w : ℝ × ℝ) : (futPt w : 𝕄) =
    mink3 (Real.cos (Real.pi * (w.1 - w.2))) (Real.cos (Real.pi * (w.1 + w.2))) (Real.sin (Real.pi * (w.1 + w.2))) := rfl

theorem continuous_futPt : Continuous futPt :=
  (continuous_mink3 (by fun_prop) (by fun_prop) (by fun_prop)).subtype_mk _

/-- **`pt(x, y)`**: `(cos π(x − y), cos π(x + y), sin π(x + y))` for `b = true`, the opposite point for `b = false`. -/
def labelPt (b : Bool) (w : ℝ × ℝ) : HS 2 := cond b (futPt w) (-(futPt w))

theorem continuous_labelPt (b : Bool) : Continuous (labelPt b) := by
  cases b
  · exact continuous_neg.comp continuous_futPt
  · exact continuous_futPt

theorem sin_pos_of_strip {w : ℝ × ℝ} (hw : w ∈ strip) : 0 < Real.sin (Real.pi * (w.1 - w.2)) := by
  have := Real.pi_pos
  obtain ⟨h1, h2⟩ := hw
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)

theorem futPt_mem {w : ℝ × ℝ} (hw : w ∈ strip) : futPt w ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ (futPt w : 𝕄)
  rw [coe_futPt, minkQ_coords]
  simp only [mink3_fst, mink3_snd_zero, mink3_snd_one]
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * (w.1 - w.2)), Real.sin_sq_add_cos_sq (Real.pi * (w.1 + w.2)), sin_pos_of_strip hw]

theorem isoField_futPt {w : ℝ × ℝ} (hw : w ∈ strip) :
    isoField 1 (futPt w) = (bdAngle w.1 : HS 2) ∧ isoField (-1) (futPt w) = (bdAngle w.2 : HS 2) := by
  have hc := mem_closedDS_of_mem_deSitter (futPt_mem hw)
  have hs : √(1 - Real.cos (Real.pi * (w.1 - w.2)) ^ 2) = Real.sin (Real.pi * (w.1 - w.2)) := by
    rw [← Real.sin_sq, Real.sqrt_sq (sin_pos_of_strip hw).le]
  constructor
  · rw [coe_isoField_eq_iota (one_pow 2) ⟨_, hc⟩]
    refine Subtype.ext ?_
    rw [coe_iota, coe_bdAngle, coe_futPt, nullDir]
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, hs]
    rw [show 2 * Real.pi * w.1 = Real.pi * (w.1 - w.2) + Real.pi * (w.1 + w.2) by ring, Real.cos_add, Real.sin_add]
    congr 1 <;> ring
  · rw [coe_isoField_eq_iota neg_one_sq ⟨_, hc⟩]
    refine Subtype.ext ?_
    rw [coe_iota, coe_bdAngle, coe_futPt, nullDir]
    simp only [mink3_fst, mink3_snd_zero, mink3_snd_one, hs]
    rw [show 2 * Real.pi * w.2 = Real.pi * (w.1 + w.2) - Real.pi * (w.1 - w.2) by ring, Real.cos_sub, Real.sin_sub]
    congr 1 <;> ring

/-- **A point of `dS²` is determined by its two null directions.** -/
theorem eq_of_isoField {σ τ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (hτ : τ ∈ HS.piece 2 .deSitter) (h1 : isoField 1 σ = isoField 1 τ)
    (h2 : isoField (-1) σ = isoField (-1) τ) : σ = τ := by
  have key : ∀ (ε : ℝ) (hε : ε ^ 2 = 1), isoField ε σ = isoField ε τ → dsLabel (-ε) (neg_sq_eq_one hε) ⟨σ, hσ⟩ = dsLabel (-ε) (neg_sq_eq_one hε) ⟨τ, hτ⟩ := fun ε hε h => by
    rw [coe_isoField_eq_iota hε ⟨σ, mem_closedDS_of_mem_deSitter hσ⟩, coe_isoField_eq_iota hε ⟨τ, mem_closedDS_of_mem_deSitter hτ⟩] at h
    exact Subtype.ext h
  have a1 := key 1 (one_pow 2) h1
  have a2 := key (-1) neg_one_sq h2
  rw [dsLabel_congr (neg_neg (1 : ℝ)) _ (one_pow 2), dsLabel_congr (neg_neg (1 : ℝ)) _ (one_pow 2)] at a2
  have h3 := dsOfPair_dsLabel (one_pow 2) ⟨σ, hσ⟩
  have h4 := dsOfPair_dsLabel (one_pow 2) ⟨τ, hτ⟩
  have h5 : (⟨(dsLabel 1 (one_pow 2) ⟨σ, hσ⟩, dsLabel (-1) (neg_sq_eq_one (one_pow 2)) ⟨σ, hσ⟩), dsLabel_ne (one_pow 2) _⟩ :
      {p : HS.piece 2 .bdPlus × HS.piece 2 .bdPlus // p.1 ≠ p.2}) =
      ⟨(dsLabel 1 (one_pow 2) ⟨τ, hτ⟩, dsLabel (-1) (neg_sq_eq_one (one_pow 2)) ⟨τ, hτ⟩), dsLabel_ne (one_pow 2) _⟩ := Subtype.ext (Prod.ext a2 a1)
  rw [h5, h4] at h3
  exact (congrArg Subtype.val h3).symm

theorem futPt_diag (x : ℝ) : futPt (x, x) = (bdAngle x : HS 2) := by
  refine Subtype.ext ?_
  rw [coe_futPt, coe_bdAngle]
  simp only [sub_self, mul_zero, Real.cos_zero]
  rw [show Real.pi * (x + x) = 2 * Real.pi * x by ring]

theorem futPt_diag' (x : ℝ) : futPt (x, x - 1) = -(bdAngle x : HS 2) := by
  refine Subtype.ext ?_
  rw [coe_neg_sphere, coe_futPt, coe_bdAngle]
  simp only
  rw [show Real.pi * (x + (x - 1)) = 2 * Real.pi * x - Real.pi by ring, show Real.pi * (x - (x - 1)) = Real.pi by ring, Real.cos_sub_pi, Real.sin_sub_pi, Real.cos_pi]
  apply mink3_ext <;> simp

/-- The foliation that the first label reads: `1` for `b = true`, `−1` for `b = false`. -/
def leafSign (b : Bool) : ℝ := cond b 1 (-1)

theorem leafSign_sq (b : Bool) : leafSign b ^ 2 = 1 := by cases b <;> simp [leafSign]

theorem leafSign_eq (b : Bool) : leafSign b = -turnSign b := by cases b <;> simp [leafSign, turnSign]

/-- **`pt(x, y)`, `x − 1 < y < x`, is the point of `dS²` whose two null directions have the labels `x` and `y`**: `bdAngle x` for the foliation `leafSign b`, `bdAngle y` for the other one. -/
theorem labelPt_spec (b : Bool) {w : ℝ × ℝ} (hw : w ∈ strip) : labelPt b w ∈ HS.piece 2 .deSitter ∧
    isoField (leafSign b) (labelPt b w) = (bdAngle w.1 : HS 2) ∧ isoField (-leafSign b) (labelPt b w) = (bdAngle w.2 : HS 2) := by
  obtain ⟨h1, h2⟩ := isoField_futPt hw
  cases b
  · refine ⟨neg_mem_deSitter_iff'.2 (futPt_mem hw), ?_, ?_⟩
    · show isoField (-1) (-(futPt w)) = _
      rw [EndsProjective.isoField_antipode, h1]
    · show isoField (- -1) (-(futPt w)) = _
      rw [EndsProjective.isoField_antipode, h2]
  · exact ⟨futPt_mem hw, h1, h2⟩

/-- … and it is the only one. -/
theorem eq_labelPt (b : Bool) {w : ℝ × ℝ} (hw : w ∈ strip) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (h1 : isoField (leafSign b) σ = (bdAngle w.1 : HS 2)) (h2 : isoField (-leafSign b) σ = (bdAngle w.2 : HS 2)) : σ = labelPt b w := by
  obtain ⟨h0, h3, h4⟩ := labelPt_spec b hw
  cases b
  · refine eq_of_isoField hσ h0 ?_ (h1.trans h3.symm)
    have := h2.trans h4.symm
    simpa [leafSign] using this
  · exact eq_of_isoField hσ h0 (h1.trans h3.symm) (h2.trans h4.symm)

/-- On the sides of the strip `pt` is a photon: `bdAngle x`, of sign `b`, on `y = x`, and the opposite one on `y = x − 1`. -/
theorem labelPt_sides (b : Bool) (x : ℝ) : labelPt b (x, x) = cond b (bdAngle x : HS 2) (-(bdAngle x : HS 2)) ∧ labelPt b (x, x - 1) = -labelPt b (x, x) := by
  cases b
  · exact ⟨congrArg Neg.neg (futPt_diag x), by show -(futPt _) = - -(futPt _); rw [futPt_diag, futPt_diag']⟩
  · exact ⟨futPt_diag x, by show futPt _ = -(futPt _); rw [futPt_diag, futPt_diag']⟩

/-- An element of `SO₀(1,2)` is determined by its action on the points `pt` near one point of the strip. -/
theorem eq_of_eventually_futPt {w : ℝ × ℝ} (hw : w ∈ strip) {G G' : Causal.Flat.lorentz 2} (h : ∀ᶠ w' in 𝓝 w, G • futPt w' = G' • futPt w') : G = G' := by
  refine eq_of_eventually_smul (D := id) IsOpenMap.id (a := w.1) ?_
  have hc : Tendsto (fun x : ℝ => (x, w.2)) (𝓝 w.1) (𝓝 w) := (show Continuous fun x : ℝ => (x, w.2) by fun_prop).tendsto w.1
  filter_upwards [hc.eventually h, hc.eventually (isOpen_strip.mem_nhds hw)] with x h1 h2
  have h3 := congrArg (isoField 1) h1
  rwa [isoField_smul (one_pow 2) _ (futPt_mem h2), isoField_smul (one_pow 2) _ (futPt_mem h2), (isoField_futPt h2).1] at h3

end Strip

/-- An element of `G̃` commutes with `x ↦ x − 1`. -/
theorem apply_sub_one (g : GTilde) (x : ℝ) : g (x - 1) = g x - 1 := by
  have h := GTilde.map_add_int g x (-1)
  push_cast at h
  rwa [← sub_eq_add_neg, ← sub_eq_add_neg] at h

theorem apply_mem_strip (g : GTilde) {w : ℝ × ℝ} : (w ∈ strip → (g w.1, g w.2) ∈ strip) ∧ (w ∈ closedStrip → (g w.1, g w.2) ∈ closedStrip) := by
  have hm := GTilde.strictMono g
  constructor <;> rintro ⟨h1, h2⟩
  · exact ⟨by have := hm h1; rwa [apply_sub_one] at this, hm h2⟩
  · exact ⟨by have := hm.monotone h1; rwa [apply_sub_one] at this, hm.monotone h2⟩

/-- **`G̃` acts on the plane of labels as `SO₀(1,2)` on `HS²`**: `pt(g x, g y) = lor g • pt(x, y)` on the closed strip, `lor g` the image of `g`. -/
theorem labelPt_apply (b : Bool) (g : GTilde) {w : ℝ × ℝ} (hw : w ∈ closedStrip) : labelPt b (g w.1, g w.2) = ConeRecutCircle.lor g • labelPt b w := by
  have hb : ∀ x, (bdAngle (g x) : HS 2) = ConeRecutCircle.lor g • (bdAngle x : HS 2) := fun x => ConeRecutCircle.bdPt_apply true g x
  have hside : ∀ x, labelPt b (g x, g x) = ConeRecutCircle.lor g • labelPt b (x, x) := fun x => by
    rw [(labelPt_sides b _).1, (labelPt_sides b _).1]
    cases b
    · show -(_ : HS 2) = _ • -(_ : HS 2)
      rw [hb, hs_smul_neg]
    · exact hb x
  obtain ⟨x, y⟩ := w
  rcases hw.2.eq_or_lt with h | h
  · obtain rfl : y = x := h
    exact hside y
  · rcases hw.1.eq_or_lt with h' | h'
    · obtain rfl : x - 1 = y := h'
      simp only
      rw [apply_sub_one, (labelPt_sides b _).2, (labelPt_sides b _).2, hside, hs_smul_neg]
    · have hw' : (x, y) ∈ strip := ⟨h', h⟩
      obtain ⟨h0, h1, h2⟩ := labelPt_spec b hw'
      refine (eq_labelPt b ((apply_mem_strip g).1 hw') ((HS.smul_mem_piece_iff _).2 h0) ?_ ?_).symm
      · rw [isoField_smul (leafSign_sq b) _ h0, h1, hb]
      · rw [isoField_smul (neg_sq_eq_one (leafSign_sq b)) _ h0, h2, hb]

/-! ## 2. The leaves in one family: parameters on `T` -/

section Param

variable {M : Type*} [TopologicalSpace M] {B : SingularHSStructure M} {T Z Z' : Set M} {E : ℝ → Z} {D : ℝ → ℝ} {ε a : ℝ}

/-- Two parametrisations of one leaf, `c₀ 0` being on both, differ by an increasing homeomorphism of `ℝ`. -/
theorem _root_.GX.AnnulusFullTurn.LeafPath.exists_reparam {c c₀ : ℝ → M} {β : ℝ → ℝ} (hL : LeafPath B T E ε a c β) (hTd : T ⊆ B.regDeSitter)
    (hrel : ∀ s s', B.IsoFutLeafRel ε (c₀ s) (c₀ s') ↔ s ≤ s')
    (honto : ∀ s w, B.IsoFutLeafRel ε (c₀ s) w ∨ B.IsoFutLeafRel ε w (c₀ s) → ∃ s', c₀ s' = w) (h0 : ∃ t, c t = c₀ 0) :
    ∃ τ : ℝ ≃o ℝ, ∀ s, c (τ s) = c₀ s := by
  obtain ⟨t₀, ht₀⟩ := h0
  have h1 : ∀ s, ∃ t, c t = c₀ s := fun s => hL.onto t₀ _ (by
    rw [ht₀]
    exact (le_total 0 s).imp (hrel _ _).2 (hrel _ _).2)
  choose τ hτ using h1
  have hm : ∀ s s', τ s ≤ τ s' ↔ s ≤ s' := fun s s' => by rw [← hL.rel, hτ, hτ, hrel]
  have hs : Function.Surjective τ := fun t => by
    obtain ⟨s, hs⟩ := honto 0 (c t) (by
      rw [← ht₀]
      exact (le_total t₀ t).imp (hL.rel _ _).2 (hL.rel _ _).2)
    exact ⟨s, hL.injective hTd ((hτ s).trans hs)⟩
  have hmono : StrictMono τ := strictMono_of_le_iff_le fun s s' => (hm s s').symm
  exact ⟨hmono.orderIsoOfSurjective τ hs, hτ⟩

/-- **Parameters on `T`**: `c (a, s)` runs over the `1`-leaf that ends at `E a`, and the other half-leaf of `c (a, s)` ends at `E (β (a, s))`, `β` continuous on the plane. -/
structure Param (B : SingularHSStructure M) (T : Set M) {Z : Set M} (E : ℝ → Z) (D : ℝ → ℝ) (c : ℝ × ℝ → T) (β : ℝ × ℝ → ℝ) : Prop where
  homeo : IsLocalHomeomorph c
  surj : Function.Surjective c
  cont : Continuous β
  leaf : ∀ a, LeafPath B T E 1 a (fun s => (c (a, s) : M)) fun s => β (a, s)
  fiber : ∀ p p', c p = c p' ↔ ∃ n : ℤ, p' = (p.1 + n, p.2)
  shift : ∀ p (n : ℤ), β (p.1 + n, p.2) = β p + n
  mono : ∀ a, StrictMono fun s => D (β (a, s))
  turn : ∀ a, range (fun s => D (β (a, s))) = Ioo (D a - 1) (D a)
  top : ∀ a, Tendsto (fun s => β (a, s)) atTop (𝓝 a)
  reads : ∀ p, ∀ e ∈ B.atlas, (c p : M) ∈ e.source → ∃ G, Reads B T (fun a => (E a : M)) D 1 e (c p) p.1 G ∧ Reads B T (fun a => (E a : M)) D (-1) e (c p) (β p) G

/-- **The parameters exist.** -/
theorem exists_param [T2Space M] (hF : Between B T Z) (hE : IsPeriodicCover E) (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds B T E D η)
    (hDc : Continuous D) (hDo : IsOpenMap D) {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) : ∃ c β, Param B T E D c β := by
  have h1' : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hEc := hE.isCoveringMap.continuous
  have hinj : Function.Injective D := injective_of_isOpenMap_real hDc hDo
  have hsur : Function.Surjective D := hF.surjective hE hR hDc hDo
  let Dh : ℝ ≃ₜ ℝ := (Equiv.ofBijective D ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hDc hDo
  have hDh : ∀ s, Dh s = D s := fun _ => rfl
  have hfn : ∀ (s : ℝ) (n : ℤ), D (s + n) = (f ^ n) (D s) := fun s n => apply_add_int_of_add_one hf n s
  obtain ⟨Ψ, k1, k2⟩ := hF.prodT 1 h1'
  obtain ⟨Φ, k3, -⟩ := hF.prodT (-1) neg_one_sq
  set c : ℝ × ℝ → T := fun p => Ψ.symm (E p.1, p.2) with hc
  have hcc : Continuous c := Ψ.symm.continuous.comp ((hEc.comp continuous_fst).prodMk continuous_snd)
  have hccM : Continuous fun p => (c p : M) := continuous_subtype_val.comp hcc
  have hΨ : ∀ p, Ψ (c p) = (E p.1, p.2) := fun p => Ψ.apply_symm_apply _
  have hfix : ∀ p, FutureEnd B 1 (c p) (E p.1) := fun p => by have := k1 (c p); rwa [hΨ] at this
  have hrel : ∀ a s s', B.IsoFutLeafRel 1 (c (a, s)) (c (a, s')) ↔ s ≤ s' := fun a s s' => by rw [k2, hΨ, hΨ]; simp
  have hcs : ∀ (a : ℝ) (q : T), (Ψ q).1 = E a → c (a, (Ψ q).2) = q := fun a q h => by
    simp only [hc, ← h, Prod.mk.eta, Homeomorph.symm_apply_apply]
  have honto : ∀ a s w, B.IsoFutLeafRel 1 (c (a, s)) w ∨ B.IsoFutLeafRel 1 w (c (a, s)) → ∃ s', (c (a, s') : M) = w := by
    intro a s w hw
    have key : ∃ hw : w ∈ T, (Ψ ⟨w, hw⟩).1 = E a := by
      rcases hw with hw | hw
      · have hwT := hF.sat 1 h1' _ (c (a, s)).2 w hw
        have := ((k2 (c (a, s)) ⟨w, hwT⟩).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this.symm⟩
      · have hwT := hF.sat' 1 h1' _ (c (a, s)).2 w hw
        have := ((k2 ⟨w, hwT⟩ (c (a, s))).1 hw).1
        rw [hΨ] at this
        exact ⟨hwT, this⟩
    obtain ⟨hwT, h⟩ := key
    exact ⟨_, congrArg Subtype.val (hcs a ⟨w, hwT⟩ h)⟩
  -- one leaf at a time
  have hone : ∀ a, ∃ γ : ℝ → ℝ, LeafPath B T E 1 a (fun s => (c (a, s) : M)) γ ∧ StrictMono (fun s => D (γ s)) ∧
      Tendsto (fun s => D (γ s)) atTop (𝓝 (D a)) ∧ Tendsto (fun s => D (γ s)) atBot (𝓝 (D a - 1)) ∧ Tendsto γ atTop (𝓝 a) := by
    intro a
    obtain ⟨c₁, β₁, hL, hm, ht, hb⟩ := hF.turn h1' hE hR hDc hDo a
    simp only [one_mul] at hm ht hb
    obtain ⟨τ, hτ⟩ := hL.exists_reparam (c₀ := fun s => (c (a, s) : M)) hF.ds (hrel a) (honto a) (by
      have h3 : (Ψ ⟨c₁ 0, hL.mem 0⟩).1 = E a := Subtype.ext (futureEnd_unique (k1 _) (hL.fixed 0))
      have h4 : (c (a, (Ψ ⟨c₁ 0, hL.mem 0⟩).2) : M) = c₁ 0 := congrArg Subtype.val (hcs a _ h3)
      refine hL.onto 0 _ ?_
      rw [← h4]
      exact (le_total _ _).imp (hrel _ _ _).2 (hrel _ _ _).2)
    have hτc : Continuous τ := τ.continuous
    have e1 : Tendsto (fun s => D (β₁ (τ s))) atTop (𝓝 (D a)) := by
      simpa using (ht.comp τ.tendsto_atTop).add_const (D a)
    have e2 : Tendsto (fun s => D (β₁ (τ s))) atBot (𝓝 (D a - 1)) := by
      simpa [add_comm, sub_eq_add_neg] using (hb.comp τ.tendsto_atBot).add_const (D a)
    refine ⟨fun s => β₁ (τ s), ⟨hccM.comp (by fun_prop), fun s => (c (a, s)).2, fun s => hfix (a, s), hrel a, honto a, hL.contβ.comp hτc,
      fun s => by rw [← hτ s]; exact hL.moving _⟩, fun s s' h => ?_, e1, e2, ?_⟩
    · have := hm (τ.strictMono h)
      simp only at this ⊢
      linarith
    · have := (Dh.symm.continuous.tendsto _).comp e1
      simpa [Function.comp_def, ← hDh] using this
  choose γ hγL hγm hγt hγb hγa using hone
  -- the lift on the plane
  let m : C(ℝ × ℝ, Z) := ⟨fun p => (Φ (c p)).1, continuous_fst.comp (Φ.continuous.comp hcc)⟩
  have hm : ∀ p, FutureEnd B (-1) (c p) (m p) := fun p => k3 (c p)
  have hγE : ∀ a s, E (γ a s) = m (a, s) := fun a s => Subtype.ext (futureEnd_unique ((hγL a).moving s) (hm (a, s)))
  obtain ⟨β', ⟨hβ0, hβE'⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts m (0, 0) (γ 0 0) (hγE 0 0)
  set β : ℝ × ℝ → ℝ := fun p => β' p with hβ
  have hβc : Continuous β := β'.continuous
  have hβE : ∀ p, E (β p) = m p := fun p => congrFun hβE' p
  have hdiff : ∀ a, ∃ n : ℤ, ∀ s, β (a, s) = γ a s + n := fun a => by
    obtain ⟨n, hn⟩ := hE.fiber (γ a 0) (β (a, 0)) (by rw [hγE, hβE])
    exact ⟨n, congrFun (hE.isCoveringMap.eq_of_comp_eq (g₁ := fun s => β (a, s)) (g₂ := fun s => γ a s + n) (by fun_prop)
      ((hγL a).contβ.add continuous_const) (funext fun s => by
        simp only [Function.comp_apply]; rw [hE.add_int, hβE, hγE]) 0 hn)⟩
  have hL : ∀ a, LeafPath B T E 1 a (fun s => (c (a, s) : M)) fun s => β (a, s) := fun a =>
    ⟨(hγL a).cont, (hγL a).mem, (hγL a).fixed, (hγL a).rel, (hγL a).onto, by fun_prop, fun s => by rw [hβE]; exact hm _⟩
  -- one element for the two foliations, everywhere
  let P : ℝ × ℝ → Prop := fun p => ∀ e ∈ B.atlas, (c p : M) ∈ e.source →
    ∃ G, Reads B T (fun a => (E a : M)) D 1 e (c p) p.1 G ∧ Reads B T (fun a => (E a : M)) D (-1) e (c p) (β p) G
  have hloc : IsLocallyConstant P := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    obtain ⟨e, he, hse, -⟩ := id (hF.ds (c p).2)
    obtain ⟨G₁, h1⟩ := hR 1 h1' p.1 (c p) (c p).2 (hfix p) e he hse
    obtain ⟨G₂, h2⟩ := hR (-1) neg_one_sq (β p) (c p) (c p).2 (by rw [hβE]; exact hm p) e he hse
    have key : ∀ᶠ p' in 𝓝 p, P p' ↔ G₁ = G₂ := by
      have h3 : ContinuousAt (fun p' => ((c p' : M), p'.1)) p := (hccM.prodMk continuous_fst).continuousAt
      have h4 : ContinuousAt (fun p' => ((c p' : M), β p')) p := (hccM.prodMk hβc).continuousAt
      filter_upwards [h3.eventually (eventually_eventually_nhds.2 h1), h4.eventually (eventually_eventually_nhds.2 h2),
        hccM.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hse)] with p' h5 h6 h7
      constructor
      · intro h
        obtain ⟨G, h8, h9⟩ := h e he h7
        rw [hF.readsBy_unique h1' hEc hDo (c p').2 (hfix p') h5 h8, hF.readsBy_unique neg_one_sq hEc hDo (c p').2 (by rw [hβE]; exact hm p') h6 h9]
      · rintro rfl e' he' h8
        obtain ⟨g, hg⟩ := AnnulusFullTurn.reads_chart (T := T) (E := fun a => (E a : M)) (D := D) he he' (hF.ds (c p').2) h7 h8
        exact ⟨_, hg 1 h1' _ _ h5, hg (-1) neg_one_sq _ _ h6⟩
    filter_upwards [key] with p' hp'
    exact propext (hp'.trans key.self_of_nhds.symm)
  have hP0 : P (0, 0) := fun e he hse => by
    obtain ⟨G, hG1, hG2⟩ := hF.exists_readsBoth h1' hEc hR hDo (hγL 0) (hγa 0) 0 e he hse
    refine ⟨G, hG1, ?_⟩
    rw [show β (0, 0) = γ 0 0 from hβ0]; exact hG2
  have hP : ∀ p, P p := fun p => by rw [hloc.apply_eq_of_preconnectedSpace p (0, 0)]; exact hP0
  -- the window
  have hne : ∀ p (n : ℤ), D (β p) ≠ D p.1 + n := fun p n => hF.ne h1' (hL p.1) (fun s => hP (p.1, s)) p.2 n
  have hγw : ∀ a s, D (γ a s) ∈ Ioo (D a - 1) (D a) := fun a s =>
    ⟨((hγm a).monotone.le_of_tendsto (hγb a) _).trans_lt (hγm a (sub_one_lt s)),
      (hγm a (lt_add_one s)).trans_le ((hγm a).monotone.ge_of_tendsto (hγt a) _)⟩
  have hw : ∀ p, D (β p) ∈ Ioo (D p.1 - 1) (D p.1) := by
    have huc : Continuous fun p : ℝ × ℝ => D (β p) - D p.1 := by fun_prop
    have h0 : D (β (0, 0)) - D 0 ∈ Ioo (-1 : ℝ) 0 := by
      have := hγw 0 0
      rw [show β (0, 0) = γ 0 0 from hβ0]
      constructor <;> linarith [this.1, this.2]
    intro p
    constructor
    · by_contra h
      obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge (c := -1) huc ⟨p, by linarith [not_lt.1 h]⟩ ⟨(0, 0), h0.1.le⟩
      exact hne q (-1) (by push_cast; linarith)
    · by_contra h
      obtain ⟨q, hq⟩ := mem_range_of_exists_le_of_exists_ge (c := 0) huc ⟨(0, 0), h0.2.le⟩ ⟨p, by linarith [not_lt.1 h]⟩
      exact hne q 0 (by push_cast; linarith)
  have hβγ : ∀ a s, β (a, s) = γ a s := by
    intro a
    obtain ⟨n, hn⟩ := hdiff a
    have h1 : D (a + n) ≤ D a := by
      have h2 : Tendsto (fun s => D (γ a s + n)) atTop (𝓝 (D (a + n))) := (hDc.tendsto _).comp ((hγa a).add_const _)
      exact le_of_tendsto h2 (Eventually.of_forall fun s => by rw [← hn]; exact (hw (a, s)).2.le)
    have h3 : D a - 1 ≤ D (a + n) - 1 := by
      have h2 : Tendsto (fun s => D (γ a s + n)) atBot (𝓝 ((f ^ n) (D a - 1))) := by
        simp only [hfn]
        exact ((GTilde.continuous _).tendsto _).comp (hγb a)
      have h4 : (f ^ n) (D a - 1) = D (a + n) - 1 := by
        rw [hfn]
        exact apply_sub_one _ _
      rw [← h4]
      exact ge_of_tendsto h2 (Eventually.of_forall fun s => by rw [← hn]; exact (hw (a, s)).1.le)
    have h5 : a + n = a := hinj (le_antisymm h1 (by linarith))
    intro s
    rw [hn, show (n : ℝ) = 0 by linarith, add_zero]
  refine ⟨c, β, ⟨?_, fun q => ?_, hβc, hL, fun p p' => ?_, fun p n => ?_, fun a => ?_, fun a => ?_, fun a => ?_, hP⟩⟩
  · refine Ψ.symm.isLocalHomeomorph.comp (g := Ψ.symm) (f := fun p : ℝ × ℝ => (E p.1, p.2)) (IsLocalHomeomorph.mk _ fun p => ?_)
    obtain ⟨e, he, hee⟩ := hE.isCoveringMap.isLocalHomeomorph p.1
    exact ⟨e.prod (OpenPartialHomeomorph.refl ℝ), ⟨he, trivial⟩, fun q _ => by rw [hee]; rfl⟩
  · obtain ⟨a, ha⟩ := hE.surjective (Ψ q).1
    exact ⟨_, hcs a q ha.symm⟩
  · constructor
    · intro h
      have h2 := congrArg Ψ h
      rw [hΨ, hΨ, Prod.mk.injEq] at h2
      obtain ⟨n, hn⟩ := hE.fiber _ _ h2.1
      exact ⟨n, Prod.ext hn h2.2.symm⟩
    · rintro ⟨n, rfl⟩
      simp only [hc, hE.add_int]
  · -- both lift one map
    have hcn : ∀ s, c (p.1 + n, s) = c (p.1, s) := fun s => by simp only [hc, hE.add_int]
    obtain ⟨k, hk⟩ := hE.fiber (β (p.1, 0)) (β (p.1 + n, 0)) (by rw [hβE, hβE]; show (Φ _).1 = (Φ _).1; rw [hcn])
    have h1 : ∀ s, β (p.1 + n, s) = β (p.1, s) + k := congrFun (hE.isCoveringMap.eq_of_comp_eq (g₁ := fun s => β (p.1 + n, s)) (g₂ := fun s => β (p.1, s) + k)
      (by fun_prop) (by fun_prop) (funext fun s => by
        simp only [Function.comp_apply]; rw [hE.add_int, hβE, hβE]; show (Φ _).1 = (Φ _).1; rw [hcn]) 0 hk)
    have h2 : p.1 + n = p.1 + k := by
      refine tendsto_nhds_unique (hγa (p.1 + n)) (((hγa p.1).add_const (k : ℝ)).congr fun s => ?_)
      rw [← hβγ, ← hβγ, h1]
    rw [h1, show (k : ℝ) = n by linarith]
  · simp only [hβγ]; exact hγm a
  · simp only [hβγ]
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩; exact hγw a s
    · rintro x ⟨hx1, hx2⟩
      obtain ⟨u, hu⟩ := ((hγb a).eventually (gt_mem_nhds hx1)).exists
      obtain ⟨v, hv⟩ := ((hγt a).eventually (lt_mem_nhds hx2)).exists
      exact mem_range_of_exists_le_of_exists_ge (hDc.comp (hγL a).contβ) ⟨u, hu.le⟩ ⟨v, hv.le⟩
  · simp only [hβγ]; exact hγa a

end Param

/-! ## 3. The map `Ψ` on the closed strip, future form -/

section Core

variable {M : Type*} [TopologicalSpace M] {B : SingularHSStructure M} {T Z Z' : Set M} {E : ℝ → Z} {E' : ℝ → Z'} {D : ℝ → ℝ} {c : ℝ × ℝ → T} {β : ℝ × ℝ → ℝ}

/-- `(a, s) ↦ (D a, D (β (a, s)))`, the labels of the point `c (a, s)`. -/
def labels (D : ℝ → ℝ) (β : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (D p.1, D (β p))

theorem Param.labels_injective (hP : Param B T E D c β) (hinj : Function.Injective D) : Function.Injective (labels D β) := by
  rintro ⟨a, s⟩ ⟨a', s'⟩ h
  simp only [labels, Prod.mk.injEq] at h
  obtain rfl := hinj h.1
  exact Prod.ext rfl ((hP.mono a).injective h.2)

theorem Param.range_labels (hP : Param B T E D c β) (hsur : Function.Surjective D) : range (labels D β) = strip := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨a, s⟩, h⟩
    rw [← h]
    have : D (β (a, s)) ∈ Ioo (D a - 1) (D a) := by rw [← hP.turn a]; exact mem_range_self s
    exact ⟨this.1, this.2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, rfl⟩ := hsur x
    have h3 : y ∈ range fun s => D (β (a, s)) := by rw [hP.turn a]; exact ⟨h1, h2⟩
    obtain ⟨s, rfl⟩ := h3
    exact ⟨(a, s), rfl⟩

/-- The labels are coordinates: an increasing function of `s`, continuous in `(a, s)`, has a continuous inverse. -/
theorem Param.isOpenEmbedding_labels (hP : Param B T E D c β) (hDc : Continuous D) (hDo : IsOpenMap D) (hsur : Function.Surjective D) :
    IsOpenEmbedding (labels D β) := by
  have hinj := injective_of_isOpenMap_real hDc hDo
  have hβ := hP.cont
  have hc : Continuous (labels D β) := (hDc.comp continuous_fst).prodMk (hDc.comp hβ)
  refine .of_continuous_injective_isOpenMap hc (hP.labels_injective hinj) (isOpenMap_iff_nhds_le.2 ?_)
  let Dh : ℝ ≃ₜ ℝ := (Equiv.ofBijective D ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hDc hDo
  have hDh : ∀ x, D (Dh.symm x) = x := fun x => Dh.apply_symm_apply x
  rintro ⟨a, s⟩ N hN
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (show labels D β ⁻¹' N ∈ 𝓝 (a, s) from hN)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hV
  have hda : Dh.symm (D a) = a := Dh.symm_apply_apply a
  have h1 : Tendsto (fun w : ℝ × ℝ => Dh.symm w.1) (𝓝 (labels D β (a, s))) (𝓝 a) := by
    have := (Dh.symm.continuous.comp continuous_fst).tendsto (labels D β (a, s))
    simpa only [Function.comp_def, labels, hda] using this
  have h2 : ∀ t : ℝ, Tendsto (fun w : ℝ × ℝ => D (β (Dh.symm w.1, t))) (𝓝 (labels D β (a, s))) (𝓝 (D (β (a, t)))) := fun t =>
    ((show Continuous fun a => D (β (a, t)) by fun_prop).tendsto a).comp h1
  have h3 : Tendsto (fun w : ℝ × ℝ => w.2) (𝓝 (labels D β (a, s))) (𝓝 (D (β (a, s)))) := continuous_snd.tendsto _
  filter_upwards [h1.eventually hU, (h2 (s - δ / 2)).eventually_lt h3 (hP.mono a (by linarith)), h3.eventually_lt (h2 (s + δ / 2)) (hP.mono a (by linarith))]
    with ⟨x, y⟩ h4 h5 h6
  simp only at h4 h5 h6
  obtain ⟨t, ht, h7⟩ := intermediate_value_Icc (show s - δ / 2 ≤ s + δ / 2 by linarith)
    (show Continuous fun t => D (β (Dh.symm x, t)) by fun_prop).continuousOn ⟨h5.le, h6.le⟩
  have h8 : labels D β (Dh.symm x, t) = (x, y) := Prod.ext (hDh x) h7
  rw [← h8]
  refine hUV ⟨h4, hball ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [ht.1, ht.2]

open Classical in
/-- **The map `Ψ`**: `E a` at `(D a, D a)`, `E' a` at `(D a, D a − 1)`, `c (a, s)` at `(D a, D (β (a, s)))`. -/
def stripMap (E : ℝ → Z) (E' : ℝ → Z') (D : ℝ → ℝ) (c : ℝ × ℝ → T) (β : ℝ × ℝ → ℝ) (w : ℝ × ℝ) : M :=
  if w.2 = w.1 then E (Function.invFun D w.1) else if w.2 = w.1 - 1 then E' (Function.invFun D w.1) else c (Function.invFun (labels D β) w)

/-- **What is asked of the two circles**, future form: `T` lies between `Z` and `Z'`, and the `1`-leaf that ends at `E a` comes from `E' a`. -/
structure Ends (B : SingularHSStructure M) (T : Set M) {Z Z' : Set M} (E : ℝ → Z) (E' : ℝ → Z') : Prop where
  between : Between B T Z
  side : Side B.neg T Z'
  past : ∀ p ∈ T, ∀ a, FutureEnd B 1 p (E a) → PastEnd B 1 p (E' a)
  cont : Continuous E'
  fiber : ∀ a a', E' a = E' a' ↔ ∃ n : ℤ, a' = a + n
  notMem : ∀ z ∈ Z', z ∉ B.regDeSitter
  disj : Disjoint Z Z'

variable (hP : Param B T E D c β) (hEn : Ends B T E E') (hDc : Continuous D) (hDo : IsOpenMap D) (hsur : Function.Surjective D)

omit [TopologicalSpace M] in
include hDc hDo in
theorem stripMap_diag (a : ℝ) : stripMap E E' D c β (D a, D a) = E a := by
  rw [stripMap, if_pos rfl]
  simp only
  rw [Function.leftInverse_invFun (injective_of_isOpenMap_real hDc hDo)]

omit [TopologicalSpace M] in
include hDc hDo in
theorem stripMap_diag' (a : ℝ) : stripMap E E' D c β (D a, D a - 1) = E' a := by
  rw [stripMap, if_neg (by simp only; linarith), if_pos rfl]
  simp only
  rw [Function.leftInverse_invFun (injective_of_isOpenMap_real hDc hDo)]

include hP in
theorem labels_mem (p : ℝ × ℝ) : labels D β p ∈ strip := by
  obtain ⟨a, s⟩ := p
  have : D (β (a, s)) ∈ Ioo (D a - 1) (D a) := by rw [← hP.turn a]; exact mem_range_self s
  exact ⟨this.1, this.2⟩

include hP hDc hDo in
theorem stripMap_labels (p : ℝ × ℝ) : stripMap E E' D c β (labels D β p) = c p := by
  have h := labels_mem hP p
  rw [stripMap, if_neg h.2.ne, if_neg h.1.ne', Function.leftInverse_invFun (hP.labels_injective (injective_of_isOpenMap_real hDc hDo))]

include hP hsur in
/-- The three kinds of points of the closed strip. -/
theorem closedStrip_cases {w : ℝ × ℝ} (hw : w ∈ closedStrip) : (∃ p, w = labels D β p) ∨ (∃ a, w = (D a, D a)) ∨ ∃ a, w = (D a, D a - 1) := by
  obtain ⟨x, y⟩ := w
  obtain ⟨a, rfl⟩ := hsur x
  rcases hw.2.eq_or_lt with h | h
  · exact Or.inr (Or.inl ⟨a, Prod.ext rfl h⟩)
  · rcases hw.1.eq_or_lt with h' | h'
    · exact Or.inr (Or.inr ⟨a, Prod.ext rfl h'.symm⟩)
    · have : ((D a, y) : ℝ × ℝ) ∈ range (labels D β) := by rw [hP.range_labels hsur]; exact ⟨h', h⟩
      obtain ⟨p, hp⟩ := this
      exact Or.inl ⟨p, hp.symm⟩

include hP hEn in
/-- **Near the future end the leaves near `E a₀` stay near `E a₀`**: `c (a, s) → E a₀` for `a → a₀`, `s → +∞`. -/
theorem near_top (a₀ : ℝ) {V : Set M} (hV : V ∈ 𝓝 (E a₀ : M)) : ∃ S : ℝ, ∀ᶠ a in 𝓝 a₀, ∀ s ≥ S, (c (a, s) : M) ∈ V := by
  have hsink := hEn.between.sink 1 (one_pow 2) (E a₀) (E a₀).2 V hV
  obtain ⟨S, hS⟩ := ((hP.leaf a₀).tendsto_end.eventually (eventually_eventually_nhds.2 hsink)).exists
  refine ⟨S, ?_⟩
  have hc : ContinuousAt (fun a => (c (a, S) : M)) a₀ := (continuous_subtype_val.comp (hP.homeo.continuous.comp (by fun_prop))).continuousAt
  filter_upwards [hc.eventually hS] with a ha s hs
  obtain ⟨-, -, -, -, h⟩ := ha (hEn.between.ds (c (a, S)).2)
  exact h (((hP.leaf a).rel S s).2 hs)

include hP hEn in
/-- **Near the past end**: `c (a, s) → E' a₀` for `a → a₀`, `s → −∞`. -/
theorem near_bot (a₀ : ℝ) {V : Set M} (hV : V ∈ 𝓝 (E' a₀ : M)) : ∃ S : ℝ, ∀ᶠ a in 𝓝 a₀, ∀ s ≤ S, (c (a, s) : M) ∈ V := by
  have hsink := hEn.side.sink (-1) neg_one_sq (E' a₀) (E' a₀).2 V hV
  have hpast := (hP.leaf a₀).tendsto_past (hEn.past _ (c (a₀, 0)).2 a₀ ((hP.leaf a₀).fixed 0))
  obtain ⟨S, hS⟩ := (hpast.eventually (eventually_eventually_nhds.2 hsink)).exists
  refine ⟨S, ?_⟩
  have hc : ContinuousAt (fun a => (c (a, S) : M)) a₀ := (continuous_subtype_val.comp (hP.homeo.continuous.comp (by fun_prop))).continuousAt
  filter_upwards [hc.eventually hS] with a ha s hs
  obtain ⟨-, -, -, -, h⟩ := ha (by rw [SingularHSStructure.regDeSitter_neg]; exact hEn.between.ds (c (a, S)).2)
  exact h ((isoFutLeafRel_antipodal_iff (one_pow 2)).2 (((hP.leaf a).rel s S).2 hs))

include hP hEn hDc hDo hsur in
/-- **`Ψ` is continuous on the closed strip.** -/
theorem continuousOn_stripMap (hEc : Continuous E) : ContinuousOn (stripMap E E' D c β) closedStrip := by
  have hinj := injective_of_isOpenMap_real hDc hDo
  let Dh : ℝ ≃ₜ ℝ := (Equiv.ofBijective D ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hDc hDo
  have hda : ∀ a, Dh.symm (D a) = a := fun a => Dh.symm_apply_apply a
  have hβ := hP.cont
  have hlim : ∀ (a₀ y : ℝ), Tendsto (fun w : ℝ × ℝ => Dh.symm w.1) (𝓝 (D a₀, y)) (𝓝 a₀) := fun a₀ y => by
    have := (Dh.symm.continuous.comp continuous_fst).tendsto (D a₀, y)
    simpa only [Function.comp_def, hda] using this
  have hg : ∀ (a₀ y t : ℝ), Tendsto (fun w : ℝ × ℝ => D (β (Dh.symm w.1, t))) (𝓝 (D a₀, y)) (𝓝 (D (β (a₀, t)))) := fun a₀ y t =>
    ((show Continuous fun a => D (β (a, t)) by fun_prop).tendsto a₀).comp (hlim a₀ y)
  have h2 : ∀ x y : ℝ, Tendsto (fun w : ℝ × ℝ => w.2) (𝓝 (x, y)) (𝓝 y) := fun x y => continuous_snd.tendsto _
  have h1 : ∀ x y : ℝ, Tendsto (fun w : ℝ × ℝ => w.1) (𝓝 (x, y)) (𝓝 x) := fun x y => continuous_fst.tendsto _
  intro w hw
  rcases closedStrip_cases hP hsur hw with ⟨p, rfl⟩ | ⟨a₀, rfl⟩ | ⟨a₀, rfl⟩
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, ← (hP.isOpenEmbedding_labels hDc hDo hsur).map_nhds_eq, tendsto_map'_iff, stripMap_labels hP hDc hDo]
    refine ((continuous_subtype_val.comp hP.homeo.continuous).tendsto p).congr fun q => ?_
    simp only [Function.comp_apply]
    rw [stripMap_labels hP hDc hDo]
  · intro V hV
    rw [stripMap_diag hDc hDo] at hV
    obtain ⟨S, hS⟩ := near_top hP hEn a₀ hV
    have hwin := (labels_mem hP (a₀, S)).2
    show ∀ᶠ w in 𝓝[closedStrip] _, stripMap E E' D c β w ∈ V
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hlim a₀ (D a₀)).eventually hS),
      nhdsWithin_le_nhds ((hlim a₀ (D a₀)).eventually ((continuous_subtype_val.comp hEc).continuousAt.preimage_mem_nhds hV)),
      nhdsWithin_le_nhds ((hg a₀ (D a₀) S).eventually_lt (h2 _ _) hwin),
      nhdsWithin_le_nhds (((h1 (D a₀) (D a₀)).sub_const 1).eventually_lt (h2 _ _) (by linarith))] with w hw h3 h4 h5 h6
    rcases closedStrip_cases hP hsur hw with ⟨⟨a, s⟩, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [stripMap_labels hP hDc hDo]
      simp only [labels, hda] at h3 h5
      exact h3 s ((hP.mono a).lt_iff_lt.1 h5).le
    · rw [stripMap_diag hDc hDo]
      simp only [hda] at h4
      exact h4
    · exact absurd h6 (lt_irrefl _)
  · intro V hV
    rw [stripMap_diag' hDc hDo] at hV
    obtain ⟨S, hS⟩ := near_bot hP hEn a₀ hV
    have hwin := (labels_mem hP (a₀, S)).1
    show ∀ᶠ w in 𝓝[closedStrip] _, stripMap E E' D c β w ∈ V
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hlim a₀ (D a₀ - 1)).eventually hS),
      nhdsWithin_le_nhds ((hlim a₀ (D a₀ - 1)).eventually ((continuous_subtype_val.comp hEn.cont).continuousAt.preimage_mem_nhds hV)),
      nhdsWithin_le_nhds ((h2 _ _).eventually_lt (hg a₀ (D a₀ - 1) S) hwin),
      nhdsWithin_le_nhds ((h2 (D a₀) (D a₀ - 1)).eventually_lt (h1 _ _) (by linarith))] with w hw h3 h4 h5 h6
    rcases closedStrip_cases hP hsur hw with ⟨⟨a, s⟩, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · rw [stripMap_labels hP hDc hDo]
      simp only [labels, hda] at h3 h5
      exact h3 s ((hP.mono a).lt_iff_lt.1 h5).le
    · exact absurd h6 (lt_irrefl _)
    · rw [stripMap_diag' hDc hDo]
      simp only [hda] at h4
      exact h4

include hP hEn hDc hDo hsur in
/-- **The equivalence**: `Ψ w = Ψ w'` if and only if `w' = (fⁿ, fⁿ) w`. -/
theorem stripMap_eq_iff [T2Space M] (hE : IsPeriodicCover E) {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) {w w' : ℝ × ℝ} (hw : w ∈ closedStrip) (hw' : w' ∈ closedStrip) :
    stripMap E E' D c β w = stripMap E E' D c β w' ↔ ∃ n : ℤ, w' = ((f ^ n) w.1, (f ^ n) w.2) := by
  have hinj := injective_of_isOpenMap_real hDc hDo
  have hfn : ∀ (s : ℝ) (n : ℤ), (f ^ n) (D s) = D (s + n) := fun s n => (apply_add_int_of_add_one hf n s).symm
  have hfn' : ∀ (s : ℝ) (n : ℤ), (f ^ n) (D s - 1) = D (s + n) - 1 := fun s n => by
    rw [apply_sub_one, hfn]
  have hZ : ∀ p a, (c p : M) ≠ E a := fun p a h => hEn.between.notMem (E a).2 (h ▸ hEn.between.ds (c p).2)
  have hZ' : ∀ p a, (c p : M) ≠ E' a := fun p a h => hEn.notMem _ (E' a).2 (h ▸ hEn.between.ds (c p).2)
  have hZZ : ∀ a a', (E a : M) ≠ E' a' := fun a a' h => Set.disjoint_left.1 hEn.disj (E a).2 (h ▸ (E' a').2)
  have hlt := fun p => labels_mem hP p
  rcases closedStrip_cases hP hsur hw with ⟨p, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases closedStrip_cases hP hsur hw' with ⟨p', rfl⟩ | ⟨a', rfl⟩ | ⟨a', rfl⟩ <;>
    simp only [stripMap_labels hP hDc hDo, stripMap_diag hDc hDo, stripMap_diag' hDc hDo]
  · rw [Subtype.coe_inj, hP.fiber]
    refine exists_congr fun n => ?_
    simp only [labels, hfn]
    rw [← hP.shift]
    exact ⟨fun h => by rw [h], fun h => hP.labels_injective hinj h⟩
  · refine iff_of_false (hZ _ _) ?_
    rintro ⟨n, h⟩
    simp only [labels, hfn, Prod.mk.injEq] at h
    have := h.1.symm.trans h.2
    rw [← hP.shift] at this
    exact (hlt (p.1 + n, p.2)).2.ne this.symm
  · refine iff_of_false (hZ' _ _) ?_
    rintro ⟨n, h⟩
    simp only [labels, hfn, Prod.mk.injEq] at h
    rw [← hP.shift, h.1] at h
    exact (hlt (p.1 + n, p.2)).1.ne h.2
  · refine iff_of_false (fun h => hZ _ _ h.symm) ?_
    rintro ⟨n, h⟩
    simp only [hfn, labels, Prod.mk.injEq] at h
    exact (hlt p').2.ne (h.2.trans h.1.symm)
  · rw [Subtype.coe_inj]
    constructor
    · intro h
      obtain ⟨n, rfl⟩ := hE.fiber _ _ h
      exact ⟨n, by simp only [hfn]⟩
    · rintro ⟨n, h⟩
      simp only [hfn, Prod.mk.injEq] at h
      rw [hinj h.1, hE.add_int]
  · refine iff_of_false (hZZ _ _) ?_
    rintro ⟨n, h⟩
    simp only [hfn, Prod.mk.injEq] at h
    linarith [h.1, h.2]
  · refine iff_of_false (fun h => hZ' _ _ h.symm) ?_
    rintro ⟨n, h⟩
    simp only [hfn, hfn', labels, Prod.mk.injEq] at h
    rw [← h.1] at h
    exact (hlt p').1.ne' h.2
  · refine iff_of_false (fun h => hZZ _ _ h.symm) ?_
    rintro ⟨n, h⟩
    simp only [hfn, hfn', Prod.mk.injEq] at h
    linarith [h.1, h.2]
  · rw [Subtype.coe_inj, hEn.fiber]
    refine exists_congr fun n => ?_
    simp only [hfn, hfn', Prod.mk.injEq]
    exact ⟨fun h => by rw [h]; exact ⟨rfl, rfl⟩, fun h => hinj h.1⟩

include hP hEn hDc hDo hsur in
/-- **`Ψ` in the charts, inside the strip.** -/
theorem reads_strip {w : ℝ × ℝ} (hw : w ∈ strip) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ B.atlas) (hwe : stripMap E E' D c β w ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 w, e (stripMap E E' D c β w') = G • futPt w' := by
  have hβ := hP.cont
  obtain ⟨p, rfl⟩ : w ∈ range (labels D β) := by rw [hP.range_labels hsur]; exact hw
  rw [stripMap_labels hP hDc hDo] at hwe
  obtain ⟨G, h1, h2⟩ := hP.reads p e he hwe
  have hcc : Continuous fun p => (c p : M) := continuous_subtype_val.comp hP.homeo.continuous
  refine ⟨G, ?_⟩
  rw [← (hP.isOpenEmbedding_labels hDc hDo hsur).map_nhds_eq, eventually_map]
  have h3 : ContinuousAt (fun p' => ((c p' : M), p'.1)) p := (hcc.prodMk continuous_fst).continuousAt
  have h4 : ContinuousAt (fun p' => ((c p' : M), β p')) p := (hcc.prodMk hβ).continuousAt
  filter_upwards [h3.eventually h1, h4.eventually h2, hcc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hwe)] with p' h5 h6 h7
  rw [stripMap_labels hP hDc hDo]
  have h8 := h5 (c p').2 ((hP.leaf p'.1).fixed p'.2)
  have h9 := h6 (c p').2 ((hP.leaf p'.1).moving p'.2)
  have hd : e (c p') ∈ HS.piece 2 .deSitter := (B.mem_regDeSitter_iff.1 (hEn.between.ds (c p').2)).2 e he h7
  have hd' : G⁻¹ • e (c p') ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff _).2 hd
  have h10 : G⁻¹ • e (c p') = futPt (labels D β p') := eq_labelPt true (labels_mem hP p') hd' (by rw [show leafSign true = 1 from rfl, isoField_smul (one_pow 2) _ hd, h8, inv_smul_smul]; rfl)
    (by rw [show -leafSign true = -1 from rfl, isoField_smul neg_one_sq _ hd, h9, inv_smul_smul]; rfl)
  rw [← h10, smul_inv_smul]

include hP hEn hDc hDo hsur in
/-- **`Ψ` in the charts, on the closed strip**: near a point of a side the elements of the points of the strip are one element, since these points form a convex set, and the reading passes to the limit. -/
theorem reads_closedStrip (hEc : Continuous E) {w₀ : ℝ × ℝ} (hw₀ : w₀ ∈ closedStrip) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ B.atlas)
    (hwe : stripMap E E' D c β w₀ ∈ e.source) : ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w in 𝓝[closedStrip] w₀, e (stripMap E E' D c β w) = G • futPt w := by
  set ψ := stripMap E E' D c β with hψ
  have hcont : ContinuousOn ψ closedStrip := continuousOn_stripMap hP hEn hDc hDo hsur hEc
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hcont w₀ hw₀).preimage_mem_nhdsWithin (e.open_source.mem_nhds hwe))
  have hconv : IsPreconnected (Metric.ball w₀ r ∩ strip) := ((convex_ball w₀ r).inter convex_strip).isPreconnected
  obtain ⟨w₁, hw₁b, hw₁⟩ := mem_closure_iff.1 (closedStrip_subset_closure hw₀) _ Metric.isOpen_ball (Metric.mem_ball_self hr)
  have hsrc : ∀ w ∈ Metric.ball w₀ r ∩ strip, ψ w ∈ e.source := fun w hw => hball ⟨hw.1, strip_subset hw.2⟩
  let Q : ℝ × ℝ → Causal.Flat.lorentz 2 → Prop := fun w G => ∀ᶠ w' in 𝓝 w, e (ψ w') = G • futPt w'
  have hex : ∀ w ∈ Metric.ball w₀ r ∩ strip, ∃ G, Q w G := fun w hw => reads_strip hP hEn hDc hDo hsur hw.2 he (hsrc w hw)
  have huniq : ∀ {w G G'}, w ∈ strip → Q w G → Q w G' → G = G' := fun hw h h' =>
    eq_of_eventually_futPt hw (by filter_upwards [h, h'] with w' h1 h2; rw [← h1, h2])
  obtain ⟨G, hG⟩ := hex w₁ ⟨hw₁b, hw₁⟩
  have hall : ∀ w ∈ Metric.ball w₀ r ∩ strip, Q w G := fun w hw =>
    hconv.induction₂' (fun x y => ∀ K, Q x K → Q y K) (fun x hx => by
        obtain ⟨K₀, hK₀⟩ := hex x hx
        filter_upwards [nhdsWithin_le_nhds (eventually_eventually_nhds.2 hK₀), self_mem_nhdsWithin] with y hy hyC
        exact ⟨fun K h => huniq hx.2 hK₀ h ▸ hy, fun K h => huniq hyC.2 hy h ▸ hK₀⟩)
      (fun x y z _ _ _ h1 h2 K h => h2 K (h1 K h)) ⟨hw₁b, hw₁⟩ hw G hG
  refine ⟨G, ?_⟩
  filter_upwards [inter_mem_nhdsWithin closedStrip (Metric.ball_mem_nhds w₀ hr)] with w hw
  haveI : (𝓝[Metric.ball w₀ r ∩ strip] w).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    exact Metric.isOpen_ball.inter_closure ⟨hw.2, closedStrip_subset_closure hw.1⟩
  have hle : 𝓝[Metric.ball w₀ r ∩ strip] w ≤ 𝓝[closedStrip] w := nhdsWithin_mono _ (inter_subset_right.trans strip_subset)
  have h1 : Tendsto (fun w => e (ψ w)) (𝓝[Metric.ball w₀ r ∩ strip] w) (𝓝 (e (ψ w))) :=
    (e.continuousAt (hball ⟨hw.2, hw.1⟩)).tendsto.comp ((hcont w hw.1).tendsto.mono_left hle)
  have h2 : Tendsto (fun w => G • futPt w) (𝓝[Metric.ball w₀ r ∩ strip] w) (𝓝 (G • futPt w)) :=
    ((continuous_futPt.const_smul G).tendsto w).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [self_mem_nhdsWithin] with w' hw'
  exact (hall w' hw').self_of_nhds

include hP hDc hDo hsur in
theorem mapsTo_strip : MapsTo (stripMap E E' D c β) strip T := by
  intro w hw
  obtain ⟨p, rfl⟩ : w ∈ range (labels D β) := by rw [hP.range_labels hsur]; exact hw
  rw [stripMap_labels hP hDc hDo]
  exact (c p).2

include hP hEn hDc hDo hsur in
theorem mapsTo_closedStrip (hEc : Continuous E) : MapsTo (stripMap E E' D c β) closedStrip (closure T) := fun w hw => by
  have h1 := ((continuousOn_stripMap hP hEn hDc hDo hsur hEc) w hw).mono strip_subset
  exact h1.mem_closure (closedStrip_subset_closure hw) (mapsTo_strip hP hDc hDo hsur)

include hP hDc hDo hsur in
/-- **`Ψ` is a local homeomorphism of the open strip onto `T`.** -/
theorem homeo_strip : IsLocalHomeomorph ((mapsTo_strip hP hDc hDo hsur).restrict (stripMap E E' D c β) strip T) := by
  let K : ℝ × ℝ ≃ₜ strip := (hP.isOpenEmbedding_labels hDc hDo hsur).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (hP.range_labels hsur))
  have h1 : (mapsTo_strip hP hDc hDo hsur).restrict (stripMap E E' D c β) strip T = c ∘ K.symm := by
    funext w
    obtain ⟨p, rfl⟩ := K.surjective w
    refine Subtype.ext ?_
    rw [Function.comp_apply, K.symm_apply_apply]
    exact stripMap_labels hP hDc hDo p
  rw [h1]
  exact hP.homeo.comp K.symm.isLocalHomeomorph

include hP hEn hDc hDo hsur in
/-- **`Ψ` is onto `closure T`, and a local homeomorphism of the closed strip onto it**: a fundamental domain is compact, so `Ψ` is a quotient map, and the group acts by homeomorphisms. -/
theorem homeo_closedStrip [T2Space M] (hE : IsPeriodicCover E) {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) :
    IsLocalHomeomorph ((mapsTo_closedStrip hP hEn hDc hDo hsur hE.isCoveringMap.continuous).restrict (stripMap E E' D c β) closedStrip (closure T)) ∧
      SurjOn (stripMap E E' D c β) closedStrip (closure T) := by
  have hEc := hE.isCoveringMap.continuous
  have hinj := injective_of_isOpenMap_real hDc hDo
  have hfn : ∀ (s : ℝ) (n : ℤ), (f ^ n) (D s) = D (s + n) := fun s n => (apply_add_int_of_add_one hf n s).symm
  let Dh : ℝ ≃ₜ ℝ := (Equiv.ofBijective D ⟨hinj, hsur⟩).toHomeomorphOfContinuousOpen hDc hDo
  have hda : ∀ a, Dh.symm (D a) = a := fun a => Dh.symm_apply_apply a
  have hmaps := mapsTo_closedStrip hP hEn hDc hDo hsur hEc
  have hcont := continuousOn_stripMap hP hEn hDc hDo hsur hEc
  have hiff := fun {w w'} => stripMap_eq_iff hP hEn hDc hDo hsur hE hf (w := w) (w' := w')
  set ψ := stripMap E E' D c β with hψ
  set r : closedStrip → closure T := hmaps.restrict ψ closedStrip (closure T) with hr
  have hrc : Continuous r := (continuousOn_iff_continuous_restrict.1 hcont).subtype_mk _
  -- the group
  have hact : ∀ (n : ℤ) (w : ℝ × ℝ), w ∈ closedStrip → ((f ^ n) w.1, (f ^ n) w.2) ∈ closedStrip := fun n w hw => by
    have hm := (GTilde.strictMono (f ^ n)).monotone
    refine ⟨?_, hm hw.2⟩
    have h2 := hm hw.1
    rwa [apply_sub_one] at h2
  -- a compact fundamental domain
  let k : Icc (0 : ℝ) 1 × Icc (0 : ℝ) 1 → closedStrip := fun q => ⟨(D q.1, D q.1 - q.2), by
    have := q.2.2
    constructor <;> simp only <;> linarith [this.1, this.2]⟩
  have hkc : Continuous k := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hred : ∀ w : closedStrip, ∃ q, r (k q) = r w := by
    rintro ⟨⟨x, y⟩, hw⟩
    obtain ⟨a, rfl⟩ := hsur x
    obtain ⟨n, hn⟩ : ∃ n : ℤ, a + n ∈ Icc (0 : ℝ) 1 := ⟨-⌊a⌋, by push_cast; constructor <;> linarith [Int.floor_le a, Int.lt_floor_add_one a]⟩
    have h1 := hact n _ hw
    have h2 : ψ (D a, y) = ψ ((f ^ n) (D a), (f ^ n) y) := (hiff hw h1).2 ⟨n, rfl⟩
    refine ⟨(⟨a + n, hn⟩, ⟨D (a + n) - (f ^ n) y, ?_⟩), Subtype.ext ?_⟩
    · have h3 := h1.1; have h4 := h1.2
      simp only [hfn] at h3 h4
      constructor <;> linarith
    · show ψ (D (a + n), D (a + n) - (D (a + n) - (f ^ n) y)) = ψ (D a, y)
      rw [h2, hfn, sub_sub_cancel]
  have hsT : ∀ z ∈ T, ∃ w ∈ strip, ψ w = z := fun z hz => by
    obtain ⟨p, hp⟩ := hP.surj ⟨z, hz⟩
    exact ⟨_, labels_mem hP p, by rw [hψ, stripMap_labels hP hDc hDo, hp]⟩
  have hcl : closure T ⊆ range fun q => ((r (k q) : closure T) : M) := by
    refine closure_minimal (fun z hz => ?_) (isCompact_range (continuous_subtype_val.comp (hrc.comp hkc))).isClosed
    obtain ⟨w, hw, rfl⟩ := hsT z hz
    obtain ⟨q, hq⟩ := hred ⟨w, strip_subset hw⟩
    exact ⟨q, congrArg Subtype.val hq⟩
  have hrks : Function.Surjective (r ∘ k) := fun z => by
    obtain ⟨q, hq⟩ := hcl z.2
    exact ⟨q, Subtype.ext hq⟩
  have hq : IsQuotientMap r := .of_comp hkc hrc ((hrc.comp hkc).isClosedMap.isQuotientMap (hrc.comp hkc) hrks)
  have hreq : ∀ w w' : closedStrip, r w = r w' ↔ ∃ n : ℤ, (w' : ℝ × ℝ) = ((f ^ n) (w : ℝ × ℝ).1, (f ^ n) (w : ℝ × ℝ).2) := fun w w' =>
    Subtype.ext_iff.trans (hiff w.2 w'.2)
  have hro : IsOpenMap r := by
    intro U hU
    rw [← hq.isOpen_preimage]
    let φ : ℤ → closedStrip → closedStrip := fun n w => ⟨_, hact n w w.2⟩
    have hφ : ∀ n, Continuous (φ n) := fun n => by
      refine Continuous.subtype_mk ?_ _
      have := GTilde.continuous (f ^ n)
      fun_prop
    have : r ⁻¹' (r '' U) = ⋃ n, φ n ⁻¹' U := by
      ext w
      simp only [mem_preimage, mem_image, mem_iUnion]
      constructor
      · rintro ⟨w', hw', h⟩
        obtain ⟨n, hn⟩ := (hreq w w').1 h.symm
        exact ⟨n, by rw [show φ n w = w' from Subtype.ext hn.symm]; exact hw'⟩
      · rintro ⟨n, hn⟩
        exact ⟨φ n w, hn, ((hreq w (φ n w)).2 ⟨n, rfl⟩).symm⟩
    rw [this]
    exact isOpen_iUnion fun n => hU.preimage (hφ n)
  refine ⟨isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun w₀ => ?_, fun z hz => ?_⟩
  · set a₀ := Dh.symm (w₀ : ℝ × ℝ).1 with ha₀
    have hpc : Continuous fun w : closedStrip => Dh.symm (w : ℝ × ℝ).1 := Dh.symm.continuous.comp (continuous_fst.comp continuous_subtype_val)
    have hUo : IsOpen {w : closedStrip | Dh.symm (w : ℝ × ℝ).1 ∈ Ioo (a₀ - 1 / 2) (a₀ + 1 / 2)} := isOpen_Ioo.preimage hpc
    refine ⟨_, hUo.mem_nhds (show a₀ ∈ Ioo (a₀ - 1 / 2) (a₀ + 1 / 2) by constructor <;> linarith), ?_⟩
    refine .of_continuous_injective_isOpenMap (hrc.comp continuous_subtype_val) ?_ (hro.restrict hUo)
    rintro ⟨w, h1⟩ ⟨w', h2⟩ h
    obtain ⟨n, hn⟩ := (hreq w w').1 h
    obtain ⟨a, ha⟩ := hsur (w : ℝ × ℝ).1
    simp only [mem_setOf_eq] at h1 h2
    rw [hn, ← ha] at h2
    simp only [hfn, hda] at h2
    rw [← ha, hda] at h1
    have h3 : (-1 : ℝ) < n := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : (n : ℝ) < 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
    have h5 : n = 0 := by
      have h3' : (-1 : ℤ) < n := by exact_mod_cast h3
      have h4' : n < (1 : ℤ) := by exact_mod_cast h4
      omega
    refine Subtype.ext (Subtype.ext ?_)
    simp only
    rw [hn, h5, zpow_zero]
    rfl
  · obtain ⟨q, hq⟩ := hcl hz
    exact ⟨k q, (k q).2, hq⟩

end Core

/-! ## 4. The normal form -/

section Main

variable {M : Type*} [TopologicalSpace M] {A B : SingularHSStructure M} {T Z Z' : Set M} {b : Bool} {E : ℝ → Z} {E' : ℝ → Z'} {D : ℝ → ℝ} {f : GTilde} {Ψ : ℝ × ℝ → M}

/-- **The normal form of a de Sitter annulus**: `T` a de Sitter region, `Z` its circle of photons of sign `b` and `Z'` the other one, with coverings `E`, `E'` that belong to one developing map `D`, `D (a + 1) = f (D a)`. The map `Ψ` is given on the plane; what
is said concerns the closed strip `{x − 1 ≤ y ≤ x}` only. That `T` is a de Sitter region, that `(E, D)` and `(E', D)` are pairs and that `D (a + 1) = f (D a)` are not fields: the theorems have them beside. -/
structure IsAnnulusForm (A : SingularHSStructure M) (T : Set M) {Z Z' : Set M} (b : Bool) (E : ℝ → Z) (E' : ℝ → Z') (D : ℝ → ℝ) (f : GTilde) (Ψ : ℝ × ℝ → M) : Prop where
  mapsTo : MapsTo Ψ strip T
  /-- `Ψ` is a local homeomorphism of the strip onto `T` … -/
  homeo : IsLocalHomeomorph (mapsTo.restrict Ψ strip T)
  surjOn : SurjOn Ψ strip T
  mapsTo_closed : MapsTo Ψ closedStrip (closure T)
  /-- … and of the closed strip onto `closure T` -/
  homeo_closed : IsLocalHomeomorph (mapsTo_closed.restrict Ψ closedStrip (closure T))
  surjOn_closed : SurjOn Ψ closedStrip (closure T)
  /-- the side `y = x` covers `Z`, by `E` -/
  side : ∀ a, Ψ (D a, D a) = E a
  /-- the side `y = x − 1` covers `Z'`, by `E'` -/
  side' : ∀ a, Ψ (D a, D a - 1) = E' a
  /-- the leaf through `Ψ (x, y)` that reads `x` has its ends at `E (D⁻¹ x)` and `E' (D⁻¹ x)` -/
  leaf : ∀ w ∈ strip, ∀ a, D a = w.1 → EndsAt A b (leafSign b) (Ψ w) (E a) ∧ EndsAt A (!b) (leafSign b) (Ψ w) (E' a)
  /-- the other leaf through `Ψ (x, y)` has its end of sign `b` at `E (D⁻¹ y)` -/
  leaf_neg : ∀ w ∈ strip, ∀ a, D a = w.2 → EndsAt A b (-leafSign b) (Ψ w) (E a)
  /-- on the first leaf `y` increases towards the end of sign `b` -/
  order : ∀ x y y', (x, y) ∈ strip → (x, y') ∈ strip →
    (y ≤ y' ↔ cond b (A.IsoFutLeafRel (leafSign b) (Ψ (x, y)) (Ψ (x, y'))) (A.IsoFutLeafRel (leafSign b) (Ψ (x, y')) (Ψ (x, y))))
  /-- two points of the closed strip have one image if and only if a power of `f` moves one to the other -/
  eq_iff : ∀ w ∈ closedStrip, ∀ w' ∈ closedStrip, Ψ w = Ψ w' ↔ ∃ n : ℤ, w' = ((f ^ n) w.1, (f ^ n) w.2)
  /-- near every point of the closed strip, in every chart at its image, `Ψ` is `G · pt` for one `G ∈ SO₀(1,2)` -/
  reads : ∀ w ∈ closedStrip, ∀ e ∈ A.atlas, Ψ w ∈ e.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝[closedStrip] w, e (Ψ w') = G • labelPt b w'

/-- Inside the strip the reading is near `w`, without restriction. -/
theorem IsAnnulusForm.reads_open (h : IsAnnulusForm A T b E E' D f Ψ) {w : ℝ × ℝ} (hw : w ∈ strip) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hwe : Ψ w ∈ e.source) :
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ w' in 𝓝 w, e (Ψ w') = G • labelPt b w' := by
  obtain ⟨G, hG⟩ := h.reads w (strip_subset hw) e he hwe
  rw [nhdsWithin_eq_nhds.2 (mem_of_superset (isOpen_strip.mem_nhds hw) strip_subset)] at hG
  exact ⟨G, hG⟩

/-- **The closed annulus is `T` and its two circles.** -/
theorem IsAnnulusForm.closure_eq (h : IsAnnulusForm A T b E E' D f Ψ) (hE : Function.Surjective E) (hE' : Function.Surjective E') (hsur : Function.Surjective D) :
    closure T = T ∪ Z ∪ Z' := by
  apply Subset.antisymm
  · intro z hz
    obtain ⟨⟨x, y⟩, hw, rfl⟩ := h.surjOn_closed hz
    obtain ⟨a, rfl⟩ := hsur x
    rcases hw.2.eq_or_lt with h1 | h1
    · obtain rfl : y = D a := h1
      rw [h.side]; exact Or.inl (Or.inr (E a).2)
    · rcases hw.1.eq_or_lt with h2 | h2
      · obtain rfl : D a - 1 = y := h2
        rw [h.side']; exact Or.inr (E' a).2
      · exact Or.inl (Or.inl (h.mapsTo ⟨h2, h1⟩))
  · rintro z ((hz | hz) | hz)
    · exact subset_closure hz
    · obtain ⟨a, ha⟩ := hE ⟨z, hz⟩
      have := h.mapsTo_closed (x := (D a, D a)) ⟨by simp only; linarith, le_rfl⟩
      rwa [h.side, ha] at this
    · obtain ⟨a, ha⟩ := hE' ⟨z, hz⟩
      have := h.mapsTo_closed (x := (D a, D a - 1)) ⟨le_rfl, by simp only; linarith⟩
      rwa [h.side', ha] at this

/-- **The core**, future form. -/
theorem form_core [T2Space M] (hEn : Ends B T E E') (hE : IsPeriodicCover E) (hR : ∀ η : ℝ, η ^ 2 = 1 → ReadsEnds B T E D η)
    (hDc : Continuous D) (hDo : IsOpenMap D) (hf : ∀ s, D (s + 1) = f (D s)) : ∃ Ψ, IsAnnulusForm B T true E E' D f Ψ := by
  have hsur : Function.Surjective D := hEn.between.surjective hE hR hDc hDo
  have hinj := injective_of_isOpenMap_real hDc hDo
  obtain ⟨c, β, hP⟩ := exists_param hEn.between hE hR hDc hDo hf
  have hEc := hE.isCoveringMap.continuous
  have hlab : ∀ w ∈ strip, ∃ p, labels D β p = w := fun w hw => by
    have : w ∈ range (labels D β) := by rw [hP.range_labels hsur]; exact hw
    exact this
  refine ⟨stripMap E E' D c β, mapsTo_strip hP hDc hDo hsur, homeo_strip hP hDc hDo hsur, fun z hz => ?_, mapsTo_closedStrip hP hEn hDc hDo hsur hEc,
    (homeo_closedStrip hP hEn hDc hDo hsur hE hf).1, (homeo_closedStrip hP hEn hDc hDo hsur hE hf).2, stripMap_diag hDc hDo, stripMap_diag' hDc hDo,
    fun w hw a ha => ?_, fun w hw a ha => ?_, fun x y y' h1 h2 => ?_, fun w hw w' hw' => stripMap_eq_iff hP hEn hDc hDo hsur hE hf hw hw',
    fun w hw e he hwe => reads_closedStrip hP hEn hDc hDo hsur hEc hw he hwe⟩
  · obtain ⟨p, hp⟩ := hP.surj ⟨z, hz⟩
    exact ⟨_, labels_mem hP p, by rw [stripMap_labels hP hDc hDo, hp]⟩
  · obtain ⟨p, rfl⟩ := hlab w hw
    obtain rfl := hinj ha
    rw [stripMap_labels hP hDc hDo]
    have h1 := (hP.leaf p.1).fixed p.2
    exact ⟨h1, hEn.past _ (c p).2 _ h1⟩
  · obtain ⟨p, rfl⟩ := hlab w hw
    obtain rfl := hinj ha
    rw [stripMap_labels hP hDc hDo]
    exact (hP.leaf p.1).moving p.2
  · obtain ⟨⟨a, s⟩, h3⟩ := hlab _ h1
    obtain ⟨⟨a', s'⟩, h4⟩ := hlab _ h2
    obtain rfl : a = a' := hinj ((congrArg Prod.fst h3).trans (congrArg Prod.fst h4).symm)
    rw [← h3, ← h4, stripMap_labels hP hDc hDo, stripMap_labels hP hDc hDo]
    obtain rfl : D (β (a, s)) = y := congrArg Prod.snd h3
    obtain rfl : D (β (a, s')) = y' := congrArg Prod.snd h4
    exact ((hP.mono a).le_iff_le).trans ((hP.leaf a).rel s s').symm

theorem signed_neg (A : SingularHSStructure M) (b : Bool) : (signed A b).neg = signed A (!b) := by
  cases b
  · exact neg_neg_eq A
  · rfl

/-- **From `signed A b` to `A`.** -/
theorem IsAnnulusForm.of_signed (h : IsAnnulusForm (signed A b) T true E E' D f Ψ) : IsAnnulusForm A T b E E' D f Ψ := by
  cases b
  · have k1 : ∀ p z, EndsAt A false (-1) p z ↔ FutureEnd A.neg 1 p z := fun p z => by
      have := endsAt_iff_signed (A := A) (b := false) neg_one_sq p z
      rwa [show cond false (-1 : ℝ) (- -1) = 1 from neg_neg 1] at this
    have k2 : ∀ p z, EndsAt A false (- -1) p z ↔ FutureEnd A.neg (-1) p z := fun p z => by
      have := endsAt_iff_signed (A := A) (b := false) (η := - -1) (by norm_num) p z
      rwa [show cond false (- -1 : ℝ) (-(- -1)) = -1 from by norm_num] at this
    have k3 : ∀ p z, EndsAt A true (-1) p z ↔ PastEnd A.neg 1 p z := fun p z => by
      rw [EndsProjective.pastEnd_iff_neg (one_pow 2), neg_neg_eq]; rfl
    refine ⟨h.mapsTo, h.homeo, h.surjOn, h.mapsTo_closed, h.homeo_closed, h.surjOn_closed, h.side, h.side',
      fun w hw a ha => ⟨(k1 _ _).2 (h.leaf w hw a ha).1, (k3 _ _).2 (h.leaf w hw a ha).2⟩, fun w hw a ha => (k2 _ _).2 (h.leaf_neg w hw a ha),
      fun x y y' h1 h2 => (h.order x y y' h1 h2).trans ?_, h.eq_iff, fun w hw e he hwe => ?_⟩
    · have := isoFutLeafRel_antipodal_iff (A := A) (x := Ψ (x, y')) (y := Ψ (x, y)) neg_one_sq
      rwa [neg_neg] at this
    · obtain ⟨G, hG⟩ := h.reads w hw (negChart e) ⟨e, he, rfl⟩ (by rwa [negChart_source])
      refine ⟨G, hG.mono fun w' h1 => ?_⟩
      rw [negChart_apply] at h1
      show e (Ψ w') = G • -(futPt w')
      rw [hs_smul_neg, ← neg_eq_iff_eq_neg]; exact h1
  · exact h

/-- **The two circles of `T`**: the data of `Ends`, and the pair of `Z'` with the same `D`. -/
theorem exists_ends (h : Hyps A T Z b) (h' : Hyps A T Z' (!b)) (hP : IsSidePair A T Z b E D) :
    ∃ E' : ℝ → Z', Ends (signed A b) T E E' ∧ IsSidePair A T Z' (!b) E' D := by
  have hA := h.surface
  haveI := hA.1.t2Space
  have hTs : T ∩ A.sing = ∅ := by
    cases b
    · exact EndsProjective.sing_eq_empty h h'
    · exact EndsProjective.sing_eq_empty h' h
  have sp : Side (signed A b) T Z := h.side
  have sm : Side (signed A b).neg T Z' := by rw [signed_neg]; exact h'.side
  have hTd : T ⊆ (signed A b).regDeSitter := by
    cases b
    · show T ⊆ A.neg.regDeSitter
      rw [SingularHSStructure.regDeSitter_neg]; exact region_subset h.region hTs
    · exact region_subset h.region hTs
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hds : T \ (signed A b).neg.sing = T := sdiff_eq_left.2 (Set.disjoint_left.2 fun p hp => ((SingularHSStructure.mem_regDeSitter_iff _).1
    (show p ∈ (signed A b).neg.regDeSitter by rw [SingularHSStructure.regDeSitter_neg]; exact hTd hp)).1)
  have hB : Between (signed A b) T Z := ⟨sp, hTd, fun ε hε p hp w hw => sm.sat (-ε) (neg_sq_eq_one hε) p hp w ((isoFutLeafRel_antipodal_iff hε).2 hw), fun ε hε p hp => by
    have hprod := sm.prod (-ε) (neg_sq_eq_one hε)
    rw [hds] at hprod
    obtain ⟨Φ, a1, -⟩ := hprod
    exact ⟨_, (EndsProjective.pastEnd_iff_neg hε).2 (a1 ⟨p, hp⟩), sm.photon (Φ ⟨p, hp⟩).1.2, sm.dev _ (Φ ⟨p, hp⟩).1.2⟩⟩
  obtain ⟨g, hg⟩ := EndsProjective.exists_endMap sm sp h1
  have hgE : (g ∘ (g.symm ∘ E)) = E := by rw [← Function.comp_assoc, g.self_comp_symm, Function.id_comp]
  have hph : ∀ {Z : Set M} {b : Bool}, Hyps A T Z b → Z ⊆ A.photonPart := fun hZ => by
    obtain ⟨x, hx, he⟩ := RegionGraph.component_of_mem_nonisolatedComponents hZ.component
    exact he ▸ connectedComponentIn_subset _ _
  refine ⟨g.symm ∘ E, ⟨hB, sm, fun p hp a ha => (hg p hp _).2 ?_, g.symm.continuous.comp hP.cover.isCoveringMap.continuous, fun a a' => ?_, fun z hz hd => ?_, ?_⟩, ?_⟩
  · rwa [show g ((g.symm ∘ E) a) = E a from congrFun hgE a]
  · rw [Function.comp_apply, Function.comp_apply, g.symm.injective.eq_iff]
    exact ⟨hP.cover.fiber a a', fun ⟨n, hn⟩ => by rw [hn, hP.cover.add_int]⟩
  · refine hph h' hz (Or.inr (Or.inl ?_))
    cases b
    · rwa [← SingularHSStructure.regDeSitter_neg]
    · exact hd
  · exact Set.disjoint_left.2 fun x hx hx' => by
      have := PhotonSides.bdPart_sign_unique (hph h hx) (h.photon.2 hx) (h'.photon.2 hx')
      cases b <;> cases this
  · refine (isSidePair_iff_one h' neg_one_sq).2 ⟨EndsProjective.isPeriodicCover_homeomorph_comp g.symm hP.cover, hP.cont, ?_⟩
    rw [← signed_neg]
    refine (EndsProjective.readsEnds_neg_iff h1 hg).2 ?_
    rw [hgE]; exact hP.reads 1 h1

/-- **The normal form, for a region with two circles**: `Z` of sign `b`, `Z'` of the other sign, `(E, D)` a pair of `Z`, `f` its holonomy. -/
theorem exists_form (h : Hyps A T Z b) (h' : Hyps A T Z' (!b)) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) :
    ∃ (E' : ℝ → Z') (Ψ : ℝ × ℝ → M), IsSidePair A T Z' (!b) E' D ∧ IsAnnulusForm A T b E E' D f Ψ := by
  haveI := h.surface.1.t2Space
  obtain ⟨E', hEn, hP'⟩ := exists_ends h h' hP
  obtain ⟨Ψ, hΨ⟩ := form_core hEn hP.cover hP.reads hP.cont (hP.isLocalHomeomorph h).isOpenMap hf
  exact ⟨E', Ψ, hP', hΨ.of_signed⟩

/-- **There is a second circle**, if `T` has no singular point and `frontier T` no isolated photon. -/
theorem exists_other_circle (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) : ∃ Z', Hyps A T Z' (!b) := by
  haveI := h.compact
  have hA := h.surface
  obtain ⟨p, hp⟩ : T.Nonempty := by
    obtain ⟨x, hx, rfl⟩ := h.region
    exact ⟨x, mem_connectedComponentIn hx⟩
  have hno : ∀ {b' z}, LeafEndsNoTachyon.IsEnd A T b' z → z ∈ frontier T ∧ z ∈ PhotonSides.bdPart A b' := by
    rintro b' z (⟨hz, L, _, C, hC, -⟩ | hz)
    · exact absurd (hTs ▸ (⟨hz, hC.mem_sing⟩ : z ∈ T ∩ A.sing) : z ∈ (∅ : Set M)) (notMem_empty z)
    · exact hz
  obtain ⟨z, hzf, hzb⟩ : ∃ z ∈ frontier T, z ∈ PhotonSides.bdPart A (!b) := by
    obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := LeafEndsNoTachyon.leaf_ends hA (one_pow 2) h.region h.no_ccc h.btz hp (region_subset h.region hTs hp)
    cases b
    · exact ⟨z, hno hz⟩
    · exact ⟨z', hno hz'⟩
  have hzP : z ∈ A.photonPart := by
    rcases hzb with hz | hz
    · exact AnnulusFullTurn.mem_photonPart_of_regPiece hz
    · exact (SingularHSStructure.mem_photonPart_iff_of_mem_sing (A.singPiece_subset_sing _ hz)).2 fun L _ C hC => by
        obtain ⟨L', _, C', hC', hp'⟩ := hz
        have h2 : C.pt ∈ HS.piece 2 (bdPiece (!b)) := HS.mem_piece_iff_region.2 ((hC'.region_eq_all hC).trans (HS.region_eq_of_mem hp'))
        cases b
        · exact Or.inl h2
        · exact Or.inr h2
  have hmem : z ∈ A.photonPart \ isolatedPts A.photonPart := ⟨hzP, fun h' => hiso z hzf h'.2⟩
  have hc : connectedComponentIn (A.photonPart \ isolatedPts A.photonPart) z ∈ nonisolatedComponents A.photonPart := ⟨z, hmem, rfl⟩
  exact ⟨_, h.compact, hA, h.degrees, h.region, h.no_ccc, h.btz, hc, ⟨z, ⟨mem_connectedComponentIn hmem, frontier_subset_closure hzf⟩, hzb⟩,
    CompactOneManifold.nonisolatedComponents_circle hA h.degrees _ hc⟩

/-- **The conclusion**: for every de Sitter-side pair `(E, D)` of `T`, `Z`, `b`, `D` is a homeomorphism of `ℝ`, there is exactly one `f ∈ G̃` with `D (a + 1) = f (D a)`, and `T` with its two circles has the normal form; and pairs exist. -/
def HasNormalForm (A : SingularHSStructure M) (T Z : Set M) (b : Bool) : Prop :=
  (∃ E D, IsSidePair A T Z b E D) ∧ ∀ (E : ℝ → Z) (D : ℝ → ℝ), IsSidePair A T Z b E D → IsHomeomorph D ∧ (∃! f : GTilde, ∀ a, D (a + 1) = f (D a)) ∧
    ∀ f : GTilde, (∀ a, D (a + 1) = f (D a)) → ∃ (Z' : Set M) (E' : ℝ → Z') (Ψ : ℝ × ℝ → M), Hyps A T Z' (!b) ∧ closure T = T ∪ Z ∪ Z' ∧ IsSidePair A T Z' (!b) E' D ∧
      IsAnnulusForm A T b E E' D f Ψ

theorem hasNormalForm_of_hyps (h : Hyps A T Z b) (hTs : T ∩ A.sing = ∅) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) : HasNormalForm A T Z b := by
  refine ⟨exists_isSidePair h, fun E D hP => ?_⟩
  have hDo := (hP.isLocalHomeomorph h).isOpenMap
  have hsur := hP.surjective h hTs hiso
  obtain ⟨H, hH⟩ := SideLocal.Hyps.of_deSitterSide h
  refine ⟨⟨hP.cont, hDo, injective_of_isOpenMap_real hP.cont hDo, hsur⟩, hH.existsUnique_holonomy hP, fun f hf => ?_⟩
  obtain ⟨Z', h'⟩ := exists_other_circle h hTs hiso
  obtain ⟨E', Ψ, hP', hΨ⟩ := exists_form h h' hP hf
  exact ⟨Z', E', Ψ, h', hΨ.closure_eq hP.cover.surjective hP'.cover.surjective hsur, hP', hΨ⟩

/-- **The theorem** (T-bbs-ds-annulus-normal-form). `Σ` a compact singular HS-surface, no photon of degree `≥ 4`; `T` a de Sitter region without singular point that contains no closed causal curve, with no isolated photon in its frontier; `Z` a component of the
non-isolated photons, homeomorphic to the circle, with a point of sign `b` in `closure T`. Then `T` with its two circles is the strip modulo the holonomy. The photons of the circles may be singular. -/
theorem annulus_normal_form [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions) (hTs : T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hiso : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hadj : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) (hcirc : IsCircle Z) : HasNormalForm A T Z b :=
  hasNormalForm_of_hyps (hyps_of hA hhd hT hTs hc hZ hadj hcirc) hTs hiso

/-- The holonomy has no fixed point; it moves every point up if `D` increases, down if `D` decreases. -/
theorem holonomy_sign (hD : Function.Surjective D) (hf : ∀ a, D (a + 1) = f (D a)) : (StrictMono D → ∀ x, x < f x) ∧ (StrictAnti D → ∀ x, f x < x) := by
  constructor <;> intro hm x <;> obtain ⟨a, rfl⟩ := hD x <;> rw [← hf] <;> exact hm (lt_add_one a)

/-- If `closure T` has no singular point there is no isolated photon in `frontier T`. -/
theorem nonisolated_of_closure (hTs : closure T ∩ A.sing = ∅) : ∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z := fun z hz hi =>
  (A.hasRealLineChart_photonPart (fun hs => (hTs ▸ (⟨frontier_subset_closure hz, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set M))) hi.mem).nonisolated hi

end Main

/-! ## 5. Instances -/

section Instances

/-- **Instance `HS²`**, both signs: all the hypotheses, and a pair whose holonomy is `δ`, `D = id`, `E a = ± bdAngle a`. -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let T := HS.piece 2 .deSitter
    let Z := HS.piece 2 (bdPiece b)
    Hyps A T Z b ∧ T ∩ A.sing = ∅ ∧ (∀ z ∈ frontier T, ¬ IsIsolatedPt A.photonPart z) ∧ HasNormalForm A T Z b ∧
      ∃ E : ℝ → Z, (∀ a, (E a : HS 2) = labelPt b (a, a)) ∧ IsSidePair A T Z b E id ∧ ∀ a, id (a + 1) = GTilde.delta (id a) := by
  intro A T Z
  have h : Hyps A T Z b := (DeSitterSide.instance_hs2 b).1
  have hs : A.sing = ∅ := rfl
  have hTs : T ∩ A.sing = ∅ := by rw [hs, inter_empty]
  have hiso := nonisolated_of_closure (A := A) (T := T) (by rw [hs, inter_empty])
  have hE₀ : IsPeriodicCover bdAngle := isPeriodicCover_of_homeomorph rp1ToBdPlus.symm
  have key : ∀ E : ℝ → Z, IsPeriodicCover E → (∀ a, (E a : HS 2) = labelPt b (a, a)) → IsSidePair A T Z b E id := fun E hE hv => by
    refine (isSidePair_iff_one h (one_pow 2)).2 ⟨hE, continuous_id, ?_⟩
    refine (readsEnds_iff_bdDev h (fun z _ => notMem_empty z) hE.isCoveringMap.continuous (one_pow 2)).2 fun e he a _ => ⟨1, Eventually.of_forall fun a' => ?_⟩
    show e (E a') = (1 : Causal.Flat.lorentz 2) • (bdAngle a' : HS 2)
    rw [hv, (labelPt_sides b a').1, one_smul]
    cases b
    · obtain ⟨e', he', rfl⟩ := he
      obtain rfl : e' = OpenPartialHomeomorph.refl (HS 2) := he'
      exact neg_neg _
    · obtain rfl : e = OpenPartialHomeomorph.refl (HS 2) := he
      rfl
  refine ⟨h, hTs, hiso, hasNormalForm_of_hyps h hTs hiso, ?_⟩
  have hδ : ∀ a : ℝ, id (a + 1) = GTilde.delta (id a) := fun a => by
    have := GTilde.delta_zpow_apply 1 a
    rw [zpow_one] at this
    simpa using this.symm
  cases b
  · let φ : HS.piece 2 .bdPlus ≃ₜ HS.piece 2 .bdMinus := (Homeomorph.neg (HS 2)).subtype fun σ => HS.neg_mem_bdMinus_iff.symm
    have h1 : ∀ a, ((φ ∘ bdAngle) a : HS 2) = labelPt false (a, a) := fun a => (labelPt_sides false a).1.symm
    exact ⟨φ ∘ bdAngle, h1, key _ (EndsProjective.isPeriodicCover_homeomorph_comp φ hE₀) h1, hδ⟩
  · have h1 : ∀ a, (bdAngle a : HS 2) = labelPt true (a, a) := fun a => (labelPt_sides true a).1.symm
    exact ⟨bdAngle, h1, key _ hE₀ h1, hδ⟩

/-- **Instance, the suspension of an elliptic circle of cone angle `θ`**, every `θ > 0`, both signs: all the hypotheses, `closure T` has no singular point, and the normal form. -/
theorem instance_elliptic {θ : ℝ} (hθ : 0 < θ) (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.coneAngle = θ ∧
      Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      ∃ T Z : Set (BiSusp L), Hyps Δ.suspStructure T Z b ∧ closure T ∩ Δ.suspStructure.sing = ∅ ∧
        (∀ z ∈ frontier T, ¬ IsIsolatedPt Δ.suspStructure.photonPart z) ∧ HasNormalForm Δ.suspStructure T Z b := by
  obtain ⟨L, _, C, Δ, h1, -, h2, -, -, -, ⟨hA, hc, hs, hr, he⟩, -⟩ := EndsProjective.instance_elliptic hθ
  refine ⟨L, inferInstance, C, Δ, h2, h1, ?_⟩
  set A := Δ.suspStructure
  have hh : ∀ x ∈ A.sing, ∃ b, x ∈ A.hypPart b := fun x hx => (he x hx).imp fun b h => Or.inr h
  have hnd : ∀ x ∈ A.sing, x ∉ A.dsPart := fun x hx hd => by
    obtain ⟨b, hb⟩ := hh x hx
    exact Set.disjoint_left.1 (A.disjoint_hypPart_dsPart b) hb hd
  obtain ⟨T, Hm, Hp, Cm, Cp, hP, k1, k2, -, -⟩ := EndsProjective.projectiveEnds_of_regular (Thierry.surface_of_sphere hA hc hs) hr hnd
  have hTs : closure T ∩ A.sing = ∅ := LeafEndsRegular.closure_inter_sing_of_hyp (fun x hx => by
    obtain ⟨b, hb⟩ := he x hx
    cases b
    · exact Or.inr (Or.inr hb)
    · exact Or.inl (Or.inr hb)) k1.region
  have hTs' : T ∩ A.sing = ∅ := subset_empty_iff.1 (hTs ▸ inter_subset_inter_left _ subset_closure)
  have hiso := nonisolated_of_closure hTs
  cases b
  · exact ⟨T, Cm, k1, hTs, hiso, hasNormalForm_of_hyps k1 hTs' hiso⟩
  · exact ⟨T, Cp, k2, hTs, hiso, hasNormalForm_of_hyps k2 hTs' hiso⟩

/-- **Instance with a light-like singular point on `Z`** and another singular point in `frontier T`, both signs: the suspensions of `GX.DeSitterSideFullTurn.instance_lightlike`, where leaves of `T` end at the second point on the side `!b`, so that it is on the other circle. -/
theorem instance_lightlike (b : Bool) (t : LinkType) (ht : (∃ c, t = .lightlike b c 2) ∨ t = .trivialHolonomy 2) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType t ∧
      ∃ T Z : Set (BiSusp L), Hyps Δ.suspStructure T Z b ∧ T ∩ Δ.suspStructure.sing = ∅ ∧
        (∀ z ∈ frontier T, ¬ IsIsolatedPt Δ.suspStructure.photonPart z) ∧
        @BiSusp.north L C.nonempty ∈ Z ∩ Δ.suspStructure.sing ∧ @BiSusp.south L C.nonempty ∈ frontier T ∩ Δ.suspStructure.sing ∧
        HasNormalForm Δ.suspStructure T Z b := by
  obtain ⟨L, _, C, Δ, hC, -, T, Z, hcpt, hA, hhd, hT, hTs, hc, hiso, hZ, hadj, hcirc, hN, ⟨hS, -⟩, -⟩ := DeSitterSideFullTurn.instance_lightlike b t ht
  have h := hyps_of hA hhd hT hTs hc hZ hadj hcirc
  exact ⟨L, inferInstance, C, Δ, hC, T, Z, h, hTs, hiso, hN, hS, hasNormalForm_of_hyps h hTs hiso⟩

end Instances

end GX.AnnulusNormalForm
