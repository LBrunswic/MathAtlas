import GX.BBS.HSCycleReturn
import GX.BBS.HSExtLeafProduct

/-!
# Positivity of record excludes the closed leaves continued through tachyons

Research target `T-bbs-tachyon-cycle-positive` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 2, N66 § 4), a step towards
`bbscor:Lclosed` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> We recall that $\Sigma$ is assumed to be positive, \textit{i.e.} that
> all non-time-like singularities of non-vanishing degree have degree $2$ and are positive. This last feature will
> be essential in our study (cf. Remark~\ref{rk:pospos}). (l.2022–2024)
>
> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> There is a natural identification between $L_{1}$ and $L'_{1}$, and since all light-like singularities and tachyons in
> $T \cup C$ are positive, \textit{the deviation of $f$ with respect to $f'$ is in the past direction,} (l.2142–2143)

`GX.LeafEndsGeneral.leaf_ends` and `GX.ExtLeafProduct.extRegionOver` assume that a de Sitter region contains no closed leaf continued through its
space-like points of degree `2`. Here this is proved for the regions without closed causal curve whose points of this kind are positive in the convention
of record and have non-trivial holonomy.

## Main declarations

`A` is a singular HS-structure on `M`, `ε = ±1`, `S₂ = sTwo A` the points with a link at a point of `dS²`, of degree `2`; `p ⇝ q` is `ExtRel A ε p q`, the
oriented `ε`-leaves continued through `S₂` (`GX.BBS.HSLeafExtended`); `HasClosedExtLeafIn A ε T`: there are a regular `z ∈ T` and `x ∈ S₂` with `z ⇝ x ⇝ z`.
« Positive of record » is `IsPositiveGlueAt`, « positive in the literal convention » `IsPositiveAt`; `HasHolonomyAt A x`: `x` has a link of type other than
`.trivialHolonomy 2`. In the first three items `M` is Hausdorff.

* **The statement of the roadmap** `noClosedExtLeafIn`: `M` locally connected, `T ∈ A.dsRegions` contains no closed causal curve, every `x ∈ T ∩ S₂` is positive of record and has
  a link of non-trivial holonomy. Then `¬ HasClosedExtLeafIn A ε T`, for `ε = ±1`.
* **One leaf** `trivialHolonomy_of_region`, stronger: `M` locally connected, `T ∈ A.dsRegions` contains no closed causal curve, `z ∈ T` is regular, and every `x ∈ S₂` with
  `z ⇝ x ⇝ z` *and non-trivial holonomy* is positive of record. Then no `x ∈ S₂` with `z ⇝ x ⇝ z` has non-trivial holonomy. So one point of non-trivial holonomy on
  the leaf is enough to exclude it. `trivialHolonomy_of_cycle`: the same with no region and `M` not assumed locally connected, for a regular `z` with a neighbourhood from no point of which a closed causal curve starts.
* **The other sign** `exists_nonpositive_of_cycle`, the contrapositive: `M` locally connected, `T ∈ A.dsRegions` contains no closed causal curve, `z ∈ T` regular, `z ⇝ x ⇝ z`
  with `x ∈ S₂` of non-trivial holonomy. Then some `x′ ∈ T ∩ S₂` with `z ⇝ x′ ⇝ z` has non-trivial holonomy, is not positive of record, and is positive in the literal convention (SCOPE (c)).
* **On a singular HS-surface**, which is Hausdorff and locally connected. `noClosedExtLeafIn_surface`: the first item. If moreover the surface is
  compact and every point of `T ∩ 𝒮` is BTZ-like or in `S₂`: `leaf_ends_of_positive`, the conclusion of `GX.LeafEndsGeneral.leaf_ends`, for `p ∈ T` regular or in `S₂`; and, if no photon has degree `≥ 4`
  and `Z` is a component of the non-isolated photons with a point of sign `b` in `closure T`, `hypotheses_of_positive`, `extRegionOver_of_positive`: `GX.ExtLeafProduct.Hypotheses A T Z b`,
  and `ExtRegionOver A T Z b ε`. `hyps_of_positive`: for a compact singular HS-surface without closed causal curve, every point of `𝒮` in `dS²(Σ)` BTZ-like or in `S₂`,
  every point of `S₂` positive of record and of non-trivial holonomy, `GX.LeafEndsGeneral.Hyps A`; so `GX.ThierryAssembly.DSEnds A`, by `Hyps.conclusion`.
* **Instances.** `dsDouble_instance`: the double of every de Sitter triangle with time-like sides (`GX.DSTriangle`; `GX.dsKite` is one), all the hypotheses of `noClosedExtLeafIn_surface`,
  `leaf_ends_of_positive` and `hyps_of_positive` at once, `S₂ ≠ ∅`, both `ε`. `susp_instance`: a suspension with both apices in `T ∩ S₂`, all the hypotheses of `extRegionOver_of_positive` at once, for
  each `b`. `parabolic_instance`: the hypothesis on the holonomy cannot be dropped (SCOPE (b)).
* **Tools.** `label_parabola`, `label_map`: the `ε`-labels along a `(−ε)`-line of `dS²`. `factor_of_later`: let `G ∈ SO₀(1,2)` multiply the null vector of the `ε`-leaf of `σ` by `m > 0`; if `G` moves no label of
  the `(−ε)`-line through `σ` to the past near `σ`, then `m ≥ 1` when this holds on the past side, where the moved label stays on this side, and `m ≤ 1` when it holds on the future side. `exists_flowBox_chart`: a flow box in one chart, with labels and sides.
  `one_lt_prod`: the product of the factors of `GX.CycleReturn.PassFactor`.

## Proof

Let `z ⇝ x ⇝ z`, and suppose that `x` has non-trivial holonomy. Take `y` a little after `z` on its `ε`-leaf, in one chart `e`; then `y ⇝ x` (`Chain.mem_or_after`; here `M` Hausdorff is used), and there is a chain from `y` to `z` through `x`. By
`GX.CycleReturn.exists_transport` the leaves beside that of `y`, on its past side and on its future side, come near `z`, and their labels are moved by two elements `G₋`, `G₊`, which multiply the
null vector of the leaf by `m`, `p`, with `p / m` the product of the factors of the points met: `m < p`, as all those with non-trivial holonomy are positive of record.
Start on the `(−ε)`-arc through `y`, at `u(t)`; the leaf comes back to `q′` near `z`, hence before the arc, and goes forward to it at `u(t′)`. If `t′ < t`, a closed causal
curve starts at `q′`: `q′`, `u(t′)`, `u(t)`, `q′`. So `t ≤ t′` near `0` on both sides, and `m ≥ 1 ≥ p` (`factor_of_later`): along the arc the products of the labels with the null vector of the
leaf are `−t² · (positive)`. This contradicts `m < p`. In a region `T`, which is open since `M` is locally connected, a closed causal curve that starts in `T` stays in `T`.

## Hypothesis checklist

| roadmap (T-bbs-tachyon-cycle-positive) / l.2022–2044 | here |
|---|---|
| `A : SingularHSStructure M`, `ε = ±1` | ✓ |
| `M` Hausdorff | ✓ carried in `noClosedExtLeafIn`; used once, for `y ⇝ x`; a theorem for a singular HS-surface (`noClosedExtLeafIn_surface`) |
| `M` locally connected | ✓ carried in `noClosedExtLeafIn`; used for `T` open and for `⇝` to stay in `T`; not in `trivialHolonomy_of_cycle`; a theorem for a singular HS-surface |
| `T ∈ A.dsRegions` with no closed causal curve contained in `T` (l.2044) | ✓ carried; ⚠ weakened in `trivialHolonomy_of_cycle` to a neighbourhood of `z` |
| every `x ∈ T ∩ S₂` positive of record (l.2022–2024) | ✓ carried; ⚠ weakened in `trivialHolonomy_of_region`: only the points of the leaf with non-trivial holonomy |
| every `x ∈ T ∩ S₂` with a link of non-trivial holonomy | ✓ carried; ⚠ weakened in `trivialHolonomy_of_region`: one point of the leaf; the points of trivial holonomy are not in the paper's list (l.855–922), see SCOPE (b) |
| compact, connected, causal (l.1862, l.2027) | ⚠ weakened: not used in the theorem; compactness is in the corollaries on the ends and on the product |
| the instance, the double of every de Sitter triangle with time-like sides | ✓ `dsDouble_instance` |

## SCOPE (disclosed)

* **(a) Not `bbscor:Lclosed`.** `leaf_ends_of_positive` supposes that every singular point of `T` is BTZ-like or in `S₂`. On a singular HS-surface this holds if `T` contains no closed causal curve and no point of `T ∩ 𝒮` has degree `≥ 4` (`GX.MisnerNear.sing_of_region`); for a causal surface see `GX.MisnerNear.limitSets_of_isCausal`. The theorem also supposes that no point of `T ∩ S₂` has
  trivial holonomy (b), and positivity in the convention of record (c). The rest is as in `GX.BBS.HSLeafEndsGeneral`, SCOPE (d)–(f).
* **(b) Trivial holonomy.** `S₂` contains the regular points declared singular, of type `.trivialHolonomy 2`, which are not in the paper's list (l.855–922). If all the points of `S₂` on a closed continued leaf are such, nothing is
  proved here. `parabolic_instance`: `GX.LeafExtended.Parabolic.surf` is positive of record, has no closed causal curve, and has a region with a closed extended `1`-leaf; its one point of `S₂` has trivial holonomy. It is not
  compact, so it does not show that the hypothesis is needed on a compact surface; and before its point is declared singular the leaf is a closed causal curve
  (`GX.LeafExtended.Parabolic.exists_ccc_range_eq_closedLeaf`).
* **(c) Signs (OQ-179).** Which convention is meant by l.906–915 is not decided here. The theorem is about positivity of record. The proof does not give the same for the points positive in the literal convention: then `p < m`,
  which agrees with `p ≤ 1 ≤ m`. So « all of one sign » is not enough for this proof. What is proved of the other sign is `exists_nonpositive_of_cycle`; no surface that satisfies its hypotheses is given here, and whether there is one is not
  decided (`T-bbs-lclosed-tachyon-cycle` of the roadmap; N64 § 2 describes a candidate, by hand).
* **(d) Closed causal curves** are those of `GX.SingularHSStructure.IsClosedCausalCurve`: they lie in the regular de Sitter part (OQ-139 (a), as taken by DEC-231). Whether « CCC » at l.2044 includes the leaves closed through a space-like
  singularity is not decided here.
* **(e) Extended leaves.** `⇝` is a definition of the library after l.2027–2028, and the conclusion is about `HasClosedExtLeafIn`, closed leaves through a point of `S₂`. A closed leaf of the regular part is a closed causal curve,
  and is excluded by hypothesis.
* **(f) l.2142–2145** compare the return maps of `T` and of a regularised region; here there is no regularisation, and the two sides of one leaf are compared. That `m < p` is a deviation to the past is argued in
  `GX.BBS.HSTachyonPassage`, SCOPE (a), not stated in Lean.
* **(g) The instances.** `dsDouble_instance` has no photon; `susp_instance` has no BTZ-like point. For these surfaces that there is no closed extended leaf was known, by a time function and by the ends of the leaves
  (`GX.LeafEndsGeneral.hyps_dsDouble`, `hyps_susp`); here it follows from the signs. `exists_flowBox_chart` is `GX.LeafExtended.exists_flowBox'` with the labels and the sides read in a chart, which that statement does not give; its
  construction is the same.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSCycleReturn` and `GX.BBS.HSExtLeafProduct`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.SingularHSStructure GX.ApexFlowBox
  GX.LeafExtended GX.TachyonPassage GX.CycleReturn

namespace GX

namespace TachyonCycle

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2
/-- The Lorentzian product. -/
local notation "B" => Causal.Flat.minkB

/-! ## 1. The labels along a `(−ε)`-line of `dS²` -/

section Labels

/-- **The `ε`-labels along the `(−ε)`-line through `σ ∈ dS²`**, `ε² = 1`: `n(t)` the null vector of the `ε`-leaf of the point of parameter `t`, `N = n(0)`, `F` the null
vector of the line. `B(n(t), F) < 0`, `B(n(t), σ) = −t B(n(t), F)`, `2 Q(σ) B(n(t), N) = −t² B(n(t), F) B(N, F)`. -/
theorem label_parabola {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (t : ℝ) :
    B (isoDir ε (isoCurve (-ε) σ t : 𝕄)) (isoDir (-ε) (σ : 𝕄)) < 0 ∧
    B (isoDir ε (isoCurve (-ε) σ t : 𝕄)) (σ : 𝕄) =
      -(t * B (isoDir ε (isoCurve (-ε) σ t : 𝕄)) (isoDir (-ε) (σ : 𝕄))) ∧
    2 * Causal.Flat.minkQ (σ : 𝕄) * B (isoDir ε (isoCurve (-ε) σ t : 𝕄)) (isoDir ε (σ : 𝕄)) =
      -(t ^ 2 * B (isoDir ε (isoCurve (-ε) σ t : 𝕄)) (isoDir (-ε) (σ : 𝕄)) *
        B (isoDir ε (σ : 𝕄)) (isoDir (-ε) (σ : 𝕄))) := by
  have hε' := neg_sq_eq_one hε
  have hτ := isoCurve_mem_deSitter hε' hσ t
  have hF : isoDir (-ε) (isoCurve (-ε) σ t : 𝕄) = isoDir (-ε) (σ : 𝕄) := by
    rw [← coe_isoField_dS hε' hτ, ← coe_isoField_dS hε' hσ,
      (mem_isoLeaf_iff hε' hσ hτ).1 (isoCurve_mem_isoLeaf _ _ t)]
  have h1 := minkB_isoDir_neg hε hτ
  rw [hF] at h1
  have hn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hτ)
  obtain ⟨k, hk, hc⟩ := coe_isoCurve hε' hσ t
  set n := isoDir ε (isoCurve (-ε) σ t : 𝕄) with hnd
  have h2 : B n (σ : 𝕄) = -(t * B n (isoDir (-ε) (σ : 𝕄))) := by
    have h3 := hn.2.2.2
    rw [Causal.Flat.minkB_comm, hc, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_add_right,
      Causal.Flat.minkB_smul_right] at h3
    have := (mul_eq_zero.1 h3).resolve_left hk.ne'
    linarith
  refine ⟨h1, h2, ?_⟩
  have hfr := minkQ_frame hε hσ n
  rw [hn.2.1, h2] at hfr
  refine mul_right_cancel₀ h1.ne ?_
  linear_combination -hfr

/-- **An element that sends the `ε`-label of parameter `t` to that of parameter `t′`** on the `(−ε)`-line through `σ ∈ dS²`, `ε² = 1`, and multiplies the null vector of
the `ε`-leaf of `σ` by `m`: `t² B(n(t), F) = m t′² B(G n(t), F)`, `n(t)` the null vector of the label of parameter `t`, `F` that of the line. -/
theorem label_map {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {G : Causal.Flat.lorentz 2}
    {m : ℝ} (hG : (G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε σ : HS 2) = m • ((isoField ε σ : HS 2) : 𝕄)) {t t' : ℝ}
    (h : isoField ε (isoCurve (-ε) σ t') = G • isoField ε (isoCurve (-ε) σ t)) :
    t ^ 2 * B ((isoField ε (isoCurve (-ε) σ t) : HS 2) : 𝕄) (isoDir (-ε) (σ : 𝕄)) =
      m * t' ^ 2 * B ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (isoCurve (-ε) σ t) : HS 2)) (isoDir (-ε) (σ : 𝕄)) := by
  have hε' := neg_sq_eq_one hε
  obtain ⟨c, hc, h1⟩ := HS.exists_coe_smul G (isoField ε (isoCurve (-ε) σ t))
  rw [← h] at h1
  obtain ⟨-, -, a⟩ := label_parabola hε hσ t
  obtain ⟨-, -, a'⟩ := label_parabola hε hσ t'
  rw [← coe_isoField_dS hε (isoCurve_mem_deSitter hε' hσ t)] at a
  rw [← coe_isoField_dS hε (isoCurve_mem_deSitter hε' hσ t'), h1, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_left] at a'
  have h2 := Causal.Flat.lorentz.minkB_apply G.2 ((isoField ε (isoCurve (-ε) σ t) : HS 2) : 𝕄) (isoField ε σ : HS 2)
  rw [hG, Causal.Flat.minkB_smul_right, coe_isoField_dS hε hσ] at h2
  have hk := minkB_isoDir_neg_ne_zero hε hσ
  refine mul_right_cancel₀ (mul_ne_zero hk hc.ne') ?_
  linear_combination c * a - m * a' + 2 * c * Causal.Flat.minkQ (σ : 𝕄) * h2

/-- **Labels that do not go to the past.** `σ ∈ dS²`, `ε² = 1`, `G ∈ SO₀(1,2)` multiplies the null vector of the `ε`-leaf of `σ` by `m > 0`. On the `(−ε)`-line through `σ`: if, for `t < 0` near `0`,
`G` sends the label of parameter `t` to that of some `t′` with `t ≤ t′ ≤ 0`, then `1 ≤ m`; if, for `t > 0` near `0`, it sends it to that of some `t′ ≥ t`, then `m ≤ 1`. -/
theorem factor_of_later {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    {G : Causal.Flat.lorentz 2} {m : ℝ} (hm : 0 < m)
    (hG : (G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε σ : HS 2) = m • ((isoField ε σ : HS 2) : 𝕄)) :
    ((∀ᶠ t in 𝓝[<] (0 : ℝ), ∃ t', t ≤ t' ∧ t' ≤ 0 ∧
        isoField ε (isoCurve (-ε) σ t') = G • isoField ε (isoCurve (-ε) σ t)) → 1 ≤ m) ∧
    ((∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ t', t ≤ t' ∧
        isoField ε (isoCurve (-ε) σ t') = G • isoField ε (isoCurve (-ε) σ t)) → m ≤ 1) := by
  have hε' := neg_sq_eq_one hε
  set F := isoDir (-ε) (σ : 𝕄) with hF
  set n : ℝ → 𝕄 := fun t => ((isoField ε (isoCurve (-ε) σ t) : HS 2) : 𝕄) with hn
  have hk : B (isoDir ε (σ : 𝕄)) F < 0 := minkB_isoDir_neg hε hσ
  have hnc : Tendsto n (𝓝 0) (𝓝 (isoDir ε (σ : 𝕄))) := by
    have h1 := (continuousAt_coe_isoField hε hσ)
    have h2 := (continuous_isoCurve hε' hσ).tendsto 0
    rw [isoCurve_zero] at h2
    have h3 := h1.tendsto.comp h2
    simp only [coe_isoField_dS hε hσ] at h3
    exact h3
  have hG' : (G : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (σ : 𝕄)) = m • isoDir ε (σ : 𝕄) := by
    rw [← coe_isoField_dS hε hσ]; exact hG
  have c1 : Tendsto (fun t => B (n t) F) (𝓝 0) (𝓝 (B (isoDir ε (σ : 𝕄)) F)) :=
    ((GX.continuous_minkB_left F).tendsto _).comp hnc
  have c2 : Tendsto (fun t => m * B ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (n t)) F) (𝓝 0) (𝓝 (m * (m * B (isoDir ε (σ : 𝕄)) F))) := by
    have h4 : Continuous fun v : 𝕄 => (G : 𝕄 ≃ₗ[ℝ] 𝕄) v :=
      LinearMap.continuous_of_finiteDimensional ((G : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
    have h5 := (((GX.continuous_minkB_left F).comp h4).tendsto _).comp hnc
    simp only [Function.comp_apply, hG', Causal.Flat.minkB_smul_left] at h5
    exact h5.const_mul m
  have hneg : ∀ᶠ t in 𝓝 (0 : ℝ), m * B ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (n t)) F < 0 :=
    c2.eventually (gt_mem_nhds (mul_neg_of_pos_of_neg hm (mul_neg_of_pos_of_neg hm hk)))
  constructor
  · intro h
    have h6 : m * (m * B (isoDir ε (σ : 𝕄)) F) ≤ B (isoDir ε (σ : 𝕄)) F := by
      refine le_of_tendsto_of_tendsto (c2.mono_left nhdsWithin_le_nhds) (c1.mono_left nhdsWithin_le_nhds)
        (b := 𝓝[<] (0 : ℝ)) ?_
      filter_upwards [h, hneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ⟨t', a1, a2, a3⟩ a4 a5
      have a5 : t < 0 := a5
      have a6 := label_map hε hσ hG a3
      change t ^ 2 * B (n t) F = m * t' ^ 2 * B ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (n t)) F at a6
      have a7 : t' ^ 2 ≤ t ^ 2 := by nlinarith
      refine le_of_mul_le_mul_left ?_ (show 0 < t ^ 2 by rw [sq]; exact mul_pos_of_neg_of_neg a5 a5)
      nlinarith
    have h7 : 1 ≤ m * m := by
      by_contra h8
      nlinarith [mul_pos_of_neg_of_neg (sub_neg.2 (not_le.1 h8)) hk]
    nlinarith
  · intro h
    have h6 : B (isoDir ε (σ : 𝕄)) F ≤ m * (m * B (isoDir ε (σ : 𝕄)) F) := by
      refine le_of_tendsto_of_tendsto (c1.mono_left nhdsWithin_le_nhds) (c2.mono_left nhdsWithin_le_nhds)
        (b := 𝓝[>] (0 : ℝ)) ?_
      filter_upwards [h, hneg.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ⟨t', a1, a3⟩ a4 a5
      have a5 : 0 < t := a5
      have a6 := label_map hε hσ hG a3
      change t ^ 2 * B (n t) F = m * t' ^ 2 * B ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (n t)) F at a6
      have a7 : t ^ 2 ≤ t' ^ 2 := by nlinarith
      refine le_of_mul_le_mul_left ?_ (show 0 < t ^ 2 by positivity)
      nlinarith
    have h7 : m * m ≤ 1 := by
      by_contra h8
      nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 (not_le.1 h8)) hk]
    nlinarith

end Labels

/-! ## 2. The flow box in its chart, and the sign of the product -/

section FlowBox

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {z : M}

/-- **A flow box in one chart** at a regular de Sitter point `z`, `ε² = 1`: a chart `e` at `z`, a point `y` a little after `z` on its `ε`-leaf, in the source of `e` and with the same label, and the
`(−ε)`-arc `u(s)`, `|s| < r`, through `y`. Every `q` near `z` is joined by a future `ε`-arc to some `u(s)` of the same label, and the side of `q` is minus the sign of `s`. -/
theorem exists_flowBox_chart (hε : ε ^ 2 = 1) (hz : z ∈ A.regDeSitter) :
    ∃ (e : OpenPartialHomeomorph M (HS 2)) (y : M) (r : ℝ), e ∈ A.atlas ∧ z ∈ e.source ∧ y ∈ e.source ∧
      e y ∈ HS.piece 2 .deSitter ∧ A.IsoFutArc ε z y ∧ isoField ε (e z) = isoField ε (e y) ∧ 0 < r ∧
      (∀ s, |s| < r → isoCurve (-ε) (e y) s ∈ e.target) ∧
      ∀ᶠ q in 𝓝 z, ∃ s, |s| < r ∧ A.IsoFutArc ε q (e.symm (isoCurve (-ε) (e y) s)) ∧
        isoField ε (isoCurve (-ε) (e y) s) = isoField ε (e q) ∧ side ε e z q = -SignType.sign s := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨e, he, hze, hzd⟩ := hz
  have hseg : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e z) s ∈ e.target := by
    refine (continuous_isoCurve hε hzd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact e.map_source hze
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hseg
  set δ := r / 2
  have hδ : 0 < δ := by simp only [δ]; linarith
  have hδ' : δ < r := by simp only [δ]; linarith
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e z) (t * δ) ∈ e.target := fun t ht => by
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1, abs_of_pos hδ]
    nlinarith [ht.2]
  obtain ⟨d, hdc, hdz, hd⟩ := exists_reading hze hzd
  obtain ⟨p, q, hp, hp0, hq, hq0, hpq⟩ := exists_meet' hε (d z) δ
  rw [hdz] at hpq
  set σ' := isoCurve ε (e z) δ with hσ'
  have hσ'd : σ' ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hzd δ
  have hσ't : σ' ∈ e.target := by
    have := hseg' 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at this
  have hτ : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve (-ε) σ' s ∈ e.target := by
    refine (continuous_isoCurve hε' hσ'd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact hσ't
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 hτ
  have hey : e (e.symm σ') = σ' := e.right_inv hσ't
  have hpd : ContinuousAt (fun y => p (d y)) z := ContinuousAt.comp hp hdc
  have hqr : ∀ᶠ y in 𝓝 z, |q (d y)| < r' := by
    have h1 : ContinuousAt (fun y => q (d y)) z := ContinuousAt.comp hq.self_of_nhds hdc
    have : ∀ᶠ y in 𝓝 z, q (d y) ∈ Metric.ball (0 : ℝ) r' :=
      h1.eventually (by simp only [hq0]; exact Metric.ball_mem_nhds 0 hr')
    simpa [Real.dist_eq] using this
  have hsgn : ∀ᶠ y in 𝓝 z, 0 < p (d y) :=
    hpd.eventually (lt_mem_nhds (show 0 < p (d z) by rw [hp0]; exact hδ))
  have hflow := (flow_near hε he hze hzd hpd (by simp only [hp0]; exact hseg')).2
  have hlab : ∀ {τ : HS 2} (_ : τ ∈ HS.piece 2 .deSitter) (l : ℝ), isoField ε (isoCurve ε τ l) = isoField ε τ :=
    fun hτ l => (mem_isoLeaf_iff hε hτ (isoCurve_mem_deSitter hε hτ l)).1 (isoCurve_mem_isoLeaf ε _ l)
  refine ⟨e, e.symm σ', r', he, hze, e.map_target hσ't, by rwa [hey], ?_, by rw [hey, hσ', hlab hzd], hr',
    fun s hs => ?_, ?_⟩
  · have := isoFutArc_of_isoCurve hε he hzd hδ.le fun s hs => hball (y := s) (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact hs.2.trans_lt hδ')
    rwa [isoCurve_zero, e.left_inv hze] at this
  · rw [hey]; exact hball' (by rwa [Real.dist_eq, sub_zero])
  · filter_upwards [hd, hdc.eventually hpq, hqr, hsgn, hflow,
      (e.continuousAt hze).eventually (eventually_sign_label hε hzd),
      (e.continuousAt hze).eventually (eventually_sign_base hε hzd δ)] with y ⟨hys, hdy⟩ h1 h2 h3 h4 h5 h6
    have hyd : e y ∈ HS.piece 2 .deSitter := hdy ▸ (d y).2
    rw [hdy] at h1
    have h7 : isoField ε (isoCurve (-ε) σ' (q (d y))) = isoField ε (e y) := by rw [← h1, hlab hyd]
    rw [hey]
    refine ⟨q (d y), h2, h1 ▸ h4.1 h3.le, h7, ?_⟩
    unfold side
    rw [h5, ← h6, ← h7, coe_isoField_dS hε (isoCurve_mem_deSitter hε' hσ'd _)]
    obtain ⟨b1, b2, -⟩ := label_parabola hε hσ'd (q (d y))
    congr 1
    exact sign_eq_of_eq_mul (neg_pos.2 b1) (by rw [b2]; ring)

/-- **The product of the factors is `> 1`** if every point of the list with a link of non-trivial holonomy is positive of record
and there is one. -/
theorem one_lt_prod {l : List M} {cs : List ℝ} (h : List.Forall₂ (PassFactor A) l cs)
    (hp : ∀ x ∈ l, HasHolonomyAt A x → A.IsPositiveGlueAt x) :
    1 ≤ cs.prod ∧ ((∃ x ∈ l, HasHolonomyAt A x) → 1 < cs.prod) := by
  induction h with
  | nil => simp
  | @cons a c l cs h _ ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hp x (List.mem_cons_of_mem _ hx)
    have h3 : 1 ≤ c := by
      by_cases hh : HasHolonomyAt A a
      · exact (h.2.2.1 hh (hp _ List.mem_cons_self hh)).le
      · exact (h.2.1 hh).ge
    rw [List.prod_cons]
    refine ⟨one_le_mul_of_one_le_of_one_le h3 h1, ?_⟩
    rintro ⟨x, hx, hh⟩
    rcases List.mem_cons.1 hx with rfl | hx
    · exact one_lt_mul_of_lt_of_le (h.2.2.1 hh (hp _ List.mem_cons_self hh)) h1
    · exact one_lt_mul_of_le_of_lt h3 (h2 ⟨x, hx, hh⟩)

end FlowBox

/-! ## 3. The theorem -/

section Theorem

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x z : M} {T V : Set M}

/-- **A closed extended leaf without closed causal curve near one of its points.** `A` a singular HS-structure on a Hausdorff space, `ε² = 1`, `z` a
regular de Sitter point, `V` a neighbourhood of `z` from no point of which a closed causal curve starts. If every `x ∈ S₂` with
`z ⇝ x ⇝ z` and a link of non-trivial holonomy is positive of record, then no `x ∈ S₂` with `z ⇝ x ⇝ z` has a link of non-trivial holonomy. -/
theorem trivialHolonomy_of_cycle [T2Space M] (hε : ε ^ 2 = 1) (hz : z ∈ A.regDeSitter) (hV : V ∈ 𝓝 z)
    (hc : ∀ γ : ℝ → M, A.IsClosedCausalCurve γ → γ 0 ∉ V)
    (hp : ∀ x ∈ sTwo A, ExtRel A ε z x → ExtRel A ε x z → HasHolonomyAt A x → A.IsPositiveGlueAt x)
    (hx : x ∈ sTwo A) (h1 : ExtRel A ε z x) (h2 : ExtRel A ε x z) : ¬ HasHolonomyAt A x := by
  intro hh
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨e, y, r, he, hze, hye, hyd, hzy, hlab, hr, htgt, hbox⟩ := exists_flowBox_chart hε hz
  have hy : y ∈ A.regDeSitter := ⟨e, he, hye, hyd⟩
  have hzy' : A.IsoFutLeafRel ε z y := .single hzy
  -- a chain from `y` to `z` through `x`; its points are on the cycle
  have hyx : ExtRel A ε y x := ((Chain.leaf hzy').mem_or_after hε hx h1).resolve_left List.not_mem_nil
  obtain ⟨l, hxl, hl⟩ := exists_chain_through hε hy hz hx hyx h2
  obtain ⟨Gm, Gp, cs, a1, a2, a3, a4, -⟩ := exists_transport hε hl he hye he hze
  have hc1 : 1 < cs.prod := (one_lt_prod a3 fun x' hx' => hp x' (hl.mem hx').1
    (ExtRelOn.trans (.of_leaf hzy') (hl.mem hx').2.1) (hl.mem hx').2.2).2 ⟨x, hxl, hh⟩
  -- the multipliers
  obtain ⟨k, hk, b1⟩ := HS.exists_coe_smul Gm (isoField ε (e y))
  rw [a1.1, hlab] at b1
  have b2 : (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) = k⁻¹ • ((isoField ε (e y) : HS 2) : 𝕄) :=
    (eq_inv_smul_iff₀ hk.ne').2 b1.symm
  have b3 : (Gp : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) = (cs.prod * k⁻¹) • ((isoField ε (e y) : HS 2) : 𝕄) := by
    have h6 := congrArg (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) a4
    have h7 : (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) (((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2)) =
        (Gp : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e y) : HS 2) := LinearEquiv.apply_symm_apply (Gm : 𝕄 ≃ₗ[ℝ] 𝕄) _
    rw [h7, map_smul, b2, smul_smul] at h6
    exact h6
  -- the return is not strictly earlier on the `(−ε)`-arc through `y`
  have key : ∀ {s : SignType} {G : Causal.Flat.lorentz 2}, PassBy (A.IsoFutLeafRel ε) ε s e y e z G →
      ∀ᶠ t in 𝓝 (0 : ℝ), -SignType.sign t = s → ∃ t', t ≤ t' ∧ -SignType.sign t' = s ∧
        isoField ε (isoCurve (-ε) (e y) t') = G • isoField ε (isoCurve (-ε) (e y) t) := by
    intro s G hG
    have h0 : isoCurve (-ε) (e y) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hye
    have hu : Tendsto (fun t => e.symm (isoCurve (-ε) (e y) t)) (𝓝 0) (𝓝 y) := by
      have := (e.continuousAt_symm h0).tendsto.comp ((continuous_isoCurve hε' hyd).tendsto 0)
      simpa [Function.comp_def, isoCurve_zero, e.left_inv hye] using this
    have hrr : ∀ᶠ t in 𝓝 (0 : ℝ), |t| < r := by
      have : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ Metric.ball (0 : ℝ) r := Metric.ball_mem_nhds 0 hr
      simpa [Real.dist_eq] using this
    filter_upwards [hu.eventually (hG.2 _ (inter_mem hbox hV)), hrr] with t d1 d2 d3
    have d4 : e (e.symm (isoCurve (-ε) (e y) t)) = isoCurve (-ε) (e y) t := e.right_inv (htgt t d2)
    obtain ⟨q', ⟨⟨t', f1, f2, f3, f4⟩, hqV⟩, g1, -, g2, g3⟩ := d1 (by
      unfold side
      rw [d4, coe_isoField_dS hε hyd, sign_cross hε hyd, d3])
    rw [d4] at g2
    refine ⟨t', ?_, by rw [← f4, g3], f3.trans g2⟩
    by_contra hlt
    push Not at hlt
    have k1 := (isoFutArc_of_isoCurve hε' he hyd hlt.le fun s hs => htgt s
      (abs_lt.2 ⟨(abs_lt.1 f1).1.trans_le hs.1, hs.2.trans_lt (abs_lt.1 d2).2⟩)).futPathRel
    have hne : e.symm (isoCurve (-ε) (e y) t) ≠ e.symm (isoCurve (-ε) (e y) t') := fun h =>
      hlt.ne' (isoCurve_injective hε' hyd (e.symm.injOn (htgt t d2) (htgt t' f1) h))
    -- a closed causal curve starts at `q' ∈ V`
    by_cases hq : q' = e.symm (isoCurve (-ε) (e y) t)
    · obtain ⟨γ, hγ, h0', -⟩ := PosposSurvival.exists_ccc_of_futPathRel f2.futPathRel (hq ▸ k1) (hq ▸ hne)
      exact hc γ hγ (h0' ▸ hqV)
    · obtain ⟨γ, hγ, h0', -⟩ := PosposSurvival.exists_ccc_of_futPathRel (f2.futPathRel.trans k1) g1.futPathRel hq
      exact hc γ hγ (h0' ▸ hqV)
  have hi := inv_pos.2 hk
  have m1 : 1 ≤ k⁻¹ := (factor_of_later hε hyd hi b2).1 (by
    filter_upwards [(key a1).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t j1 j2
    have j2 : t < 0 := j2
    obtain ⟨t', j3, j4, j5⟩ := j1 (by rw [sign_neg j2]; rfl)
    refine ⟨t', j3, ?_, j5⟩
    by_contra j6
    push Not at j6
    rw [sign_pos j6] at j4
    exact absurd j4 (by decide))
  have m2 : cs.prod * k⁻¹ ≤ 1 := (factor_of_later hε hyd (mul_pos (one_pos.trans hc1) hi) b3).2 (by
    filter_upwards [(key a2).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t j1 j2
    have j2 : 0 < t := j2
    obtain ⟨t', j3, -, j5⟩ := j1 (by rw [sign_pos j2])
    exact ⟨t', j3, j5⟩)
  nlinarith

/-- **The same in a de Sitter region** (`M` Hausdorff and locally connected, `ε² = 1`): `T ∈ A.dsRegions` contains no closed causal
curve, `z ∈ T` is regular, and every `x ∈ S₂` with `z ⇝ x ⇝ z` and a link of non-trivial holonomy is positive of record. Then no
`x ∈ S₂` with `z ⇝ x ⇝ z` has a link of non-trivial holonomy. -/
theorem trivialHolonomy_of_region [T2Space M] [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hzT : z ∈ T) (hz : z ∈ A.regDeSitter)
    (hp : ∀ x ∈ sTwo A, ExtRel A ε z x → ExtRel A ε x z → HasHolonomyAt A x → A.IsPositiveGlueAt x)
    (hx : x ∈ sTwo A) (h1 : ExtRel A ε z x) (h2 : ExtRel A ε x z) : ¬ HasHolonomyAt A x :=
  trivialHolonomy_of_cycle hε hz ((isOpen_of_mem_dsRegions hT).mem_nhds hzT)
    (fun γ hγ h => hc ⟨γ, hγ, range_subset_dsRegion hγ hT h⟩) hp hx h1 h2

/-- **What a closed extended leaf through a singularity must meet.** `M` Hausdorff and locally connected, `ε² = 1`, `T` a de Sitter region that
contains no closed causal curve, `z ∈ T` regular, `z ⇝ x ⇝ z` with `x ∈ S₂` of non-trivial holonomy. Then some `x′ ∈ T ∩ S₂` with
`z ⇝ x′ ⇝ z` and non-trivial holonomy is not positive of record; it is positive in the literal convention. -/
theorem exists_nonpositive_of_cycle [T2Space M] [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hzT : z ∈ T) (hz : z ∈ A.regDeSitter)
    (hx : x ∈ sTwo A) (h1 : ExtRel A ε z x) (h2 : ExtRel A ε x z) (hh : HasHolonomyAt A x) :
    ∃ x' ∈ T ∩ sTwo A, ExtRel A ε z x' ∧ ExtRel A ε x' z ∧ HasHolonomyAt A x' ∧ ¬ A.IsPositiveGlueAt x' ∧
      A.IsPositiveAt x' := by
  by_contra hno
  refine trivialHolonomy_of_region hε hT hc hzT hz (fun x' hx' k1 k2 k3 => ?_) hx h1 h2 hh
  by_contra k4
  exact hno ⟨x', ⟨(LeafEndsGeneral.mem_region_iff hε hT k1).1 hzT, hx'⟩, k1, k2, k3, k4,
    (isPositiveAt_iff_not hx' k3).2 k4⟩

/-- **Positivity of record excludes the closed leaves continued through tachyons** (the statement of the roadmap). `M` Hausdorff
and locally connected, `ε² = 1`, `T` a de Sitter region that contains no closed causal curve, every `x ∈ T ∩ S₂` positive of record with a link of
non-trivial holonomy. Then `T` contains no closed extended `ε`-leaf through a point of `S₂`. -/
theorem noClosedExtLeafIn [T2Space M] [LocallyConnectedSpace M] (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) : ¬ HasClosedExtLeafIn A ε T := by
  rintro ⟨z, hzT, hz, x, hx, h1, h2⟩
  have hin : ∀ {x'}, x' ∈ sTwo A → ExtRel A ε z x' → x' ∈ T ∩ sTwo A := fun hx' h =>
    ⟨(LeafEndsGeneral.mem_region_iff hε hT h).1 hzT, hx'⟩
  exact trivialHolonomy_of_region hε hT hc hzT hz (fun x' hx' h _ _ => (hp x' (hin hx' h)).1) hx h1 h2
    (hp x (hin hx h1)).2

end Theorem

/-! ## 4. The consequences on a singular HS-surface -/

section Surface

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p : M} {T Z : Set M}

/-- **The theorem on a singular HS-surface**, which is Hausdorff and locally connected. -/
theorem noClosedExtLeafIn_surface (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) : ¬ HasClosedExtLeafIn A ε T := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  exact noClosedExtLeafIn hε hT hc hp

/-- **The ends of the leaves, for tachyons positive of record**: `GX.LeafEndsGeneral.leaf_ends` without its hypothesis on closed extended leaves.
`Σ` a compact singular HS-surface, `ε = ±1`, `T` a de Sitter region that contains no closed causal curve, every point of `T ∩ 𝒮` BTZ-like or in
`S₂`, every point of `T ∩ S₂` positive of record with a link of non-trivial holonomy, `p ∈ T` regular or in `S₂`. -/
theorem leaf_ends_of_positive [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) (hpT : p ∈ T)
    (hpr : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ z, LeafEndsNoTachyon.IsEnd A T true z ∧ LeafEndsGeneral.ExtFutureEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtFutureEnd A ε p z' → z' = z) ∧
      ∃ z, LeafEndsNoTachyon.IsEnd A T false z ∧ LeafEndsGeneral.ExtPastEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtPastEnd A ε p z' → z' = z :=
  LeafEndsGeneral.leaf_ends hA hε hT hc (noClosedExtLeafIn_surface hA hε hT hc hp) hs hpT hpr

/-- **The global hypotheses of `GX.LeafEndsGeneral`, for tachyons positive of record**: `Σ` a compact singular HS-surface without closed causal
curve, every singular point in `dS²(Σ)` BTZ-like or in `S₂`, every point of `S₂` positive of record with a link of non-trivial holonomy. With
`GX.LeafEndsGeneral.Hyps.conclusion`: (I3), and the ends of all the extended half-leaves. -/
theorem hyps_of_positive [CompactSpace M] (hA : IsSingularHSSurface M A) (hc : ¬ A.HasCCC)
    (hs : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hp : ∀ x ∈ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) : LeafEndsGeneral.Hyps A := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  refine ⟨inferInstance, hA, hc, fun ε hε x hx h => ?_, hs⟩
  have hxd := sTwo_subset_dsPart hx
  have hT : connectedComponentIn A.dsPart x ∈ A.dsRegions := ⟨x, hxd, rfl⟩
  exact (LeafEndsGeneral.no_closed_iff hε hT).1
    (noClosedExtLeafIn hε hT (fun ⟨γ, hγ, _⟩ => hc ⟨γ, hγ⟩) fun x h => hp x h.2) x ⟨mem_connectedComponentIn hxd, hx⟩ h

/-- **The hypotheses of the product beside a circle of photons, for tachyons positive of record**: `GX.ExtLeafProduct.Hypotheses` without its clause
on closed extended leaves. `Σ` a compact singular HS-surface, no photon of degree `≥ 4`, `T` a de Sitter region that contains no closed causal curve, every point
of `T ∩ 𝒮` BTZ-like or in `S₂`, every point of `T ∩ S₂` positive of record with a link of non-trivial holonomy, `Z` a component of the non-isolated
photons with a point of sign `b` in `closure T`. -/
theorem hypotheses_of_positive [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : ExtLeafProduct.Hypotheses A T Z b :=
  ⟨inferInstance, hA, hhd, hT, hc, fun _ hε => noClosedExtLeafIn_surface hA hε hT hc hp, hs, hZ, hz⟩

/-- **The product, for tachyons positive of record**: under the hypotheses of `hypotheses_of_positive` and for `ε = ±1`, all the assertions of
`GX.ExtLeafProduct.ExtRegionOver`. -/
theorem extRegionOver_of_positive [CompactSpace M] (hA : IsSingularHSSurface M A)
    (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T)
    (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) {b : Bool}
    (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : ExtLeafProduct.ExtRegionOver A T Z b ε :=
  (hypotheses_of_positive hA hhd hT hc hs hp hZ hz).over hε

end Surface

/-! ## 5. Instances -/

section Instances

/-- **The double of a de Sitter triangle with time-like sides**, in particular of `GX.dsKite`, satisfies all the hypotheses at once: it is a
compact singular HS-surface without closed causal curve, its one de Sitter region is the whole surface, every singular point is BTZ-like or in
`S₂`, `S₂` is not empty, and each of its points is positive of record with a link of non-trivial holonomy. So for both `ε` it contains no closed extended
`ε`-leaf through a point of `S₂`. -/
theorem dsDouble_instance (t : DSTriangle) :
    CompactSpace t.DSDouble ∧ IsSingularHSSurface t.DSDouble t.dsDoubleStructure ∧ ¬ t.dsDoubleStructure.HasCCC ∧
      t.dsDoubleStructure.dsRegions = {univ} ∧
      (∀ x ∈ t.dsDoubleStructure.sing, t.dsDoubleStructure.IsBTZLikeAt x ∨ x ∈ sTwo t.dsDoubleStructure) ∧
      (sTwo t.dsDoubleStructure).Nonempty ∧
      (∀ x ∈ sTwo t.dsDoubleStructure, t.dsDoubleStructure.IsPositiveGlueAt x ∧ HasHolonomyAt t.dsDoubleStructure x) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn t.dsDoubleStructure ε univ := by
  have hA := t.isSingularHSSurface_double.1
  have hsing : ∀ x ∈ t.dsDoubleStructure.sing, t.dsDoubleStructure.IsBTZLikeAt x ∨ x ∈ sTwo t.dsDoubleStructure := by
    rintro _ ⟨i, rfl⟩
    obtain ⟨L, _, C, hC, -, (h | h) | ⟨h, -⟩⟩ := t.exists_isApexLink i
    · exact Or.inl ⟨L, inferInstance, C, hC, Or.inr h⟩
    · exact Or.inl ⟨L, inferInstance, C, hC, Or.inl h⟩
    · exact Or.inr ⟨L, inferInstance, C, hC, degree_two_types.2 (Or.inr (Or.inl h))⟩
  have hpos : ∀ x ∈ sTwo t.dsDoubleStructure,
      t.dsDoubleStructure.IsPositiveGlueAt x ∧ HasHolonomyAt t.dsDoubleStructure x := by
    intro x hx
    obtain ⟨i, rfl⟩ := sTwo_subset_sing hx
    obtain ⟨L', _, C', hC', -, hd⟩ := hx
    obtain ⟨L, _, C, hC, hg, h⟩ := t.exists_isApexLink i
    rw [hC.linkType_eq hC'] at hd
    rcases h with (h | h) | ⟨-, h⟩
    · rw [GammaLinkCircle.hasType_iff.1 h] at hd; exact absurd hd (by decide)
    · rw [GammaLinkCircle.hasType_iff.1 h] at hd; exact absurd hd (by decide)
    · exact ⟨⟨L, inferInstance, C, hC, hg⟩, L, inferInstance, C, hC, linkType_ne_of_isSpacelikeNegative h⟩
  have hT : univ ∈ t.dsDoubleStructure.dsRegions := by rw [t.dsRegions_double]; exact mem_singleton _
  obtain ⟨i, L, _, C, hC, hs, -⟩ := t.exists_tachyon_double
  exact ⟨inferInstance, hA, t.noCCC_double, t.dsRegions_double, hsing,
    ⟨_, L, inferInstance, C, hC, degree_two_types.2 (Or.inr (Or.inl hs))⟩, hpos, fun ε hε =>
      noClosedExtLeafIn_surface hA hε hT (fun ⟨γ, hγ, _⟩ => t.noCCC_double ⟨γ, hγ⟩) fun x hx => hpos x hx.2⟩

/-- **An instance beside circles of photons**: the suspension of a space-like circle of degree `2`, positive of record. One de Sitter region
`T` contains both apices, which are in `S₂`; every point of `T ∩ S₂` is positive of record with a link of non-trivial holonomy, and for each sign `b` some `Z`
has, with `T`, all the other hypotheses of `hypotheses_of_positive` (`GX.ExtLeafProduct.Hypotheses` contains them). -/
theorem susp_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.spacelike false 2) ∧
      ∃ T, {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ⊆ T ∩ sTwo Δ.suspStructure ∧
        (∀ x ∈ T ∩ sTwo Δ.suspStructure, Δ.suspStructure.IsPositiveGlueAt x ∧ HasHolonomyAt Δ.suspStructure x) ∧
        ∀ b, ∃ Z, ExtLeafProduct.Hypotheses Δ.suspStructure T Z b := by
  obtain ⟨L, _, C, Δ, hC, T, hT, -, hZ⟩ := ExtLeafProduct.instance_spacelike false
  have hn : C.IsSpacelikeNegative := hC.isSpacelikeNegative
  refine ⟨L, inferInstance, C, Δ, hC, T, hT, fun x hx => ?_, fun b => (hZ b).imp fun _ h => h.1⟩
  have hxs := sTwo_subset_sing hx.2
  obtain ⟨L', _, C', hC', -⟩ := hx.2
  refine ⟨Δ.isPositiveGlue_iff.2 hn.isPositiveGlue x hxs, ?_⟩
  haveI := C.nonempty
  have hne := linkType_ne_of_isSpacelikeNegative hn
  rcases hxs with h | h
  · obtain rfl := BiSusp.eq_north_of_ht h
    exact ⟨L, inferInstance, C, Δ.isApexLink_north, hne⟩
  · obtain rfl := BiSusp.eq_south_of_ht h
    refine ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩
    rw [GammaLinkCircle.linkType_antipode, GammaLinkCircle.hasType_iff.1 hC]
    decide

open Parabolic in
/-- **The hypothesis on the holonomy cannot be dropped from `noClosedExtLeafIn`**: `GX.LeafExtended.Parabolic.surf` is a singular HS-surface,
positive of record, without closed causal curve, whose one point `x₀` of `S₂` has no link of non-trivial holonomy, and one of its de Sitter regions contains a closed
extended `1`-leaf through a point of `S₂`. It is not compact. -/
theorem parabolic_instance :
    IsSingularHSSurface Ann surf ∧ surf.IsPositiveGlue ∧ ¬ surf.HasCCC ∧ sTwo surf = {x₀} ∧ ¬ HasHolonomyAt surf x₀ ∧
      (∃ T ∈ surf.dsRegions, HasClosedExtLeafIn surf 1 T) ∧ ¬ CompactSpace Ann := by
  obtain ⟨h1, -, ⟨y, -, hy, x, hx, h2, h3⟩, h4⟩ := second_alternative
  refine ⟨h1, isPositiveGlue_surf, h4, sTwo_surf, ?_,
    ⟨_, ⟨y, Or.inl hy, rfl⟩, y, mem_connectedComponentIn (Or.inl hy), hy, x, hx, h2, h3⟩, not_compactSpace_ann⟩
  rintro ⟨L, _, C, hC, hne⟩
  obtain ⟨p, -, hl, ht⟩ := exists_isApexLink_declareAt (A := ann) (proj_mem_ann (pt 0))
  have hl' : surf.IsApexLink x₀ (GammaLinkCircle.regular p) := hl
  exact hne (by rw [hl'.linkType_eq hC, GammaLinkCircle.hasType_iff.1 ht])

end Instances

end TachyonCycle

end GX
