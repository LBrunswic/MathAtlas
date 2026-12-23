import GX.BBS.HSLeafExtended
import GX.BBS.PositiveDeflection

/-!
# The leaves that pass on the two sides of a space-like point of degree `2`: two elements of `SO₀(1,2)`, which differ by the holonomy

Research target `T-bbs-tachyon-passage` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 6, N66 § 4), BBS § 5.2 and
the proof of `bbsprop:hyphyp`, `papers/bbs/legacy/labeled/colI_v1.tex` l.2027–2028 and l.2142–2145. **No label is marked**: the
statement is not in the paper (SCOPE (a)). 0 `sorry`, standard axioms only.

> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> There is a natural identification between $L_{1}$ and $L'_{1}$, and since all light-like singularities and tachyons in
> $T \cup C$ are positive, \textit{the deviation of $f$ with respect to $f'$ is in the past direction,} \textit{i.e.} for every $x$ in
> $L_{1} \approx L'_{1}$ we have $f(x) \leq f'(x)$ (l.2142–2144)

## The situation

`A` is a singular HS-structure on a space `M`, `ε = ±1`, `x →⁺ y` is `A.IsoFutLeafRel ε x y`. `x` has a link `C` (at `p̄`) at a point
of `dS²`, of degree `2`. The future `ε`-half-leaf of `q₁` and the past one of `q₂` end at `x`. A leaf near that of `q₁` passes beside
`x`, on one side or on the other, and comes near `q₂`. The direction of an `ε`-leaf read in a chart `e` at `q` is the
future null direction `isoField ε (e q) ∈ ∂ℍ²₊`.

*Which side.* « `q` is in the past of the leaf of `y` along the `(−ε)`-arcs, inside `U` » is `PastSide A ε U y q`: a future
`(−ε)`-arc of the library inside `U` (`GX.SingularHSStructure.IsoFutArcIn A (−ε) U`) goes from `q` to some `w ≠ q`, and a future `ε`-arc
inside `U` joins `y` and `w`, in one sense or the other. `FutureSide` is the same with an arc from `w` to `q`.

## Main declarations

* **The theorem** `tachyon_passage`. In the situation above, for charts `e₁`, `e₂` of `A` at `q₁`, `q₂`, there are `G₋, G₊ ∈ SO₀(1,2)` (`Gm`, `Gp`)
  and `c > 0` with:
  - `G₋` and `G₊` send `isoField ε (e₁ q₁)` to `isoField ε (e₂ q₂)`;
  - for all neighbourhoods `U` of `q₁`, `V` of `q₂` inside the sources of `e₁`, `e₂`, and all `q` near `q₁`: if `q` is in the past of the
    leaf of `q₁` inside `U`, there is `q′ ∈ V`, `q →⁺ q′`, in the past of the leaf of `q₂` inside `V`, with
    `isoField ε (e₂ q′) = G₋ • isoField ε (e₁ q)`; the same with « future » and `G₊`; if `q` is on neither side, an `ε`-arc inside `U`
    joins `q₁` and `q`. So `G₋`, `G₊` do not depend on `U`, `V`, `q` or the leaf;
  - a point `σ ∈ dS²` on the `ε`-leaf of `e₁ q₁`, strictly after `e₁ q₁`, with `G₋ • σ = G₊ • σ` strictly before `e₂ q₂`;
  - `G₋⁻¹ G₊` multiplies the null vector `isoField ε (e₁ q₁)` by `c`. If `C` has trivial holonomy (type `.trivialHolonomy 2`), `c = 1`
    and `G₋ = G₊`. If not, `G₋⁻¹ G₊` is hyperbolic (`Causal.Flat.IsHyperbolic`), and `c > 1` if `C` is positive of record
    (`IsPositiveGlue`), `c < 1` if it is not.
* **Both sides are met**: `frequently_sides`, near every regular de Sitter point `y`, for `U` a neighbourhood of `y` inside the source of a
  chart at `y`.
* **For chains of passages** (for T-bbs-cycle-return). `side ε e y q`: the sign of `B(e q, isoField ε (e y))`, `1` on the past side and `−1`
  on the future one. `PassBy R ε s e y e′ y′ G`: `G` sends the direction of `y` to that of `y′`, and for every `V ∈ 𝓝 y′`, every `q` near
  `y` with `side ε e y q = s` has a `q′ ∈ V`, `R q q′`, with the direction of `q` moved by `G` and the side `s`. `PassBy.trans`: passages
  compose, for `R` transitive. `exists_passBy_leaf`: along a leaf of the regular de Sitter part one element serves for every `s`.
  `exists_passBy`: the theorem in this form. `eventually_side_iff`: for `y` a regular de Sitter point, `U` a neighbourhood of `y` inside
  the source of a chart `e` at `y`, and `q` near `y`, `side ε e y q` is `1` iff `PastSide A ε U y q`, `−1` iff `FutureSide A ε U y q`, and `0`
  iff an `ε`-arc inside `U` joins `y` and `q`; so the three cases exclude each other.
* **In the suspension** `susp_passage`, for `C` of degree `2` at a point of `dS²`, any developing data, `ε = ±1`; `exists_half_turns`: the two
  half-turns of directions at `p̄`, the sign of the side after the past `ε`-direction, and the factor of the holonomy.
* **Instances.** `passage_susp_instance`: at every `p ∈ dS²`, a circle `C` positive of record with non-trivial holonomy and a circle
  `C′` not positive of record, both of degree `2`; for all developing data and both `ε`, at the apex `p̄` of the suspension the hypotheses of
  the theorem hold for some `q₁`, `q₂`, `e₁`, `e₂`, with `c > 1` for `C`, `c < 1` for `C′`. `passage_declared_instance`: `HS²` with a point of
  `dS²` declared singular, where one `G` serves for both sides. `exists_ends`: for `M` Hausdorff, `q₁`, `q₂`, `e₁`, `e₂` exist at every point
  with a link of degree `2` at a point of `dS²`.

## Proof

Let `d` be the developing map of the link and `ρ` its holonomy, `d (s + 1) = ρ (d s)`. The past and the future `ε`-directions at `p`
are `d s₁`, `d s₂`, `s₁ < s₂ < s₁ + 1`. In the suspension the label of the `ε`-leaves read over the period `[s₁, s₁ + 1)` is constant along the
`ε`-arcs near `p̄` (`GX.GammaLinkCircle.DevData.periodLabel`). At `q₂` it is the direction read in one chart; at `q₁` it is that direction for
`s ≥ s₁`, and `ρ` times it for `s < s₁`: this gives the two elements, and they differ by `ρ`. The points come from the flow box
(`GX.ApexFlowBox.IsFlowBox`): from `(a, b)`, `a < 0`, `b ≠ 0`, along the plaque to `(a′, b)`, `a′ > 0`. For the sign, if `v(y)` is the direction
of angle `y`, `N`, `F` the null vectors of the `ε`- and of the `(−ε)`-line at `p`, then `B(v y′, F) B(v y, N) − B(v y, F) B(v y′, N) = K sin π(y′ − y)`,
`K ≠ 0`. At `y = D s₁` this gives the side just after `s₁`; at a future time-like direction `y` and `y′ = g y` it gives the sign of
`c − 1`. Both depend on `ε` and on the orientation of the developing data through the same sign, which cancels.

## Hypothesis checklist

| roadmap (T-bbs-tachyon-passage) / l.2022–2028, l.2142–2145 | here |
|---|---|
| `x` a point with link `C`, `C` a `(Γ_p, ℓ(p))`-circle over `p ∈ dS²`, of degree 2; `ε = ±1` | ✓ `A.IsApexLink x C`, `C.pt ∈ dS²`, `C.linkType.degree = 2`, `ε² = 1` |
| `A` on a Hausdorff `M` | ⚠ weakened: Hausdorff is used only in `exists_ends` |
| `q₁`, `q₂` regular with `FutureEnd A ε q₁ x`, `PastEnd A ε q₂ x` | ✓; that they are regular follows |
| `G₋`, `G₊` send `isoField ε (e₁ q₁)` to `isoField ε (e₂ q₂)` | ✓ |
| for every `V ∈ 𝓝 q₂`, every regular `q` near `q₁` not on the `ε`-leaf of `q₁` | ✓ for `V` inside `e₂.source` (no loss); every `q` near `q₁`, the third case being an `ε`-arc inside `U` between `q₁` and `q` |
| `q →⁺ q′`, `q′ ∈ V`, `isoField ε (e₂ q′) = G • isoField ε (e₁ q)`, on the same side | ✓ |
| « in the past of the leaf of `q₁` along the `(−ε)`-arcs » | ✓ `PastSide`, inside a given neighbourhood of `q₁` |
| the factor `c`: `1` for trivial holonomy, `> 1` for `IsPositiveGlue` and non-trivial holonomy, `< 1` otherwise | ✓, and `G₋ = G₊` in the first case |
| `G₋⁻¹ G₊ ≠ 1` is hyperbolic in the last two cases | ✓ `Causal.Flat.IsHyperbolic`, which excludes the identity |
| instances: the two circles of `GX.exists_positive_negative` in their suspensions, `HS²` with a declared point | ✓ a positive and a negative circle of degree `2` at every `p ∈ dS²` (`GX.exists_apexChart_degree_two`, which records the degree) |
| `Σ` closed, connected, causal, positive (l.2022–2024) | ⚠ weakened: not used; the degree `2`, which the paper gets from causality (l.2027–2028), is a hypothesis |

## SCOPE (disclosed)

* **(a) Not a statement of the paper.** l.2142–2144 compares the return maps of a leaf in `T` and in a regularised region `T′`. Here there
  is no regularisation and no return map: two passages beside one point are compared. That `c > 1` is « the deviation is in the past
  direction » is a reading: `G₋⁻¹ G₊` contracts the directions near that of the leaf by `c⁻¹`, so on the future side the leaf arrives nearer
  to that of `q₂` than with `G₋`. This last sentence is argued, not stated in Lean.
* **(b) Signs (OQ-179).** Both signs are in the statement. « Positive of record » is `IsPositiveGlue`. For the literal
  convention (`IsPositive`) the inequality is the opposite one: a circle that is `IsSpacelikePositive` is not `IsPositiveGlue`
  (`GX.GammaLinkCircle.IsSpacelikePositive.not_isPositiveGlue`), hence `c < 1`.
* **(c) « but not differentially »** (l.2028) is not stated. That it is about `G₋ ≠ G₊` for non-trivial holonomy is a reading,
  argued and not formalized; no differentiable structure at `x` and no transversal map is defined here.
* **(d) `G₋`, `G₊`** are asserted to exist, not to be unique. `q′` is one point of the future half-leaf of `q`; the half-leaf may
  have other points in `V`, by returns, about which nothing is said.
* **(e) The point `σ`** is where the developing map along the leaf from `q₁` puts `x`; in Lean it is only a point with the properties
  listed.
* **(f)** The link is read at `p̄` (`GX.SingularHSStructure.IsApexLink`). Its type, so its degree, and its sign of record are the same
  for all the links of `x` at `p̄` (`GX.SingularHSStructure.IsApexLink.linkType_eq`, `…isPositiveGlue`). Degrees other than `2` are not
  treated.
* **(g) Chains.** `PassBy.trans` composes the elements. That the factors `c` of successive passages multiply is not stated here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSLeafExtended` and
`GX.BBS.PositiveDeflection`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.SingularHSStructure GX.ApexFlowBox

namespace GX

namespace TachyonPassage

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The side of a null line of `dS²`, and passages along a relation -/

section Algebra

variable {ε : ℝ} {σ τ : HS 2}

theorem coe_isoField_dS (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) :
    ((isoField ε σ : HS 2) : 𝕄) = isoDir ε (σ : 𝕄) :=
  coe_isoField' hε (mem_closedDS_of_mem_deSitter hσ)

/-- The sign of `B` is invariant under `SO₀(1,2)`. -/
theorem sign_minkB_smul (g : Causal.Flat.lorentz 2) (a b : HS 2) :
    SignType.sign (Causal.Flat.minkB ((g • a : HS 2) : 𝕄) ((g • b : HS 2) : 𝕄)) =
      SignType.sign (Causal.Flat.minkB (a : 𝕄) (b : 𝕄)) := by
  obtain ⟨c, hc, h1⟩ := HS.exists_coe_smul g a
  obtain ⟨c', hc', h2⟩ := HS.exists_coe_smul g b
  refine sign_eq_of_eq_mul (mul_pos hc hc') ?_
  rw [h1, h2, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right,
    Causal.Flat.lorentz.minkB_apply g.2]
  ring

theorem continuousAt_coe_isoField (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) :
    ContinuousAt (fun τ : HS 2 => ((isoField ε τ : HS 2) : 𝕄)) σ :=
  continuous_subtype_val.continuousAt.comp
    ((continuousOn_isoField hε).continuousAt (HS.isOpen_deSitter.mem_nhds hσ))

/-- **The side of a leaf does not depend on the base point of the leaf of reference**: for `τ` near
`σ ∈ dS²`, the null vector `n` of `τ` has `B(n, σ + L N)` of the sign of `B(n, σ)`, `N` the null vector
of `σ`. -/
theorem eventually_sign_base (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (l : ℝ) :
    ∀ᶠ τ : HS 2 in 𝓝 σ, SignType.sign (Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄)
        ((isoCurve ε σ l : HS 2) : 𝕄)) =
      SignType.sign (Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄) (σ : 𝕄)) := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hN := minkB_isoDir_neg_ne_zero hε hσ
  have h1 := isIsoNull_isoDir hε hq
  set n₁ := isoDir ε (σ : 𝕄) with hn₁
  set n₂ := isoDir (-ε) (σ : 𝕄) with hn₂
  set Z := Causal.Flat.minkB n₁ n₂
  set f : HS 2 → 𝕄 := fun τ => ((isoField ε τ : HS 2) : 𝕄) with hf
  have hfc : ContinuousAt f σ := continuousAt_coe_isoField hε hσ
  have hf0 : f σ = n₁ := coe_isoField_dS hε hσ
  have cB : ∀ v : 𝕄, ContinuousAt (fun τ => Causal.Flat.minkB (f τ) v) σ := fun v =>
    (continuous_minkB_left v).continuousAt.comp hfc
  -- the correcting factor
  set k : HS 2 → ℝ := fun τ => 1 - l * (Causal.Flat.minkB (f τ) (σ : 𝕄) * Z /
    (2 * Causal.Flat.minkQ (σ : 𝕄) * Causal.Flat.minkB (f τ) n₂)) with hk
  have hz : Causal.Flat.minkB (f σ) n₂ ≠ 0 := by rw [hf0]; exact hN
  have hkc : ContinuousAt k σ := by
    refine continuousAt_const.sub (continuousAt_const.mul (((cB _).mul continuousAt_const).div
      (continuousAt_const.mul (cB _)) ?_))
    exact mul_ne_zero (mul_ne_zero two_ne_zero hq.ne') hz
  have hk0 : k σ = 1 := by
    simp only [k]
    rw [hf0, Causal.Flat.minkB_comm n₁, h1.2.2.2]; simp
  filter_upwards [hkc.eventually (lt_mem_nhds (by rw [hk0]; exact one_pos)),
    (cB n₂).eventually_ne hz, HS.isOpen_deSitter.mem_nhds hσ] with τ hτk hτz hτd
  have hnull : Causal.Flat.minkQ (f τ) = 0 := by
    simp only [f]; rw [coe_isoField_dS hε hτd]
    exact (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hτd)).2.1
  have hfr := minkQ_frame hε hσ (f τ)
  rw [hnull] at hfr
  have hw0 : (σ : 𝕄) + l • n₁ ≠ 0 := by
    intro h
    have := minkQ_add_smul_of_isIsoNull h1 l
    rw [h, Causal.Flat.minkQ_zero] at this; linarith
  have hcoe : ((isoCurve ε σ l : HS 2) : 𝕄) = ‖(σ : 𝕄) + l • n₁‖⁻¹ • ((σ : 𝕄) + l • n₁) :=
    coe_rayNormalize _ hw0
  refine sign_eq_of_eq_mul (mul_pos (inv_pos.2 (norm_pos_iff.2 hw0)) hτk) ?_
  rw [hcoe, Causal.Flat.minkB_smul_right, mul_assoc]
  congr 1
  show Causal.Flat.minkB (f τ) _ = k τ * Causal.Flat.minkB (f τ) (σ : 𝕄)
  rw [Causal.Flat.minkB_add_right, Causal.Flat.minkB_smul_right]
  have e : Causal.Flat.minkB (f τ) n₁ = -(Causal.Flat.minkB (f τ) (σ : 𝕄) ^ 2 * Z) /
      (2 * Causal.Flat.minkQ (σ : 𝕄) * Causal.Flat.minkB (f τ) n₂) := by
    rw [eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hq.ne') hτz)]
    linear_combination -hfr
  rw [e]
  simp only [k]
  field_simp
  ring

/-- **The side is read on the label**: for `τ` near `σ`, the sides `B(τ, N)` and `B(n, σ)` have opposite
signs, `N`, `n` the null vectors of `σ`, `τ`. -/
theorem eventually_sign_label (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) :
    ∀ᶠ τ : HS 2 in 𝓝 σ, SignType.sign (Causal.Flat.minkB (τ : 𝕄) ((isoField ε σ : HS 2) : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄) (σ : 𝕄)) := by
  filter_upwards [eventually_minkB_isoDir_side hε hσ, HS.isOpen_deSitter.mem_nhds hσ] with τ h hτ
  obtain ⟨c, hc, h⟩ := h hτ
  rw [coe_isoField_dS hε hσ, coe_isoField_dS hε hτ, sign_eq_neg_of_eq_neg_mul hc h, neg_neg]

/-- **The side is kept along a leaf arc.** -/
theorem eventually_sign_arc (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (l : ℝ) :
    ∀ᶠ τ : HS 2 in 𝓝 σ, SignType.sign (Causal.Flat.minkB ((isoCurve ε τ l : HS 2) : 𝕄)
        ((isoField ε (isoCurve ε σ l) : HS 2) : 𝕄)) =
      SignType.sign (Causal.Flat.minkB (τ : 𝕄) ((isoField ε σ : HS 2) : 𝕄)) := by
  have hσl := isoCurve_mem_deSitter hε hσ l
  have hcont : ContinuousAt (fun τ => isoCurve ε τ l) σ := by
    have h1 : ContinuousOn (fun τ => isoCurve ε τ l) (HS.piece 2 .deSitter) := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_isoCurve_uncurry hε).comp (continuous_id.prodMk continuous_const)
    exact h1.continuousAt (HS.isOpen_deSitter.mem_nhds hσ)
  filter_upwards [hcont.eventually (eventually_sign_label hε hσl), eventually_sign_label hε hσ,
    eventually_sign_base hε hσ l, HS.isOpen_deSitter.mem_nhds hσ] with τ h1 h2 h3 hτ
  have hf : isoField ε (isoCurve ε τ l) = isoField ε τ :=
    (mem_isoLeaf_iff hε hτ (isoCurve_mem_deSitter hε hτ l)).1 (isoCurve_mem_isoLeaf ε τ l)
  rw [h1, h2, hf, h3]

end Algebra

section Pass

variable {M : Type*} [TopologicalSpace M]

/-- **The side of `q` with respect to the `ε`-leaf of `y`, read in a chart `e`**: the sign of `B(e q, N)`, `N`
the future null vector of the `ε`-leaf of `e y`. It is `1` on the past side, `−1` on the future side. -/
def side (ε : ℝ) (e : OpenPartialHomeomorph M (HS 2)) (y q : M) : SignType :=
  SignType.sign (Causal.Flat.minkB ((e q : HS 2) : 𝕄) ((isoField ε (e y) : HS 2) : 𝕄))

/-- **The points near `y` on the side `s` of its `ε`-leaf pass near `y′` with the element `G`**, along the
relation `R`. -/
def PassBy (R : M → M → Prop) (ε : ℝ) (s : SignType) (e : OpenPartialHomeomorph M (HS 2)) (y : M)
    (e' : OpenPartialHomeomorph M (HS 2)) (y' : M) (G : Causal.Flat.lorentz 2) : Prop :=
  G • isoField ε (e y) = isoField ε (e' y') ∧ ∀ V ∈ 𝓝 y', ∀ᶠ q in 𝓝 y, side ε e y q = s →
    ∃ q' ∈ V, R q q' ∧ q' ∈ e'.source ∧ isoField ε (e' q') = G • isoField ε (e q) ∧
      side ε e' y' q' = s

variable {A : SingularHSStructure M} {R : M → M → Prop} {ε : ℝ} {s : SignType}
  {e e' e'' : OpenPartialHomeomorph M (HS 2)} {y y' y'' : M} {G G' : Causal.Flat.lorentz 2}

theorem PassBy.trans (hR : ∀ a b c, R a b → R b c → R a c) (h : PassBy R ε s e y e' y' G)
    (h' : PassBy R ε s e' y' e'' y'' G') : PassBy R ε s e y e'' y'' (G' * G) := by
  refine ⟨by rw [mul_smul, h.1, h'.1], fun V hV => ?_⟩
  filter_upwards [h.2 _ (h'.2 V hV)] with q hq hs
  obtain ⟨q', hq', h1, -, h2, h3⟩ := hq hs
  obtain ⟨q'', hq'', h4, h5, h6, h7⟩ := hq' h3
  exact ⟨q'', hq'', hR _ _ _ h1 h4, h5, by rw [h6, h2, mul_smul], h7⟩

theorem PassBy.mono {R' : M → M → Prop} (hR : ∀ {a b}, R a b → R' a b)
    (h : PassBy R ε s e y e' y' G) : PassBy R' ε s e y e' y' G :=
  ⟨h.1, fun V hV => (h.2 V hV).mono fun q hq hs => by
    obtain ⟨q', hq', h1, h2⟩ := hq hs
    exact ⟨q', hq', hR h1, h2⟩⟩

theorem mem_dS (he : e ∈ A.atlas) (hy : y ∈ A.regDeSitter) (hye : y ∈ e.source) :
    e y ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 hy).2 e he hye

/-- Two charts at `y`: the side does not depend on the chart, near `y`. -/
theorem exists_chart_change (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (he : e ∈ A.atlas)
    (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y ∈ e'.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 y, q ∈ e'.source ∧ e' q = g • e q ∧
      isoField ε (e' q) = g • isoField ε (e q) ∧ side ε e' y q = side ε e y q := by
  obtain ⟨g, hg⟩ := A.exists_isoField_chart_change hε he he' hye hye' hy
  refine ⟨g, ?_⟩
  filter_upwards [hg, e'.open_source.mem_nhds hye'] with q h h'
  refine ⟨h', h.1, h.2, ?_⟩
  unfold side
  rw [h.1, hg.self_of_nhds.2, sign_minkB_smul]

/-- A chart change at one point is a passage, for the two sides at once. -/
theorem exists_passBy_chart (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (he : e ∈ A.atlas)
    (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y ∈ e'.source) :
    ∃ G : Causal.Flat.lorentz 2, G • e y = e' y ∧
      ∀ s, PassBy (A.IsoFutLeafRel ε) ε s e y e' y G := by
  obtain ⟨g, hg⟩ := exists_chart_change hε hy he hye he' hye'
  refine ⟨g, hg.self_of_nhds.2.1.symm, fun s => ⟨hg.self_of_nhds.2.2.1.symm, fun V hV => ?_⟩⟩
  filter_upwards [hg, hV, A.isOpen_regDeSitter.mem_nhds hy] with q h1 h2 h3 hs
  exact ⟨q, h2, isoFutLeafRel_refl h3, h1.1, h1.2.2.1, h1.2.2.2.trans hs⟩

/-- **The passage along one arc of a leaf.** -/
theorem exists_passBy_arc (hε : ε ^ 2 = 1) (h : A.IsoFutArc ε y y') : ∃ e₀ ∈ A.atlas, y ∈ e₀.source ∧
    y' ∈ e₀.source ∧ DSLe (e₀ y) (e₀ y') ∧ ∀ s, PassBy (A.IsoFutLeafRel ε) ε s e₀ y e₀ y' 1 := by
  obtain ⟨e₀, he₀, hye, hyd, l, hl, hseg, rfl⟩ := read_from_start hε h
  have hT : isoCurve ε (e₀ y) l ∈ e₀.target := by
    have := hseg 1 ⟨zero_le_one, le_rfl⟩; rwa [one_mul] at this
  obtain ⟨hc, hev⟩ := flow_near hε he₀ hye hyd (p := fun _ => l) continuousAt_const hseg
  have hcur : ∀ {τ : HS 2}, τ ∈ HS.piece 2 .deSitter → isoField ε (isoCurve ε τ l) = isoField ε τ :=
    fun hτ => (mem_isoLeaf_iff hε hτ (isoCurve_mem_deSitter hε hτ l)).1 (isoCurve_mem_isoLeaf ε _ l)
  have hcont : ContinuousAt (fun τ => isoCurve ε τ l) (e₀ y) := by
    have h1 : ContinuousOn (fun τ => isoCurve ε τ l) (HS.piece 2 .deSitter) := by
      rw [continuousOn_iff_continuous_restrict]
      exact (continuous_isoCurve_uncurry hε).comp (continuous_id.prodMk continuous_const)
    exact h1.continuousAt (HS.isOpen_deSitter.mem_nhds hyd)
  refine ⟨e₀, he₀, hye, e₀.map_target hT, ?_, fun s => ⟨?_, fun V hV => ?_⟩⟩
  · have h1 := (dsLe_isoCurve_iff hε hyd).2 hl
    rwa [isoCurve_zero, ← e₀.right_inv hT] at h1
  · rw [one_smul, e₀.right_inv hT, hcur hyd]
  · filter_upwards [hc.preimage_mem_nhds hV, hev, (e₀.continuousAt hye).eventually
      (eventually_sign_arc hε hyd l), (e₀.continuousAt hye).eventually
      (hcont.eventually (e₀.open_target.mem_nhds hT)), (e₀.continuousAt hye).eventually
      (HS.isOpen_deSitter.mem_nhds hyd)] with q h1 h2 h3 h4 h5 hs
    refine ⟨_, h1, .single (h2.1 hl), e₀.map_target h4, ?_, ?_⟩
    · rw [e₀.right_inv h4, hcur h5, one_smul]
    · rw [← hs]
      unfold side
      rw [e₀.right_inv h4, e₀.right_inv hT, h3]

/-- **The passage along a leaf of the regular de Sitter part**: one element for the two sides. The point `e y`,
developed along the leaf, is before `e′ y′` on the leaf of `e′ y′`. -/
theorem exists_passBy_leaf (hε : ε ^ 2 = 1) (h : A.IsoFutLeafRel ε y y') (he : e ∈ A.atlas)
    (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y' ∈ e'.source) :
    ∃ G : Causal.Flat.lorentz 2, DSLe (G • e y) (e' y') ∧
      ∀ s, PassBy (A.IsoFutLeafRel ε) ε s e y e' y' G := by
  have htr : ∀ a b c, A.IsoFutLeafRel ε a b → A.IsoFutLeafRel ε b c → A.IsoFutLeafRel ε a c :=
    fun _ _ _ h₁ h₂ => isoFutLeafRel_trans h₁ h₂
  have step : ∀ {y y' : M} {e e' : OpenPartialHomeomorph M (HS 2)}, A.IsoFutArc ε y y' → e ∈ A.atlas →
      y ∈ e.source → e' ∈ A.atlas → y' ∈ e'.source →
      ∃ G : Causal.Flat.lorentz 2, DSLe (G • e y) (e' y') ∧
        ∀ s, PassBy (A.IsoFutLeafRel ε) ε s e y e' y' G := by
    intro y y' e e' h he hye he' hye'
    obtain ⟨hy, hy'⟩ := isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε y y' from .single h).isoLeafRel
    obtain ⟨e₀, he₀, h1, h2, h0, h3⟩ := exists_passBy_arc hε h
    obtain ⟨g, hge, hg⟩ := exists_passBy_chart hε hy he hye he₀ h1
    obtain ⟨g', hge', hg'⟩ := exists_passBy_chart hε hy' he₀ h2 he' hye'
    refine ⟨g' * (1 * g), ?_, fun s => ((hg s).trans htr (h3 s)).trans htr (hg' s)⟩
    rw [one_mul, mul_smul, hge, ← hge', dsLe_smul_iff]
    exact h0
  induction h generalizing e' with
  | single h => exact step h he hye he' hye'
  | @tail b c h₁ h₂ ih =>
    obtain ⟨-, hb⟩ := isoLeafRel_regDeSitter hε (show A.IsoFutLeafRel ε y b from h₁).isoLeafRel
    obtain ⟨e₀, he₀, hbe, -⟩ := id hb
    obtain ⟨g, hge, hg⟩ := ih he₀ hbe
    obtain ⟨g', hge', hg'⟩ := step h₂ he₀ hbe he' hye'
    exact ⟨g' * g, by rw [mul_smul]; exact dsLe_trans ((dsLe_smul_iff g').2 hge) hge',
      fun s => (hg s).trans htr (hg' s)⟩

/-- **Transport by an HS-isomorphism** of a passage along chains of arcs inside a subset of its target. -/
theorem exists_passBy_of_isIso {N : Type*} [TopologicalSpace N] {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ) (hε : ε ^ 2 = 1) (hy : y ∈ φ.source)
    (hy' : y' ∈ φ.source) (hyd : y ∈ A.regDeSitter) (hyd' : y' ∈ A.regDeSitter) (he : e ∈ A.atlas)
    (hye : y ∈ e.source) (he' : e' ∈ A.atlas) (hye' : y' ∈ e'.source)
    {f f' : OpenPartialHomeomorph N (HS 2)} (hf : f ∈ B.atlas) (hyf : φ y ∈ f.source)
    (hf' : f' ∈ B.atlas) (hyf' : φ y' ∈ f'.source) {S : Set N} (hS : S ⊆ φ.target) :
    ∃ g g' : Causal.Flat.lorentz 2, g • isoField ε (e y) = isoField ε (f (φ y)) ∧
      g • e y = f (φ y) ∧ g' • f' (φ y') = e' y' ∧ ∀ s G,
      PassBy (Relation.TransGen (B.IsoFutArcIn ε S)) ε s f (φ y) f' (φ y') G →
        PassBy (A.IsoFutLeafRel ε) ε s e y e' y' (g' * G * g) := by
  have key : ∀ {y : M} {e : OpenPartialHomeomorph M (HS 2)} {f : OpenPartialHomeomorph N (HS 2)},
      y ∈ φ.source → y ∈ A.regDeSitter → e ∈ A.atlas → y ∈ e.source → f ∈ B.atlas →
      φ y ∈ f.source → ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q in 𝓝 y, f (φ q) = g • e q ∧
        isoField ε (f (φ q)) = g • isoField ε (e q) ∧ side ε f (φ y) (φ q) = side ε e y q := by
    intro y e f hy hyd he hye hf hyf
    obtain ⟨g, hg⟩ := hφ.2 y hy (A.mem_regDeSitter_iff.1 hyd).1 e he hye f hf hyf
    have hed := mem_dS he hyd hye
    have h1 : ∀ᶠ q in 𝓝 y, f (φ q) = g • e q ∧ isoField ε (f (φ q)) = g • isoField ε (e q) := by
      filter_upwards [hg, (e.continuousAt hye).eventually (HS.isOpen_deSitter.mem_nhds hed)] with q h1 h2
      exact ⟨h1, by rw [h1, isoField_smul hε g h2]⟩
    refine ⟨g, h1.mono fun q h => ⟨h.1, h.2, ?_⟩⟩
    unfold side
    rw [h.1, h1.self_of_nhds.2, sign_minkB_smul]
  obtain ⟨g, hg⟩ := key hy hyd he hye hf hyf
  obtain ⟨g', hg'⟩ := key hy' hyd' he' hye' hf' hyf'
  refine ⟨g, g'⁻¹, hg.self_of_nhds.2.1.symm, hg.self_of_nhds.1.symm,
    by rw [hg'.self_of_nhds.1, inv_smul_smul], fun s G h => ⟨?_, fun V hV => ?_⟩⟩
  · rw [mul_smul, mul_smul, ← hg.self_of_nhds.2.1, h.1, hg'.self_of_nhds.2.1, inv_smul_smul]
  have hs' : φ.symm (φ y') = y' := φ.left_inv hy'
  have hcs : ContinuousAt φ.symm (φ y') := φ.continuousAt_symm (φ.map_source hy')
  have hV' : ∀ᶠ z in 𝓝 (φ y'), φ.symm z ∈ V ∧ φ.symm z ∈ e'.source ∧ z ∈ φ.target ∧
      (f' (φ (φ.symm z)) = g' • e' (φ.symm z) ∧
        isoField ε (f' (φ (φ.symm z))) = g' • isoField ε (e' (φ.symm z)) ∧
          side ε f' (φ y') (φ (φ.symm z)) = side ε e' y' (φ.symm z)) := by
    refine (hcs.eventually (by rw [hs']; exact hV)).and ((hcs.eventually (by
      rw [hs']; exact e'.open_source.mem_nhds hye')).and
        ((show ∀ᶠ z in 𝓝 (φ y'), z ∈ φ.target from φ.open_target.mem_nhds (φ.map_source hy')).and (hcs.eventually (by rw [hs']; exact hg'))))
  filter_upwards [hg, (φ.continuousAt hy).eventually (h.2 _ hV'), φ.open_source.mem_nhds hy]
    with q h1 h2 h3 hs
  obtain ⟨z, ⟨z1, z2, z3, -, z5, z6⟩, z7, z8, z9, z10⟩ := h2 (h1.2.2.trans hs)
  rw [φ.right_inv z3] at z5 z6
  refine ⟨φ.symm z, z1, ?_, z2, ?_, by rw [← z6, z10]⟩
  · have hch : Relation.TransGen (A.IsoFutArcIn ε univ) (φ.symm (φ q)) (φ.symm z) := by
      have : ∀ {a b : N}, Relation.TransGen (B.IsoFutArcIn ε S) a b →
          Relation.TransGen (A.IsoFutArcIn ε univ) (φ.symm a) (φ.symm b) := by
        intro a b hab
        induction hab with
        | single h => exact chain_map hφ.symm hε hS (mapsTo_univ _ _) h
        | tail _ h ih => exact ih.trans (chain_map hφ.symm hε hS (mapsTo_univ _ _) h)
      exact this z7
    rw [φ.left_inv h3] at hch
    exact isoFutLeafRel_of_chain hch
  · rw [mul_smul, mul_smul, ← h1.2.1, ← z9, z5, inv_smul_smul]

/-- A strict inequality on the right gives a strict inequality. -/
theorem dsLe_ne_trans {a b c : HS 2} (h₁ : DSLe a b) (h₂ : DSLe b c) (hne : b ≠ c) : DSLe a c ∧ a ≠ c :=
  ⟨dsLe_trans h₁ h₂, fun h => hne ((dsLe_antisymm h₂ (h ▸ h₁)))⟩

theorem dsLe_ne_trans' {a b c : HS 2} (h₁ : DSLe a b) (hne : a ≠ b) (h₂ : DSLe b c) : DSLe a c ∧ a ≠ c :=
  ⟨dsLe_trans h₁ h₂, fun h => hne (dsLe_antisymm h₁ (h ▸ h₂))⟩

end Pass

/-! ## 2. The two half-turns of directions at `p̄` -/

section Core

variable {ε : ℝ} {p : HS 2}

/-- The two future null vectors at `p` have `B < 0`. -/
theorem minkB_isoDir_neg (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) :
    Causal.Flat.minkB (isoDir ε (p : 𝕄)) (isoDir (-ε) (p : 𝕄)) < 0 := by
  have hq := minkQ_pos_of_mem_deSitter hp
  refine lt_of_le_of_ne ?_ (minkB_isoDir_neg_ne_zero hε hp)
  exact Causal.Flat.minkB_nonpos_of_isFutureCausal (isIsoNull_isoDir hε hq).1
    (isIsoNull_isoDir (neg_sq_eq_one hε) hq).1

/-- Two lifts of one direction of `ℓ(p)` have, on the vectors orthogonal to `p`, the same products up to one
positive factor. -/
theorem exists_pos_minkB (v w : 𝕄) (hv : tpMk p v ≠ 0) (hw : tpMk p w ≠ 0) (h : dirOf p v = dirOf p w) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : 𝕄, Causal.Flat.minkB (p : 𝕄) X = 0 →
      Causal.Flat.minkB v X = c * Causal.Flat.minkB w X := by
  obtain ⟨c, hc, h1⟩ := exists_pos_smul_of_dirOf_eq hv hw h
  obtain ⟨m, hm⟩ := (tpMk_eq_tpMk_iff p).1 h1
  refine ⟨c, hc, fun X hX => ?_⟩
  rw [hm, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, hX, mul_zero,
    add_zero]

/-- `Γ_p` multiplies the two null vectors at `p` by inverse positive factors. -/
theorem exists_factor (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (A : GammaP p) :
    ∃ k : ℝ, 0 < k ∧
      (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (p : 𝕄)) = k • isoDir ε (p : 𝕄) ∧
      (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir (-ε) (p : 𝕄)) =
        k⁻¹ • isoDir (-ε) (p : 𝕄) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hA : (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := A.2
  obtain ⟨k, hk, h1⟩ := isoDir_lorentz hε hq (A : Causal.Flat.lorentz 2)
  obtain ⟨k', hk', h2⟩ := isoDir_lorentz (neg_sq_eq_one hε) hq (A : Causal.Flat.lorentz 2)
  rw [hA] at h1 h2
  refine ⟨k, hk, h1, ?_⟩
  have h3 := Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 (isoDir ε (p : 𝕄))
    (isoDir (-ε) (p : 𝕄))
  rw [h1, h2, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, ← mul_assoc] at h3
  have h4 : k * k' = 1 := mul_right_cancel₀ (minkB_isoDir_neg hε hp).ne (by rw [h3, one_mul])
  rw [h2, eq_inv_of_mul_eq_one_right h4]

/-- An element of `Γ_p` that fixes one null vector at `p` is the identity. -/
theorem eq_one_of_factor (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (A : GammaP p)
    (h : (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (p : 𝕄)) = isoDir ε (p : 𝕄)) :
    A = 1 := by
  obtain ⟨k, hk, h1, h2⟩ := exists_factor hε hp A
  have hk1 : k = 1 := by
    have := congrArg Prod.fst (h1.symm.trans h)
    rwa [Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at this
  rw [hk1, inv_one, one_smul] at h2
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
  show (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v
  have hA : (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := A.2
  conv_lhs => rw [eq_frame_decomp hε hp v]
  rw [map_add, map_add, map_smul, map_smul, map_smul, hA, h, h2]
  exact (eq_frame_decomp hε hp v).symm

/-- A map `g ∈ G̃` with a fixed point moves every point by less than `1`. -/
theorem abs_apply_sub_lt {g : GTilde} (hg : ∃ x, g x = x) (y : ℝ) : |g y - y| < 1 := by
  obtain ⟨x₀, hx₀⟩ := hg
  set j := ⌊y - x₀⌋
  have hj1 : x₀ + j ≤ y := by have := Int.floor_le (y - x₀); linarith
  have hj2 : y < x₀ + j + 1 := by have := Int.lt_floor_add_one (y - x₀); linarith
  have g1 : g (x₀ + j) = x₀ + j := by rw [GTilde.map_add_int, hx₀]
  have g2 : g (x₀ + ((j + 1 : ℤ) : ℝ)) = x₀ + ((j + 1 : ℤ) : ℝ) := by rw [GTilde.map_add_int, hx₀]
  push_cast at g2
  have m1 := (GTilde.strictMono g).monotone hj1
  have m2 := GTilde.strictMono g (show y < x₀ + ((j : ℝ) + 1) by linarith)
  rw [g1] at m1
  rw [g2] at m2
  exact abs_lt.2 ⟨by linarith, by linarith⟩

theorem sign_sin_pi {x : ℝ} (hx : |x| < 1) :
    SignType.sign (Real.sin (Real.pi * x)) = SignType.sign x := by
  obtain ⟨h1, h2⟩ := abs_lt.1 hx
  have hπ := Real.pi_pos
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h, sign_neg]
    exact Real.sin_neg_of_neg_of_neg_pi_lt (mul_neg_of_pos_of_neg hπ h) (by nlinarith)
  · rw [h, mul_zero, Real.sin_zero]
  · rw [sign_pos h, sign_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h) (by nlinarith)

/-- **The two products along the directions at `p`**: for an identification `θ`, functions `a`, `b` of the
angle, the products of a lift of `linkCover p θ y` with the two null vectors, with
`b(y′) a(y) − b(y) a(y′) = K sin π(y′ − y)`, `K ≠ 0`. -/
theorem exists_products (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    ∃ (v : ℝ → 𝕄) (K : ℝ), K ≠ 0 ∧ (∀ y, tpMk p (v y) ≠ 0 ∧ dirOf p (v y) = linkCover p θ y) ∧
      ∀ y y', Causal.Flat.minkB (v y') (isoDir (-ε) (p : 𝕄)) * Causal.Flat.minkB (v y) (isoDir ε (p : 𝕄)) -
        Causal.Flat.minkB (v y) (isoDir (-ε) (p : 𝕄)) * Causal.Flat.minkB (v y') (isoDir ε (p : 𝕄)) =
          K * Real.sin (Real.pi * (y' - y)) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hZ := minkB_isoDir_neg hε hp
  have hN := isIsoNull_isoDir hε hq
  have hF := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  obtain ⟨w₁, hw₁⟩ := Submodule.Quotient.mk_surjective _ (θ.symm 1)
  obtain ⟨w₂, hw₂⟩ := Submodule.Quotient.mk_surjective _ (θ.symm Complex.I)
  set N := isoDir ε (p : 𝕄)
  set F := isoDir (-ε) (p : 𝕄)
  set v : ℝ → 𝕄 := fun y => Real.cos (Real.pi * y) • w₁ + Real.sin (Real.pi * y) • w₂ with hv
  set K := Causal.Flat.minkB w₂ F * Causal.Flat.minkB w₁ N -
    Causal.Flat.minkB w₁ F * Causal.Flat.minkB w₂ N with hK
  have hvt : ∀ y, tpMk p (v y) = θ.symm (Circle.exp (Real.pi * y)) := fun y => by
    have e : ((Circle.exp (Real.pi * y) : Circle) : ℂ) =
        Real.cos (Real.pi * y) • (1 : ℂ) + Real.sin (Real.pi * y) • Complex.I := by
      rw [Circle.coe_exp, Complex.exp_mul_I]
      simp [Complex.ofReal_cos, Complex.ofReal_sin]
    rw [e, map_add, map_smul, map_smul, ← hw₁, ← hw₂]
    rfl
  have hne : ∀ y, tpMk p (v y) ≠ 0 := fun y => by
    rw [hvt, Ne, LinearEquiv.map_eq_zero_iff]
    exact Circle.coe_ne_zero _
  have hdir : ∀ y, dirOf p (v y) = linkCover p θ y := fun y => by
    refine Subtype.ext ?_
    have h1 := coe_dirOf p (hne y)
    have h2 := coe_linkCover p θ y
    rw [hvt] at h1
    exact h1.trans h2.symm
  have hid : ∀ y y', Causal.Flat.minkB (v y') F * Causal.Flat.minkB (v y) N -
      Causal.Flat.minkB (v y) F * Causal.Flat.minkB (v y') N = K * Real.sin (Real.pi * (y' - y)) := by
    intro y y'
    rw [mul_sub, Real.sin_sub]
    simp only [v, K, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left]
    ring
  refine ⟨v, K, fun hK0 => ?_, fun y => ⟨hne y, hdir y⟩, hid⟩
  obtain ⟨y, hy⟩ := linkCover_surjective p θ (dirOf p N)
  obtain ⟨y', hy'⟩ := linkCover_surjective p θ (dirOf p F)
  obtain ⟨c, hc, h1⟩ := exists_pos_minkB _ _ (hne y) (tpMk_isoDir_ne_zero hε hp) ((hdir y).trans hy)
  obtain ⟨c', hc', h2⟩ := exists_pos_minkB _ _ (hne y') (tpMk_isoDir_ne_zero (neg_sq_eq_one hε) hp)
    ((hdir y').trans hy')
  have h3 := hid y y'
  have nn : Causal.Flat.minkB N N = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hN.2.1
  have ff : Causal.Flat.minkB F F = 0 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hF.2.1
  have e1 : Causal.Flat.minkB (v y) N = c * Causal.Flat.minkB N N := h1 N hN.2.2.2
  have e2 : Causal.Flat.minkB (v y) F = c * Causal.Flat.minkB N F := h1 F hF.2.2.2
  have e3 : Causal.Flat.minkB (v y') N = c' * Causal.Flat.minkB F N := h2 N hN.2.2.2
  have e4 : Causal.Flat.minkB (v y') F = c' * Causal.Flat.minkB F F := h2 F hF.2.2.2
  rw [hK0, zero_mul, e1, e2, e3, e4, nn, ff, Causal.Flat.minkB_comm F N] at h3
  nlinarith [mul_pos (mul_pos hc hc') (mul_pos_of_neg_of_neg hZ hZ)]

/-- **The factor of the holonomy, by the turn of the lifted holonomy.** `g ∈ G̃`, with a fixed point, lifts
`A ∈ Γ_p`, and `A N = k N`. In a future time-like direction `y` between the two null vectors, the sign of
`k − 1` is the sign of `K (g y − y)`. -/
theorem sign_factor (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {θ : TpHS p ≃ₗ[ℝ] ℂ} {v : ℝ → 𝕄}
    {K : ℝ} (hv : ∀ y, tpMk p (v y) ≠ 0 ∧ dirOf p (v y) = linkCover p θ y)
    (hK : ∀ y y', Causal.Flat.minkB (v y') (isoDir (-ε) (p : 𝕄)) *
        Causal.Flat.minkB (v y) (isoDir ε (p : 𝕄)) -
      Causal.Flat.minkB (v y) (isoDir (-ε) (p : 𝕄)) * Causal.Flat.minkB (v y') (isoDir ε (p : 𝕄)) =
          K * Real.sin (Real.pi * (y' - y))) {A : GammaP p} {g : GTilde}
    (hg : ∀ t, linkCover p θ (g t) = A • linkCover p θ t) (hfix : ∃ x, g x = x) {k : ℝ} (hk : 0 < k)
    (hA : (((A : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (p : 𝕄)) =
      k • isoDir ε (p : 𝕄)) {y : ℝ} (hy : linkCover p θ y ∈ dsFutureDirs p) :
    SignType.sign (k - 1) = SignType.sign K * SignType.sign (g y - y) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hN := isIsoNull_isoDir hε hq
  have hF := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  have hK' := hK y (g y)
  obtain ⟨k', hk', hA', hAF⟩ := exists_factor hε hp A
  have hkk : k' = k := by
    have := congrArg Prod.fst (hA'.symm.trans hA)
    rwa [Prod.smul_fst, Prod.smul_fst, isoDir_fst, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this
  rw [hkk] at hAF
  set N := isoDir ε (p : 𝕄)
  set F := isoDir (-ε) (p : 𝕄)
  set T : 𝕄 ≃ₗ[ℝ] 𝕄 := ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  -- the products of `A (v y)`
  have a1 : k * Causal.Flat.minkB (T (v y)) N = Causal.Flat.minkB (v y) N := by
    rw [← Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 (v y) N]
    show _ = Causal.Flat.minkB (T (v y)) (T N)
    rw [hA, Causal.Flat.minkB_smul_right]
  have a2 : k⁻¹ * Causal.Flat.minkB (T (v y)) F = Causal.Flat.minkB (v y) F := by
    rw [← Causal.Flat.lorentz.minkB_apply (A : Causal.Flat.lorentz 2).2 (v y) F]
    show _ = Causal.Flat.minkB (T (v y)) (T F)
    rw [hAF, Causal.Flat.minkB_smul_right]
  obtain ⟨c, hc, h1⟩ := exists_pos_minkB _ (T (v y)) (hv (g y)).1 (tpMk_gammaP_ne_zero A (hv y).1)
    (by rw [(hv (g y)).2, hg, ← (hv y).2]; exact (dirOf_gammaP p A (hv y).1).symm)
  -- the future time-like direction
  have hneg : ∀ X : 𝕄, IsIsoNull (p : 𝕄) X → Causal.Flat.minkB (v y) X < 0 := fun X hX => by
    rw [← (hv y).2] at hy
    have h2 : Causal.Flat.IsFutureTimelike (dsProj p (dirOf p (v y))) := hy
    rw [dsProj_dirOf p (hv y).1] at h2
    have h3 := Causal.Flat.minkB_neg_of_future hX.1 hX.2.2.1 h2
    rw [Causal.Flat.minkB_smul_right, perpLin_apply, Causal.Flat.minkB_comm,
      sub_eq_add_neg, ← neg_smul, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_left, hX.2.2.2, mul_zero, add_zero, ← mul_assoc] at h3
    exact neg_of_mul_neg_right h3 (mul_nonneg (inv_nonneg.2 (norm_nonneg _)) hq.le)
  have hab := mul_pos_of_neg_of_neg (hneg N hN) (hneg F hF)
  rw [h1 N hN.2.2.2, h1 F hF.2.2.2] at hK'
  have a2' : Causal.Flat.minkB (T (v y)) F = k * Causal.Flat.minkB (v y) F := by
    rw [← a2, mul_inv_cancel_left₀ hk.ne']
  have a1' : Causal.Flat.minkB (T (v y)) N = k⁻¹ * Causal.Flat.minkB (v y) N := by
    rw [← a1, inv_mul_cancel_left₀ hk.ne']
  rw [a1', a2'] at hK'
  have e : K * Real.sin (Real.pi * (g y - y)) =
      (c * (Causal.Flat.minkB (v y) N * Causal.Flat.minkB (v y) F) * (k + 1) / k) * (k - 1) := by
    rw [← hK']; field_simp; ring
  rw [← sign_sin_pi (abs_apply_sub_lt hfix y), ← sign_mul, e]
  exact (sign_eq_of_eq_mul (div_pos (mul_pos (mul_pos hc hab) (by linarith)) hk) rfl).symm

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The two half-turns of directions at `p̄`** and the holonomy between them, for developing data `Δ` of a
circle `C` of degree `2` at `p ∈ dS²`: `s₁ < s₂ < s₁ + 1`, `s₁` over the past and `s₂` over the future
`ε`-direction at `p`; the sign `τ` of the side `B(w(s), N)` just after `s₁`, which is `−τ` just before; the
factor `k` of the holonomy on the null vector `N` of the `ε`-direction. `k = 1` if `C` has trivial holonomy;
otherwise `k − 1` has the sign `τ` if `C` is positive of record, and `−τ` if it is not. -/
theorem exists_half_turns (Δ : C.DevData) (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) :
    ∃ (s₁ s₂ k : ℝ) (τ : SignType), (τ = 1 ∨ τ = -1) ∧ s₁ < s₂ ∧ s₂ < s₁ + 1 ∧
      Δ.d s₁ = dirOf C.pt (-isoDir ε (C.pt : 𝕄)) ∧ Δ.d s₂ = dirOf C.pt (isoDir ε (C.pt : 𝕄)) ∧ 0 < k ∧
      ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (C.pt : 𝕄)) = k • isoDir ε (C.pt : 𝕄) ∧
      (∀ᶠ s in 𝓝 s₁, (s₁ < s →
          SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) = τ) ∧
        (s < s₁ → SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) = -τ)) ∧
      (C.linkType = .trivialHolonomy 2 → k = 1) ∧
      (C.IsPositiveGlue → C.linkType ≠ .trivialHolonomy 2 → SignType.sign (k - 1) = τ) ∧
      (¬ C.IsPositiveGlue → SignType.sign (k - 1) = -τ) := by
  have hq := minkQ_pos_of_mem_deSitter hp
  have hN := isIsoNull_isoDir hε hq
  have hF := isIsoNull_isoDir (neg_sq_eq_one hε) hq
  have hZ := minkB_isoDir_neg hε hp
  have hk1 : (1 : ℤ) ≤ C.linkType.degree := by rw [hdeg]; norm_num
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨v, K, hK0, hv, hK⟩ := exists_products hε hp θ
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  -- the two directions
  obtain ⟨s₁, hs₁⟩ :=
    GammaLinkCircle.DevData.surjective_d_of_degree_two (Δ := Δ) hdeg (dirOf C.pt (-isoDir ε (C.pt : 𝕄)))
  have hfix₁ : ∀ A : GammaP C.pt, A • Δ.d s₁ = Δ.d s₁ := fun A =>
    smul_eq_of_mem_isoLinkDirs hε hp (by rw [hs₁]; exact Or.inr rfl) A
  obtain ⟨s₂, hs₂I, hs₂⟩ :=
    GammaLinkCircle.DevData.exists_mem_Ico_d_eq (Δ := Δ) hdeg hfix₁ (dirOf C.pt (isoDir ε (C.pt : 𝕄)))
  have hne12 : s₁ ≠ s₂ := by
    rintro rfl
    have h1 := hs₁.symm.trans hs₂
    obtain ⟨c, hc, h2⟩ := exists_pos_minkB _ _ (tpMk_neg_isoDir_ne_zero hε hp) (tpMk_isoDir_ne_zero hε hp) h1
    have := h2 _ hF.2.2.2
    rw [Causal.Flat.minkB_neg_left] at this
    nlinarith
  obtain ⟨k, hk, hkN, -⟩ := exists_factor hε hp Δ.hol
  -- the holonomy on the directions
  have hDs : Function.Surjective D := by
    rcases Δ.isLiftedDev_or hDc hD hf with hA | hB
    · obtain ⟨g, hg, hfg, -, -⟩ := hA.exists_of_one_le_degree hθ hk1
      exact Set.range_eq_univ.1 (hA.range_eq_univ (by rw [hdeg]; norm_num) hg hfg)
    · obtain ⟨g, hg, hfg, -, -⟩ := hB.exists_of_one_le_degree hθ hk1
      intro y
      obtain ⟨s, hs⟩ := Set.range_eq_univ.1 (hB.range_eq_univ (by rw [hdeg]; norm_num) hg hfg) y
      exact ⟨-s, hs⟩
  have hfl : ∀ t, linkCover C.pt θ (f t) = Δ.hol • linkCover C.pt θ t := fun t => by
    obtain ⟨s, rfl⟩ := hDs t
    rw [← hf, hD, hD, Δ.d_add_one]
  -- the side near `s₁`
  have hside : ∀ s, |D s - D s₁| < 1 →
      SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) =
        -(SignType.sign K * SignType.sign (D s - D s₁)) := fun s hs => by
    obtain ⟨c, hc, h1⟩ := exists_pos_minkB _ _ (Δ.tpMk_vlift_ne s) (hv (D s)).1
      (by rw [Δ.dirOf_vlift, (hv _).2, hD])
    obtain ⟨c', hc', h2⟩ := exists_pos_minkB _ _ (hv (D s₁)).1 (tpMk_neg_isoDir_ne_zero hε hp)
      (by rw [(hv _).2, hD, hs₁])
    have h3 := hK (D s₁) (D s)
    have h4 := h2 _ hN.2.2.2
    rw [Causal.Flat.minkB_neg_left, ← Causal.Flat.minkQ_eq_minkB, hN.2.1, neg_zero, mul_zero] at h4
    rw [h4, mul_zero, zero_sub, h2 _ hF.2.2.2, Causal.Flat.minkB_neg_left] at h3
    rw [← sign_sin_pi hs, ← sign_mul, ← h3, h1 _ hN.2.2.2]
    refine sign_eq_neg_of_eq_neg_mul (c := c / (c' * -Causal.Flat.minkB (isoDir ε (C.pt : 𝕄))
      (isoDir (-ε) (C.pt : 𝕄)))) (div_pos hc (mul_pos hc' (neg_pos.2 hZ))) ?_
    have := hZ.ne
    field_simp
  have hDn : ∀ᶠ s in 𝓝 s₁, |D s - D s₁| < 1 := by
    have h1 : Tendsto (fun s => |D s - D s₁|) (𝓝 s₁) (𝓝 0) := by
      have : ContinuousAt (fun s => |D s - D s₁|) s₁ := by fun_prop
      simpa [ContinuousAt] using this
    exact h1.eventually (gt_mem_nhds one_pos)
  have hτK : SignType.sign K = 1 ∨ SignType.sign K = -1 := by
    rcases lt_or_gt_of_ne hK0 with h | h
    · exact Or.inr (sign_neg h)
    · exact Or.inl (sign_pos h)
  -- the sign of the factor of `g`, for an oriented lifted pair
  have key : ∀ {E' : ℝ → L} {D' : ℝ → ℝ} {f' : GTilde} {A : GammaP C.pt} {k' : ℝ},
      C.IsLiftedDev θ E' D' f' → (∀ t, linkCover C.pt θ (f' t) = A • linkCover C.pt θ t) → 0 < k' →
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (C.pt : 𝕄)) = k' • isoDir ε (C.pt : 𝕄) →
      (C.linkType = .trivialHolonomy 2 → k' = 1) ∧
      (C.IsPositiveGlue → C.linkType ≠ .trivialHolonomy 2 →
        SignType.sign (k' - 1) = -SignType.sign K) ∧
      (¬ C.IsPositiveGlue → SignType.sign (k' - 1) = SignType.sign K) := by
    intro E' D' f' A k' h hA hk' hkA
    obtain ⟨g, hg, hfg, hr1, hr2⟩ := h.exists_of_one_le_degree hθ hk1
    rw [hdeg] at hfg
    have hgA : ∀ t, linkCover C.pt θ (g t) = A • linkCover C.pt θ t := fun t => by
      rw [← hA, hfg, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]
      have := linkCover_add_two_mul C.pt θ (g t) 1
      push_cast at this ⊢
      rw [mul_one] at this
      exact this.symm
    have hh : (1 : ℤ) ≤ 2 := by norm_num
    obtain ⟨y, hy⟩ := h.iPlusTilde_nonempty hp hh hg hfg
    have hy' : linkCover C.pt θ y ∈ dsFutureDirs C.pt := by
      have := hy
      rwa [h.iPlusTilde_eq (h.range_eq_univ (by norm_num) hg hfg), mem_preimage,
        iPlus_of_deSitter hp] at this
    have hs := sign_factor hε hp hv hK hgA hg hk' hkA hy'
    have hmono := GTilde.strictMono g
    refine ⟨fun ht => ?_, fun hP ht => ?_, fun hP => ?_⟩
    · have h1 := (ht ▸ C.hasType_linkType : C.HasType (.trivialHolonomy 2)).pairType hθ h
      have hg1 : g = 1 := by
        have h2 : f' = GTilde.delta ^ (2 : ℤ) := h1.2.2
        rw [h2] at hfg
        exact (mul_eq_left.1 hfg.symm)
      rw [hg1, GTilde.one_apply, sub_self, sign_zero, mul_zero, sign_eq_zero_iff] at hs
      linarith
    · have hg1 : g ≠ 1 := by
        rintro rfl
        exact ht (GammaLinkCircle.hasType_iff.1 ⟨θ, hθ, E', D', f', h, hr1, hr2, by rw [hfg, mul_one]⟩)
      have h1 := ((h.isPositiveGlue_iff_deflect hp hθ hh hg hg1 hfg).1 hP y hy).1
      have h2 := hmono h1
      rw [GTilde.apply_inv_apply] at h2
      rw [hs, sign_neg (sub_neg.2 h2), mul_neg, mul_one]
    · have h1 := ((h.not_isPositiveGlue_iff_deflect hp hθ hh hg hfg).1 hP y hy).2
      have h2 := hmono h1
      rw [GTilde.apply_inv_apply] at h2
      rw [hs, sign_pos (sub_pos.2 h2), mul_one]
  rcases Δ.isLiftedDev_or hDc hD hf with hA | hB
  · obtain ⟨h1, h2, h3⟩ := key hA hfl hk hkN
    refine ⟨s₁, s₂, k, -SignType.sign K, ?_, lt_of_le_of_ne hs₂I.1 hne12, hs₂I.2, hs₁, hs₂, hk, hkN, ?_, h1,
      h2, fun h => by rw [h3 h, neg_neg]⟩
    · rcases hτK with h | h <;> rw [h] <;> simp
    · filter_upwards [hDn] with s hs
      exact ⟨fun h => by rw [hside s hs, sign_pos (sub_pos.2 (hA.2.2.1 h)), mul_one],
        fun h => by rw [hside s hs, sign_neg (sub_neg.2 (hA.2.2.1 h)), mul_neg, mul_one]⟩
  · have hanti : ∀ {a b}, a < b → D b < D a := fun hab => by
      have := hB.2.2.1 (neg_lt_neg hab)
      simpa only [Function.comp_apply, neg_neg] using this
    have hfl' : ∀ t, linkCover C.pt θ (f⁻¹ t) = Δ.hol⁻¹ • linkCover C.pt θ t := fun t => by
      rw [eq_inv_smul_iff, ← hfl, GTilde.apply_inv_apply]
    have hkN' : ((Δ.hol⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2).1 (isoDir ε (C.pt : 𝕄)) =
        k⁻¹ • isoDir ε (C.pt : 𝕄) := by
      have := gammaP_coe_inv_apply Δ.hol (isoDir ε (C.pt : 𝕄))
      rw [hkN, map_smul] at this
      rw [eq_inv_smul_iff₀ hk.ne']
      exact this
    obtain ⟨h1, h2, h3⟩ := key hB hfl' (inv_pos.2 hk) hkN'
    have hsgn : SignType.sign (k - 1) = -SignType.sign (k⁻¹ - 1) := by
      refine sign_eq_neg_of_eq_neg_mul hk ?_
      field_simp; ring
    refine ⟨s₁, s₂, k, SignType.sign K, hτK, lt_of_le_of_ne hs₂I.1 hne12, hs₂I.2, hs₁, hs₂, hk, hkN, ?_,
      fun h => inv_eq_one.1 (h1 h), fun h h' => by rw [hsgn, h2 h h', neg_neg], fun h => by rw [hsgn, h3 h]⟩
    filter_upwards [hDn] with s hs
    exact ⟨fun h => by rw [hside s hs, sign_neg (sub_neg.2 (hanti h)), mul_neg, mul_one, neg_neg],
      fun h => by rw [hside s hs, sign_pos (sub_pos.2 (hanti h)), mul_one]⟩

end Core

/-! ## 3. The two halves of the leaf of `p̄` in a flow box -/

section Susp

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ε : ℝ}

open GammaLinkCircle GammaLinkCircle.DevData

/-- The radial path over `σ`, `v ↦ [σ, v]`. -/
def radial (σ : L) (v : ℝ) : BiSusp L := BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le v)

omit [TopologicalSpace L] in
theorem radial_of_mem {σ : L} {v : ℝ} (hv : v ∈ Icc 0 Real.pi) : radial σ v = BiSusp.mk σ ⟨v, hv⟩ := by
  rw [radial, projIcc_of_mem _ hv]

theorem continuous_radial (σ : L) : Continuous (radial σ) :=
  BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)

theorem radial_zero (C : GammaLinkCircle L) (σ : L) : radial σ 0 = C.apexNorth := by
  rw [radial, projIcc_left]; exact mk_zero_eq_apexNorth C σ

/-- **The radial segments over the two `ε`-directions are leaf arcs**, inside any set that contains them:
from `p̄` over the future direction (`b > 0`), towards `p̄` over the past one (`b < 0`). -/
theorem isoFutArcIn_radial (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1) {σ : L}
    (hσL : σ ∈ C.isoL ε) {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift cL W)
    (hl : Δ.IsLiftOf cL W) (hσc : σ ∈ cL.source) {a b : ℝ} (hb : b ≠ 0)
    (hWσ : W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄)) {S : Set (BiSusp L)} {u u' : ℝ} (hu : 0 < u)
    (huu : u ≤ u') (hu' : u' < Δ.apexTime ε σ) (hS : ∀ v ∈ Icc u u', radial σ v ∈ S) :
    (0 < b → Δ.suspStructure.IsoFutArcIn ε S (radial σ u) (radial σ u')) ∧
      (b < 0 → Δ.suspStructure.IsoFutArcIn ε S (radial σ u') (radial σ u)) := by
  have hπ := (Δ.apexTime_spec hp hε hσL).1.2
  set e := suspChart cL W hW
  have he : e ∈ Δ.suspStructure.atlas := ⟨cL, W, hW, hl, rfl⟩
  set d : ℝ → ℝ := fun v => Real.cos v + a * Real.sin v
  set f : ℝ → ℝ := fun v => b * Real.sin v / d v
  have hin : ∀ v ∈ Icc u u', 0 < v ∧ v < Real.pi := fun v hv =>
    ⟨hu.trans_le hv.1, by linarith [hv.2]⟩
  have hdat : ∀ v ∈ Icc u u', radial σ v ∈ e.source ∧ 0 < d v ∧
      e (radial σ v) = isoCurve ε C.pt (f v) := by
    intro v hv
    have hvI : v ∈ Icc 0 Real.pi := ⟨(hin v hv).1.le, (hin v hv).2.le⟩
    rw [radial_of_mem hvI]
    exact Δ.mk_eq_isoCurve_of_isoL hp hε hσL hW hl hσc hb hWσ ⟨v, hvI⟩ (hin v hv).1
      (hv.2.trans_lt hu')
  have hcmp : ∀ v ∈ Icc u u', ∀ v' ∈ Icc u u', v ≤ v' → Real.sin v * d v' ≤ Real.sin v' * d v := by
    intro v hv v' hv' hvv
    have := sin_mul_cos_le_of_le hvv (by linarith [(hin v hv).1, (hin v' hv').2])
    simp only [d]
    nlinarith [this]
  have hleaf : ∀ v ∈ Icc u u', ∀ v' ∈ Icc u u', e (radial σ v') ∈ isoLeaf ε (e (radial σ v)) := by
    intro v hv v' hv'
    rw [(hdat v hv).2.2, (hdat v' hv').2.2, isoLeaf_eq_of_mem hε hp (isoCurve_mem_isoLeaf ε _ _)]
    exact isoCurve_mem_isoLeaf ε _ _
  have hdS : ∀ v ∈ Icc u u', e (radial σ v) ∈ HS.piece 2 .deSitter := fun v hv => by
    rw [(hdat v hv).2.2]; exact isoCurve_mem_deSitter hε hp _
  have hrc := continuous_radial σ
  have h1 : u ∈ Icc u u' := ⟨le_rfl, huu⟩
  have h2 : u' ∈ Icc u u' := ⟨huu, le_rfl⟩
  constructor
  · intro hb0
    refine ⟨e, he, hdS u h1, radial σ, u, u', huu, hrc.continuousOn, rfl, rfl,
      fun v hv => ⟨(hdat v hv).1, hleaf u h1 v hv⟩, fun v hv v' hv' hvv => ?_, fun v hv => hS v hv⟩
    rw [(hdat v hv).2.2, (hdat v' hv').2.2, dsLe_isoCurve_iff hε hp, div_le_div_iff₀ (hdat v hv).2.1
      (hdat v' hv').2.1]
    nlinarith [mul_le_mul_of_nonneg_left (hcmp v hv v' hv' hvv) hb0.le]
  · intro hb0
    have hr : ∀ v ∈ Icc (-u') (-u), -v ∈ Icc u u' := fun v hv =>
      ⟨by linarith [hv.2], by linarith [hv.1]⟩
    refine ⟨e, he, hdS u' h2, fun v => radial σ (-v), -u', -u, by linarith,
      (hrc.comp continuous_neg).continuousOn, by simp only [neg_neg], by simp only [neg_neg],
      fun v hv => ⟨(hdat _ (hr v hv)).1, hleaf u' h2 _ (hr v hv)⟩, fun v hv v' hv' hvv => ?_,
      fun v hv => hS _ (hr v hv)⟩
    rw [(hdat _ (hr v hv)).2.2, (hdat _ (hr v' hv')).2.2, dsLe_isoCurve_iff hε hp,
      div_le_div_iff₀ (hdat _ (hr v hv)).2.1 (hdat _ (hr v' hv')).2.1]
    nlinarith [mul_le_mul_of_nonpos_left (hcmp _ (hr v' hv') _ (hr v hv) (by linarith)) hb0.le]

/-- **The two halves of the `ε`-leaf of `p̄` in a flow box**: over the past `ε`-direction the points near
`p̄` are the `(a, 0)`, `a < 0`; over the future one, the `(a, 0)`, `a > 0`. -/
theorem eventually_axis (hp : C.pt ∈ HS.piece 2 .deSitter) (hε : ε ^ 2 = 1)
    {H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ)} (h : IsFlowBox Δ.suspStructure ε C.apexNorth H) (σ : L) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), radial σ t ∈ H.source ∧
      (σ ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) →
        (H (radial σ t)).1 < 0 ∧ (H (radial σ t)).2 = 0) ∧
      (σ ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) →
        0 < (H (radial σ t)).1 ∧ (H (radial σ t)).2 = 0) := by
  have hrc := continuous_radial σ
  have hr0 := radial_zero C σ
  have hsrc : ∀ᶠ t in 𝓝 (0 : ℝ), radial σ t ∈ H.source :=
    hrc.continuousAt.preimage_mem_nhds (by rw [hr0]; exact H.open_source.mem_nhds h.mem)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hsrc
  have hin : ∀ t, 0 < t → t < r → radial σ t ∈ H.source := fun t h0 h1 =>
    hball (by rwa [Real.dist_eq, sub_zero, abs_of_pos h0])
  have hHt : Tendsto (fun t => H (radial σ t)) (𝓝[>] 0) (𝓝 (0, 0)) := by
    have h1 : Tendsto (radial σ) (𝓝 0) (𝓝 C.apexNorth) := hr0 ▸ hrc.tendsto 0
    exact (h.center ▸ (H.continuousAt h.mem).tendsto.comp h1).mono_left nhdsWithin_le_nhds
  have hH1 : Tendsto (fun t => (H (radial σ t)).1) (𝓝[>] 0) (𝓝 0) := (continuous_fst.tendsto _).comp hHt
  have hH2 : Tendsto (fun t => (H (radial σ t)).2) (𝓝[>] 0) (𝓝 0) := (continuous_snd.tendsto _).comp hHt
  have hne : ∀ t, 0 < t → t < Real.pi → radial σ t ≠ C.apexNorth := fun t h0 h1 he => by
    have h2 := congrArg BiSusp.ht he
    rw [radial_of_mem ⟨h0.le, h1.le⟩, BiSusp.ht_mk] at h2
    exact h0.ne' h2
  -- both cases from one: `κ a` has the sign of `b`, `κ = ±1`
  have key : ∀ {b a : ℝ} {cL : OpenPartialHomeomorph L (Link C.pt)} {W : L → 𝕄} (hW : IsConeLift cL W),
      Δ.IsLiftOf cL W → σ ∈ cL.source → σ ∈ C.isoL ε → b ≠ 0 →
      W σ = b • isoDir ε (C.pt : 𝕄) + a • (C.pt : 𝕄) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (b < 0 → (H (radial σ t)).1 < 0 ∧ (H (radial σ t)).2 = 0) ∧
          (0 < b → 0 < (H (radial σ t)).1 ∧ (H (radial σ t)).2 = 0) := by
    intro b a cL W hW hl hσc hσL hb hWσ
    have hT := (Δ.apexTime_spec hp hε hσL).1
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr hT.1)] with t ht
    have ht1 := ht.2.trans_le (min_le_left _ _)
    have ht2 := ht.2.trans_le (min_le_right _ _)
    have harc := fun u (hu : u ∈ Ioo 0 t) => isoFutArcIn_radial (Δ := Δ) hp hε hσL hW hl hσc hb hWσ
      (S := H.source) hu.1 hu.2.le ht2 fun v hv => hin v (hu.1.trans_le hv.1) (hv.2.trans_lt ht1)
    have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 t := Ioo_mem_nhdsGT ht.1
    have hc := h.eq_center (hin t ht.1 ht1)
    refine ⟨fun hb0 => ?_, fun hb0 => ?_⟩
    · have e2 : (H (radial σ t)).2 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [hev] with u hu
        exact (h.arc _ _ ((harc u hu).2 hb0)).1.symm)) hH2
      have e1 : (H (radial σ t)).1 ≤ 0 := ge_of_tendsto hH1 (by
        filter_upwards [hev] with u hu
        exact (h.arc _ _ ((harc u hu).2 hb0)).2)
      exact ⟨lt_of_le_of_ne e1 fun h0 => hne t ht.1 (ht2.trans hT.2) (hc h0 e2), e2⟩
    · have e2 : (H (radial σ t)).2 = 0 := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
        filter_upwards [hev] with u hu
        exact (h.arc _ _ ((harc u hu).1 hb0)).1)) hH2
      have e1 : 0 ≤ (H (radial σ t)).1 := le_of_tendsto hH1 (by
        filter_upwards [hev] with u hu
        exact (h.arc _ _ ((harc u hu).1 hb0)).2)
      exact ⟨lt_of_le_of_ne e1 fun h0 => hne t ht.1 (ht2.trans hT.2) (hc h0.symm e2), e2⟩
  have hsrc' : ∀ᶠ t in 𝓝[>] (0 : ℝ), radial σ t ∈ H.source := nhdsWithin_le_nhds hsrc
  have hm : σ ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (H (radial σ t)).1 < 0 ∧ (H (radial σ t)).2 = 0 := fun hσ => by
    obtain ⟨cL, W, hW, hl, hσc, hd⟩ := Δ.exists_chart_lift_of_chartFiber hp hε (Or.inr rfl) hσ
    obtain ⟨b, a, hb, hWσ⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε hp (hW.tpMk_ne σ hσc) hd
    exact (key hW hl hσc (chartFiber_subset_isoL_past hσ) hb.ne hWσ).mono fun t ht => ht.1 hb
  have hP : σ ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < (H (radial σ t)).1 ∧ (H (radial σ t)).2 = 0 := fun hσ => by
    obtain ⟨cL, W, hW, hl, hσc, hd⟩ := Δ.exists_chart_lift_of_chartFiber hp hε (Or.inl rfl) hσ
    obtain ⟨b, a, hb, hWσ⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp (hW.tpMk_ne σ hσc) hd
    exact (key hW hl hσc (chartFiber_subset_isoL_future hσ) hb.ne' hWσ).mono fun t ht => ht.2 hb
  exact hsrc'.and ((eventually_imp_distrib_left.2 hm).and (eventually_imp_distrib_left.2 hP))

end Susp

/-! ## 4. The passage in the suspension -/

section Label

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {ε : ℝ}

open GammaLinkCircle GammaLinkCircle.DevData

theorem coe_isoLabelExt_neg (hε : ε ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.piece 2 .deSitter) :
    ((isoLabelExt (-ε) (neg_sq_eq_one hε) y : HS.piece 2 .bdPlus) : HS 2) = isoField ε y :=
  Subtype.ext (by
    rw [coe_isoLabelExt (neg_sq_eq_one hε) (mem_closedDS_of_mem_deSitter hy), neg_neg,
      coe_isoField_dS hε hy])

/-- The label of `[E s, t]` read over the period that starts at `s₁`, for `s` in the period, resp. in the one
before. -/
theorem periodLabel_near {s₁ δ : ℝ} (hε : ε ^ 2 = 1) (h : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ)
    {s : ℝ} {t : Icc (0 : ℝ) Real.pi} (ht : (t : ℝ) ≤ δ) :
    (s ∈ Ico s₁ (s₁ + 1) → (Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ (BiSusp.mk (Δ.E s) t) : HS 2) =
        isoField ε (arcPt C.pt (Δ.vlift s) t)) ∧
      (s ∈ Ico (s₁ - 1) s₁ → (Δ.periodLabel (-ε) (neg_sq_eq_one hε) s₁ δ (BiSusp.mk (Δ.E s) t) : HS 2) =
        (Δ.hol : Causal.Flat.lorentz 2) • isoField ε (arcPt C.pt (Δ.vlift s) t)) := by
  have htm : (t : ℝ) ∈ Icc 0 δ := ⟨t.2.1, ht⟩
  rw [Δ.periodLabel_mk, h.periodLabelFn_eq s htm]
  constructor
  · intro hs
    have : ⌊s - s₁⌋ = 0 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
    rw [this, neg_zero, zpow_zero, Subgroup.coe_one, one_smul]
    exact coe_isoLabelExt_neg hε (h.arcPt_mem s htm)
  · intro hs
    have : ⌊s - s₁⌋ = -1 := Int.floor_eq_iff.2 ⟨by push_cast; linarith [hs.1], by push_cast; linarith [hs.2]⟩
    rw [this, neg_neg, zpow_one, ← coe_isoLabelExt_neg hε (h.arcPt_mem s htm)]
    rfl

/-- `Γ_p` fixes the null direction of the `ε`-line through `p`. -/
theorem gammaP_smul_isoField {p : HS 2} (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) (A : GammaP p) :
    (A : Causal.Flat.lorentz 2) • isoField ε p = isoField ε p := by
  rw [← isoField_smul hε (A : Causal.Flat.lorentz 2) hp, gammaP_smul_pt]

theorem continuousAt_arcPt_comp {X : Type*} [TopologicalSpace X] {p : HS 2} {w : X → 𝕄} {t : X → ℝ} {x : X}
    (hw : ContinuousAt w x) (ht : ContinuousAt t x) (h0 : tpMk p (w x) ≠ 0) :
    ContinuousAt (fun z => arcPt p (w z) (t z)) x := by
  have h1 := continuousAt_arcPt p h0 (t x)
  generalize hF : (fun q : 𝕄 × ℝ => arcPt p q.1 q.2) = F at h1
  have h3 : ContinuousAt (F ∘ fun z => (w z, t z)) x := ContinuousAt.comp h1 (hw.prodMk ht)
  subst hF
  exact h3

/-- **The reading of the two sides near a point `[E s, t]` on the `ε`-line of `p̄`, off the seam or at the
seam**, in one chart `e = g • [cos t p + sin t w(s)]`. -/
theorem exists_reading_chart (hε : ε ^ 2 = 1) {O : Set (HS 2)} (hO : IsOpen O)
    (hOd : O ⊆ HS.piece 2 .deSitter) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hOs : ∀ y ∈ O, SignType.sign (Causal.Flat.minkB (y : 𝕄) ((isoField ε C.pt : HS 2) : 𝕄)) =
      -SignType.sign (Causal.Flat.minkB ((isoField ε y : HS 2) : 𝕄) (C.pt : 𝕄))) {s : ℝ}
    {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi)
    (hR : arcPt C.pt (Δ.vlift s) t ∈ O) (hN : isoField ε (arcPt C.pt (Δ.vlift s) t) = isoField ε C.pt)
    {e : OpenPartialHomeomorph (BiSusp L) (HS 2)} (he : e ∈ Δ.suspStructure.atlas)
    (hz : BiSusp.mk (Δ.E s) t ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, isoField ε (e (BiSusp.mk (Δ.E s) t)) = g • isoField ε C.pt ∧
      e (BiSusp.mk (Δ.E s) t) = g • arcPt C.pt (Δ.vlift s) t ∧
      ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), BiSusp.mk (Δ.E z.1) z.2 ∈ e.source ∧
        isoField ε (e (BiSusp.mk (Δ.E z.1) z.2)) = g • isoField ε (arcPt C.pt (Δ.vlift z.1) z.2) ∧
        side ε e (BiSusp.mk (Δ.E s) t) (BiSusp.mk (Δ.E z.1) z.2) =
          SignType.sign (Causal.Flat.minkB (Δ.vlift z.1) (isoDir ε (C.pt : 𝕄))) ∧
        side ε e (BiSusp.mk (Δ.E s) t) (BiSusp.mk (Δ.E z.1) z.2) =
          -SignType.sign (Causal.Flat.minkB
            ((isoField ε (arcPt C.pt (Δ.vlift z.1) z.2) : HS 2) : 𝕄) (C.pt : 𝕄)) := by
  obtain ⟨g₀, hg⟩ := eventually_chart_lift' (Δ := Δ) he (ŝ := fun z : ℝ × Icc (0 : ℝ) Real.pi => z.1)
    continuous_fst (τ := fun z => z.2) (x₀ := (s, t)) ht0 htπ hz
  have e0 := hg.self_of_nhds
  simp only at e0
  have hzN : isoField ε (e (BiSusp.mk (Δ.E s) t)) = (g₀ : Causal.Flat.lorentz 2) • isoField ε C.pt := by
    rw [e0, isoField_smul hε _ (hOd hR), hN]
  refine ⟨g₀, hzN, e0, ?_⟩
  have hc3 : Continuous fun z : ℝ × Icc (0 : ℝ) Real.pi => (z.2 : ℝ) :=
    continuous_subtype_val.comp continuous_snd
  have hc1 : ContinuousAt (fun z : ℝ × Icc (0 : ℝ) Real.pi => arcPt C.pt (Δ.vlift z.1) z.2) (s, t) :=
    continuousAt_arcPt_comp (Δ.continuous_vlift.comp continuous_fst).continuousAt hc3.continuousAt
      (Δ.tpMk_vlift_ne s)
  have hc2 : Continuous fun z : ℝ × Icc (0 : ℝ) Real.pi => BiSusp.mk (Δ.E z.1) z.2 :=
    BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk continuous_snd)
  filter_upwards [hg, hc1.preimage_mem_nhds (hO.mem_nhds hR),
    hc2.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hz),
    hc3.continuousAt.eventually (lt_mem_nhds ht0), hc3.continuousAt.eventually (gt_mem_nhds htπ)]
    with z h1 h2 h3 h4 h5
  have hside : side ε e (BiSusp.mk (Δ.E s) t) (BiSusp.mk (Δ.E z.1) z.2) =
      SignType.sign (Causal.Flat.minkB ((arcPt C.pt (Δ.vlift z.1) z.2 : HS 2) : 𝕄)
        ((isoField ε C.pt : HS 2) : 𝕄)) := by
    unfold side
    rw [hzN, h1, sign_minkB_smul]
  refine ⟨h3, by rw [h1, isoField_smul hε _ (hOd h2)], ?_, by rw [hside, hOs _ h2]⟩
  rw [hside, coe_isoField_dS hε hp]
  obtain ⟨c, hc, h6⟩ := minkB_arcPt (p := C.pt) (Δ.tpMk_vlift_ne z.1) h4 h5
    (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hp)).2.2.2
  exact sign_eq_of_eq_mul hc h6

/-- **The order on the developed `ε`-line of `p`**: near `0`, `[cos t p + sin t w]` is before `p` if `w` has the
past `ε`-direction, after `p` if it has the future one. -/
theorem eventually_order {p : HS 2} (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : tpMk p w ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (dirOf p w = dirOf p (-isoDir ε (p : 𝕄)) → DSLe (arcPt p w t) p ∧ arcPt p w t ≠ p) ∧
      (dirOf p w = dirOf p (isoDir ε (p : 𝕄)) → DSLe p (arcPt p w t) ∧ p ≠ arcPt p w t) := by
  have key : ∀ {b a : ℝ}, w = b • isoDir ε (p : 𝕄) + a • (p : 𝕄) → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ s, arcPt p w t = isoCurve ε p s ∧ (b < 0 → s < 0) ∧ (0 < b → 0 < s) := by
    intro b a hba
    have hc : Continuous fun t => Real.cos t + a * Real.sin t := by fun_prop
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < Real.cos t + a * Real.sin t :=
      nhdsWithin_le_nhds (hc.continuousAt.eventually (lt_mem_nhds (by simp)))
    filter_upwards [hev, Ioo_mem_nhdsGT Real.pi_pos] with t h1 h2
    have hs := Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2
    exact ⟨_, arcPt_eq_isoCurve hε hp hba h1, fun hb => div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hb hs) h1,
      fun hb => div_pos (mul_pos hb hs) h1⟩
  have h0 := isoCurve_zero ε p
  have hinj := isoCurve_injective hε hp
  refine (eventually_imp_distrib_left.2 fun h => ?_).and (eventually_imp_distrib_left.2 fun h => ?_)
  · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq_neg hε hp hw h
    filter_upwards [key hba] with t ⟨s, h1, h2, _⟩
    rw [h1]
    refine ⟨?_, fun h3 => (h2 hb).ne (hinj (h3.trans h0.symm))⟩
    have := (dsLe_isoCurve_iff hε hp).2 (h2 hb).le
    rwa [h0] at this
  · obtain ⟨b, a, hb, hba⟩ := exists_eq_isoDir_add_of_dirOf_eq hε hp hw h
    filter_upwards [key hba] with t ⟨s, h1, _, h2⟩
    rw [h1]
    refine ⟨?_, fun h3 => (h2 hb).ne (hinj (h0.trans h3))⟩
    have := (dsLe_isoCurve_iff hε hp).2 (h2 hb).le
    rwa [h0] at this

/-- The two passages beside `p̄` in a flow box, by the sign `τ` of the side just after the past `ε`-direction, for
the data of `exists_half_turns`: `g₂ g₁⁻¹` on the side `τ`, `g₂ ρ g₁⁻¹` on the side `−τ`, `ρ` the holonomy. -/
theorem susp_passage_core (Δ : C.DevData) (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter) {s₁ s₂ δ : ℝ}
    {τ : SignType} (hτ : τ = 1 ∨ τ = -1) (h12 : s₁ < s₂) (h21 : s₂ < s₁ + 1)
    (hd₁ : Δ.d s₁ = dirOf C.pt (-isoDir ε (C.pt : 𝕄))) (hd₂ : Δ.d s₂ = dirOf C.pt (isoDir ε (C.pt : 𝕄)))
    (hnear : ∀ᶠ s in 𝓝 s₁, (s₁ < s →
        SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) = τ) ∧
      (s < s₁ → SignType.sign (Causal.Flat.minkB (Δ.vlift s) (isoDir ε (C.pt : 𝕄))) = -τ))
    (hr : Δ.IsApexRadius (-ε) (neg_sq_eq_one hε) s₁ δ) :
    ∀ H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ),
    IsFlowBox Δ.suspStructure ε C.apexNorth H → H.source ⊆ {x : BiSusp L | BiSusp.ht x < δ} → ∀ η > 0,
      ∃ z₁ ∈ H.source, ∃ z₂ ∈ H.source, (-η < (H z₁).1 ∧ (H z₁).1 < 0 ∧ (H z₁).2 = 0) ∧
        (0 < (H z₂).1 ∧ (H z₂).1 < η ∧ (H z₂).2 = 0) ∧
        ∀ e₁ ∈ Δ.suspStructure.atlas, z₁ ∈ e₁.source → ∀ e₂ ∈ Δ.suspStructure.atlas, z₂ ∈ e₂.source →
          ∃ g₁ g₂ : Causal.Flat.lorentz 2, g₁ • isoField ε C.pt = isoField ε (e₁ z₁) ∧
            (DSLe (e₁ z₁) (g₁ • C.pt) ∧ e₁ z₁ ≠ g₁ • C.pt) ∧
            (DSLe (g₂ • C.pt) (e₂ z₂) ∧ g₂ • C.pt ≠ e₂ z₂) ∧
            PassBy (Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source)) ε τ e₁ z₁ e₂ z₂
              (g₂ * g₁⁻¹) ∧
            PassBy (Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source)) ε (-τ) e₁ z₁ e₂ z₂
              (g₂ * (Δ.hol : Causal.Flat.lorentz 2) * g₁⁻¹) := by
  have hη : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  have hfix₁ : ∀ A : GammaP C.pt, A • dirOf C.pt (-isoDir ε (C.pt : 𝕄)) = _ :=
    smul_eq_of_mem_isoLinkDirs hε hp (Or.inr rfl)
  have hfix₂ : ∀ A : GammaP C.pt, A • dirOf C.pt (isoDir ε (C.pt : 𝕄)) = _ :=
    smul_eq_of_mem_isoLinkDirs hε hp (Or.inl rfl)
  have hσ₁ : Δ.E s₁ ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) := by
    have : s₁ ∈ Δ.d ⁻¹' {dirOf C.pt (-isoDir ε (C.pt : 𝕄))} := hd₁
    rwa [Δ.dev.preimage_chartFiber hfix₁] at this
  have hσ₂ : Δ.E s₂ ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) := by
    have : s₂ ∈ Δ.d ⁻¹' {dirOf C.pt (isoDir ε (C.pt : 𝕄))} := hd₂
    rwa [Δ.dev.preimage_chartFiber hfix₂] at this
  -- the neighbourhood of `p` where the side is read on the label
  obtain ⟨O, hOs, hOo, hpO⟩ := mem_nhds_iff.1 (inter_mem (HS.isOpen_deSitter.mem_nhds hp)
    (eventually_sign_label hε hp))
  have hOd : O ⊆ HS.piece 2 .deSitter := fun y hy => (hOs hy).1
  have hOs' := fun y (hy : y ∈ O) => (hOs hy).2
  set ρh : Causal.Flat.lorentz 2 := (Δ.hol : Causal.Flat.lorentz 2)
  have hhN : ρh • isoField ε C.pt = isoField ε C.pt := gammaP_smul_isoField hε hp _
  -- the four conditions on the heights
  have hread : ∀ s, Δ.d s ∈ isoLinkDirs ε C.pt → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      arcPt C.pt (Δ.vlift s) t ∈ O ∧ isoField ε (arcPt C.pt (Δ.vlift s) t) = isoField ε C.pt := by
    intro s hs
    have hc : ContinuousAt (fun t : ℝ => arcPt C.pt (Δ.vlift s) t) 0 :=
      continuousAt_arcPt_comp continuousAt_const continuousAt_id (Δ.tpMk_vlift_ne s)
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), arcPt C.pt (Δ.vlift s) t ∈ O :=
      nhdsWithin_le_nhds (hc.preimage_mem_nhds (by rw [arcPt_zero]; exact hOo.mem_nhds hpO))
    filter_upwards [h1, eventually_arcPt_mem_isoLeaf_iff hε hp (Δ.tpMk_vlift_ne s)] with t h2 h3
    refine ⟨h2, (mem_isoLeaf_iff hε hp (hOd h2)).1 (h3.2 ?_)⟩
    rw [Δ.dirOf_vlift]; exact hs
  intro H h hHδ η hη0
  have hsmall : ∀ σ : L, ∀ᶠ t in 𝓝[>] (0 : ℝ), |(H (radial σ t)).1| < η := fun σ => by
    have h1 : Tendsto (radial σ) (𝓝 0) (𝓝 C.apexNorth) := radial_zero C σ ▸ (continuous_radial σ).tendsto 0
    have h2 : Tendsto (fun t => |(H (radial σ t)).1|) (𝓝 0) (𝓝 0) := by
      have h3 : Tendsto (fun t => |(H (radial σ t)).1|) (𝓝 0) (𝓝 |(0 : ℝ)|) :=
        ((continuous_abs.comp continuous_fst).tendsto ((0, 0) : ℝ × ℝ)).comp
        (h.center ▸ (H.continuousAt h.mem).tendsto.comp h1)
      rwa [abs_zero] at h3
    exact nhdsWithin_le_nhds (h2.eventually (gt_mem_nhds hη0))
  have hpick : ∀ s, Δ.d s ∈ isoLinkDirs ε C.pt → ∃ t : Icc (0 : ℝ) Real.pi, 0 < (t : ℝ) ∧
      (t : ℝ) < Real.pi ∧ (t : ℝ) < δ ∧ arcPt C.pt (Δ.vlift s) t ∈ O ∧
      isoField ε (arcPt C.pt (Δ.vlift s) t) = isoField ε C.pt ∧ BiSusp.mk (Δ.E s) t ∈ H.source ∧
      |(H (BiSusp.mk (Δ.E s) t)).1| < η ∧
      (Δ.E s ∈ C.chartFiber (dirOf C.pt (-isoDir ε (C.pt : 𝕄))) →
        (H (BiSusp.mk (Δ.E s) t)).1 < 0 ∧ (H (BiSusp.mk (Δ.E s) t)).2 = 0) ∧
      (Δ.E s ∈ C.chartFiber (dirOf C.pt (isoDir ε (C.pt : 𝕄))) →
        0 < (H (BiSusp.mk (Δ.E s) t)).1 ∧ (H (BiSusp.mk (Δ.E s) t)).2 = 0) ∧
      (Δ.d s = dirOf C.pt (-isoDir ε (C.pt : 𝕄)) →
        DSLe (arcPt C.pt (Δ.vlift s) t) C.pt ∧ arcPt C.pt (Δ.vlift s) t ≠ C.pt) ∧
      (Δ.d s = dirOf C.pt (isoDir ε (C.pt : 𝕄)) →
        DSLe C.pt (arcPt C.pt (Δ.vlift s) t) ∧ C.pt ≠ arcPt C.pt (Δ.vlift s) t) := by
    intro s hs
    have hord := eventually_order hε hp (Δ.tpMk_vlift_ne s)
    rw [Δ.dirOf_vlift] at hord
    obtain ⟨t, h1, h2, h3, h4, h5⟩ := ((hread s hs).and ((eventually_axis hp hε h (Δ.E s)).and
      ((hsmall (Δ.E s)).and ((show ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (min δ Real.pi) from
        Ioo_mem_nhdsGT (lt_min hr.pos Real.pi_pos)).and hord)))).exists
    have hπ := h4.2.trans_le (min_le_right _ _)
    rw [radial_of_mem ⟨h4.1.le, hπ.le⟩] at h2 h3
    exact ⟨⟨t, h4.1.le, hπ.le⟩, h4.1, hπ, h4.2.trans_le (min_le_left _ _), h1.1, h1.2, h2.1, h3, h2.2.1,
      h2.2.2, h5.1, h5.2⟩
  obtain ⟨t₁, a1, a2, a3, a4, a5, a6, a7, a8, -, a11, -⟩ := hpick s₁ (by rw [hd₁]; exact Or.inr rfl)
  obtain ⟨t₂, b1, b2, b3, b4, b5, b6, b7, -, b9, -, b11⟩ := hpick s₂ (by rw [hd₂]; exact Or.inl rfl)
  obtain ⟨a9, a10⟩ := a8 hσ₁
  obtain ⟨b9, b10⟩ := b9 hσ₂
  set z₁ := BiSusp.mk (Δ.E s₁) t₁ with hz₁
  set z₂ := BiSusp.mk (Δ.E s₂) t₂ with hz₂
  refine ⟨z₁, a6, z₂, b6, ⟨(abs_lt.1 a7).1, a9, a10⟩, ⟨b9, (abs_lt.1 b7).2, b10⟩, ?_⟩
  intro e₁ he₁ hze₁ e₂ he₂ hze₂
  obtain ⟨g₁, hg₁, hge₁, hev₁⟩ := exists_reading_chart (Δ := Δ) hε hOo hOd hp hOs' a1 a2 a4 a5 he₁ hze₁
  obtain ⟨g₂, hg₂, hge₂, hev₂⟩ := exists_reading_chart (Δ := Δ) hε hOo hOd hp hOs' b1 b2 b4 b5 he₂ hze₂
  set lab : BiSusp L → HS 2 := fun x => (Δ.periodLabel (-ε) hη s₁ δ x : HS 2) with hlab
  have hht : ∀ {s : ℝ} {t : Icc (0 : ℝ) Real.pi}, (t : ℝ) < δ →
      ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, t), (z.2 : ℝ) < δ := fun ht =>
    (continuous_subtype_val.comp continuous_snd).continuousAt.eventually (gt_mem_nhds ht)
  -- near `z₁`
  have hN₁ : ∀ᶠ x in 𝓝 z₁, (side ε e₁ z₁ x = τ → isoField ε (e₁ x) = g₁ • lab x) ∧
      (side ε e₁ z₁ x = -τ → ρh • g₁⁻¹ • isoField ε (e₁ x) = lab x) ∧
      side ε e₁ z₁ x = -SignType.sign (Causal.Flat.minkB (lab x : 𝕄) (C.pt : 𝕄)) := by
    refine Δ.eventually_mk_of_eventually a1 a2 ?_
    have hs : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s₁, t₁), z.1 ∈ Ioo (s₁ - 1) (s₁ + 1) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hev₁, hht a3, hs, (continuous_fst.continuousAt (x := (s₁, t₁))).eventually hnear]
      with z h1 h2 h3 h4
    obtain ⟨-, h5, h6, h7⟩ := h1
    obtain ⟨p1, p2⟩ := periodLabel_near (Δ := Δ) hε hr h2.le (s := z.1)
    have hτ0 : τ ≠ -τ := by rcases hτ with rfl | rfl <;> decide
    rcases lt_trichotomy z.1 s₁ with hz | hz | hz
    · have h8 := h4.2 hz
      have h9 : lab (BiSusp.mk (Δ.E z.1) z.2) = _ := p2 ⟨h3.1.le, hz⟩
      rw [← h6] at h8
      refine ⟨fun h => absurd (h.symm.trans h8) hτ0, fun _ => ?_, ?_⟩
      · rw [h9, h5, inv_smul_smul]
      · rw [h7, h9]
        have h10 := sign_minkB_smul ρh (isoField ε (arcPt C.pt (Δ.vlift z.1) z.2)) C.pt
        rw [show ρh • C.pt = C.pt from gammaP_smul_pt Δ.hol] at h10
        rw [h10]
    · have h9 : lab (BiSusp.mk (Δ.E z.1) z.2) = _ := p1 ⟨hz.ge, by rw [hz]; linarith⟩
      have h8 : side ε e₁ z₁ (BiSusp.mk (Δ.E z.1) z.2) = 0 := by
        rw [h6, hz]
        obtain ⟨c, hc, h10⟩ := exists_pos_minkB _ _ (Δ.tpMk_vlift_ne s₁) (tpMk_neg_isoDir_ne_zero hε hp)
          ((Δ.dirOf_vlift s₁).trans hd₁)
        have hNn := isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hp)
        rw [h10 _ hNn.2.2.2, Causal.Flat.minkB_neg_left, ← Causal.Flat.minkQ_eq_minkB, hNn.2.1, neg_zero,
          mul_zero, sign_zero]
      refine ⟨fun h => ?_, fun h => ?_, by rw [h7, h9]⟩
      · rw [h8] at h; rcases hτ with rfl | rfl <;> exact absurd h (by decide)
      · rw [h8] at h; rcases hτ with rfl | rfl <;> exact absurd h (by decide)
    · have h8 := h4.1 hz
      have h9 : lab (BiSusp.mk (Δ.E z.1) z.2) = _ := p1 ⟨hz.le, h3.2⟩
      rw [← h6] at h8
      exact ⟨fun _ => by rw [h9, h5], fun h => absurd (h8.symm.trans h) hτ0, by rw [h7, h9]⟩
  -- near `z₂`
  have hN₂ : ∀ᶠ x in 𝓝 z₂, x ∈ e₂.source ∧ isoField ε (e₂ x) = g₂ • lab x ∧
      side ε e₂ z₂ x = -SignType.sign (Causal.Flat.minkB (lab x : 𝕄) (C.pt : 𝕄)) := by
    refine Δ.eventually_mk_of_eventually b1 b2 ?_
    have hs : ∀ᶠ z : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s₂, t₂), z.1 ∈ Ioo s₁ (s₁ + 1) :=
      continuous_fst.continuousAt.preimage_mem_nhds (Ioo_mem_nhds h12 h21)
    filter_upwards [hev₂, hht b3, hs] with z h1 h2 h3
    obtain ⟨h4, h5, -, h7⟩ := h1
    have h9 : lab (BiSusp.mk (Δ.E z.1) z.2) = _ :=
      (periodLabel_near (Δ := Δ) hε hr h2.le (s := z.1)).1 ⟨h3.1.le, h3.2⟩
    exact ⟨h4, by rw [h9, h5], by rw [h7, h9]⟩
  -- the label is constant along the chains
  have hchain : ∀ {x y}, Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source) x y →
      lab y = lab x := by
    have base : ∀ {x y}, Δ.suspStructure.IsoFutArcIn ε H.source x y → lab y = lab x := fun {x y} h1 => by
      simp only [lab]
      rw [periodLabel_eq_of_isoFutArcIn hr hHδ (by rw [neg_neg]; exact h1)]
    intro x y hxy
    induction hxy with
    | single h1 => exact base h1
    | tail _ h1 ih => exact (base h1).trans ih
  have hlab₁ : lab z₁ = isoField ε C.pt := by
    rw [← a5]; exact (periodLabel_near (Δ := Δ) hε hr a3.le).1 ⟨le_rfl, by linarith⟩
  have hside0 : -SignType.sign (Causal.Flat.minkB (lab z₁ : 𝕄) (C.pt : 𝕄)) = 0 := by
    rw [hlab₁, coe_isoField_dS hε hp, Causal.Flat.minkB_comm,
      (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hp)).2.2.2, sign_zero, neg_zero]
  -- the passage
  have hT₂ : ∀ {b : ℝ}, -1 < b → b < 1 → ((H z₂).1, b) ∈ H.target := fun h1 h2 =>
    h.mem_target.2 ⟨(h.mem_target.1 (H.map_source b6)).1, h1, h2⟩
  have pass : ∀ V ∈ 𝓝 z₂, ∀ᶠ q in 𝓝 z₁, side ε e₁ z₁ q ≠ 0 → ∃ q' ∈ V,
      Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source) q q' ∧ q' ∈ e₂.source ∧
        isoField ε (e₂ q') = g₂ • lab q ∧ side ε e₂ z₂ q' = side ε e₁ z₁ q := by
    intro V hV
    set F : BiSusp L → BiSusp L := fun q => H.symm ((H z₂).1, (H q).2) with hF
    have hF0 : F z₁ = z₂ := by
      have h0 : ((H z₂).1, (H z₁).2) = H z₂ := Prod.ext rfl (a10.trans b10.symm)
      show H.symm ((H z₂).1, (H z₁).2) = z₂
      rw [h0, H.left_inv b6]
    have hFc : ContinuousAt F z₁ := by
      have h0 : ((H z₂).1, (H z₁).2) ∈ H.target := by rw [a10]; exact hT₂ (by norm_num) (by norm_num)
      exact ContinuousAt.comp (g := H.symm) (f := fun q => ((H z₂).1, (H q).2)) (H.continuousAt_symm h0)
        (continuousAt_const.prodMk (continuous_snd.continuousAt.comp (H.continuousAt a6)))
    have hneg : ∀ᶠ q in 𝓝 z₁, (H q).1 < 0 :=
      (continuous_fst.continuousAt.comp (H.continuousAt a6)).eventually (gt_mem_nhds a9)
    filter_upwards [hFc.eventually (by rw [hF0]; exact inter_mem hV hN₂), hneg,
      H.open_source.mem_nhds a6, hN₁] with q h1 h2 h3 h4 h5
    have hbT := (h.mem_target.1 (H.map_source h3)).2
    have hFT := hT₂ hbT.1 hbT.2
    have hHF : H (F q) = ((H z₂).1, (H q).2) := H.right_inv hFT
    -- `q` is not on the plaque of `p̄`
    have hb : (H q).2 ≠ 0 := by
      intro hb
      have hpos := mul_pos_of_neg_of_neg h2 a9
      have hll : lab q = lab z₁ := by
        rcases le_total (H q).1 (H z₁).1 with hle | hle
        · exact (hchain (h.chain hε h3 a6 (a10.trans hb.symm) hle (Or.inr hpos))).symm
        · exact hchain (h.chain hε a6 h3 (hb.trans a10.symm) hle (Or.inr (by rwa [mul_comm])))
      exact h5 (by rw [h4.2.2, hll, hside0])
    have hc := h.chain hε h3 (show F q ∈ H.source from H.map_target hFT) (by rw [hHF]) (by rw [hHF]; exact (h2.trans b9).le)
      (Or.inl hb)
    have hl := hchain hc
    exact ⟨F q, h1.1, hc, h1.2.1, by rw [h1.2.2.1]; exact congrArg _ hl, by
      rw [h1.2.2.2, h4.2.2]; exact congrArg _ (by rw [show lab (F q) = lab q from hl])⟩
  have hgz : (g₂ * g₁⁻¹) • isoField ε (e₁ z₁) = isoField ε (e₂ z₂) := by
    rw [hg₁, hg₂, mul_smul, inv_smul_smul]
  have hτ1 : τ ≠ 0 := by rcases hτ with rfl | rfl <;> decide
  obtain ⟨o1, o2⟩ := a11 hd₁
  obtain ⟨o3, o4⟩ := b11 hd₂
  refine ⟨g₁, g₂, hg₁.symm, ⟨by rw [hge₁]; exact (dsLe_smul_iff g₁).2 o1, by
      rw [hge₁]; exact fun h => o2 (MulAction.injective g₁ h)⟩, ⟨by rw [hge₂]; exact (dsLe_smul_iff g₂).2 o3, by
      rw [hge₂]; exact fun h => o4 (MulAction.injective g₂ h)⟩, ⟨hgz, fun V hV => ?_⟩, ?_, fun V hV => ?_⟩
  · filter_upwards [pass V hV, hN₁] with q h1 h2 hs
    obtain ⟨q', c1, c2, c3, c4, c5⟩ := h1 (by rw [hs]; exact hτ1)
    exact ⟨q', c1, c2, c3, by rw [c4, h2.1 hs, mul_smul, inv_smul_smul], c5.trans hs⟩
  · rw [hg₁, hg₂, mul_smul, inv_smul_smul, mul_smul, hhN]
  · filter_upwards [pass V hV, hN₁] with q h1 h2 hs
    obtain ⟨q', c1, c2, c3, c4, c5⟩ := h1 (by rw [hs]; rcases hτ with rfl | rfl <;> decide)
    exact ⟨q', c1, c2, c3, by rw [c4, ← h2.2.1 hs, mul_smul, mul_smul], c5.trans hs⟩

/-- **The passage beside `p̄` in the suspension.** `C` of degree `2` at `p ∈ dS²`, `Δ` developing data. There
are `ρ ∈ Γ_p`, `ρ N = c N` on the null vector `N` of the `ε`-line of `p`, and a neighbourhood `V` of `p̄` such
that in any flow box `H` of `p̄` inside `V` there are, as near `p̄` as one likes, `z₁ = (a, 0)`, `a < 0` and
`z₂ = (a′, 0)`, `a′ > 0`, with, in all charts at `z₁`, `z₂`, passages `G₋` on the past side and `G₊` on the
future side, along chains of arcs inside the box, `G₋⁻¹ G₊` being conjugate to `ρ` by `g`; `g • p` is after the
reading of `z₁`, and `G₋ • g • p = G₊ • g • p` is before that of `z₂`. -/
theorem susp_passage (Δ : C.DevData) (hε : ε ^ 2 = 1) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) :
    ∃ (ρ : GammaP C.pt) (c : ℝ), 0 < c ∧
      ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (C.pt : 𝕄)) = c • isoDir ε (C.pt : 𝕄) ∧
      (C.linkType = .trivialHolonomy 2 → c = 1) ∧
      (C.IsPositiveGlue → C.linkType ≠ .trivialHolonomy 2 → 1 < c) ∧ (¬ C.IsPositiveGlue → c < 1) ∧
      ∃ V ∈ 𝓝 C.apexNorth, ∀ H : OpenPartialHomeomorph (BiSusp L) (ℝ × ℝ),
        IsFlowBox Δ.suspStructure ε C.apexNorth H → H.source ⊆ V → ∀ η > 0,
          ∃ z₁ ∈ H.source, ∃ z₂ ∈ H.source, (-η < (H z₁).1 ∧ (H z₁).1 < 0 ∧ (H z₁).2 = 0) ∧
            (0 < (H z₂).1 ∧ (H z₂).1 < η ∧ (H z₂).2 = 0) ∧
            ∀ e₁ ∈ Δ.suspStructure.atlas, z₁ ∈ e₁.source → ∀ e₂ ∈ Δ.suspStructure.atlas, z₂ ∈ e₂.source →
              ∃ Gm Gp g : Causal.Flat.lorentz 2, Gm⁻¹ * Gp = g * ρ * g⁻¹ ∧
                g • isoField ε C.pt = isoField ε (e₁ z₁) ∧
                (DSLe (e₁ z₁) (g • C.pt) ∧ e₁ z₁ ≠ g • C.pt) ∧ Gm • g • C.pt = Gp • g • C.pt ∧
                (DSLe (Gm • g • C.pt) (e₂ z₂) ∧ Gm • g • C.pt ≠ e₂ z₂) ∧
                PassBy (Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source)) ε 1 e₁ z₁ e₂ z₂ Gm ∧
                PassBy (Relation.TransGen (Δ.suspStructure.IsoFutArcIn ε H.source)) ε (-1) e₁ z₁ e₂ z₂ Gp := by
  have hη : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨s₁, s₂, k, τ, hτ, h12, h21, hd₁, hd₂, hk, hkN, hnear, hT, hP, hQ⟩ := exists_half_turns Δ hε hp hdeg
  have hseam : Δ.IsSeam (-ε) s₁ := by
    show Δ.d s₁ ∈ isoLinkDirs (- -ε) C.pt
    rw [neg_neg, hd₁]; exact Or.inr rfl
  obtain ⟨δ, -, hr⟩ := exists_isApexRadius (Δ := Δ) hη hp hseam one_pos
  have hVδ : {x : BiSusp L | BiSusp.ht x < δ} ∈ 𝓝 C.apexNorth :=
    (isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds hr.pos
  set ρh : Causal.Flat.lorentz 2 := (Δ.hol : Causal.Flat.lorentz 2) with hρh
  have main := susp_passage_core Δ hε hp hτ h12 h21 hd₁ hd₂ hnear hr
  rcases hτ with rfl | rfl
  · refine ⟨Δ.hol, k, hk, hkN, hT, fun h1 h2 => ?_, fun h1 => ?_, _, hVδ, fun H h hH η hη0 => ?_⟩
    · have := sign_eq_one_iff.1 (hP h1 h2); linarith
    · have := sign_eq_neg_one_iff.1 (hQ h1); linarith
    · obtain ⟨z₁, h1, z₂, h2, h3, h4, h5⟩ := main H h hH η hη0
      refine ⟨z₁, h1, z₂, h2, h3, h4, fun e₁ he₁ hz₁ e₂ he₂ hz₂ => ?_⟩
      obtain ⟨g₁, g₂, h6, o1, o2, h7, h8⟩ := h5 e₁ he₁ hz₁ e₂ he₂ hz₂
      have hpt : ρh • C.pt = C.pt := gammaP_smul_pt Δ.hol
      have u1 : (g₂ * g₁⁻¹) • g₁ • C.pt = g₂ • C.pt := by rw [mul_smul, inv_smul_smul]
      have u2 : (g₂ * ρh * g₁⁻¹) • g₁ • C.pt = g₂ • C.pt := by rw [mul_smul, inv_smul_smul, mul_smul, hpt]
      refine ⟨_, _, g₁, ?_, h6, o1, u1.trans u2.symm, u1.symm ▸ o2, h7, h8⟩
      show _ = g₁ * ρh * g₁⁻¹
      group
  · have hkN' : ((Δ.hol⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2).1 (isoDir ε (C.pt : 𝕄)) =
        k⁻¹ • isoDir ε (C.pt : 𝕄) := by
      have := gammaP_coe_inv_apply Δ.hol (isoDir ε (C.pt : 𝕄))
      rw [hkN, map_smul] at this
      rw [eq_inv_smul_iff₀ hk.ne']
      exact this
    refine ⟨Δ.hol⁻¹, k⁻¹, inv_pos.2 hk, hkN', fun h => by rw [hT h, inv_one], fun h1 h2 => ?_, fun h1 => ?_,
      _, hVδ, fun H h hH η hη0 => ?_⟩
    · have := sign_eq_neg_one_iff.1 (hP h1 h2)
      exact (one_lt_inv₀ hk).2 (by linarith)
    · have := sign_eq_one_iff.1 ((hQ h1).trans (neg_neg 1))
      exact inv_lt_one_of_one_lt₀ (by linarith)
    · obtain ⟨z₁, h1, z₂, h2, h3, h4, h5⟩ := main H h hH η hη0
      refine ⟨z₁, h1, z₂, h2, h3, h4, fun e₁ he₁ hz₁ e₂ he₂ hz₂ => ?_⟩
      obtain ⟨g₁, g₂, h6, o1, o2, h7, h8⟩ := h5 e₁ he₁ hz₁ e₂ he₂ hz₂
      have hpt : ρh • C.pt = C.pt := gammaP_smul_pt Δ.hol
      have u1 : (g₂ * g₁⁻¹) • g₁ • C.pt = g₂ • C.pt := by rw [mul_smul, inv_smul_smul]
      have u2 : (g₂ * ρh * g₁⁻¹) • g₁ • C.pt = g₂ • C.pt := by rw [mul_smul, inv_smul_smul, mul_smul, hpt]
      rw [neg_neg] at h8
      refine ⟨_, _, g₁, ?_, h6, o1, u2.trans u1.symm, u2.symm ▸ o2, h8, h7⟩
      show _ = g₁ * ρh⁻¹ * g₁⁻¹
      group

end Label

/-! ## 5. The passage at a point of any structure -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ}

/-- The factor of an element of `Γ_p` on the null vector at `p`, after a conjugation that carries this null
direction to `n`. -/
theorem factor_conj {p n : HS 2} (hε : ε ^ 2 = 1) (hp : p ∈ HS.piece 2 .deSitter) {ρ : GammaP p} {c : ℝ}
    (hρ : ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (p : 𝕄)) = c • isoDir ε (p : 𝕄))
    {k : Causal.Flat.lorentz 2} (hk : k • isoField ε p = n) :
    ((k * ρ * k⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄) = c • (n : 𝕄) := by
  obtain ⟨a, ha, h1⟩ := HS.exists_coe_smul k (isoField ε p)
  rw [hk, coe_isoField_dS hε hp] at h1
  have h2 : ((k⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((k : 𝕄 ≃ₗ[ℝ] 𝕄) (isoDir ε (p : 𝕄))) =
      isoDir ε (p : 𝕄) := LinearEquiv.symm_apply_apply (k : 𝕄 ≃ₗ[ℝ] 𝕄) _
  show (k : 𝕄 ≃ₗ[ℝ] 𝕄) (((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
    (((k⁻¹ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (n : 𝕄))) = _
  rw [h1, map_smul, h2, map_smul, hρ, map_smul, map_smul, smul_comm]

/-- An element of `Γ_p ∖ {1}`, `p ∈ dS²`, is hyperbolic. -/
theorem isHyperbolic_of_ne_one {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) {ρ : GammaP p} (hρ : ρ ≠ 1) :
    Causal.Flat.IsHyperbolic ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) := by
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hp ρ
  have hζ : ζ ≠ 0 := by rintro rfl; exact hρ (GammaP.dsBoost_zero hp)
  exact Causal.Flat.isHyperbolic_boost (GammaP.dsFrame hp).1 (GammaP.dsFrame hp).2.1 (GammaP.dsFrame hp).2.2.1 hζ

/-- **The passage beside a space-like point of degree `2`**, `PassBy` form. -/
theorem exists_passBy {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {x q₁ q₂ : M}
    {e₁ e₂ : OpenPartialHomeomorph M (HS 2)} (hx : A.IsApexLink x C) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) (hε : ε ^ 2 = 1) (hq₁ : FutureEnd A ε q₁ x) (hq₂ : PastEnd A ε q₂ x)
    (he₁ : e₁ ∈ A.atlas) (hqe₁ : q₁ ∈ e₁.source) (he₂ : e₂ ∈ A.atlas) (hqe₂ : q₂ ∈ e₂.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ),
      PassBy (A.IsoFutLeafRel ε) ε 1 e₁ q₁ e₂ q₂ Gm ∧ PassBy (A.IsoFutLeafRel ε) ε (-1) e₁ q₁ e₂ q₂ Gp ∧
      0 < c ∧ ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e₁ q₁) : HS 2) =
        c • ((isoField ε (e₁ q₁) : HS 2) : 𝕄) ∧
      (∃ σ ∈ isoLeaf ε (e₁ q₁), (DSLe (e₁ q₁) σ ∧ e₁ q₁ ≠ σ) ∧ Gm • σ = Gp • σ ∧
        DSLe (Gm • σ) (e₂ q₂) ∧ Gm • σ ≠ e₂ q₂) ∧
      (C.linkType = .trivialHolonomy 2 → c = 1 ∧ Gm = Gp) ∧
      (C.IsPositiveGlue → C.linkType ≠ .trivialHolonomy 2 → 1 < c) ∧ (¬ C.IsPositiveGlue → c < 1) ∧
      (C.linkType ≠ .trivialHolonomy 2 →
        Causal.Flat.IsHyperbolic ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) := by
  have hxd := LeafSink.notMem_regDeSitter_of_isApexLink hx
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := hx
  haveI := C.nonempty
  have hN : φ x = C.apexNorth := by
    rw [BiSusp.eq_north_of_ht h0]
    exact (BiSusp.eq_north_of_ht (x := C.apexNorth) rfl).symm
  obtain ⟨ρ, c, hc, hρ, hT, hP, hQ, V, hV, hpass⟩ := susp_passage Δ hε hp hdeg
  have hV' : V ∩ φ.target ∈ 𝓝 C.apexNorth :=
    inter_mem hV (hN ▸ φ.open_target.mem_nhds (φ.map_source hxφ))
  obtain ⟨H, hH, hHV⟩ := exists_isFlowBox_susp (Δ := Δ) hε hp hdeg hV'
  have hS : H.source ⊆ φ.target := fun y hy => (hHV hy).2
  have hB : IsFlowBox A ε x (φ.trans H) := IsFlowBox.of_isIso hφ hε hxφ hxd (hN.symm ▸ hH) hS
  obtain ⟨y₁, hy₁, a1, b1, r₁⟩ := hB.exists_of_futureEnd hε hq₁
  obtain ⟨y₂, hy₂, a2, b2, r₂⟩ := hB.exists_of_pastEnd hε hq₂
  obtain ⟨z₁, hz₁, z₂, hz₂, ⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, hz⟩ := hpass H hH (fun y hy => (hHV hy).1)
    (min (-((φ.trans H) y₁).1) ((φ.trans H) y₂).1) (lt_min (neg_pos.2 a1) a2)
  have hη₁ := min_le_left (-((φ.trans H) y₁).1) ((φ.trans H) y₂).1
  have hη₂ := min_le_right (-((φ.trans H) y₁).1) ((φ.trans H) y₂).1
  -- the points `w₁`, `w₂` of the box in `M`
  have hw : ∀ {z}, z ∈ H.source → φ.symm z ∈ (φ.trans H).source ∧ φ (φ.symm z) = z ∧
      (φ.trans H) (φ.symm z) = H z := fun {z} hz => by
    have h1 := φ.right_inv (hS hz)
    refine ⟨⟨φ.map_target (hS hz), ?_⟩, h1, ?_⟩
    · show φ (φ.symm z) ∈ H.source
      rwa [h1]
    · show H (φ (φ.symm z)) = H z
      rw [h1]
  obtain ⟨m1, n1, l1⟩ := hw hz₁
  obtain ⟨m2, n2, l2⟩ := hw hz₂
  have r₁' : A.IsoFutLeafRel ε q₁ (φ.symm z₁) := by
    refine isoFutLeafRel_trans r₁ (isoFutLeafRel_of_chain (hB.chain hε hy₁ m1 ?_ ?_ ?_))
    · rw [l1, c3, b1]
    · rw [l1]; linarith
    · rw [l1]; exact Or.inr (mul_pos_of_neg_of_neg a1 c2)
  have r₂' : A.IsoFutLeafRel ε (φ.symm z₂) q₂ := by
    refine isoFutLeafRel_trans (isoFutLeafRel_of_chain (hB.chain hε m2 hy₂ ?_ ?_ ?_)) r₂
    · rw [l2, d3, b2]
    · rw [l2]; linarith
    · rw [l2]; exact Or.inr (mul_pos d1 a2)
  have hd₁ := (isoLeafRel_regDeSitter hε r₁'.isoLeafRel).2
  have hd₂ := (isoLeafRel_regDeSitter hε r₂'.isoLeafRel).1
  obtain ⟨f₁, hf₁, hwf₁, -⟩ := id hd₁
  obtain ⟨f₂, hf₂, hwf₂, -⟩ := id hd₂
  have hcne : ∀ z ∈ H.source, (H z).1 ≠ 0 → z ≠ C.apexNorth := fun z _ h1 h2 => by
    rw [h2, hH.center] at h1; exact h1 rfl
  obtain ⟨k₁, hk₁, hzk₁, -⟩ := hH.reg z₁ hz₁ (hcne z₁ hz₁ c2.ne)
  obtain ⟨k₂, hk₂, hzk₂, -⟩ := hH.reg z₂ hz₂ (hcne z₂ hz₂ d1.ne')
  obtain ⟨Gm, Gp, g, hg1, hg2, ⟨o1, o2⟩, o3, ⟨o4, o5⟩, pm, pp⟩ := hz k₁ hk₁ hzk₁ k₂ hk₂ hzk₂
  obtain ⟨g₀, g₀', hg₀, hge₀, hge₀', htr⟩ := exists_passBy_of_isIso (y := φ.symm z₁) (y' := φ.symm z₂) hφ hε m1.1 m2.1
    hd₁ hd₂ hf₁ hwf₁ hf₂ hwf₂ hk₁ (n1.symm ▸ hzk₁) hk₂ (n2.symm ▸ hzk₂) hS
  rw [n1] at hg₀ hge₀ htr
  rw [n2] at hge₀' htr
  obtain ⟨T₁, hTe₁, hT₁⟩ := exists_passBy_leaf hε r₁' he₁ hqe₁ hf₁ hwf₁
  obtain ⟨T₂, hTe₂, hT₂⟩ := exists_passBy_leaf hε r₂' hf₂ hwf₂ he₂ hqe₂
  have htrans : ∀ a b c, A.IsoFutLeafRel ε a b → A.IsoFutLeafRel ε b c → A.IsoFutLeafRel ε a c :=
    fun _ _ _ h₁ h₂ => isoFutLeafRel_trans h₁ h₂
  set k : Causal.Flat.lorentz 2 := (g₀ * T₁)⁻¹ * g with hk
  have hkN : k • isoField ε C.pt = isoField ε (e₁ q₁) := by
    rw [hk, mul_smul, hg2, inv_smul_eq_iff, mul_smul, (hT₁ 1).1, hg₀]
  have hconj : (T₂ * (g₀' * Gm * g₀ * T₁))⁻¹ * (T₂ * (g₀' * Gp * g₀ * T₁)) = k * ρ * k⁻¹ := by
    have : (T₂ * (g₀' * Gm * g₀ * T₁))⁻¹ * (T₂ * (g₀' * Gp * g₀ * T₁)) =
        (g₀ * T₁)⁻¹ * (Gm⁻¹ * Gp) * (g₀ * T₁) := by group
    rw [this, hg1, hk]; group
  refine ⟨T₂ * (g₀' * Gm * g₀ * T₁), T₂ * (g₀' * Gp * g₀ * T₁), c,
    ((hT₁ 1).trans htrans (htr 1 Gm pm)).trans htrans (hT₂ 1),
    ((hT₁ (-1)).trans htrans (htr (-1) Gp pp)).trans htrans (hT₂ (-1)), hc, ?_, ?_, fun ht => ⟨hT ht, ?_⟩, hP,
    hQ, fun ht => ?_⟩
  · rw [hconj]; exact factor_conj hε hp hρ hkN
  · -- `k • p` is the position of `x` developed from `q₁`
    have hkk : (g₀ * T₁) • k • C.pt = g • C.pt := by rw [hk, mul_smul _ g, smul_inv_smul]
    have hkd : k • C.pt ∈ HS.piece 2 .deSitter := (HS.smul_mem_piece_iff k).2 hp
    have e₁d := mem_dS he₁ (LeafExtended.mem_reg_of_futureEnd hε hq₁) hqe₁
    have hs : ∀ G : Causal.Flat.lorentz 2, (T₂ * (g₀' * G * g₀ * T₁)) • k • C.pt = T₂ • g₀' • G • g • C.pt :=
      fun G => by rw [← hkk]; simp only [mul_smul]
    refine ⟨k • C.pt, (mem_isoLeaf_iff hε e₁d hkd).2 (by rw [isoField_smul hε k hp, hkN]), ?_, ?_, ?_⟩
    · have h1 : DSLe ((g₀ * T₁) • e₁ q₁) (k₁ z₁) := by
        rw [mul_smul, ← hge₀]; exact (dsLe_smul_iff g₀).2 hTe₁
      have h2 := dsLe_ne_trans h1 o1 o2
      rw [← hkk, dsLe_smul_iff] at h2
      exact ⟨h2.1, fun h => h2.2 (by rw [← h])⟩
    · rw [hs, hs, o3]
    · rw [hs]
      have h1 : DSLe (T₂ • g₀' • k₂ z₂) (e₂ q₂) := by rw [hge₀']; exact hTe₂
      exact dsLe_ne_trans' ((dsLe_smul_iff T₂).2 ((dsLe_smul_iff g₀').2 o4))
        (fun h => o5 (MulAction.injective g₀' (MulAction.injective T₂ h))) h1
  · have hρ1 : ρ = 1 := eq_one_of_factor hε hp ρ (by rw [hρ, hT ht, one_smul])
    rw [hρ1, Subgroup.coe_one, mul_one, mul_inv_cancel] at hconj
    exact inv_mul_eq_one.1 hconj
  · have hρ1 : ρ ≠ 1 := by
      rintro rfl
      have hc1 : c = 1 := by
        have h1 : isoDir ε (C.pt : 𝕄) = c • isoDir ε (C.pt : 𝕄) := hρ
        have h2 := congrArg Prod.fst h1
        rw [Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at h2
        exact h2.symm
      by_cases hpos : C.IsPositiveGlue
      · exact absurd hc1 (hP hpos ht).ne'
      · exact absurd hc1 (hQ hpos).ne
    rw [hconj]
    exact (isHyperbolic_of_ne_one hp hρ1).conj k.2

end Main

/-! ## 6. The sides, by the arcs of the other foliation -/

section Sides

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {U : Set M} {y q w : M}
  {e : OpenPartialHomeomorph M (HS 2)}

/-- **`q` is in the past of the `ε`-leaf of `y`, along the `(−ε)`-arcs, inside `U`**: a future `(−ε)`-arc inside
`U` goes from `q` to another point `w`, and `w` is joined to `y` by a future `ε`-arc inside `U`, in one sense
or the other. -/
def PastSide (A : SingularHSStructure M) (ε : ℝ) (U : Set M) (y q : M) : Prop :=
  ∃ w, w ≠ q ∧ A.IsoFutArcIn (-ε) U q w ∧ (A.IsoFutArcIn ε U y w ∨ A.IsoFutArcIn ε U w y)

/-- **`q` is in the future of the `ε`-leaf of `y`, along the `(−ε)`-arcs, inside `U`.** -/
def FutureSide (A : SingularHSStructure M) (ε : ℝ) (U : Set M) (y q : M) : Prop :=
  ∃ w, w ≠ q ∧ A.IsoFutArcIn (-ε) U w q ∧ (A.IsoFutArcIn ε U y w ∨ A.IsoFutArcIn ε U w y)

/-- **An arc inside the source of a chart is read in this chart** as a piece of a leaf of `dS²`. -/
theorem read_in_chart (hε : ε ^ 2 = 1) (he : e ∈ A.atlas) (hU : U ⊆ e.source) (h : A.IsoFutArcIn ε U y w) :
    e y ∈ HS.piece 2 .deSitter ∧ e w ∈ isoLeaf ε (e y) ∧ DSLe (e y) (e w) := by
  obtain ⟨e₀, he₀, hd, c, a, b, hab, hc, rfl, rfl, hl, hle, hcU⟩ := h
  refine rel_of_local_Icc (R := fun u v => e u ∈ HS.piece 2 .deSitter ∧ e v ∈ isoLeaf ε (e u) ∧
    DSLe (e u) (e v)) (f := c) ?_ hab fun t ht => ?_
  · rintro p q r ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
    refine ⟨h1, ?_, dsLe_trans h3 h6⟩
    rwa [← isoLeaf_eq_of_mem hε h1 h2]
  · have hct := hl t ht
    have hreg : c t ∈ A.regDeSitter := ⟨e₀, he₀, hct.1, isoLeaf_subset_deSitter hε hd hct.2⟩
    obtain ⟨g, hg⟩ := A.exists_isoField_chart_change hε he₀ he hct.1 (hU (hcU ht)) hreg
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht) hg)
    refine ⟨δ, hδ, fun u hu v hv hut hvt huv => ?_⟩
    have h1 : e (c u) = g • e₀ (c u) := (hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hu⟩).1
    have h2 : e (c v) = g • e₀ (c v) := (hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hv⟩).1
    have hud := isoLeaf_subset_deSitter hε hd (hl u hu).2
    rw [h1, h2, dsLe_smul_iff, ← smul_isoLeaf hε g hud, isoLeaf_eq_of_mem hε hd (hl u hu).2]
    exact ⟨(HS.smul_mem_piece_iff g).2 hud, mem_image_of_mem _ (hl v hv).2, hle u hu v hv huv⟩

theorem coe_isoCurve (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ((isoCurve ε σ s : HS 2) : 𝕄) = k • ((σ : 𝕄) + s • isoDir ε (σ : 𝕄)) := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hw0 : (σ : 𝕄) + s • isoDir ε (σ : 𝕄) ≠ 0 := by
    intro h
    have := minkQ_add_smul_of_isIsoNull (isIsoNull_isoDir hε hq) s
    rw [h, Causal.Flat.minkQ_zero] at this; linarith
  exact ⟨_, inv_pos.2 (norm_pos_iff.2 hw0), coe_rayNormalize _ hw0⟩

/-- The sign of the side of a point of `dS²` moved along its `(−ε)`-line from a point of the `ε`-line of
reference. -/
theorem sign_cross (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    SignType.sign (Causal.Flat.minkB ((isoCurve (-ε) σ s : HS 2) : 𝕄) (isoDir ε (σ : 𝕄))) =
      -SignType.sign s := by
  obtain ⟨k, hk, h⟩ := coe_isoCurve (neg_sq_eq_one hε) hσ s
  refine sign_eq_neg_of_eq_neg_mul (c := k * -Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (isoDir (-ε) (σ : 𝕄)))
    (mul_pos hk (neg_pos.2 (minkB_isoDir_neg hε hσ))) ?_
  rw [h, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
    (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)).2.2.2,
    Causal.Flat.minkB_comm (isoDir (-ε) (σ : 𝕄))]
  ring

/-- **The side by arcs gives the side read in the chart**, for arcs inside the source of the chart. -/
theorem side_of_arcs (hε : ε ^ 2 = 1) (he : e ∈ A.atlas) (hU : U ⊆ e.source) :
    (PastSide A ε U y q → side ε e y q = 1) ∧ (FutureSide A ε U y q → side ε e y q = -1) := by
  have hε' := neg_sq_eq_one hε
  have hmem : ∀ {η : ℝ} {a b : M}, A.IsoFutArcIn η U a b → a ∈ U ∧ b ∈ U := by
    rintro η a b ⟨e₀, -, -, c, u, v, huv, -, rfl, rfl, -, -, hc⟩
    exact ⟨hc ⟨le_rfl, huv⟩, hc ⟨huv, le_rfl⟩⟩
  have hbase : ∀ {w}, (A.IsoFutArcIn ε U y w ∨ A.IsoFutArcIn ε U w y) →
      e w ∈ HS.piece 2 .deSitter ∧ isoField ε (e w) = isoField ε (e y) := by
    rintro w (h | h)
    · obtain ⟨h1, h2, -⟩ := read_in_chart hε he hU h
      exact (mem_isoLeaf_iff' hε h1).1 h2
    · obtain ⟨h1, h2, -⟩ := read_in_chart hε he hU h
      exact ⟨h1, ((mem_isoLeaf_iff' hε h1).1 h2).2.symm⟩
  -- the point `q` read from `w`
  have key : ∀ {w s}, w ≠ q → w ∈ U → q ∈ U →
      (A.IsoFutArcIn ε U y w ∨ A.IsoFutArcIn ε U w y) → e q = isoCurve (-ε) (e w) s →
      side ε e y q = -SignType.sign s ∧ s ≠ 0 := by
    intro w s hne hwU hqU h hs
    obtain ⟨h1, h2⟩ := hbase h
    refine ⟨?_, ?_⟩
    · unfold side
      rw [← h2, coe_isoField_dS hε h1, hs, sign_cross hε h1]
    · rintro rfl
      rw [isoCurve_zero] at hs
      exact hne (e.injOn (hU hwU) (hU hqU) hs.symm)
  constructor
  · rintro ⟨w, hne, h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := read_in_chart hε' he hU h1
    obtain ⟨hw1, -⟩ := hbase h2
    have h6 : e q ∈ isoLeaf (-ε) (e w) := by
      rw [isoLeaf_eq_of_mem hε' h3 h4]; exact mem_isoLeaf_self _ _
    have hs := (isoCurve_isoParam hε' hw1 h6).symm
    obtain ⟨h7, h8⟩ := key hne (hmem h1).2 (hmem h1).1 h2 hs
    rw [hs, ← isoCurve_zero (-ε) (e w), isoCurve_zero (-ε) (e w)] at h5
    have h9 : isoParam (e w) (e q) ≤ 0 := by
      refine (dsLe_isoCurve_iff hε' hw1).1 ?_
      rw [isoCurve_zero]; exact h5
    rw [h7, sign_neg (lt_of_le_of_ne h9 h8), neg_neg]
  · rintro ⟨w, hne, h1, h2⟩
    obtain ⟨h3, h4, h5⟩ := read_in_chart hε' he hU h1
    have hs := (isoCurve_isoParam hε' h3 h4).symm
    obtain ⟨h7, h8⟩ := key hne (hmem h1).1 (hmem h1).2 h2 hs
    rw [hs] at h5
    have h9 : 0 ≤ isoParam (e w) (e q) := by
      refine (dsLe_isoCurve_iff hε' h3).1 ?_
      rw [isoCurve_zero]; exact h5
    rw [h7, sign_pos (lt_of_le_of_ne h9 h8.symm)]

/-- Near `σ ∈ dS²`, the points on the null plane of the `ε`-line of `σ` are on this line. -/
theorem eventually_mem_leaf (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    ∀ᶠ τ : HS 2 in 𝓝 σ, Causal.Flat.minkB (τ : 𝕄) ((isoField ε σ : HS 2) : 𝕄) = 0 →
      τ ∈ isoLeaf ε σ := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hZ := minkB_isoDir_neg hε hσ
  have hc : ContinuousAt (fun τ : HS 2 => Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄)
      (isoDir (-ε) (σ : 𝕄))) σ :=
    (continuous_minkB_left (isoDir (-ε) (σ : 𝕄))).continuousAt.comp (continuousAt_coe_isoField hε hσ)
  have hz : Causal.Flat.minkB ((isoField ε σ : HS 2) : 𝕄) (isoDir (-ε) (σ : 𝕄)) ≠ 0 := by
    rw [coe_isoField_dS hε hσ]; exact hZ.ne
  filter_upwards [eventually_sign_label hε hσ, hc.eventually_ne hz, HS.isOpen_deSitter.mem_nhds hσ]
    with τ h1 h2 hτ h3
  refine (mem_isoLeaf_iff hε hσ hτ).2 (Subtype.ext ?_)
  rw [h3, sign_zero] at h1
  replace h1 : Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄) (σ : 𝕄) = 0 :=
    sign_eq_zero_iff.1 ((by decide : ∀ a : SignType, 0 = -a → a = 0) _ h1)
  have hnull : Causal.Flat.minkQ ((isoField ε τ : HS 2) : 𝕄) = 0 := by
    rw [coe_isoField_dS hε hτ]
    exact (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hτ)).2.1
  have h4 := minkQ_frame hε hσ ((isoField ε τ : HS 2) : 𝕄)
  rw [hnull, h1] at h4
  have h5 : Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄) (isoDir ε (σ : 𝕄)) = 0 := by
    have h6 : 2 * Causal.Flat.minkQ (σ : 𝕄) * Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄)
        (isoDir (-ε) (σ : 𝕄)) * Causal.Flat.minkB ((isoField ε τ : HS 2) : 𝕄) (isoDir ε (σ : 𝕄)) = 0 := by
      linarith
    exact (mul_eq_zero.1 h6).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hq.ne') h2)
  have h7 := eq_frame_decomp hε hσ ((isoField ε τ : HS 2) : 𝕄)
  rw [h1, h5, zero_div, zero_smul, zero_add, zero_div, zero_smul, add_zero] at h7
  have h8 := congrArg Prod.fst h7
  rw [coe_isoField_dS hε hτ, isoDir_fst, Prod.smul_fst, isoDir_fst, smul_eq_mul, mul_one] at h8
  rw [h7, coe_isoField_dS hε hσ, coe_isoField_dS hε hτ, ← h8, one_smul]

/-- **The two forms of the sides agree near `y`**: `e` a chart at the regular de Sitter point `y`, `U` a
neighbourhood of `y` inside its source. For `q` near `y`, the side of `q` read in `e` is `1` iff `q` is in the
past of the leaf of `y` along the `(−ε)`-arcs inside `U`, `−1` iff it is in its future, and `0` iff a future
`ε`-arc inside `U` joins `y` and `q`, in one sense or the other. -/
theorem eventually_side_iff (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (he : e ∈ A.atlas)
    (hye : y ∈ e.source) (hU : U ∈ 𝓝 y) (hUe : U ⊆ e.source) :
    ∀ᶠ q in 𝓝 y, (side ε e y q = 1 ↔ PastSide A ε U y q) ∧ (side ε e y q = -1 ↔ FutureSide A ε U y q) ∧
      (side ε e y q = 0 ↔ A.IsoFutArcIn ε U y q ∨ A.IsoFutArcIn ε U q y) := by
  have hε' := neg_sq_eq_one hε
  have hd := mem_dS he hy hye
  set σ := e y with hσ
  set N : 𝕄 := ((isoField ε σ : HS 2) : 𝕄) with hN
  have hNe : N = isoDir ε (σ : 𝕄) := coe_isoField_dS hε hd
  -- the arcs of parameter near `0` from the points near `y` stay in the chart and in `U`
  have hflow : ∀ {η : ℝ}, η ^ 2 = 1 → ∃ O ∈ 𝓝 σ, ∃ r > 0, O ⊆ HS.piece 2 .deSitter ∧ ∀ τ ∈ O, ∀ s, |s| < r →
      isoCurve η τ s ∈ e.target ∧ e.symm (isoCurve η τ s) ∈ U := by
    intro η hη
    obtain ⟨d, hdc, hdy, hd'⟩ := exists_reading (e := OpenPartialHomeomorph.refl (HS 2)) (x := σ) trivial hd
    have h1 : ContinuousAt (fun u : HS 2 × ℝ => isoCurve η (d u.1 : HS 2) u.2) (σ, 0) :=
      ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve η (v.1 : HS 2) v.2)
        (f := fun u : HS 2 × ℝ => (d u.1, u.2)) (continuous_isoCurve_uncurry hη).continuousAt
        ((ContinuousAt.comp (f := Prod.fst) (x := (σ, (0 : ℝ))) hdc continuousAt_fst).prodMk continuousAt_snd)
    have h2 : ContinuousAt (fun u : HS 2 × ℝ => isoCurve η u.1 u.2) (σ, 0) := by
      refine h1.congr ?_
      filter_upwards [(continuousAt_fst (p := (σ, (0 : ℝ)))).eventually hd'] with u hu
      rw [hu.2]; rfl
    have h3 : ∀ᶠ τ in 𝓝 (isoCurve η σ 0), τ ∈ e.target ∧ e.symm τ ∈ U := by
      rw [isoCurve_zero]
      have ht := e.map_source hye
      exact (show ∀ᶠ τ in 𝓝 σ, τ ∈ e.target from e.open_target.mem_nhds ht).and
        ((e.continuousAt_symm ht).preimage_mem_nhds (by rw [e.left_inv hye]; exact hU))
    have h4 : ∀ᶠ u : HS 2 × ℝ in 𝓝 (σ, 0), isoCurve η u.1 u.2 ∈ e.target ∧
      e.symm (isoCurve η u.1 u.2) ∈ U := h2.eventually h3
    rw [nhds_prod_eq] at h4
    obtain ⟨O, hO, R, hR, hOR⟩ := mem_prod_iff.1 h4
    obtain ⟨r, hr, hrR⟩ := Metric.mem_nhds_iff.1 hR
    exact ⟨O ∩ HS.piece 2 .deSitter, inter_mem hO (HS.isOpen_deSitter.mem_nhds hd), r, hr,
      inter_subset_right, fun τ hτ s hs =>
        hOR (mk_mem_prod hτ.1 (hrR (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero])))⟩
  obtain ⟨O, hO, r, hr, hOd, hOU⟩ := hflow hε'
  obtain ⟨O', hO', r', hr', -, hOU'⟩ := hflow hε
  -- the parameter `s q` of the intersection with the null plane of `N`
  set F : HS 2 → 𝕄 := fun τ => ((isoField (-ε) τ : HS 2) : 𝕄) with hF
  have hZ : Causal.Flat.minkB (F σ) N < 0 := by
    simp only [F]
    rw [coe_isoField_dS hε' hd, hNe, Causal.Flat.minkB_comm]; exact minkB_isoDir_neg hε hd
  set s : HS 2 → ℝ := fun τ => -Causal.Flat.minkB (τ : 𝕄) N / Causal.Flat.minkB (F τ) N with hs
  have hFc : ContinuousAt (fun τ => Causal.Flat.minkB (F τ) N) σ :=
    (continuous_minkB_left N).continuousAt.comp (continuousAt_coe_isoField hε' hd)
  have hσN : Causal.Flat.minkB (σ : 𝕄) N = 0 := by
    rw [hNe]; exact (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hd)).2.2.2
  have hsc : ContinuousAt s σ :=
    (((continuous_minkB_left N).comp continuous_subtype_val).continuousAt.neg).div hFc hZ.ne
  have hs0 : s σ = 0 := by simp only [s]; rw [hσN]; simp
  -- the intersection point
  have hwc : ContinuousAt (fun τ => isoCurve (-ε) τ (s τ)) σ := by
    obtain ⟨d, hdc, hdy, hd'⟩ := exists_reading (e := OpenPartialHomeomorph.refl (HS 2)) (x := σ) trivial hd
    have h1 : ContinuousAt (fun τ => isoCurve (-ε) (d τ : HS 2) (s τ)) σ :=
      ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve (-ε) (v.1 : HS 2) v.2)
        (f := fun τ => (d τ, s τ)) (continuous_isoCurve_uncurry hε').continuousAt (hdc.prodMk hsc)
    refine h1.congr ?_
    filter_upwards [hd'] with τ hτ
    rw [hτ.2]; rfl
  have hw0 : isoCurve (-ε) σ (s σ) = σ := by rw [hs0, isoCurve_zero]
  have hpar : ContinuousAt (fun τ => isoParam σ (isoCurve (-ε) τ (s τ))) σ := by
    have h1 : ContinuousAt (isoParam σ) (isoCurve (-ε) σ (s σ)) := by
      rw [hw0]; exact (continuousOn_isoParam σ).continuousAt (HS.isOpen_deSitter.mem_nhds hd)
    exact ContinuousAt.comp (g := isoParam σ) (f := fun τ => isoCurve (-ε) τ (s τ)) h1 hwc
  have hpar0 : isoParam σ (isoCurve (-ε) σ (s σ)) = 0 := by
    rw [hw0]
    have := isoParam_isoCurve hε hd 0
    rwa [isoCurve_zero] at this
  have hev : ∀ᶠ τ in 𝓝 σ, τ ∈ O ∧ |s τ| < r ∧ Causal.Flat.minkB (F τ) N < 0 ∧
      |isoParam σ (isoCurve (-ε) τ (s τ))| < r' ∧
      (Causal.Flat.minkB ((isoCurve (-ε) τ (s τ) : HS 2) : 𝕄) N = 0 → isoCurve (-ε) τ (s τ) ∈ isoLeaf ε σ) := by
    refine (show ∀ᶠ τ in 𝓝 σ, τ ∈ O from hO).and ((hsc.abs.eventually (gt_mem_nhds ?_)).and
      ((hFc.eventually (gt_mem_nhds hZ)).and ((hpar.abs.eventually (gt_mem_nhds ?_)).and
        (hwc.eventually (p := fun τ' : HS 2 =>
          Causal.Flat.minkB (τ' : 𝕄) N = 0 → τ' ∈ isoLeaf ε σ) ?_))))
    · show |s σ| < r
      rw [hs0, abs_zero]; exact hr
    · show |isoParam σ (isoCurve (-ε) σ (s σ))| < r'
      rw [hpar0, abs_zero]; exact hr'
    · show ∀ᶠ τ' : HS 2 in 𝓝 (isoCurve (-ε) σ (s σ)), _
      rw [hw0]; exact eventually_mem_leaf hε hd
  filter_upwards [(e.continuousAt hye).eventually hev, e.open_source.mem_nhds hye] with q hq hqe
  obtain ⟨h1, h2, h3, h4, h5⟩ := hq
  have hqd := hOd h1
  set τ := e q with hτ
  have hback := side_of_arcs (y := y) (q := q) (A := A) hε he hUe
  -- the intersection point is on the leaf of `y`
  obtain ⟨k, hk, hkc⟩ := coe_isoCurve hε' hqd (s τ)
  have h7 : isoCurve (-ε) τ (s τ) ∈ isoLeaf ε σ := by
    refine h5 ?_
    rw [hkc, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      ← coe_isoField_dS hε' hqd]
    show k * (_ + s τ * Causal.Flat.minkB (F τ) N) = 0
    simp only [s]
    rw [div_mul_cancel₀ _ h3.ne, add_neg_cancel, mul_zero]
  set w := e.symm (isoCurve (-ε) τ (s τ)) with hw
  have hI : ∀ v ∈ uIcc 0 (s τ), |v| < r := fun v hv => by
    refine lt_of_le_of_lt ?_ h2
    rcases le_total 0 (s τ) with h | h
    · rw [uIcc_of_le h] at hv
      rw [abs_of_nonneg hv.1, abs_of_nonneg h]; exact hv.2
    · rw [uIcc_of_ge h] at hv
      rw [abs_of_nonpos hv.2, abs_of_nonpos h]; linarith [hv.1]
  -- the arc of the leaf of `y`
  have harc : A.IsoFutArcIn ε U y w ∨ A.IsoFutArcIn ε U w y := by
    set l := isoParam σ (isoCurve (-ε) τ (s τ)) with hl
    have hlw : isoCurve ε σ l = isoCurve (-ε) τ (s τ) := isoCurve_isoParam hε hd h7
    have hy0 : e.symm (isoCurve ε σ 0) = y := by rw [isoCurve_zero, e.left_inv hye]
    have hσO : σ ∈ O' := mem_of_mem_nhds hO'
    rcases le_total 0 l with h | h
    · left
      have := isoFutArcIn_isoCurve (A := A) (V := U) hε he hd h
        (fun v hv => (hOU' σ hσO v (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt (abs_lt.1 h4).2)).1)
        (fun v hv => (hOU' σ hσO v (by rw [abs_of_nonneg hv.1]; exact hv.2.trans_lt (abs_lt.1 h4).2)).2)
      rwa [hy0, hlw] at this
    · right
      have := isoFutArcIn_isoCurve (A := A) (V := U) hε he hd h
        (fun v hv => (hOU' σ hσO v (by rw [abs_of_nonpos hv.2]; linarith [hv.1, (abs_lt.1 h4).1])).1)
        (fun v hv => (hOU' σ hσO v (by rw [abs_of_nonpos hv.2]; linarith [hv.1, (abs_lt.1 h4).1])).2)
      rwa [hy0, hlw] at this
  have hq0 : e.symm (isoCurve (-ε) τ 0) = q := by rw [isoCurve_zero, e.left_inv hqe]
  have hwne : s τ ≠ 0 → w ≠ q := fun h8 h9 => by
    refine h8 (isoCurve_injective hε' hqd ?_)
    show isoCurve (-ε) τ (s τ) = isoCurve (-ε) τ 0
    rw [isoCurve_zero, ← e.right_inv (hOU τ h1 _ h2).1]
    exact congrArg e h9
  have hside : side ε e y q = SignType.sign (s τ) := by
    unfold side
    refine sign_eq_of_eq_mul (c := -Causal.Flat.minkB (F τ) N) (neg_pos.2 h3) ?_
    have h8 : Causal.Flat.minkB (F τ) N * s τ = -Causal.Flat.minkB (τ : 𝕄) N := by
      simp only [s]
      exact mul_div_cancel₀ _ h3.ne
    linarith
  refine ⟨⟨fun h => ?_, hback.1⟩, ⟨fun h => ?_, hback.2⟩, fun h => ?_, fun h => ?_⟩
  · have h8 : 0 < s τ := sign_eq_one_iff.1 (hside ▸ h)
    refine ⟨w, hwne h8.ne', ?_, harc⟩
    have := isoFutArcIn_isoCurve (A := A) (V := U) hε' he hqd h8.le
      (fun v hv => (hOU τ h1 v (hI v (by rwa [uIcc_of_le h8.le]))).1)
      (fun v hv => (hOU τ h1 v (hI v (by rwa [uIcc_of_le h8.le]))).2)
    rwa [hq0] at this
  · have h8 : s τ < 0 := sign_eq_neg_one_iff.1 (hside ▸ h)
    refine ⟨w, hwne h8.ne, ?_, harc⟩
    have := isoFutArcIn_isoCurve (A := A) (V := U) hε' he hqd h8.le
      (fun v hv => (hOU τ h1 v (hI v (by rwa [uIcc_of_ge h8.le]))).1)
      (fun v hv => (hOU τ h1 v (hI v (by rwa [uIcc_of_ge h8.le]))).2)
    rwa [hq0] at this
  · have h8 : s τ = 0 := sign_eq_zero_iff.1 (hside ▸ h)
    have h9 : w = q := by rw [hw, h8, hq0]
    rwa [h9] at harc
  · have h8 : isoField ε τ = isoField ε σ := by
      rcases h with h | h
      · obtain ⟨h9, h10, -⟩ := read_in_chart hε he hUe h
        exact ((mem_isoLeaf_iff' hε h9).1 h10).2
      · obtain ⟨h9, h10, -⟩ := read_in_chart hε he hUe h
        exact ((mem_isoLeaf_iff' hε h9).1 h10).2.symm
    show SignType.sign (Causal.Flat.minkB (τ : 𝕄) N) = 0
    rw [hN, ← h8, coe_isoField_dS hε hqd,
      (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hqd)).2.2.2, sign_zero]

/-- **Both sides are met near every regular de Sitter point.** -/
theorem frequently_side (hε : ε ^ 2 = 1) (hy : y ∈ A.regDeSitter) (he : e ∈ A.atlas)
    (hye : y ∈ e.source) : (∃ᶠ q in 𝓝 y, side ε e y q = 1) ∧ ∃ᶠ q in 𝓝 y, side ε e y q = -1 := by
  have hε' := neg_sq_eq_one hε
  have hd := mem_dS he hy hye
  have ht : isoCurve (-ε) (e y) 0 ∈ e.target := by rw [isoCurve_zero]; exact e.map_source hye
  have hcur := continuous_isoCurve hε' hd
  have hlim : Tendsto (fun s => e.symm (isoCurve (-ε) (e y) s)) (𝓝 0) (𝓝 y) := by
    have h1 : ContinuousAt (fun s => e.symm (isoCurve (-ε) (e y) s)) 0 :=
      ContinuousAt.comp (g := e.symm) (e.continuousAt_symm ht) hcur.continuousAt
    have h2 : e.symm (isoCurve (-ε) (e y) 0) = y := by rw [isoCurve_zero, e.left_inv hye]
    have h3 := h1.tendsto
    rwa [h2] at h3
  have hsd : ∀ᶠ s in 𝓝 (0 : ℝ), side ε e y (e.symm (isoCurve (-ε) (e y) s)) = -SignType.sign s := by
    filter_upwards [hcur.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ht)] with s hs
    unfold side
    rw [e.right_inv hs, coe_isoField_dS hε hd, sign_cross hε hd]
  constructor
  · refine (hlim.mono_left (nhdsWithin_le_nhds (s := Iio 0))).frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds hsd, self_mem_nhdsWithin] with s h1 h2
    rw [h1, sign_neg h2, neg_neg]
  · refine (hlim.mono_left (nhdsWithin_le_nhds (s := Ioi 0))).frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds hsd, self_mem_nhdsWithin] with s h1 h2
    rw [h1, sign_pos h2]

end Sides

/-! ## 7. The theorem -/

section Theorem

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ}

/-- **The passage beside a space-like point of degree `2`** (l.2027–2028, l.2142–2144, for the regular leaves
near the leaf that goes through the point). `A` is a singular HS-structure on a space `M`, `x` a point with a link
`C` (at `p̄`), `C.pt ∈ dS²`, `C` of degree `2`, `ε² = 1`; the future `ε`-half-leaf of `q₁` and the past one of `q₂`
end at `x`; `e₁`, `e₂` are charts of `A` at `q₁`, `q₂`. There are `G₋, G₊ ∈ SO₀(1,2)` and `c > 0` such that:
* both send the null direction `isoField ε (e₁ q₁)` of the leaf of `q₁` to that of the leaf of `q₂`;
* for all neighbourhoods `U` of `q₁` and `V` of `q₂` inside the sources of the charts, every `q` near `q₁` that is
  in the past of the leaf of `q₁` along the `(−ε)`-arcs inside `U` (`PastSide`) has a `q′ ∈ V` on its future
  `ε`-half-leaf with `isoField ε (e₂ q′) = G₋ • isoField ε (e₁ q)`, in the past of the leaf of `q₂`; the same with
  « future » (`FutureSide`) and `G₊`; and every other `q` near `q₁` is joined to `q₁` by an `ε`-arc inside `U`;
* there is a point `σ ∈ dS²` on the `ε`-leaf of `e₁ q₁`, strictly after `e₁ q₁`, with `G₋ • σ = G₊ • σ` strictly
  before `e₂ q₂` (by the proof, not by the statement, the position of `x` developed from `q₁`, resp. from `q₂`);
* `G₋⁻¹ G₊` multiplies the null vector `isoField ε (e₁ q₁)` by `c`; `G₋ = G₊` and `c = 1` if `C` has trivial
  holonomy; otherwise `G₋⁻¹ G₊` is hyperbolic, and `c > 1` if `C` is positive of record, `c < 1` if it is not. -/
theorem tachyon_passage {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {x q₁ q₂ : M}
    {e₁ e₂ : OpenPartialHomeomorph M (HS 2)} (hx : A.IsApexLink x C) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hdeg : C.linkType.degree = 2) (hε : ε ^ 2 = 1) (hq₁ : FutureEnd A ε q₁ x) (hq₂ : PastEnd A ε q₂ x)
    (he₁ : e₁ ∈ A.atlas) (hqe₁ : q₁ ∈ e₁.source) (he₂ : e₂ ∈ A.atlas) (hqe₂ : q₂ ∈ e₂.source) :
    ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ),
      Gm • isoField ε (e₁ q₁) = isoField ε (e₂ q₂) ∧ Gp • isoField ε (e₁ q₁) = isoField ε (e₂ q₂) ∧
      (∀ U ∈ 𝓝 q₁, U ⊆ e₁.source → ∀ V ∈ 𝓝 q₂, V ⊆ e₂.source → ∀ᶠ q in 𝓝 q₁,
        (PastSide A ε U q₁ q → ∃ q' ∈ V, A.IsoFutLeafRel ε q q' ∧
          isoField ε (e₂ q') = Gm • isoField ε (e₁ q) ∧ PastSide A ε V q₂ q') ∧
        (FutureSide A ε U q₁ q → ∃ q' ∈ V, A.IsoFutLeafRel ε q q' ∧
          isoField ε (e₂ q') = Gp • isoField ε (e₁ q) ∧ FutureSide A ε V q₂ q') ∧
        (PastSide A ε U q₁ q ∨ FutureSide A ε U q₁ q ∨ A.IsoFutArcIn ε U q₁ q ∨ A.IsoFutArcIn ε U q q₁)) ∧
      0 < c ∧ ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e₁ q₁) : HS 2) =
        c • ((isoField ε (e₁ q₁) : HS 2) : 𝕄) ∧
      (∃ σ ∈ isoLeaf ε (e₁ q₁), (DSLe (e₁ q₁) σ ∧ e₁ q₁ ≠ σ) ∧ Gm • σ = Gp • σ ∧
        DSLe (Gm • σ) (e₂ q₂) ∧ Gm • σ ≠ e₂ q₂) ∧
      (C.linkType = .trivialHolonomy 2 → c = 1 ∧ Gm = Gp) ∧
      (C.IsPositiveGlue → C.linkType ≠ .trivialHolonomy 2 → 1 < c) ∧ (¬ C.IsPositiveGlue → c < 1) ∧
      (C.linkType ≠ .trivialHolonomy 2 →
        Causal.Flat.IsHyperbolic ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)) := by
  obtain ⟨Gm, Gp, c, pm, pp, hrest⟩ := exists_passBy hx hp hdeg hε hq₁ hq₂ he₁ hqe₁ he₂ hqe₂
  refine ⟨Gm, Gp, c, pm.1, pp.1, fun U hU hUe V hV hVe => ?_, hrest⟩
  have hd₁ := LeafExtended.mem_reg_of_futureEnd hε hq₁
  have hd₂ := LeafExtended.mem_reg_of_pastEnd hε hq₂
  have h2 := eventually_side_iff hε hd₂ he₂ hqe₂ hV hVe
  filter_upwards [eventually_side_iff hε hd₁ he₁ hqe₁ hU hUe, pm.2 _ (inter_mem hV h2),
    pp.2 _ (inter_mem hV h2)] with q h3 h4 h5
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · obtain ⟨q', ⟨m1, m2⟩, m3, -, m4, m5⟩ := h4 (h3.1.2 h)
    exact ⟨q', m1, m3, m4, m2.1.1 m5⟩
  · obtain ⟨q', ⟨m1, m2⟩, m3, -, m4, m5⟩ := h5 (h3.2.1.2 h)
    exact ⟨q', m1, m3, m4, m2.2.1.1 m5⟩
  · rcases h : side ε e₁ q₁ q with _ | _ | _
    · exact Or.inr (Or.inr (h3.2.2.1 h))
    · exact Or.inr (Or.inl (h3.2.1.1 h))
    · exact Or.inl (h3.1.1 h)

/-- Both sides are met near `q₁`: the two clauses of `tachyon_passage` are not empty. -/
theorem frequently_sides (hε : ε ^ 2 = 1) {y : M} {e : OpenPartialHomeomorph M (HS 2)} {U : Set M}
    (hy : y ∈ A.regDeSitter) (he : e ∈ A.atlas) (hye : y ∈ e.source) (hU : U ∈ 𝓝 y) (hUe : U ⊆ e.source) :
    (∃ᶠ q in 𝓝 y, PastSide A ε U y q) ∧ ∃ᶠ q in 𝓝 y, FutureSide A ε U y q := by
  have h1 := eventually_side_iff hε hy he hye hU hUe
  obtain ⟨h2, h3⟩ := frequently_side hε hy he hye
  exact ⟨(h2.and_eventually h1).mono fun q h => h.2.1.1 h.1,
    (h3.and_eventually h1).mono fun q h => h.2.2.1.1 h.1⟩

/-- **The hypotheses on `q₁`, `q₂`, `e₁`, `e₂` can be met** at every point `x` with a link of degree `2` at a
point of `dS²`, `M` Hausdorff. -/
theorem exists_ends [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {x : M}
    (hx : A.IsApexLink x C) (hp : C.pt ∈ HS.piece 2 .deSitter) (hdeg : C.linkType.degree = 2)
    (hε : ε ^ 2 = 1) : ∃ (q₁ q₂ : M) (e₁ e₂ : OpenPartialHomeomorph M (HS 2)), FutureEnd A ε q₁ x ∧
      PastEnd A ε q₂ x ∧ e₁ ∈ A.atlas ∧ q₁ ∈ e₁.source ∧ e₂ ∈ A.atlas ∧ q₂ ∈ e₂.source := by
  obtain ⟨H, hH, -⟩ := exists_isFlowBox hx hp hdeg hε univ_mem
  obtain ⟨⟨y, hy, h1, h2⟩, y', hy', h1', h2'⟩ := hH.exists_axis
  have h3 := hH.futureEnd hε hy h1 h2
  have h4 := hH.pastEnd hε hy' h1' h2'
  obtain ⟨e₁, he₁, h5, -⟩ := LeafExtended.mem_reg_of_futureEnd hε h3
  obtain ⟨e₂, he₂, h6, -⟩ := LeafExtended.mem_reg_of_pastEnd hε h4
  exact ⟨y, y', e₁, e₂, h3, h4, he₁, h5, he₂, h6⟩

end Theorem

/-! ## 8. Instances -/

section Instances

/-- A negative circle of the library (positive of record) does not have trivial holonomy. -/
theorem linkType_ne_of_isSpacelikeNegative {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (h : C.IsSpacelikeNegative) : C.linkType ≠ .trivialHolonomy 2 := by
  intro ht
  obtain ⟨-, θ, hθ, E, D, f, k, g, hl, -, hg, hh, hfg, -⟩ := h
  have h1 := (ht ▸ C.hasType_linkType : C.HasType (.trivialHolonomy 2)).pairType hθ hl
  have h2 : f = GTilde.delta ^ (2 : ℤ) * 1 := by rw [mul_one]; exact h1.2.2
  exact hh.toPSL_ne_one (by rw [(factor_eq hg ⟨0, GTilde.one_apply 0⟩ hfg h2).2, map_one])

/-- **The two tachyons.** At every `p ∈ dS²` there are circles `C`, `C′` of degree `2` at `p`, `C` positive of
record with non-trivial holonomy, `C′` not positive of record, such that for all developing data `Δ` and both
`ε`, at the apex `p̄` of the suspension, every hypothesis of `tachyon_passage` holds for some `q₁`, `q₂`, `e₁`,
`e₂`, for which there are passages `G₋`, `G₊` whose factor `c` is `> 1` for `C` and `< 1` for `C′`. -/
theorem passage_susp_instance {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧ C.linkType.degree = 2 ∧
      C.IsPositiveGlue ∧ C.linkType ≠ .trivialHolonomy 2 ∧ Nonempty C.DevData ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → Δ.suspStructure.IsApexLink C.apexNorth C ∧
        ∃ (q₁ q₂ : BiSusp L) (e₁ e₂ : OpenPartialHomeomorph (BiSusp L) (HS 2)),
          FutureEnd Δ.suspStructure ε q₁ C.apexNorth ∧ PastEnd Δ.suspStructure ε q₂ C.apexNorth ∧
          e₁ ∈ Δ.suspStructure.atlas ∧ q₁ ∈ e₁.source ∧ e₂ ∈ Δ.suspStructure.atlas ∧ q₂ ∈ e₂.source ∧
          ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ), 1 < c ∧
            PassBy (Δ.suspStructure.IsoFutLeafRel ε) ε 1 e₁ q₁ e₂ q₂ Gm ∧
            PassBy (Δ.suspStructure.IsoFutLeafRel ε) ε (-1) e₁ q₁ e₂ q₂ Gp ∧
            ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e₁ q₁) : HS 2) =
              c • ((isoField ε (e₁ q₁) : HS 2) : 𝕄)) ∧
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧ C.linkType.degree = 2 ∧
      ¬ C.IsPositiveGlue ∧ Nonempty C.DevData ∧
      ∀ (Δ : C.DevData) (ε : ℝ), ε ^ 2 = 1 → Δ.suspStructure.IsApexLink C.apexNorth C ∧
        ∃ (q₁ q₂ : BiSusp L) (e₁ e₂ : OpenPartialHomeomorph (BiSusp L) (HS 2)),
          FutureEnd Δ.suspStructure ε q₁ C.apexNorth ∧ PastEnd Δ.suspStructure ε q₂ C.apexNorth ∧
          e₁ ∈ Δ.suspStructure.atlas ∧ q₁ ∈ e₁.source ∧ e₂ ∈ Δ.suspStructure.atlas ∧ q₂ ∈ e₂.source ∧
          ∃ (Gm Gp : Causal.Flat.lorentz 2) (c : ℝ), 0 < c ∧ c < 1 ∧
            PassBy (Δ.suspStructure.IsoFutLeafRel ε) ε 1 e₁ q₁ e₂ q₂ Gm ∧
            PassBy (Δ.suspStructure.IsoFutLeafRel ε) ε (-1) e₁ q₁ e₂ q₂ Gp ∧
            ((Gm⁻¹ * Gp : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (isoField ε (e₁ q₁) : HS 2) =
              c • ((isoField ε (e₁ q₁) : HS 2) : 𝕄)) := by
  obtain ⟨⟨L, i, C, h1, h2, h3, -⟩, L', i', C', h1', h2', h3', -⟩ := exists_apexChart_degree_two hp
  have hlink : ∀ {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData),
      Δ.suspStructure.IsApexLink C.apexNorth C := fun {L _ C} Δ =>
    ⟨Δ, OpenPartialHomeomorph.refl _, mem_univ _, Δ.suspStructure.isIso_refl, rfl⟩
  constructor
  · refine ⟨L', i', C', h1', h3', h2'.isPositiveGlue, linkType_ne_of_isSpacelikeNegative h2',
      C'.nonempty_devData, fun Δ ε hε => ⟨hlink Δ, ?_⟩⟩
    haveI := C'.t2Space_susp
    have hp' : C'.pt ∈ HS.piece 2 .deSitter := h1' ▸ hp
    obtain ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6⟩ := exists_ends (hlink Δ) hp' h3' hε
    obtain ⟨Gm, Gp, c, b1, b2, b3, b4, -, -, b5, -⟩ := exists_passBy (hlink Δ) hp' h3' hε a1 a2 a3 a4 a5 a6
    exact ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6, Gm, Gp, c,
      b5 h2'.isPositiveGlue (linkType_ne_of_isSpacelikeNegative h2'), b1, b2, b4⟩
  · refine ⟨L, i, C, h1, h3, h2.not_isPositiveGlue, C.nonempty_devData, fun Δ ε hε => ⟨hlink Δ, ?_⟩⟩
    haveI := C.t2Space_susp
    have hp' : C.pt ∈ HS.piece 2 .deSitter := h1 ▸ hp
    obtain ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6⟩ := exists_ends (hlink Δ) hp' h3 hε
    obtain ⟨Gm, Gp, c, b1, b2, b3, b4, -, -, -, b5, -⟩ := exists_passBy (hlink Δ) hp' h3 hε a1 a2 a3 a4 a5 a6
    exact ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6, Gm, Gp, c, b3, b5 h2.not_isPositiveGlue, b1, b2, b4⟩

/-- **A regular point declared singular**: in `HS²` with a point `x ∈ dS²` declared singular, for both `ε`, every
hypothesis of `tachyon_passage` holds at `x` for some `q₁`, `q₂`, `e₁`, `e₂`, with a link of trivial holonomy; there
one element `G` serves for both sides. -/
theorem passage_declared_instance {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {ε : ℝ} (hε : ε ^ 2 = 1) :
    IsSingularHSSurface (HS 2) (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x).IsApexLink x C ∧
      C.pt ∈ HS.piece 2 .deSitter ∧ C.linkType = .trivialHolonomy 2 ∧ C.linkType.degree = 2 ∧
      ∃ (q₁ q₂ : HS 2) (e₁ e₂ : OpenPartialHomeomorph (HS 2) (HS 2)),
        FutureEnd (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x) ε q₁ x ∧
        PastEnd (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x) ε q₂ x ∧
        e₁ ∈ (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x).atlas ∧ q₁ ∈ e₁.source ∧
        e₂ ∈ (LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x).atlas ∧ q₂ ∈ e₂.source ∧
        ∃ G : Causal.Flat.lorentz 2,
          PassBy ((LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x).IsoFutLeafRel ε)
            ε 1 e₁ q₁ e₂ q₂ G ∧
          PassBy ((LeafExtended.declareAt (SingularHSStructure.ofHSSurface (HS 2)) x).IsoFutLeafRel ε)
            ε (-1) e₁ q₁ e₂ q₂ G := by
  have hxr : x ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter := by
    rw [regDeSitter_ofHSSurface_hs2]; exact hx
  refine ⟨LeafExtended.isSingularHSSurface_declareAt rfl hxr, ?_⟩
  obtain ⟨p, hp, h1, h2⟩ := LeafExtended.exists_isApexLink_declareAt hxr
  have h3 := GammaLinkCircle.hasType_iff.1 h2
  have h4 : (GammaLinkCircle.regular p).linkType.degree = 2 := by rw [h3]; rfl
  obtain ⟨q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6⟩ := exists_ends h1 hp h4 hε
  obtain ⟨Gm, Gp, c, b1, b2, -, -, -, b3, -⟩ := exists_passBy h1 hp h4 hε a1 a2 a3 a4 a5 a6
  obtain ⟨-, rfl⟩ := b3 h3
  exact ⟨_, inferInstance, _, h1, hp, h3, h4, q₁, q₂, e₁, e₂, a1, a2, a3, a4, a5, a6, Gm, b1, b2⟩

end Instances

end TachyonPassage

end GX
