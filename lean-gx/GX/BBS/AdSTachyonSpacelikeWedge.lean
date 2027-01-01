import GX.BBS.AdSPhotonSingular
import GX.BBS.AdSShiftQuotient

/-!
# The second construction of a tachyon (BBS § 3.7): `ũAdS₃` less the wedge `V` between two space-like half-planes `S₁`, `S₂` with boundary `c`, with `S₁` glued to `S₂` by a boost, is a singular AdS spacetime with one singular line, `c`, space-like of degree 2; its sign is computed in both conventions, and is the opposite of that of the lines of the first construction

Target `T-bbs-ads-tachyon-spacelike-wedge` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.1268–1275. No label is marked. 0 `sorry`, standard axioms only.

> There is an alternative description of these singularities: start again from a space-like geodesic $c$ in $\uAdS_3$,
> but now consider two space-like half-planes $S_{1}$, $S_{2}$ with common boundary $c$, such that $S_{2}$ lies above $S_{1}$,
> \textit{i.e.} in the future of $S_{1}$. Then remove the intersection $V$ between the past of $S_{2}$ and the future of $S_{1}$, and
> glue $S_{1}$ to $S_{2}$ by a hyperbolic isometry fixing every point in $c$. The resulting singular spacetime contains a singular
> space-like line. It should be clear to the reader that this singular line is space-like of degree $2$ and negative. (l.1268–1275)

## Main declarations (namespace `GX.SpacelikeWedge`)

`c̃ = GX.adsInstLift`, all `a₁ < a₂`; `S_a = GX.misnerHalfPlane a`, the points of rapidity `a` of `U = {|θ| < π/2, |t| < y₂}`; `S_i = S_{a_i}`,
`V = wedge a₁ a₂`, `D = rest a₁ a₂`; `B` the boost of rapidity `a₂ − a₁`.

* **The surgery: `surgery_printed`.** `S_a` has boundary `c̃` and no two points causally related; `S₂ ⊆ I⁺(S₁)`; `V = I⁺(S₁) ∩ I⁻(S₂)` is open; what is
  left, `ũAdS₃ ∖ V`, is the closure of `D = ũAdS₃ ∖ closure V`; `B` fixes `c̃` pointwise and carries `S₁` onto `S₂`, and is the only lift
  of an element of `G₋₁` that does (`glue_unique`). `Space a₁ a₂` is the quotient of `ũAdS₃ ∖ V` by `p ∼ B p`, `p ∈ S₁`: Hausdorff, locally compact.
* **The statement: `spacelikeWedge_singular`.** With the structure `str`, the space is a singular AdS spacetime, also in the literal
  form; its singular set is `c = line a₁ a₂`, a closed embedded line, which is a singular line that contains every other; no
  interaction; no point of `c` is regular in fact. **Every** link of a point of `c`, in any local model, has type `.spacelike true 2`:
  degree `2`, `IsPositive`, not `IsPositiveGlue`. `D` embeds by the class map. `str_pieces`: the gluing determines the structure.
* **The link: `IsLine`**, `exists_isLine`: at the direction `p = (0; 1, 0)` of `c̃`, the wedge `[a, b]` of the directions of `S_x`,
  `a₁ ≤ x ≤ a₂`, removed and glued. The directions `(sinh x; 0, cosh x)` turn in the positive sense as `x` grows
  (`exists_strictMono_lift_spaceDir`), so `a` is that of `S₁`. `isIso_lineChart`: the cone chart is an isomorphism from the whole of
  `e(𝔢(L))` onto a neighbourhood of the whole line. `IsLine.kept`: no light-like and no time-like direction is removed.
* **The two signs: `IsLine.exists_factor`.** The lifted holonomy of the developing map is `δ² g`, `g` a lift of the boost of rapidity
  `a₁ − a₂` with fixed points, `g b = a < b`: `g` moves the space-like directions to the left, so the time-like ones to the right.
  Hence `IsPositive` (l.915 read on `g`) and not `IsPositiveGlue` (on `g⁻¹`, the gluing map `S₁ → S₂`; the convention of record,
  DEC-232). For any space-like wedge at a point of `dS²`: `GX.GammaLinkCircle.IsWedgeLink.of_spacelike_end`.
* **Comparison with the first construction** (l.1218–1229): `compare_tachyon`. Every link of a point of `c` or `c₊` in `𝒯` has type
  `.spacelike false 2`. The same kind of line and the same degree; the opposite sign, for both lines of `𝒯`, in each convention; no
  isomorphism from an open part of this space into `𝒯` is defined at a point of the line. An isomorphism of structures keeps the
  orientation and the time orientation (`GX.kGroup`); a local isometry that reverses one of them does not do it either, by hand: SCOPE (a).
* **Instance** `spacelikeWedge_instance`, `a₁ = 0`, `a₂ = 1`.

## Hypothesis checklist: l.1268–1275, sentence by sentence

| BBS | here |
|---|---|
| « an alternative description of these singularities » | ⚠ true of the kind and of the degree; the sign is the opposite of that of both lines of `𝒯` (`compare_tachyon`): SCOPE (a) |
| « a space-like geodesic `c` » | ⚠ strengthened: the geodesic of record: SCOPE (b) |
| « two space-like half-planes […] with common boundary `c` », `S₂` « in the future of `S₁` » | ⚠ `S_{a₁}`, `S_{a₂}`, `a₁ < a₂`, on the side `y₂ > 0`: SCOPE (b); space-like is read: no two points causally related (by hand, their planes have the time-like normals `(0; cosh a, 0, sinh a)`) |
| « remove the intersection `V` between the past of `S₂` and the future of `S₁` » | ✓ chronological past and future, in `ũAdS₃` |
| « glue `S₁` to `S₂` by a hyperbolic isometry fixing every point in `c` » | ✓ the quotient topology, of record by DEC-371 (a), as in DEC-320 (a); `B` is the only choice in `G₋₁`. By hand, the other isometry fixing `c̃` pointwise and carrying `S₁` onto `S₂` reverses the time, and is equal to `B` on `S₁` |
| « the resulting singular spacetime contains a singular space-like line » | ✓ exactly one, `c` |
| « space-like of degree `2` » | ✓ every link |
| « and negative » | ⚠ both signs are given: not positive in the convention of record, positive in the literal one: SCOPE (a) |

## SCOPE (disclosed)

* **(a) The word « negative ».** The author means the convention of record (OQ-179, DEC-388), that of DEC-232: « negative », l.1275, is right as printed,
  and the sentence on `c₊`, l.1235, is to be corrected (OQ-187). In the literal convention l.1275 is false. That the two
  constructions have opposite signs depends on no convention. By hand: reversing the orientation or the time orientation replaces `g` by
  `r g⁻¹ r⁻¹` or by `r g r⁻¹`, `r` a lift of the reversal, decreasing in the first case; the time-like directions are still moved to the right.
* **(b) Normalisation.** The geodesic of record and the side `|t| < y₂`. For every `c` and every two space-like half-planes with
  boundary `c`, one above the other: `GX.GeneralLine.HalfPlanes.cut_singular` (`GX.BBS.AdSGeneralLine`). There too: the space-like half-planes with
  boundary `c̃` are the `S_a` and their images on the other side, and two on opposite sides are not in the future of one another (`GX.GeneralLine.sides_acausal`).
* **(c) Not here.** The insertion of `V` (l.1276–1278), which is `GX.BBS.AdSWedgeInsert`; a time orientation or a causality on the glued space, its homeomorphism type,
  second countability. The boosts fix `c̃₊` too; it is in `D`, and its points are regular here (`conj_subset_rest`, `mk_rest`).
* **(d)** `IsPositive`, « 3-manifold », « singular line », « regular in fact » are those of `GX.BBS.AdSPhotonSingular`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `mem_closure_iff_frequently`,
`IsCoveringMap.eq_of_comp_eq`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real NNReal

namespace GX

open AdSCover AdSPhotonSpace ShiftQuotient HSCheminsing

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-- The boost `B_c = HS.boost 1 c` as a linear map of `ℝ^{1,2}`. -/
local notation "𝐁" c => ((HS.boost (d := 2) 1 c : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)

/-- The direction `p = (0; 1, 0)` of `c̃` at `p₀`, `GX.SingularHSStructure.isoBasePt`. -/
local notation "p₁" => SingularHSStructure.isoBasePt

/-! ## 1. The link of a wedge with a space-like end, at a point of `dS²` -/

/-- **The holonomy of the link of a wedge with a space-like end**: at `p ∈ dS²`, for a wedge `[a, b]` with no direction fixed by `h` and
whose end `b` is a space-like direction, the lifted holonomy is `δ² g`, `g` hyperbolic with fixed points, a lift of `h` with
`g b = a`; `g` moves every time-like direction to the right and every space-like direction to the left. -/
theorem GammaLinkCircle.IsWedgeLink.factor_spacelike_end {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {a b : ℝ} {h : GammaP C.pt} (hC : C.IsWedgeLink θ a b h) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t)
    (hb : 0 < Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ b))) :
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde), C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧
      GTilde.IsHyperbolic g ∧ (∀ t, linkCover C.pt θ (g t) = h • linkCover C.pt θ t) ∧ g b = a ∧
      (∀ t, linkCover C.pt θ t ∈ dsFutureDirs C.pt ∪ dsPastDirs C.pt → t < g t) ∧
      ∀ t, 0 < Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) → g t < t := by
  obtain ⟨-, E, D, f, hD, hf, hfb⟩ := hC
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  obtain ⟨-, g, rfl, hfix, hgb, hg, hg1⟩ := wedge_factor hq.le hf hab hfb hnf
  have hh1 : h ≠ 1 := by
    rintro rfl
    exact hnf b ⟨hab.le, le_rfl⟩ (one_smul _ _)
  refine ⟨E, D, g, hD, hfix, (isHyperbolic_iff_ne_one_of_lift hp hg hfix).2 hg1, hg, hgb, ?_⟩
  rcases timelike_spacelike_dir hp hh1 hg hfix with h1 | ⟨-, h1⟩
  · exact h1
  · exfalso; have := h1 b hb; linarith

/-- **The link of a wedge with a space-like end**: at `p ∈ dS²`, for a wedge `[a, b]` with no direction fixed by `h` and whose end `b` is a
space-like direction, a space-like circle of degree `2`, not regular, of type `.spacelike true 2`: `IsPositive` (literal
convention: the factor `g` of the holonomy of the developing map) and not `IsPositiveGlue` (convention of record: `g⁻¹`). The
companion of `GX.GammaLinkCircle.IsWedgeLink.spacelike`, where the end is time-like and both signs are the opposite ones. -/
theorem GammaLinkCircle.IsWedgeLink.of_spacelike_end {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}
    {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {a b : ℝ} {h : GammaP C.pt} (hC : C.IsWedgeLink θ a b h) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hab : a < b) (hnf : ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t)
    (hb : 0 < Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ b))) :
    C.HasType (.spacelike true 2) ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  obtain ⟨E, D, g, hD, hfix, hhyp, -, -, hup, -⟩ := hC.factor_spacelike_end hp hab hnf hb
  have hθ := hC.1
  have hpos : C.IsSpacelikePositive :=
    ⟨hp, θ, hθ, E, D, _, 2, g, hD, by norm_num, hfix, hhyp, rfl,
      fun s hs => (hup _ (Or.inl (hD.mem_dsFutureDirs hp hs))).le⟩
  exact ⟨⟨θ, hθ, E, D, _, hD, HS.mem_piece_iff_region.1 hp, by norm_num, g, hfix, hhyp, rfl,
    fun s hs => hpos.forall hθ hD hfix rfl s ((hD.mem_iPlusL_iff s).2 hs)⟩, hpos.isPositive, hpos.not_isPositiveGlue,
    hpos.not_isRegular⟩

/-- A circle of type `.spacelike true k` is positive in the literal convention, and not in that of record. -/
theorem GammaLinkCircle.HasType.spacelike_true_signs {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {k : ℤ}
    (h : C.HasType (.spacelike true k)) : C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular :=
  ⟨h.isSpacelikePositive.isPositive, h.isSpacelikePositive.not_isPositiveGlue, h.isSpacelikePositive.not_isRegular⟩

namespace SpacelikeWedge

/-! ## 2. The wedge `V`, its closure, and the gluing -/

/-- **`V`**, the points of `U = {|θ| < π/2, |t| < y₂}` of rapidity in `]a₁, a₂[`; `V = I⁺(S₁) ∩ I⁻(S₂)`
(`GX.SpacelikeWedge.wedge_eq`). -/
def wedge (a₁ a₂ : ℝ) : Set (AdSCover 2) := {w | w ∈ misnerDomain ∧ misnerRapidity w ∈ Ioo a₁ a₂}

/-- `V ∪ S₁ ∪ S₂ ∪ c̃`, the closure of `V` (`GX.SpacelikeWedge.closure_wedge`). -/
def hull (a₁ a₂ : ℝ) : Set (AdSCover 2) := {w | w ∈ misnerDomain ∧ misnerRapidity w ∈ Icc a₁ a₂} ∪ adsInstLift

theorem wedge_eq {a₁ a₂ : ℝ} (h : a₁ < a₂) : wedge a₁ a₂ =
    adsCoverCausality.Iplus ⊤ (misnerHalfPlane a₁) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane a₂) := misnerWedge_eq h

theorem mem_line_iff {w : AdSCover 2} : w ∈ adsInstLift ↔ w.angle = 0 ∧ w.space 1 = 0 := by
  rw [adsInstLift_eq_range]
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨rfl, adsPhoton_smul_one b⟩
  · rintro ⟨h1, h2⟩; exact ⟨w.space 0, ext_iff'.2 ⟨h1.symm, (adsBTZ_space_eq h2).symm⟩⟩

theorem line_notMem_domain {w : AdSCover 2} (hw : w ∈ adsInstLift) : w ∉ misnerDomain := fun h => by
  have := (abs_nonneg _).trans_lt h.2.2
  rw [(mem_line_iff.1 hw).2] at this
  exact lt_irrefl _ this

theorem isClosed_line : IsClosed (adsInstLift) := by
  rw [adsInstLift_eq_range]; exact (AdSTachyonSpace.isClosedEmbedding_linePt 0).isClosed_range

/-- The rapidity compared with `a`, in coordinates. -/
theorem le_rapidity_iff {w : AdSCover 2} (hw : w ∈ misnerDomain) (a : ℝ) :
    (a ≤ misnerRapidity w ↔ w.space 1 * Real.sinh a ≤ (adsCoverMap w).2.1 * Real.cosh a) ∧
      (misnerRapidity w ≤ a ↔ (adsCoverMap w).2.1 * Real.cosh a ≤ w.space 1 * Real.sinh a) := by
  obtain ⟨-, h2, -, h4, h5⟩ := misner_spec hw
  set ρ := misnerRho ((adsCoverMap w).1, w.space 0)
  have e : (adsCoverMap w).2.1 * Real.cosh a - w.space 1 * Real.sinh a = ρ * Real.sinh (misnerRapidity w - a) := by
    rw [Real.sinh_sub, h4, h5]; ring
  constructor
  · rw [← sub_nonneg, ← sub_nonneg (a := (adsCoverMap w).2.1 * Real.cosh a), e, mul_nonneg_iff_of_pos_left h2,
      Real.sinh_nonneg_iff]
  · rw [← sub_nonpos, ← sub_nonpos (a := (adsCoverMap w).2.1 * Real.cosh a), e, mul_nonpos_iff_pos_imp_nonpos]
    constructor
    · intro h
      exact ⟨fun _ => Real.sinh_nonpos_iff.2 h, fun _ => h2.le⟩
    · intro h
      exact Real.sinh_nonpos_iff.1 (h.1 h2)

/-- `V ∪ S₁ ∪ S₂ ∪ c̃` by closed conditions. -/
theorem hull_eq (a₁ a₂ : ℝ) : hull a₁ a₂ = {w | -(π / 2) ≤ w.angle ∧ w.angle ≤ π / 2 ∧ 0 ≤ w.space 1 ∧
    w.space 1 * Real.sinh a₁ ≤ (adsCoverMap w).2.1 * Real.cosh a₁ ∧
      (adsCoverMap w).2.1 * Real.cosh a₂ ≤ w.space 1 * Real.sinh a₂} := by
  have hpi := Real.pi_pos
  ext w
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  constructor
  · rintro (⟨hw, h1, h2⟩ | hw)
    · exact ⟨hw.1.le, hw.2.1.le, ((abs_nonneg _).trans_lt hw.2.2).le, (le_rapidity_iff hw a₁).1.1 h1,
        (le_rapidity_iff hw a₂).2.1 h2⟩
    · obtain ⟨h1, h2⟩ := mem_line_iff.1 hw
      have h3 : (adsCoverMap w).2.1 = 0 := by rw [ht, h1, Real.sin_zero, mul_zero]
      refine ⟨by rw [h1]; linarith, by rw [h1]; linarith, h2.ge, ?_, ?_⟩ <;> rw [h2, h3] <;> simp
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have c1 := Real.cosh_pos a₁
    have c2 := Real.cosh_pos a₂
    rcases h3.eq_or_lt with h3 | h3
    · rw [← h3, zero_mul] at h4 h5
      have h6 : (adsCoverMap w).2.1 = 0 := le_antisymm (by
        by_contra hc; exact absurd h5 (not_le.2 (mul_pos (not_le.1 hc) c2)))
        ((mul_nonneg_iff_of_pos_right c1).1 h4)
      rw [ht] at h6
      exact Or.inr (mem_line_iff.2 ⟨(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith) (by linarith)).1
        ((mul_eq_zero.1 h6).resolve_left (adsRad_pos _).ne'), h3.symm⟩)
    · have s2 := Real.sinh_lt_cosh a₂
      have s1 : -Real.cosh a₁ < Real.sinh a₁ := by linarith [Real.cosh_add_sinh a₁, Real.exp_pos a₁]
      have h6 : |(adsCoverMap w).2.1| < w.space 1 := by
        rw [abs_lt]
        constructor
        · by_contra hc; nlinarith [not_lt.1 hc, mul_pos h3 (by linarith : 0 < Real.cosh a₁ + Real.sinh a₁)]
        · by_contra hc; nlinarith [not_lt.1 hc, mul_pos h3 (by linarith : 0 < Real.cosh a₂ - Real.sinh a₂)]
      have h7 : Real.sin w.angle ^ 2 ≠ 1 := fun e => by
        have e1 : (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
          rw [ht, mul_pow, e, mul_one, adsRad_sq_two]
        have e2 := sq_lt_sq' (abs_lt.1 h6).1 (abs_lt.1 h6).2
        nlinarith [sq_nonneg (w.space 0)]
      have hw : w ∈ misnerDomain := by
        refine ⟨lt_of_le_of_ne h1 fun e => h7 ?_, lt_of_le_of_ne h2 fun e => h7 ?_, h6⟩
        · rw [← e, Real.sin_neg, Real.sin_pi_div_two]; norm_num
        · rw [e, Real.sin_pi_div_two]; norm_num
      exact Or.inl ⟨hw, (le_rapidity_iff hw a₁).1.2 h4, (le_rapidity_iff hw a₂).2.2 h5⟩

theorem isClosed_hull (a₁ a₂ : ℝ) : IsClosed (hull a₁ a₂) := by
  have hy := continuous_space_apply (1 : Fin 2)
  have ht : Continuous fun w : AdSCover 2 => (adsCoverMap w).2.1 := continuous_snd.fst.comp continuous_adsCoverMap
  rw [hull_eq]
  exact (isClosed_le continuous_const continuous_angle).inter ((isClosed_le continuous_angle continuous_const).inter
    ((isClosed_le continuous_const hy).inter ((isClosed_le (hy.mul continuous_const) (ht.mul continuous_const)).inter
      (isClosed_le (ht.mul continuous_const) (hy.mul continuous_const)))))

theorem isOpen_wedge (a₁ a₂ : ℝ) : IsOpen (wedge a₁ a₂) :=
  continuousOn_misnerRapidity.isOpen_inter_preimage isOpen_misnerDomain isOpen_Ioo

theorem wedge_subset_hull (a₁ a₂ : ℝ) : wedge a₁ a₂ ⊆ hull a₁ a₂ := fun _ hw =>
  Or.inl ⟨hw.1, Ioo_subset_Icc_self hw.2⟩

/-- **`U`**, the side `{|θ| < π/2, |t| < y₂}` of `c̃`, as an open set. -/
abbrev side : Opens (AdSCover 2) := ⟨misnerDomain, isOpen_misnerDomain⟩

/-- **`D`**, the complement of `V ∪ S₁ ∪ S₂ ∪ c̃`, as an open set. -/
def rest (a₁ a₂ : ℝ) : Opens (AdSCover 2) := ⟨(hull a₁ a₂)ᶜ, (isClosed_hull a₁ a₂).isOpen_compl⟩

theorem mem_rest_iff_of_domain {a₁ a₂ : ℝ} {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    w ∈ rest a₁ a₂ ↔ misnerRapidity w < a₁ ∨ a₂ < misnerRapidity w := by
  change ¬ ((w ∈ misnerDomain ∧ a₁ ≤ misnerRapidity w ∧ misnerRapidity w ≤ a₂) ∨ w ∈ adsInstLift) ↔ _
  have h1 : w ∉ adsInstLift := fun h => line_notMem_domain h hw
  rw [or_iff_left h1, and_iff_right hw, not_and_or, not_le, not_le]

/-- The complement of `V` is `D ∪ S₁ ∪ S₂ ∪ c̃`. -/
theorem mem_compl_wedge_iff {a₁ a₂ : ℝ} (w : AdSCover 2) : w ∈ (wedge a₁ a₂)ᶜ ↔
    w ∈ rest a₁ a₂ ∨ (w ∈ misnerDomain ∧ (misnerRapidity w = a₁ ∨ misnerRapidity w = a₂)) ∨ w ∈ adsInstLift := by
  by_cases hl : w ∈ adsInstLift
  · exact iff_of_true (fun h1 => line_notMem_domain hl h1.1) (Or.inr (Or.inr hl))
  by_cases hw : w ∈ misnerDomain
  · rw [mem_rest_iff_of_domain hw]
    simp only [wedge, mem_compl_iff, mem_setOf_eq, hw, true_and, hl, or_false, mem_Ioo, not_and_or, not_lt]
    constructor
    · rintro (h1 | h1)
      · rcases h1.lt_or_eq with h1 | h1
        · exact Or.inl (Or.inl h1)
        · exact Or.inr (Or.inl h1)
      · rcases h1.lt_or_eq with h1 | h1
        · exact Or.inl (Or.inr h1)
        · exact Or.inr (Or.inr h1.symm)
    · rintro ((h1 | h1) | (h1 | h1))
      · exact Or.inl h1.le
      · exact Or.inr h1.le
      · exact Or.inl h1.le
      · exact Or.inr h1.ge
  · refine iff_of_true (fun h1 => hw h1.1) (Or.inl ?_)
    rintro (h1 | h1)
    · exact hw h1.1
    · exact hl h1

/-- **The gluing of `S₁` to `S₂` by the boost of rapidity `a₂ − a₁`** has the form of `GX.AdSPhotonSpace.IsSlopeGlue`: the closed set
is the complement of `V`, the face `S₁`, the function the rapidity on `U`, and the fixed set `c̃` alone. -/
theorem isSlopeGlue {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    IsSlopeGlue (rest a₁ a₂) side adsInstLift (wedge a₁ a₂)ᶜ (misnerHalfPlane a₁)
      misnerRapidity (adsBoost (a₂ - a₁)) a₁ (a₂ - a₁) where
  pos := sub_pos.2 h
  cont := continuousOn_misnerRapidity
  maps := fun w hw => adsBoost_mem_misner _ hw
  maps_symm := fun w hw => by
    have : (adsBoost (a₂ - a₁)).symm w = adsBoost (-(a₂ - a₁)) w := by
      rw [Homeomorph.symm_apply_eq, ← adsBoost_add, add_neg_cancel, adsBoost_zero]; rfl
    rw [this]; exact adsBoost_mem_misner _ hw
  shift := fun w hw => misnerRapidity_adsBoost _ hw
  inter := fun w hw => by rw [add_sub_cancel]; exact mem_rest_iff_of_domain hw
  isClosed := (isOpen_wedge a₁ a₂).isClosed_compl
  mem_F := fun w => by rw [add_sub_cancel]; exact mem_compl_wedge_iff w
  mem_P := fun w => Iff.rfl
  nonempty := by
    obtain ⟨h1, -, h2⟩ := misnerLift_spec (p := ((2, 0), a₁)) (by
      show √(1 + (0 : ℝ) ^ 2) < 2
      rw [Real.sqrt_lt' two_pos]; norm_num)
    exact ⟨_, h1, h2⟩
  isClosed_L := isClosed_line
  disj_E := fun w hw => line_notMem_domain hw
  disj_D := fun w hw h1 => h1 (Or.inr hw)
  fix := fun w hw => adsBoost_line _ (Or.inl hw)
  closure_P := (closure_misnerHalfPlane a₁).1.subset

/-- **`S_a` is acausal** in `ũAdS₃`: two points of `S_a` that are causally related are equal. -/
theorem halfPlane_acausal (a : ℝ) {v w : AdSCover 2} (hv : v ∈ misnerHalfPlane a) (hw : w ∈ misnerHalfPlane a)
    (h : adsCoverCausality.le ⊤ v w) : v = w := by
  have hS : ∀ z ∈ misnerHalfPlane a, (adsBoost (-a) z).angle = 0 := fun z hz =>
    (misnerRapidity_pos_iff (adsBoost_mem_misner _ hz.1)).2.1 (by rw [misnerRapidity_adsBoost _ hz.1, hz.2]; ring)
  have h1 := (adsCoverCausality_le_iff_adsSphDist (U := ⊤) fun _ _ _ => trivial).1
    (((isAdsLift_adsBoost (-a)).le_top_iff v w).2 h)
  rw [hS v hv, hS w hw, sub_zero] at h1
  have h2 := le_antisymm h1 (adsSphDist_nonneg _ _)
  have e : ∀ z ∈ misnerHalfPlane a, adsBoost (-a) z = AdSCover.mk 0 (adsBoost (-a) z).space := fun z hz =>
    ext_iff'.2 ⟨hS z hz, rfl⟩
  rw [e v hv, e w hw, AdSHemi.adsSphDist_eq_zero_iff] at h2
  exact (adsBoost (-a)).injective (by rw [e v hv, e w hw, h2])

/-- The boosts of a point of `U` tend to it. -/
theorem tendsto_adsBoost {w : AdSCover 2} (hw : w ∈ misnerDomain) : Tendsto (fun t => adsBoost t w) (𝓝 0) (𝓝 w) := by
  have h := (Datum.Dom.continuous_pt.comp (ShiftQuotient.misnerCoord.continuous_flow (ζ := 1) (Datum.Dom.mk w hw))).tendsto 0
  have e : adsBoost 0 w = w := by rw [adsBoost_zero]; rfl
  change Tendsto (fun t => adsBoost t w) (𝓝 0) (𝓝 (adsBoost 0 w)) at h
  rwa [e] at h

/-- **`closure V = V ∪ S₁ ∪ S₂ ∪ c̃`, and `closure D` is the complement of `V`**: removing `V` leaves the closure of `D`. -/
theorem closure_wedge {a₁ a₂ : ℝ} (h : a₁ < a₂) :
    closure (wedge a₁ a₂) = wedge a₁ a₂ ∪ misnerHalfPlane a₁ ∪ misnerHalfPlane a₂ ∪ adsInstLift ∧
      closure (rest a₁ a₂ : Set (AdSCover 2)) = (wedge a₁ a₂)ᶜ ∧
      (rest a₁ a₂ : Set (AdSCover 2)) = (closure (wedge a₁ a₂))ᶜ := by
  have key : ∀ (A : Set (AdSCover 2)) (T : Set ℝ) (w : AdSCover 2) (hw : w ∈ misnerDomain),
      (∃ᶠ t in 𝓝 0, misnerRapidity w + t ∈ T) → (∀ v ∈ misnerDomain, misnerRapidity v ∈ T → v ∈ A) → w ∈ closure A := by
    intro A T w hw hT hA
    refine mem_closure_iff_frequently.2 ((tendsto_adsBoost hw).frequently (hT.mono fun t ht => hA _ (adsBoost_mem_misner t hw) ?_))
    rwa [misnerRapidity_adsBoost t hw]
  have fr : ∀ s : Set ℝ, (𝓝[s] (0 : ℝ)).NeBot → ∀ P : ℝ → Prop, (∀ᶠ t in 𝓝[s] (0 : ℝ), P t) → ∃ᶠ t in 𝓝 (0 : ℝ), P t :=
    fun s hs P hP => (hP.frequently).filter_mono nhdsWithin_le_nhds
  have e1 : hull a₁ a₂ = wedge a₁ a₂ ∪ misnerHalfPlane a₁ ∪ misnerHalfPlane a₂ ∪ adsInstLift := by
    ext w
    constructor
    · rintro (⟨hw, h1, h2⟩ | hw)
      · rcases h1.eq_or_lt with h1 | h1
        · exact Or.inl (Or.inl (Or.inr ⟨hw, h1.symm⟩))
        · rcases h2.eq_or_lt with h2 | h2
          · exact Or.inl (Or.inr ⟨hw, h2⟩)
          · exact Or.inl (Or.inl (Or.inl ⟨hw, h1, h2⟩))
      · exact Or.inr hw
    · rintro (((hw | hw) | hw) | hw)
      · exact wedge_subset_hull _ _ hw
      · exact Or.inl ⟨hw.1, hw.2.ge, hw.2.trans_le h.le⟩
      · exact Or.inl ⟨hw.1, h.le.trans hw.2.ge, hw.2.le⟩
      · exact Or.inr hw
  have e2 : closure (wedge a₁ a₂) = hull a₁ a₂ := by
    refine Subset.antisymm (closure_minimal (wedge_subset_hull _ _) (isClosed_hull _ _)) ?_
    rw [e1]
    rintro w (((hw | hw) | hw) | hw)
    · exact subset_closure hw
    · refine key _ (Ioo a₁ a₂) w hw.1 (fr (Ioi 0) inferInstance _ ?_) fun v hv hv' => ⟨hv, hv'⟩
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 h)] with t ht
      rw [hw.2]; constructor <;> linarith [ht.1, ht.2]
    · refine key _ (Ioo a₁ a₂) w hw.1 (fr (Iio 0) inferInstance _ ?_) fun v hv hv' => ⟨hv, hv'⟩
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 h)] with t ht
      rw [hw.2]; constructor <;> linarith [ht.1, ht.2]
    · refine closure_mono (s := misnerHalfPlane ((a₁ + a₂) / 2)) (fun v hv => show v ∈ wedge a₁ a₂ from ⟨hv.1, ?_⟩)
        ((closure_misnerHalfPlane _).1.symm.subset (Or.inr hw))
      rw [hv.2]; constructor <;> linarith
  refine ⟨e2.trans e1, ?_, by rw [e2]; rfl⟩
  refine Subset.antisymm (closure_minimal (compl_subset_compl.2 (wedge_subset_hull _ _))
    (isOpen_wedge a₁ a₂).isClosed_compl) fun w hw => ?_
  have hA : ∀ v ∈ misnerDomain, misnerRapidity v ∈ Iio a₁ ∪ Ioi a₂ → v ∈ (rest a₁ a₂ : Set (AdSCover 2)) :=
    fun v hv hv' => (mem_rest_iff_of_domain hv).2 hv'
  rcases (mem_compl_wedge_iff w).1 hw with hw | ⟨hw, h1 | h1⟩ | hw
  · exact subset_closure hw
  · refine key _ _ w hw (fr (Iio 0) inferInstance _ ?_) hA
    filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
    exact Or.inl (mem_Iio.2 (by linarith))
  · refine key _ _ w hw (fr (Ioi 0) inferInstance _ ?_) hA
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Or.inr (mem_Ioi.2 (by linarith))
  · refine closure_mono (s := misnerHalfPlane (a₂ + 1)) (fun v hv => hA v hv.1 (Or.inr ?_))
      ((closure_misnerHalfPlane _).1.symm.subset (Or.inr hw))
    show a₂ < _
    rw [hv.2]; linarith

/-- **The gluing isometry is no further choice**: exactly one lift to `ũAdS₃` of an element of `G₋₁` fixes every point of `c̃` and
carries `S₁` onto `S₂`, the boost of rapidity `a₂ − a₁`. -/
theorem glue_unique {a₁ a₂ : ℝ} {g : kGroup (-1) 2} {φ : AdSCover 2 ≃ₜ AdSCover 2} (hφ : IsAdsLift g φ)
    (hfix : ∀ w ∈ adsInstLift, φ w = w) (h12 : φ '' misnerHalfPlane a₁ = misnerHalfPlane a₂) :
    φ = adsBoost (a₂ - a₁) := by
  have hc : ∀ b, adsGeodPt b ∈ adsInstLift := fun b => by rw [adsInstLift_eq_range]; exact ⟨b, rfl⟩
  have hg : ∀ b, (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap (adsGeodPt b)) = adsCoverMap (adsGeodPt b) := fun b => by
    have := hφ.coe (adsGeodPt b)
    rw [hfix _ (hc b)] at this
    exact this.symm
  have e : ∀ b, adsCoverMap (adsGeodPt b) = √(1 + b ^ 2) • kBase 2 + b • adsBTZE1 := fun b => by
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [adsCoverMap, adsGeodPt, kBase, adsBTZE1, eSp, adsRad, norm_smul]
  have h0 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by simpa [e] using hg 0
  have h1 : (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) adsBTZE1 = adsBTZE1 := by simpa [e, h0] using hg 1
  obtain ⟨ζ, rfl⟩ := exists_adsBTZGamma_of_fix h0 h1
  have h2 : φ = adsBoost ζ := hφ.eq_of_apply_eq (isAdsLift_adsBoost ζ) (z := adsGeodPt 0)
    (by rw [hfix _ (hc 0), adsBoost_line _ (Or.inl (hc 0))])
  rw [h2, adsBoost_image_misnerHalfPlane] at h12
  obtain ⟨w, hw⟩ := (isSlopeGlue (a₁ := a₁ + ζ) (a₂ := a₁ + ζ + 1) (by linarith)).nonempty
  have h3 := (h12 ▸ hw).2
  rw [h2, show ζ = a₂ - a₁ by linarith [hw.2.symm.trans h3]]

/-! ## 3. The directions of `S_a` at `p`, and the chart of `ũAdS₃` along `c̃` -/

/-- The vector `(sinh a; 0, cosh a)`, normal to `p`: the direction of `S_a`. -/
def spaceVec (a : ℝ) : 𝕄 := (Real.sinh a, Real.cosh a • eSp 1)

theorem spaceVec_coords (a : ℝ) : (spaceVec a).1 = Real.sinh a ∧ (spaceVec a).2 0 = 0 ∧
    (spaceVec a).2 1 = Real.cosh a := by
  refine ⟨rfl, ?_, ?_⟩ <;> simp [spaceVec, eSp]

theorem tpMk_ne_zero_of_pos {u : 𝕄} (hu : 0 < u.2 1) : tpMk p₁ u ≠ 0 := by
  intro h
  obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p₁).1 h
  have h1 : u.2 1 = c * (p₁ : 𝕄).2 1 := by rw [hc]; rfl
  rw [adsBTZ_isoBasePt_coords.2.2, mul_zero] at h1
  exact hu.ne' h1

theorem tpMk_spaceVec_ne (a : ℝ) : tpMk p₁ (spaceVec a) ≠ 0 :=
  tpMk_ne_zero_of_pos ((spaceVec_coords a).2.2 ▸ Real.cosh_pos a)

/-- **The direction of `S_a` at `p`**: the ray of `(sinh a; 0, cosh a)` in `T_p HS²`. -/
def spaceDir (a : ℝ) : Link p₁ := dirOf p₁ (spaceVec a)

theorem dirOf_eq_spaceDir_iff {u : 𝕄} (hu : tpMk p₁ u ≠ 0) (a : ℝ) :
    dirOf p₁ u = spaceDir a ↔ 0 < u.2 1 ∧ u.1 * Real.cosh a = u.2 1 * Real.sinh a := by
  obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
  obtain ⟨h0, h1, h2⟩ := spaceVec_coords a
  have hc := Real.cosh_pos a
  constructor
  · intro h
    obtain ⟨k, c, hk, e⟩ := exists_eq_smul_add_of_dirOf_eq p₁ hu (tpMk_spaceVec_ne a) h
    have e0 : u.1 = k * Real.sinh a := by
      rw [e]; show k * (spaceVec a).1 + c * (p₁ : 𝕄).1 = _; rw [h0, p0]; ring
    have e2 : u.2 1 = k * Real.cosh a := by
      rw [e]; show k * (spaceVec a).2 1 + c * (p₁ : 𝕄).2 1 = _; rw [h2, p2]; ring
    rw [e0, e2]
    exact ⟨mul_pos hk hc, by ring⟩
  · rintro ⟨h3, h4⟩
    have hρ := div_pos h3 hc
    rw [spaceDir, ← dirOf_smul_of_pos p₁ (tpMk_spaceVec_ne a) hρ]
    refine dirOf_congr p₁ ((tpMk_eq_tpMk_iff p₁).2 ⟨u.2 0, adsBTZ_mink_ext ?_ ?_ ?_⟩)
    · show u.1 = u.2 1 / Real.cosh a * (spaceVec a).1 + u.2 0 * (p₁ : 𝕄).1
      rw [h0, p0]; field_simp; linarith
    · show u.2 0 = u.2 1 / Real.cosh a * (spaceVec a).2 0 + u.2 0 * (p₁ : 𝕄).2 0
      rw [h1, p1]; ring
    · show u.2 1 = u.2 1 / Real.cosh a * (spaceVec a).2 1 + u.2 0 * (p₁ : 𝕄).2 1
      rw [h2, p2]; field_simp; ring

/-- `B_c` adds `c` to `a`. -/
theorem boost_spaceVec (c a : ℝ) : (𝐁 c) (spaceVec a) = spaceVec (a + c) := by
  obtain ⟨h0, h1, h2⟩ := spaceVec_coords a
  obtain ⟨g0, g1, g2⟩ := spaceVec_coords (a + c)
  obtain ⟨b0, b1, b2⟩ := adsBTZBoost_coords c (spaceVec a)
  refine adsBTZ_mink_ext ?_ ?_ ?_
  · rw [b0, g0, h0, h2, Real.sinh_add]; ring
  · rw [b1, g1, h1]
  · rw [b2, g2, h0, h2, Real.cosh_add]; ring

theorem boost_smul_spaceDir (c a : ℝ) : boostGammaP c • spaceDir a = spaceDir (a + c) := by
  rw [spaceDir, ← dirOf_gammaP p₁ (boostGammaP c) (tpMk_spaceVec_ne a)]
  exact congrArg (dirOf p₁) (boost_spaceVec c a)

theorem spaceDir_injective : Function.Injective spaceDir := fun a a' h => by
  obtain ⟨-, h1⟩ := (dirOf_eq_spaceDir_iff (tpMk_spaceVec_ne a) a').1 h
  obtain ⟨h0, -, h2⟩ := spaceVec_coords a
  rw [h0, h2] at h1
  have h3 : Real.sinh (a - a') = 0 := by rw [Real.sinh_sub]; linarith
  linarith [Real.sinh_eq_zero.1 h3]

theorem spaceDir_ne_neg (a a' : ℝ) : spaceDir a ≠ -spaceDir a' := fun h => by
  have key : ∀ a, 0 < (dsProj p₁ (spaceDir a)).2 1 := fun a => by
    rw [spaceDir, dsProj_dirOf p₁ (tpMk_spaceVec_ne a)]
    show 0 < ‖tpMk p₁ (spaceVec a)‖⁻¹ * (perpLin p₁ (spaceVec a)).2 1
    rw [(perpLin_isoBasePt _).2.2, (spaceVec_coords a).2.2]
    exact mul_pos (inv_pos.2 (norm_pos_iff.2 (tpMk_spaceVec_ne a))) (Real.cosh_pos a)
  have h1 := congrArg (fun σ : Link p₁ => (dsProj p₁ σ).2 1) h
  have h2 : (dsProj p₁ (-spaceDir a' : Link p₁)).2 1 = -(dsProj p₁ (spaceDir a')).2 1 := by
    rw [coe_neg_sphere, map_neg]; rfl
  have h3 : (dsProj p₁ (spaceDir a)).2 1 = -(dsProj p₁ (spaceDir a')).2 1 := h1.trans h2
  linarith [key a, key a']

/-- The directions of `S_a` are space-like. -/
theorem spaceDir_spacelike (a : ℝ) : 0 < Causal.Flat.minkQ (dsProj p₁ (spaceDir a)) := by
  obtain ⟨h0, -, h2⟩ := spaceVec_coords a
  obtain ⟨g0, g1, g2⟩ := perpLin_isoBasePt (spaceVec a)
  rw [spaceDir, dsProj_dirOf p₁ (tpMk_spaceVec_ne a), Causal.Flat.minkQ_smul, minkQ_two, g0, g1, g2, h0, h2]
  have := pow_pos (inv_pos.2 (norm_pos_iff.2 (tpMk_spaceVec_ne a))) 2
  have e := Real.cosh_sq_sub_sinh_sq a
  refine mul_pos this ?_
  linarith

theorem continuous_spaceDir : Continuous spaceDir :=
  (continuousOn_dirOf p₁).comp_continuous
    (Real.continuous_sinh.prodMk (Real.continuous_cosh.smul continuous_const)) tpMk_spaceVec_ne

/-- **The sense of the directions of `S_a` on the oriented circle of directions at `p`**: they have lifts `T a` through
`linkCover`, `T` continuous and strictly **increasing** (the time-like directions have decreasing ones,
`GX.exists_strictAnti_lift_adsRapidityDir`), of total variation at most `1`. -/
theorem exists_strictMono_lift_spaceDir {θ : TpHS p₁ ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p₁ θ) :
    ∃ T : ℝ → ℝ, Continuous T ∧ StrictMono T ∧ (∀ a, linkCover p₁ θ (T a) = spaceDir a) ∧
      ∀ a a', T a < T a' + 1 := by
  obtain ⟨e₀, he₀⟩ := linkCover_surjective p₁ θ (spaceDir 0)
  obtain ⟨T, ⟨-, hT⟩, -⟩ := (isCoveringMap_linkCover p₁ θ).existsUnique_continuousMap_lifts
    ⟨spaceDir, continuous_spaceDir⟩ 0 e₀ he₀
  have hT : ∀ a, linkCover p₁ θ (T a) = spaceDir a := fun a => congrFun hT a
  have hTc := T.continuous
  have hlt : ∀ a a', T a < T a' + 1 := by
    intro a a'
    by_contra hcon
    rw [not_lt] at hcon
    have hc : Continuous fun x => T x - T a' := hTc.sub continuous_const
    obtain ⟨x, -, hx⟩ := intermediate_value_uIcc (a := a') (b := a) hc.continuousOn
      (show (1 : ℝ) ∈ uIcc _ _ from Set.mem_uIcc.2 (Or.inl ⟨by simp, by linarith⟩))
    refine spaceDir_ne_neg x a' ?_
    rw [← hT, ← hT, ← linkCover_add_one, show T a' + 1 = T x by simp only at hx; linarith]
  refine ⟨T, hTc, ?_, hT, hlt⟩
  -- the sense, from `vol3 p v v' > 0`
  have hv : ∀ a, ∃ k : ℝ, 0 < k ∧ tpMk p₁ (k • spaceVec a) = ((spaceDir a : Link p₁) : TpHS p₁) := fun a => by
    have h0 := tpMk_spaceVec_ne a
    refine ⟨‖tpMk p₁ (spaceVec a)‖⁻¹, inv_pos.2 (norm_pos_iff.2 h0), ?_⟩
    rw [spaceDir, coe_dirOf p₁ h0]; exact Submodule.Quotient.mk_smul _ _ _
  have key : ∀ a a', T a < T a' → a < a' := by
    intro a a' h
    obtain ⟨k, hk, e⟩ := hv a
    obtain ⟨k', hk', e'⟩ := hv a'
    have hpos := CutGlue.vol3_linkCover_pos hθ h (hlt a' a) (e.trans (congrArg _ (hT a).symm))
      (e'.trans (congrArg _ (hT a').symm))
    obtain ⟨p0, p1, p2⟩ := adsBTZ_isoBasePt_coords
    obtain ⟨h0, h1, h2⟩ := spaceVec_coords a
    obtain ⟨g0, g1, g2⟩ := spaceVec_coords a'
    rw [vol3_eq, p0, p1, p2] at hpos
    have hpos : 0 < 0 * (_) - 1 * (k * (spaceVec a).1 * (k' * (spaceVec a').2 1) -
        k * (spaceVec a).2 1 * (k' * (spaceVec a').1)) + 0 * _ := hpos
    rw [h0, h2, g0, g2] at hpos
    have h3 : 0 < (k * k') * Real.sinh (a' - a) := by rw [Real.sinh_sub]; linear_combination hpos
    linarith [Real.sinh_pos_iff.1 ((mul_pos_iff_of_pos_left (mul_pos hk hk')).1 h3)]
  intro a a' h
  rcases lt_trichotomy (T a) (T a') with h1 | h1 | h1
  · exact h1
  · exact absurd (spaceDir_injective (by rw [← hT, ← hT, h1])) h.ne
  · exact absurd (key _ _ h1) (not_lt.2 h.le)

/-- The angle, `t` and `y₂` of the point of the chart: `t = M u_t`, `y₂ = M u₂`, `M > 0`, and the angle is in `]−π/2, π/2[` as soon as
`|u_t| < u₂`. -/
theorem coneLift_coords (u : 𝕄) : ∃ M : ℝ, 0 < M ∧ (adsCoverMap (adsConeLift 1 u)).2.1 = M * u.1 ∧
    (adsConeLift 1 u).space 1 = M * u.2 1 ∧
      (|u.1| < u.2 1 → -(π / 2) < (adsConeLift 1 u).angle ∧ (adsConeLift 1 u).angle < π / 2) := by
  have hm := adsConeLift_mem (Or.inl rfl) u
  have e := adsCoverMap_adsConeLift (Or.inl rfl) u
  rw [one_smul] at e
  have hM := kStrM_pos (-1 * Causal.Flat.minkQ u)
  have h1 : (adsCoverMap (adsConeLift 1 u)).2.1 = kStrM (-1 * Causal.Flat.minkQ u) * u.1 := by rw [e]; rfl
  have h2 : (adsConeLift 1 u).space 1 = kStrM (-1 * Causal.Flat.minkQ u) * u.2 1 := by
    change (adsCoverMap (adsConeLift 1 u)).2.2 1 = _; rw [e]; rfl
  refine ⟨_, hM, h1, h2, fun hu => ?_⟩
  set w := adsConeLift 1 u
  have h3 : |(adsCoverMap w).2.1| < w.space 1 := by
    rw [h1, h2, abs_mul, abs_of_pos hM]; exact mul_lt_mul_of_pos_left hu hM
  have hr := adsRad_pos w.space
  have hx : (adsCoverMap w).1 = adsRad w.space * Real.cos w.angle := rfl
  have ht : (adsCoverMap w).2.1 = adsRad w.space * Real.sin w.angle := rfl
  have h4 : (adsCoverMap w).1 ^ 2 + (adsCoverMap w).2.1 ^ 2 = 1 + w.space 0 ^ 2 + w.space 1 ^ 2 := by
    rw [hx, ht, ← adsRad_sq_two]; linear_combination adsRad w.space ^ 2 * Real.sin_sq_add_cos_sq w.angle
  have h5 := sq_lt_sq' (abs_lt.1 h3).1 (abs_lt.1 h3).2
  have h6 := hm.2
  rw [one_mul] at h6
  have h7 : 0 < (adsCoverMap w).1 := by nlinarith [sq_nonneg (w.space 0)]
  have h8 := hm.1
  rw [Real.arccos_one, sub_zero, abs_lt] at h8
  rw [hx] at h7
  have h9 : 0 < Real.cos w.angle := (mul_pos_iff_of_pos_left hr).1 h7
  constructor
  · by_contra hc
    rw [not_lt] at hc
    refine absurd h9 (not_lt.2 ?_)
    rw [← Real.cos_neg]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
  · by_contra hc
    exact absurd h9 (not_lt.2 (Real.cos_nonpos_of_pi_div_two_le_of_le (not_lt.1 hc) (by linarith [Real.pi_pos])))

/-- **`U` in the chart**: `|u_t| < u₂`. -/
theorem coneLift_mem_domain_iff (u : 𝕄) : adsConeLift 1 u ∈ misnerDomain ↔ |u.1| < u.2 1 := by
  obtain ⟨M, hM, h1, h2, h3⟩ := coneLift_coords u
  have h4 : |(adsCoverMap (adsConeLift 1 u)).2.1| < (adsConeLift 1 u).space 1 ↔ |u.1| < u.2 1 := by
    rw [h1, h2, abs_mul, abs_of_pos hM, mul_lt_mul_iff_right₀ hM]
  exact ⟨fun h => h4.1 h.2.2, fun h => ⟨(h3 h).1, (h3 h).2, h4.2 h⟩⟩

/-- **`S_a` in the chart**: the point is on `S_a` iff the direction of `u` at `p` is that of `S_a`. -/
theorem coneLift_mem_halfPlane_iff (a : ℝ) (u : 𝕄) : adsConeLift 1 u ∈ misnerHalfPlane a ↔
    tpMk p₁ u ≠ 0 ∧ dirOf p₁ u = spaceDir a := by
  obtain ⟨M, hM, h1, h2, h3⟩ := coneLift_coords u
  have h4 : 0 < u.2 1 → u.1 * Real.cosh a = u.2 1 * Real.sinh a → |u.1| < u.2 1 := fun h5 h6 => by
    have hc := Real.cosh_pos a
    have h7 : |u.1| * Real.cosh a < u.2 1 * Real.cosh a := by
      rw [← abs_of_pos hc, ← abs_mul, h6, abs_mul, abs_of_pos h5, abs_of_pos hc, Real.abs_sinh]
      exact mul_lt_mul_of_pos_left ((Real.sinh_lt_cosh _).trans_eq (Real.cosh_abs _)) h5
    exact lt_of_mul_lt_mul_right h7 hc.le
  rw [mem_misnerHalfPlane_iff, h1, h2, mul_pos_iff_of_pos_left hM, mul_assoc, mul_assoc, mul_right_inj' hM.ne']
  constructor
  · rintro ⟨-, h5, h6⟩
    have h7 := tpMk_ne_zero_of_pos h5
    exact ⟨h7, (dirOf_eq_spaceDir_iff h7 a).2 ⟨h5, h6⟩⟩
  · rintro ⟨h7, h8⟩
    obtain ⟨h5, h6⟩ := (dirOf_eq_spaceDir_iff h7 a).1 h8
    exact ⟨h3 (h4 h5 h6), h5, h6⟩

/-- **`V` in the chart**: the directions of the `S_a`, `a₁ < a < a₂`. -/
theorem coneLift_mem_wedge_iff (a₁ a₂ : ℝ) (u : 𝕄) : adsConeLift 1 u ∈ wedge a₁ a₂ ↔
    tpMk p₁ u ≠ 0 ∧ dirOf p₁ u ∈ spaceDir '' Ioo a₁ a₂ := by
  have h : adsConeLift 1 u ∈ wedge a₁ a₂ ↔ ∃ a ∈ Ioo a₁ a₂, adsConeLift 1 u ∈ misnerHalfPlane a :=
    ⟨fun h => ⟨_, h.2, h.1, rfl⟩, fun ⟨a, ha, h1, h2⟩ => ⟨h1, h2 ▸ ha⟩⟩
  simp only [h, coneLift_mem_halfPlane_iff, mem_image]
  exact ⟨fun ⟨a, ha, h1, h2⟩ => ⟨h1, a, ha, h2.symm⟩, fun ⟨h1, a, ha, h2⟩ => ⟨a, ha, h1, h2.symm⟩⟩

theorem coneLift_mem_line_iff (u : 𝕄) : adsConeLift 1 u ∈ adsInstLift ↔ tpMk p₁ u = 0 := by
  refine ⟨fun h => (adsConeLift_mem_lines_iff (Or.inl rfl) u).1 (Or.inl h), fun h => ?_⟩
  obtain ⟨b, rfl⟩ := (tpMk_eq_zero_iff p₁).1 h
  rw [adsConeLift_smul_pt (Or.inl rfl), Real.arccos_one, one_mul, adsInstLift_eq_range]
  exact ⟨b, rfl⟩

/-- **The boost of `ũAdS₃` in the chart is the linear map `B_c`**, at every vector. -/
theorem adsBoost_coneLift (c : ℝ) (u : 𝕄) : adsBoost c (adsConeLift 1 u) = adsConeLift 1 ((𝐁 c) u) := by
  have hA : Continuous fun u : 𝕄 => (𝐁 c) u := LinearMap.continuous_of_finiteDimensional (𝐁 c).toLinearMap
  refine congrFun (isCoveringMap_adsCover.eq_of_comp_eq (g₁ := fun u => adsBoost c (adsConeLift 1 u))
    (g₂ := fun u => adsConeLift 1 ((𝐁 c) u)) ((adsBoost c).continuous.comp (continuous_adsConeLift 1))
    ((continuous_adsConeLift 1).comp hA) (funext fun u => Subtype.ext ?_) 0 ?_) u
  · show (adsCover (adsBoost c (adsConeLift 1 u)) : KAmb 2) = adsCoverMap (adsConeLift 1 _)
    rw [(isAdsLift_adsBoost c).coe, coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul,
      adsCoverMap_adsConeLift (Or.inl rfl), one_smul, kStraight_lorentz _ (HS.boost 1 c).2]
    rfl
  · show adsBoost c (adsConeLift 1 0) = adsConeLift 1 ((𝐁 c) 0)
    rw [map_zero]
    exact adsBoost_line c (Or.inl ((coneLift_mem_line_iff 0).2 ((tpMk_eq_zero_iff p₁).2 ⟨0, by simp⟩)))

/-- The chart covers the whole line. -/
theorem line_subset_range : adsInstLift ⊆ range (adsConeLift 1) := by
  rw [adsInstLift_eq_range]
  rintro _ ⟨b, rfl⟩
  exact ⟨b • (p₁ : 𝕄), by rw [adsConeLift_smul_pt (Or.inl rfl), Real.arccos_one, one_mul]; rfl⟩

/-! ## 4. The circle of the line -/

/-- **`Δ` is developing data of the link of `c̃` in the glued space, read in the chart `GX.adsConeLift 1`**: the circle is at the
direction `p` of `c̃`; for some oriented `θ` it is the link of the wedge `[a, b]` of the directions of `V̄`, `a` that of `S₁` and `b` that
of `S₂`, removed and glued by the boost of rapidity `a₁ − a₂`, which sends the direction of `S₂` to that of `S₁` and fixes no
direction of the wedge; and `Δ` reads the quotient (`GX.GammaLinkCircle.DevData.IsGlueLine`): the period begins at the direction of
`S₁` and the holonomy is the boost of rapidity `a₂ − a₁`, which glues `S₁` to `S₂`. -/
structure IsLine {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (a₁ a₂ : ℝ) : Prop where
  pt_eq : C.pt = p₁
  link : ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (a b : ℝ) (h : GammaP C.pt), a < b ∧ b < a + 1 ∧
    (h : Causal.Flat.lorentz 2) = HS.boost 1 (a₁ - a₂) ∧ C.IsWedgeLink θ a b h ∧
    linkCover C.pt θ a = dirOf C.pt (spaceVec a₁) ∧ linkCover C.pt θ b = dirOf C.pt (spaceVec a₂) ∧
    linkCover C.pt θ '' Ioo a b = (fun x => dirOf C.pt (spaceVec x)) '' Ioo a₁ a₂ ∧
    ∀ t ∈ Icc a b, h • linkCover C.pt θ t ≠ linkCover C.pt θ t
  hol : ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) = HS.boost 1 (a₂ - a₁)
  glue : Δ.IsGlueLine (wedge a₁ a₂)ᶜ (misnerHalfPlane a₁) adsInstLift (adsBoost (a₂ - a₁)) (adsConeLift 1)

/-- **The circle of the line exists**, for all `a₁ < a₂`. -/
theorem exists_isLine {a₁ a₂ : ℝ} (h12 : a₁ < a₂) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), IsLine Δ a₁ a₂ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent p₁
  obtain ⟨T, hTc, hT, hd, hlt⟩ := exists_strictMono_lift_spaceDir hθ
  have hab : T a₁ < T a₂ := hT h12
  have hsurj : ∀ t ∈ Icc (T a₁) (T a₂), ∃ x ∈ Icc a₁ a₂, T x = t := fun t ht =>
    intermediate_value_Icc h12.le hTc.continuousOn ht
  have hnf : ∀ t ∈ Icc (T a₁) (T a₂), boostGammaP (a₁ - a₂) • linkCover p₁ θ t ≠ linkCover p₁ θ t := by
    intro t ht e
    obtain ⟨x, -, rfl⟩ := hsurj t ht
    rw [hd, boost_smul_spaceDir] at e
    linarith [spaceDir_injective e]
  have himg : linkCover p₁ θ '' Ioo (T a₁) (T a₂) = spaceDir '' Ioo a₁ a₂ := by
    ext σ
    constructor
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨x, -, rfl⟩ := hsurj t (Ioo_subset_Icc_self ht)
      exact ⟨x, ⟨hT.lt_iff_lt.1 ht.1, hT.lt_iff_lt.1 ht.2⟩, (hd x).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T x, ⟨hT hx.1, hT hx.2⟩, hd x⟩
  have hinv : (boostGammaP (a₁ - a₂))⁻¹ = boostGammaP (a₂ - a₁) := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_)))
    show (𝐁 (a₁ - a₂)) ((𝐁 (a₂ - a₁)) v) = v
    rw [← adsBTZBoost_add, show a₁ - a₂ + (a₂ - a₁) = 0 by ring, adsBTZBoost_zero]
  obtain ⟨L, i, cs, hcs, hL, hw⟩ := exists_isWedgeLink p₁ hθ hab (by linarith [hlt a₂ a₁]) (boostGammaP (a₁ - a₂))
    (by rw [hd, hd, boost_smul_spaceDir]; congr 1; ring) (Or.inr hnf)
  have hq : 0 < Causal.Flat.minkQ (p₁ : 𝕄) := SingularHSStructure.isoBasePt_mem
  obtain ⟨-, Δ, d1, d2, d3, d4⟩ := hw.exists_devData hq.le hab hnf
  rw [hinv] at d2
  refine ⟨L, i, _, Δ, rfl, ⟨θ, T a₁, T a₂, boostGammaP (a₁ - a₂), hab, hlt a₂ a₁, rfl, hw, hd a₁, hd a₂, himg, hnf⟩,
    by rw [d2]; rfl, ?_, ⟨1, fun u => ?_⟩, coneLift_mem_line_iff, d3, fun u hu => ?_, fun u => ?_, fun u => ?_⟩
  · exact (isOpen_adsConeSheet 1).isOpenEmbedding_subtypeVal.comp (adsConeHomeo (Or.inl rfl)).isOpenEmbedding
  · rw [coe_adsCover, adsCoverMap_adsConeLift (Or.inl rfl), one_smul]; rfl
  · rw [d4]
    change ¬ _ ↔ ¬ _
    rw [coneLift_mem_wedge_iff, not_iff_not]
    exact (and_iff_right hu).trans (by rw [← himg])
  · rw [coneLift_mem_halfPlane_iff, d1]
    exact and_congr_right fun _ => by rw [← hd]
  · rw [adsBoost_coneLift, d2]; rfl

/-- **The four light-like directions at `p`, and all the time-like ones, are kept**: over a period the developing map takes every
direction outside `U`, that is `u₂ ≤ |u_t|`. Removing `V` removes space-like directions only, so the degree does not change. -/
theorem IsLine.kept {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {a₁ a₂ : ℝ}
    (h : IsLine Δ a₁ a₂) {u : 𝕄} (hu : tpMk C.pt u ≠ 0) (h1 : u.2 1 ≤ |u.1|) : dirOf C.pt u ∈ Δ.d '' Icc 0 1 :=
  (h.glue.image u hu).1 fun h2 => absurd ((coneLift_mem_domain_iff u).1 h2.1) (not_lt.2 h1)

theorem IsLine.pt_mem {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {a₁ a₂ : ℝ}
    (h : IsLine Δ a₁ a₂) : C.pt ∈ HS.piece 2 .deSitter := h.pt_eq ▸ SingularHSStructure.isoBasePt_mem

/-- **The holonomy of the line, and the way it moves the directions.** For an oriented `θ`, the circle has a lifted developing pair
of holonomy `δ² g`: `g` is hyperbolic with fixed points, lifts the boost of rapidity `a₁ − a₂`, sends the direction `b` of `S₂` to the
direction `a < b` of `S₁`; it moves every time-like direction to the right and every space-like one to the left. -/
theorem IsLine.exists_factor {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {a₁ a₂ : ℝ}
    (h : IsLine Δ a₁ a₂) : ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (g : GTilde) (a b : ℝ) (k : GammaP C.pt),
      IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D (GTilde.delta ^ (2 : ℤ) * g) ∧ (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧
      (k : Causal.Flat.lorentz 2) = HS.boost 1 (a₁ - a₂) ∧ (∀ t, linkCover C.pt θ (g t) = k • linkCover C.pt θ t) ∧
      a < b ∧ g b = a ∧ linkCover C.pt θ a = dirOf C.pt (spaceVec a₁) ∧ linkCover C.pt θ b = dirOf C.pt (spaceVec a₂) ∧
      (∀ t, linkCover C.pt θ t ∈ dsFutureDirs C.pt ∪ dsPastDirs C.pt → t < g t) ∧
      ∀ t, 0 < Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) → g t < t := by
  obtain ⟨θ, a, b, k, hab, -, hk, hw, la, lb, -, hnf⟩ := h.link
  obtain ⟨E, D, g, hD, h1, h2, h3, h4, h5, h6⟩ := hw.factor_spacelike_end h.pt_mem hab hnf (by
    rw [lb]
    have key : ∀ p : HS 2, p = p₁ → 0 < Causal.Flat.minkQ (dsProj p (dirOf p (spaceVec a₂))) := by
      rintro p rfl; exact spaceDir_spacelike a₂
    exact key _ h.pt_eq)
  exact ⟨θ, E, D, g, a, b, k, hw.1, hD, h1, h2, hk, h3, hab, h4, la, lb, h5, h6⟩

/-- **The type of the line, as computed**: `.spacelike true 2`, so space-like of degree `2`, positive in the literal convention and
not in that of record, not regular. -/
theorem IsLine.signs {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData} {a₁ a₂ : ℝ}
    (h : IsLine Δ a₁ a₂) : C.HasType (.spacelike true 2) ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  obtain ⟨θ, a, b, k, hab, -, hk, hw, la, lb, -, hnf⟩ := h.link
  refine hw.of_spacelike_end h.pt_mem hab hnf ?_
  rw [lb]
  have key : ∀ p : HS 2, p = p₁ → 0 < Causal.Flat.minkQ (dsProj p (dirOf p (spaceVec a₂))) := by
    rintro p rfl; exact spaceDir_spacelike a₂
  exact key _ h.pt_eq

/-! ## 5. The glued space is a singular AdS spacetime with one singular line -/

/-- **The glued space** (l.1270–1272): the complement of `V`, with `S₁` glued to `S₂` by the boost of rapidity `a₂ − a₁`; the quotient
topology. -/
abbrev Space (a₁ a₂ : ℝ) : Type := LeafQuot (wedge a₁ a₂)ᶜ (misnerHalfPlane a₁) (adsBoost (a₂ - a₁))

/-- The class map `ũAdS₃ ∖ V → Space`. -/
abbrev mk (a₁ a₂ : ℝ) : ((wedge a₁ a₂)ᶜ : Set (AdSCover 2)) → Space a₁ a₂ := cls _ _ _

/-- **The line `c`** of the glued space: the classes of the points of `c̃`. -/
def line (a₁ a₂ : ℝ) : Set (Space a₁ a₂) := mk a₁ a₂ '' {p | (p : AdSCover 2) ∈ adsInstLift}

section Space

variable {a₁ a₂ : ℝ} (h12 : a₁ < a₂) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}

/-- **The singular AdS structure of the glued space**, of record by DEC-371 (b): the glued regular structure of the complement of `c`, carried by the
inclusion. -/
def str : SingularKStructure (-1) (Space a₁ a₂) := (isSlopeGlue h12).spaceStructure (isAdsLift_adsBoost _)

/-- **Its singular set is `c`.** -/
theorem str_sing : (str h12).sing = line a₁ a₂ := (isSlopeGlue h12).spaceStructure_sing _

include h12 in
/-- **`c` is a closed embedded line** in the glued space. -/
theorem isClosedEmbedding_line : ∃ hF : ∀ b, adsGeodPt b ∈ (wedge a₁ a₂)ᶜ,
    IsClosedEmbedding (fun b => mk a₁ a₂ ⟨adsGeodPt b, hF b⟩) ∧ range (fun b => mk a₁ a₂ ⟨adsGeodPt b, hF b⟩) = line a₁ a₂ := by
  have hG := isSlopeGlue h12
  have hc : ∀ b, adsGeodPt b ∈ adsInstLift := fun b => by rw [adsInstLift_eq_range]; exact ⟨b, rfl⟩
  refine ⟨fun b h => line_notMem_domain (hc b) h.1, hG.isLeafGlue.isClosedEmbedding_cls_comp
    (AdSTachyonSpace.isClosedEmbedding_linePt 0) _ (fun b h => line_notMem_domain (hc b) h.1)
    fun b h => line_notMem_domain (hc b) ((hG.mem_image_P _).1 h).1, ?_⟩
  ext z
  constructor
  · rintro ⟨b, rfl⟩; exact ⟨_, hc b, rfl⟩
  · rintro ⟨⟨w, hw⟩, hwc, rfl⟩
    obtain ⟨b, rfl⟩ : w ∈ range adsGeodPt := adsInstLift_eq_range ▸ hwc
    exact ⟨b, rfl⟩

/-- The neighbourhood of the line covered by the chart contains the whole line. -/
theorem line_subset_nhd : line a₁ a₂ ⊆ glueNhd (wedge a₁ a₂)ᶜ (misnerHalfPlane a₁) (adsBoost (a₂ - a₁)) (adsConeLift 1) := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, line_subset_range hp, rfl⟩

/-- **The cone chart along `c`**, `e(𝔢(L)) ⇀ Space`, everywhere defined: `[[E s, t], r] ↦` the class of the point of `ũAdS₃` over
`Ξ(r (cos t p + sin t w(s)))`, for `s` in the period `[0, 1]`. -/
def lineChart (h : IsLine Δ a₁ a₂) : OpenPartialHomeomorph (Susp (BiSusp L)) (Space a₁ a₂) :=
  h.glue.lineChart (isSlopeGlue h12)

/-- **It is an isomorphism of singular AdS structures** from the whole of `e(𝔢(L))` onto an open neighbourhood of the whole line. -/
theorem isIso_lineChart (h : IsLine Δ a₁ a₂) :
    (Δ.liftedSusp.kSuspStructure (-1)).IsIso (str h12) (lineChart h12 h) ∧ (lineChart h12 h).source = univ ∧
      line a₁ a₂ ⊆ (lineChart h12 h).target :=
  ⟨h.glue.isIso_lineChart _ _, rfl, by
    rw [lineChart, h.glue.lineChart_target]; exact line_subset_nhd⟩

/-- **Every point of `c` is a singular-line point with link `𝔢(L)`.** -/
theorem isSingLinePointVia (h : IsLine Δ a₁ a₂) {x : Space a₁ a₂} (hx : x ∈ line a₁ a₂) :
    (str h12).IsSingLinePointVia x Δ := by
  obtain ⟨h1, -, h3⟩ := isIso_lineChart h12 h
  exact h1.symm.isSingLinePointVia (h3 hx) ((str_sing h12).symm ▸ hx)

include h12 in
/-- **The glued space is a 3-manifold**, at the points of `c` too. -/
theorem isTopologicalManifold : IsTopologicalManifold 3 (Space a₁ a₂) := by
  have hG := isSlopeGlue h12
  refine ⟨hG.isLeafGlue.t2Space, fun x => ?_⟩
  by_cases hx : x ∈ line a₁ a₂
  · obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
    refine ⟨(lineChart h12 h).symm.trans (suspHomeoR3 (BiSusp.homeomorphSph2
      (Classical.choice C.isCircle))).toOpenPartialHomeomorph, ?_⟩
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨(isIso_lineChart h12 h).2.2 hx, trivial⟩
  · obtain ⟨e₁, e₂⟩ := hG.isIsoEmbedding_pieces (isAdsLift_adsBoost (a₂ - a₁))
    rcases hG.cover ⟨x, hx⟩ with ⟨w, hw⟩ | ⟨w, hw⟩
    · obtain ⟨e, he⟩ := exists_chart_of_isIsoEmbedding e₁ w
      exact ⟨e, by rwa [Function.comp_apply, hw] at he⟩
    · obtain ⟨e, he⟩ := exists_chart_of_isIsoEmbedding e₂ w
      exact ⟨e, by rwa [Function.comp_apply, hw] at he⟩

/-- **A singular AdS spacetime, in the printed words of l.959–960**: every point of `c` has a neighbourhood isomorphic to the whole of
`e(𝔢(L))`. -/
theorem isSingularKSpacetimeLiteral : IsSingularKSpacetimeLiteral (-1) (Space a₁ a₂) (str h12) := by
  refine ⟨isTopologicalManifold h12, fun x hx => ?_⟩
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
  obtain ⟨h1, h2, h3⟩ := isIso_lineChart h12 h
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, (lineChart h12 h).symm,
    h3 (str_sing h12 ▸ hx), h2, h1.symm⟩

/-- The centred form: every singular point goes to the vertex of `e(𝔢(L))`. -/
theorem isSingularKSpacetimeCentred : IsSingularKSpacetimeCentred (-1) (Space a₁ a₂) (str h12) := by
  refine ⟨isTopologicalManifold h12, fun x hx => ?_⟩
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
  obtain ⟨φ, h1, h2, h3⟩ := isSingLinePointVia h12 h (str_sing h12 ▸ hx)
  exact ⟨BiSusp L, inferInstance, Δ.liftedSusp, Δ.isLiftedSingularHSSurface, φ, h1, h2, h3⟩

theorem isSingLinePoint {x : Space a₁ a₂} (hx : x ∈ line a₁ a₂) : (str h12).IsSingLinePoint x := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
  exact ⟨(str_sing h12).symm ▸ hx, L, inferInstance, C, Δ, isSingLinePointVia h12 h hx⟩

/-- **No point is an interaction.** -/
theorem no_interaction (x : Space a₁ a₂) : ¬ (str h12).IsInteraction x := by
  rw [SingularChartStructure.isInteraction_iff]
  exact fun ⟨hx, h⟩ => h (isSingLinePoint h12 (str_sing h12 ▸ hx))

/-- **`c` is a singular line**, and every singular line lies in it. -/
theorem isSingularLine : (str h12).IsSingularLine (line a₁ a₂) ∧ ∀ l, (str h12).IsSingularLine l → l ⊆ line a₁ a₂ := by
  obtain ⟨hF, h1, h2⟩ := isClosedEmbedding_line h12
  exact ⟨⟨h2 ▸ isConnected_range h1.continuous, (str_sing h12).symm.subset, fun x hx => isSingLinePoint h12 hx⟩,
    fun l hl => str_sing h12 ▸ hl.2.1⟩

/-- **The class of the points of `c`** (DEC-254): that of the space-like circles of type `.spacelike true 2`. -/
theorem hasLineClass {x : Space a₁ a₂} (hx : x ∈ line a₁ a₂) :
    (str h12).HasLineClass x (LinkType.spacelike true 2).antiClass := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
  exact ⟨L, inferInstance, C, Δ, isSingLinePointVia h12 h hx, by rw [GammaLinkCircle.hasType_iff.1 h.signs.1]⟩

/-- **The type and the two signs of every link** of a point of `c`, whatever the circle and the local model: type
`.spacelike true 2`, degree `2`; `IsPositive` (literal convention); not `IsPositiveGlue` (convention of record, DEC-232); not
regular. -/
theorem signs {x : Space a₁ a₂} (hx : x ∈ line a₁ a₂) (h : (str h12).IsSingLinePointVia x Δ) :
    C.HasType (.spacelike true 2) ∧ C.linkType.degree = 2 ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular := by
  have h1 := (hasLineClass h12 hx).unique ⟨L, inferInstance, C, Δ, h, rfl⟩
  have h2 := C.linkType.mem_antiClass_self
  rw [← h1, antiClass_spacelike] at h2
  have h3 : C.HasType (.spacelike true 2) := GammaLinkCircle.hasType_iff.2 h2
  exact ⟨h3, by rw [show C.linkType = _ from h2]; rfl, h3.spacelike_true_signs⟩

/-- **No point of `c` is regular in fact**: the holonomy of its links is not `1`. -/
theorem no_regular_extension {x : Space a₁ a₂} (hx : x ∈ line a₁ a₂) : ¬ (str h12).IsRegularInFact x := by
  obtain ⟨L, _, C, Δ, h⟩ := exists_isLine h12
  exact (isSingLinePointVia h12 h hx).no_regular_extension (h.glue.hol_ne_one (isSlopeGlue h12))

/-- **Off `c` the structure is that of `ũAdS₃`, glued by the boost, and this determines it.** The class map embeds `D`; the map `k` of `U`,
`k w = [w]` at rapidity `≤ a₁` and `k w = [B w]` at rapidity `≥ a₁`, `B` the boost of rapidity `a₂ − a₁`, embeds `U`; and a structure `S` on the
glued space for which the class map on `D` and `k` on one open `N`, `S₁ ⊆ N ⊆ U`, are embeddings has singular set `c`, and is
`GX.SpacelikeWedge.str` up to the identity. -/
theorem str_pieces : ∃ k : side → Space a₁ a₂,
    (adsCoverStructure.restrictOpens (rest a₁ a₂)).IsIsoEmbedding (str h12)
      (fun w => mk a₁ a₂ ⟨w, fun h => w.2 (wedge_subset_hull _ _ h)⟩) ∧
    (adsCoverStructure.restrictOpens side).IsIsoEmbedding (str h12) k ∧
    (∀ w : side, misnerRapidity (w : AdSCover 2) ≤ a₁ → ∃ hw, k w = mk a₁ a₂ ⟨w, hw⟩) ∧
    (∀ w : side, a₁ ≤ misnerRapidity (w : AdSCover 2) → ∃ hw, k w = mk a₁ a₂ ⟨adsBoost (a₂ - a₁) w, hw⟩) ∧
    ∀ (S : SingularKStructure (-1) (Space a₁ a₂)) (N : Opens (AdSCover 2))
      (hN : N ≤ side), misnerHalfPlane a₁ ⊆ N →
      (adsCoverStructure.restrictOpens (rest a₁ a₂)).IsIsoEmbedding S
        (fun w => mk a₁ a₂ ⟨w, fun h => w.2 (wedge_subset_hull _ _ h)⟩) →
      (adsCoverStructure.restrictOpens N).IsIsoEmbedding S (k ∘ opensIncl hN) →
      S.sing = line a₁ a₂ ∧ (str h12).IsIso S (OpenPartialHomeomorph.refl _) := by
  have hG := isSlopeGlue h12
  obtain ⟨e₁, e₂⟩ := hG.isIsoEmbedding_pieces (isAdsLift_adsBoost (a₂ - a₁))
  exact ⟨Subtype.val ∘ hG.inE, e₁, e₂, fun w hw => ⟨_, hG.coe_inE_of_le w hw⟩, fun w hw => ⟨_, hG.coe_inE_of_ge w hw⟩,
    fun S N hN hP h₁ h₂ => hG.spaceStructure_unique (isAdsLift_adsBoost (a₂ - a₁))
      (fun x hx => no_regular_extension h12 hx) hN hP h₁ h₂⟩

/-- The points of the conjugate geodesic `c̃₊`, which the boosts fix too, are in `D`. -/
theorem conj_subset_rest : adsConjGeod adsInstLift ⊆ rest a₁ a₂ := by
  rw [adsConjGeod_adsInstLift_eq_range]
  rintro _ ⟨b, rfl⟩ h
  rw [hull_eq] at h
  have : π ≤ π / 2 := h.2.1
  linarith [Real.pi_pos]

/-- The class of a point of `D` is alone, and regular. -/
theorem mk_rest {w : AdSCover 2} (hw : w ∈ rest a₁ a₂) (hF : w ∈ (wedge a₁ a₂)ᶜ) :
    mk a₁ a₂ ⟨w, hF⟩ ∉ (str h12).sing ∧ ∀ q, mk a₁ a₂ ⟨w, hF⟩ = mk a₁ a₂ q ↔ ⟨w, hF⟩ = q := by
  have hG := isSlopeGlue h12
  refine ⟨?_, hG.cls_eq_iff_of_mem_D (p := ⟨w, hF⟩) hw⟩
  rw [str_sing]
  exact (hG.cls_mem_compl_iff ⟨w, hF⟩).2 fun h => hw (Or.inr h)

/-- **Comparison with the first construction** (l.1218–1229), `𝒯 = GX.AdSTachyonSpace φ₁ ζ`, whose two lines are `c` and `c₊`: every link of a
point of the line here has type `.spacelike true 2`, every link of a point of either line of `𝒯` has type `.spacelike false 2`. So
the lines are all space-like of degree `2`, and the sign here is the opposite of the sign of both lines of `𝒯`, in each convention; and no
isomorphism of structures from an open part of this space into `𝒯` is defined at a point of the line. The isomorphisms are those of
`GX.SingularChartStructure.IsIso` for `G₋₁ = GX.kGroup (-1) 2`: they keep the orientation and the time orientation. -/
theorem compare_tachyon (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    (∀ x ∈ line a₁ a₂, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      (str h12).IsSingLinePointVia x Δ → C.linkType = .spacelike true 2 ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue) ∧
    (∀ y ∈ AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ, ∀ (L : Type) (_ : TopologicalSpace L)
      (C : GammaLinkCircle L) (Δ : C.DevData), (adsTachyonSpaceStructure φ₁ hζ).IsSingLinePointVia y Δ →
        C.linkType = .spacelike false 2 ∧ ¬ C.IsPositive ∧ C.IsPositiveGlue) ∧
    ∀ χ : OpenPartialHomeomorph (Space a₁ a₂) (AdSTachyonSpace φ₁ ζ),
      (str h12).IsIso (adsTachyonSpaceStructure φ₁ hζ) χ → Disjoint χ.source (line a₁ a₂) := by
  obtain ⟨⟨hs, -⟩, -, -, -, -, -, -, -, hc, -⟩ := adsTachyonSpace_singular φ₁ hζ
  refine ⟨fun x hx L _ C Δ h => ?_, fun y hy L _ C Δ h => ?_, fun χ hχ => Set.disjoint_left.2 fun x hx hxl => ?_⟩
  · obtain ⟨h1, -, h2, h3, -⟩ := signs h12 hx h
    exact ⟨GammaLinkCircle.hasType_iff.1 h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := (hc y hy).2 L _ C Δ h
    exact ⟨GammaLinkCircle.hasType_iff.1 h1, h3, h2⟩
  · have hy : χ x ∈ AdSTachyonSpace.pastLine φ₁ ζ ∪ AdSTachyonSpace.futureLine φ₁ ζ :=
      hs ▸ (hχ.1 x hx).2 ((str_sing h12).symm ▸ hxl)
    obtain ⟨L, _, C, Δ, h, -⟩ := (hc _ hy).1
    exact (signs h12 hxl (hχ.isSingLinePointVia_of hx h)).2.2.2.1 ((hc _ hy).2 L _ C Δ h).2.1

include h12 in
/-- **The surgery of l.1268–1272**, at the space-like geodesic of record `c̃`, on the side `|t| < y₂`, for all `a₁ < a₂`; `S_i = S_{a_i}`:

* `S₁` and `S₂` have boundary `c̃`, no two points of one of them are causally related, and `S₂` is in the chronological future of `S₁`;
* `V = I⁺(S₁) ∩ I⁻(S₂)`, an open set, `closure V = V ∪ S₁ ∪ S₂ ∪ c̃`, and what is left, the complement of `V`, is the closure of
  `D = ũAdS₃ ∖ closure V`;
* the boost of rapidity `a₂ − a₁` lifts an element of `G₋₁`, fixes every point of `c̃` and carries `S₁` onto `S₂`; it is the only one;
* two points of the complement of `V` have one class iff they are equal or one is on `S₁` and the other is its image; the class
  map is proper, and the glued space is Hausdorff and locally compact. -/
theorem surgery_printed :
    ((∀ a, closure (misnerHalfPlane a) = misnerHalfPlane a ∪ adsInstLift) ∧
      (∀ a, ∀ v ∈ misnerHalfPlane a, ∀ w ∈ misnerHalfPlane a, adsCoverCausality.le ⊤ v w → v = w) ∧
      misnerHalfPlane a₂ ⊆ adsCoverCausality.Iplus ⊤ (misnerHalfPlane a₁)) ∧
    (wedge a₁ a₂ = adsCoverCausality.Iplus ⊤ (misnerHalfPlane a₁) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane a₂) ∧
      IsOpen (wedge a₁ a₂) ∧
      closure (wedge a₁ a₂) = wedge a₁ a₂ ∪ misnerHalfPlane a₁ ∪ misnerHalfPlane a₂ ∪ adsInstLift ∧
      closure (closure (wedge a₁ a₂))ᶜ = (wedge a₁ a₂)ᶜ) ∧
    (IsAdsLift (adsBTZGamma (a₂ - a₁)) (adsBoost (a₂ - a₁)) ∧ (∀ w ∈ adsInstLift, adsBoost (a₂ - a₁) w = w) ∧
      adsBoost (a₂ - a₁) '' misnerHalfPlane a₁ = misnerHalfPlane a₂ ∧
      ∀ (g : kGroup (-1) 2) (φ : AdSCover 2 ≃ₜ AdSCover 2), IsAdsLift g φ → (∀ w ∈ adsInstLift, φ w = w) →
        φ '' misnerHalfPlane a₁ = misnerHalfPlane a₂ → φ = adsBoost (a₂ - a₁)) ∧
    (∀ p q, mk a₁ a₂ p = mk a₁ a₂ q ↔ p = q ∨
      ((p : AdSCover 2) ∈ misnerHalfPlane a₁ ∧ (q : AdSCover 2) = adsBoost (a₂ - a₁) p) ∨
        ((q : AdSCover 2) ∈ misnerHalfPlane a₁ ∧ (p : AdSCover 2) = adsBoost (a₂ - a₁) q)) ∧
    IsProperMap (mk a₁ a₂) ∧ T2Space (Space a₁ a₂) ∧ LocallyCompactSpace (Space a₁ a₂) := by
  have hL := (isSlopeGlue h12).isLeafGlue
  haveI : LocallyCompactSpace (AdSCover 2) := toProd.isClosedEmbedding.locallyCompactSpace
  obtain ⟨h1, h2, h3⟩ := closure_wedge h12
  have h4 : adsBoost (a₂ - a₁) '' misnerHalfPlane a₁ = misnerHalfPlane a₂ := by
    rw [adsBoost_image_misnerHalfPlane, add_sub_cancel]
  refine ⟨⟨fun a => (closure_misnerHalfPlane a).1, fun a v hv w hw => halfPlane_acausal a hv hw, ?_⟩, ⟨wedge_eq h12, isOpen_wedge _ _, h1, h3 ▸ h2⟩,
    ⟨isAdsLift_adsBoost _, fun w hw => adsBoost_line _ (Or.inl hw), h4, fun g φ hφ hf h => glue_unique hφ hf h⟩,
    hL.cls_eq_iff, hL.isProperMap_cls, hL.t2Space, hL.locallyCompactSpace⟩
  rw [← h4]
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w, hw, lt_adsBoost hw.1 (sub_pos.2 h12)⟩

/-- **BBS § 3.7, l.1268–1275: the second construction of a tachyon**, at the space-like geodesic of record `c̃`, on the side `|t| < y₂`, for
all `a₁ < a₂`; the surgery itself is `GX.SpacelikeWedge.surgery_printed`. The glued space with its structure `A = GX.SpacelikeWedge.str`:

* the singular set is `c`, a closed embedded line; `D ⊂ ũAdS₃` embeds by `w ↦ [w]`;
* it is a singular AdS spacetime (`GX.IsSingularAdSSpacetime`), also in the centred and in the literal form;
* `c` is a singular line, every singular line lies in it, and no point is an interaction;
* there are circles `L` with data `GX.SpacelikeWedge.IsLine`, the link of the wedge removed and glued, and for each of them the cone chart is an
  isomorphism from the whole of `e(𝔢(L))` onto an open set that contains the whole line;
* at every point of `c`, every link, in any local model, has type `.spacelike true 2`: it is space-like of degree `2`, positive in the
  literal convention (`IsPositive`), not positive in the convention of record (`IsPositiveGlue`), and not regular;
* no point of `c` is regular in fact. -/
theorem spacelikeWedge_singular :
    let A := str h12
    (A.sing = line a₁ a₂ ∧ IsClosed (line a₁ a₂) ∧ Nonempty (ℝ ≃ₜ line a₁ a₂)) ∧
    (adsCoverStructure.restrictOpens (rest a₁ a₂)).IsIsoEmbedding A
      (fun w => mk a₁ a₂ ⟨w, fun h => w.2 (wedge_subset_hull _ _ h)⟩) ∧
    (IsSingularAdSSpacetime (Space a₁ a₂) A ∧ IsSingularKSpacetimeCentred (-1) (Space a₁ a₂) A ∧
      IsSingularKSpacetimeLiteral (-1) (Space a₁ a₂) A) ∧
    (A.IsSingularLine (line a₁ a₂) ∧ ∀ l, A.IsSingularLine l → l ⊆ line a₁ a₂) ∧
    (∀ x, ¬ A.IsInteraction x) ∧
    ((∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), IsLine Δ a₁ a₂) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (h : IsLine Δ a₁ a₂),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso A (lineChart h12 h) ∧ (lineChart h12 h).source = univ ∧
          line a₁ a₂ ⊆ (lineChart h12 h).target) ∧
    (∀ x ∈ line a₁ a₂, A.IsSingLinePoint x ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia x Δ →
        C.HasType (.spacelike true 2) ∧ C.linkType.degree = 2 ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue ∧ ¬ C.IsRegular) ∧
    ∀ x ∈ line a₁ a₂, ¬ A.IsRegularInFact x := by
  intro A
  obtain ⟨hF, h1, h2⟩ := isClosedEmbedding_line h12
  have hC := isSingularKSpacetimeCentred h12
  obtain ⟨k, e₁, -⟩ := str_pieces h12
  exact ⟨⟨str_sing h12, h2 ▸ h1.isClosed_range, ⟨h1.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr h2)⟩⟩, e₁,
    ⟨hC.isSingularKSpacetime, hC, isSingularKSpacetimeLiteral h12⟩, isSingularLine h12, no_interaction h12,
    ⟨exists_isLine h12, fun L _ C Δ h => isIso_lineChart h12 h⟩,
    fun x hx => ⟨isSingLinePoint h12 hx, fun L _ C Δ h => signs h12 hx h⟩, fun x hx => no_regular_extension h12 hx⟩

end Space

/-! ## 6. Instance -/

/-- **Instance** (`a₁ = 0`, `a₂ = 1`). The class of `(0, 2e₁)`, on `c̃`, is a singular point, not regular in fact, with a link of type
`.spacelike true 2`, `IsPositive` and not `IsPositiveGlue`. The point `u = (0, e₂)` of `S₀` and its image `v ≠ u` on `S₁` have one class,
a regular point; the point half-way, `(0, e₂)` boosted by `1/2`, is in `V` and is removed. The point `(π, 2e₁)` of `c̃₊`, which the boost
fixes, and the point of the chart `GX.adsConeLift 1` at the future time-like vector `(1; 0, 0)`, are in `D`; their classes are regular
points and are alone. -/
theorem spacelikeWedge_instance :
    let A := str (a₁ := 0) (a₂ := 1) one_pos
    let F := (wedge 0 1)ᶜ
    let m := mk 0 1
    IsSingularAdSSpacetime (Space 0 1) A ∧
    (∃ x : F, (x : AdSCover 2) = AdSCover.mk 0 ((2 : ℝ) • eSp 0) ∧ m x ∈ A.sing ∧ ¬ A.IsRegularInFact (m x) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), A.IsSingLinePointVia (m x) Δ ∧
        C.HasType (.spacelike true 2) ∧ C.IsPositive ∧ ¬ C.IsPositiveGlue) ∧
    (∃ u v : F, (u : AdSCover 2) = AdSCover.mk 0 (eSp 1) ∧ (v : AdSCover 2) = adsBoost 1 u ∧
      (u : AdSCover 2) ∈ misnerHalfPlane 0 ∧ (v : AdSCover 2) ∈ misnerHalfPlane 1 ∧ u ≠ v ∧ m u = m v ∧ m u ∉ A.sing ∧
      adsBoost (1 / 2) (u : AdSCover 2) ∈ wedge 0 1) ∧
    (∃ w : F, (w : AdSCover 2) = AdSCover.mk π ((2 : ℝ) • eSp 0) ∧ adsBoost 1 (w : AdSCover 2) = w ∧ m w ∉ A.sing ∧
      ∀ q, m w = m q ↔ w = q) ∧
    ∃ w : F, (w : AdSCover 2) = adsConeLift 1 (mink3 1 0 0) ∧ dirOf p₁ (mink3 1 0 0) ∈ dsFutureDirs p₁ ∧ m w ∉ A.sing ∧
      ∀ q, m w = m q ↔ w = q := by
  intro A F m
  have h01 : (0 : ℝ) < 1 := one_pos
  have hG := isSlopeGlue h01
  obtain ⟨⟨hs, -⟩, -, ⟨hA, -⟩, -, -, -, hl, hn⟩ := spacelikeWedge_singular h01
  have hx : (AdSCover.mk 0 ((2 : ℝ) • eSp 0) : AdSCover 2) ∈ adsInstLift := by rw [adsInstLift_eq_range]; exact ⟨2, rfl⟩
  have hu : (AdSCover.mk 0 (eSp 1) : AdSCover 2) ∈ misnerHalfPlane 0 := by
    have hpi := Real.pi_pos
    rw [mem_misnerHalfPlane_iff]
    refine ⟨⟨show -(π / 2) < (0 : ℝ) by linarith, show (0 : ℝ) < π / 2 by linarith⟩, ?_, ?_⟩
    · show 0 < (eSp 1 : EuclideanSpace ℝ (Fin 2)) 1
      simp [eSp]
    · simp [adsCoverMap]
  have hv := adsBoost_image_misnerHalfPlane 1 0 ▸ mem_image_of_mem (adsBoost 1) hu
  rw [zero_add] at hv
  have hw : (AdSCover.mk π ((2 : ℝ) • eSp 0) : AdSCover 2) ∈ adsConjGeod adsInstLift := by
    rw [adsConjGeod_adsInstLift_eq_range]; exact ⟨2, rfl⟩
  have hsub : ∀ w, w ∈ rest 0 1 → w ∈ F := fun w hw h => hw (wedge_subset_hull _ _ h)
  have hwD := conj_subset_rest (a₁ := 0) (a₂ := 1) hw
  have ht0 : tpMk p₁ (mink3 1 0 0) ≠ 0 := tpMk_ne_zero_of_timelike (η := 1) (by simp)
  have htD : adsConeLift 1 (mink3 1 0 0) ∈ rest 0 1 := by
    rintro (⟨h, -⟩ | h)
    · have := (coneLift_mem_domain_iff _).1 h
      simp at this
      linarith
    · exact ht0 ((coneLift_mem_line_iff _).1 h)
  have hxF : (AdSCover.mk 0 ((2 : ℝ) • eSp 0) : AdSCover 2) ∈ F := fun h => line_notMem_domain hx h.1
  have hvF : adsBoost 1 (AdSCover.mk 0 (eSp 1) : AdSCover 2) ∈ F := fun h => by
    have := h.2.2; rw [hv.2] at this; exact lt_irrefl _ this
  refine ⟨hA, ⟨⟨_, hxF⟩, rfl, ?_, hn _ ⟨_, hx, rfl⟩, ?_⟩, ⟨⟨_, hG.isLeafGlue.subset hu⟩, ⟨_, hvF⟩, rfl, rfl, hu, hv, fun e => ?_, ?_, ?_, ?_⟩,
    ⟨⟨_, hsub _ hwD⟩, rfl, adsBoost_line _ (Or.inr hw), mk_rest h01 hwD _⟩, ⟨_, hsub _ htD⟩, rfl, ?_, mk_rest h01 htD _⟩
  · exact hs.symm.subset ⟨_, hx, rfl⟩
  · obtain ⟨⟨-, L, _, C, Δ, h2⟩, h3⟩ := hl (m ⟨_, hxF⟩) ⟨_, hx, rfl⟩
    obtain ⟨h4, -, h5, h6, -⟩ := h3 L _ C Δ h2
    exact ⟨L, inferInstance, C, Δ, h2, h4, h5, h6⟩
  · have e' : (AdSCover.mk 0 (eSp 1) : AdSCover 2) = adsBoost 1 _ := congrArg Subtype.val e
    have := hv.2
    rw [← e', hu.2] at this
    exact zero_ne_one this
  · exact (hG.isLeafGlue.cls_eq_iff _ _).2 (Or.inr (Or.inl ⟨hu, congrArg (fun t => adsBoost t (AdSCover.mk 0 (eSp 1))) (sub_zero (1 : ℝ)).symm⟩))
  · rw [hs]
    exact (hG.cls_mem_compl_iff _).2 fun h => line_notMem_domain h hu.1
  · refine ⟨adsBoost_mem_misner _ hu.1, ?_⟩
    rw [misnerRapidity_adsBoost _ hu.1, hu.2]; constructor <;> norm_num
  · have := (isFutureTimelike_dsProj_isoBasePt_iff (Or.inl rfl) ht0).2 (by simp)
    rwa [one_smul] at this

end SpacelikeWedge

end GX
