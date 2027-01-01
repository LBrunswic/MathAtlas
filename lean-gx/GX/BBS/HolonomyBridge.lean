import GX.BBS.HSPositiveMass

/-!
# BBS § 3.3–3.8 in the paper's holonomy convention (DEC-232): the bridge, and four rows through it

Target `T-bbs-holonomy-bridge` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`. Imports the strict `GX.BBS.HSPositiveMass`
(and through it `HSCheminsing`, `HSLinkRemarks`, `HSRemarkReadings`, `HSPositive`,
`HSClassification`, `HSDegree`, `HSSingularities`).

* `bbsdef:hs_surface_interaction_singular_line` (for one of the two signs of l.896–921, that of DEC-232;
  the mark, for either sign, is in `GX.BBS.PositiveRelative`, DEC-354) — `colI_v1.tex:1508` — positivity in the paper's convention
  (holonomy = gluing map): `GX.GammaLinkCircle.IsPositiveGlue` (a positive HS-singularity, or a
  positive singular line of type `L`), `GX.SingularHSStructure.IsPositiveGlue` (a positive
  singular HS-surface, an interaction through its HS-sphere; some apex link, DEC-226 (c)),
  `GX.SingularHSStructure.IsPositiveGlueAt`, the « every link » reading
  `GX.SingularHSStructure.IsPositiveGlueEvery`; the bridge `GX.GammaLinkCircle.isPositiveGlue_iff`.
* **`bbsrem:cheminsing`** (marked under DEC-388, with DEC-232, DEC-233) — `colI_v1.tex:1493` — as printed:
  `GX.bbsrem_cheminsing` (elliptic members of positive mass, light-like and space-like members
  positive); explicit light-like and space-like members `GX.Cheminsing.cheminsing_lightlike_pos`,
  `GX.Cheminsing.cheminsing_spacelike_pos`; the « continuous deformation » (x ↦ γ_x continuous,
  through `x_∞` into `dS²`) `GX.Cheminsing.exists_deformation`, `GX.Cheminsing.continuousOn_wedgeLin`.
* **`bbsrem:previous_section_observed_only`** (marked under DEC-232, DEC-221) —
  `colI_v1.tex:926` — (iii) and « does not extend » in the paper's convention
  `GX.bbsrem_previous_section_observed_only` (the statement is symmetric under positive ↔
  negative); (i) `GX.rp1Iso_of_zpowers_eq` and (ii) `GX.conj_inv_swaps_timelike_spacelike` are
  convention-free.
* `bbsrem:cuttachyon2` — `colI_v1.tex:1299` — not marked here: the mark is in `GX.BBS.CutTachyonDisk`, on the surgered
  disc, with the past-oriented clause, l.1310, corrected to « future » (DEC-388 (b)): positive iff `γ` pushes `r` into its
  future, whatever the orientation of `r`, `GX.GammaLinkCircle.IsCutGlueLink.isPositiveGlue_iff_future`;
  the future-oriented clause as printed and the true form of the past-oriented one
  `GX.GammaLinkCircle.IsCutGlueLink.bbsrem_cuttachyon2`; the counterexample to the printed
  past-oriented clause `GX.not_cuttachyon2_past_printed`; the worked instance (T_m, l.1229–1233)
  `GX.cuttachyon2_future_isPositiveGlue`, `GX.cuttachyon2_instance`.

> A HS-surface, an interaction or a singular line is *positive* if all space-like and light-like
> singularities of degree $\geq 2$ therein are positive, and if all time-like singularities have a
> cone angle less that $2\pi$. (l.1509–1511)
>
> Observe that the light-like (resp. space-like) singularities appearing in this continuous family
> are positive (resp. have positive mass). (l.1499–1500)
>
> If $r$ is future oriented, the singularity is positive if and only if for every $y$ in $r$ the
> image $\gamma y$ lies in the future of $y$. If $r$ is past oriented, the singularity is positive
> if and only if $\gamma y$ lies in the past of $y$ for every $y$ in $r$. (l.1308–1311)

## The convention (DEC-232; the author's answer to OQ-179, DEC-388)

lean-gx reads a lifted developing pair with `D (s + 1) = f (D s)` (`GX.GammaLinkCircle.IsLiftedDev`),
so its lifted holonomy is the gluing map⁻¹; the paper's worked examples take the holonomy to be the
gluing map. DEC-232 makes the paper's convention of record and keeps the library's internally. The
printed positivity (l.906–922, l.1509–1511) is therefore `GammaLinkCircle.IsPositiveGlue`:
`GammaLinkCircle.IsPositive`'s quantifiers (every oriented lifted pair, every decomposition
`f = δᵏ g` with `g` having a fixed point, `k ≥ 2`), the factor read as `g⁻¹` in the space-like and
light-like clauses, the degree `k` and the time-like clause (cone angle `< 2π`, convention-free)
unchanged. **The bridge** `GammaLinkCircle.isPositiveGlue_iff`: `IsPositiveGlue` holds iff the
time-like clause holds and `g (D s) ≤ D s` on `I⁺`, resp. `g x ≤ x`, i.e. the library's negativity
clauses. Consequences: at `dS²` with `g` hyperbolic it is `IsSpacelikeNegative`
(`isPositiveGlue_iff_of_deSitter`) and `¬ IsPositive` (`…iff_not_isPositive_of_deSitter`); at
`∂ℍ²±` with `g` parabolic it is `IsLightlikeNegative` and `¬ IsPositive`; at `ℍ²±` it is
`IsPositive` (`…iff_isPositive_of_timelike`); regular links and trivial holonomy (`g = 1`) satisfy
both. The printed definition and the library's are recorded side by side: `IsPositive` stays the
library's notion, with the inequalities reversed relative to the record.

## The earlier signs, checked (OQ-144)

* `GX.exists_positive_negative`, `GX.not_isIso_of_positive_of_negative`: symmetric under the swap
  (`GX.not_isIso_of_positiveGlue_of_negativeGlue`, `GX.exists_positiveGlue_negativeGlue`).
* `GX.GammaLinkCircle.IsLiftedDev.kfold_sign` (« with its sign kept »): symmetric
  (`GX.GammaLinkCircle.IsLiftedDev.kfold_sign_glue`).
* `GX.GammaLinkCircle.DevData.hasPositiveMass_iff_isPositive`: time-like, convention-free
  (`GX.GammaLinkCircle.DevData.hasPositiveMass_iff_isPositiveGlue`).
* The types `GX.LinkType.spacelike true k` / `.lightlike b true k` (`HSClassification`) are the
  library's positive types, i.e. the **negative** ones in the convention of record
  (`GX.GammaLinkCircle.HasType.spacelike_true_not_isPositiveGlue`).
* `GX.exists_isPositive_isSingularHSSurface` (HSPositive) is library-positive; the record's is
  `GX.exists_isPositiveGlue_isSingularHSSurface`.

## Hypothesis checklist

| BBS | here |
|---|---|
| « positive » (l.906–922, l.1509–1511) | ✓ in the paper's convention (DEC-232): `IsPositiveGlue` |
| degree `k ≥ 2` | ✓ `f = δᵏ g`, `g` with a fixed point, `k ≥ 2` (`k` unchanged by the convention) |
| time-like singularities, cone angle `< 2π` | ✓ `coneAngle` (DEC-217), at non-regular links (DEC-226 (a)) |
| a singular HS-surface, interaction, line | ✓ as in `GX.BBS.HSPositive` (DEC-226 (c), (d)) |
| cheminsing's family | ⚠ ruled readings (DEC-233, through OQ-151 and `GX.BBS.HSCheminsing` SCOPE (b)): `GX.bbsrem_cheminsing_reading`'s hypotheses |
| cuttachyon2's rule « future copy into the past copy » | ✓ `src = true` (`GX.SourceFirst`) |

## SCOPE (disclosed)

* **(a)** The paper's « holonomy » is the gluing map; DEC-232 fixes the record, and the degree is
  read unchanged (the number of turns, the developing map increasing). Only the factor `g` is
  inverted.
* **(b)** cheminsing and cuttachyon2 read their surgeries on the link (as `GX.BBS.HSCheminsing`
  SCOPE (b), `GX.BBS.HSLinkRemarks` SCOPE (a)): a singular point is by definition (l.948–953) a
  neighbourhood of an apex of `𝔢(L)`, `L` its link.
* **(c) Finding.** cuttachyon2, l.1310–1311: in the convention of record, under the printed rule,
  the singularity is positive iff `γ` pushes `r` into its future **also when `r` is past
  oriented**; the past-oriented clause is false (`GX.not_cuttachyon2_past_printed`). With the rule
  « the glued copy is the one on the future side iff `r` is future oriented » both printed clauses
  hold (`GX.GammaLinkCircle.IsCutGlueLink.bbsrem_cuttachyon2_glue_reading`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSPositiveMass`.
-/

noncomputable section

open Set Filter Topology Real

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

namespace HolonomyBridge

/-- `x ≤ g⁻¹ x` iff `g x ≤ x`. -/
theorem le_inv_apply_iff (g : GTilde) (x : ℝ) : x ≤ g⁻¹ x ↔ g x ≤ x :=
  ⟨fun h => by
    have := (GTilde.strictMono g).monotone h; rwa [GTilde.apply_inv_apply] at this,
   fun h => by
    have := (GTilde.strictMono g⁻¹).monotone h; rwa [GTilde.inv_apply_apply] at this⟩

/-- `g⁻¹ x ≤ x` iff `x ≤ g x`. -/
theorem inv_apply_le_iff (g : GTilde) (x : ℝ) : g⁻¹ x ≤ x ↔ x ≤ g x :=
  ⟨fun h => by
    have := (GTilde.strictMono g).monotone h; rwa [GTilde.apply_inv_apply] at this,
   fun h => by
    have := (GTilde.strictMono g⁻¹).monotone h; rwa [GTilde.inv_apply_apply] at this⟩

end HolonomyBridge

open HolonomyBridge

/-! ## 1. Positive circles in the paper's convention, and the bridge -/

section Circle

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **A positive HS-singularity, or a positive singular line, in the paper's convention**
(`bbsdef:hs_surface_interaction_singular_line`, l.1508–1512, DEC-232: holonomy = gluing map):
`GX.GammaLinkCircle.IsPositive`'s three clauses with the factor `g` of the library's lifted
holonomy `f = δᵏ g` (`D (s + 1) = f (D s)`, gluing map⁻¹) read as `g⁻¹`:
* a time-like singularity (`p ∈ ℍ²±`, not regular) has cone angle `< 2π` (convention-free);
* a space-like singularity of degree `k ≥ 2`: `g⁻¹ x ≥ x` on `I⁺` (l.915);
* a light-like singularity of degree `k ≥ 2`: `g⁻¹ x ≥ x` on `ℝP̃¹` (l.919–920);
for every oriented lifted developing pair and every decomposition. The library's `IsPositive` is
the same with `g`; they are related by `isPositiveGlue_iff`. -/
structure GammaLinkCircle.IsPositiveGlue (C : GammaLinkCircle L) : Prop where
  /-- time-like singularities have cone angle `< 2π` -/
  timelike : Causal.Flat.minkQ (C.pt : 𝕄) < 0 → ¬ C.IsRegular → C.coneAngle < 2 * π
  /-- space-like singularities of degree `≥ 2` are positive (l.915, the gluing map `g⁻¹`) -/
  spacelike : C.pt ∈ HS.piece 2 .deSitter → ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ →
    ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f → ∀ (k : ℤ) (g : GTilde),
      (∃ x, g x = x) → f = GTilde.delta ^ k * g → 2 ≤ k → ∀ s, E s ∈ C.iPlusL → D s ≤ g⁻¹ (D s)
  /-- light-like singularities of degree `≥ 2` are positive (l.919–920, the gluing map `g⁻¹`) -/
  lightlike : Causal.Flat.minkQ (C.pt : 𝕄) = 0 → ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ,
    IsOrientedTangent C.pt θ → ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f →
      ∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) → f = GTilde.delta ^ k * g → 2 ≤ k → ∀ x, x ≤ g⁻¹ x

/-- **The bridge (DEC-232)**: positivity in the paper's convention is the time-like clause of
`GX.GammaLinkCircle.IsPositive` together with the library's *negativity* clauses (`g (D s) ≤ D s`
on `I⁺`, `g x ≤ x`), with `IsPositive`'s quantifiers. -/
theorem GammaLinkCircle.isPositiveGlue_iff (C : GammaLinkCircle L) :
    C.IsPositiveGlue ↔
      (Causal.Flat.minkQ (C.pt : 𝕄) < 0 → ¬ C.IsRegular → C.coneAngle < 2 * π) ∧
      (C.pt ∈ HS.piece 2 .deSitter → ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ →
        ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f → ∀ (k : ℤ) (g : GTilde),
          (∃ x, g x = x) → f = GTilde.delta ^ k * g → 2 ≤ k →
            ∀ s, E s ∈ C.iPlusL → g (D s) ≤ D s) ∧
      (Causal.Flat.minkQ (C.pt : 𝕄) = 0 → ∀ θ : TpHS C.pt ≃ₗ[ℝ] ℂ,
        IsOrientedTangent C.pt θ → ∀ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
          C.IsLiftedDev θ E D f → ∀ (k : ℤ) (g : GTilde), (∃ x, g x = x) →
            f = GTilde.delta ^ k * g → 2 ≤ k → ∀ x, g x ≤ x) := by
  constructor
  · rintro ⟨ht, hs, hl⟩
    exact ⟨ht, fun hp θ hθ E D f h k g hg hfg hk s hsi =>
      (le_inv_apply_iff g _).1 (hs hp θ hθ E D f h k g hg hfg hk s hsi),
      fun hp θ hθ E D f h k g hg hfg hk x =>
        (le_inv_apply_iff g x).1 (hl hp θ hθ E D f h k g hg hfg hk x)⟩
  · rintro ⟨ht, hs, hl⟩
    exact ⟨ht, fun hp θ hθ E D f h k g hg hfg hk s hsi =>
      (le_inv_apply_iff g _).2 (hs hp θ hθ E D f h k g hg hfg hk s hsi),
      fun hp θ hθ E D f h k g hg hfg hk x =>
        (le_inv_apply_iff g x).2 (hl hp θ hθ E D f h k g hg hfg hk x)⟩

/-- **Time-like: the two conventions agree** (only the cone-angle clause is live). -/
theorem GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) : C.IsPositiveGlue ↔ C.IsPositive := by
  have hs : C.pt ∉ HS.piece 2 .deSitter := fun h =>
    absurd (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from h) (not_lt.2 hp.le)
  exact ⟨fun h => ⟨h.timelike, fun h' => absurd h' hs, fun h' => absurd h' hp.ne⟩,
    fun h => ⟨h.timelike, fun h' => absurd h' hs, fun h' => absurd h' hp.ne⟩⟩

/-- Time-like: positive iff the cone angle is `< 2π`. -/
theorem GammaLinkCircle.isPositiveGlue_iff_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    (hreg : ¬ C.IsRegular) : C.IsPositiveGlue ↔ C.coneAngle < 2 * π := by
  rw [GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike hp,
    GammaLinkCircle.isPositive_iff_of_timelike hp hreg]

/-- **Space-like** (a tachyon): for `g` hyperbolic and degree `k ≥ 1`, positive in the paper's
convention iff negative in the library's (`GX.GammaLinkCircle.IsSpacelikeNegative`). -/
theorem GammaLinkCircle.isPositiveGlue_iff_of_deSitter (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hh : GTilde.IsHyperbolic g)
    (hfg : f = GTilde.delta ^ k * g) : C.IsPositiveGlue ↔ C.IsSpacelikeNegative := by
  have hq : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  constructor
  · intro hC
    obtain ⟨m, hm⟩ := h.even_of_nonneg hq.le hg hfg
    exact ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hh, hfg, fun s hs =>
      (le_inv_apply_iff g _).1 (hC.spacelike hp θ hθ E D f h k g hg hfg (by omega) s hs)⟩
  · intro hC
    exact ⟨fun h' => absurd h' (not_lt.2 hq.le),
      fun _ θ' hθ' E' D' f' h' k' g' hg' hfg' _ s hs =>
        (le_inv_apply_iff g' _).2 (hC.forall hθ' h' hg' hfg' s hs), fun h' => absurd h' hq.ne'⟩

/-- **Light-like negativity does not depend on the choices.** -/
theorem GammaLinkCircle.IsLightlikeNegative.apply_le_of_isLiftedDev (hC : C.IsLightlikeNegative)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} {g : GTilde}
    (hg : ∃ x, g x = x) (hfg : f = GTilde.delta ^ k * g) (x : ℝ) : g x ≤ x := by
  obtain ⟨-, θ₁, hθ₁, E₁, D₁, f₁, k₁, g₁, h₁, -, hg₁, -, hfg₁, hle₁⟩ := hC
  obtain ⟨-, κ, -, -, hf⟩ := h₁.relate hθ₁ hθ h
  rw [GTilde.conj_factor hg₁ hg hfg₁ hfg hf]
  exact GTilde.conj_apply_le_self hle₁ κ x

/-- **Light-like** (a photon): for `g` parabolic and degree `k ≥ 1`, positive in the paper's
convention iff negative in the library's (`GX.GammaLinkCircle.IsLightlikeNegative`). -/
theorem GammaLinkCircle.isPositiveGlue_iff_of_null (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) {k : ℤ} (hk : 1 ≤ k)
    {g : GTilde} (hg : ∃ x, g x = x) (hpar : GTilde.IsParabolic g)
    (hfg : f = GTilde.delta ^ k * g) : C.IsPositiveGlue ↔ C.IsLightlikeNegative := by
  constructor
  · intro hC
    obtain ⟨m, hm⟩ := h.even_of_nonneg hp.ge hg hfg
    exact ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hpar, hfg, fun x =>
      (le_inv_apply_iff g x).1 (hC.lightlike hp θ hθ E D f h k g hg hfg (by omega) x)⟩
  · intro hC
    exact ⟨fun h' => absurd hp h'.ne,
      fun h' => absurd hp (show (0 : ℝ) < Causal.Flat.minkQ (C.pt : 𝕄) from h').ne',
      fun _ θ' hθ' E' D' f' h' k' g' hg' hfg' _ x =>
        (le_inv_apply_iff g' x).2 (hC.apply_le_of_isLiftedDev hθ' h' hg' hfg' x)⟩

/-- **Space-like, by the dichotomy**: positive in the paper's convention iff not positive in the
library's. -/
theorem GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_deSitter
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f)
    {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x) (hh : GTilde.IsHyperbolic g)
    (hfg : f = GTilde.delta ^ k * g) : C.IsPositiveGlue ↔ ¬ C.IsPositive := by
  rw [GammaLinkCircle.isPositiveGlue_iff_of_deSitter hp hθ h hk hg hh hfg,
    GammaLinkCircle.isPositive_iff_of_deSitter hp hθ h hk hg hh hfg]
  obtain ⟨h1, h2⟩ := h.spacelike_dichotomy hθ hp hk hg hh hfg
  tauto

/-- **Light-like, by the dichotomy**: positive in the paper's convention iff not positive in the
library's. -/
theorem GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null
    (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0) (hθ : IsOrientedTangent C.pt θ)
    (h : C.IsLiftedDev θ E D f) {k : ℤ} (hk : 1 ≤ k) {g : GTilde} (hg : ∃ x, g x = x)
    (hpar : GTilde.IsParabolic g) (hfg : f = GTilde.delta ^ k * g) :
    C.IsPositiveGlue ↔ ¬ C.IsPositive := by
  rw [GammaLinkCircle.isPositiveGlue_iff_of_null hp hθ h hk hg hpar hfg,
    GammaLinkCircle.isPositive_iff_of_null hp hθ h hk hg hpar hfg]
  obtain ⟨h1, h2⟩ := GammaLinkCircle.IsLiftedDev.lightlike_dichotomy hθ h hp hk hg hpar hfg
  tauto

/-- A library-negative tachyon is positive in the paper's convention. -/
theorem GammaLinkCircle.IsSpacelikeNegative.isPositiveGlue (hC : C.IsSpacelikeNegative) :
    C.IsPositiveGlue := by
  obtain ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hh, hfg, -⟩ := id hC
  exact (GammaLinkCircle.isPositiveGlue_iff_of_deSitter hp hθ h hk hg hh hfg).2 hC

/-- A library-negative photon is positive in the paper's convention. -/
theorem GammaLinkCircle.IsLightlikeNegative.isPositiveGlue (hC : C.IsLightlikeNegative) :
    C.IsPositiveGlue := by
  obtain ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hpar, hfg, -⟩ := id hC
  exact (GammaLinkCircle.isPositiveGlue_iff_of_null hp hθ h hk hg hpar hfg).2 hC

/-- A library-positive tachyon is not positive in the paper's convention. -/
theorem GammaLinkCircle.IsSpacelikePositive.not_isPositiveGlue (hC : C.IsSpacelikePositive) :
    ¬ C.IsPositiveGlue := by
  obtain ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hh, hfg, -⟩ := id hC
  rw [GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_deSitter hp hθ h hk hg hh hfg]
  exact fun h' => h' hC.isPositive

/-- A library-positive photon is not positive in the paper's convention. -/
theorem GammaLinkCircle.IsLightlikePositive.not_isPositiveGlue (hC : C.IsLightlikePositive) :
    ¬ C.IsPositiveGlue := by
  obtain ⟨hp, θ, hθ, E, D, f, k, g, h, hk, hg, hpar, hfg, -⟩ := id hC
  rw [GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_null hp hθ h hk hg hpar hfg]
  exact fun h' => h' hC.isPositive

/-- **A regular link is positive** in the paper's convention (`g = 1`). -/
theorem GammaLinkCircle.IsRegular.isPositiveGlue (hC : C.IsRegular) : C.IsPositiveGlue := by
  refine ⟨fun _ hreg => absurd hC hreg, fun _ θ hθ E D f h k g hg hfg _ s _ => ?_,
    fun _ θ hθ E D f h k g hg hfg _ x => ?_⟩
  · obtain ⟨-, rfl⟩ := hC.factor_eq hθ h hg hfg
    rw [inv_one, GTilde.one_apply]
  · obtain ⟨-, rfl⟩ := hC.factor_eq hθ h hg hfg
    rw [inv_one, GTilde.one_apply]

/-- `ℓ(p)` is positive in the paper's convention. -/
theorem GammaLinkCircle.isPositiveGlue_regular (p : HS 2) :
    (GammaLinkCircle.regular p).IsPositiveGlue :=
  (GammaLinkCircle.isRegular_regular p).isPositiveGlue

/-- **Space-like positivity in the paper's convention, assembled**: the record's
`IsSpacelikePositiveGlue` (`GX.BBS.HSCheminsing`) gives `IsPositiveGlue`. -/
theorem GammaLinkCircle.IsSpacelikePositiveGlue.isPositiveGlue
    (hC : C.IsSpacelikePositiveGlue) : C.IsPositiveGlue :=
  (GammaLinkCircle.isSpacelikePositiveGlue_iff.1 hC).isPositiveGlue

/-- **Light-like positivity in the paper's convention, assembled.** -/
theorem GammaLinkCircle.IsLightlikePositiveGlue.isPositiveGlue
    (hC : C.IsLightlikePositiveGlue) : C.IsPositiveGlue :=
  (GammaLinkCircle.isLightlikePositiveGlue_iff.1 hC).isPositiveGlue

/-- **A negative tachyon in the paper's convention** (l.911–913 read with the gluing map):
`g⁻¹ x ≤ x` on `I⁺`. Equivalent to the library's `IsSpacelikePositive`. -/
def GammaLinkCircle.IsSpacelikeNegativeGlue (C : GammaLinkCircle L) : Prop :=
  C.pt ∈ HS.piece 2 .deSitter ∧ ∃ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ ∧
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde) (k : ℤ) (g : GTilde), C.IsLiftedDev θ E D f ∧ 1 ≤ k ∧
      (∃ x, g x = x) ∧ GTilde.IsHyperbolic g ∧ f = GTilde.delta ^ k * g ∧
      ∀ s, E s ∈ C.iPlusL → g⁻¹ (D s) ≤ D s

/-- **A negative photon in the paper's convention**: `g⁻¹ x ≤ x`. Equivalent to the library's
`IsLightlikePositive`. -/
def GammaLinkCircle.IsLightlikeNegativeGlue (C : GammaLinkCircle L) : Prop :=
  Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ ∃ θ : TpHS C.pt ≃ₗ[ℝ] ℂ, IsOrientedTangent C.pt θ ∧
    ∃ (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde) (k : ℤ) (g : GTilde), C.IsLiftedDev θ E D f ∧ 1 ≤ k ∧
      (∃ x, g x = x) ∧ GTilde.IsParabolic g ∧ f = GTilde.delta ^ k * g ∧ ∀ x, g⁻¹ x ≤ x

theorem GammaLinkCircle.isSpacelikeNegativeGlue_iff :
    C.IsSpacelikeNegativeGlue ↔ C.IsSpacelikePositive := by
  constructor
  · rintro ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hh, hfg, hle⟩
    exact ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hh, hfg,
      fun s hs => (inv_apply_le_iff g _).1 (hle s hs)⟩
  · rintro ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hh, hfg, hle⟩
    exact ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hh, hfg,
      fun s hs => (inv_apply_le_iff g _).2 (hle s hs)⟩

theorem GammaLinkCircle.isLightlikeNegativeGlue_iff :
    C.IsLightlikeNegativeGlue ↔ C.IsLightlikePositive := by
  constructor
  · rintro ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hpar, hfg, hle⟩
    exact ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hpar, hfg,
      fun x => (inv_apply_le_iff g x).1 (hle x)⟩
  · rintro ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hpar, hfg, hle⟩
    exact ⟨hp, θ, hθ, E, D, f, k, g, hD, hk, hfix, hpar, hfg,
      fun x => (inv_apply_le_iff g x).2 (hle x)⟩

/-- **Non-vacuity**: at every `p ∈ dS²`, a non-regular circle positive in the paper's convention
and one which is not (the degree-`2` tachyons of `GX.exists_positive_negative`, swapped). -/
theorem exists_isPositiveGlue_and_not_isPositiveGlue {p : HS 2}
    (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L L' : Type) (_ : TopologicalSpace L) (_ : TopologicalSpace L') (C : GammaLinkCircle L)
      (C' : GammaLinkCircle L'), C.pt = p ∧ C'.pt = p ∧ C.IsPositiveGlue ∧ ¬ C.IsRegular ∧
        ¬ C'.IsPositiveGlue := by
  obtain ⟨L, L', _, _, C, C', hC, hC', hpos, hneg, -⟩ := exists_positive_negative hp
  exact ⟨L', L, inferInstance, inferInstance, C', C, hC', hC, hneg.isPositiveGlue,
    fun hr => hneg.not_isPositive hr.isPositive, hpos.not_isPositiveGlue⟩

/-! ### Isomorphism invariance -/

section Iso

variable {L' : Type*} [TopologicalSpace L']

/-- The inverse of a `(Γ_p, ℓ(p))`-homeomorphism is one (a copy of HSPositive's private lemma). -/
theorem isGXMorphism_homeomorph_symm_link' {p : HS 2} [ChartedSpace (Link p) L]
    [ChartedSpace (Link p) L'] {φ : L ≃ₜ L'} (hφ : IsGXMorphism (GammaP p) (Link p) φ) :
    IsGXMorphism (GammaP p) (Link p) φ.symm := by
  refine ⟨φ.symm.continuous, fun y => ?_⟩
  obtain ⟨g, hg⟩ := hφ.exists_smul_eq (φ.symm y)
  refine ⟨g⁻¹, ?_⟩
  filter_upwards [φ.symm.continuous.continuousAt.eventually hg] with y' hy'
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply] at hy'
  rw [hy', inv_smul_smul]

/-- **Positivity in the paper's convention is an isomorphism invariant** (same `p`). -/
theorem GammaLinkCircle.IsIso.isPositiveGlue {C' : GammaLinkCircle L'} {φ : L ≃ₜ L'}
    (hφ : C.IsIso C' φ) (hC : C.IsPositiveGlue) : C'.IsPositiveGlue := by
  obtain ⟨hpt, hmor⟩ := hφ
  obtain ⟨q, atl, hgr, hcirc⟩ := C'
  simp only at hpt
  subst hpt
  letI := C.atlas
  letI : ChartedSpace (Link C.pt) L' := atl
  have hmor' : IsGXMorphism (GammaP C.pt) (Link C.pt) φ := hmor
  have hinv := isGXMorphism_homeomorph_symm_link' hmor'
  set C' : GammaLinkCircle L' := ⟨C.pt, atl, hgr, hcirc⟩ with hC'
  have htr : ∀ {θ : TpHS C.pt ≃ₗ[ℝ] ℂ} {E : ℝ → L'} {D : ℝ → ℝ} {f : GTilde},
      C'.IsLiftedDev θ E D f → C.IsLiftedDev θ (φ.symm ∘ E) D f := by
    intro θ E D f h
    obtain ⟨hE, hDc, hDm, hd, hDf⟩ := h
    refine ⟨⟨hE.isCoveringMap.homeomorph_comp φ.symm, φ.symm.surjective.comp hE.surjective,
      fun s => by simp only [Function.comp_apply, hE.add_one],
      fun s t h => hE.fiber s t (φ.symm.injective h)⟩, hDc, hDm, fun s => ?_, hDf⟩
    obtain ⟨A₁, h₁⟩ := hd s
    obtain ⟨A₂, h₂⟩ := hinv.exists_smul_eq (E s)
    refine ⟨A₁ * A₂⁻¹, ?_⟩
    filter_upwards [h₁, hE.isCoveringMap.continuous.continuousAt.eventually h₂] with s' hs1 hs2
    show (linkCover C.pt θ ∘ D) s' =
      (A₁ * A₂⁻¹) • chartAt (Link C.pt) (φ.symm (E s)) (φ.symm (E s'))
    rw [hs2, mul_smul, inv_smul_smul, hs1]
  have hiP : ∀ y : L', y ∈ C'.iPlusL → φ.symm y ∈ C.iPlusL := fun y hy => by
    obtain ⟨A, hA⟩ := hinv.exists_smul_eq y
    have e := hA.self_of_nhds
    show chartAt (Link C.pt) (φ.symm y) (φ.symm y) ∈ iPlus C.pt
    rw [e, smul_mem_iPlus_iff]
    exact hy
  refine ⟨fun hp hreg => ?_, fun hp θ hθ E D f h k g hg hfg hk s hs =>
    hC.spacelike hp θ hθ _ D f (htr h) k g hg hfg hk s (hiP _ hs),
    fun hp θ hθ E D f h k g hg hfg hk => hC.lightlike hp θ hθ _ D f (htr h) k g hg hfg hk⟩
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C'.exists_isLiftedDev θ
  have hcone : C'.coneAngle = C.coneAngle := by
    rw [GammaLinkCircle.coneAngle_eq (C := C') hθ h, GammaLinkCircle.coneAngle_eq hθ (htr h)]
  rw [hcone]
  refine hC.timelike hp fun ⟨ψ, hψ⟩ => hreg ⟨φ.symm.trans ψ, rfl, ?_⟩
  obtain ⟨_, hψm⟩ := hψ
  have hψm' : IsGXMorphism (GammaP C.pt) (Link C.pt) ψ := hψm
  exact hψm'.comp hinv

end Iso

end Circle

/-! ## 2. Positive singular HS-surfaces and interactions in the paper's convention -/

section Surface

variable {M : Type*} [TopologicalSpace M]

/-- **The singular point `x` is positive** (paper's convention): it has a link at `p̄` positive in
the paper's convention. -/
def SingularHSStructure.IsPositiveGlueAt (A : SingularHSStructure M) (x : M) : Prop :=
  ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
    A.IsApexLink x C ∧ C.IsPositiveGlue

/-- **`bbsdef:hs_surface_interaction_singular_line`, positivity of record** (DEC-232, DEC-226 (c)):
a singular HS-surface (equivalently an interaction, through its HS-sphere) is positive if every
point of `𝒮` has a link at `p̄` positive in the paper's convention. -/
def SingularHSStructure.IsPositiveGlue (A : SingularHSStructure M) : Prop :=
  ∀ x ∈ A.sing, A.IsPositiveGlueAt x

/-- The « every link » reading in the paper's convention. -/
def SingularHSStructure.IsPositiveGlueEvery (A : SingularHSStructure M) : Prop :=
  ∀ x ∈ A.sing, ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
    A.IsApexLink x C → C.IsPositiveGlue

/-- « Every link » and the existence of links give « some link ». -/
theorem SingularHSStructure.IsPositiveGlueEvery.isPositiveGlue {A : SingularHSStructure M}
    (hA : A.IsPositiveGlueEvery) (hL : A.HasApexLinks) : A.IsPositiveGlue := by
  intro x hx
  obtain ⟨L, _, C, hC⟩ := hL x hx
  exact ⟨L, inferInstance, C, hC, hA x hx L inferInstance C hC⟩

/-- A positive structure has links at `p̄`. -/
theorem SingularHSStructure.IsPositiveGlue.hasApexLinks {A : SingularHSStructure M}
    (hA : A.IsPositiveGlue) : A.HasApexLinks := by
  intro x hx
  obtain ⟨L, _, C, hL, -⟩ := hA x hx
  exact ⟨L, inferInstance, C, hL⟩

/-- **A (regular) HS-surface is positive.** -/
theorem SingularHSStructure.isPositiveGlue_ofHSSurface (M : Type*) [TopologicalSpace M]
    [ChartedSpace (HS 2) M] [IsHSSurface M] :
    (SingularHSStructure.ofHSSurface M).IsPositiveGlue :=
  fun x hx => absurd hx (notMem_empty x)

/-- **A positive singular line has a positive apex**: `p̄` is a positive singular point of
`𝔢(L)` when `L` is positive. -/
theorem GammaLinkCircle.DevData.isPositiveGlueAt_north {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (hC : C.IsPositiveGlue) :
    haveI := C.nonempty
    Δ.suspStructure.IsPositiveGlueAt (BiSusp.north L) := by
  haveI := C.nonempty
  exact ⟨L, inferInstance, C, Δ.isApexLink_north, hC⟩

/-- **Positivity of `𝔢(L)` (every link) gives positivity of `L`.** -/
theorem GammaLinkCircle.DevData.isPositiveGlue_of_isPositiveGlueEvery {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (h : Δ.suspStructure.IsPositiveGlueEvery) : C.IsPositiveGlue := by
  haveI := C.nonempty
  have hN : BiSusp.north L ∈ Δ.suspStructure.sing := Or.inl rfl
  exact h _ hN L inferInstance C Δ.isApexLink_north

/-- **`𝔢(L) ∖ {−p̄}` is positive when `L` is.** -/
theorem GammaLinkCircle.DevData.isPositiveGlue_offSouth {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData) (hC : C.IsPositiveGlue) :
    (Δ.suspStructure.restrictTo (BiSusp.offSouth L)).IsPositiveGlue :=
  fun _ hx => ⟨L, inferInstance, C, Δ.isApexLink_offSouth hx, hC⟩

/-- **Non-vacuity**: at every `p ∈ dS²`, a singular HS-surface positive in the paper's
convention whose one singular point is linked by a non-regular space-like circle at `p`, positive
in the paper's convention (`𝔢(L) ∖ {−p̄}`, `L` the library-negative tachyon of
`GX.exists_positive_negative`). -/
theorem exists_isPositiveGlue_isSingularHSSurface {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsSingularHSSurface M A ∧
      A.IsPositiveGlue ∧ ∃ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L)
        (C : GammaLinkCircle L), C.pt = p ∧ A.IsApexLink x C ∧ C.IsPositiveGlue ∧
          ¬ C.IsRegular := by
  obtain ⟨L', L, _, _, C', C, -, hC, -, hneg, -⟩ := exists_positive_negative hp
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  obtain ⟨hN, hNs⟩ := Δ.north_mem_sing_offSouth
  exact ⟨BiSusp.offSouth L, inferInstance, _, Δ.isSingularHSSurface_offSouth,
    Δ.isPositiveGlue_offSouth hneg.isPositiveGlue, _, hNs, L, inferInstance, C, hC,
    Δ.isApexLink_offSouth hNs, hneg.isPositiveGlue,
    fun hr => hneg.not_isPositive hr.isPositive⟩

/-- **Non-vacuity**: at every `p ∈ dS²`, a singular HS-sphere `𝔢(L)` not positive in the paper's
convention (every-link reading; `L` the library-positive tachyon). -/
theorem exists_not_isPositiveGlueEvery {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt = p ∧ ¬ Δ.suspStructure.IsPositiveGlueEvery := by
  obtain ⟨L, L', _, _, C, C', hC, -, hpos, -, -⟩ := exists_positive_negative hp
  obtain ⟨Δ⟩ := C.nonempty_devData
  exact ⟨L, inferInstance, C, Δ, hC,
    fun h => hpos.not_isPositiveGlue (Δ.isPositiveGlue_of_isPositiveGlueEvery h)⟩

end Surface

/-! ## 3. `bbsrem:cheminsing` as printed -/

open Cheminsing in
/-- **`bbsrem:cheminsing`** (l.1495–1500), in the convention of record (DEC-232, DEC-233): for
the family of `GX.bbsrem_cheminsing_reading` (same hypotheses), the wedge link exists, and at
time-like `x` it is an elliptic singularity of positive mass, positive, not regular; at
light-like `x` it is a light-like singularity, positive and not regular; at `x ∈ dS²` it is a
space-like singularity, positive (« positive mass », DEC-233) and not regular. -/
theorem bbsrem_cheminsing {q₁ q₂ : HS 2} (h₁ : q₁ ∈ HS.piece 2 .bdPlus)
    (h₂ : q₂ ∈ HS.piece 2 .bdPlus) {P : Set (HS 2)} (hP : P ⊆ HS.piece 2 .bdPlus) {x : HS 2}
    (hx : x ∈ region q₁ q₂) (hPx : ∀ q ∈ P, Causal.Flat.minkB (x : 𝕄) q ≠ 0)
    {θ : TpHS x ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent x θ) {a b : ℝ} (hab : a < b) (hba : b < a + 2)
    (hW : ∀ t ∈ Icc a b, ∃ q ∈ P, linkCover x θ t = dirOf x q) {h : GammaP x}
    (hends : (linkCover x θ a = dirOf x q₁ ∧ linkCover x θ b = dirOf x q₂ ∧
        h = (wedgeIsom h₁ h₂ hx)⁻¹) ∨
      (linkCover x θ a = dirOf x q₂ ∧ linkCover x θ b = dirOf x q₁ ∧ h = wedgeIsom h₁ h₂ hx)) :
    (∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
        (GammaLinkCircle.mk x cs hcs hL).IsWedgeLink θ a b h) ∧
    ∀ {L : Type} [TopologicalSpace L] (cs : ChartedSpace (Link x) L)
      (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
      (GammaLinkCircle.mk x cs hcs hL).IsWedgeLink θ a b h →
      (Causal.Flat.minkQ (x : 𝕄) < 0 →
        (GammaLinkCircle.mk x cs hcs hL).coneAngle < 2 * π ∧
        0 < (GammaLinkCircle.mk x cs hcs hL).mass ∧
        (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk x cs hcs hL).IsRegular) ∧
      (Causal.Flat.minkQ (x : 𝕄) = 0 →
        (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk x cs hcs hL).IsRegular) ∧
      (x ∈ HS.piece 2 .deSitter →
        (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk x cs hcs hL).IsRegular) := by
  obtain ⟨hex, hall⟩ := bbsrem_cheminsing_reading h₁ h₂ hP hx hPx hθ hab hba hW hends
  refine ⟨hex, fun cs hcs hL hC => ?_⟩
  obtain ⟨ht, hl, hs⟩ := hall cs hcs hL hC
  refine ⟨fun hp => ?_, fun hp => ?_, fun hp => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := ht hp
    exact ⟨h1, h2,
      (GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike (C := GammaLinkCircle.mk x cs hcs hL)
        hp).2 h3, h4⟩
  · obtain ⟨h1, -, h3⟩ := hl hp
    exact ⟨h1.isPositiveGlue, fun hr => h3 hr.isPositive⟩
  · obtain ⟨h1, -, h3⟩ := hs hp
    exact ⟨h1.isPositiveGlue, fun hr => h3 hr.isPositive⟩

namespace Cheminsing

open HSCheminsing

/-- **The light-like clause of `bbsrem:cheminsing` holds**, on the explicit member of
`GX.not_cheminsing_lightlike_positive` (`x_∞ = (1, 1, 0) ∈ ∂ℍ²₊`, the arc `arcP` from
`(1, 0, 1)` to `(1, −1, 0)`): the light-like singularity is positive in the paper's convention
(l.1499–1500) and not regular. -/
theorem cheminsing_lightlike_pos :
    ∃ (hx : qPt 0 ∈ region (qPt (π / 2)) (qPt π)) (θ : TpHS (qPt 0) ≃ₗ[ℝ] ℂ) (a b : ℝ)
      (h : GammaP (qPt 0)),
      qPt 0 ∈ HS.piece 2 .bdPlus ∧ qPt 0 ∉ arcP ∧
      (∀ q ∈ arcP, Causal.Flat.minkB (qPt 0 : 𝕄) q ≠ 0) ∧
      IsOrientedTangent (qPt 0) θ ∧ a < b ∧ b < a + 2 ∧
      (∀ t ∈ Icc a b, ∃ q ∈ arcP, linkCover (qPt 0) θ t = dirOf (qPt 0) q) ∧
      ((linkCover (qPt 0) θ a = dirOf (qPt 0) (qPt (π / 2)) ∧
          linkCover (qPt 0) θ b = dirOf (qPt 0) (qPt π) ∧
          h = (wedgeIsom (qPt_mem _) (qPt_mem _) hx)⁻¹) ∨
        (linkCover (qPt 0) θ a = dirOf (qPt 0) (qPt π) ∧
          linkCover (qPt 0) θ b = dirOf (qPt 0) (qPt (π / 2)) ∧
          h = wedgeIsom (qPt_mem _) (qPt_mem _) hx)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (qPt 0)) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (qPt 0)) (Link (qPt 0)))) (hL : IsCircle L),
        (GammaLinkCircle.mk (qPt 0) cs hcs hL).IsWedgeLink θ a b h ∧
        (GammaLinkCircle.mk (qPt 0) cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk (qPt 0) cs hcs hL).IsRegular := by
  obtain ⟨hx, θ, a, b, h, h1, h2, h3, h4, h5, h6, h7, h8, L, _, cs, hcs, hL, hC, hN, -, hnP⟩ :=
    not_cheminsing_lightlike_positive
  exact ⟨hx, θ, a, b, h, h1, h2, h3, h4, h5, h6, h7, h8, L, inferInstance, cs, hcs, hL, hC,
    hN.isPositiveGlue, fun hr => hnP hr.isPositive⟩

/-- **The space-like clause of `bbsrem:cheminsing` holds**, on the explicit member of
`GX.not_cheminsing_spacelike_positive` (`x = [(1/2, 1, 0)] ∈ dS²`, past `x_∞` on the
deformation): the space-like singularity is positive in the paper's convention (« positive
mass », DEC-233) and not regular. -/
theorem cheminsing_spacelike_pos :
    ∃ (hx : defPath (qPt 0) (1 / 2) ∈ region (qPt (π / 2)) (qPt π))
      (θ : TpHS (defPath (qPt 0) (1 / 2)) ≃ₗ[ℝ] ℂ) (a b : ℝ)
      (h : GammaP (defPath (qPt 0) (1 / 2))),
      defPath (qPt 0) (1 / 2) ∈ HS.piece 2 .deSitter ∧
      (∀ q ∈ arcP, Causal.Flat.minkB (defPath (qPt 0) (1 / 2) : 𝕄) q ≠ 0) ∧
      IsOrientedTangent (defPath (qPt 0) (1 / 2)) θ ∧ a < b ∧ b < a + 2 ∧
      (∀ t ∈ Icc a b, ∃ q ∈ arcP, linkCover (defPath (qPt 0) (1 / 2)) θ t =
        dirOf (defPath (qPt 0) (1 / 2)) q) ∧
      ((linkCover (defPath (qPt 0) (1 / 2)) θ a = dirOf (defPath (qPt 0) (1 / 2)) (qPt (π / 2)) ∧
          linkCover (defPath (qPt 0) (1 / 2)) θ b = dirOf (defPath (qPt 0) (1 / 2)) (qPt π) ∧
          h = (wedgeIsom (qPt_mem _) (qPt_mem _) hx)⁻¹) ∨
        (linkCover (defPath (qPt 0) (1 / 2)) θ a = dirOf (defPath (qPt 0) (1 / 2)) (qPt π) ∧
          linkCover (defPath (qPt 0) (1 / 2)) θ b =
            dirOf (defPath (qPt 0) (1 / 2)) (qPt (π / 2)) ∧
          h = wedgeIsom (qPt_mem _) (qPt_mem _) hx)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (defPath (qPt 0) (1 / 2))) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (defPath (qPt 0) (1 / 2)))
          (Link (defPath (qPt 0) (1 / 2))))) (hL : IsCircle L),
        (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsWedgeLink θ a b h ∧
        (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsRegular := by
  obtain ⟨hx, θ, a, b, h, h1, h2, h3, h4, h5, h6, h7, L, _, cs, hcs, hL, hC, hN, -, hnP⟩ :=
    not_cheminsing_spacelike_positive
  exact ⟨hx, θ, a, b, h, h1, h2, h3, h4, h5, h6, h7, L, inferInstance, cs, hcs, hL, hC,
    hN.isPositiveGlue, fun hr => hnP hr.isPositive⟩

end Cheminsing

/-! ## 4. `bbsrem:cuttachyon2` in the paper's convention -/

namespace HolonomyBridge

/-- `⟨w, j⟩ ≠ 0` for a light-like tangent vector `w` at `x ∈ dS²`. -/
theorem minkB_jVec_ne {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : IsNullTangent x w) : Causal.Flat.minkB w (jVec x) ≠ 0 := by
  obtain ⟨a, b, hwab, hab, ha⟩ := CutGlue.IsNullTangent.decomp hx hw
  obtain ⟨-, h11, h01, -, -, -, -⟩ := CutGlue.frame hx
  rw [hwab]
  simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left, h11, h01, mul_zero,
    zero_add, mul_one]
  intro hb0; rw [hb0] at hab; exact ha (pow_eq_zero_iff two_ne_zero |>.1 (by rw [← hab]; ring))

/-- The push of the boost of rapidity `ζ ≠ 0` on the ray `r`, for all `s ∈ ]0, ε[`, by a sign. -/
theorem push_ray {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄} (hw : IsNullTangent x w)
    {ζ : ℝ} (hζ : ζ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ((∀ s ∈ Ioo 0 ε, CutGlue.IsCausalPast
      (((GammaP.dsBoost hx ζ : GammaP x) : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) ↔
        Causal.Flat.minkB w (jVec x) * ζ < 0) ∧
    ((∀ s ∈ Ioo 0 ε, CutGlue.IsCausalFuture
      (((GammaP.dsBoost hx ζ : GammaP x) : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) ↔
        0 < Causal.Flat.minkB w (jVec x) * ζ) :=
  ⟨⟨fun H => (CutGlue.push_iff hx hw hζ (half_pos hε)).1.1 (H _ ⟨half_pos hε, half_lt_self hε⟩),
      fun H _s hs => (CutGlue.push_iff hx hw hζ hs.1).1.2 H⟩,
    ⟨fun H => (CutGlue.push_iff hx hw hζ (half_pos hε)).2.1 (H _ ⟨half_pos hε, half_lt_self hε⟩),
      fun H _s hs => (CutGlue.push_iff hx hw hζ hs.1).2.2 H⟩⟩

/-- **A future-oriented light-like tangent vector** at every `x ∈ dS²`: `e₀ + j`. -/
theorem isNullTangent_frame {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) :
    IsNullTangent x (GammaP.dsE₀ x + jVec x) ∧
      Causal.Flat.IsFutureCausal (GammaP.dsE₀ x + jVec x) := by
  obtain ⟨h00, h11, h01, hx0, hx1, hpos, hj1⟩ := CutGlue.frame hx
  have hfst : (GammaP.dsE₀ x + jVec x).1 = (GammaP.dsE₀ x).1 := by
    rw [Prod.fst_add, hj1, add_zero]
  have hQ : Causal.Flat.minkQ (GammaP.dsE₀ x + jVec x) = 0 := by
    rw [Causal.Flat.minkQ_eq_minkB]
    simp only [Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_right, h00, h11, h01,
      Causal.Flat.minkB_comm (jVec x) (GammaP.dsE₀ x)]
    norm_num
  refine ⟨⟨by rw [Causal.Flat.minkB_add_right, hx0, hx1, add_zero], hQ, fun h0 => ?_⟩,
    ⟨by rw [hfst]; exact hpos.le, hQ.le⟩⟩
  have := congrArg Prod.fst h0
  rw [hfst] at this
  have h0' : (0 : 𝕄).1 = 0 := rfl
  rw [h0'] at this
  linarith

end HolonomyBridge

section CutGlueSec

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {w : 𝕄} {γ : GammaP C.pt}
  {src : Bool}

/-- The surgery link is positive in the paper's convention iff it is not positive in the
library's (it is a tachyon of degree `2`). -/
theorem GammaLinkCircle.IsCutGlueLink.isPositiveGlue_iff_not_isPositive
    (h : C.IsCutGlueLink w γ src) (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w)
    (hγ : γ ≠ 1) : C.IsPositiveGlue ↔ ¬ C.IsPositive := by
  obtain ⟨-, hT⟩ := h.hasType hx hw hγ
  rcases hT with ⟨θ, hθ, E, D, f, hl, -, hk, g, hfix, hh, hfg, -⟩ |
      ⟨θ, hθ, E, D, f, hl, -, hk, g, hfix, hh, hfg, -⟩ <;>
    exact GammaLinkCircle.isPositiveGlue_iff_not_isPositive_of_deSitter hx hθ hl hk hfix hh hfg

/-- **Positivity under the printed rule** (l.1303–1304, the future copy of `r` glued into the past
copy), **in the paper's convention**: positive iff `γ y` lies in the causal future of `y` for
every `y ∈ r`, whatever the orientation of `r`. -/
theorem GammaLinkCircle.IsCutGlueLink.isPositiveGlue_iff_future (h : C.IsCutGlueLink w γ true)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) (hγ : γ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
      CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s) := by
  rw [h.isPositiveGlue_iff_not_isPositive hx hw hγ, (h.isPositive_iff_past hx hw hγ hε).1]
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hx γ
  have hζ : ζ ≠ 0 := fun h0 => hγ (by rw [h0, GammaP.dsBoost_zero])
  have hb := HolonomyBridge.minkB_jVec_ne hx hw
  rw [(HolonomyBridge.push_ray hx hw hζ hε).1, (HolonomyBridge.push_ray hx hw hζ hε).2]
  have hne : Causal.Flat.minkB w (jVec C.pt) * ζ ≠ 0 := mul_ne_zero hb hζ
  constructor
  · intro hn
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact absurd h' hn
    · exact h'
  · intro hp hn
    linarith

/-- **Positivity under the other rule** (the past copy glued into the future copy), in the
paper's convention: positive iff `γ y` lies in the causal past of `y` for every `y ∈ r`. -/
theorem GammaLinkCircle.IsCutGlueLink.isPositiveGlue_iff_past (h : C.IsCutGlueLink w γ false)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) (hγ : γ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
      CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s) := by
  rw [h.isPositiveGlue_iff_not_isPositive hx hw hγ, (h.isPositive_iff_future hx hw hγ hε).1]
  obtain ⟨ζ, rfl⟩ := GammaP.exists_eq_dsBoost hx γ
  have hζ : ζ ≠ 0 := fun h0 => hγ (by rw [h0, GammaP.dsBoost_zero])
  have hb := HolonomyBridge.minkB_jVec_ne hx hw
  rw [(HolonomyBridge.push_ray hx hw hζ hε).1, (HolonomyBridge.push_ray hx hw hζ hε).2]
  have hne : Causal.Flat.minkB w (jVec C.pt) * ζ ≠ 0 := mul_ne_zero hb hζ
  constructor
  · intro hn
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact h'
    · exact absurd h' hn
  · intro hp hn
    linarith

/-- **`bbsrem:cuttachyon2` in the convention of record (DEC-232), under the printed rule**
(l.1303–1304): the singularity is space-like of degree `2`; if `r` is future oriented it is
positive iff `γ y` lies in the future of `y` for every `y ∈ r` (**as printed**); if `r` is past
oriented it is positive iff `γ y` lies in the **future** of `y` (the printed « past » fails,
`GX.not_cuttachyon2_past_printed`). -/
theorem GammaLinkCircle.IsCutGlueLink.bbsrem_cuttachyon2 (h : C.IsCutGlueLink w γ true)
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) (hγ : γ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    (¬ C.IsRegular ∧ (C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2))) ∧
    (Causal.Flat.IsFutureCausal w → (C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s))) ∧
    (Causal.Flat.IsFutureCausal (-w) → (C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s))) :=
  ⟨h.hasType hx hw hγ, fun _ => h.isPositiveGlue_iff_future hx hw hγ hε,
    fun _ => h.isPositiveGlue_iff_future hx hw hγ hε⟩

/-- **The rule under which both printed clauses hold in the paper's convention**: the copy of `r`
glued by `γ` is the one on the future side of the line of `r` when `r` is future oriented
(`src = true`), on its past side when `r` is past oriented (`src = false`). -/
theorem GammaLinkCircle.IsCutGlueLink.bbsrem_cuttachyon2_glue_reading
    (hx : C.pt ∈ HS.piece 2 .deSitter) (hw : IsNullTangent C.pt w) (hγ : γ ≠ 1) {ε : ℝ}
    (hε : 0 < ε) :
    (Causal.Flat.IsFutureCausal w → C.IsCutGlueLink w γ true →
      (¬ C.IsRegular ∧ (C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2))) ∧
      (C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s))) ∧
    (Causal.Flat.IsFutureCausal (-w) → C.IsCutGlueLink w γ false →
      (¬ C.IsRegular ∧ (C.HasType (.spacelike true 2) ∨ C.HasType (.spacelike false 2))) ∧
      (C.IsPositiveGlue ↔ ∀ s ∈ Ioo 0 ε,
        CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • rayPt C.pt w s) (rayPt C.pt w s))) :=
  ⟨fun _ h => ⟨h.hasType hx hw hγ, h.isPositiveGlue_iff_future hx hw hγ hε⟩,
    fun _ h => ⟨h.hasType hx hw hγ, h.isPositiveGlue_iff_past hx hw hγ hε⟩⟩

end CutGlueSec

/-- **The past-oriented clause of `bbsrem:cuttachyon2` fails in the paper's convention** (DEC-232),
under the printed rule (`src = true`): at every `x ∈ dS²` and every past-oriented light-like `w`,
some `γ ∈ Γ_x ∖ {1}` sends every point of the ray into its own causal past while the surgery link
is not positive. -/
theorem not_cuttachyon2_past_printed {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : IsNullTangent x w) (_hwp : Causal.Flat.IsFutureCausal (-w)) :
    ∃ γ : GammaP x, γ ≠ 1 ∧ (∀ s, 0 < s →
        CutGlue.IsCausalPast ((γ : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
        (GammaLinkCircle.mk x cs hcs hL).IsCutGlueLink w γ true ∧
        ¬ (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue := by
  have hb := HolonomyBridge.minkB_jVec_ne hx hw
  have hnb : -Causal.Flat.minkB w (jVec x) ≠ 0 := neg_ne_zero.2 hb
  have hγ : GammaP.dsBoost hx (-Causal.Flat.minkB w (jVec x)) ≠ 1 := CutGlue.dsBoost_ne_one hx hnb
  have hbb : Causal.Flat.minkB w (jVec x) * -Causal.Flat.minkB w (jVec x) < 0 := by
    nlinarith [mul_self_pos.2 hb]
  refine ⟨GammaP.dsBoost hx (-Causal.Flat.minkB w (jVec x)), hγ,
    fun s hs => (CutGlue.push_iff hx hw hnb hs).1.2 hbb, ?_⟩
  obtain ⟨L, _, cs, hcs, hL, hC⟩ :=
    exists_isCutGlueLink hx w (GammaP.dsBoost hx (-Causal.Flat.minkB w (jVec x))) true
  refine ⟨L, inferInstance, cs, hcs, hL, hC, fun hP => ?_⟩
  have h1 := ((hC.isPositiveGlue_iff_future hx hw hγ one_pos).1 hP) (1 / 2)
    ⟨by norm_num, by norm_num⟩
  have h2 := (CutGlue.push_iff hx hw hnb (by norm_num : (0 : ℝ) < 1 / 2)).2.1 h1
  linarith

/-- **The worked instance** (`T_m`, l.1229–1233, read on the link; dispatch): at every `x ∈ dS²`
and every future-oriented light-like `w`, some `γ ∈ Γ_x ∖ {1}` sends every point of the ray `r`
into its own causal future, and the link of the surgery under the printed rule is positive in the
paper's convention (and negative in the library's). -/
theorem cuttachyon2_future_isPositiveGlue {x : HS 2} (hx : x ∈ HS.piece 2 .deSitter) {w : 𝕄}
    (hw : IsNullTangent x w) (_hwf : Causal.Flat.IsFutureCausal w) :
    ∃ γ : GammaP x, γ ≠ 1 ∧ (∀ s, 0 < s →
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt x w s) (rayPt x w s)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link x) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP x) (Link x))) (hL : IsCircle L),
        (GammaLinkCircle.mk x cs hcs hL).IsCutGlueLink w γ true ∧
        (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk x cs hcs hL).IsPositive := by
  have hb := HolonomyBridge.minkB_jVec_ne hx hw
  have hγ : GammaP.dsBoost hx (Causal.Flat.minkB w (jVec x)) ≠ 1 := CutGlue.dsBoost_ne_one hx hb
  have hbb : 0 < Causal.Flat.minkB w (jVec x) * Causal.Flat.minkB w (jVec x) :=
    mul_self_pos.2 hb
  refine ⟨GammaP.dsBoost hx (Causal.Flat.minkB w (jVec x)), hγ,
    fun s hs => (CutGlue.push_iff hx hw hb hs).2.2 hbb, ?_⟩
  obtain ⟨L, _, cs, hcs, hL, hC⟩ :=
    exists_isCutGlueLink hx w (GammaP.dsBoost hx (Causal.Flat.minkB w (jVec x))) true
  have hP : (GammaLinkCircle.mk x cs hcs hL).IsPositiveGlue :=
    (hC.isPositiveGlue_iff_future hx hw hγ one_pos).2
      fun s hs => (CutGlue.push_iff hx hw hb hs.1).2.2 hbb
  exact ⟨L, inferInstance, cs, hcs, hL, hC, hP,
    (hC.isPositiveGlue_iff_not_isPositive hx hw hγ).1 hP⟩

open Cheminsing in
/-- **The worked instance, explicit**: at `x = [(1/2, 1, 0)] ∈ dS²` with the future-oriented
light-like `w = e₀ + j`. -/
theorem cuttachyon2_instance :
    defPath (qPt 0) (1 / 2) ∈ HS.piece 2 .deSitter ∧
      IsNullTangent (defPath (qPt 0) (1 / 2))
        (GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2))) ∧
      Causal.Flat.IsFutureCausal
        (GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2))) ∧
      ∃ γ : GammaP (defPath (qPt 0) (1 / 2)), γ ≠ 1 ∧ (∀ s, 0 < s →
        CutGlue.IsCausalFuture ((γ : Causal.Flat.lorentz 2) • rayPt (defPath (qPt 0) (1 / 2))
          (GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2))) s)
          (rayPt (defPath (qPt 0) (1 / 2))
            (GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2))) s)) ∧
      ∃ (L : Type) (_ : TopologicalSpace L) (cs : ChartedSpace (Link (defPath (qPt 0) (1 / 2))) L)
        (hcs : HasGroupoid L (gxGroupoid (GammaP (defPath (qPt 0) (1 / 2)))
          (Link (defPath (qPt 0) (1 / 2))))) (hL : IsCircle L),
        (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsCutGlueLink
          (GammaP.dsE₀ (defPath (qPt 0) (1 / 2)) + jVec (defPath (qPt 0) (1 / 2))) γ true ∧
        (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsPositiveGlue ∧
        ¬ (GammaLinkCircle.mk (defPath (qPt 0) (1 / 2)) cs hcs hL).IsPositive := by
  obtain ⟨-, -, -, -, -, hds, -⟩ := not_cheminsing_spacelike_positive
  obtain ⟨hw, hwf⟩ := HolonomyBridge.isNullTangent_frame hds
  exact ⟨hds, hw, hwf, cuttachyon2_future_isPositiveGlue hds hw hwf⟩

/-! ## 5. `bbsrem:previous_section_observed_only` in the paper's convention -/

section Remark

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']

/-- **(iii), moved-`p` reading, paper's convention**: a positive and a negative hyperbolic
`(Γ_p, ℓ(p))`-circle are isomorphic through no move. -/
theorem not_isIsoVia_of_positiveGlue_of_negativeGlue {C : GammaLinkCircle L}
    {C' : GammaLinkCircle L'} (hC : C.IsSpacelikePositiveGlue) (hC' : C'.IsSpacelikeNegativeGlue)
    (B : Causal.Flat.lorentz 2) (h : B • C.pt = C'.pt) (φ : L ≃ₜ L') : ¬ C.IsIsoVia C' B h φ :=
  fun hφ => GammaLinkCircle.not_positive_and_negative
    (GammaLinkCircle.isSpacelikeNegativeGlue_iff.1 hC')
    (hφ.isSpacelikeNegative (GammaLinkCircle.isSpacelikePositiveGlue_iff.1 hC))

/-- **(iii), same-`p` reading, paper's convention** (l.930–931). -/
theorem not_isIso_of_positiveGlue_of_negativeGlue {C : GammaLinkCircle L}
    {C' : GammaLinkCircle L'} (hC : C.IsSpacelikePositiveGlue) (hC' : C'.IsSpacelikeNegativeGlue)
    (φ : L ≃ₜ L') : ¬ C.IsIso C' φ := fun hφ =>
  not_isIsoVia_of_positiveGlue_of_negativeGlue hC hC' 1 (by rw [one_smul]; exact hφ.1.symm) φ
    (hφ.isIsoVia_one (by rw [one_smul]; exact hφ.1.symm))

/-- **« Does not extend », paper's convention**: at every `p ∈ dS²`, a positive and a negative
hyperbolic circle of degree `2`, with conjugate lifted holonomies (`GX.exists_positive_negative`,
the two circles swapped). -/
theorem exists_positiveGlue_negativeGlue {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L L' : Type) (_ : TopologicalSpace L) (_ : TopologicalSpace L') (C : GammaLinkCircle L)
      (C' : GammaLinkCircle L'), C.pt = p ∧ C'.pt = p ∧ C.IsSpacelikePositiveGlue ∧
      C'.IsSpacelikeNegativeGlue ∧ ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ)
        (E : ℝ → L) (E' : ℝ → L') (D D' : ℝ → ℝ) (f f' : GTilde), C.IsLiftedDev θ E D f ∧
        C'.IsLiftedDev θ' E' D' f' ∧ ∃ κ : GTilde, f' = κ * f * κ⁻¹ := by
  obtain ⟨L, L', _, _, C, C', hC, hC', hpos, hneg, θ, θ', E, E', D, D', f, f', h, h', κ, hκ⟩ :=
    exists_positive_negative hp
  refine ⟨L', L, inferInstance, inferInstance, C', C, hC', hC,
    GammaLinkCircle.isSpacelikePositiveGlue_iff.2 hneg,
    GammaLinkCircle.isSpacelikeNegativeGlue_iff.2 hpos, θ', θ, E', E, D', D, f', f, h', h, κ⁻¹,
    ?_⟩
  rw [hκ]; group

/-- **`bbsrem:previous_section_observed_only` (iii) and « does not extend », in the convention of
record (DEC-232) and under both readings of the isomorphism (DEC-221 (a))**: (1) a positive and a
negative hyperbolic `(Γ_p, ℓ(p))`-circle are not isomorphic, with the same `p` or through any move,
(2) nor in the other order; (3) at every `p ∈ dS²`, a positive and a negative one with
`ℝP¹`-isomorphic underlying circles. The statement is symmetric under positive ↔ negative, which
is why it holds in both conventions. -/
theorem bbsrem_previous_section_observed_only :
    (∀ (C : GammaLinkCircle L) (C' : GammaLinkCircle L'), C.IsSpacelikePositiveGlue →
      C'.IsSpacelikeNegativeGlue → (∀ φ, ¬ C.IsIso C' φ) ∧
        ∀ B h φ, ¬ C.IsIsoVia C' B h φ) ∧
    (∀ (C : GammaLinkCircle L) (C' : GammaLinkCircle L'), C.IsSpacelikeNegativeGlue →
      C'.IsSpacelikePositiveGlue → (∀ φ, ¬ C.IsIso C' φ) ∧
        ∀ B h φ, ¬ C.IsIsoVia C' B h φ) ∧
    ∀ p : HS 2, p ∈ HS.piece 2 .deSitter →
    ∃ (M M' : Type) (_ : TopologicalSpace M) (_ : TopologicalSpace M') (C : GammaLinkCircle M)
      (C' : GammaLinkCircle M'), C.pt = p ∧ C'.pt = p ∧ C.IsSpacelikePositiveGlue ∧
      C'.IsSpacelikeNegativeGlue ∧ (∀ φ, ¬ C.IsIso C' φ) ∧ (∀ B h φ, ¬ C.IsIsoVia C' B h φ) ∧
      ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (θ' : TpHS C'.pt ≃ₗ[ℝ] ℂ),
        letI := C.rp1ChartedSpace θ
        letI := C'.rp1ChartedSpace θ'
        haveI := C.rp1_hasGroupoid θ
        haveI := C'.rp1_hasGroupoid θ'
        ∃ φ : M' ≃ₜ M, IsRP1Iso φ := by
  refine ⟨fun C C' hC hC' => ⟨fun φ => not_isIso_of_positiveGlue_of_negativeGlue hC hC' φ,
      fun B h φ => not_isIsoVia_of_positiveGlue_of_negativeGlue hC hC' B h φ⟩,
    fun C C' hC hC' => ?_, fun p hp => ?_⟩
  · rw [GammaLinkCircle.isSpacelikeNegativeGlue_iff] at hC
    rw [GammaLinkCircle.isSpacelikePositiveGlue_iff] at hC'
    exact ⟨fun φ => not_isIso_of_positive_of_negative hC hC' φ,
      fun B h φ => not_isIsoVia_of_positive_of_negative hC hC' B h φ⟩
  · obtain ⟨M, M', _, _, C, C', hC, hC', hpos, hneg, -, θ, θ', hrp⟩ :=
      exists_rp1Iso_not_isIso hp
    have hP := GammaLinkCircle.isSpacelikePositiveGlue_iff.2 hneg
    have hN := GammaLinkCircle.isSpacelikeNegativeGlue_iff.2 hpos
    exact ⟨M', M, inferInstance, inferInstance, C', C, hC', hC, hP, hN,
      fun φ => not_isIso_of_positiveGlue_of_negativeGlue hP hN φ,
      fun B h φ => not_isIsoVia_of_positiveGlue_of_negativeGlue hP hN B h φ, θ', θ, hrp⟩

end Remark

/-! ## 6. The earlier signs, checked (OQ-144) -/

/-- **`kfold_sign` in the paper's convention** (« with its sign kept »): the `k`-fold and the
degree-`2` circle are positive (negative) together, space-like and light-like. The statement is
symmetric under the swap. -/
theorem GammaLinkCircle.IsLiftedDev.kfold_sign_glue {L L₁ : Type*} [TopologicalSpace L]
    [TopologicalSpace L₁] {p : HS 2} {cs : ChartedSpace (Link p) L}
    {hcs : HasGroupoid L (gxGroupoid (GammaP p) (Link p))} {hL : IsCircle L}
    {cs₁ : ChartedSpace (Link p) L₁} {hcs₁ : HasGroupoid L₁ (gxGroupoid (GammaP p) (Link p))}
    {hL₁ : IsCircle L₁} {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ) {E : ℝ → L}
    {E₁ : ℝ → L₁} {D₁ : ℝ → ℝ} {g₁ : GTilde} {k : ℕ} (hk : 1 ≤ k) (hg₁ : ∃ x, g₁ x = x)
    (h : (GammaLinkCircle.mk p cs hcs hL).IsLiftedDev θ E (fun s => D₁ (k * s))
      (GTilde.delta ^ (2 * k : ℤ) * g₁ ^ k))
    (h₁ : (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsLiftedDev θ E₁ D₁
      (GTilde.delta ^ (2 : ℤ) * g₁)) :
    ((GammaLinkCircle.mk p cs hcs hL).IsSpacelikePositiveGlue ↔
        (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsSpacelikePositiveGlue) ∧
      ((GammaLinkCircle.mk p cs hcs hL).IsSpacelikeNegativeGlue ↔
        (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsSpacelikeNegativeGlue) ∧
      ((GammaLinkCircle.mk p cs hcs hL).IsLightlikePositiveGlue ↔
        (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsLightlikePositiveGlue) ∧
      ((GammaLinkCircle.mk p cs hcs hL).IsLightlikeNegativeGlue ↔
        (GammaLinkCircle.mk p cs₁ hcs₁ hL₁).IsLightlikeNegativeGlue) := by
  obtain ⟨h1, h2, h3, h4⟩ := GammaLinkCircle.IsLiftedDev.kfold_sign hθ hk hg₁ h h₁
  simp only [GammaLinkCircle.isSpacelikePositiveGlue_iff, GammaLinkCircle.isSpacelikeNegativeGlue_iff,
    GammaLinkCircle.isLightlikePositiveGlue_iff, GammaLinkCircle.isLightlikeNegativeGlue_iff]
  exact ⟨h2, h1, h4, h3⟩

/-- **`hasPositiveMass_iff_isPositive` is convention-free** (time-like): `𝔢(L)` has positive
mass iff `L` is positive in the paper's convention. -/
theorem GammaLinkCircle.DevData.hasPositiveMass_iff_isPositiveGlue {L : Type*}
    [TopologicalSpace L] {C : GammaLinkCircle L} (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    (hreg : ¬ C.IsRegular) (Δ : C.DevData) :
    Δ.suspStructure.HasPositiveMass ↔ C.IsPositiveGlue := by
  rw [GammaLinkCircle.isPositiveGlue_iff_isPositive_of_timelike hp]
  exact Δ.hasPositiveMass_iff_isPositive hp hreg

/-- **The type `spacelike true k` is the library's positive tachyon**, hence negative (not
positive) in the convention of record. -/
theorem GammaLinkCircle.HasType.spacelike_true_not_isPositiveGlue {L : Type*}
    [TopologicalSpace L] {C : GammaLinkCircle L} {k : ℤ} (h : C.HasType (.spacelike true k)) :
    ¬ C.IsPositiveGlue := by
  obtain ⟨θ, hθ, E, D, f, hl, hreg, hk, g, hfix, hh, hfg, hle⟩ := h
  have hp : C.pt ∈ HS.piece 2 .deSitter := hreg ▸ HS.mem_piece_region C.pt
  exact GammaLinkCircle.IsSpacelikePositive.not_isPositiveGlue
    ⟨hp, θ, hθ, E, D, f, k, g, hl, hk, hfix, hh, hfg,
      fun s hs => hle s ((hl.mem_iPlusL_iff s).1 hs)⟩

/-- **The type `spacelike false k`** (the library's negative tachyon) is positive in the
convention of record. -/
theorem GammaLinkCircle.HasType.spacelike_false_isPositiveGlue {L : Type*}
    [TopologicalSpace L] {C : GammaLinkCircle L} {k : ℤ} (h : C.HasType (.spacelike false k)) :
    C.IsPositiveGlue := by
  obtain ⟨θ, hθ, E, D, f, hl, hreg, hk, g, hfix, hh, hfg, hle⟩ := h
  have hp : C.pt ∈ HS.piece 2 .deSitter := hreg ▸ HS.mem_piece_region C.pt
  exact GammaLinkCircle.IsSpacelikeNegative.isPositiveGlue
    ⟨hp, θ, hθ, E, D, f, k, g, hl, hk, hfix, hh, hfg,
      fun s hs => hle s ((hl.mem_iPlusL_iff s).1 hs)⟩

end GX
