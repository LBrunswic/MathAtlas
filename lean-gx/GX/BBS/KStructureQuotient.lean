import GX.Singular.Quotient
import GX.BBS.AdSCoverCausality

/-!
# Quotients of singular `(G, X)`-chart structures by groups of isomorphisms acting freely on the regular part

Target `T-bbs-kstructure-quotient` (`roadmap/roadmap.toml`; research, no ledger label;
`papers/bbs/NOTES-3+1.md` N24 § 2; DEC-213 « definitional choices are free », DEC-214).
The paper defines no quotient of a singular AdS spacetime; it uses one (`colI_v1.tex`
l.1381–1383) and § 3.7's cut-and-paste needs one. The definition of record is gx's push-forward
atlas (`prop:GXquotient`, `GX.pushAtlas`) read on the regular part.

> In other words, the regular part of $\mathcal{B}$ is isometric
> to the quotient $E/\langle\gamma_{0}\rangle$. (`colI_v1.tex` l.1381–1383)

## Main declarations

* **The hypotheses** `GX.SingularChartStructure.IsQuotientAction A Γ`: every `γ • ·` is an
  `A`-isomorphism `A.IsIso A` (`isIso`), the first half of gx's `IsProperlyDiscontinuous`
  (`disc`: every `x` has `U ∈ 𝓝 x` with `γ U ∩ U ≠ ∅ ⇒ γ • x = x`), and **freeness on `A.singᶜ`
  only** (`free`), so fixed singular points (cone quotients) are allowed.
* **The quotient** `GX.SingularChartStructure.quotient A Γ h` on `Orbits Γ M`:
  `sing := orbitMk '' A.sing` (`quotient_sing`), `atlas := pushAtlas G A.atlas orbitMk A.singᶜ`
  (`quotient_atlas`). Γ-invariance of `A.sing` (`smul_mem_sing_iff`), the decks
  (`hasDecks_compl_sing`), the regular part `(orbitMk '' A.sing)ᶜ = orbitMk '' A.singᶜ`
  (`compl_image_sing`).
* **`orbitMk` is a local isomorphism**: every open partial homeomorphism `ψ` with `⇑ψ = orbitMk`
  is an `A.IsIso (A.quotient Γ h)` (`isIso_quotient_of_coe_eq`); one exists at every regular point
  (`exists_isIso_quotient`), and at every point when the action is free
  (`exists_isIso_quotient_of_free`); `orbitMk` preserves and reflects the singular set
  (`orbitMk_mem_quotient_sing_iff`).
* **Hausdorff** under gx's `IsProperlyDiscontinuous` (`IsQuotientAction.t2Space`).
* **κ-structures**: `SingularKStructure κ` is an abbreviation, so `quotient` applies verbatim.
* **Instance `ũAdS₃ / ⟨adsDeck 1⟩`** (`κ = −1`, `sing = ∅`): `Multiplicative ℤ` acting on
  `AdSCover d` by `n • z = adsDeck n z` (`GX.adsDeckMulAction`, `ContinuousConstSMul`),
  `GX.isQuotientAction_adsCoverStructure`, `GX.isProperlyDiscontinuous_adsDeck`,
  `GX.adsCoverQuotient`, its orbit space Hausdorff (`GX.t2Space_adsCoverOrbits`) and
  `orbitMk` a local isomorphism everywhere (`GX.exists_isIso_adsCoverQuotient`).
* **A non-free instance with a singular fixed point** (a cone quotient): the line `ℝ`, singular
  at `0`, with the single chart `id` on `ℝ ∖ 0` into `(ℤˣ, ℝ)`, quotiented by `x ↦ −x`
  (`GX.signLineStructure`, `GX.isQuotientAction_signLine`, `GX.signLineQuotient`, its singular
  set `{[0]}`: `GX.signLineQuotient_sing`, and `(−1) • 0 = 0` with `−1 ≠ 1`:
  `GX.signLine_fixes_zero`).

## Hypothesis checklist

| N24 § 2 / roadmap | here |
|---|---|
| `Γ` acts by `A`-isomorphisms | ✓ `isIso : ∀ γ, A.IsIso A (Homeomorph.smul γ).toOpenPartialHomeomorph`, with `[ContinuousConstSMul Γ M]` (needed for `γ • ·` to be a homeomorphism at all) |
| properly discontinuously, gx's sense | ✓ the first half of `IsProperlyDiscontinuous` for the structure; the whole for Hausdorffness |
| freely on `A.singᶜ` | ✓ `free`; nothing at singular points |
| `G`, `X` arbitrary | ✓ any group `G` acting on `X` with `ContinuousConstSMul` (the hypotheses of `SingularChartStructure`) |

## SCOPE (disclosed)

* Definitional choice (DEC-213): the paper prints no definition; the quotient here is the
  push-forward atlas of gx's `prop:GXquotient` read on the regular part. It is not shown maximal,
  nor unique; for a regular `A` with the maximal atlas and a free action its atlas is the one of
  `GX.gxQuotient`'s proof (same `pushAtlas`, `W = univ`).
* Not here (roadmap SCOPE): a `Causality` on the quotient, the identification of
  `ũAdS₃/⟨adsDeck 1⟩` with the quadric `X₋₁`, the BTZ instance `E/⟨γ₀⟩`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BBS.AdSCoverCausality`.
-/

noncomputable section

open Set Filter Topology

namespace GX

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M : Type*} [TopologicalSpace M]
  {Γ : Type*} [Group Γ] [MulAction Γ M] [ContinuousConstSMul Γ M]

variable (Γ) in
/-- **The hypotheses of the quotient**: `Γ` acts by isomorphisms of `A`, in the first half of
gx's `IsProperlyDiscontinuous`, and freely on the regular part (singular points may be fixed). -/
structure IsQuotientAction (A : SingularChartStructure G X M) : Prop where
  /-- every `γ • ·` is an isomorphism of `A` -/
  isIso : ∀ γ : Γ, A.IsIso A (Homeomorph.smul γ : M ≃ₜ M).toOpenPartialHomeomorph
  /-- the first half of gx's `IsProperlyDiscontinuous` -/
  disc : ∀ x : M, ∃ U ∈ 𝓝 x, ∀ γ : Γ, ((γ • ·) '' U ∩ U).Nonempty → γ • x = x
  /-- freeness on the regular part -/
  free : ∀ x ∉ A.sing, ∀ γ : Γ, γ • x = x → γ = 1

variable {A : SingularChartStructure G X M}

/-- The singular set is `Γ`-invariant. -/
theorem IsQuotientAction.smul_mem_sing_iff (h : A.IsQuotientAction Γ) (γ : Γ) (x : M) :
    γ • x ∈ A.sing ↔ x ∈ A.sing :=
  (h.isIso γ).1 x (by simp)

/-- `orbitMk` is a local homeomorphism on the regular part. -/
theorem IsQuotientAction.isLocalHomeomorphOn (h : A.IsQuotientAction Γ) :
    IsLocalHomeomorphOn (orbitMk Γ : M → Orbits Γ M) A.singᶜ :=
  isLocalHomeomorphOn_orbitMk h.disc fun x hx γ hγ => h.free x hx γ hγ

/-- The translations are deck transformations of `orbitMk` on the regular part. -/
theorem IsQuotientAction.hasDecks_compl_sing (h : A.IsQuotientAction Γ) :
    HasDecks G A.atlas (orbitMk Γ : M → Orbits Γ M) A.singᶜ := by
  intro x hx x' _ hxx'
  obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq hxx'
  exact ⟨fun p => γ • p, (continuous_const_smul γ).continuousAt, rfl,
    Eventually.of_forall fun y => orbitMk_smul γ y,
    fun e he e' he' hxe hxe' => (h.isIso γ).2 x (by simp) hx e he hxe e' he' hxe'⟩

/-- The regular part of the quotient is the image of the regular part. -/
theorem IsQuotientAction.compl_image_sing (h : A.IsQuotientAction Γ) :
    (orbitMk Γ '' A.sing)ᶜ = orbitMk Γ '' A.singᶜ := by
  ext q
  induction q using Quotient.inductionOn with | h x => ?_
  constructor
  · intro hq
    exact ⟨x, fun hx => hq ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨y, hy, hyx⟩ ⟨z, hz, hzx⟩
    obtain ⟨γ, hγ⟩ := exists_smul_eq_of_orbitMk_eq (hzx.trans hyx.symm)
    exact hy (hγ ▸ (h.smul_mem_sing_iff γ z).2 hz)

theorem compl_sing_subset_support (A : SingularChartStructure G X M) :
    A.singᶜ ⊆ support A.atlas := by
  rw [A.support_eq]

variable (A Γ) in
/-- **The quotient structure** on `Γ\M`: singular set the image of `A.sing`, atlas gx's
push-forward atlas of `A.atlas` along `orbitMk` read on the regular part. -/
def quotient (h : A.IsQuotientAction Γ) : SingularChartStructure G X (Orbits Γ M) where
  sing := orbitMk Γ '' A.sing
  atlas := pushAtlas G A.atlas (orbitMk Γ) A.singᶜ
  compatible := fun _ he _ he' => symm_trans_mem_gxGroupoid fun _ hz =>
    pushAtlas_eventually h.isLocalHomeomorphOn A.compl_sing_subset_support he he' hz.1 hz.2
  support_eq := by
    rw [support_pushAtlas A.isOpen_compl_sing h.isLocalHomeomorphOn A.compl_sing_subset_support
      h.hasDecks_compl_sing, h.compl_image_sing]

@[simp] theorem quotient_sing (h : A.IsQuotientAction Γ) :
    (A.quotient Γ h).sing = orbitMk Γ '' A.sing := rfl

@[simp] theorem quotient_atlas (h : A.IsQuotientAction Γ) :
    (A.quotient Γ h).atlas = pushAtlas G A.atlas (orbitMk Γ) A.singᶜ := rfl

/-- `orbitMk` preserves and reflects the singular set. -/
theorem orbitMk_mem_quotient_sing_iff (h : A.IsQuotientAction Γ) (x : M) :
    orbitMk Γ x ∈ (A.quotient Γ h).sing ↔ x ∈ A.sing := by
  refine ⟨fun ⟨z, hz, hzx⟩ => ?_, fun hx => ⟨x, hx, rfl⟩⟩
  obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq hzx
  exact (h.smul_mem_sing_iff γ z).2 hz

/-- **`orbitMk` is a local isomorphism**: every open partial homeomorphism of `M` into `Γ\M`
which is `orbitMk` is an isomorphism of `A` with the quotient structure. -/
theorem isIso_quotient_of_coe_eq (h : A.IsQuotientAction Γ)
    (ψ : OpenPartialHomeomorph M (Orbits Γ M)) (hψ : (ψ : M → Orbits Γ M) = orbitMk Γ) :
    A.IsIso (A.quotient Γ h) ψ := by
  refine ⟨fun x _ => ?_, fun x _ hx e he hxe φ hφ hxφ => ?_⟩
  · rw [hψ]; exact orbitMk_mem_quotient_sing_iff h x
  · rw [hψ] at hxφ ⊢
    exact hφ.2 x hx hxφ e he hxe

/-- At every regular point, `orbitMk` is a local isomorphism. -/
theorem exists_isIso_quotient (h : A.IsQuotientAction Γ) {x : M} (hx : x ∉ A.sing) :
    ∃ ψ : OpenPartialHomeomorph M (Orbits Γ M), x ∈ ψ.source ∧
      (ψ : M → Orbits Γ M) = orbitMk Γ ∧ A.IsIso (A.quotient Γ h) ψ := by
  obtain ⟨ψ, hxψ, hψ⟩ := h.isLocalHomeomorphOn x hx
  exact ⟨ψ, hxψ, hψ.symm, isIso_quotient_of_coe_eq h ψ hψ.symm⟩

/-- When the action is free, `orbitMk` is a local isomorphism at every point, singular ones
included. -/
theorem exists_isIso_quotient_of_free (h : A.IsQuotientAction Γ)
    (hfree : ∀ (γ : Γ) (x : M), γ • x = x → γ = 1) (x : M) :
    ∃ ψ : OpenPartialHomeomorph M (Orbits Γ M), x ∈ ψ.source ∧
      (ψ : M → Orbits Γ M) = orbitMk Γ ∧ A.IsIso (A.quotient Γ h) ψ := by
  obtain ⟨ψ, hxψ, hψ⟩ := isLocalHomeomorphOn_orbitMk (W := univ) h.disc
    (fun x _ γ hγ => hfree γ x hγ) x (mem_univ x)
  exact ⟨ψ, hxψ, hψ.symm, isIso_quotient_of_coe_eq h ψ hψ.symm⟩

/-- **The quotient is Hausdorff** when the action is properly discontinuous in gx's sense. -/
theorem IsQuotientAction.t2Space (_h : A.IsQuotientAction Γ)
    (hpd : IsProperlyDiscontinuous Γ M) : T2Space (Orbits Γ M) :=
  hpd.t2Space

end SingularChartStructure

/-! ## The instance `ũAdS₃ / ⟨adsDeck 1⟩` -/

section AdS

open AdSCover Real

variable {d : ℕ}

/-- **`ℤ` acting on `ũAdS` by deck transformations**: `n • z = adsDeck n z`. -/
instance adsDeckMulAction : MulAction (Multiplicative ℤ) (AdSCover d) where
  smul n z := adsDeck n.toAdd z
  one_smul z := by
    change adsDeck (Multiplicative.toAdd 1) z = z
    rw [ext_iff']; simp
  mul_smul a b z := by
    change adsDeck (Multiplicative.toAdd (a * b)) z = adsDeck a.toAdd (adsDeck b.toAdd z)
    rw [ext_iff']; simp only [toAdd_mul, angle_adsDeck, space_adsDeck, Int.cast_add]
    exact ⟨by ring, trivial⟩

theorem adsDeck_smul_def (n : Multiplicative ℤ) (z : AdSCover d) :
    n • z = adsDeck n.toAdd z := rfl

instance adsDeckContinuousConstSMul : ContinuousConstSMul (Multiplicative ℤ) (AdSCover d) :=
  ⟨fun n => (adsDeck (d := d) n.toAdd).continuous⟩

/-- Proper discontinuity of the deck action, first half: `U = {|θ − θ_x| < π}`. -/
theorem adsDeck_disc (x : AdSCover d) : ∃ U ∈ 𝓝 x, ∀ γ : Multiplicative ℤ,
    ((γ • ·) '' U ∩ U).Nonempty → γ • x = x := by
  refine ⟨{z | |z.angle - x.angle| < π}, ?_, fun γ hγ => ?_⟩
  · refine (isOpen_lt (by fun_prop) continuous_const).mem_nhds ?_
    simp [pi_pos]
  obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
  simp only [mem_setOf_eq, adsDeck_smul_def, angle_adsDeck] at hz hγz
  rw [abs_lt] at hz hγz
  have h1 : ((γ.toAdd : ℤ) : ℝ) < 1 := by nlinarith [pi_pos]
  have h2 : (-1 : ℝ) < ((γ.toAdd : ℤ) : ℝ) := by nlinarith [pi_pos]
  have h0 : γ.toAdd = 0 := by
    have h1' : γ.toAdd < 1 := by exact_mod_cast h1
    have h2' : -1 < γ.toAdd := by exact_mod_cast h2
    omega
  rw [toAdd_eq_zero] at h0
  rw [h0, one_smul]

/-- The deck action is free. -/
theorem adsDeck_free (γ : Multiplicative ℤ) (x : AdSCover d) (h : γ • x = x) : γ = 1 := by
  rw [adsDeck_smul_def, ext_iff', angle_adsDeck] at h
  have h0 : ((γ.toAdd : ℤ) : ℝ) = 0 := by
    have := h.1
    have hπ : 2 * π ≠ 0 := by positivity
    have : 2 * π * ((γ.toAdd : ℤ) : ℝ) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left hπ
  exact toAdd_eq_zero.1 (by exact_mod_cast h0)

/-- **The deck action is properly discontinuous**, in gx's sense (both halves). -/
theorem isProperlyDiscontinuous_adsDeck :
    IsProperlyDiscontinuous (Multiplicative ℤ) (AdSCover d) := by
  refine ⟨adsDeck_disc, fun x y hxy => ?_⟩
  have hne : adsCover x ≠ adsCover y := by
    intro h
    obtain ⟨hs, n, hn⟩ := adsCover_eq_iff.1 h
    refine hxy (Multiplicative.ofAdd n) ?_
    rw [adsDeck_smul_def, ext_iff', angle_adsDeck, space_adsDeck]
    exact ⟨by simpa using hn.symm, hs⟩
  obtain ⟨U', V', hU', hV', hUV⟩ := t2_separation_nhds hne
  refine ⟨adsCover ⁻¹' U', continuous_adsCover.continuousAt.preimage_mem_nhds hU',
    adsCover ⁻¹' V', continuous_adsCover.continuousAt.preimage_mem_nhds hV', fun γ => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hzV
  have h1 : adsCover (γ • z) ∈ U' := by
    rw [adsDeck_smul_def, adsCover_adsDeck]; exact hz
  exact Set.disjoint_left.1 hUV h1 hzV

/-- **`ũAdS / ℤ` is Hausdorff.** -/
theorem t2Space_adsCoverOrbits : T2Space (Orbits (Multiplicative ℤ) (AdSCover d)) :=
  isProperlyDiscontinuous_adsDeck.t2Space

/-- **The hypotheses of the quotient hold for `ũAdS₃` and `⟨adsDeck 1⟩`.** -/
theorem isQuotientAction_adsCoverStructure :
    adsCoverStructure.IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun γ => ⟨fun x _ => by simp, fun x _ _ e he hx e' he' hx' => ?_⟩,
    adsDeck_disc, fun x _ γ hγ => adsDeck_free γ x hγ⟩
  exact (isGXMorphism_adsDeck (d := 2) γ.toAdd).exists_smul_eq_of_mem_maximalAtlas he he' hx hx'

/-- **`ũAdS₃ / ⟨adsDeck 1⟩`** as a singular κ-structure at `κ = −1`. -/
def adsCoverQuotient : SingularKStructure (-1) (Orbits (Multiplicative ℤ) (AdSCover 2)) :=
  adsCoverStructure.quotient (Multiplicative ℤ) isQuotientAction_adsCoverStructure

@[simp] theorem adsCoverQuotient_sing : adsCoverQuotient.sing = ∅ := by
  simp [adsCoverQuotient]

/-- `orbitMk` is a local isomorphism `ũAdS₃ → ũAdS₃ / ⟨adsDeck 1⟩` at every point. -/
theorem exists_isIso_adsCoverQuotient (x : AdSCover 2) :
    ∃ ψ : OpenPartialHomeomorph (AdSCover 2) (Orbits (Multiplicative ℤ) (AdSCover 2)),
      x ∈ ψ.source ∧ (ψ : AdSCover 2 → _) = orbitMk (Multiplicative ℤ) ∧
      adsCoverStructure.IsIso adsCoverQuotient ψ :=
  SingularChartStructure.exists_isIso_quotient_of_free isQuotientAction_adsCoverStructure
    adsDeck_free x

end AdS

/-! ## A cone quotient: `ℝ` singular at `0`, by `x ↦ −x` -/

section SignLine

/-- The identity chart of `ℝ ∖ 0`. -/
def signLineChart : OpenPartialHomeomorph ℝ ℝ :=
  (OpenPartialHomeomorph.refl ℝ).restrOpen {0}ᶜ isOpen_compl_singleton

theorem signLineChart_apply (x : ℝ) : signLineChart x = x := rfl

theorem signLineChart_source : signLineChart.source = {0}ᶜ := by
  simp [signLineChart]

/-- **`ℝ`, singular at `0`**, with the single chart `id` on `ℝ ∖ 0`, a `(ℤˣ, ℝ)`-structure. -/
def signLineStructure : SingularChartStructure ℤˣ ℝ ℝ where
  sing := {0}
  atlas := {signLineChart}
  compatible := by
    rintro _ rfl _ rfl
    exact symm_trans_mem_gxGroupoid fun _ _ =>
      ⟨1, Eventually.of_forall fun z => (one_smul _ _).symm⟩
  support_eq := by
    ext x
    rw [mem_support]
    simp [signLineChart_source]

theorem signLine_smul_eq_zero_iff (γ : ℤˣ) (x : ℝ) : γ • x = 0 ↔ x = 0 := by
  rcases Int.units_eq_one_or γ with rfl | rfl <;> simp [Units.smul_def]

/-- **The hypotheses of the quotient hold for `±1` acting on `ℝ`**, which fixes the singular
point `0`. -/
theorem isQuotientAction_signLine : signLineStructure.IsQuotientAction ℤˣ := by
  refine ⟨fun γ => ⟨fun x _ => ?_, fun x _ _ e he hxe e' he' _ => ?_⟩, fun x => ?_,
    fun x hx γ hγ => ?_⟩
  · exact signLine_smul_eq_zero_iff γ x
  · rw [mem_singleton_iff.1 he, mem_singleton_iff.1 he']
    exact ⟨γ, Eventually.of_forall fun y => rfl⟩
  · by_cases hx : x = 0
    · exact ⟨univ, univ_mem, fun γ _ => by rw [hx, smul_zero]⟩
    refine ⟨{y | 0 < y * x}, (isOpen_lt continuous_const
      (continuous_id.mul continuous_const)).mem_nhds (mul_self_pos.2 hx), fun γ hγ => ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
    rcases Int.units_eq_one_or γ with rfl | rfl
    · exact one_smul _ _
    · simp only [mem_setOf_eq, Units.smul_def, Units.val_neg, Units.val_one, neg_smul,
        one_smul] at hz hγz
      nlinarith
  · rcases Int.units_eq_one_or γ with rfl | rfl
    · rfl
    · simp only [Units.smul_def, Units.val_neg, Units.val_one, neg_smul, one_smul] at hγ
      exact absurd (by linarith : x = 0) hx

/-- **The cone quotient** `ℝ / ±1`, singular at the class of `0`. -/
def signLineQuotient : SingularChartStructure ℤˣ ℝ (Orbits ℤˣ ℝ) :=
  signLineStructure.quotient ℤˣ isQuotientAction_signLine

theorem signLineQuotient_sing : signLineQuotient.sing = {orbitMk ℤˣ (0 : ℝ)} := by
  simp [signLineQuotient, signLineStructure]

/-- The action is not free: `−1` fixes the singular point `0`. -/
theorem signLine_fixes_zero : (-1 : ℤˣ) • (0 : ℝ) = 0 ∧ (-1 : ℤˣ) ≠ 1 :=
  ⟨smul_zero _, by decide⟩

end SignLine

end GX
