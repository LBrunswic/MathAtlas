import GX.Lorentz.StaticDomainCauchy
import GX.BBS.CauchyImageClosed

/-!
# Static domains `{|θ| < f(Y)}` of `ũAdS₃`, the sub-domain `V`, and the causality of a restriction

Target `T-bbs-ads-static-domains` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N23 § 2). Infrastructure for `T-bbs-ads-cauchy-embedding`; no ledger
label, nothing is marked. Imports the strict `GX.Lorentz.StaticDomainCauchy` and
`GX.BBS.CauchyImageClosed`; lean-causal (`Causal.Causality.restrict`,
`Causal.LocalCausality.toSubtype`, `Causal.Causality.IsCausal`) through them (DEC-33: a file of
`GX/Lorentz/`).

> With `adsStaticDomainOf f := {z | |θ_z| < f (adsStaticHomeo z).2}`, the same proof gives the
> slice θ = 0 Cauchy in it for every `f` the static lemma accepts. (N23 § 2, **[r]**)

> At `f₁ = min 1 (π/2 − d(·, pole))`: `f₁` is 1-Lipschitz; for `0 < c ≤ 1`, `{c ≤ f₁}` is the
> superlevel set of `AdSHemi.isComplete_superlevel_pole`, and for `c > 1` it is empty;
> `V := adsStaticDomainOf f₁` is `≤ adsStaticDomain`, and `mk (5/4) 0` lies in the difference.
> (N23 § 2, **[r]**)

> A causal `C` has causal restrictions, through `Subtype.ext`, for every space and every open `U`.
> `adsCoverCausality` is causal by the quoted bound applied both ways and
> `AdSHemi.adsSphDist_eq_zero_iff`. (N23 § 2, **[r]**)

## Main declarations

* **The domains**: `GX.adsStaticDomainOf f hf`, the open set `{z | |z.angle| < f (adsStaticHomeo z).2}`
  of `AdSCover d` for every continuous `f : AdSHemi d → ℝ` (every `d`), with
  `GX.mem_adsStaticDomainOf` and `GX.adsStaticHomeo_opensCongr_adsStaticDomainOf` (its image under
  `adsStaticHomeo` is `GX.staticDomain f f`).
* **The Cauchy statement**: `GX.adsCoverCausality_isCauchySurfaceOn_adsStaticDomainOf`: for `f`
  1-Lipschitz with `{c ≤ f}` complete for every `c > 0`, the slice `{z | z.angle = 0}` is a Cauchy
  surface (`Causal.Causality.IsCauchySurfaceOn`) of `adsStaticDomainOf f` for `adsCoverCausality`.
* **`adsStaticDomain` is an instance**: `GX.adsStaticDomainOf_pole` (`adsStaticDomainOf` at
  `π/2 − d(·, Y₀)` is `GX.adsStaticDomain`), and the strict
  `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain` re-derived from the general statement
  (`GX.adsCoverCausality_isCauchySurfaceOn_adsStaticDomain'`).
* **The sub-domain `V`**: `GX.adsCapPole y = min 1 (π/2 − d(y, Y₀))`, 1-Lipschitz
  (`GX.adsCapPole_lipschitzWith`), with complete superlevel sets (`GX.adsCapPole_isComplete_superlevel`);
  `GX.adsStaticSubdomain := adsStaticDomainOf adsCapPole`, a Cauchy domain of the slice
  (`GX.adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain`), `≤ adsStaticDomain`
  (`GX.adsStaticSubdomain_le`) and `≠` it (`GX.adsStaticSubdomain_ne`, witness
  `GX.mk_five_fourths_mem_sdiff`: `mk (5/4) 0`).
* **Causality of a restriction**: `GX.isCausal_restrict_toSubtype`: for every Causality `C` on a
  topological space and every open `U`, `C.IsCausal → ((C.restrict U).toSubtype).IsCausal`.
* **`ũAdS₃` is causal**: `GX.adsCoverCausality_isCausal`, hence every restriction
  (`GX.adsCoverCausality_restrict_isCausal`), the instances `adsStaticDomain` and
  `adsStaticSubdomain` included.

## Hypothesis checklist

| N23 § 2 | here |
|---|---|
| `f : AdSHemi 2 → ℝ` 1-Lipschitz | ⚠ weakened: `adsStaticDomainOf` is defined for every `d` and every continuous `f`; the Cauchy statement carries `LipschitzWith 1 f` at `d = 2` |
| `{c ≤ f}` complete, `c > 0` | ✓ carried as printed |
| `V ≤ adsStaticDomain`, `V ≠ adsStaticDomain` | ✓ both |
| `C` causal ⇒ restrictions causal | ✓ every topological space, every open `U` |

## Instances

Every hypothesis is inhabited: `f = π/2 − d(·, Y₀)` (`AdSHemi.lipschitzWith_pole`,
`AdSHemi.isComplete_superlevel_pole`) and `f = adsCapPole` (`adsCapPole_lipschitzWith`,
`adsCapPole_isComplete_superlevel`); the causal Causality `adsCoverCausality`.

## SCOPE (disclosed)

* The file proves the Cauchy property, lean-causal's `IsCauchySurfaceOn`, for `adsCoverCausality`
  only. It does not prove the Cauchy surface of record (`IsCauchySurfaceFor` of a restricted
  structure), which is `T-bbs-ads-cauchy-record`.
* The strict `adsParticleCausality_adsCover_isCausal` (`GX.BBS.CauchyImageClosed`) is not
  re-derived from `GX.adsCoverCausality_isCausal`; it stays as it is.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
`51cbb004` (`Causal.Local`, `Causal.Morphism`, `Causal.CausalIsoInvariance` through the strict
imports).
-/

open Set Real

namespace GX

open AdSCover AdSHemi

/-! ## 1. The domains `{|θ| < f(Y)}` -/

/-- **The static domain `{z | |θ_z| < f(Y_z)}` of `ũAdS`**, open for every continuous `f`. -/
def adsStaticDomainOf {d : ℕ} (f : AdSHemi d → ℝ) (hf : Continuous f) :
    TopologicalSpace.Opens (AdSCover d) :=
  ⟨{z | |z.angle| < f (adsStaticHomeo z).2},
    isOpen_lt (continuous_abs.comp AdSCover.continuous_angle)
      (hf.comp (continuous_snd.comp adsStaticHomeo.continuous))⟩

theorem mem_adsStaticDomainOf {d : ℕ} {f : AdSHemi d → ℝ} {hf : Continuous f} {z : AdSCover d} :
    z ∈ adsStaticDomainOf f hf ↔ |z.angle| < f (AdSHemi.of z.space) := Iff.rfl

/-- The image of `adsStaticDomainOf f` under `adsStaticHomeo` is the static domain `{|t| < f(x)}`. -/
theorem adsStaticHomeo_opensCongr_adsStaticDomainOf {d : ℕ} {f : AdSHemi d → ℝ}
    (hf : Continuous f) :
    adsStaticHomeo.opensCongr (adsStaticDomainOf f hf) = staticDomain f f hf hf := by
  ext p
  rw [SetLike.mem_coe, SetLike.mem_coe, ← adsStaticHomeo.apply_symm_apply p,
    Causal.mem_opensCongr, mem_staticDomain_self_iff, adsStaticHomeo.apply_symm_apply p]
  rfl

/-- **The slice `θ = 0` of `ũAdS₃` is a Cauchy surface of `{|θ| < f(Y)}`**, `f` 1-Lipschitz with
complete superlevel sets `{c ≤ f}`, `c > 0`. -/
theorem adsCoverCausality_isCauchySurfaceOn_adsStaticDomainOf {f : AdSHemi 2 → ℝ}
    (hf : LipschitzWith 1 f) (hcf : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ f x}) :
    adsCoverCausality.IsCauchySurfaceOn (adsStaticDomainOf f hf.continuous) {z | z.angle = 0} := by
  rw [isCausalIso_adsStaticHomeo.isCauchySurfaceOn_image_iff,
    adsStaticHomeo_opensCongr_adsStaticDomainOf]
  have hS : adsStaticHomeo '' {z : AdSCover 2 | z.angle = 0} = {p | p.1 = 0} := by
    ext p
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · intro hp
      exact ⟨adsStaticHomeo.symm p, hp, adsStaticHomeo.apply_symm_apply p⟩
  rw [hS]
  exact isCauchySurfaceOn_staticDomain_self hf hcf

/-! ## 2. `adsStaticDomain` is the instance at `π/2 − d(·, Y₀)` -/

/-- `d(Y₀, Y_z)` is the hemisphere distance from `Y_z` to the pole. -/
theorem adsSphDist_adsCentre_zero_eq_dist {d : ℕ} (z : AdSCover d) :
    adsSphDist (adsCentre 0) z = dist (AdSHemi.of z.space) (AdSHemi.of 0) := by
  rw [dist_comm, AdSHemi.dist_eq]
  rfl

/-- **`adsStaticDomain` is `adsStaticDomainOf (π/2 − d(·, Y₀))`.** -/
theorem adsStaticDomainOf_pole :
    adsStaticDomainOf (fun y : AdSHemi 2 => π / 2 - dist y (AdSHemi.of 0))
      AdSHemi.lipschitzWith_pole.continuous = adsStaticDomain := by
  ext z
  rw [SetLike.mem_coe, SetLike.mem_coe, mem_adsStaticDomainOf, mem_adsStaticDomain,
    adsSphDist_adsCentre_zero_eq_dist]
  constructor <;> intro h <;> linarith

/-- The strict `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain`, re-derived from the general
statement. -/
theorem adsCoverCausality_isCauchySurfaceOn_adsStaticDomain' :
    adsCoverCausality.IsCauchySurfaceOn adsStaticDomain {z | z.angle = 0} := by
  rw [← adsStaticDomainOf_pole]
  exact adsCoverCausality_isCauchySurfaceOn_adsStaticDomainOf AdSHemi.lipschitzWith_pole
    fun _ hc => AdSHemi.isComplete_superlevel_pole hc

/-! ## 3. The sub-domain `V` at `f₁ = min 1 (π/2 − d(·, Y₀))` -/

/-- `f₁ y = min 1 (π/2 − d(y, Y₀))`. -/
noncomputable def adsCapPole {d : ℕ} (y : AdSHemi d) : ℝ := min 1 (π / 2 - dist y (AdSHemi.of 0))

theorem adsCapPole_lipschitzWith {d : ℕ} : LipschitzWith 1 (adsCapPole (d := d)) :=
  AdSHemi.lipschitzWith_pole.const_min 1

theorem adsCapPole_isComplete_superlevel {d : ℕ} {c : ℝ} (hc : 0 < c) :
    _root_.IsComplete {y : AdSHemi d | c ≤ adsCapPole y} := by
  rcases le_or_gt c 1 with h1 | h1
  · have he : {y : AdSHemi d | c ≤ adsCapPole y} =
        {y : AdSHemi d | c ≤ π / 2 - dist y (AdSHemi.of 0)} := by
      ext y
      simp only [mem_setOf_eq, adsCapPole, le_min_iff]
      exact ⟨fun h => h.2, fun h => ⟨h1, h⟩⟩
    rw [he]
    exact AdSHemi.isComplete_superlevel_pole hc
  · have he : {y : AdSHemi d | c ≤ adsCapPole y} = ∅ := by
      ext y
      simp only [mem_setOf_eq, adsCapPole, le_min_iff, mem_empty_iff_false, iff_false, not_and]
      intro h
      linarith
    rw [he]
    exact isCompact_empty.isComplete

/-- **The sub-domain `V = {|θ| < min 1 (π/2 − d(Y, Y₀))}`.** -/
noncomputable def adsStaticSubdomain : TopologicalSpace.Opens (AdSCover 2) :=
  adsStaticDomainOf adsCapPole adsCapPole_lipschitzWith.continuous

/-- **The slice `θ = 0` is a Cauchy surface of `V`.** -/
theorem adsCoverCausality_isCauchySurfaceOn_adsStaticSubdomain :
    adsCoverCausality.IsCauchySurfaceOn adsStaticSubdomain {z | z.angle = 0} :=
  adsCoverCausality_isCauchySurfaceOn_adsStaticDomainOf adsCapPole_lipschitzWith
    fun _ hc => adsCapPole_isComplete_superlevel hc

/-- **`V ≤ adsStaticDomain`.** -/
theorem adsStaticSubdomain_le : adsStaticSubdomain ≤ adsStaticDomain := by
  rw [← adsStaticDomainOf_pole]
  intro z hz
  exact lt_of_lt_of_le (mem_adsStaticDomainOf.1 hz) (min_le_right _ _)

/-- `mk (5/4) 0 ∈ adsStaticDomain \ V`. -/
theorem mk_five_fourths_mem_sdiff :
    (AdSCover.mk (5 / 4) 0 : AdSCover 2) ∈ adsStaticDomain ∧
      (AdSCover.mk (5 / 4) 0 : AdSCover 2) ∉ adsStaticSubdomain := by
  have h0 : dist (AdSHemi.of (AdSCover.mk (5 / 4) 0 : AdSCover 2).space) (AdSHemi.of 0) = 0 := by
    rw [AdSCover.space_mk, dist_self]
  refine ⟨?_, ?_⟩
  · rw [← SetLike.mem_coe, ← adsStaticDomainOf_pole, SetLike.mem_coe, mem_adsStaticDomainOf,
      h0, AdSCover.angle_mk]
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    linarith [pi_gt_three]
  · intro h
    have h' := mem_adsStaticDomainOf.1 h
    rw [AdSCover.angle_mk, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)] at h'
    have : adsCapPole (AdSHemi.of (AdSCover.mk (5 / 4) 0 : AdSCover 2).space) ≤ 1 :=
      min_le_left _ _
    linarith

/-- **`V ≠ adsStaticDomain`.** -/
theorem adsStaticSubdomain_ne : adsStaticSubdomain ≠ adsStaticDomain := by
  intro h
  exact mk_five_fourths_mem_sdiff.2 (h ▸ mk_five_fourths_mem_sdiff.1)

/-! ## 4. Causality of a restriction; `ũAdS₃` is causal -/

/-- **Every restriction of a causal Causality is causal**: `(C.restrict U).toSubtype`, every
topological space, every open `U`. -/
theorem isCausal_restrict_toSubtype {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}
    (hC : C.IsCausal) (U : TopologicalSpace.Opens M) :
    ((C.restrict U).toSubtype).IsCausal := fun _ _ h₁ h₂ =>
  Subtype.ext (hC (C.le_mono le_top h₁) (C.le_mono le_top h₂))

/-- **`adsCoverCausality` is causal.** -/
theorem adsCoverCausality_isCausal : adsCoverCausality.IsCausal := by
  intro z w h1 h2
  have ha := adsSphDist_le_of_adsCoverCausality_le h1
  have hb := adsSphDist_le_of_adsCoverCausality_le h2
  rw [adsSphDist_comm] at hb
  have hn := adsSphDist_nonneg z w
  have hθ : z.angle = w.angle := by linarith
  have hd : adsSphDist z w = 0 := by linarith
  rw [AdSCover.ext_iff']
  refine ⟨hθ, ?_⟩
  have h0 : adsSphDist (AdSCover.mk 0 z.space : AdSCover 2) (AdSCover.mk 0 w.space) = 0 := hd
  exact (AdSHemi.adsSphDist_eq_zero_iff _ _).1 h0

/-- Every restriction of `adsCoverCausality` to an open set is causal. -/
theorem adsCoverCausality_restrict_isCausal (U : TopologicalSpace.Opens (AdSCover 2)) :
    ((adsCoverCausality.restrict U).toSubtype).IsCausal :=
  isCausal_restrict_toSubtype adsCoverCausality_isCausal U

end GX
