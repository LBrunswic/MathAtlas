import GX.BTZ.EGeZeroTube
import GX.BTZ.EGeZeroExtensionCausality
import GX.BTZ.HolonomyPrinted
import GX.BTZ.AbsMaxPrinted

/-!
# btz § 4.2: the cusps of a globally hyperbolic flat manifold can be filled by BTZ lines

Target `T-btz-surj-cusp-fill` (`roadmap/roadmap.toml`), step 5 of `campaign/T-btz-headline-repr/PLAN.md`, § 2. `papers/btz/legacy/labeled/BTZ_1.tex`.
**0 `sorry`**, standard axioms. No row is marked: this is one step of `btzprop:surjective` (l.1250); the whole is `GX/BTZ/Headline.lean`.

> The quotient by `ρ(c)` of the domain covered by these horocycles is a spear neighborhood in `J⁺(Δ)/ρ(c) ≃ 𝔼₀`. Finally, the line `ℝ₊* × c ⊂ M` admits a
> spear neighborhood and is thus locally modeled on `𝔼₀`. We can conclude following the same arguments as before to show the `t` coordinate is a Cauchy
> time function and that `M` is globally hyperbolic. (l.1244–1246)

Let `B` be a globally hyperbolic flat manifold and, for each `j` of a countable set `ι`, let `{0 < r < R_j, τ − r/2 > a_j}`, the regular part of a tube of `𝔼₀`,
be embedded in `B` by a morphism `φ_j`, the images being disjoint (`CuspFamily`).

* `exists_fill`: there is an `𝔼₀`-manifold `M ⊇ B`, globally hyperbolic, `reg(M) = B`, in which the full tubes `{r < R_j, τ − r/2 > a_j}` are embedded, the
  `j`-th extending `φ_j`, with `M` the union of `B` and of them (`Filling`); `j ↦` the axis of the `j`-th tube is a bijection from `ι` onto the singular lines.
* `Filling.globallyHyperbolic`, `Filling.exists_lineEquiv`, …: the same for every filling, so for one that is built in another way.
* `exists_top`: **nothing has to be asked at the top of the tubes.** The plan had a hypothesis « a sequence of the shaft `r = ε` with `τ → ∞` has no limit in
  `B` »; it is a theorem when `B` is flat and globally hyperbolic.
* `exit`: how a causal curve leaves a tube; `Filling.le_incl_iff`, `tube_le_iff`: the order of `M` on `B` and inside the tubes.
* `isAEMorphism_of_quotient`, `flatStr`, `isSpacetime_flatStr`: the data in the form a quotient `Γ∖Ω` of an open set of `𝕄` gives them.
* `Filling.exists_isLoopAround`: the circles of the `j`-th tube are loops around the `j`-th line, for the markings of l.1124.

**The proofs.** Gluing: `GX.EGeZeroGluing.exists_glued`, used once, with the disjoint union of the tubes (`exists_sigmaStructure`). Causal:
`GX.EGeZeroExtensionCausality.btzcor_GH_causal`. Compact diamonds, for `p ≤ q`: `J(p, q)` is in `B` if `p ∈ B`, and is a diamond of `𝔼₀` if
`p` and `q` are on a line; what is new is `p` on a line and `q ∈ B`. Take `ε` with `q` not in `{r ≤ ε}`. By
`exit` a curve from `p` to `q` leaves `{r ≤ ε}` by the shaft, at points that are before `q`, so of time `≤ T` by `exists_top`; they are a compact set `C₁`, and
`J(p, q)` is `{x : p ≤ x, τ ≤ T, r ≤ ε, x ≤ C₁} ∪ (J⁺(C₁) ∩ J⁻(q))`, two compact sets.
The top: let `x` be in the tube, `δ ≤ r(x) ≤ R' < R`, `φ(x) ≤ q`, `τ(x)` large. The null line `s ↦ x − s∂_τ` is, for `τ − s` not small, in the compact diamond
`J(φ(z₀), q)`, `r(z₀) = δ/2`. It is covered by `n` causally convex open sets `U_i`, so a piece of length `≥ 1` with `τ ≥ τ(x) − n` is in one `U_i`. In a flat chart
there the image of `∂_τ` is bounded by the diameter of `U_i`; `r` is affine, of gradient this vector, so it varies by less than `R − R'` between the piece and a
fixed point `y_i` a little after `U_i`, and `τ − r/2` does not decrease: `y_i` is in the tube, at a time `≥ τ(x) − n` (`exists_ahead`). But `τ(y_i)` is one number.

## Hypothesis checklist

| plan, or paper | here |
|---|---|
| `B` flat, globally hyperbolic | ✓ `IsSpacetime C`, `C.GloballyHyperbolic` (causal, compact diamonds: DEC-358), `Reg B = univ`; not asked connected |
| finitely many tubes | ⚠ weakened: a countable family |
| disjoint tubes, embedded | ✓ `φ_j` an injective a.e. morphism; that its image is open is a theorem. Nothing is asked of the closures: two tubes may touch, or accumulate |
| closed at the top | ⚠ weakened: not a hypothesis (`exists_top`) |
| the tubes of step 4, `{0 < r < r₀, τ − r/2 > κ²/2r₀}` | ✓ `bluntTube a R`, `R = r₀`, `a = κ²/2r₀`, `r` and `τ` being those of `𝔼₀`: the null vector is scaled so that the holonomy is `±2π` |
| `M` an `𝔼₀`-manifold (l.261) | ✓ `BTZType.IsEManifold M {0}`, Hausdorff, second countable |
| « exactly s » lines (l.291) | ✓ `ι ≃ GX.HolonomyPrinted.SingLine M`, the `j`-th line being the axis of the `j`-th tube |

## SCOPE (disclosed)

* That a given `B` has such tubes is `GX/BTZ/CuspTube.lean`. That `M` is Cauchy-compact, when the rest of `B` allows it, is
  `GX.CuspFillCauchy.exists_fill_cauchyCompact`.
* `B` is flat. With massive particles in `B` the gluing holds (`exists_filling` asks only that `B` has no BTZ point); `exists_top` is not proved then.
* The lines of `M` are the open half-lines `τ > a_j`: `M` need not be BTZ-maximal, and a filling of `reg(𝔼₀)` is not `𝔼₀` but `𝔼₀` without a closed half-line (`fillingE0`).
* `B`, `ι` and `M` are in `Type`.
* Fillings are not compared: that two fillings of one family are isomorphic is not proved.
* Instances: `exists_instance_one`, `B = reg(𝔼₀)`, connected, one cusp; `exists_instance_two`, two cusps, `B` not connected. An instance with a compact Cauchy
  surface, six cusps, is `GX.LevelFour.exists_level_four_filling`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real

namespace CuspFill

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold
open EGeZeroSpears (Mod0 co mem_reg_iff0 mem_sing_iff0)
open EGeZeroExtensions (EGeZeroMfd)
open E0 (rad fcoord unlift lift Adm NullCone Polar seg)
open Causal.Flat (minkB minkQ linOf IsFutureCausal)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

attribute [local instance] btzE0Structure causalStr

/-! ## 1. The tubes of `𝔼₀` -/

section Model

/-- **The tube `{r < R, τ − r/2 > a}` of `𝔼₀`** around the half-line `τ > a` of its BTZ line. -/
def tube (a R : ℝ) : Opens Mod0 := ⟨{x | a < fcoord (co x) ∧ rad (co x) < R},
  (isOpen_lt continuous_const (E0.continuous_fcoord.comp co.continuous)).inter (isOpen_lt (E0.continuous_rad.comp co.continuous) continuous_const)⟩

/-- **Its regular part `{0 < r < R, τ − r/2 > a}`.** -/
def bluntTube (a R : ℝ) : Opens Mod0 := ⟨{x | a < fcoord (co x) ∧ 0 < rad (co x) ∧ rad (co x) < R},
  (isOpen_lt continuous_const (E0.continuous_fcoord.comp co.continuous)).inter
    ((isOpen_lt continuous_const (E0.continuous_rad.comp co.continuous)).inter (isOpen_lt (E0.continuous_rad.comp co.continuous) continuous_const))⟩

theorem bluntTube_le (a R : ℝ) : bluntTube a R ≤ tube a R := fun _ h => ⟨h.1, h.2.2⟩

/-- The coordinate `r` on the half-space `{r > 0}` of `𝕄` that covers `reg(𝔼₀)`. -/
noncomputable def rr (P : 𝐗) : ℝ := (nullToMink.symm P).2.1

/-- **The covering `{r > 0} → reg(𝔼₀)`**, the inverse of the printed developing map `𝒟₀`. -/
noncomputable def wrap (P : 𝐗) : Mod0 := co.symm (unlift (nullToMink.symm P))

theorem continuous_rr : Continuous rr :=
  (continuous_fst.comp continuous_snd).comp nullToMinkHomeomorph.symm.continuous

theorem co_wrap (P : 𝐗) : co (wrap P) = unlift (nullToMink.symm P) := co.apply_symm_apply _

theorem rad_wrap {P : 𝐗} (h : 0 ≤ rr P) : rad (co (wrap P)) = rr P := by rw [co_wrap]; exact E0.rad_unlift h

theorem continuousAt_wrap {P : 𝐗} (h : 0 < rr P) : ContinuousAt wrap P :=
  co.symm.continuous.continuousAt.comp
    ((E0.continuousAt_unlift (R := nullToMink.symm P) h.ne').comp nullToMinkHomeomorph.symm.continuous.continuousAt)

/-- Each point off the axis is reached. -/
theorem wrap_dev {x : E0} {θ : ℝ} (h : Polar x θ) : wrap (nullToMink (lift x θ)) = co.symm x := by
  rw [wrap, LinearEquiv.symm_apply_apply, E0.unlift_lift h]

/-- **`wrap` is a local isometry on `{r > 0}`**: read in a chart of `𝔼₀` it is an element of `Isom₀(𝕄)`. -/
theorem wrap_chart {P : 𝐗} (h : 0 < rr P) {c : OpenPartialHomeomorph Mod0 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 Mod0) (hPc : wrap P ∈ c.source) :
    ∃ g : 𝐆, ∀ᶠ Q in 𝓝 P, c (wrap Q) = g • Q := by
  let p : 𝐗 → ℝ × ℝ × ℝ := fun Q => ((unlift (nullToMink.symm Q)).1, rr Q, -((nullToMink.symm Q).2.2 / rr Q))
  have hn : Continuous (fun Q : 𝐗 => nullToMink.symm Q) := nullToMinkHomeomorph.symm.continuous
  have hp : ContinuousAt p P := by
    refine ContinuousAt.prodMk ?_ (ContinuousAt.prodMk continuous_rr.continuousAt ?_)
    · exact continuous_fst.continuousAt.comp ((E0.continuousAt_unlift (R := nullToMink.symm P) h.ne').comp hn.continuousAt)
    · exact (((continuous_snd.comp continuous_snd).comp hn).continuousAt.div continuous_rr.continuousAt h.ne').neg
  have h1 : ∀ Q, 0 < rr Q → wrap Q = orbitMk (GammaA (2 * π)) (btzPaperCyl (p Q)) := fun Q hQ => by
    have h2 : rad (unlift (nullToMink.symm Q)) = rr Q := E0.rad_unlift hQ.le
    have := E0.toPaper_symm_eq_orbitMk (w := unlift (nullToMink.symm Q)) (E0.rad_pos.1 (h2 ▸ hQ)) (E0.polar_unlift hQ.le)
    rw [h2] at this
    exact this
  have h3 : ∀ Q, 0 < rr Q → btzPaperDev (p Q) = Q := fun Q hQ => by
    have h2 : rad (unlift (nullToMink.symm Q)) = rr Q := E0.rad_unlift hQ.le
    have h4 := E0.lift_unlift (R := nullToMink.symm Q) (Or.inl hQ)
    rw [lift, h2] at h4
    rw [btzPaperDev_eq_nullToMink]
    exact (congrArg nullToMink h4).trans (nullToMink.apply_symm_apply Q)
  obtain ⟨g, hg⟩ := btz_chart_eq_smul_btzPaperDev (α := 2 * π) isBTZStructure_btzE0 hc (p := p P) h (by rw [← h1 P h]; exact hPc)
  refine ⟨g, ?_⟩
  filter_upwards [hp.eventually hg, (isOpen_lt continuous_const continuous_rr).mem_nhds h] with Q hQ hQr
  exact (congrArg c (h1 Q hQr)).trans (hQ.trans (congrArg (g • ·) (h3 Q hQr)))

end Model

/-! ## 2. Local isometries from open sets of `𝕄` -/

section Loc

variable {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B]

/-- `F : 𝕄 → B` is a local isometry at `P`. -/
def LocIso (F : 𝐗 → B) (P : 𝐗) : Prop :=
  ContinuousAt F P ∧ ∃ c ∈ aeAtlas 𝐆 𝐗 B, F P ∈ c.source ∧ ∃ g : 𝐆, ∀ᶠ Q in 𝓝 P, c (F Q) = g • Q

/-- In any chart. -/
theorem LocIso.chart {F : 𝐗 → B} {P : 𝐗} (h : LocIso F P) {c : OpenPartialHomeomorph B 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 B) (hP : F P ∈ c.source) :
    ∃ g : 𝐆, ∀ᶠ Q in 𝓝 P, c (F Q) = g • Q := by
  obtain ⟨h0, c', hc', hP', g, hg⟩ := h
  obtain ⟨k, hk⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 B).1.1.eventually_smul_eq hc' hc hP' hP
  exact ⟨k * g, by filter_upwards [hg, h0.eventually hk] with Q h1 h2; rw [h2, h1, mul_smul]⟩

/-- **Two local isometries that agree near one point of a preconnected set agree on it.** -/
theorem LocIso.eqOn [T2Space B] {F F' : 𝐗 → B} {S : Set 𝐗} (hS : IsPreconnected S) (hF : ∀ P ∈ S, LocIso F P) (hF' : ∀ P ∈ S, LocIso F' P)
    {P₀ : 𝐗} (h0 : P₀ ∈ S) (h : F =ᶠ[𝓝 P₀] F') : EqOn F F' S := by
  -- where they agree near the point
  let A : Set 𝐗 := {P | F =ᶠ[𝓝 P] F'}
  have hAo : IsOpen A := isOpen_setOf_eventually_nhds
  have hcl : S ∩ closure A ⊆ A := by
    rintro P ⟨hPS, hP⟩
    have h1 : F P = F' P := by
      by_contra hne
      obtain ⟨U, V, hU, hV, hUP, hVP, hUV⟩ := t2_separation hne
      obtain ⟨Q, ⟨hQ1, hQ2⟩, hQ⟩ := mem_closure_iff_nhds.1 hP _ (inter_mem ((hF P hPS).1.preimage_mem_nhds (hU.mem_nhds hUP))
        ((hF' P hPS).1.preimage_mem_nhds (hV.mem_nhds hVP)))
      have h2 : F Q = F' Q := hQ.self_of_nhds
      exact hUV.le_bot ⟨hQ1, h2 ▸ hQ2⟩
    obtain ⟨c, hc, hPc, g, hg⟩ := (hF P hPS).2
    obtain ⟨g', hg'⟩ := (hF' P hPS).chart hc (h1 ▸ hPc)
    have h31 : ∀ᶠ Q in 𝓝 P, F Q ∈ c.source := (hF P hPS).1.preimage_mem_nhds (c.open_source.mem_nhds hPc)
    have h32 : ∀ᶠ Q in 𝓝 P, F' Q ∈ c.source := (hF' P hPS).1.preimage_mem_nhds (c.open_source.mem_nhds (h1 ▸ hPc))
    have h3 := (hg.and hg').and (h31.and h32)
    obtain ⟨N, hN, hNo, hPN⟩ := mem_nhds_iff.1 h3
    obtain ⟨Q, hQN, hQA⟩ := mem_closure_iff_nhds.1 hP _ (hNo.mem_nhds hPN)
    have hgg : ∀ z : 𝐗, g • z = g' • z := by
      refine IsRigidAction.smul_eq_of_eqOn (hNo.inter hAo) ⟨Q, hQN, hQA⟩ fun z hz => ?_
      have h4 := hN hz.1
      have h5 : F z = F' z := (show F =ᶠ[𝓝 z] F' from hz.2).self_of_nhds
      show g • z = g' • z
      rw [← h4.1.1, h5, h4.1.2]
    show ∀ᶠ z in 𝓝 P, F z = F' z
    filter_upwards [hNo.mem_nhds hPN] with z hz
    have h4 := hN hz
    exact c.injOn h4.2.1 h4.2.2 (by rw [h4.1.1, h4.1.2, hgg])
  intro P hP
  have : S ⊆ A := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hS A (closure A)ᶜ hAo isClosed_closure.isOpen_compl (fun Q hQ => by
      by_cases hQ' : Q ∈ closure A
      · exact Or.inl (hcl ⟨hQ, hQ'⟩)
      · exact Or.inr hQ') (eq_empty_of_forall_notMem fun Q hQ => hQ.2.2 (subset_closure hQ.2.1)) with h1 | h1
    · exact h1
    · exact absurd (subset_closure (show P₀ ∈ A from h)) (h1 h0)
  exact (show F =ᶠ[𝓝 P] F' from this hP).self_of_nhds

/-- **Local isometries into `𝕄`**: on a preconnected set, one element of `Isom₀(𝕄)`. -/
theorem LocIso.exists_chart_eq {F : 𝐗 → B} {S : Set 𝐗} (hS : IsPreconnected S) (hne : S.Nonempty) (hF : ∀ P ∈ S, LocIso F P)
    {c : OpenPartialHomeomorph B 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 B) (hSc : ∀ P ∈ S, F P ∈ c.source) : ∃ g : 𝐆, ∀ P ∈ S, ∀ᶠ Q in 𝓝 P, c (F Q) = g • Q := by
  obtain ⟨P₀, h0⟩ := hne
  obtain ⟨g₀, hg₀⟩ := (hF P₀ h0).chart hc (hSc P₀ h0)
  let A : Set 𝐗 := {P | ∀ᶠ Q in 𝓝 P, c (F Q) = g₀ • Q}
  have hAo : IsOpen A := isOpen_setOf_eventually_nhds
  have hcl : S ∩ closure A ⊆ A := by
    rintro P ⟨hPS, hP⟩
    obtain ⟨g, hg⟩ := (hF P hPS).chart hc (hSc P hPS)
    obtain ⟨N, hN, hNo, hPN⟩ := mem_nhds_iff.1 hg
    obtain ⟨Q, hQN, hQA⟩ := mem_closure_iff_nhds.1 hP _ (hNo.mem_nhds hPN)
    have hgg : ∀ z : 𝐗, g • z = g₀ • z := IsRigidAction.smul_eq_of_eqOn (hNo.inter hAo) ⟨Q, hQN, hQA⟩ fun z hz => by
      show g • z = g₀ • z
      rw [← show c (F z) = g • z from hN hz.1]
      exact (show ∀ᶠ Q in 𝓝 z, c (F Q) = g₀ • Q from hz.2).self_of_nhds
    show ∀ᶠ z in 𝓝 P, c (F z) = g₀ • z
    filter_upwards [hg] with z hz
    rw [hz, hgg]
  refine ⟨g₀, fun P hP => ?_⟩
  rcases isPreconnected_iff_subset_of_disjoint.1 hS A (closure A)ᶜ hAo isClosed_closure.isOpen_compl (fun Q hQ => by
      by_cases hQ' : Q ∈ closure A
      · exact Or.inl (hcl ⟨hQ, hQ'⟩)
      · exact Or.inr hQ') (eq_empty_of_forall_notMem fun Q hQ => hQ.2.2 (subset_closure hQ.2.1)) with h1 | h1
  · exact h1 hP
  · exact absurd (subset_closure (show P₀ ∈ A from hg₀)) (h1 h0)

/-- The inverse of a chart, moved by an isometry, is a local isometry. -/
theorem locIso_symm {c : OpenPartialHomeomorph B 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 B) (g : 𝐆) {P : 𝐗} (hP : g • P ∈ c.target) :
    LocIso (fun Q => c.symm (g • Q)) P := by
  have h1 : ContinuousAt (fun Q : 𝐗 => g • Q) P := (continuous_const_smul g).continuousAt
  refine ⟨ContinuousAt.comp (g := c.symm) (c.continuousAt_symm hP) h1, c, hc, c.map_target hP, g, ?_⟩
  filter_upwards [h1.preimage_mem_nhds (c.open_target.mem_nhds hP)] with Q hQ
  exact c.right_inv hQ

/-- An a.e. morphism of a blunt tube in a flat `B`, read on `{r > 0}`. -/
theorem locIso_wrap {W : Opens Mod0} {φ : W → B} (hφ : IsAEMorphism 𝐆 𝐗 φ) (ho : IsOpenEmbedding φ) {F : 𝐗 → B}
    (hF : ∀ P, ∀ h : wrap P ∈ W, F P = φ ⟨wrap P, h⟩) {P : 𝐗} (hP : 0 < rr P) (hW : wrap P ∈ W) : LocIso F P := by
  have hw := continuousAt_wrap hP
  have hW' : ∀ᶠ Q in 𝓝 P, wrap Q ∈ W := hw.preimage_mem_nhds (W.isOpen.mem_nhds hW)
  have hreg : (⟨wrap P, hW⟩ : W) ∈ Reg 𝐆 𝐗 W := by
    rw [reg_opensSingular]
    refine mem_reg_iff0.2 fun h => ?_
    have h1 : rad (co (wrap P)) = 0 := by rw [rad, h, norm_zero]
    rw [rad_wrap hP.le] at h1
    exact hP.ne' h1
  obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := exists_charts hφ ho hreg
  obtain ⟨d, hd, hPd⟩ := mem_support.1 (show wrap P ∈ Reg 𝐆 𝐗 Mod0 by rw [reg_opensSingular] at hreg; exact hreg)
  obtain ⟨k, hk⟩ := wrap_chart hP hd hPd
  obtain ⟨e, he, e', he', h3, h4, l, hl⟩ := exists_charts (isAEMorphism_opensSingular_val W) W.isOpen.isOpenEmbedding_subtypeVal hreg
  obtain ⟨m, hm⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 W).1.1.eventually_smul_eq he hc h3 h1
  obtain ⟨n, hn⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Mod0).1.1.eventually_smul_eq hd he' hPd h4
  -- everything pulled back near `P`
  have key : ∀ {p : W → Prop}, (∀ᶠ y in 𝓝 (⟨wrap P, hW⟩ : W), p y) → ∀ᶠ Q in 𝓝 P, ∀ h : wrap Q ∈ W, p ⟨wrap Q, h⟩ := fun {p} hp => by
    rw [nhds_subtype_eq_comap, eventually_comap] at hp
    filter_upwards [hw.eventually hp] with Q hQ h using hQ _ rfl
  have hFe : ∀ᶠ Q in 𝓝 P, ∀ h : wrap Q ∈ W, F Q = φ ⟨wrap Q, h⟩ := Eventually.of_forall hF
  refine ⟨?_, c', hc', by rw [hF P hW]; exact h2, g * m * l⁻¹ * n * k, ?_⟩
  · rw [ContinuousAt, hF P hW, tendsto_nhds]
    intro S hS hPS
    filter_upwards [hW', key (ho.continuous.continuousAt.preimage_mem_nhds (hS.mem_nhds hPS))] with Q h5 h6
    show F Q ∈ S
    rw [hF Q h5]; exact h6 h5
  · filter_upwards [hW', key hg, key hm, key hl, hw.eventually hn, hk] with Q h5 h6 h7 h8 h9 h10
    rw [hF Q h5, h6 h5, h7 h5]
    have h11 := h8 h5
    rw [show e' ((⟨wrap Q, h5⟩ : W) : Mod0) = n • d (wrap Q) from h9, h10] at h11
    have h12 : e ⟨wrap Q, h5⟩ = l⁻¹ • n • k • Q := by rw [h11, inv_smul_smul]
    rw [h12]; simp only [mul_smul]

end Loc

/-! ## 3. The top of a tube is closed -/

section Top

/-- The null translation `τ ↦ τ + σ` of `𝔼₀`. -/
noncomputable def up (σ : ℝ) (z : Mod0) : Mod0 := co.symm ((co z).1 + σ, (co z).2)

@[simp] theorem co_up (σ : ℝ) (z : Mod0) : co (up σ z) = ((co z).1 + σ, (co z).2) := co.apply_symm_apply _

theorem rad_up (σ : ℝ) (z : Mod0) : rad (co (up σ z)) = rad (co z) := by rw [co_up]; rfl

/-- The null vector of the translation. -/
noncomputable def nu : 𝐗 := nullToMink (2, 0, 0)

theorem lift_add (x : E0) (σ θ : ℝ) : nullToMink (lift ((x.1 + σ, x.2) : E0) θ) = nullToMink (lift x θ) + σ • nu := by
  rw [nu, ← map_smul, ← map_add]
  congr 1
  simp only [lift, btzPaperNull, rad]
  ext <;> simp; ring

theorem minkB_nu (v : 𝐗) : minkB v nu = -rr v := by
  simp only [minkB, nu, rr, nullToMink_symm_apply, nullToMink_apply]
  simp [PiLp.inner_apply, Fin.sum_univ_two]
  ring

theorem rr_sub (v w : 𝐗) : rr (v - w) = rr v - rr w := by simp only [rr, map_sub]; rfl

theorem abs_minkB_le (x y : 𝐗) : |minkB x y| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h1 : |x.1 * y.1| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul (by simpa using norm_fst_le x) (by simpa using norm_fst_le y) (abs_nonneg _) (norm_nonneg _)
  have h2 : |inner ℝ x.2 y.2| ≤ ‖x‖ * ‖y‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul (norm_snd_le x) (norm_snd_le y) (norm_nonneg _) (norm_nonneg _))
  unfold minkB
  exact (abs_add_le _ _).trans (by rw [abs_neg]; linarith)

variable {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B]

/-- **A tube goes ahead.** Around each regular point `x` of `B` there are a neighbourhood `V` and a point `y` such that, if a piece of length `1` of a null
line of the tube is in `V`, at a distance `r ≤ R' < R`, then `y` is in the tube, at a time after that of this piece. In a chart at `x` the null vector of
the line is small, so `r` does not reach `R` between the line and `y`. -/
theorem exists_ahead [T2Space B] {a R R' : ℝ} {φ : bluntTube a R → B} (hφ : IsAEMorphism 𝐆 𝐗 φ) (ho : IsOpenEmbedding φ) (hR' : R' < R) {x : B}
    (hx : x ∈ Reg 𝐆 𝐗 B) : ∃ V ∈ 𝓝 x, ∃ y : B, ∀ z : Mod0, rad (co z) ≤ R' → (∀ σ ∈ Icc (0 : ℝ) 1, ∃ h : up σ z ∈ bluntTube a R, φ ⟨up σ z, h⟩ ∈ V) →
      ∃ e : bluntTube a R, φ e = y ∧ (co z).1 ≤ (co (e : Mod0)).1 := by
  classical
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hx
  obtain ⟨ρ₀, hρ₀, hball₀⟩ := Metric.isOpen_iff.1 c.open_target _ (c.map_source hxc)
  set ρ := min ρ₀ 1 with hρ
  have hρ0 : 0 < ρ := lt_min hρ₀ one_pos
  have hball : Metric.ball (c x) ρ ⊆ c.target := (Metric.ball_subset_ball (min_le_left _ _)).trans hball₀
  have hρ1 : ρ ≤ 1 := min_le_right _ _
  set δ := min (ρ / 8) ((R - R') / 8) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
  have hδ1 : δ ≤ ρ / 8 := min_le_left _ _
  have hδ2 : δ ≤ (R - R') / 8 := min_le_right _ _
  set y₀ : 𝐗 := c x + (ρ / 2, 0) with hy₀
  have hnv : ‖((ρ / 2, 0) : 𝐗)‖ = ρ / 2 := by
    rw [Prod.norm_def]; simp [abs_of_pos hρ0]; linarith
  have hyb : y₀ ∈ Metric.ball (c x) ρ := by
    rw [mem_ball_iff_norm, hy₀, add_sub_cancel_left, hnv]; linarith
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) δ, inter_mem (c.open_source.mem_nhds hxc) ((c.continuousAt hxc).preimage_mem_nhds
    (Metric.ball_mem_nhds _ hδ0)), c.symm y₀, fun z hz hV => ?_⟩
  -- `φ` read on `𝕄`
  let F : 𝐗 → B := fun P => if h : wrap P ∈ bluntTube a R then φ ⟨wrap P, h⟩ else x
  have hF : ∀ P, ∀ h : wrap P ∈ bluntTube a R, F P = φ ⟨wrap P, h⟩ := fun P h => dif_pos h
  set P₀ : 𝐗 := nullToMink (lift (co z) (Complex.arg (co z).2)) with hP₀
  have hPσ : ∀ σ : ℝ, wrap (P₀ + σ • nu) = up σ z := fun σ => by
    rw [hP₀, ← lift_add]
    exact wrap_dev (E0.polar_arg ((co z).1 + σ, (co z).2))
  have hrσ : ∀ σ : ℝ, rr (P₀ + σ • nu) = rad (co z) := fun σ => by
    rw [hP₀, ← lift_add, rr, LinearEquiv.symm_apply_apply]; rfl
  obtain ⟨hz0, hz1⟩ := hV 0 (by simp)
  have hrz : 0 < rad (co z) := by have := hz0.2.1; rwa [rad_up] at this
  have hS1 : ∀ P ∈ segment ℝ P₀ (P₀ + nu), ∃ σ ∈ Icc (0 : ℝ) 1, P = P₀ + σ • nu := fun P hP => by
    rw [segment_eq_image'] at hP
    obtain ⟨σ, hσ, rfl⟩ := hP
    exact ⟨σ, hσ, by simp⟩
  have hL1 : ∀ P ∈ segment ℝ P₀ (P₀ + nu), LocIso F P := fun P hP => by
    obtain ⟨σ, hσ, rfl⟩ := hS1 P hP
    exact locIso_wrap hφ ho hF (by rw [hrσ]; exact hrz) (by rw [hPσ]; exact (hV σ hσ).1)
  have hFσ : ∀ σ ∈ Icc (0 : ℝ) 1, F (P₀ + σ • nu) ∈ c.source ∩ c ⁻¹' Metric.ball (c x) δ := fun σ hσ => by
    obtain ⟨h1, h2⟩ := hV σ hσ
    rw [hF _ (by rw [hPσ]; exact h1)]
    have : (⟨wrap (P₀ + σ • nu), by rw [hPσ]; exact h1⟩ : bluntTube a R) = ⟨up σ z, h1⟩ := Subtype.ext (hPσ σ)
    rw [this]; exact h2
  obtain ⟨g, hg⟩ := LocIso.exists_chart_eq (convex_segment P₀ (P₀ + nu)).isPreconnected ⟨P₀, left_mem_segment ℝ _ _⟩ hL1 hc fun P hP => by
    obtain ⟨σ, hσ, rfl⟩ := hS1 P hP
    exact (hFσ σ hσ).1
  have hg0 : g • P₀ ∈ Metric.ball (c x) δ := by
    have h1 := (hFσ 0 (by simp)).2
    rw [zero_smul, add_zero] at h1
    rw [← (hg P₀ (left_mem_segment ℝ _ _)).self_of_nhds]; exact h1
  have hg1 : g • (P₀ + nu) ∈ Metric.ball (c x) δ := by
    have h1 := (hFσ 1 (by simp)).2
    rw [one_smul] at h1
    rw [← (hg _ (right_mem_segment ℝ _ _)).self_of_nhds]; exact h1
  -- the null vector is small in the chart
  have hw : ‖linOf g nu‖ < 2 * δ := by
    have h1 : linOf g nu = g • (P₀ + nu) - g • P₀ := by rw [Causal.Flat.smul_sub_smul, add_sub_cancel_left]
    rw [h1, ← dist_eq_norm]
    have h2 := dist_triangle_right (g • (P₀ + nu)) (g • P₀) (c x)
    rw [Metric.mem_ball] at hg0 hg1; linarith
  -- the segment from the line to `y₀`
  set v : 𝐗 := y₀ - g • P₀ with hv
  have hvn : ‖v‖ ≤ ρ / 2 + δ := by
    have h1 : v = (ρ / 2, 0) + (c x - g • P₀) := by rw [hv, hy₀]; abel
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [hnv, ← dist_eq_norm, dist_comm]
    rw [Metric.mem_ball] at hg0; linarith
  have hvc : IsFutureCausal v := by
    rw [Causal.Flat.isFutureCausal_iff_norm_le]
    have h1 : ‖c x - g • P₀‖ < δ := by rw [← dist_eq_norm, dist_comm]; exact hg0
    have h2 : v = (ρ / 2, 0) + (c x - g • P₀) := by rw [hv, hy₀]; abel
    have h3 := norm_fst_le (c x - g • P₀)
    have h4 := norm_snd_le (c x - g • P₀)
    rw [Real.norm_eq_abs] at h3
    have h5 := neg_abs_le (c x - g • P₀).1
    rw [h2, Prod.snd_add, Prod.fst_add]
    simp only [zero_add]
    linarith
  set Q : 𝐗 := g⁻¹ • y₀ with hQ
  have hgQ : g • Q = y₀ := by rw [hQ, smul_inv_smul]
  have hQv : linOf g (Q - P₀) = v := by rw [← Causal.Flat.smul_sub_smul, hgQ]
  have hQc : IsFutureCausal (Q - P₀) := (Causal.Flat.lorentz.isFutureCausal_apply_iff (Causal.Flat.linOf_mem g)).1 (hQv ▸ hvc)
  have hN : NullCone (nullToMink.symm Q - nullToMink.symm P₀) := by
    rw [E0.nullCone_iff_isFutureCausal, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; exact hQc
  have hrP : rr P₀ = rad (co z) := by simpa using hrσ 0
  have hadm : Adm (nullToMink.symm P₀) := Or.inl (show 0 < rr P₀ by rw [hrP]; exact hrz)
  have hrQ : rr Q - rr P₀ < R - R' := by
    have h1 : rr Q - rr P₀ = -minkB v (linOf g nu) := by
      rw [← hQv, Causal.Flat.minkB_linOf, minkB_nu, neg_neg, rr_sub]
    have h2 := (neg_le_abs _).trans (abs_minkB_le v (linOf g nu))
    have h3 : 2 * ‖v‖ * ‖linOf g nu‖ ≤ 2 * (ρ / 2 + δ) * (2 * δ) :=
      mul_le_mul (by linarith) hw.le (norm_nonneg _) (by linarith)
    rw [h1]; nlinarith
  have hzW : a < fcoord (co z) := by have := hz0.1; rwa [show up 0 z = z from co.injective (by simp)] at this
  have hwP : wrap P₀ = z := by
    have := hPσ 0
    rwa [zero_smul, add_zero, show up 0 z = z from co.injective (by simp)] at this
  have hseg : ∀ s ∈ Icc (0 : ℝ) 1, 0 < rr (P₀ + s • (Q - P₀)) ∧ wrap (P₀ + s • (Q - P₀)) ∈ bluntTube a R ∧
      (co z).1 ≤ (co (wrap (P₀ + s • (Q - P₀)))).1 := fun s hs => by
    have h1 : nullToMink.symm (P₀ + s • (Q - P₀)) = seg (nullToMink.symm P₀) (nullToMink.symm Q) s := by
      rw [map_add, map_smul, map_sub]; rfl
    have h2 := E0.le_unlift_seg hadm hN le_rfl hs.1
    rw [E0.seg_zero, ← h1, ← co_wrap, ← co_wrap, hwP] at h2
    obtain ⟨-, -, h3, h4, h5, -⟩ := E0.calculus_le (E0.le_top_iff.2 h2)
    have h6 : rr (P₀ + s • (Q - P₀)) = rr P₀ + s * (rr Q - rr P₀) := by rw [rr, h1, E0.seg_snd_fst]; rfl
    have h7 : 0 ≤ rr Q - rr P₀ := hN.2.1
    have h8 : 0 < rr (P₀ + s • (Q - P₀)) := by rw [h6]; linarith [mul_nonneg hs.1 h7]
    refine ⟨h8, ⟨hzW.trans_le h5, hrz.trans_le h4, ?_⟩, h3⟩
    rw [rad_wrap h8.le, h6, hrP]
    nlinarith [hs.1, hs.2]
  have hS2 : ∀ P ∈ segment ℝ P₀ Q, ∃ s ∈ Icc (0 : ℝ) 1, P = P₀ + s • (Q - P₀) := fun P hP => by
    rw [segment_eq_image'] at hP
    obtain ⟨s, hs, rfl⟩ := hP
    exact ⟨s, hs, rfl⟩
  have hF' : ∀ P ∈ segment ℝ P₀ Q, LocIso (fun Q => c.symm (g • Q)) P := fun P hP => by
    obtain ⟨s, hs, rfl⟩ := hS2 P hP
    refine locIso_symm hc g (hball ?_)
    have h1 : g • (P₀ + s • (Q - P₀)) = g • P₀ + s • (y₀ - g • P₀) := by
      rw [← sub_eq_iff_eq_add', Causal.Flat.smul_sub_smul, add_sub_cancel_left, map_smul, hQv]
    rw [h1]
    exact (convex_ball (c x) ρ).segment_subset (Metric.ball_subset_ball (by linarith) hg0) hyb (by
      rw [segment_eq_image']; exact ⟨s, hs, rfl⟩)
  have hfin := LocIso.eqOn (convex_segment P₀ Q).isPreconnected (fun P hP => by
      obtain ⟨s, hs, rfl⟩ := hS2 P hP
      exact locIso_wrap hφ ho hF (hseg s hs).1 (hseg s hs).2.1) hF' (left_mem_segment ℝ _ _) (by
      have h1 : ∀ᶠ P in 𝓝 P₀, F P ∈ c.source := (hL1 P₀ (left_mem_segment ℝ _ _)).1.preimage_mem_nhds (c.open_source.mem_nhds (by
        have := (hFσ 0 (by simp)).1
        rwa [zero_smul, add_zero] at this))
      filter_upwards [h1, hg P₀ (left_mem_segment ℝ _ _)] with P h2 h3
      rw [← h3, c.left_inv h2]) (right_mem_segment ℝ P₀ Q)
  have h1 := hseg 1 (by simp)
  rw [one_smul, add_sub_cancel] at h1
  refine ⟨⟨wrap Q, h1.2.1⟩, ?_, h1.2.2⟩
  rw [← hF Q h1.2.1, hfin]
  exact congrArg c.symm hgQ

/-- `≤` in an open set of `𝔼₀` that is causally convex. -/
theorem model_le_iff {W : Opens Mod0} (hW : ∀ x ∈ W, ∀ z ∈ W, ∀ y, E0.Le (co x) (co y) → E0.Le (co y) (co z) → y ∈ W) {x z : Mod0} (hx : x ∈ W)
    (hz : z ∈ W) : (modelCausality none).le W x z ↔ E0.Le (co x) (co z) := by
  have h0 : ∀ {x y : Mod0}, (modelCausality none).le ⊤ x y ↔ E0.Le (co x) (co y) := fun {x y} =>
    (isCausalIso_modelIso none).le_top_iff.trans E0.le_top_iff
  refine ⟨fun h => h0.1 ((modelCausality none).le_mono le_top h), fun h => ?_⟩
  obtain ⟨γ, hγ, h1, h2⟩ := (causallyArcConnected_model none ⊤ le_rfl _ _).1.1 (h0.2 h)
  refine (causallyArcConnected_model none W le_top _ _).1.2 ⟨γ, Causal.CurveOn.restrict hγ le_rfl le_rfl le_top fun t ht => ?_, h1, h2⟩
  exact hW x hx z hz _ (h0.1 (by rw [← h1]; exact hγ.le_of_le le_rfl ht.1 ht.2)) (h0.1 (by rw [← h2]; exact hγ.le_of_le ht.1 ht.2 le_rfl))

theorem calc_le {x y : E0} (h : E0.Le x y) : x.1 ≤ y.1 ∧ rad x ≤ rad y ∧ fcoord x ≤ fcoord y := by
  obtain ⟨-, -, h1, h2, h3, -⟩ := E0.calculus_le (E0.le_top_iff.2 h)
  exact ⟨h1, h2, h3⟩

theorem tube_convex (a R : ℝ) : ∀ x ∈ tube a R, ∀ z ∈ tube a R, ∀ y, E0.Le (co x) (co y) → E0.Le (co y) (co z) → y ∈ tube a R :=
  fun _ hx _ hz _ h1 h2 => ⟨hx.1.trans_le (calc_le h1).2.2, (calc_le h2).2.1.trans_lt hz.2⟩

theorem bluntTube_convex (a R : ℝ) :
    ∀ x ∈ bluntTube a R, ∀ z ∈ bluntTube a R, ∀ y, E0.Le (co x) (co y) → E0.Le (co y) (co z) → y ∈ bluntTube a R :=
  fun _ hx _ hz _ h1 h2 => ⟨hx.1.trans_le (calc_le h1).2.2, hx.2.1.trans_le (calc_le h1).2.1, (calc_le h2).2.1.trans_lt hz.2.2⟩

theorem le_up (σ : ℝ) (hσ : 0 ≤ σ) (z : Mod0) : E0.Le (co z) (co (up σ z)) := by
  rw [co_up]
  exact E0.le_top_iff.1 (E0Spear.le_vertical_top (τ := (co z).1) (z := (co z).2) (by linarith))

theorem up_up (σ σ' : ℝ) (z : Mod0) : up σ (up σ' z) = up (σ' + σ) z := co.injective (by simp only [co_up]; rw [add_assoc])

/-- After some time every point of the tube at a distance `r ∈ [δ, R']` is after a given one at the distance `δ/2`. -/
theorem le_far {t₀ δ R' : ℝ} (hδ : 0 < δ) {x : E0} (h1 : δ ≤ rad x) (h2 : rad x ≤ R') (h3 : t₀ + R' * (1 + π ^ 2) ≤ x.1) :
    E0.Le ((t₀, ((δ / 2 : ℝ) : ℂ)) : E0) x := by
  have hr0 : rad ((t₀, ((δ / 2 : ℝ) : ℂ)) : E0) = δ / 2 := by
    show ‖((δ / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine E0.le_iff_closed.2 ⟨0, Complex.arg x.2, ?_, E0.polar_arg x, ?_⟩
  · show ((δ / 2 : ℝ) : ℂ) = _
    rw [hr0]; simp
  · rw [hr0]
    show t₀ ≤ x.1 ∧ δ / 2 ≤ rad x ∧ δ / 2 * rad x * (Complex.arg x.2 - 0) ^ 2 ≤ (rad x - δ / 2) * (2 * (x.1 - t₀) - (rad x - δ / 2))
    have h4 : (Complex.arg x.2) ^ 2 ≤ π ^ 2 := by
      rw [sq_le_sq, abs_of_pos Real.pi_pos]; exact Complex.abs_arg_le_pi _
    have h5 : 0 ≤ π ^ 2 := by positivity
    have hR' : 0 < R' := hδ.trans_le (h1.trans h2)
    have h6 : 0 ≤ R' * (1 + π ^ 2) := by positivity
    refine ⟨by linarith, by linarith, ?_⟩
    rw [sub_zero]
    have h7 : rad x * (Complex.arg x.2) ^ 2 ≤ R' * π ^ 2 := mul_le_mul h2 h4 (sq_nonneg _) hR'.le
    have h8 : R' * π ^ 2 ≤ 2 * (x.1 - t₀) - (rad x - δ / 2) := by nlinarith
    calc δ / 2 * rad x * (Complex.arg x.2) ^ 2 = δ / 2 * (rad x * (Complex.arg x.2) ^ 2) := by ring
      _ ≤ δ / 2 * (R' * π ^ 2) := by gcongr
      _ ≤ (rad x - δ / 2) * (2 * (x.1 - t₀) - (rad x - δ / 2)) := mul_le_mul (by linarith) h8 (by positivity) (by linarith)

/-- **The top of a tube is closed**: in a globally hyperbolic flat `B` the points of a tube at a distance `r ∈ [δ, R']`, `0 < δ`, `R' < R`, that are
before a given point `q` have a bounded time. So they have no limit in `B` when `τ → ∞`. The null lines of the tube before `q` would be, for a long time, in
a compact diamond; a finite number of the neighbourhoods of `exists_ahead` cover it. -/
theorem exists_top {C : Causal.Causality B} (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) {a R : ℝ}
    {φ : bluntTube a R → B} (hφ : IsAEMorphism 𝐆 𝐗 φ) (ho : IsOpenEmbedding φ) {δ R' : ℝ} (hδ : 0 < δ) (hR' : R' < R) (q : B) :
    ∃ T : ℝ, ∀ x : bluntTube a R, δ ≤ rad (co (x : Mod0)) → rad (co (x : Mod0)) ≤ R' → C.le ⊤ (φ x) q → (co (x : Mod0)).1 ≤ T := by
  classical
  haveI := hC.t2
  have hS := singularFlatAxioms hC
  by_cases hne : δ ≤ R'
  swap
  · exact ⟨0, fun x h1 h2 => absurd (h1.trans h2) hne⟩
  have hle : ∀ x y : bluntTube a R, E0.Le (co (x : Mod0)) (co (y : Mod0)) → C.le ⊤ (φ x) (φ y) := fun x y h =>
    C.le_mono le_top ((EGeZeroTube.le_chart_iff hC hφ ho x y).2 ((model_le_iff (bluntTube_convex a R) x.2 y.2).2 h))
  -- the low point
  set t₀ := a + δ / 4 + 1 with ht₀
  have hr0 : rad ((t₀, ((δ / 2 : ℝ) : ℂ)) : E0) = δ / 2 := by
    show ‖((δ / 2 : ℝ) : ℂ)‖ = _
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  let z₀ : bluntTube a R := ⟨co.symm (t₀, ((δ / 2 : ℝ) : ℂ)), by
    show a < fcoord (co (co.symm _)) ∧ 0 < rad (co (co.symm _)) ∧ rad (co (co.symm _)) < R
    rw [co.apply_symm_apply, fcoord, hr0]
    refine ⟨?_, by linarith, by linarith⟩
    show a < t₀ - δ / 2 / 2
    linarith⟩
  have hz₀ : co (z₀ : Mod0) = (t₀, ((δ / 2 : ℝ) : ℂ)) := co.apply_symm_apply _
  have hK := hG.2 (φ z₀) q
  -- the cover
  have hsc := hG.stronglyCausal hS.tarentin
  have hcov : ∀ x : B, ∃ U ∈ 𝓝 x, C.CausallyConvexIn U ⊤ ∧ ∃ y : B, ∀ z : Mod0, rad (co z) ≤ R' →
      (∀ σ ∈ Icc (0 : ℝ) 1, ∃ h : up σ z ∈ bluntTube a R, φ ⟨up σ z, h⟩ ∈ U) → ∃ e : bluntTube a R, φ e = y ∧ (co z).1 ≤ (co (e : Mod0)).1 := fun x => by
    obtain ⟨V, hV, y, hy⟩ := exists_ahead hφ ho hR' (x := x) (hreg ▸ mem_univ x)
    obtain ⟨U, hU, hUV, hUc⟩ := hsc x V hV
    exact ⟨U, hU, hUc, y, fun z hz h => hy z hz fun σ hσ => (h σ hσ).imp fun _ h' => hUV h'⟩
  choose U hU hUc y hy using hcov
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover U fun x _ => hU x
  let m : B → ℝ := fun b => if h : ∃ e : bluntTube a R, φ e = b then (co (h.choose : Mod0)).1 else 0
  have hm : ∀ e : bluntTube a R, m (φ e) = (co (e : Mod0)).1 := fun e => by
    have h : ∃ e' : bluntTube a R, φ e' = φ e := ⟨e, rfl⟩
    rw [show m (φ e) = _ from dif_pos h, ho.injective h.choose_spec]
  obtain ⟨T₁, hT₁⟩ := (t.finite_toSet.image fun i => m (y i)).bddAbove
  set T₂ := max T₁ (t₀ + R' * (1 + π ^ 2)) with hT₂
  refine ⟨T₂ + (t.card + 1), fun x h1 h2 hxq => ?_⟩
  by_contra hxT
  have hxT := not_le.1 hxT
  have hR'0 : 0 < R' := hδ.trans_le hne
  have hp2 : 0 ≤ R' * π ^ 2 := by positivity
  -- the null line down from `x`
  have hW : ∀ s : ℝ, 0 ≤ s → s ≤ t.card → up (-s) (x : Mod0) ∈ bluntTube a R := fun s hs hs' => by
    show a < fcoord (co (up (-s) (x : Mod0))) ∧ 0 < rad (co (up (-s) (x : Mod0))) ∧ rad (co (up (-s) (x : Mod0))) < R
    refine ⟨?_, by rw [rad_up]; linarith, by rw [rad_up]; linarith⟩
    rw [fcoord, rad_up, co_up]
    have := le_max_right T₁ (t₀ + R' * (1 + π ^ 2))
    show a < (co (x : Mod0)).1 + -s - rad (co (x : Mod0)) / 2
    nlinarith
  have hWK : ∀ s : ℝ, ∀ h0 : 0 ≤ s, ∀ h1 : s ≤ t.card, φ ⟨up (-s) (x : Mod0), hW s h0 h1⟩ ∈ C.diamond ⊤ (φ z₀) q := fun s h0 h3 => by
    refine Causal.Causality.mem_diamond.2 ⟨hle _ _ ?_, C.le_trans (hle _ _ ?_) hxq⟩
    · show E0.Le (co (z₀ : Mod0)) (co (up (-s) (x : Mod0)))
      rw [hz₀]
      refine le_far (R' := R') hδ (by rwa [rad_up]) (by rwa [rad_up]) ?_
      rw [co_up]
      have := le_max_right T₁ (t₀ + R' * (1 + π ^ 2))
      show _ ≤ (co (x : Mod0)).1 + -s
      linarith
    · have := le_up s h0 (up (-s) (x : Mod0))
      rwa [up_up, neg_add_cancel, show up 0 (x : Mod0) = x from co.injective (by simp)] at this
  have hi : ∀ k : ℕ, ∀ h : (k : ℝ) ≤ t.card, ∃ i ∈ t, φ ⟨up (-k) (x : Mod0), hW k k.cast_nonneg h⟩ ∈ U i := fun k h => by
    simpa using ht (hWK k k.cast_nonneg h)
  let i : ℕ → B := fun k => if h : (k : ℝ) ≤ t.card then (hi k h).choose else q
  have hi1 : ∀ k : ℕ, ∀ h : (k : ℝ) ≤ t.card, i k ∈ t ∧ φ ⟨up (-k) (x : Mod0), hW k k.cast_nonneg h⟩ ∈ U (i k) := fun k h => by
    rw [show i k = _ from dif_pos h]; exact (hi k h).choose_spec
  obtain ⟨j, hj, k, hk, hjk, he⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (t.card + 1)) (t := t) (f := i) (by simp)
    fun k hk => (hi1 k (by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1
  wlog hlt : j < k generalizing j k
  · exact this k hk j hj hjk.symm he.symm (lt_of_le_of_ne (not_lt.1 hlt) hjk.symm)
  have hj' : (j : ℝ) ≤ t.card := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have hk' : (k : ℝ) ≤ t.card := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  have hjk' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hlt
  obtain ⟨e, he1, he2⟩ := hy (i k) (up (-k) (x : Mod0)) (by rwa [rad_up]) fun σ hσ => by
    have h3 : up σ (up (-k) (x : Mod0)) = up (-((k : ℝ) - σ)) (x : Mod0) := by rw [up_up]; congr 1; ring
    have h4 : 0 ≤ (k : ℝ) - σ := by have := hσ.2; have : (0 : ℝ) ≤ j := j.cast_nonneg; linarith
    have h5 : (k : ℝ) - σ ≤ t.card := by have := hσ.1; linarith
    have h6 := hW _ h4 h5
    rw [← h3] at h6
    refine ⟨h6, (hUc (i k)).2 _ (hi1 k hk').2 _ (he ▸ (hi1 j hj').2) (Causal.Causality.mem_diamond.2 ⟨hle _ _ ?_, hle _ _ ?_⟩)⟩
    · exact le_up σ hσ.1 _
    · show E0.Le (co (up σ (up (-k) (x : Mod0)))) (co (up (-(j : ℝ)) (x : Mod0)))
      have h7 := le_up ((k : ℝ) - σ - j) (by have := hσ.2; linarith) (up σ (up (-k) (x : Mod0)))
      rwa [up_up, up_up, show -(k : ℝ) + σ + ((k : ℝ) - σ - j) = -(j : ℝ) by ring, ← up_up] at h7
  have h8 : (co (e : Mod0)).1 ≤ T₁ := by
    rw [← hm e, he1]; exact hT₁ ⟨i k, (hi1 k hk').1, rfl⟩
  rw [co_up] at he2
  have h9 := le_max_left T₁ (t₀ + R' * (1 + π ^ 2))
  have h10 : (co (x : Mod0)).1 + -(k : ℝ) ≤ T₁ := he2.trans h8
  linarith

end Top

/-! ## 4. A causal curve that starts in a tube -/

section Exit

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {D : Causal.Causality M} {a R : ℝ} {F : tube a R → M}

/-- The relations of the full tube are those of `𝔼₀`. -/
theorem tube_le_iff (hD : IsSpacetime D) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (x y : tube a R) :
    D.le ⟨range F, ho.isOpen_range⟩ (F x) (F y) ↔ E0.Le (co (x : Mod0)) (co (y : Mod0)) :=
  (EGeZeroTube.le_chart_iff hD hF ho x y).trans (model_le_iff (tube_convex a R) x.2 y.2)

theorem tube_le (hD : IsSpacetime D) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) {x y : tube a R}
    (h : E0.Le (co (x : Mod0)) (co (y : Mod0))) : D.le ⊤ (F x) (F y) := D.le_mono le_top ((tube_le_iff hD hF ho x y).2 h)

/-- A point of the tube that is a BTZ point is on the axis, and the converse. -/
theorem mem_sing_tube (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) (x : tube a R) : F x ∈ singType M 0 ↔ rad (co (x : Mod0)) = 0 := by
  have h1 : rad (co (x : Mod0)) = 0 ↔ (x : Mod0) ∈ Sing 𝐆 𝐗 Mod0 := by rw [mem_sing_iff0]; exact norm_eq_zero
  rw [EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hF ho,
    ← EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (tube a R)) (tube a R).isOpen.isOpenEmbedding_subtypeVal, h1]
  exact ⟨fun h => h.1, fun h => ⟨h, hasType_model none x⟩⟩

/-- **How a causal curve leaves a tube.** Let `p` be a point of the tube with `r(p) ≤ ε < R`, `p ≤ q` in `M`. Either `q` is in the tube, `r(q) ≤ ε` and `p ≤ q`
in `𝔼₀`; or there is a point `c` of the shaft `r = ε` with `p ≤ c` in `𝔼₀` and `c ≤ q` in `M`. The curve does not leave by the top, by `htop`. -/
theorem exit (hD : IsSpacetime D) (hF : IsAEMorphism 𝐆 𝐗 F) (ho : IsOpenEmbedding F) {q : M} {ε : ℝ} (hε : ε < R)
    (htop : ∀ δ : ℝ, 0 < δ → ∃ T : ℝ, ∀ x : tube a R, δ ≤ rad (co (x : Mod0)) → rad (co (x : Mod0)) ≤ ε → D.le ⊤ (F x) q → (co (x : Mod0)).1 ≤ T)
    {p : tube a R} (hp : rad (co (p : Mod0)) ≤ ε) (hpq : D.le ⊤ (F p) q) :
    (∃ x : tube a R, F x = q ∧ E0.Le (co (p : Mod0)) (co (x : Mod0)) ∧ rad (co (x : Mod0)) ≤ ε) ∨
      ∃ c : tube a R, rad (co (c : Mod0)) = ε ∧ E0.Le (co (p : Mod0)) (co (c : Mod0)) ∧ D.le ⊤ (F c) q := by
  classical
  haveI := hD.t2
  have hS := singularFlatAxioms hD
  obtain ⟨γ, hγ, h0, h1⟩ := (hS.causallyArcConnected ⊤ le_rfl _ _).1.1 hpq
  have hγc : ContinuousOn γ (Icc 0 1) := hγ.continuousOn D.isRelFamily_le
  let A : Opens M := ⟨range F, ho.isOpen_range⟩
  set S : Set M := F '' {x | rad (co (x : Mod0)) ≤ ε} with hSdef
  have hSA : S ⊆ range F := image_subset_range _ _
  -- the relations along the curve in the tube
  have hLe : ∀ s s' : ℝ, 0 ≤ s → s ≤ s' → s' ≤ 1 → (∀ r ∈ Icc s s', γ r ∈ range F) → ∀ x y : tube a R, F x = γ s → F y = γ s' →
      E0.Le (co (x : Mod0)) (co (y : Mod0)) := fun s s' hs hss hs' hr x y hx hy => by
    refine (tube_le_iff hD hF ho x y).1 ?_
    rw [hx, hy]
    have h2 : D.CausalCurveOn A γ s s' := Causal.CurveOn.restrict hγ hs hs' le_top hr
    exact h2.le_of_le le_rfl hss le_rfl
  by_contra hcon
  have hno1 : ∀ x : tube a R, F x = q → E0.Le (co (p : Mod0)) (co (x : Mod0)) → ¬ rad (co (x : Mod0)) ≤ ε := fun x h2 h3 h4 => hcon (Or.inl ⟨x, h2, h3, h4⟩)
  have hno2 : ∀ c : tube a R, rad (co (c : Mod0)) = ε → E0.Le (co (p : Mod0)) (co (c : Mod0)) → ¬ D.le ⊤ (F c) q := fun c h2 h3 h4 => hcon (Or.inr ⟨c, h2, h3, h4⟩)
  let G : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ ∀ s ∈ Icc 0 t, γ s ∈ S}
  have h0G : (0 : ℝ) ∈ G := ⟨by simp, fun s hs => by
    rw [le_antisymm hs.2 hs.1, h0]; exact ⟨p, hp, rfl⟩⟩
  have hGb : BddAbove G := ⟨1, fun t ht => ht.1.2⟩
  set β := sSup G with hβ
  have hβ0 : 0 ≤ β := le_csSup hGb h0G
  have hβ1 : β ≤ 1 := csSup_le ⟨0, h0G⟩ fun t ht => ht.1.2
  have hlt : ∀ t, 0 ≤ t → t < β → γ t ∈ S := fun t ht0 ht => by
    obtain ⟨g, hg, htg⟩ := exists_lt_of_lt_csSup ⟨0, h0G⟩ ht
    exact hg.2 t ⟨ht0, htg.le⟩
  obtain ⟨e, he, hes, het, hea⟩ := EGeZeroSpears.exists_chart_of_map hF ho ⟨p, p.2⟩
  -- the curve does not leave by the top
  have hβS : γ β ∈ S := by
    by_contra hβS
    have hβpos : 0 < β := hβ0.lt_of_ne fun h => hβS (by rw [← h, h0]; exact ⟨p, hp, rfl⟩)
    have hx : ∀ t ∈ Ico 0 β, ∃ x : tube a R, F x = γ t ∧ rad (co (x : Mod0)) ≤ ε ∧ e (γ t) = co (x : Mod0) := fun t ht => by
      obtain ⟨x, hx1, hx2⟩ := hlt t ht.1 ht.2
      exact ⟨x, hx2, hx1, by rw [← hx2, (hea x).1]⟩
    have hmono : ∀ u ∈ Ico 0 β, ∀ u' ∈ Ico 0 β, u ≤ u' → E0.Le (e (γ u)) (e (γ u')) := fun u hu u' hu' huu => by
      obtain ⟨x, hx1, -, hx3⟩ := hx u hu
      obtain ⟨y, hy1, -, hy3⟩ := hx u' hu'
      rw [hx3, hy3]
      exact hLe u u' hu.1 huu (hu'.2.le.trans hβ1) (fun r hr => hSA (hlt r (hu.1.trans hr.1) (hr.2.trans_lt hu'.2))) x y hx1 hy1
    have hec : ContinuousOn (fun t => e (γ t)) (Ico 0 β) := e.continuousOn.comp (hγc.mono fun t ht => ⟨ht.1, ht.2.le.trans hβ1⟩) fun t ht => by
      rw [hes]; exact hSA (hlt t ht.1 ht.2)
    have hγβ : Tendsto γ (𝓝[<] β) (𝓝 (γ β)) := by
      have h2 := hγc β ⟨hβ0, hβ1⟩
      refine h2.mono_left ?_
      rw [← nhdsWithin_Ico_eq_nhdsLT hβpos]
      exact nhdsWithin_mono _ fun t ht => ⟨ht.1, ht.2.le.trans hβ1⟩
    have hJ : ∀ᶠ t in 𝓝[<] β, t ∈ Ico 0 β := by
      rw [← nhdsWithin_Ico_eq_nhdsLT hβpos]; exact self_mem_nhdsWithin
    have hbdd : BddAbove ((fun u => (e (γ u)).1) '' Ico 0 β) := by
      by_cases hr : ∃ t₀ ∈ Ico 0 β, 0 < rad (e (γ t₀))
      · obtain ⟨t₀, ht₀, hr⟩ := hr
        obtain ⟨T, hT⟩ := htop _ hr
        refine ⟨max T (e (γ t₀)).1, ?_⟩
        rintro _ ⟨u, hu, rfl⟩
        rcases le_total u t₀ with h2 | h2
        · exact (calc_le (hmono u hu t₀ ht₀ h2)).1.trans (le_max_right _ _)
        · obtain ⟨x, hx1, hx2, hx3⟩ := hx u hu
          have h3 := (calc_le (hmono t₀ ht₀ u hu h2)).2.1
          refine le_trans ?_ (le_max_left _ _)
          show (e (γ u)).1 ≤ T
          rw [hx3] at h3 ⊢
          refine hT x h3 hx2 ?_
          rw [hx1, ← h1]
          exact hγ.le_of_le hu.1 (hu.2.le.trans hβ1) le_rfl
      · -- on the axis all the time
        have hr0 : ∀ t ∈ Ico 0 β, (e (γ t)).2 = 0 := fun t ht => by
          have h2 := not_lt.1 fun h => hr ⟨t, ht, h⟩
          exact E0.rad_eq_zero.1 (le_antisymm h2 (E0.rad_nonneg _))
        by_contra hnb
        refine EGeZeroSpears.axis_noLimit hD.isEManifold he (a := a + 1) (fun t ht => ?_) (γ β) (tendsto_nhds.2 fun U hU hUβ => ?_)
        · rw [het]
          have h2 : rad ((t, 0) : E0) = 0 := E0.rad_eq_zero.2 rfl
          show a < fcoord (co (co.symm (t, 0))) ∧ rad (co (co.symm (t, 0))) < R
          rw [co.apply_symm_apply, fcoord, h2]
          have := (E0.rad_nonneg _).trans hp
          exact ⟨by show a < t - 0 / 2; linarith, by linarith⟩
        · obtain ⟨l, hl, hlU⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (hγβ.eventually (hU.mem_nhds hUβ))
          set t₂ := max ((l + β) / 2) 0 with ht₂
          have hlβ : l < β := hl
          have ht₂J : t₂ ∈ Ico 0 β := ⟨le_max_right _ _, max_lt (by linarith) hβpos⟩
          have hlt₂ : l < t₂ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
          filter_upwards [eventually_ge_atTop (e (γ t₂)).1] with s hs
          show e.symm (s, 0) ∈ U
          obtain ⟨_, ⟨t₃, ht₃, rfl⟩, hs3⟩ := not_bddAbove_iff.1 hnb s
          have h23 : t₂ ≤ t₃ := by
            by_contra h
            have := (calc_le (hmono t₃ ht₃ t₂ ht₂J (not_le.1 h).le)).1
            have h4 : s < (e (γ t₃)).1 := hs3
            linarith
          have hsub : Icc t₂ t₃ ⊆ Ico 0 β := fun t ht => ⟨ht₂J.1.trans ht.1, ht.2.trans_lt ht₃.2⟩
          obtain ⟨t, ht, hts⟩ := intermediate_value_Icc h23 ((continuous_fst.comp_continuousOn (hec.mono hsub))) (show s ∈ Icc _ _ from ⟨hs, le_of_lt hs3⟩)
          have h5 : e (γ t) = (s, 0) := Prod.ext hts (hr0 t (hsub ht))
          rw [← h5, e.left_inv (by rw [hes]; exact hSA (hlt t (hsub ht).1 (hsub ht).2))]
          exact hlU ⟨hlt₂.trans_le ht.1, (hsub ht).2⟩
    obtain ⟨x', hx'⟩ := E0.exists_tendsto_of_bddAbove (J := Ico 0 β) (γ := fun t => e (γ t)) hmono ⟨0, le_rfl, hβpos⟩ ordConnected_Ico (isLUB_Ico hβpos) (by simp) hbdd
    have h2 : fcoord (co (p : Mod0)) ≤ fcoord x' := by
      refine ge_of_tendsto (E0.continuous_fcoord.continuousAt.tendsto.comp hx') ?_
      filter_upwards [hJ] with t ht
      have := (calc_le (hmono 0 ⟨le_rfl, hβpos⟩ t ht ht.1)).2.2
      rwa [h0, (hea p).1] at this
    have h3 : rad x' ≤ ε := by
      refine le_of_tendsto (E0.continuous_rad.continuousAt.tendsto.comp hx') ?_
      filter_upwards [hJ] with t ht
      obtain ⟨x, -, hx2, hx3⟩ := hx t ht
      show rad (e (γ t)) ≤ ε
      rw [hx3]; exact hx2
    have h4 : co.symm x' ∈ tube a R := by
      show a < fcoord (co (co.symm x')) ∧ rad (co (co.symm x')) < R
      rw [co.apply_symm_apply]; exact ⟨p.2.1.trans_le h2, h3.trans_lt hε⟩
    have h5 : x' ∈ e.target := by rw [het]; exact h4
    have h6 : Tendsto γ (𝓝[<] β) (𝓝 (e.symm x')) := by
      refine ((e.continuousAt_symm h5).tendsto.comp hx').congr' ?_
      filter_upwards [hJ] with t ht
      exact e.left_inv (by rw [hes]; exact hSA (hlt t ht.1 ht.2))
    refine hβS ⟨⟨co.symm x', h4⟩, ?_, ?_⟩
    · show rad (co (co.symm x')) ≤ ε
      rwa [co.apply_symm_apply]
    · rw [← (hea ⟨co.symm x', h4⟩).2]
      show e.symm (co (co.symm x')) = _
      rw [co.apply_symm_apply]
      exact tendsto_nhds_unique h6 hγβ
  have hβS' : ∀ s ∈ Icc 0 β, γ s ∈ S := fun s hs => by
    rcases hs.2.lt_or_eq with h2 | h2
    · exact hlt s hs.1 h2
    · rw [h2]; exact hβS
  obtain ⟨x, hx1, hx2⟩ := hβS
  have hpx : E0.Le (co (p : Mod0)) (co (x : Mod0)) := hLe 0 β le_rfl hβ0 hβ1 (fun r hr => hSA (hβS' r hr)) p x h0.symm hx2
  rcases hβ1.lt_or_eq with h2 | h2
  swap
  · exact hno1 x (by rw [hx2, h2, h1]) hpx hx1
  rcases (show rad (co (x : Mod0)) ≤ ε from hx1).lt_or_eq with h3 | h3
  swap
  · exact hno2 x h3 hpx (by rw [hx2, ← h1]; exact hγ.le_of_le hβ0 hβ1 le_rfl)
  have hO : F '' {x | rad (co (x : Mod0)) < ε} ∈ 𝓝 (γ β) :=
    (ho.isOpenMap _ (isOpen_lt (E0.continuous_rad.comp (co.continuous.comp continuous_subtype_val)) continuous_const)).mem_nhds ⟨x, h3, hx2⟩
  obtain ⟨η, hη, hηO⟩ := Metric.mem_nhdsWithin_iff.1 (hγc β ⟨hβ0, hβ1⟩ hO)
  have h4 : min (β + η / 2) 1 ∈ G := by
    refine ⟨⟨le_min (by linarith) zero_le_one, min_le_right _ _⟩, fun s hs => ?_⟩
    rcases le_total s β with h5 | h5
    · exact hβS' s ⟨hs.1, h5⟩
    · obtain ⟨w, hw, hw'⟩ := hηO ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
        have := hs.2.trans (min_le_left _ _); linarith, hs.1, hs.2.trans (min_le_right _ _)⟩
      exact ⟨w, (show rad (co (w : Mod0)) < ε from hw).le, hw'⟩
  have h5 := le_csSup hGb h4
  rw [← hβ] at h5
  exact absurd h5 (not_le.2 (lt_min (by linarith) h2))

end Exit

/-! ## 5. The data, and a filling -/

section Fill

/-- **A family of cusps** of `B`: for each `j : ι` the regular part of a tube `{r < R_j, τ − r/2 > a_j}` of `𝔼₀` embedded in `B` by a morphism, the images
being pairwise disjoint. Nothing is asked of what happens at the top `τ → ∞`. -/
structure CuspFamily (B : Type) [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] (ι : Type) where
  /-- The time where the tube begins. -/
  a : ι → ℝ
  /-- The radius of the tube. -/
  R : ι → ℝ
  R_pos : ∀ j, 0 < R j
  /-- The embeddings. -/
  φ : ∀ j, bluntTube (a j) (R j) → B
  isAEMorphism : ∀ j, IsAEMorphism 𝐆 𝐗 (φ j)
  injective : ∀ j, Injective (φ j)
  disjoint : Pairwise fun i j => Disjoint (range (φ i)) (range (φ j))

variable {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] {ι : Type}

/-- **A filling** of the cusps `𝒯` of `B`: a space `M ⊇ B` with, for each `j`, the full tube `{r < R_j, τ − r/2 > a_j}` of `𝔼₀` embedded in `M` as an open set,
by a map that extends `φ_j`; `M` is the union of `B` and of these tubes, and `B → M` is a BTZ-embedding (l.325). -/
structure Filling (𝒯 : CuspFamily B ι) (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] where
  /-- The inclusion of `B`. -/
  incl : B → M
  isBTZEmbedding : EGeZeroExtensions.IsBTZEmbedding incl
  /-- The full tubes. -/
  full : ∀ j, tube (𝒯.a j) (𝒯.R j) → M
  full_isAEMorphism : ∀ j, IsAEMorphism 𝐆 𝐗 (full j)
  full_isOpenEmbedding : ∀ j, IsOpenEmbedding (full j)
  full_eq : ∀ j, ∀ x : bluntTube (𝒯.a j) (𝒯.R j), full j ⟨x, bluntTube_le _ _ x.2⟩ = incl (𝒯.φ j x)
  cover : ∀ m : M, m ∈ range incl ∨ ∃ j, m ∈ range (full j)

namespace Filling

variable {𝒯 : CuspFamily B ι} {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality B} {D : Causal.Causality M}

/-- The order of `B` is that of `M`. -/
theorem le_incl_iff (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hD : IsSpacetime D) (x y : B) :
    D.le ⊤ (E.incl x) (E.incl y) ↔ C.le ⊤ x y := by
  have hb := E.isBTZEmbedding
  have ho := EGeZeroExtensionCausality.isOpenEmbedding hC hD hb.2 hb.1.injective
  have hcv := (EGeZeroExtensionCausality.isSegmentConvex_iff hD).1 (EGeZeroExtensionCausality.btzlem_BTZext_caus_conv_b hC hD hb hG)
  rw [← EGeZeroExtensionCausality.le_range_iff hC hD hb.2 hb.1.injective (V := ⟨range E.incl, ho.isOpen_range⟩) rfl]
  exact ⟨fun h => Causal.Causality.le_of_causallyConvexIn (singularFlatAxioms hD).causallyArcConnected hcv subset_rfl ⟨x, rfl⟩ ⟨y, rfl⟩ h,
    D.le_mono le_top⟩

/-- If `B` has no BTZ point, the BTZ points of `M` are the ones that are not in `B`. -/
theorem range_incl (E : Filling 𝒯 M) (hC : IsSpacetime C) (hD : IsSpacetime D) (h0 : singType B 0 = ∅) : range E.incl = (singType M 0)ᶜ := by
  ext m
  constructor
  · rintro ⟨b, rfl⟩ h
    haveI := hC.isEManifold.locallyConnectedSpace
    haveI := hD.isEManifold.locallyConnectedSpace
    have hb := E.isBTZEmbedding
    have h1 := (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hb.2 (EGeZeroExtensionCausality.isOpenEmbedding hC hD hb.2 hb.1.injective)).1 h
    rw [h0] at h1; exact h1
  · exact fun h => by_contra fun h' => h (E.isBTZEmbedding.3 h')

/-- The BTZ points of `M` are the axes of the tubes. -/
theorem exists_axis (E : Filling 𝒯 M) (hC : IsSpacetime C) (hD : IsSpacetime D) (h0 : singType B 0 = ∅) {m : M} (hm : m ∈ singType M 0) :
    ∃ j, ∃ x : tube (𝒯.a j) (𝒯.R j), E.full j x = m ∧ rad (co (x : Mod0)) = 0 := by
  rcases E.cover m with h | ⟨j, x, rfl⟩
  · rw [E.range_incl hC hD h0] at h; exact absurd hm h
  · exact ⟨j, x, rfl, (mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).1 hm⟩

/-- The points of a tube before a given point of `M`, at a distance `≤ ε < R`, `≥ δ`, have a bounded time. -/
theorem top (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) {j : ι} {ε : ℝ}
    (hε : ε < 𝒯.R j) (q : M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℝ, ∀ x : tube (𝒯.a j) (𝒯.R j), δ ≤ rad (co (x : Mod0)) → rad (co (x : Mod0)) ≤ ε → D.le ⊤ (E.full j x) q → (co (x : Mod0)).1 ≤ T := by
  haveI := hC.t2
  haveI := hD.t2
  have h0 : singType B 0 = ∅ := eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)
  by_cases hq : q ∈ singType M 0
  · refine ⟨0, fun x h1 _ h3 => ?_⟩
    have := (mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).1 ((singularFlatAxioms hD).mem_sing_zero_of_le hq h3)
    linarith
  · obtain ⟨q, rfl⟩ : q ∈ range E.incl := by rw [E.range_incl hC hD h0]; exact hq
    haveI := (bluntTube (𝒯.a j) (𝒯.R j)).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
    have ho : IsOpenEmbedding (𝒯.φ j) := EGeZeroExtensions.isOpenEmbedding_of_injOn_reg
      (isSpacetime_opens (isSpacetime_model none) _ ((modelCausality none).glues _)).isEManifold hC.isEManifold (𝒯.isAEMorphism j) (𝒯.injective j).injOn
    obtain ⟨T, hT⟩ := exists_top hC hG hreg (𝒯.isAEMorphism j) ho hδ hε q
    refine ⟨T, fun x h1 h2 h3 => hT ⟨x, x.2.1, by linarith, x.2.2⟩ h1 h2 ((E.le_incl_iff hC hG hD _ _).1 ?_)⟩
    rw [← E.full_eq j]; exact h3

/-- **The filled manifold is globally hyperbolic.** -/
theorem globallyHyperbolic (E : Filling 𝒯 M) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) :
    D.GloballyHyperbolic := by
  classical
  haveI := hC.t2
  haveI := hD.t2
  have hS := singularFlatAxioms hD
  have hSB := singularFlatAxioms hC
  have h0 : singType B 0 = ∅ := eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)
  have hr := E.range_incl hC hD h0
  have hic : Continuous E.incl := E.isBTZEmbedding.1.continuous
  refine ⟨EGeZeroExtensionCausality.btzcor_GH_causal hC hD E.isBTZEmbedding hG, fun p q => ?_⟩
  by_cases hpq : D.le ⊤ p q
  swap
  · convert isCompact_empty (X := M)
    exact eq_empty_of_forall_notMem fun z hz => hpq (D.le_trans (Causal.Causality.mem_diamond.1 hz).1 (Causal.Causality.mem_diamond.1 hz).2)
  -- a BTZ point is after BTZ points only
  have hreg' : ∀ {x y : M}, D.le ⊤ x y → x ∉ singType M 0 → y ∉ singType M 0 := fun h h1 h2 => h1 (hS.mem_sing_zero_of_le h2 h)
  by_cases hp : p ∈ singType M 0
  swap
  · obtain ⟨p, rfl⟩ : p ∈ range E.incl := by rw [hr]; exact hp
    obtain ⟨q, rfl⟩ : q ∈ range E.incl := by rw [hr]; exact hreg' hpq hp
    have : D.diamond ⊤ (E.incl p) (E.incl q) = E.incl '' C.diamond ⊤ p q := by
      ext z
      constructor
      · intro hz
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
        obtain ⟨z, rfl⟩ : z ∈ range E.incl := by rw [hr]; exact hreg' h1 hp
        exact ⟨z, Causal.Causality.mem_diamond.2 ⟨(E.le_incl_iff hC hG hD _ _).1 h1, (E.le_incl_iff hC hG hD _ _).1 h2⟩, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
        exact Causal.Causality.mem_diamond.2 ⟨(E.le_incl_iff hC hG hD _ _).2 h1, (E.le_incl_iff hC hG hD _ _).2 h2⟩
    rw [this]; exact (hG.2 p q).image hic
  -- `p` is on the axis of the `j`-th tube
  obtain ⟨j, p, rfl, hp0⟩ := E.exists_axis hC hD h0 hp
  have hF := E.full_isAEMorphism j
  have ho := E.full_isOpenEmbedding j
  have hmod := globallyHyperbolic_model none
  have hmodT := (singularFlatAxioms (isSpacetime_model none)).tarentin
  have hmle : ∀ {x y : Mod0}, (modelCausality none).le ⊤ x y ↔ E0.Le (co x) (co y) := fun {x y} =>
    (isCausalIso_modelIso none).le_top_iff.trans E0.le_top_iff
  have hRj := 𝒯.R_pos j
  by_cases hq : q ∈ singType M 0
  · -- both on the line
    have hon : ∀ x : tube (𝒯.a j) (𝒯.R j), ∀ z : M, z ∈ singType M 0 → rad (co (x : Mod0)) = 0 → D.le ⊤ (E.full j x) z →
        ∃ y, E.full j y = z ∧ E0.Le (co (x : Mod0)) (co (y : Mod0)) := fun x z hz hx hxz => by
      rcases exit hD hF ho (q := z) (ε := 𝒯.R j / 2) (by linarith) (fun δ hδ => E.top hC hG hreg hD (by linarith) z hδ) (by rw [hx]; linarith) hxz with
        ⟨y, h1, h2, -⟩ | ⟨c, h1, -, h3⟩
      · exact ⟨y, h1, h2⟩
      · have := (mem_sing_tube hF ho c).1 (hS.mem_sing_zero_of_le hz h3)
        linarith
    obtain ⟨q, rfl, hpq'⟩ := hon p q hq hp0 hpq
    have hsub : (modelCausality none).diamond ⊤ (p : Mod0) q ⊆ tube (𝒯.a j) (𝒯.R j) := fun z hz => by
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      exact tube_convex _ _ _ p.2 _ q.2 z (hmle.1 h1) (hmle.1 h2)
    have hK : IsCompact (Subtype.val ⁻¹' (modelCausality none).diamond ⊤ (p : Mod0) q : Set (tube (𝒯.a j) (𝒯.R j))) :=
      IsInducing.subtypeVal.isCompact_preimage' (hmod.2 _ _) (by rw [Subtype.range_coe]; exact hsub)
    convert hK.image ho.continuous using 1
    ext z
    constructor
    · intro hz
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hz
      have hz0 := hS.mem_sing_zero_of_le hq h2
      obtain ⟨y, rfl, h3⟩ := hon p z hz0 hp0 h1
      obtain ⟨q', h4, h5⟩ := hon y _ hq ((mem_sing_tube hF ho y).1 hz0) h2
      obtain rfl := ho.injective h4
      exact ⟨y, Causal.Causality.mem_diamond.2 ⟨hmle.2 h3, hmle.2 h5⟩, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hy
      exact Causal.Causality.mem_diamond.2 ⟨tube_le hD hF ho (hmle.1 h1), tube_le hD hF ho (hmle.1 h2)⟩
  · -- `q` in `B`
    obtain ⟨ε, hε0, hεR, hεq⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 𝒯.R j ∧ ∀ x, E.full j x = q → ε < rad (co (x : Mod0)) := by
      by_cases h : ∃ x, E.full j x = q
      · obtain ⟨x, hx⟩ := h
        have hx0 : 0 < rad (co (x : Mod0)) := (E0.rad_nonneg _).lt_of_ne' fun h1 => hq (hx ▸ (mem_sing_tube hF ho x).2 h1)
        refine ⟨min (𝒯.R j / 2) (rad (co (x : Mod0)) / 2), lt_min (by linarith) (by linarith), (min_le_left _ _).trans_lt (by linarith), fun y hy => ?_⟩
        rw [ho.injective (hy.trans hx.symm)]
        exact (min_le_right _ _).trans_lt (by linarith)
      · exact ⟨𝒯.R j / 2, by linarith, by linarith, fun x hx => absurd ⟨x, hx⟩ h⟩
    obtain ⟨T, hT⟩ := E.top hC hG hreg hD (j := j) hεR q hε0
    obtain ⟨q, rfl⟩ : q ∈ range E.incl := by rw [hr]; exact hq
    set v := fcoord (co (p : Mod0)) with hv
    have hav : 𝒯.a j < v := p.2.1
    -- the bottom of the tube, compact
    set A : Set Mod0 := {x | v ≤ fcoord (co x) ∧ rad (co x) ≤ ε ∧ (co x).1 ≤ T} with hA
    have hAc : IsCompact A := by
      have h1 : IsCompact (Icc v T ×ˢ Metric.closedBall (0 : ℂ) ε) := isCompact_Icc.prod (isCompact_closedBall _ _)
      refine (h1.image co.symm.continuous).of_isClosed_subset ?_ fun x hx => ⟨co x, ⟨⟨?_, hx.2.2⟩, ?_⟩, co.symm_apply_apply x⟩
      · exact (isClosed_le continuous_const (E0.continuous_fcoord.comp co.continuous)).inter
          ((isClosed_le (E0.continuous_rad.comp co.continuous) continuous_const).inter (isClosed_le (continuous_fst.comp co.continuous) continuous_const))
      · have h2 := hx.1
        have h3 := E0.rad_nonneg (co x)
        rw [fcoord] at h2; linarith
      · rw [mem_closedBall_zero_iff]; exact hx.2.1
    have hAt : A ⊆ tube (𝒯.a j) (𝒯.R j) := fun x hx => ⟨hav.trans_le hx.1, hx.2.1.trans_lt hεR⟩
    -- the circles below `q`
    have hK₀ : IsCompact (Subtype.val ⁻¹' (A ∩ {x | rad (co x) = ε}) : Set (bluntTube (𝒯.a j) (𝒯.R j))) := by
      refine IsInducing.subtypeVal.isCompact_preimage' (hAc.inter_right (isClosed_eq (E0.continuous_rad.comp co.continuous) continuous_const)) ?_
      rw [Subtype.range_coe]
      exact fun x hx => ⟨(hAt hx.1).1, by rw [show rad (co x) = ε from hx.2]; exact hε0, (hAt hx.1).2⟩
    have hφc : Continuous (𝒯.φ j) := (𝒯.isAEMorphism j).continuous
    set C₁ : Set (bluntTube (𝒯.a j) (𝒯.R j)) := Subtype.val ⁻¹' (A ∩ {x | rad (co x) = ε}) ∩ 𝒯.φ j ⁻¹' C.Jminus ⊤ {q} with hC₁
    have hC₁c : IsCompact C₁ := hK₀.inter_right ((hG.isClosed_Jminus_singleton hSB.tarentin q).preimage hφc)
    have h2 : IsCompact (E.incl '' (C.Jplus ⊤ (𝒯.φ j '' C₁) ∩ C.Jminus ⊤ {q})) :=
      ((Causal.Causality.isCausal_and_compactJ_iff hSB.tarentin).2 hG).2 _ _ (hC₁c.image hφc) isCompact_singleton |>.image hic
    have h1 : IsCompact (E.full j '' (Subtype.val ⁻¹' (A ∩ (modelCausality none).Jminus ⊤ (Subtype.val '' C₁)))) := by
      refine IsCompact.image (IsInducing.subtypeVal.isCompact_preimage' (hAc.inter_right ?_) ?_) ho.continuous
      · exact Causal.Causality.isClosed_Jminus_of_isCompact (hmod.isClosed_le hmodT) (hC₁c.image continuous_subtype_val)
      · rw [Subtype.range_coe]; exact fun x hx => hAt hx.1
    convert h1.union h2 using 1
    -- a point of the shaft between `p` and `q`
    have hmemA : ∀ c : tube (𝒯.a j) (𝒯.R j), rad (co (c : Mod0)) = ε → E0.Le (co (p : Mod0)) (co (c : Mod0)) → D.le ⊤ (E.full j c) (E.incl q) →
        ∃ c' ∈ C₁, (c' : Mod0) = c := fun c h3 h4 h5 => by
      have h6 : (c : Mod0) ∈ bluntTube (𝒯.a j) (𝒯.R j) := ⟨c.2.1, by rw [h3]; exact hε0, c.2.2⟩
      refine ⟨⟨c, h6⟩, ⟨⟨⟨(calc_le h4).2.2, h3.le, hT c h3.ge h3.le h5⟩, h3⟩, Causal.Precausality.mem_Jminus_singleton.2 ?_⟩, rfl⟩
      refine (E.le_incl_iff hC hG hD _ _).1 ?_
      rw [← E.full_eq j]; exact h5
    ext z
    constructor
    · intro hz
      obtain ⟨h3, h4⟩ := Causal.Causality.mem_diamond.1 hz
      rcases exit hD hF ho (q := z) (ε := ε) hεR (fun δ hδ => E.top hC hG hreg hD hεR z hδ) (by rw [hp0]; exact hε0.le) h3 with
        ⟨x, rfl, h5, h6⟩ | ⟨c, h5, h6, h7⟩
      · left
        rcases exit hD hF ho (q := E.incl q) (ε := ε) hεR (fun δ hδ => E.top hC hG hreg hD hεR _ hδ) h6 h4 with ⟨y, h7, -, h8⟩ | ⟨c, h7, h8, h9⟩
        · exact absurd (hεq y h7) (not_lt.2 h8)
        · obtain ⟨c', hc', he⟩ := hmemA c h7 (h5.trans h8) h9
          have h10 : (co (c : Mod0)).1 ≤ T := by rw [← he]; exact hc'.1.1.2.2
          exact ⟨x, ⟨⟨(calc_le h5).2.2, h6, (calc_le h8).1.trans h10⟩, ⟨c, ⟨c', hc', he⟩, hmle.2 h8⟩⟩, rfl⟩
      · right
        obtain ⟨c', hc', he⟩ := hmemA c h5 h6 (D.le_trans h7 h4)
        have h8 : E.full j c = E.incl (𝒯.φ j c') := by rw [← E.full_eq j]; exact congrArg _ (Subtype.ext he.symm)
        obtain ⟨z, rfl⟩ : z ∈ range E.incl := by
          rw [hr]
          exact hreg' h7 (by rw [h8]; exact hr.subset ⟨_, rfl⟩)
        rw [h8] at h7
        exact ⟨z, ⟨⟨_, ⟨c', hc', rfl⟩, (E.le_incl_iff hC hG hD _ _).1 h7⟩, Causal.Precausality.mem_Jminus_singleton.2 ((E.le_incl_iff hC hG hD _ _).1 h4)⟩, rfl⟩
    · have hpx : ∀ x : tube (𝒯.a j) (𝒯.R j), v ≤ fcoord (co (x : Mod0)) → D.le ⊤ (E.full j p) (E.full j x) := fun x hx => by
        refine tube_le hD hF ho ((E0.le_axis_iff (E0.rad_eq_zero.1 hp0)).2 ?_)
        rwa [← E0.fcoord_of_axis (E0.rad_eq_zero.1 hp0)]
      have hcq : ∀ c' ∈ C₁, D.le ⊤ (E.full j ⟨c', bluntTube_le _ _ c'.2⟩) (E.incl q) := fun c' hc' => by
        rw [E.full_eq j]
        exact (E.le_incl_iff hC hG hD _ _).2 (Causal.Precausality.mem_Jminus_singleton.1 hc'.2)
      rintro (⟨x, ⟨hx, _, ⟨c', hc', rfl⟩, hxc⟩, rfl⟩ | ⟨z, ⟨⟨_, ⟨c', hc', rfl⟩, h3⟩, h4⟩, rfl⟩)
      · exact Causal.Causality.mem_diamond.2 ⟨hpx x hx.1, D.le_trans (tube_le hD hF ho (y := ⟨c', bluntTube_le _ _ c'.2⟩) (hmle.1 hxc)) (hcq c' hc')⟩
      · refine Causal.Causality.mem_diamond.2 ⟨D.le_trans (hpx ⟨c', bluntTube_le _ _ c'.2⟩ hc'.1.1.1) ?_,
          (E.le_incl_iff hC hG hD _ _).2 (Causal.Precausality.mem_Jminus_singleton.1 h4)⟩
        rw [E.full_eq j]
        exact (E.le_incl_iff hC hG hD _ _).2 h3

/-! ### The lines -/

/-- Two different tubes are disjoint in `M`. -/
theorem full_disjoint (E : Filling 𝒯 M) {i j : ι} (hij : i ≠ j) :
    Disjoint (range (E.full i)) (range (E.full j)) := by
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have ho := (E.full_isOpenEmbedding i).isOpen_range.inter (E.full_isOpenEmbedding j).isOpen_range
  obtain ⟨m, ⟨⟨x, hx⟩, ⟨y, hy⟩⟩, hm⟩ := (isPortly_reg 𝐆 𝐗 M).dense.inter_open_nonempty _ ho (nonempty_iff_ne_empty.2 hne)
  have hms : m ∉ singType M 0 := fun h => h.1 hm
  have key : ∀ k, ∀ z : tube (𝒯.a k) (𝒯.R k), E.full k z = m → ∃ z', E.incl (𝒯.φ k z') = m := fun k z hz => by
    have h1 : 0 < rad (co (z : Mod0)) := (E0.rad_nonneg _).lt_of_ne' fun h => hms (hz ▸ (mem_sing_tube (E.full_isAEMorphism k) (E.full_isOpenEmbedding k) z).2 h)
    exact ⟨⟨z, z.2.1, h1, z.2.2⟩, by rw [← E.full_eq k]; exact hz⟩
  obtain ⟨x', hx'⟩ := key i x hx
  obtain ⟨y', hy'⟩ := key j y hy
  exact Set.disjoint_left.1 (𝒯.disjoint hij) ⟨x', rfl⟩ ⟨y', E.isBTZEmbedding.1.injective (hy'.trans hx'.symm)⟩

/-- `sing(M)` is made of BTZ points. -/
theorem sing_eq (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) : Sing 𝐆 𝐗 M = singType M 0 := by
  refine Subset.antisymm (fun m hm => ?_) fun m hm => hm.1
  refine E.isBTZEmbedding.3 ?_
  rintro ⟨b, rfl⟩
  haveI := hC.t2
  haveI := hD.t2
  have ho := EGeZeroExtensionCausality.isOpenEmbedding hC hD E.isBTZEmbedding.2 E.isBTZEmbedding.1.injective
  exact hm ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding ho E.isBTZEmbedding.2 b).2 (hreg ▸ mem_univ b))

/-- `M` is an `𝔼₀`-manifold (l.261): its singular points are BTZ points. -/
theorem isEManifold (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) : BTZType.IsEManifold M {0} := fun _ hm =>
  ⟨0, rfl, ((E.sing_eq hC hreg hD).subset hm).2⟩

/-- **`B` is the regular part of `M`.** -/
theorem range_incl_eq_reg (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) : range E.incl = Reg 𝐆 𝐗 M := by
  rw [E.range_incl hC hD (eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)), ← E.sing_eq hC hreg hD]
  exact compl_compl _

/-- The axis of the `j`-th tube, in `M`. -/
def line (E : Filling 𝒯 M) (j : ι) : Set M := E.full j '' {x | rad (co (x : Mod0)) = 0}

/-- Each axis is a connected half-line. -/
theorem isConnected_line (E : Filling 𝒯 M) (j : ι) : IsConnected (E.line j) := by
  have hm : ∀ s : ℝ, 𝒯.a j < s → co.symm (s, 0) ∈ tube (𝒯.a j) (𝒯.R j) := fun s hs => by
    have h2 : rad ((s, 0) : E0) = 0 := E0.rad_eq_zero.2 rfl
    show 𝒯.a j < fcoord (co (co.symm (s, 0))) ∧ rad (co (co.symm (s, 0))) < 𝒯.R j
    rw [co.apply_symm_apply, fcoord, h2]
    exact ⟨by show 𝒯.a j < s - 0 / 2; linarith, 𝒯.R_pos j⟩
  have h1 : E.line j = range fun s : Ioi (𝒯.a j) => E.full j ⟨co.symm ((s : ℝ), 0), hm s s.2⟩ := by
    ext m
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hx2 : (co (x : Mod0)).2 = 0 := E0.rad_eq_zero.1 hx
      have hx1 : 𝒯.a j < (co (x : Mod0)).1 := by
        have := x.2.1
        rwa [E0.fcoord_of_axis hx2] at this
      refine ⟨⟨(co (x : Mod0)).1, hx1⟩, congrArg _ (Subtype.ext ?_)⟩
      show co.symm ((co (x : Mod0)).1, 0) = _
      rw [← hx2]; exact co.symm_apply_apply _
    · rintro ⟨s, rfl⟩
      refine ⟨_, ?_, rfl⟩
      show rad (co (co.symm ((s : ℝ), 0))) = 0
      rw [co.apply_symm_apply]; exact E0.rad_eq_zero.2 rfl
  rw [h1]
  haveI : ConnectedSpace (Ioi (𝒯.a j)) := isConnected_iff_connectedSpace.1 isConnected_Ioi
  exact isConnected_range ((E.full_isOpenEmbedding j).continuous.comp ((co.symm.continuous.comp (continuous_subtype_val.prodMk continuous_const)).subtype_mk _))

/-- **Each axis is a connected component of `sing(M)`.** -/
theorem line_eq_component (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) {j : ι} {m : M} (hm : m ∈ E.line j) :
    E.line j = connectedComponentIn (Sing 𝐆 𝐗 M) m := by
  have h0 : singType B 0 = ∅ := eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)
  have hsub : E.line j ⊆ Sing 𝐆 𝐗 M := by
    rintro _ ⟨x, hx, rfl⟩
    exact ((mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).2 hx).1
  refine Subset.antisymm ((E.isConnected_line j).isPreconnected.subset_connectedComponentIn hm hsub) fun y hy => ?_
  have hc : IsPreconnected (connectedComponentIn (Sing 𝐆 𝐗 M) m) := isPreconnected_connectedComponentIn
  have hyS := connectedComponentIn_subset _ _ hy
  have hcov : connectedComponentIn (Sing 𝐆 𝐗 M) m ⊆ range (E.full j) ∪ ⋃ k ∈ {k | k ≠ j}, range (E.full k) := fun z hz => by
    obtain ⟨k, x, rfl, -⟩ := E.exists_axis hC hD h0 ((E.sing_eq hC hreg hD).subset (connectedComponentIn_subset _ _ hz))
    by_cases hk : k = j
    · subst hk; exact Or.inl ⟨x, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨k, hk, x, rfl⟩)
  have hmj : m ∈ range (E.full j) := by obtain ⟨x, -, rfl⟩ := hm; exact ⟨x, rfl⟩
  have hdis : Disjoint (range (E.full j)) (⋃ k ∈ {k | k ≠ j}, range (E.full k)) :=
    disjoint_iUnion₂_right.2 fun k hk => E.full_disjoint (Ne.symm hk)
  have hyj : y ∈ range (E.full j) := by
    rcases isPreconnected_iff_subset_of_disjoint.1 hc _ _ (E.full_isOpenEmbedding j).isOpen_range
      (isOpen_biUnion fun k _ => (E.full_isOpenEmbedding k).isOpen_range) hcov (by
        rw [hdis.inter_eq, inter_empty]) with h | h
    · exact h hy
    · exact absurd (h (mem_connectedComponentIn (hsub hm))) (Set.disjoint_left.1 hdis hmj)
  obtain ⟨x, rfl⟩ := hyj
  exact ⟨x, (mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).1 ((E.sing_eq hC hreg hD).subset hyS), rfl⟩

/-- **Exactly one BTZ line for each tube**: `j ↦` the axis of the `j`-th tube is a bijection from the cusps onto the singular lines of `M`. -/
theorem exists_lineEquiv (E : Filling 𝒯 M) (hC : IsSpacetime C) (hreg : Reg 𝐆 𝐗 B = univ) (hD : IsSpacetime D) :
    ∃ L : ι ≃ HolonomyPrinted.SingLine M, ∀ j, (L j).1 = E.line j := by
  have h0 : singType B 0 = ∅ := eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)
  have hmem : ∀ j, E.line j ⊆ Sing 𝐆 𝐗 M := by
    rintro j _ ⟨x, hx, rfl⟩
    exact ((mem_sing_tube (E.full_isAEMorphism j) (E.full_isOpenEmbedding j) x).2 hx).1
  let f : ι → HolonomyPrinted.SingLine M := fun j => ⟨E.line j, (E.isConnected_line j).nonempty.choose,
    hmem j (E.isConnected_line j).nonempty.choose_spec, E.line_eq_component hC hreg hD (E.isConnected_line j).nonempty.choose_spec⟩
  have hf : Bijective f := by
    constructor
    · intro i j hij
      by_contra hne
      have h1 : E.line i = E.line j := congrArg Subtype.val hij
      obtain ⟨m, hm⟩ := (E.isConnected_line i).nonempty
      have hm' := h1 ▸ hm
      exact Set.disjoint_left.1 (E.full_disjoint hne) (image_subset_range _ _ hm) (image_subset_range _ _ hm')
    · rintro ⟨Δ, m, hm, rfl⟩
      obtain ⟨j, x, rfl, hx⟩ := E.exists_axis hC hD h0 ((E.sing_eq hC hreg hD).subset hm)
      exact ⟨j, Subtype.ext (E.line_eq_component hC hreg hD ⟨x, hx, rfl⟩)⟩
  exact ⟨Equiv.ofBijective f hf, fun _ => rfl⟩

/-- **The `j`-th tube as a chart of `M` in `𝔼₀`**, of image the full tube: what `GX.HolonomyPrinted.IsLoopAround` and the spears ask for. -/
theorem exists_chart (E : Filling 𝒯 M) (j : ι) : ∃ e : OpenPartialHomeomorph M Mod0, IsIsoChart e ∧ e.source = range (E.full j) ∧
    e.target = tube (𝒯.a j) (𝒯.R j) ∧ (∀ x : tube (𝒯.a j) (𝒯.R j), e (E.full j x) = x ∧ e.symm x = E.full j x) ∧
      ∀ y, rad (co y) = 0 → y ∈ e.target → e.symm y ∈ E.line j := by
  have ho := E.full_isOpenEmbedding j
  have hv := (tube (𝒯.a j) (𝒯.R j)).isOpen.isOpenEmbedding_subtypeVal
  have hne : ((𝒯.a j + 1, 0) : E0) ∈ co '' (tube (𝒯.a j) (𝒯.R j) : Set Mod0) := by
    obtain ⟨_, x, hx, -⟩ := (E.isConnected_line j).nonempty
    have h2 : rad ((𝒯.a j + 1, 0) : E0) = 0 := E0.rad_eq_zero.2 rfl
    refine ⟨co.symm (𝒯.a j + 1, 0), ?_, co.apply_symm_apply _⟩
    show 𝒯.a j < fcoord (co (co.symm _)) ∧ rad (co (co.symm _)) < 𝒯.R j
    rw [co.apply_symm_apply, fcoord, h2]
    exact ⟨by show 𝒯.a j < 𝒯.a j + 1 - 0 / 2; linarith, 𝒯.R_pos j⟩
  haveI : Nonempty (tube (𝒯.a j) (𝒯.R j)) := by obtain ⟨x, hx, -⟩ := hne; exact ⟨⟨x, hx⟩⟩
  have h1 := isAEChart_of_isOpenEmbedding (E.full_isAEMorphism j) ho (e := ho.toOpenPartialHomeomorph _) rfl
  have h2 := isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val (tube (𝒯.a j) (𝒯.R j))) hv (e := hv.toOpenPartialHomeomorph _) rfl
  have h3 : ∀ x : tube (𝒯.a j) (𝒯.R j), ((ho.toOpenPartialHomeomorph _).symm.trans (hv.toOpenPartialHomeomorph _)) (E.full j x) = x := fun x =>
    congrArg Subtype.val (ho.toOpenPartialHomeomorph_left_inv (x := x))
  have h4 : ∀ x : tube (𝒯.a j) (𝒯.R j), ((ho.toOpenPartialHomeomorph _).symm.trans (hv.toOpenPartialHomeomorph _)).symm x = E.full j x := fun x =>
    congrArg (E.full j) (hv.toOpenPartialHomeomorph_left_inv (x := x))
  refine ⟨(ho.toOpenPartialHomeomorph _).symm.trans (hv.toOpenPartialHomeomorph _), isIsoChart_iff.2 (h1.symm.trans h2), by simp, ?_, fun x => ⟨h3 x, h4 x⟩, ?_⟩
  · ext y; simp
  · intro y hy hyt
    have hyt : y ∈ tube (𝒯.a j) (𝒯.R j) := by simpa using hyt
    exact ⟨⟨y, hyt⟩, hy, (h4 ⟨y, hyt⟩).symm⟩

/-- **The circles of a tube are loops around its line**, in the sense of `GX.HolonomyPrinted`, that is of the markings of l.1124–1140: `p` is the point `(τ, 0)`
of the `j`-th line, and the loop is `t ↦ (τ, r e^{2πit})` in the `j`-th tube. -/
theorem exists_isLoopAround (E : Filling 𝒯 M) (j : ι) {τ r : ℝ} (h0 : 0 < r) (hr : r < 𝒯.R j) (ha : 𝒯.a j < τ - r / 2) : ∃ p ∈ E.line j,
    ∀ {x₀ : E0Class.regOpens M} {γ : FundamentalGroup (E0Class.regOpens M) x₀}, (∃ (c : E0Class.regOpens M) (K : Path c c) (w : Path x₀ c),
      (∀ t : unitInterval, ∃ h, (K t : M) = E.full j ⟨HolonomyPrinted.circ τ r (2 * π * t), h⟩) ∧ γ = HolonomyPrinted.cls w K) →
        HolonomyPrinted.IsLoopAround (E0Class.regOpens M) p γ := by
  obtain ⟨e, he, hs, ht, hee, -⟩ := E.exists_chart j
  have hc : ∀ r' ∈ Icc 0 r, ∀ θ, HolonomyPrinted.circ τ r' θ ∈ tube (𝒯.a j) (𝒯.R j) := fun r' hr' θ => by
    have h1 : co (HolonomyPrinted.circ τ r' θ) = (τ, (r' : ℂ) * Complex.exp (θ * Complex.I)) := co.apply_symm_apply _
    have h2 : rad (co (HolonomyPrinted.circ τ r' θ)) = r' := by
      rw [h1]; show ‖(r' : ℂ) * Complex.exp (θ * Complex.I)‖ = r'
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr'.1]
    refine ⟨?_, by rw [h2]; exact hr'.2.trans_lt hr⟩
    rw [fcoord, h2, h1]
    have := hr'.2
    show 𝒯.a j < τ - r' / 2
    linarith
  have h2 : rad ((τ, 0) : E0) = 0 := E0.rad_eq_zero.2 rfl
  have hp : co.symm ((τ, 0) : E0) ∈ tube (𝒯.a j) (𝒯.R j) := by
    show 𝒯.a j < fcoord (co (co.symm _)) ∧ rad (co (co.symm _)) < 𝒯.R j
    rw [co.apply_symm_apply, fcoord, h2]
    exact ⟨by show 𝒯.a j < τ - 0 / 2; linarith, 𝒯.R_pos j⟩
  refine ⟨E.full j ⟨_, hp⟩, ⟨⟨_, hp⟩, by show rad (co (co.symm _)) = 0; rw [co.apply_symm_apply]; exact h2, rfl⟩, ?_⟩
  rintro x₀ γ ⟨c, K, w, hK, rfl⟩
  refine ⟨e, τ, r, he, by rw [hs]; exact ⟨_, rfl⟩, ?_, h0, fun r' hr' θ => by rw [ht]; exact hc r' hr' θ, c, K, w, fun t => ?_, rfl⟩
  · exact (congrArg co (hee ⟨_, hp⟩).1).trans (co.apply_symm_apply _)
  · obtain ⟨h, h3⟩ := hK t
    exact h3.trans ((hee ⟨_, h⟩).2).symm

end Filling

end Fill

/-! ## 6. Disjoint unions -/

section Sigma

variable {ι : Type} (N : ι → Type) [∀ j, TopologicalSpace (N j)] [∀ j, SingularGXStructure 𝐆 𝐗 (N j)]

/-- **The disjoint union of a family of `𝔼_{≥0}`-manifolds** has a structure for which each inclusion is an a.e. morphism. -/
theorem exists_sigmaStructure (hT : ∀ j, T2Space (N j)) (hS : ∀ j, SecondCountableTopology (N j)) (hE : ∀ j, BTZType.IsEManifold (N j) {α | 0 ≤ α}) :
    ∃ _ : SingularGXStructure 𝐆 𝐗 (Σ j, N j), BTZType.IsEManifold (Σ j, N j) {α | 0 ≤ α} ∧ ∀ j, IsAEMorphism 𝐆 𝐗 (Sigma.mk j : N j → Σ j, N j) := by
  let N' : ι → EGeZeroMfd.{0} := fun j => haveI := hT j; haveI := hS j; ⟨N j, hE j⟩
  let Q : ∀ t : Σ j, N j, OpenPartialHomeomorph (N t.1) (Σ j, N j) := fun t =>
    haveI : Nonempty (N t.1) := ⟨t.2⟩
    IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph (Sigma.mk t.1)
  have hQ : ∀ t : Σ j, N j, ∀ y : N t.1, Q t y = ⟨t.1, y⟩ := fun t y => rfl
  have hQs : ∀ t : Σ j, N j, ∀ y : N t.1, (Q t).symm ⟨t.1, y⟩ = y := fun t y =>
    haveI : Nonempty (N t.1) := ⟨t.2⟩
    IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph_left_inv (x := y)
  have hQt : ∀ t : Σ j, N j, (Q t).target = range (Sigma.mk t.1) := fun t =>
    haveI : Nonempty (N t.1) := ⟨t.2⟩
    IsOpenEmbedding.sigmaMk.toOpenPartialHomeomorph_target
  let σ : ∀ t : Σ j, N j, OpenPartialHomeomorph (Σ j, N j) (EAll (EGeZeroGluing.exists_modelChart (N' t.1) t.2).choose) := fun t =>
    (Q t).symm.trans (EGeZeroGluing.mChart (N' t.1) t.2)
  have hcov : ∀ t, ∃ t', t ∈ (σ t').source := fun t => ⟨t, by
    show t ∈ ((Q t).symm.trans (EGeZeroGluing.mChart (N' t.1) t.2)).source
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨by rw [OpenPartialHomeomorph.symm_source, hQt]; exact ⟨t.2, rfl⟩, ?_⟩
    rw [mem_preimage, show (Q t).symm t = t.2 from hQs t t.2]; exact EGeZeroGluing.mem_mChart (N' t.1) t.2⟩
  have hch : ∀ s t, Causal.IsAEChart 𝐆 𝐗 ((σ s).symm.trans (σ t)) := fun s t => by
    refine EGeZeroGluing.isAEChart_changes (M := N s.1) (N := N t.1) ?_ (EGeZeroGluing.isAEChart_mChart (N' s.1) s.2) (EGeZeroGluing.isAEChart_mChart (N' t.1) t.2)
    obtain ⟨j, x⟩ := s
    obtain ⟨k, y⟩ := t
    by_cases hjk : j = k
    · subst hjk
      haveI : Nonempty (N j) := ⟨x⟩
      exact EGeZeroGluing.isAEChart_self IsOpenEmbedding.sigmaMk
    · refine Causal.isAEChart_of_locally fun z hz => ?_
      rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source] at hz
      have h1 := hz.2
      rw [mem_preimage, hQt] at h1
      obtain ⟨w, hw⟩ := h1
      exact absurd (congrArg Sigma.fst hw).symm hjk
  obtain ⟨S, hS'⟩ := Causal.exists_singularGXStructure_of_charts_family (G := 𝐆) (X := 𝐗) σ hch (Causal.isPortly_of_charts _ hcov hch)
  obtain ⟨s, rfl⟩ := (strEquiv 𝐆 𝐗 (Σ j, N j)).surjective S
  refine ⟨s, fun t _ => ?_, fun j => ?_⟩
  · obtain ⟨x, hx⟩ := hcov t
    exact ⟨_, alpha_nonneg _, hasType_iff_embedsIn.2 ⟨_, rfl, embedsIn_iff_exists_isAEChart.2 ⟨_, hS' x, hx⟩⟩⟩
  · exact EGeZeroGluing.isAEMorphism_piece (M := N' j) IsOpenEmbedding.sigmaMk fun _ x =>
      ⟨_, EGeZeroGluing.mChart (N' j) x, EGeZeroGluing.isAEChart_mChart (N' j) x, EGeZeroGluing.mem_mChart (N' j) x, hS' ⟨j, x⟩⟩

variable {N}

/-- A map from the disjoint union that is an a.e. morphism and an open embedding on each piece is an a.e. morphism. -/
theorem isAEMorphism_sigma [SingularGXStructure 𝐆 𝐗 (Σ j, N j)] (hm : ∀ j, IsAEMorphism 𝐆 𝐗 (Sigma.mk j : N j → Σ j, N j)) {Z : Type}
    [TopologicalSpace Z] [SingularGXStructure 𝐆 𝐗 Z] {f : (Σ j, N j) → Z} (hf : ∀ j, IsAEMorphism 𝐆 𝐗 (fun x : N j => f ⟨j, x⟩))
    (ho : ∀ j, IsOpenEmbedding (fun x : N j => f ⟨j, x⟩)) : IsAEMorphism 𝐆 𝐗 f := by
  refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (Σ j, N j)).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Z).1
    (continuous_sigma fun j => (hf j).continuous) (isPortly_reg 𝐆 𝐗 (Σ j, N j)) ?_
  rintro ⟨j, x⟩ hx
  have hx' : x ∈ Reg 𝐆 𝐗 (N j) := (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding IsOpenEmbedding.sigmaMk (hm j) x).1 hx
  obtain ⟨c, hc, c', hc', h1, h2, g, hg⟩ := exists_charts (hf j) (ho j) hx'
  obtain ⟨d, hd, d', hd', h3, h4, k, hk⟩ := exists_charts (hm j) IsOpenEmbedding.sigmaMk hx'
  obtain ⟨l, hl⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (N j)).1.1.eventually_smul_eq hc hd h1 h3
  refine ⟨d', hd', c', hc', h4, h2, g * l⁻¹ * k⁻¹, ?_⟩
  rw [← (IsOpenEmbedding.sigmaMk (i := j) (σ := N)).map_nhds_eq, eventually_map]
  filter_upwards [hg, hk, hl] with y h5 h6 h7
  rw [h5, h6, h7]
  simp only [mul_smul, inv_smul_smul]

end Sigma

/-! ## 7. The filling exists -/

section Exists

variable {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] {ι : Type} {C : Causal.Causality B}

/-- **The cusps of a globally hyperbolic flat `B` can be filled** (`BTZ_1.tex:1242–1247`). -/
theorem exists_filling [Countable ι] (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (h0 : singType B 0 = ∅) (𝒯 : CuspFamily B ι) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (D : Causal.Causality M) (_ : Filling 𝒯 M), IsSpacetime D := by
  haveI := hC.t2
  haveI := hC.secondCountable
  have hsp : ∀ W : Opens Mod0, IsSpacetime (openCausality (modelCausality none) W) := fun W =>
    isSpacetime_opens (isSpacetime_model none) W ((modelCausality none).glues W)
  let N₀ : ι → Type := fun j => bluntTube (𝒯.a j) (𝒯.R j)
  let N₁ : ι → Type := fun j => tube (𝒯.a j) (𝒯.R j)
  letI : ∀ j, TopologicalSpace (N₀ j) := fun j => inferInstanceAs (TopologicalSpace (bluntTube (𝒯.a j) (𝒯.R j)))
  letI : ∀ j, TopologicalSpace (N₁ j) := fun j => inferInstanceAs (TopologicalSpace (tube (𝒯.a j) (𝒯.R j)))
  letI : ∀ j, SingularGXStructure 𝐆 𝐗 (N₀ j) := fun j => inferInstanceAs (SingularGXStructure 𝐆 𝐗 (bluntTube (𝒯.a j) (𝒯.R j)))
  letI : ∀ j, SingularGXStructure 𝐆 𝐗 (N₁ j) := fun j => inferInstanceAs (SingularGXStructure 𝐆 𝐗 (tube (𝒯.a j) (𝒯.R j)))
  haveI hT0 : ∀ j, T2Space (N₀ j) := fun j => (hsp (bluntTube (𝒯.a j) (𝒯.R j))).t2
  haveI hT1 : ∀ j, T2Space (N₁ j) := fun j => (hsp (tube (𝒯.a j) (𝒯.R j))).t2
  haveI hS0 : ∀ j, SecondCountableTopology (N₀ j) := fun j => (hsp (bluntTube (𝒯.a j) (𝒯.R j))).secondCountable
  haveI hS1 : ∀ j, SecondCountableTopology (N₁ j) := fun j => (hsp (tube (𝒯.a j) (𝒯.R j))).secondCountable
  obtain ⟨s₀, hE0, hm0⟩ := exists_sigmaStructure N₀ hT0 hS0 fun j => (hsp (bluntTube (𝒯.a j) (𝒯.R j))).isEManifold
  obtain ⟨s₁, hE1, hm1⟩ := exists_sigmaStructure N₁ hT1 hS1 fun j => (hsp (tube (𝒯.a j) (𝒯.R j))).isEManifold
  letI := s₀
  letI := s₁
  let M₀ : EGeZeroMfd.{0} := ⟨Σ j, N₀ j, hE0⟩
  let M₁ : EGeZeroMfd.{0} := ⟨Σ j, N₁ j, hE1⟩
  let M₂ : EGeZeroMfd.{0} := .ofSpacetime hC
  -- the inclusion of the blunt tubes in the tubes
  let inc : ∀ j, N₀ j → N₁ j := fun j x => ⟨x.1, bluntTube_le _ _ x.2⟩
  have hinc : ∀ j, IsOpenEmbedding (inc j) := fun j => EGeZeroExtensions.isOpenEmbedding_opensInclusion (bluntTube_le (𝒯.a j) (𝒯.R j))
  have hincm : ∀ j, IsAEMorphism 𝐆 𝐗 (inc j) := fun j => isAEMorphism_opensInclusion (bluntTube_le (𝒯.a j) (𝒯.R j))
  let i : M₀ → M₁ := Sigma.map id inc
  have hio : IsOpenEmbedding i := (Topology.isOpenEmbedding_sigmaMap injective_id).2 hinc
  have hia : IsAEMorphism 𝐆 𝐗 i := isAEMorphism_sigma hm0 (fun j => (hm1 j).comp (hincm j)) fun j => IsOpenEmbedding.sigmaMk.comp (hinc j)
  have hi : EGeZeroExtensions.IsBTZEmbedding i := by
    refine ⟨hio.isEmbedding, hia, ?_⟩
    rintro ⟨j, x⟩ hx
    refine (mem_sing_tube (hm1 j) IsOpenEmbedding.sigmaMk x).2 ?_
    by_contra h
    exact hx ⟨⟨j, x.1, x.2.1, (E0.rad_nonneg _).lt_of_ne' h, x.2.2⟩, rfl⟩
  let f : M₀ → M₂ := fun t => 𝒯.φ t.1 t.2
  have hφo : ∀ j, IsOpenEmbedding (𝒯.φ j) := fun j => EGeZeroExtensionCausality.isOpenEmbedding (hsp _) hC (𝒯.isAEMorphism j) (𝒯.injective j)
  have hfa : IsAEMorphism 𝐆 𝐗 f := isAEMorphism_sigma hm0 𝒯.isAEMorphism hφo
  have hfi : Injective f := by
    rintro ⟨j, x⟩ ⟨k, y⟩ h
    by_cases hjk : j = k
    · subst hjk; exact congrArg (Sigma.mk j) (𝒯.injective j h)
    · exact absurd ⟨y, h.symm⟩ (Set.disjoint_left.1 (𝒯.disjoint hjk) ⟨x, rfl⟩)
  have hf := EGeZeroExtensions.isEmbedding_iff_injective M₀.isEManifold M₂.isEManifold hfa
  have h0' : singType M₂ 0 = f '' singType M₀ 0 := by
    rw [show singType M₂ 0 = ∅ from h0]
    symm
    rw [image_eq_empty]
    refine eq_empty_of_forall_notMem fun x hx => ?_
    have := (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hfa (hf.2.2 hfi)).2 hx
    rw [show singType M₂ 0 = ∅ from h0] at this
    exact this
  obtain ⟨M₃, e, ⟨h1, h2⟩, h3⟩ := EGeZeroGluing.exists_glued hi (hf.1.2 hfi) hfa hC hG h0'
  obtain ⟨D, hD, -⟩ := M₃.existsUnique_isSpacetime
  refine ⟨M₃, inferInstance, inferInstance, D, ⟨e ∘ Causal.Gluing.ι₂ i f, h3, fun j x => e (Causal.Gluing.ι₁ i f ⟨j, x⟩), fun j => h2.comp (hm1 j),
    fun j => h1.comp IsOpenEmbedding.sigmaMk, fun j x => ?_, fun m => ?_⟩, hD⟩
  · exact congrArg e (Causal.Gluing.ι₁_j₁ (j₁ := i) (j₂ := f) ⟨j, x⟩)
  · obtain ⟨m, rfl⟩ := e.surjective m
    rcases Causal.Gluing.exists_ι m with ⟨⟨j, x⟩, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inr ⟨j, x, rfl⟩
    · exact Or.inl ⟨y, rfl⟩

/-- **Filling the cusps** (`BTZ_1.tex:1242–1247`). -/
theorem exists_fill [Countable ι] (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hreg : Reg 𝐆 𝐗 B = univ) (𝒯 : CuspFamily B ι) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (D : Causal.Causality M) (E : Filling 𝒯 M),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ range E.incl = Reg 𝐆 𝐗 M ∧ (ConnectedSpace M ↔ ConnectedSpace B) ∧
        ∃ L : ι ≃ HolonomyPrinted.SingLine M, ∀ j, (L j).1 = E.line j := by
  obtain ⟨M, _, _, D, E, hD⟩ := exists_filling hC hG (eq_empty_of_forall_notMem fun b hb => hb.1 (hreg ▸ mem_univ b)) 𝒯
  exact ⟨M, _, _, D, E, hD, E.globallyHyperbolic hC hG hreg hD, E.isEManifold hC hreg hD, E.range_incl_eq_reg hC hreg hD,
    EGeZeroExtensions.IsBTZEmbedding.connectedSpace_iff (M := .ofSpacetime hC) (N := .ofSpacetime hD) E.isBTZEmbedding, E.exists_lineEquiv hC hreg hD⟩

end Exists

/-! ## 8. The data for a quotient of an open set of `𝕄` -/

section Interface

/-- A map `φ` from a blunt tube is an a.e. morphism as soon as, read on `{r > 0}`, it is a local isometry. -/
theorem isAEMorphism_of_wrap {B : Type} [TopologicalSpace B] [SingularGXStructure 𝐆 𝐗 B] {a R : ℝ} {φ : bluntTube a R → B} {G : 𝐗 → B}
    (hG : ∀ P, 0 < rr P → ∀ h : wrap P ∈ bluntTube a R, LocIso G P ∧ φ ⟨wrap P, h⟩ = G P) : IsAEMorphism 𝐆 𝐗 φ := by
  have key : ∀ x : bluntTube a R, ContinuousAt φ x ∧ ∃ c ∈ aeAtlas 𝐆 𝐗 (bluntTube a R), ∃ c' ∈ aeAtlas 𝐆 𝐗 B, x ∈ c.source ∧ φ x ∈ c'.source ∧
      ∃ g : 𝐆, ∀ᶠ y in 𝓝 x, c' (φ y) = g • c y := fun x => by
    have hxr : 0 < rad (co (x : Mod0)) := x.2.2.1
    have hxR : (x : Mod0) ∈ Reg 𝐆 𝐗 Mod0 := mem_reg_iff0.2 fun h => hxr.ne' (E0.rad_eq_zero.2 h)
    set P₀ : 𝐗 := nullToMink (lift (co (x : Mod0)) (Complex.arg (co (x : Mod0)).2)) with hP₀
    have hwP : wrap P₀ = x := by rw [hP₀, wrap_dev (E0.polar_arg _), co.symm_apply_apply]
    have hr : 0 < rr P₀ := by rw [hP₀, rr, LinearEquiv.symm_apply_apply]; exact hxr
    obtain ⟨d, hd, hxd⟩ := mem_support.1 hxR
    obtain ⟨k, hk⟩ := wrap_chart hr hd (by rw [hwP]; exact hxd)
    let q : bluntTube a R → 𝐗 := fun y => k⁻¹ • d (y : Mod0)
    have hq0 : q x = P₀ := by
      show k⁻¹ • d (x : Mod0) = P₀
      rw [← hwP, hk.self_of_nhds, inv_smul_smul]
    have hqc : ContinuousAt q x := (continuous_const_smul k⁻¹).continuousAt.comp ((d.continuousAt hxd).comp continuous_subtype_val.continuousAt)
    have hqw : ∀ᶠ y in 𝓝 x, 0 < rr (q y) ∧ wrap (q y) = y := by
      have h1 : Tendsto q (𝓝 x) (𝓝 P₀) := by rw [← hq0]; exact hqc
      have h2 : ∀ᶠ Q in 𝓝 P₀, wrap Q ∈ d.source := (continuousAt_wrap hr).preimage_mem_nhds (d.open_source.mem_nhds (by rw [hwP]; exact hxd))
      have h3 : ∀ᶠ y in 𝓝 x, ((y : bluntTube a R) : Mod0) ∈ d.source := continuous_subtype_val.continuousAt.preimage_mem_nhds (d.open_source.mem_nhds hxd)
      filter_upwards [h1.eventually hk, h1.eventually h2, h3, h1.eventually ((isOpen_lt continuous_const continuous_rr).mem_nhds hr)] with y h4 h5 h6 h7
      exact ⟨h7, d.injOn h5 h6 (by rw [h4]; exact smul_inv_smul _ _)⟩
    have hφq : ∀ᶠ y in 𝓝 x, φ y = G (q y) := by
      filter_upwards [hqw] with y ⟨h1, h2⟩
      have h3 : wrap (q y) ∈ bluntTube a R := by rw [h2]; exact y.2
      rw [← (hG (q y) h1 h3).2]
      exact congrArg φ (Subtype.ext h2.symm)
    obtain ⟨hGc, c', hc', hPc, m, hm⟩ := (hG P₀ hr (by rw [hwP]; exact x.2)).1
    have hφx : φ x = G P₀ := by rw [hφq.self_of_nhds, hq0]
    obtain ⟨c, hc, d', hd', h1, h2, n, hn⟩ := exists_charts (isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) (bluntTube a R))
      (bluntTube a R).isOpen.isOpenEmbedding_subtypeVal (x := x) (by rw [reg_opensSingular]; exact hxR)
    obtain ⟨l, hl⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 Mod0).1.1.eventually_smul_eq hd' hd h2 hxd
    refine ⟨?_, c, hc, c', hc', h1, by rw [hφx]; exact hPc, m * k⁻¹ * l * n, ?_⟩
    · rw [ContinuousAt, hφx]
      refine Tendsto.congr' (hφq.mono fun y h => h.symm) ?_
      exact Tendsto.comp (show Tendsto G (𝓝 P₀) (𝓝 (G P₀)) from hGc) (by rw [← hq0]; exact hqc)
    · have h3 : ∀ᶠ y in 𝓝 x, c' (G (q y)) = m • q y := by
        have : Tendsto q (𝓝 x) (𝓝 P₀) := by rw [← hq0]; exact hqc
        exact this.eventually hm
      have h4 : ∀ᶠ y in 𝓝 x, d ((y : bluntTube a R) : Mod0) = l • d' y := continuous_subtype_val.continuousAt.eventually hl
      filter_upwards [hφq, h3, h4, hn] with y h5 h6 h7 h8
      have h8' : d' ((y : bluntTube a R) : Mod0) = n • c y := h8
      rw [h5, h6]
      show m • k⁻¹ • d ((y : bluntTube a R) : Mod0) = _
      rw [h7, h8']; simp only [mul_smul]
  exact isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (bluntTube a R)).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 B).1
    (continuous_iff_continuousAt.2 fun x => (key x).1) (isPortly_reg 𝐆 𝐗 (bluntTube a R)) fun x _ => (key x).2

variable {N : Type} [TopologicalSpace N] [ChartedSpace 𝐗 N] [HasGroupoid N (Causal.gxGroupoid 𝐆 𝐗)]

variable (N) in
/-- The charts of a flat manifold are an a.e. atlas. -/
theorem isAEAtlas_atlas : IsAEAtlas 𝐆 (atlas 𝐗 N) := by
  constructor
  · refine isGXAtlas_of_eventually fun e he e' he' x hx => ?_
    obtain ⟨g, O, hxO, -, hO⟩ := Causal.exists_smul_eq_of_mem_gxGroupoid (HasGroupoid.compatible (G := Causal.gxGroupoid 𝐆 𝐗) he he') hx.1 hx.2
    exact ⟨g, Filter.mem_of_superset (O.isOpen.mem_nhds hxO) hO⟩
  · have : support (atlas 𝐗 N) = univ := eq_univ_of_forall fun x => mem_support.2 ⟨chartAt 𝐗 x, chart_mem_atlas 𝐗 x, mem_chart_source 𝐗 x⟩
    rw [this]; exact isPortly_univ

variable (N) in
/-- **A flat manifold as a singular `𝕄`-manifold without singular point.** -/
@[reducible] noncomputable def flatStr : SingularGXStructure 𝐆 𝐗 N := ⟨_, (isAEAtlas_atlas N).isMaximalAEAtlas_maximalAEAtlas⟩

theorem mem_aeAtlas_flatStr {e : OpenPartialHomeomorph N 𝐗} (he : e ∈ atlas 𝐗 N) : letI := flatStr N; e ∈ aeAtlas 𝐆 𝐗 N :=
  (isAEAtlas_atlas N).subset_maximalAEAtlas he

variable (N) in
/-- It has no singular point. -/
theorem reg_flatStr : letI := flatStr N; Reg 𝐆 𝐗 N = univ :=
  letI := flatStr N
  eq_univ_of_forall fun x => mem_support.2 ⟨chartAt 𝐗 x, mem_aeAtlas_flatStr (chart_mem_atlas 𝐗 x), mem_chart_source 𝐗 x⟩

variable (N) in
/-- **A flat spacetime of lean-causal is a spacetime here, with the same causality.** -/
theorem isSpacetime_flatStr [T2Space N] [SecondCountableTopology N] : letI := flatStr N; IsSpacetime (Causal.Flat.flatCausality 2 N) := by
  letI := flatStr N
  let M : EGeZeroMfd.{0} := ⟨N, BTZType.isEManifold_of_sing_eq_empty (eq_empty_of_forall_notMem fun x hx => hx (reg_flatStr N ▸ mem_univ x)) _⟩
  obtain ⟨D, hD, -⟩ := M.existsUnique_isSpacetime
  have h := AbsMaxPrinted.eq_flatCausality_of_charted (N := N) (fun e he => mem_aeAtlas_flatStr he) hD
  exact h ▸ hD

/-- **The form in which a tube of a quotient is given**: `p : Ω → N` a local isometry from an open set of `𝕄` (the projection of `Causal.Flat.IsQuotientOf`),
`g ∈ Isom₀(𝕄)` that carries the line of `𝔼₀` to the line fixed by the parabolic isometry, and `φ` such that `φ(wrap P) = p(g P)`. Then `φ` is a morphism. -/
theorem isAEMorphism_of_quotient {Ω : Opens 𝐗} {p : Ω → N} (hp : Causal.Flat.IsLocalIsometry 2 p) (g : 𝐆) {a R : ℝ} {φ : bluntTube a R → N}
    (hφ : ∀ P, 0 < rr P → ∀ h : wrap P ∈ bluntTube a R, ∃ hΩ : g • P ∈ Ω, φ ⟨wrap P, h⟩ = p ⟨g • P, hΩ⟩) :
    letI := flatStr N; IsAEMorphism 𝐆 𝐗 φ := by
  classical
  letI := flatStr N
  by_cases hne : Nonempty (bluntTube a R)
  swap
  · haveI := not_nonempty_iff.1 hne
    exact isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (bluntTube a R)).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 N).1
      (continuous_of_const fun x => isEmptyElim x) (isPortly_reg 𝐆 𝐗 (bluntTube a R)) fun x => isEmptyElim x
  obtain ⟨x₀⟩ := hne
  refine isAEMorphism_of_wrap (G := fun P => if h : g • P ∈ Ω then p ⟨g • P, h⟩ else φ x₀) fun P hP h => ?_
  obtain ⟨hΩ, h1⟩ := hφ P hP h
  refine ⟨?_, by rw [h1, dif_pos hΩ]⟩
  obtain ⟨hpc, hp'⟩ := Causal.Flat.isLocalIsometry_iff_eventually.1 hp
  obtain ⟨m, hm⟩ := hp' ⟨g • P, hΩ⟩
  have hgc : ContinuousAt (fun Q : 𝐗 => g • Q) P := (continuous_const_smul g).continuousAt
  have hev : ∀ᶠ Q in 𝓝 P, g • Q ∈ Ω := hgc.preimage_mem_nhds (Ω.isOpen.mem_nhds hΩ)
  have key : ∀ {q : Ω → Prop}, (∀ᶠ y in 𝓝 (⟨g • P, hΩ⟩ : Ω), q y) → ∀ᶠ Q in 𝓝 P, ∀ h : g • Q ∈ Ω, q ⟨g • Q, h⟩ := fun {q} hq => by
    rw [nhds_subtype_eq_comap, eventually_comap] at hq
    filter_upwards [hgc.eventually hq] with Q hQ h using hQ _ rfl
  refine ⟨?_, chartAt 𝐗 (p ⟨g • P, hΩ⟩), mem_aeAtlas_flatStr (chart_mem_atlas 𝐗 _), by simp only [dif_pos hΩ]; exact mem_chart_source 𝐗 _, m * g, ?_⟩
  · simp only [ContinuousAt, dif_pos hΩ]
    rw [tendsto_nhds]
    intro S hS hPS
    filter_upwards [hev, key (hpc.continuousAt.preimage_mem_nhds (hS.mem_nhds hPS))] with Q h2 h3
    rw [mem_preimage, dif_pos h2]; exact h3 h2
  · filter_upwards [hev, key hm] with Q h2 h3
    rw [dif_pos h2, mul_smul]
    exact h3 h2

end Interface

/-! ## 9. Instances -/

section Instance

/-- The blunt tube is in the regular part of `𝔼₀`. -/
theorem bluntTube_le_regE0 (a R : ℝ) : bluntTube a R ≤ regE0 := fun _ h => mem_reg_iff0.2 fun h' => h.2.1.ne' (E0.rad_eq_zero.2 h')

theorem isSpacetime_regE0 : IsSpacetime (openCausality (modelCausality none) regE0) :=
  isSpacetime_opens (isSpacetime_model none) _ ((modelCausality none).glues _)

theorem reg_regE0 : Reg 𝐆 𝐗 regE0 = univ := by
  rw [reg_opensSingular]; exact eq_univ_of_forall fun x => x.2

/-- **One cusp**: `reg(𝔼₀)`, with the blunt tube `{0 < r < R, τ − r/2 > a}`. -/
noncomputable def oneCusp (a : ℝ) {R : ℝ} (hR : 0 < R) : CuspFamily regE0 Unit where
  a := fun _ => a
  R := fun _ => R
  R_pos := fun _ => hR
  φ := fun _ x => ⟨x.1, bluntTube_le_regE0 _ _ x.2⟩
  isAEMorphism := fun _ => isAEMorphism_opensInclusion (bluntTube_le_regE0 a R)
  injective := fun _ => (EGeZeroExtensions.isOpenEmbedding_opensInclusion (bluntTube_le_regE0 a R)).injective
  disjoint := fun i j h => absurd (Subsingleton.elim i j) h

attribute [local instance] sumStructure

/-- **Two cusps**: `reg(𝔼₀) ⊔ reg(𝔼₀)`. -/
noncomputable def twoCusps (a : ℝ) {R : ℝ} (hR : 0 < R) : CuspFamily (regE0 ⊕ regE0) Bool where
  a := fun _ => a
  R := fun _ => R
  R_pos := fun _ => hR
  φ := fun b x => cond b (Sum.inl ⟨x.1, bluntTube_le_regE0 _ _ x.2⟩) (Sum.inr ⟨x.1, bluntTube_le_regE0 _ _ x.2⟩)
  isAEMorphism := fun b => by
    cases b
    · exact isAEMorphism_inr.comp (isAEMorphism_opensInclusion (bluntTube_le_regE0 a R))
    · exact isAEMorphism_inl.comp (isAEMorphism_opensInclusion (bluntTube_le_regE0 a R))
  injective := fun b => by
    cases b
    · exact Sum.inr_injective.comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion (bluntTube_le_regE0 a R)).injective
    · exact Sum.inl_injective.comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion (bluntTube_le_regE0 a R)).injective
  disjoint := fun i j h => by
    cases i <;> cases j
    · exact absurd rfl h
    · exact Set.disjoint_left.2 (by rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; cases hy)
    · exact Set.disjoint_left.2 (by rintro _ ⟨x, rfl⟩ ⟨y, hy⟩; cases hy)
    · exact absurd rfl h

/-- The part `{r > 0} ∪ {τ > a}` of `𝔼₀`: all of it but the half-line `r = 0`, `τ ≤ a`. -/
def cutE0 (a R : ℝ) : Opens Mod0 := regE0 ⊔ tube a R

/-- **The filling of `reg(𝔼₀)` is that part of `𝔼₀`.** -/
noncomputable def fillingE0 (a : ℝ) {R : ℝ} (hR : 0 < R) : Filling (oneCusp a hR) (cutE0 a R) where
  incl := fun x => ⟨x, Or.inl x.2⟩
  isBTZEmbedding := by
    refine ⟨(EGeZeroExtensions.isOpenEmbedding_opensInclusion (le_sup_left : regE0 ≤ cutE0 a R)).isEmbedding,
      isAEMorphism_opensInclusion (le_sup_left : regE0 ≤ cutE0 a R), fun x hx => ?_⟩
    refine (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val (cutE0 a R))
      (cutE0 a R).isOpen.isOpenEmbedding_subtypeVal).1 ⟨fun h => hx ⟨⟨x, h⟩, rfl⟩, hasType_model none _⟩
  full := fun _ x => ⟨x, Or.inr x.2⟩
  full_isAEMorphism := fun _ => isAEMorphism_opensInclusion (le_sup_right : tube a R ≤ cutE0 a R)
  full_isOpenEmbedding := fun _ => EGeZeroExtensions.isOpenEmbedding_opensInclusion (le_sup_right : tube a R ≤ cutE0 a R)
  full_eq := fun _ _ => rfl
  cover := by
    rintro ⟨x, hx | hx⟩
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
    · exact Or.inr ⟨(), ⟨x, hx⟩, rfl⟩

/-- **An instance of the hypotheses of `exists_fill` with a connected `B`** and one cusp, the filling being an open part of `𝔼₀`. -/
theorem exists_instance_one (a : ℝ) {R : ℝ} (hR : 0 < R) : IsSpacetime (openCausality (modelCausality none) regE0) ∧
    (openCausality (modelCausality none) regE0).GloballyHyperbolic ∧ Reg 𝐆 𝐗 regE0 = univ ∧ ConnectedSpace regE0 ∧
    (openCausality (modelCausality none) (cutE0 a R)).GloballyHyperbolic ∧ cutE0 a R ≠ ⊤ ∧
      ∃ L : Unit ≃ HolonomyPrinted.SingLine (cutE0 a R), ∀ j, (L j).1 = (fillingE0 a hR).line j := by
  have h1 := isSpacetime_regE0
  have h2 : IsSpacetime (openCausality (modelCausality none) (cutE0 a R)) := isSpacetime_opens (isSpacetime_model none) _ ((modelCausality none).glues _)
  haveI : ConnectedSpace Mod0 := co.symm.surjective.connectedSpace co.symm.continuous
  refine ⟨h1, globallyHyperbolic_regE0, reg_regE0, isConnected_iff_connectedSpace.1 (isPortly_reg 𝐆 𝐗 Mod0).isConnected,
    (fillingE0 a hR).globallyHyperbolic h1 globallyHyperbolic_regE0 reg_regE0 h2, fun h => ?_, (fillingE0 a hR).exists_lineEquiv h1 reg_regE0 h2⟩
  have h3 : co.symm ((a, 0) : E0) ∈ cutE0 a R := h ▸ Opens.mem_top _
  have h4 : rad ((a, 0) : E0) = 0 := E0.rad_eq_zero.2 rfl
  rcases h3 with h3 | h3
  · have := mem_reg_iff0.1 h3
    rw [co.apply_symm_apply] at this; exact this rfl
  · have := h3.1
    rw [co.apply_symm_apply, fcoord, h4] at this
    have : a < a - 0 / 2 := this
    linarith

/-- **An instance with two cusps**, `B = reg(𝔼₀) ⊔ reg(𝔼₀)`: the filled manifold is globally hyperbolic and has exactly two BTZ lines. -/
theorem exists_instance_two (a : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (D : Causal.Causality M) (_ : Filling (twoCusps a hR) M),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ BTZType.IsEManifold M {0} ∧ Nonempty (Bool ≃ HolonomyPrinted.SingLine M) := by
  have h1 := isSpacetime_regE0
  have h2 := isSpacetime_sum h1 h1 (absolutelyMinimal_sum h1.4 h1.4)
  have h3 : Reg 𝐆 𝐗 (regE0 ⊕ regE0) = univ := eq_univ_of_forall fun x => by
    rcases x with x | x
    · exact (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding IsOpenEmbedding.inl isAEMorphism_inl x).2 (reg_regE0 ▸ mem_univ x)
    · exact (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding IsOpenEmbedding.inr isAEMorphism_inr x).2 (reg_regE0 ▸ mem_univ x)
  obtain ⟨M, _, _, D, E, hD, hG, hM, -, -, L, -⟩ :=
    exists_fill h2 (globallyHyperbolic_sum globallyHyperbolic_regE0 globallyHyperbolic_regE0) h3 (twoCusps a hR)
  exact ⟨M, _, _, D, E, hD, hG, hM, ⟨L⟩⟩

end Instance

end CuspFill
end GX

