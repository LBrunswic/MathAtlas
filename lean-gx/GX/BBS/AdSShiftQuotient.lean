import GX.BBS.AdSBTZMetric
import GX.BBS.AdSPhotonData
import GX.BBS.AdSTachyonSpace
import GX.BBS.CTCVertex

/-!
# Two quotients of a region of `ũAdS₃` by one construction (BBS § 3.7): for a light-like geodesic `c̃`, `E/⟨U_ζ⟩`, whose metric is formula (2) of [BTZ] with `M = 0`, `J = 0` on the whole quotient; and for a space-like `c̃`, the quotient of the region `{|t| < y₂}` by a boost, where every point is on a closed time-like curve

Target `T-bbs-ads-shift-quotients` (`roadmap/roadmap.toml`, kind `research`, no ledger label of its own). Source
`papers/bbs/legacy/labeled/colI_v1.tex`, § 3.7, l.1349–1358 and l.1450–1454. No label is marked. 0 `sorry`, standard axioms only.

> Now, instead of removing the intersection $V$ between the future of $S_1$ and the past of $S_2$, keep it and remove the
> other part (the main part!) of $\uAdS_3$. Glue its two boundary components $S_1$, $S_2$ by an AdS-isometry fixing $c$
> pointwise. (l.1352–1354) […] they are surrounded by CTC. (footnote, l.1358)
>
> when we glue the wedge $W$ between $P_1$ and $P_2$ we obtain a (static) extreme BTZ black-holes as described in \cite{BTZ}
> (l.1451–1452)

[BTZ] is Bañados, Teitelboim, Zanelli, arXiv:hep-th/9204099 v3; from `papers/bbs/references/btz1992/NOTE.md`, quote 1, its metric:

> formula (2) [r]: ds² = −N² dt² + N⁻² dr² + r² (N^φ dt + dφ)², with N²(r) = −M + r²/l² + J²/(4r²) and N^φ(r) = −J/(2r²); then
> PDF p.3: « with −∞ < t < ∞, 0 < r < ∞ and 0 ≤ φ ≤ 2π. »

## Main declarations (namespace `GX.ShiftQuotient`)

* **(0) The construction.** `Datum`: an open `U ⊆ ũAdS₃`, a one-parameter group `Φ_s` of isometries of `ũAdS₃` (`GX.IsAdsLift`) with
  `Φ_s U = U`, and `f`, continuous on `U`, with `f (Φ_s w) = f w + s`. For `ζ ≠ 0`, `ℤ` acts on `U` (`Datum.Dom ζ`) by `n • w = Φ_{nζ} w`;
  **`construction_printed`**: the hypotheses of the quotient, both halves of proper discontinuity, `Datum.quot` regular and Hausdorff,
  the class map a local isomorphism, and the slice `{a < f ≤ a + |ζ|}` meets each orbit once. Tools: the class map read in a chart
  (`Datum.exists_chart_orbitMk_eq`), the metric in coordinates (`Datum.metric_of_lift`), coordinates `(σ, f)` (`Datum.Coord`) and
  `U/⟨Φ_ζ⟩ ≃ₜ S × ℝ/ζℤ` (`Datum.Coord.orbitsHomeo`), the orbits as closed time-like curves (`Datum.isClosedCurve_orbit`).
* **(1) Light-like: `photon`**, `U = E = I⁺(c̃) ∩ I⁻(c̃₊)`, `Φ = GX.adsPhotonU`, `f = a = y₂/n`, `n = t − y₁`. **`photon_printed`**: `π(E) = {n > 0}`;
  `W ∪ P₂` meets each orbit once; `E/⟨U_ζ⟩ ≃ₜ (ℝ × ]0, ∞[) × ℝ/ζℤ`; the coordinates `Θ = photonChart`, a homeomorphism of
  `{r > 0} ⊆ ℝ × ℝ × ℝ/2πℤ` onto the whole quotient, with `x₀ = rτ`, `n = 2πr/|ζ|`, `a = ζφ/2π`; the metric is `GX.btzMetric 0 0 1 r`, that is
  `−r² dτ² + dr²/r² + r² dφ²`, at every point, for every `ζ ≠ 0`. `∂_τ` is time-like everywhere (`kTime_photonPsi`); the translations of
  `φ` are the `U_s` (`adsPhotonGamma_photonPsi`).
* **(2) Misner: `misner`**, `U = {|θ| < π/2, |t| < y₂}`, `Φ = GX.adsBoost`, `f = ½ log((y₂ + t)/(y₂ − t))`. **`misner_printed`**: `U` is a side of the
  complement of `I⁺(c̃) ∪ I⁻(c̃)`; the half-planes `S_a = {f = a}` have boundary `c̃` and the region between two of them is
  `V = I⁺(S₁) ∩ I⁻(S₂)` (**`misnerWedge_eq`**); `V ∪ S₂` meets each orbit once; `U/⟨Φ_ζ⟩ ≃ₜ {x₀ > √(1 + y₁²)} × ℝ/ζℤ`; and
  `s ↦ [Φ_{s|ζ|} w]` is a closed time-like curve (`GX.SingularChartStructure.IsClosedCurve (KLt (−1))`), of length `|ζ| √(y₂² − t²)`.
* **The third case: `static`**, `E` for the space-like `c̃` with the boosts, is a datum of (0), with the action of `GX.adsBTZ`
  (`static_pt_smul`).
* **Instances** `photon_instance`, `misner_instance`, `ζ = 1`.

## Hypothesis checklist

| BBS | here |
|---|---|
| `c` (l.1351, l.1409) | ⚠ the light-like geodesic of record in (1), the space-like one in (2): SCOPE (c) |
| « two space-like half-planes with common boundary » `c` (l.1351), `S₂` in the future of `S₁` | ⚠ `S_{a₁}`, `S_{a₂}`, `a₁ < a₂`, on the side `y₂ > 0`. That no two points of one of them are causally related is `GX.SpacelikeWedge.halfPlane_acausal` (`GX.BBS.AdSTachyonSpacelikeWedge`). Not stated: that their planes are space-like (by hand: `(0, cosh a, 0, sinh a)`, of square `−1`, is normal to the plane of `S_a`), and that there are no other pairs on this side |
| « an AdS-isometry fixing `c` pointwise » (l.1354) | ✓ the boost `Φ_{a₂−a₁}` carrying `S₁` onto `S₂` |
| « the wedge `W` between `P₁` and `P₂` » (l.1451) | ⚠ `GX.adsLineWedge`; `W ∪ P₂` is a fundamental domain of `⟨U_{a₂−a₁}⟩`; the glued space is in `GX.BBS.AdSWedgeGlue`, SCOPE (a) |
| « (static) extreme BTZ black-holes » (l.1452) | ⚠ reading: formula (2) of [BTZ] with `M = 0`, `J = 0`, `l = 1`: SCOPE (b) |
| « surrounded by CTC » (l.1358) | ⚠ in the quotient `U/⟨Φ_ζ⟩`: every point of it is on a closed time-like curve; that it is the glued spacetime less `c` is `GX.WedgeGlue.misner_glue_printed` (`GX.BBS.AdSWedgeGlue`), SCOPE (a) |

## SCOPE (disclosed)

* **(a) Not here.** The lines `c`, `c₊` and the singular structures of the two glued spacetimes; the sentence « contains a space-like line of
  degree `0` » (l.1355), whose degree is a matter of the link of `c` (these are in `GX.BBS.AdSMisnerSingular` for `V`, `GX.BBS.AdSExtremeSingular` for `W`); the comparison of the glued
  `W ∪ P₁ ∪ P₂` and `V ∪ S₁ ∪ S₂` with the quotients: what is proved here is that the gluing isometry generates the group and that `W ∪ P₂`,
  `V ∪ S₂` meet each orbit once. That the closures of `W` and of `V`, glued, less the lines, are the quotients is in
  `GX.BBS.AdSWedgeGlue` (`GX.WedgeGlue.photon_glue_printed`, `GX.WedgeGlue.misner_glue_printed`); for the space-like wedge it is
  `GX.BBS.AdSBTZRegularPart`. Of l.1395–1449 nothing is here: `c₊` as a limit, `D`, the degree `2`, the signs (no sign convention is used
  in this file), the cut along `L⁺`.
* **(b) The mass.** `M = 0`, `J = 0` is the only case of formula (2) with `J = 0` and `|J| = Ml`, « the extreme case » of [BTZ] (PDF p.3). It is
  formula (4) of [BTZ] (PDF p.4), which calls it « the vacuum state », the limit `M → 0` of its black holes: a horizon needs `M > 0`,
  `|J| ≤ Ml` (formula (3)), and here `N² = r²` has no zero on `r > 0`. The rotating extreme ones, `|J| = Ml`, `M > 0`, are not here. « The metric is formula (2) » says: in every chart `e` of the structure, with values in
  `X₋₁ ⊂ ℝ⁴`, `(τ, r, φ) ↦ e (Θ(τ, r, φ mod 2π))` is differentiable and `kMetric (−1)` of its derivative is formula (2), as in
  `GX.BBS.AdSBTZMetric`. With the coordinates chosen, `−∂_τ` is future; (2) is invariant under `τ ↦ −τ`.
* **(c) Normalisation.** Everything is at the geodesics of record `GX.adsPhotonGeod` and `GX.adsInstLift`. Isometries carry them to every
  light-like, resp. space-like, geodesic (`GX.isAdsLightlikeGeod_iff_exists_lift`, `GX.adsGeneralData_printed`); the quotients for a general `c`
  are not stated here; for every light-like `c`, `GX.WedgeGlue.lineDatum` (`GX.BBS.AdSWedgeGlue`) is the datum.
* **(d) Closed curves** are those of `GX.BBS.CTCVertex`, for κ-structures, `R = KLt (−1)`. The length is the integral of `√(−⟨v, v⟩)`, `v` the velocity
  of the lift in `X₋₁`.
* **(e) The third case** is not carried further: the results for it are in `GX.BBS.AdSBTZQuotient`, `GX.BBS.AdSBTZTopology`, `GX.BBS.AdSBTZMetric`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; `existsUnique_add_zsmul_mem_Ioc`,
`AddCircle.homeomorphAddCircle`, `AddCircle.homeomorphCircle`.
-/

noncomputable section

open Set Filter Topology TopologicalSpace Real

namespace GX

open AdSCover

namespace ShiftQuotient

/-! ## 1. The construction: a one-parameter group of isometries of an open set, and a function it shifts -/

/-- **The data of the construction**: an open set `U` of `ũAdS₃`, a one-parameter group `Φ_s` of
isometries of `ũAdS₃` (lifts of elements `γ_s` of `G₋₁`) that preserve `U`, and a function `f`, continuous on `U`, with
`f (Φ_s w) = f w + s`. -/
structure Datum where
  /-- the open set -/
  U : Opens (AdSCover 2)
  /-- the elements of `G₋₁` -/
  γ : ℝ → kGroup (-1) 2
  /-- the isometries of `ũAdS₃` -/
  Φ : ℝ → AdSCover 2 ≃ₜ AdSCover 2
  /-- the function shifted by the group -/
  f : AdSCover 2 → ℝ
  lift : ∀ s, IsAdsLift (γ s) (Φ s)
  add : ∀ s t w, Φ (s + t) w = Φ s (Φ t w)
  image : ∀ s, Φ s '' (U : Set (AdSCover 2)) = U
  cont : ContinuousOn f U
  shift : ∀ s, ∀ w ∈ U, f (Φ s w) = f w + s

namespace Datum

variable (D : Datum) {ζ : ℝ}

theorem zero (w : AdSCover 2) : D.Φ 0 w = w := by
  have h := D.add 0 0 w
  rw [add_zero] at h
  exact ((D.Φ 0).injective h).symm

theorem mem (s : ℝ) {w : AdSCover 2} (hw : w ∈ D.U) : D.Φ s w ∈ D.U := by
  have : D.Φ s w ∈ D.Φ s '' (D.U : Set (AdSCover 2)) := mem_image_of_mem _ hw
  rw [D.image s] at this; exact this

/-- **`U` with the action of `⟨Φ_ζ⟩`**: the subtype `U`, under a name depending on `ζ`. -/
def Dom (_ζ : ℝ) : Type := D.U

variable {D}

namespace Dom

instance : TopologicalSpace (D.Dom ζ) := inferInstanceAs (TopologicalSpace D.U)

/-- The point of `ũAdS₃`. -/
def pt (w : D.Dom ζ) : AdSCover 2 := (show D.U from w).1

theorem pt_mem (w : D.Dom ζ) : w.pt ∈ D.U := (show D.U from w).2

/-- The point of `U` as a point of `Dom ζ`. -/
def mk (w : AdSCover 2) (h : w ∈ D.U) : D.Dom ζ := (⟨w, h⟩ : D.U)

@[simp] theorem pt_mk (w : AdSCover 2) (h : w ∈ D.U) : (mk w h : D.Dom ζ).pt = w := rfl

theorem ext {v w : D.Dom ζ} (h : v.pt = w.pt) : v = w := Subtype.ext (p := fun z => z ∈ D.U) h

theorem continuous_pt : Continuous (pt (D := D) (ζ := ζ)) := continuous_subtype_val

theorem continuous_mk {α : Type*} [TopologicalSpace α] {g : α → AdSCover 2} (hg : Continuous g)
    (h : ∀ a, g a ∈ D.U) : Continuous fun a => (mk (g a) (h a) : D.Dom ζ) := hg.subtype_mk h

end Dom

open Dom

/-- **`ℤ` acting on `U` by `n • w = Φ_{nζ} w`.** -/
instance action (ζ : ℝ) : MulAction (Multiplicative ℤ) (D.Dom ζ) where
  smul n w := Dom.mk (D.Φ (n.toAdd * ζ) w.pt) (D.mem _ w.pt_mem)
  one_smul w := by
    apply Dom.ext
    change D.Φ ((Multiplicative.toAdd (1 : Multiplicative ℤ) : ℤ) * ζ) w.pt = w.pt
    simp only [toAdd_one, Int.cast_zero, zero_mul, D.zero]
  mul_smul a b w := by
    apply Dom.ext
    change D.Φ ((Multiplicative.toAdd (a * b) : ℤ) * ζ) w.pt = D.Φ (a.toAdd * ζ) (D.Φ (b.toAdd * ζ) w.pt)
    rw [← D.add, toAdd_mul]; push_cast; ring_nf

theorem pt_smul (n : Multiplicative ℤ) (w : D.Dom ζ) : (n • w).pt = D.Φ (n.toAdd * ζ) w.pt := rfl

instance continuousConstSMul (ζ : ℝ) : ContinuousConstSMul (Multiplicative ℤ) (D.Dom ζ) :=
  ⟨fun _ => Dom.continuous_mk ((D.Φ _).continuous.comp Dom.continuous_pt) _⟩

theorem f_smul (n : Multiplicative ℤ) (w : D.Dom ζ) : D.f (n • w).pt = D.f w.pt + n.toAdd * ζ :=
  D.shift _ _ w.pt_mem

theorem continuous_f : Continuous fun w : D.Dom ζ => D.f w.pt :=
  D.cont.comp_continuous Dom.continuous_pt fun w => w.pt_mem

variable (D) in
/-- **`U` as a regular singular κ-structure at `κ = −1`**: `ũAdS₃` restricted to `U`. -/
def str (ζ : ℝ) : SingularKStructure (-1) (D.Dom ζ) := adsCoverStructure.restrictOpens D.U

@[simp] theorem str_sing : (D.str ζ).sing = ∅ := rfl

/-- **Every `Φ_{nζ}` is an isomorphism of `U`.** -/
theorem isIso_str_smul (n : Multiplicative ℤ) : (D.str ζ).IsIso (D.str ζ)
    (Homeomorph.smul n : D.Dom ζ ≃ₜ D.Dom ζ).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => Iff.rfl, fun x _ _ e he hxe e' he' hxe' => ?_⟩
  obtain ⟨u, hu, h, rfl⟩ := he
  obtain ⟨u', hu', h', rfl⟩ := he'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hxe hxe'
  change x.pt ∈ u.source at hxe
  change D.Φ (n.toAdd * ζ) x.pt ∈ u'.source at hxe'
  obtain ⟨g, hg⟩ := (D.lift (n.toAdd * ζ)).isIso.2 x.pt trivial (notMem_empty _) u hu hxe u' hu' hxe'
  exact ⟨g, Dom.continuous_pt.continuousAt.eventually hg⟩

/-- **`⟨Φ_ζ⟩` acts freely on `U`**, `ζ ≠ 0`. -/
theorem free (hζ : ζ ≠ 0) (n : Multiplicative ℤ) (x : D.Dom ζ) (h : n • x = x) : n = 1 := by
  have h1 := f_smul n x
  rw [h] at h1
  have h3 : ((n.toAdd : ℤ) : ℝ) = 0 := (mul_eq_zero.1 (by linarith : (n.toAdd : ℝ) * ζ = 0)).resolve_right hζ
  exact toAdd_eq_zero.1 (by exact_mod_cast h3)

/-- Two integers with `|(m − n) ζ| < |ζ|` are equal. -/
theorem int_eq_of_abs_lt (hζ : ζ ≠ 0) {m n : ℤ} (h : |(m : ℝ) * ζ - n * ζ| < |ζ|) : m = n := by
  rw [← sub_mul, abs_mul] at h
  have h2 : |((m - n : ℤ) : ℝ)| < 1 := by
    push_cast
    by_contra hc; have := not_lt.1 hc; nlinarith [abs_pos.2 hζ]
  have h3 : |m - n| < 1 := by exact_mod_cast h2
  rw [abs_lt] at h3; omega

/-- **`⟨Φ_ζ⟩` acts properly discontinuously on `U`**, `ζ ≠ 0`, in gx's sense (both halves). -/
theorem isProperlyDiscontinuous (hζ : ζ ≠ 0) :
    IsProperlyDiscontinuous (Multiplicative ℤ) (D.Dom ζ) := by
  have hζ' : 0 < |ζ| := abs_pos.2 hζ
  have hW : ∀ x : D.Dom ζ, {w : D.Dom ζ | |D.f w.pt - D.f x.pt| < |ζ| / 4} ∈ 𝓝 x := fun x =>
    (isOpen_lt (continuous_f.sub continuous_const).abs continuous_const).mem_nhds (by simp [hζ'])
  constructor
  · refine fun x => ⟨_, hW x, fun γ hγ => ?_⟩
    obtain ⟨_, ⟨z, hz, rfl⟩, hγz⟩ := hγ
    simp only [mem_setOf_eq, f_smul] at hz hγz
    have h1 : γ.toAdd = 0 := int_eq_of_abs_lt hζ (by
      rw [abs_lt] at hz hγz
      rw [Int.cast_zero, zero_mul, sub_zero, abs_lt]; constructor <;> linarith [hz.1, hz.2, hγz.1, hγz.2])
    rw [toAdd_eq_zero.1 h1, one_smul]
  · intro x y hxy
    haveI : T2Space (D.Dom ζ) := inferInstanceAs (T2Space D.U)
    by_cases h : ∃ n : Multiplicative ℤ, |D.f x.pt + n.toAdd * ζ - D.f y.pt| < |ζ| / 2
    · obtain ⟨n, hn⟩ := h
      obtain ⟨A, B, hA, hB, hAx, hBy, hAB⟩ := t2_separation (hxy n)
      refine ⟨_, inter_mem (hW x) ((continuous_const_smul n).continuousAt.preimage_mem_nhds
        (hA.mem_nhds hAx)), _, inter_mem (hW y) (hB.mem_nhds hBy), fun m => ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨z, ⟨hz, hzA⟩, rfl⟩ ⟨hmz, hmB⟩
      simp only [mem_setOf_eq, f_smul] at hz hmz
      have h1 : m.toAdd = n.toAdd := int_eq_of_abs_lt hζ (by
        rw [abs_lt] at hz hmz hn ⊢; constructor <;> linarith [hz.1, hz.2, hmz.1, hmz.2, hn.1, hn.2])
      have h2 : m = n := h1
      subst h2
      exact Set.disjoint_left.1 hAB hzA hmB
    · push Not at h
      refine ⟨_, hW x, _, hW y, fun m => ?_⟩
      rw [Set.disjoint_left]
      rintro _ ⟨z, hz, rfl⟩ hmz
      simp only [mem_setOf_eq, f_smul] at hz hmz
      have h1 := h m
      have h2 : |D.f x.pt + m.toAdd * ζ - D.f y.pt| < |ζ| / 2 := by
        rw [abs_lt] at hz hmz ⊢; constructor <;> linarith [hz.1, hz.2, hmz.1, hmz.2]
      linarith

/-- **The hypotheses of the quotient hold for `U` and `⟨Φ_ζ⟩`**, `ζ ≠ 0`. -/
theorem isQuotientAction (hζ : ζ ≠ 0) : (D.str ζ).IsQuotientAction (Multiplicative ℤ) :=
  ⟨isIso_str_smul, (isProperlyDiscontinuous hζ).exists_nhds, fun x _ γ hγ => free hζ γ x hγ⟩

variable (D) in
/-- **The quotient `U/⟨Φ_ζ⟩`**, `ζ ≠ 0`, a singular κ-structure at `κ = −1` on the orbit space. -/
def quot (hζ : ζ ≠ 0) : SingularKStructure (-1) (Orbits (Multiplicative ℤ) (D.Dom ζ)) :=
  (D.str ζ).quotient (Multiplicative ℤ) (isQuotientAction hζ)

/-- **`U/⟨Φ_ζ⟩` is regular.** -/
@[simp] theorem quot_sing (hζ : ζ ≠ 0) : (D.quot hζ).sing = ∅ := by simp [quot]

/-- **`U/⟨Φ_ζ⟩` is Hausdorff.** -/
theorem t2Space_quot (hζ : ζ ≠ 0) : T2Space (Orbits (Multiplicative ℤ) (D.Dom ζ)) :=
  (isProperlyDiscontinuous hζ).t2Space

/-- **`orbitMk : U → U/⟨Φ_ζ⟩` is a local isomorphism at every point.** -/
theorem exists_isIso_quot (hζ : ζ ≠ 0) (x : D.Dom ζ) :
    ∃ ψ : OpenPartialHomeomorph (D.Dom ζ) (Orbits (Multiplicative ℤ) (D.Dom ζ)),
      x ∈ ψ.source ∧ (ψ : D.Dom ζ → _) = orbitMk (Multiplicative ℤ) ∧
      (D.str ζ).IsIso (D.quot hζ) ψ :=
  SingularChartStructure.exists_isIso_quotient_of_free (isQuotientAction hζ) (free hζ) x

/-- **The slice `{a < f ≤ a + |ζ|}` meets each orbit once**, `ζ ≠ 0`. -/
theorem existsUnique_smul_mem (hζ : ζ ≠ 0) (a : ℝ) (w : D.Dom ζ) :
    ∃! n : Multiplicative ℤ, D.f (n • w).pt ∈ Ioc a (a + |ζ|) := by
  obtain ⟨n, hn, hu⟩ := existsUnique_add_zsmul_mem_Ioc (abs_pos.2 hζ) (D.f w.pt) a
  simp only [zsmul_eq_mul] at hn hu
  rcases abs_choice ζ with h | h <;> rw [h] at hn hu ⊢
  · refine ⟨Multiplicative.ofAdd n, by simpa only [f_smul, toAdd_ofAdd] using hn, fun m hm => ?_⟩
    exact hu m.toAdd (by simpa only [f_smul] using hm)
  · refine ⟨Multiplicative.ofAdd (-n), ?_, fun m hm => ?_⟩
    · simp only [f_smul, toAdd_ofAdd, Int.cast_neg]
      rwa [neg_mul, ← mul_neg]
    · have := hu (-m.toAdd) (by
        simp only [f_smul] at hm
        simp only [Int.cast_neg]
        rwa [neg_mul_neg])
      rw [← this, neg_neg]; rfl

/-- **In every chart of the quotient, near each point, the class map is `π` up to an element of `G₋₁`.** -/
theorem exists_chart_orbitMk_eq (hζ : ζ ≠ 0) (w : D.Dom ζ)
    {e : OpenPartialHomeomorph (Orbits (Multiplicative ℤ) (D.Dom ζ)) (kModel (-1) 2)}
    (he : e ∈ (D.quot hζ).atlas) (hw : orbitMk (Multiplicative ℤ) w ∈ e.source) :
    ∃ g : kGroup (-1) 2, ∀ᶠ y in 𝓝 w, orbitMk (Multiplicative ℤ) y ∈ e.source ∧
      e (orbitMk (Multiplicative ℤ) y) = g • adsCover y.pt := by
  obtain ⟨ψ, h1, h2, h3⟩ := exists_isIso_quot hζ w
  obtain ⟨u', hu', hwu'⟩ := (D.str ζ).exists_chart (x := w) (by simp)
  obtain ⟨g, hg⟩ := h3.2 w h1 (by simp) u' hu' hwu' e he (by rw [h2]; exact hw)
  obtain ⟨u, hu, h, rfl⟩ := hu'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hwu'
  change w.pt ∈ u.source at hwu'
  have hu1 : u ∈ gxPullbackAtlas (kGroup (-1) 2) (kModel (-1) 2) (adsCover (d := 2)) := by
    rw [← maximalAtlas_adsCover]; exact hu
  obtain ⟨g₁, hg₁⟩ := hu1 w.pt hwu'
  simp only [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id_eq] at hg₁
  have e₁ : ∀ᶠ y in 𝓝 w, adsCover y.pt = g₁ • u y.pt := Dom.continuous_pt.continuousAt.eventually hg₁
  have e₂ : ∀ᶠ y in 𝓝 w, orbitMk (Multiplicative ℤ) y ∈ e.source :=
    continuous_quot_mk.continuousAt.eventually (e.open_source.mem_nhds hw)
  refine ⟨g * g₁⁻¹, (hg.and (e₁.and e₂)).mono fun y ⟨a1, a2, a3⟩ => ⟨a3, ?_⟩⟩
  rw [h2] at a1
  rw [a1, a2, mul_smul, inv_smul_smul]
  rfl

/-- **The metric of the quotient, in coordinates**: if `L` is continuous at `p` and lifts, near `p`, a map `Ψ` differentiable at
`p` and tangent to `X₋₁` there, then in every chart `e` of the quotient the map `q ↦ e [L q]` is differentiable at `p`, and its derivative
has the same `kMetric` as that of `Ψ`. -/
theorem metric_of_lift (hζ : ζ ≠ 0) {L : ℝ × ℝ × ℝ → D.Dom ζ} {Ψ : ℝ × ℝ × ℝ → KAmb 2} {p : ℝ × ℝ × ℝ}
    (hL : ContinuousAt L p) (hLΨ : ∀ᶠ q in 𝓝 p, (adsCover (L q).pt : KAmb 2) = Ψ q)
    (hd : DifferentiableAt ℝ Ψ p) (ht : ∀ v, kPolar (-1) (Ψ p) (fderiv ℝ Ψ p v) = 0)
    {e : OpenPartialHomeomorph (Orbits (Multiplicative ℤ) (D.Dom ζ)) (kModel (-1) 2)}
    (he : e ∈ (D.quot hζ).atlas) (hs : orbitMk (Multiplicative ℤ) (L p) ∈ e.source) :
    DifferentiableAt ℝ (fun q => (e (orbitMk (Multiplicative ℤ) (L q)) : KAmb 2)) p ∧
      ∀ v, kMetric (-1) (fderiv ℝ (fun q => (e (orbitMk (Multiplicative ℤ) (L q)) : KAmb 2)) p v) =
        kMetric (-1) (fderiv ℝ Ψ p v) := by
  obtain ⟨g, hg⟩ := exists_chart_orbitMk_eq hζ (L p) he hs
  let G : KAmb 2 →L[ℝ] KAmb 2 :=
    LinearMap.toContinuousLinearMap ((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)
  have hev : (fun q => (e (orbitMk (Multiplicative ℤ) (L q)) : KAmb 2)) =ᶠ[𝓝 p] fun q => G (Ψ q) := by
    filter_upwards [hL.eventually hg, hLΨ] with q h1 h2
    rw [h1.2, ← h2]; rfl
  have h1 := (G.hasFDerivAt.comp p hd.hasFDerivAt).congr_of_eventuallyEq hev
  refine ⟨h1.differentiableAt, fun v => ?_⟩
  have hp : Ψ p ∈ kModel (-1) 2 := by rw [← hLΨ.self_of_nhds]; exact (adsCover _).2
  rw [← (mem_kGroup_iff.1 g.2).2.1 _ hp _ (ht v)]
  exact congrArg (fun T : ℝ × ℝ × ℝ →L[ℝ] KAmb 2 => kMetric (-1) (T v)) h1.fderiv

/-! ### Coordinates `(σ, f)` on `U`, and the space of the quotient -/

variable (D) in
/-- **Coordinates adapted to the group**: a homeomorphism `U ≃ₜ S × ℝ` whose second coordinate is `f` and whose first is constant
on the orbits. -/
structure Coord (S : Type*) [TopologicalSpace S] where
  /-- the homeomorphism -/
  homeo : D.U ≃ₜ S × ℝ
  snd : ∀ w, (homeo w).2 = D.f w
  fst : ∀ s (w : D.U), (homeo ⟨D.Φ s w, D.mem s w.2⟩).1 = (homeo w).1

namespace Coord

variable {S : Type*} [TopologicalSpace S] (H : D.Coord S)

/-- The coordinates on `Dom ζ`. -/
def dom (ζ : ℝ) : D.Dom ζ ≃ₜ S × ℝ := H.homeo

theorem dom_snd (w : D.Dom ζ) : (H.dom ζ w).2 = D.f w.pt := H.snd w

/-- **`Φ_s` is the translation by `s`** on the factor `ℝ`. -/
theorem dom_flow (s : ℝ) (w : D.Dom ζ) :
    H.dom ζ (Dom.mk (D.Φ s w.pt) (D.mem s w.pt_mem)) = ((H.dom ζ w).1, (H.dom ζ w).2 + s) :=
  Prod.ext (H.fst s w) (by rw [dom_snd, dom_snd]; exact D.shift s _ w.pt_mem)

theorem dom_smul (n : Multiplicative ℤ) (w : D.Dom ζ) :
    H.dom ζ (n • w) = ((H.dom ζ w).1, (H.dom ζ w).2 + n.toAdd * ζ) := H.dom_flow _ w

include H in
/-- The orbits of the group are continuous curves. -/
theorem continuous_flow (w : D.Dom ζ) :
    Continuous fun s : ℝ => (Dom.mk (D.Φ s w.pt) (D.mem s w.pt_mem) : D.Dom ζ) := by
  have : (fun s : ℝ => (Dom.mk (D.Φ s w.pt) (D.mem s w.pt_mem) : D.Dom ζ)) =
      fun s => (H.dom ζ).symm ((H.dom ζ w).1, (H.dom ζ w).2 + s) := by
    funext s; rw [← H.dom_flow, Homeomorph.symm_apply_apply]
  rw [this]
  exact (H.dom ζ).symm.continuous.comp (by fun_prop)

/-- `w ↦ (σ, f mod ζ)`. -/
def orbitsAux (ζ : ℝ) (w : D.Dom ζ) : S × AddCircle ζ := ((H.dom ζ w).1, ((H.dom ζ w).2 : AddCircle ζ))

theorem orbitsAux_smul (n : Multiplicative ℤ) (w : D.Dom ζ) : H.orbitsAux ζ (n • w) = H.orbitsAux ζ w := by
  unfold orbitsAux
  rw [dom_smul]
  refine Prod.ext rfl (QuotientAddGroup.eq_iff_sub_mem.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n.toAdd, ?_⟩))
  simp [zsmul_eq_mul]

/-- The induced map on the orbit space. -/
def orbitsFun (ζ : ℝ) : Orbits (Multiplicative ℤ) (D.Dom ζ) → S × AddCircle ζ :=
  Quotient.lift (H.orbitsAux ζ) fun a b h => by
    obtain ⟨n, hn⟩ := h
    rw [← hn, orbitsAux_smul]

theorem orbitsFun_injective : Function.Injective (H.orbitsFun ζ) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change H.orbitsAux ζ x = H.orbitsAux ζ y at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq_iff_sub_mem.1 h2)
  apply Quotient.sound
  refine ⟨Multiplicative.ofAdd k, (H.dom ζ).injective ?_⟩
  rw [dom_smul]
  refine Prod.ext h1.symm ?_
  simp only [toAdd_ofAdd]
  rw [zsmul_eq_mul] at hk
  linarith

theorem orbitsFun_surjective : Function.Surjective (H.orbitsFun ζ) := by
  rintro ⟨s, θ⟩
  obtain ⟨φ, rfl⟩ := QuotientAddGroup.mk_surjective θ
  refine ⟨orbitMk _ ((H.dom ζ).symm (s, φ)), ?_⟩
  change H.orbitsAux ζ _ = _
  simp [orbitsAux]

theorem isOpenMap_orbitsFun : IsOpenMap (H.orbitsFun ζ) := by
  intro V hV
  have h : H.orbitsFun ζ '' V = Prod.map id ((↑) : ℝ → AddCircle ζ) ''
      (H.dom ζ '' (orbitMk (Multiplicative ℤ) ⁻¹' V)) := by
    rw [image_image]
    ext p
    constructor
    · rintro ⟨o, ho, rfl⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep o
      exact ⟨w, ho, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact ⟨orbitMk _ w, hw, rfl⟩
  rw [h]
  exact (IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe) _
    ((H.dom ζ).isOpenMap _ (hV.preimage continuous_quot_mk))

/-- **`U/⟨Φ_ζ⟩ ≃ₜ S × ℝ/ζℤ`**, `[w] ↦ (σ, f mod ζ)`. -/
def orbitsHomeo (ζ : ℝ) : Orbits (Multiplicative ℤ) (D.Dom ζ) ≃ₜ S × AddCircle ζ :=
  (Equiv.ofBijective _ ⟨H.orbitsFun_injective, H.orbitsFun_surjective⟩).toHomeomorphOfContinuousOpen
    (Continuous.quotient_lift ((H.dom ζ).continuous.fst.prodMk
      (continuous_quot_mk.comp (H.dom ζ).continuous.snd)) _) H.isOpenMap_orbitsFun

theorem orbitsHomeo_orbitMk (w : D.Dom ζ) : H.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w) =
    ((H.dom ζ w).1, ((H.dom ζ w).2 : AddCircle ζ)) := rfl

end Coord

/-- **The orbits as closed time-like curves**, `ζ ≠ 0`: if near each parameter the orbit `s ↦ Φ_s w` is future time-like, then
`s ↦ [Φ_{s|ζ|} w]` is a closed time-like curve of the quotient, through `[w]`. -/
theorem isClosedCurve_orbit {S : Type*} [TopologicalSpace S] (H : D.Coord S) (hζ : ζ ≠ 0) (w : D.Dom ζ) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ s₁ s₂, s₁ < s₂ → s₂ < s₁ + δ →
      KLt (-1) (adsCover (D.Φ s₁ w.pt) : KAmb 2) (adsCover (D.Φ s₂ w.pt) : KAmb 2)) :
    (D.quot hζ).IsClosedCurve (KLt (-1)) fun s =>
      orbitMk (Multiplicative ℤ) (Dom.mk (D.Φ (s * |ζ|) w.pt) (D.mem _ w.pt_mem) : D.Dom ζ) := by
  have hz : 0 < |ζ| := abs_pos.2 hζ
  set c : ℝ → D.Dom ζ := fun s => Dom.mk (D.Φ (s * |ζ|) w.pt) (D.mem _ w.pt_mem) with hc
  have hcc : Continuous c := (H.continuous_flow w).comp (continuous_id.mul continuous_const)
  refine ⟨⟨(continuous_quot_mk.comp hcc).continuousOn, fun s _ _ => ?_, fun s _ hl => ?_⟩, ?_, ?_⟩
  · obtain ⟨e, he, hse⟩ := (D.quot hζ).exists_chart (x := orbitMk (Multiplicative ℤ) (c s)) (by simp)
    obtain ⟨g, hg⟩ := exists_chart_orbitMk_eq hζ (c s) he hse
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hcc.continuousAt.eventually hg)
    have hW : ∀ u ∈ parWin s (min ε (δ / (2 * |ζ|))), orbitMk (Multiplicative ℤ) (c u) ∈ e.source ∧
        e (orbitMk (Multiplicative ℤ) (c u)) = g • adsCover (c u).pt := fun u hu => by
      refine hball ?_
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [hu.1.1, min_le_left ε (δ / (2 * |ζ|))],
        by linarith [hu.1.2, min_le_left ε (δ / (2 * |ζ|))]⟩
    refine ⟨e, he, _, lt_min hε (by positivity), fun s₁ h₁ => ⟨(hW s₁ h₁).1, fun s₂ h₂ h12 => ?_⟩⟩
    rw [(hW s₁ h₁).2, (hW s₂ h₂).2]
    refine (isKInvariant_klt (-1) g _ _ (adsCover (c s₁).pt).2).2 (h _ _ (by nlinarith) ?_)
    have h3 : s₂ - s₁ < δ / |ζ| := by
      have h4 := min_le_right ε (δ / (2 * |ζ|))
      have h5 : δ / |ζ| = δ / (2 * |ζ|) + δ / (2 * |ζ|) := by field_simp; ring
      linarith [h₁.1.1, h₂.1.2]
    rw [lt_div_iff₀ hz] at h3
    linarith
  · exact absurd hl.1 (by simp)
  · -- `[w] = [Φ_{|ζ|} w]`
    change orbitMk (Multiplicative ℤ) (c 0) = orbitMk (Multiplicative ℤ) (c 1)
    have h0 : c 0 = w := Dom.ext (by simp only [hc, pt_mk, zero_mul, D.zero])
    rcases abs_choice ζ with h1 | h1
    · have : c 1 = Multiplicative.ofAdd (1 : ℤ) • w := Dom.ext (by
        rw [pt_smul]; simp only [hc, pt_mk, h1, toAdd_ofAdd, Int.cast_one])
      rw [this, h0, orbitMk_smul]
    · have : c 1 = Multiplicative.ofAdd (-1 : ℤ) • w := Dom.ext (by
        rw [pt_smul]; simp only [hc, pt_mk, h1, toAdd_ofAdd, Int.cast_neg, Int.cast_one]; ring_nf)
      rw [this, h0, orbitMk_smul]
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 1 / 2, ⟨by norm_num, by norm_num⟩, fun he => ?_⟩
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (Γ := Multiplicative ℤ) (x := c 0) (x' := c (1 / 2)) he
    have h1 := f_smul n (c 0)
    rw [hn] at h1
    simp only [hc, pt_mk, D.shift _ _ w.pt_mem] at h1
    have h2 : (2 * (n.toAdd : ℝ)) * ζ = |ζ| := by linarith
    have h3 : |2 * (n.toAdd : ℝ)| = 1 := by
      have := congrArg abs h2
      rw [abs_mul, abs_abs] at this
      exact mul_right_cancel₀ hz.ne' (by linarith)
    have h4 : |2 * (n.toAdd : ℤ)| = 1 := by exact_mod_cast h3
    rcases (abs_eq zero_le_one).1 h4 with h5 | h5 <;> omega

end Datum

/-! ## 2. The light-like case: `U = I⁺(c̃) ∩ I⁻(c̃₊)`, `Φ = U_s`, `f = a` the slope -/

/-- **The data at the light-like geodesic of record**: `E = I⁺(c̃) ∩ I⁻(c̃₊)`, the parabolic group `U_s`, the slope `a = y₂/n`. -/
def photon : Datum where
  U := ⟨adsBetween adsPhotonGeod, isOpen_adsBetween_photon⟩
  γ := adsPhotonGamma
  Φ := adsPhotonU
  f := adsPhotonSlope
  lift := isAdsLift_adsPhotonU
  add := adsPhotonU_add
  image s := by
    change adsPhotonU s '' adsBetween adsPhotonGeod = _
    rw [(isAdsLift_adsPhotonU s).image_adsBetween, isAdsPhotonData_record.image_line]; rfl
  cont := continuousOn_adsPhotonSlope
  shift s w hw := by
    have hn := adsPhotonN_pos (w := w) hw
    have h : adsCoverMap (adsPhotonU s w) = _ :=
      ((isAdsLift_adsPhotonU s).coe w).trans (adsPhotonGamma_apply s _)
    have h1 : adsPhotonN (adsPhotonU s w) = adsPhotonN w := by
      change (adsCoverMap (adsPhotonU s w)).2.1 - (adsCoverMap (adsPhotonU s w)).2.2 0 = _
      rw [h, adsPhotonN]; simp [adsCoverMap]
    have h2 : (adsPhotonU s w).space 1 = w.space 1 + s * adsPhotonN w := by
      change (adsCoverMap (adsPhotonU s w)).2.2 1 = _
      rw [h]; simp [adsPhotonN]; rfl
    rw [adsPhotonSlope, h1, h2, adsPhotonSlope, add_div, mul_div_cancel_right₀ _ hn.ne']

/-- `U_s` keeps `x₀` and `n`. -/
theorem photon_inv (s : ℝ) (w : AdSCover 2) : (adsCoverMap (adsPhotonU s w)).1 = (adsCoverMap w).1 ∧
    adsPhotonN (adsPhotonU s w) = adsPhotonN w := by
  have h : adsCoverMap (adsPhotonU s w) = _ :=
    ((isAdsLift_adsPhotonU s).coe w).trans (adsPhotonGamma_apply s _)
  refine ⟨by rw [h]; rfl, ?_⟩
  change (adsCoverMap (adsPhotonU s w)).2.1 - (adsCoverMap (adsPhotonU s w)).2.2 0 = _
  rw [h, adsPhotonN]; simp [adsCoverMap]

/-- **The coordinates `((x₀, n), a)` on `E`**, with values in `(ℝ × ]0, ∞[) × ℝ`. -/
def photonCoord : photon.Coord (ℝ × Ioi (0 : ℝ)) where
  homeo :=
    { toFun := fun w => (((adsCoverMap w.1).1, ⟨adsPhotonN w.1, adsPhotonN_pos w.2⟩), adsPhotonSlope w.1)
      invFun := fun p => ⟨adsPhotonLift (p.1.1, p.1.2, p.2),
        (adsPhotonLift_spec (p := (p.1.1, p.1.2, p.2)) p.1.2.2).1⟩
      left_inv := fun w => Subtype.ext (adsPhotonLift_coord w.2)
      right_inv := fun p => by
        obtain ⟨-, h1, h2, h3⟩ := adsPhotonLift_spec (p := (p.1.1, p.1.2, p.2)) p.1.2.2
        exact Prod.ext (Prod.ext h1 (Subtype.ext h2)) h3
      continuous_toFun := ((continuous_fst.comp (continuous_adsCoverMap.comp
        continuous_subtype_val)).prodMk ((continuous_adsPhotonN.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuousOn_adsPhotonSlope.comp_continuous continuous_subtype_val fun w => w.2)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuousOn_adsPhotonLift.comp_continuous
          (f := fun p : (ℝ × Ioi (0 : ℝ)) × ℝ => (p.1.1, (p.1.2 : ℝ), p.2)) (by fun_prop) fun p => p.1.2.2) _ }
  snd _ := rfl
  fst s w := Prod.ext (photon_inv s w.1).1 (Subtype.ext (photon_inv s w.1).2)

/-- `(ℝ × ]0, ∞[) × ℝ/ζℤ ≃ₜ (]−1, 1[ × S¹) × ℝ`, an open annulus times the line. -/
def annulusHomeo {ζ : ℝ} (hζ : ζ ≠ 0) :
    (ℝ × Ioi (0 : ℝ)) × AddCircle ζ ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ :=
  (((Homeomorph.refl ℝ).prodCongr (Real.expOrderIso.toHomeomorph.symm.trans adsBTZIooHomeo.symm)).prodCongr
    (AddCircle.homeomorphCircle hζ)).trans ((Homeomorph.prodAssoc _ _ _).trans (Homeomorph.prodComm _ _))

/-- `π` is injective on `E`. -/
theorem injOn_adsCover_photon : InjOn adsCover (adsBetween adsPhotonGeod) := by
  intro z hz w hw h
  have h' : adsCoverMap z = adsCoverMap w := congrArg Subtype.val h
  rw [← adsPhotonSec_adsCoverMap (adsBetween_angle hz).1 (adsBetween_angle hz).2.le, h',
    adsPhotonSec_adsCoverMap (adsBetween_angle hw).1 (adsBetween_angle hw).2.le]

/-- **`π(E) = {q ∈ X₋₁ | t − y₁ > 0}`.** -/
theorem image_adsCover_photon : adsCover '' adsBetween adsPhotonGeod =
    {q : kModel (-1) 2 | 0 < (q : KAmb 2).2.1 - (q : KAmb 2).2.2 0} := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩; exact adsPhotonN_pos hw
  · intro hq
    have h := adsCoverMap_adsPhotonSec q.2
    obtain ⟨h1, h2⟩ := adsPhotonSec_angle (q : KAmb 2)
    refine ⟨adsPhotonSec q, (adsPhotonN_pos_iff h1.le h2).1 ?_, Subtype.ext h⟩
    change 0 < (adsCoverMap (adsPhotonSec q)).2.1 - (adsCoverMap (adsPhotonSec q)).2.2 0
    rw [h]; exact hq

/-! ### The metric -/

/-- `|ζ|/2π`, the factor between `n` and `r`: `r = n |ζ|/2π`. -/
def rate (ζ : ℝ) : ℝ := |ζ| / (2 * π)

variable {ζ : ℝ}

theorem rate_pos (hζ : ζ ≠ 0) : 0 < rate ζ := div_pos (abs_pos.2 hζ) (by positivity)

theorem adsBTZRate_div_rate_sq (hζ : ζ ≠ 0) : (adsBTZRate ζ / rate ζ) ^ 2 = 1 := by
  have h : adsBTZRate ζ / rate ζ = ζ / |ζ| := by
    have := abs_pos.2 hζ
    unfold adsBTZRate rate; field_simp
  rw [h, div_pow, sq_abs, div_self (pow_ne_zero 2 hζ)]

/-- **The map `Ψ`**: `(τ, r, φ)` goes to the point of `X₋₁` with `x₀ = r τ`, `n = 2πr/|ζ|`, `a = ζφ/2π`. -/
def photonPsi (ζ : ℝ) (p : ℝ × ℝ × ℝ) : KAmb 2 :=
  adsPhotonAmb (p.2.1 * p.1, p.2.1 / rate ζ, adsBTZRate ζ * p.2.2)

/-- `Ψ` written out: `t + y₁ = (|ζ|/2π)(1/r − rτ² + rφ²)`, `t − y₁ = 2πr/|ζ|`, `y₂ = ± r φ`. -/
theorem photonPsi_eq (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    photonPsi ζ p = (p.2.1 * p.1,
      ((rate ζ * (p.2.1⁻¹ - p.2.1 * p.1 ^ 2 + p.2.1 * p.2.2 ^ 2) + (rate ζ)⁻¹ * p.2.1) / 2,
      (WithLp.toLp 2 ![(rate ζ * (p.2.1⁻¹ - p.2.1 * p.1 ^ 2 + p.2.1 * p.2.2 ^ 2) - (rate ζ)⁻¹ * p.2.1) / 2,
        adsBTZRate ζ / rate ζ * (p.2.1 * p.2.2)] : EuclideanSpace ℝ (Fin 2)))) := by
  have hc := (rate_pos hζ).ne'
  have hσ := adsBTZRate_div_rate_sq hζ
  have hm : (1 - (p.2.1 * p.1) ^ 2 + (adsBTZRate ζ * p.2.2) ^ 2 * (p.2.1 / rate ζ) ^ 2) / (p.2.1 / rate ζ) =
      rate ζ * (p.2.1⁻¹ - p.2.1 * p.1 ^ 2 + p.2.1 * p.2.2 ^ 2) := by
    have : (adsBTZRate ζ * p.2.2) ^ 2 * (p.2.1 / rate ζ) ^ 2 = (p.2.1 * p.2.2) ^ 2 := by
      linear_combination (p.2.1 * p.2.2) ^ 2 * hσ
    rw [this]; field_simp
  refine kAmb2_ext rfl ?_ ?_ ?_
  · simp only [photonPsi, adsPhotonAmb, mink3_fst]; rw [hm]; ring
  · simp only [photonPsi, adsPhotonAmb, mink3_snd_zero]; rw [hm]; simp; ring
  · simp only [photonPsi, adsPhotonAmb, mink3_snd_one]; simp; ring

/-- **`Ψ` is differentiable on `r > 0`**, with the derivative written. -/
theorem hasFDerivAt_photonPsi (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    DifferentiableAt ℝ (photonPsi ζ) p ∧ ∀ v, fderiv ℝ (photonPsi ζ) p v =
      (v.2.1 * p.1 + p.2.1 * v.1,
        ((rate ζ * (-v.2.1 / p.2.1 ^ 2 - v.2.1 * p.1 ^ 2 - 2 * p.2.1 * p.1 * v.1 + v.2.1 * p.2.2 ^ 2 +
            2 * p.2.1 * p.2.2 * v.2.2) + (rate ζ)⁻¹ * v.2.1) / 2,
        (WithLp.toLp 2 ![(rate ζ * (-v.2.1 / p.2.1 ^ 2 - v.2.1 * p.1 ^ 2 - 2 * p.2.1 * p.1 * v.1 +
            v.2.1 * p.2.2 ^ 2 + 2 * p.2.1 * p.2.2 * v.2.2) - (rate ζ)⁻¹ * v.2.1) / 2,
          adsBTZRate ζ / rate ζ * (v.2.1 * p.2.2 + p.2.1 * v.2.2)] : EuclideanSpace ℝ (Fin 2)))) := by
  have hτ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := hasFDerivAt_fst
  have hr : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.fst
  have hφ : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p := hasFDerivAt_snd.snd
  have hi : HasFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1⁻¹) _ p :=
    (hasDerivAt_inv hp.ne').comp_hasFDerivAt p hr
  have hm := (((hi.sub (hr.mul (hτ.pow 2))).add (hr.mul (hφ.pow 2))).const_mul (rate ζ))
  have hn := hr.const_mul (rate ζ)⁻¹
  have h1 := (hr.mul hτ).prodMk (((hm.add hn).mul_const 2⁻¹).prodMk (AdSBTZRegion.hasFDerivAt_toLp_two
    ((hm.sub hn).mul_const 2⁻¹) ((hr.mul hφ).const_mul (adsBTZRate ζ / rate ζ))))
  have h2 := h1.congr_of_eventuallyEq (f₁ := photonPsi ζ) (by
    filter_upwards [(isOpen_lt continuous_const (by fun_prop :
      Continuous fun q : ℝ × ℝ × ℝ => q.2.1)).mem_nhds hp] with q hq
    exact (photonPsi_eq hζ hq).trans rfl)
  refine ⟨h2.differentiableAt, fun v => ?_⟩
  rw [h2.fderiv]
  refine kAmb2_ext ?_ ?_ ?_ ?_
  · simp; ring
  · simp; ring
  · simp; ring
  · simp; ring

/-- **The metric of `X₋₁` read by `Ψ` is formula (2) of [BTZ] with `M = 0`, `J = 0`, `l = 1`**, at every `r > 0`; `Ψ` is tangent to
`X₋₁`. -/
theorem kMetric_fderiv_photonPsi (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) (v : ℝ × ℝ × ℝ) :
    kPolar (-1) (photonPsi ζ p) (fderiv ℝ (photonPsi ζ) p v) = 0 ∧
      kMetric (-1) (fderiv ℝ (photonPsi ζ) p v) = btzMetric 0 0 1 p.2.1 v := by
  have hc := (rate_pos hζ).ne'
  have hσ := adsBTZRate_div_rate_sq hζ
  have hr := hp.ne'
  rw [(hasFDerivAt_photonPsi hζ hp).2]
  constructor
  · rw [photonPsi_eq hζ hp, kPolar_coord]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set σ := adsBTZRate ζ / rate ζ
    set c := rate ζ
    have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    have h2 : p.2.1 * p.2.1⁻¹ = 1 := mul_inv_cancel₀ hr
    have h3 : v.2.1 / p.2.1 ^ 2 = v.2.1 * p.2.1⁻¹ ^ 2 := by rw [inv_pow]; rfl
    rw [neg_div, h3]
    set i := p.2.1⁻¹
    linear_combination (-(p.2.1 * p.2.2 * (v.2.1 * p.2.2 + p.2.1 * v.2.2))) * hσ +
      ((i - p.2.1 * p.1 ^ 2 + p.2.1 * p.2.2 ^ 2) * v.2.1 / 2 + p.2.1 * (-(v.2.1 * i ^ 2) - v.2.1 * p.1 ^ 2 -
        2 * p.2.1 * p.1 * v.1 + v.2.1 * p.2.2 ^ 2 + 2 * p.2.1 * p.2.2 * v.2.2) / 2) * h1 - (v.2.1 * i / 2) * h2
  · rw [kMetric_coord, btzMetric_static]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, sub_zero]
    set σ := adsBTZRate ζ / rate ζ
    set c := rate ζ
    have h1 : c * c⁻¹ = 1 := mul_inv_cancel₀ hc
    linear_combination (v.2.1 * p.2.2 + p.2.1 * v.2.2) ^ 2 * hσ - (-v.2.1 / p.2.1 ^ 2 - v.2.1 * p.1 ^ 2 -
      2 * p.2.1 * p.1 * v.1 + v.2.1 * p.2.2 ^ 2 + 2 * p.2.1 * p.2.2 * v.2.2) * v.2.1 * h1

/-- **`−∂_τ` is future time-like everywhere**: `kTime` of `∂_τ` is negative and its square is `−r²`. -/
theorem kTime_photonPsi (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    kTime (-1) (photonPsi ζ p) (fderiv ℝ (photonPsi ζ) p (1, 0, 0)) < 0 ∧
      kMetric (-1) (fderiv ℝ (photonPsi ζ) p (1, 0, 0)) = -p.2.1 ^ 2 := by
  constructor
  · rw [(hasFDerivAt_photonPsi hζ hp).2, photonPsi_eq hζ hp, kTime, if_pos (by norm_num)]
    have hc := rate_pos hζ
    have h1 : 0 < p.2.1 * (rate ζ * (p.2.1⁻¹ + p.2.1 * p.1 ^ 2 + p.2.1 * p.2.2 ^ 2) + (rate ζ)⁻¹ * p.2.1) := by
      positivity
    simp only
    linear_combination h1 / 2
  · rw [(kMetric_fderiv_photonPsi hζ hp _).2, btzMetric_static]; ring

/-- `γ_{ζs/2π} Ψ(τ, r, φ) = Ψ(τ, r, φ + s)`; for `s = 2π`, `γ_ζ Ψ(τ, r, φ) = Ψ(τ, r, φ + 2π)`. -/
theorem adsPhotonGamma_photonPsi (hζ : ζ ≠ 0) {τ r : ℝ} (hr : 0 < r) (φ s : ℝ) :
    (adsPhotonGamma (adsBTZRate ζ * s) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (photonPsi ζ (τ, r, φ)) =
      photonPsi ζ (τ, r, φ + s) := by
  have hc := (rate_pos hζ).ne'
  rw [adsPhotonGamma_apply]
  refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp [photonPsi, adsPhotonAmb] <;> field_simp <;> ring

/-! ### The coordinates `(τ, r, φ mod 2π)` on the whole quotient -/

/-- `(τ, r) ↦ (x₀, n) = (r τ, 2πr/|ζ|)`, a homeomorphism of `ℝ × ]0, ∞[`. -/
def photonSlice (hζ : ζ ≠ 0) : ℝ × Ioi (0 : ℝ) ≃ₜ ℝ × Ioi (0 : ℝ) where
  toFun p := (p.2 * p.1, ⟨p.2 / rate ζ, div_pos p.2.2 (rate_pos hζ)⟩)
  invFun p := (p.1 / (p.2 * rate ζ), ⟨p.2 * rate ζ, mul_pos p.2.2 (rate_pos hζ)⟩)
  left_inv p := by
    have h1 : (0 : ℝ) < p.2 := p.2.2
    have h2 := rate_pos hζ
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only; field_simp
    · simp only; field_simp
  right_inv p := by
    have h1 : (0 : ℝ) < p.2 := p.2.2
    have h2 := rate_pos hζ
    refine Prod.ext ?_ (Subtype.ext ?_)
    · simp only; field_simp
    · simp only; field_simp
  continuous_toFun := (by fun_prop : Continuous fun p : ℝ × Ioi (0 : ℝ) => (p.2 : ℝ) * p.1).prodMk
    (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := by
    refine Continuous.prodMk ?_ (Continuous.subtype_mk (by fun_prop) _)
    refine Continuous.div (by fun_prop) (by fun_prop) fun p => ?_
    have h1 : (0 : ℝ) < p.2 := p.2.2
    exact (mul_pos h1 (rate_pos hζ)).ne'

/-- The inclusion of `]0, ∞[` in the line. -/
def posIncl : OpenPartialHomeomorph (Ioi (0 : ℝ)) ℝ :=
  haveI : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, mem_Ioi.2 one_pos⟩⟩
  isOpen_Ioi.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _

theorem posIncl_target : posIncl.target = Ioi 0 := by simp [posIncl]; rfl

theorem coe_posIncl_symm {r : ℝ} (hr : 0 < r) : ((posIncl.symm r : Ioi (0 : ℝ)) : ℝ) = r :=
  posIncl.right_inv (by rw [posIncl_target]; exact hr)

/-- `(τ, r) ↦ (x₀, n)` from the plane. -/
def photonBase (hζ : ζ ≠ 0) : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × Ioi (0 : ℝ)) :=
  ((OpenPartialHomeomorph.refl ℝ).prod posIncl.symm).trans (photonSlice hζ).toOpenPartialHomeomorph

theorem photonBase_source (hζ : ζ ≠ 0) : (photonBase hζ).source = {p | 0 < p.2} := by
  ext p; simp [photonBase, posIncl_target]

theorem photonBase_target (hζ : ζ ≠ 0) : (photonBase hζ).target = univ := by
  ext p; simp [photonBase, posIncl]

theorem photonBase_apply (hζ : ζ ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.2) :
    (photonBase hζ p).1 = p.2 * p.1 ∧ ((photonBase hζ p).2 : ℝ) = p.2 / rate ζ := by
  change ((posIncl.symm p.2 : Ioi (0 : ℝ)) : ℝ) * p.1 = _ ∧ ((posIncl.symm p.2 : Ioi (0 : ℝ)) : ℝ) / rate ζ = _
  rw [coe_posIncl_symm hp]; exact ⟨rfl, rfl⟩

/-- **The coordinates `(τ, r, φ)` on `E`**, the lift of `Ψ`. -/
def photonLiftChart (hζ : ζ ≠ 0) : OpenPartialHomeomorph (ℝ × ℝ × ℝ) (photon.Dom ζ) :=
  (Homeomorph.prodAssoc ℝ ℝ ℝ).symm.toOpenPartialHomeomorph.trans
    (((photonBase hζ).prod (Homeomorph.mulLeft₀ (adsBTZRate ζ)
      (div_ne_zero hζ (by positivity))).toOpenPartialHomeomorph).trans
      (photonCoord.dom ζ).symm.toOpenPartialHomeomorph)

/-- **The coordinates `Θ(τ, r, φ mod 2π)` on the quotient `E/⟨U_ζ⟩`.** -/
def photonChart (hζ : ζ ≠ 0) :
    OpenPartialHomeomorph (ℝ × ℝ × AddCircle (2 * π)) (Orbits (Multiplicative ℤ) (photon.Dom ζ)) :=
  (Homeomorph.prodAssoc ℝ ℝ (AddCircle (2 * π))).symm.toOpenPartialHomeomorph.trans
    (((photonBase hζ).prod (AddCircle.homeomorphAddCircle (2 * π) ζ (by positivity)
      hζ).toOpenPartialHomeomorph).trans (photonCoord.orbitsHomeo ζ).symm.toOpenPartialHomeomorph)

theorem photonLiftChart_source (hζ : ζ ≠ 0) : (photonLiftChart hζ).source = {p | 0 < p.2.1} := by
  ext p; simp [photonLiftChart, photonBase_source]; rfl

/-- **`Θ` is defined on `{r > 0}` and its image is the whole quotient.** -/
theorem photonChart_source_target (hζ : ζ ≠ 0) :
    (photonChart hζ).source = {p | 0 < p.2.1} ∧ (photonChart hζ).target = univ := by
  constructor
  · ext p; simp [photonChart, photonBase_source]; rfl
  · ext p; simp [photonChart, photonBase_target]

/-- `π ∘ liftChart = Ψ`. -/
theorem photonLiftChart_spec (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1) :
    (adsCover (photonLiftChart hζ p).pt : KAmb 2) = photonPsi ζ p := by
  have h1 : (photonLiftChart hζ p).pt = adsPhotonLift ((photonBase hζ (p.1, p.2.1)).1,
      ((photonBase hζ (p.1, p.2.1)).2 : ℝ), adsBTZRate ζ * p.2.2) := rfl
  obtain ⟨h2, h3⟩ := photonBase_apply (p := (p.1, p.2.1)) hζ hp
  rw [h1, h2, h3]
  exact adsCoverMap_adsPhotonSec (adsPhotonAmb_mem (div_pos hp (rate_pos hζ)).ne')

/-- `Θ(τ, r, φ mod 2π)` is the class of the point of `E` over `Ψ(τ, r, φ)`. -/
theorem photonChart_spec (hζ : ζ ≠ 0) (p : ℝ × ℝ × ℝ) :
    photonChart hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) =
      orbitMk (Multiplicative ℤ) (photonLiftChart hζ p) := by
  apply (photonCoord.orbitsHomeo ζ).injective
  rw [Datum.Coord.orbitsHomeo_orbitMk]
  change photonCoord.orbitsHomeo ζ ((photonCoord.orbitsHomeo ζ).symm (photonBase hζ (p.1, p.2.1),
    AddCircle.homeomorphAddCircle (2 * π) ζ (by positivity) hζ (p.2.2 : AddCircle (2 * π)))) = _
  rw [Homeomorph.apply_symm_apply, AddCircle.homeomorphAddCircle_apply_mk]
  have h : photonCoord.dom ζ (photonLiftChart hζ p) = (photonBase hζ (p.1, p.2.1), adsBTZRate ζ * p.2.2) :=
    (photonCoord.dom ζ).apply_symm_apply _
  rw [h]
  refine Prod.ext rfl (congrArg _ ?_)
  unfold adsBTZRate; field_simp

/-- **The metric of `E/⟨U_ζ⟩` is `btzMetric 0 0 1 r`**, in every chart of the structure, at every point. -/
theorem photon_metric (hζ : ζ ≠ 0) {p : ℝ × ℝ × ℝ} (hp : 0 < p.2.1)
    {e : OpenPartialHomeomorph (Orbits (Multiplicative ℤ) (photon.Dom ζ)) (kModel (-1) 2)}
    (he : e ∈ (photon.quot hζ).atlas)
    (hs : photonChart hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) ∈ e.source) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ =>
        (e (photonChart hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p ∧
      ∀ v, kMetric (-1) (fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
        (e (photonChart hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p v) =
          btzMetric 0 0 1 p.2.1 v := by
  have hsrc : (photonLiftChart hζ).source ∈ 𝓝 p :=
    (photonLiftChart hζ).open_source.mem_nhds (by rw [photonLiftChart_source]; exact hp)
  simp only [photonChart_spec] at hs ⊢
  obtain ⟨h1, h2⟩ := Datum.metric_of_lift hζ (Ψ := photonPsi ζ)
    ((photonLiftChart hζ).continuousAt (mem_of_mem_nhds hsrc))
    (by filter_upwards [hsrc] with q hq
        rw [photonLiftChart_source] at hq; exact photonLiftChart_spec hζ hq)
    (hasFDerivAt_photonPsi hζ hp).1 (fun v => (kMetric_fderiv_photonPsi hζ hp v).1) he hs
  exact ⟨h1, fun v => (h2 v).trans (kMetric_fderiv_photonPsi hζ hp v).2⟩

/-! ## 3. The Misner case: `U` a region space-like to `c̃`, `Φ` the boosts along `c̃` -/

/-- **The region `{|θ| < π/2, |t| < y₂}`** of `ũAdS₃`. -/
def misnerDomain : Set (AdSCover 2) :=
  {w | -(π / 2) < w.angle ∧ w.angle < π / 2 ∧ |(adsCoverMap w).2.1| < w.space 1}

theorem isOpen_misnerDomain : IsOpen misnerDomain :=
  (isOpen_lt continuous_const continuous_angle).inter ((isOpen_lt continuous_angle continuous_const).inter
    (isOpen_lt (continuous_snd.fst.comp continuous_adsCoverMap).abs (continuous_space_apply 1)))

/-- `I⁻(c̃) = {θ < 0, θ ≤ −π/2 or |y₂| < −t}`. -/
theorem mem_iminus_adsInstLift_iff (w : AdSCover 2) : w ∈ adsCoverCausality.Iminus ⊤ adsInstLift ↔
    w.angle < 0 ∧ (w.angle ≤ -(π / 2) ∨ |w.space 1| < -(adsCoverMap w).2.1) := by
  have h := mem_iminus_adsConjGeod_iff' (c := adsInstLift) (w := adsNegLift w)
  have e : mk ((adsNegLift w).angle - π) (-(adsNegLift w).space) = w :=
    ext_iff'.2 ⟨by simp [adsNegLift], by simp [adsNegLift]⟩
  rw [e, mem_iminus_adsConjGeod_iff] at h
  rw [← h]
  have e1 : (adsNegLift w).angle = w.angle + π := rfl
  have e2 : (adsNegLift w).space 1 = -w.space 1 := rfl
  have e3 : adsRad (adsNegLift w).space * Real.sin (adsNegLift w).angle = -(adsCoverMap w).2.1 := by
    rw [e1, Real.sin_add_pi]
    change adsRad (-w.space) * _ = _
    rw [adsRad_neg, mul_neg]; rfl
  rw [e3, e1, e2, abs_neg]
  constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨by linarith, h2.imp (fun h => by linarith) id⟩

/-- **`U` is the side `|t| < y₂` of the part of `ũAdS₃` with no point in the chronological future or past of `c̃`.** -/
theorem mem_misnerDomain_iff {w : AdSCover 2} : w ∈ misnerDomain ↔
    w ∉ adsCoverCausality.Iplus ⊤ adsInstLift ∧ w ∉ adsCoverCausality.Iminus ⊤ adsInstLift ∧
      |(adsCoverMap w).2.1| < w.space 1 := by
  rw [mem_iplus_adsInstLift_iff, mem_iminus_adsInstLift_iff]
  have hpi := pi_pos
  change _ ↔ ¬(_ ∧ (_ ∨ |w.space 1| < (adsCoverMap w).2.1)) ∧ _
  constructor
  · rintro ⟨h1, h2, h3⟩
    have h4 := abs_lt.1 h3
    have h5 := le_abs_self (w.space 1)
    refine ⟨?_, ?_, h3⟩
    · rintro ⟨-, h | h⟩ <;> linarith
    · rintro ⟨-, h | h⟩ <;> linarith [h4.1]
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, h3⟩
    · by_contra hc; exact h2 ⟨by linarith, Or.inl (not_lt.1 hc)⟩
    · by_contra hc; exact h1 ⟨by linarith, Or.inl (not_lt.1 hc)⟩

/-- `γ_s` in coordinates, read on the lift. -/
theorem adsCoverMap_adsBoost (s : ℝ) (w : AdSCover 2) : adsCoverMap (adsBoost s w) =
    ((adsCoverMap w).1, (Real.cosh s * (adsCoverMap w).2.1 + Real.sinh s * w.space 1,
      (WithLp.toLp 2 ![w.space 0, Real.cosh s * w.space 1 + Real.sinh s * (adsCoverMap w).2.1] :
        EuclideanSpace ℝ (Fin 2)))) :=
  ((isAdsLift_adsBoost s).coe w).trans (adsBTZGamma_eq_toLp s _)

theorem adsBoost_coords (s : ℝ) (w : AdSCover 2) :
    (adsCoverMap (adsBoost s w)).1 = (adsCoverMap w).1 ∧
    (adsCoverMap (adsBoost s w)).2.1 = Real.cosh s * (adsCoverMap w).2.1 + Real.sinh s * w.space 1 ∧
    (adsBoost s w).space 0 = w.space 0 ∧
    (adsBoost s w).space 1 = Real.cosh s * w.space 1 + Real.sinh s * (adsCoverMap w).2.1 := by
  have h := adsCoverMap_adsBoost s w
  refine ⟨by rw [h], by rw [h], ?_, ?_⟩
  · change (adsCoverMap (adsBoost s w)).2.2 0 = _; rw [h]; rfl
  · change (adsCoverMap (adsBoost s w)).2.2 1 = _; rw [h]; rfl

theorem adsBoost_add (s t : ℝ) (w : AdSCover 2) : adsBoost (s + t) w = adsBoost s (adsBoost t w) := by
  have h := (isAdsLift_adsBoost t).trans (isAdsLift_adsBoost s)
  rw [← adsBTZGamma_add] at h
  have hc : adsGeodPt 0 ∈ adsInstLift ∪ adsConjGeod adsInstLift := Or.inl (by
    rw [adsInstLift_eq_range]; exact ⟨0, rfl⟩)
  exact DFunLike.congr_fun ((isAdsLift_adsBoost (s + t)).eq_of_apply_eq h (z := adsGeodPt 0)
    (by rw [Homeomorph.trans_apply, adsBoost_line _ hc, adsBoost_line _ hc, adsBoost_line _ hc])) w

/-- The boosts preserve `I⁺(c̃)` and `I⁻(c̃)`. -/
theorem adsBoost_mem_futures (s : ℝ) (w : AdSCover 2) :
    (adsBoost s w ∈ adsCoverCausality.Iplus ⊤ adsInstLift ↔ w ∈ adsCoverCausality.Iplus ⊤ adsInstLift) ∧
    (adsBoost s w ∈ adsCoverCausality.Iminus ⊤ adsInstLift ↔ w ∈ adsCoverCausality.Iminus ⊤ adsInstLift) := by
  have hc : adsBoost s '' adsInstLift = adsInstLift := adsBoost_image_line s subset_union_left
  constructor
  · conv_lhs => rw [← hc, ← (isAdsLift_adsBoost s).image_iplus]
    exact (adsBoost s).injective.mem_set_image
  · conv_lhs => rw [← hc, ← (isAdsLift_adsBoost s).image_iminus]
    exact (adsBoost s).injective.mem_set_image

theorem adsBoost_mem_misner (s : ℝ) {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    adsBoost s w ∈ misnerDomain := by
  obtain ⟨h1, h2, h3⟩ := mem_misnerDomain_iff.1 hw
  obtain ⟨-, k1, -, k2⟩ := adsBoost_coords s w
  refine mem_misnerDomain_iff.2 ⟨(adsBoost_mem_futures s w).1.not.2 h1,
    (adsBoost_mem_futures s w).2.not.2 h2, ?_⟩
  rw [k1, k2]
  rw [abs_lt] at h3 ⊢
  have e1 := Real.cosh_add_sinh s
  have e2 := Real.cosh_sub_sinh s
  have p1 := Real.exp_pos s
  have p2 := Real.exp_pos (-s)
  constructor
  · nlinarith [mul_pos p1 (by linarith : 0 < w.space 1 + (adsCoverMap w).2.1)]
  · nlinarith [mul_pos p2 (by linarith : 0 < w.space 1 - (adsCoverMap w).2.1)]

/-- **The rapidity** `f = ½ log((y₂ + t)/(y₂ − t))` on `U`. -/
def misnerRapidity (w : AdSCover 2) : ℝ :=
  Real.log ((w.space 1 + (adsCoverMap w).2.1) / (w.space 1 - (adsCoverMap w).2.1)) / 2

theorem misner_pos {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    0 < w.space 1 + (adsCoverMap w).2.1 ∧ 0 < w.space 1 - (adsCoverMap w).2.1 := by
  have h := abs_lt.1 hw.2.2
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem continuousOn_misnerRapidity : ContinuousOn misnerRapidity misnerDomain := by
  have hy := (continuous_space_apply 1).continuousOn (s := misnerDomain)
  have ht := (continuous_snd.fst.comp (continuous_adsCoverMap (d := 2))).continuousOn (s := misnerDomain)
  refine (((hy.add ht).div (hy.sub ht) fun w hw => (misner_pos hw).2.ne').log fun w hw => ?_).div_const 2
  exact (div_pos (misner_pos hw).1 (misner_pos hw).2).ne'

/-- `f = φ` at `t = ρ sinh φ`, `y₂ = ρ cosh φ`. -/
theorem misnerRapidity_eq {w : AdSCover 2} {ρ φ : ℝ} (hρ : 0 < ρ) (ht : (adsCoverMap w).2.1 = ρ * Real.sinh φ)
    (hy : w.space 1 = ρ * Real.cosh φ) : misnerRapidity w = φ := by
  have e1 := Real.cosh_add_sinh φ
  have e2 := Real.cosh_sub_sinh φ
  rw [misnerRapidity, ht, hy, ← mul_add, ← mul_sub, e1, e2, mul_div_mul_left _ _ hρ.ne', ← Real.exp_sub,
    Real.log_exp]
  ring

/-- `ρ = √(x₀² − 1 − y₁²)`. -/
def misnerRho (p : ℝ × ℝ) : ℝ := √(p.1 ^ 2 - 1 - p.2 ^ 2)

/-- **On `U`, `x₀ > √(1 + y₁²)`, `t = ρ sinh f` and `y₂ = ρ cosh f`**, `ρ = √(x₀² − 1 − y₁²) = √(y₂² − t²) > 0`. -/
theorem misner_spec {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    √(1 + w.space 0 ^ 2) < (adsCoverMap w).1 ∧ 0 < misnerRho ((adsCoverMap w).1, w.space 0) ∧
    misnerRho ((adsCoverMap w).1, w.space 0) ^ 2 = w.space 1 ^ 2 - (adsCoverMap w).2.1 ^ 2 ∧
    (adsCoverMap w).2.1 = misnerRho ((adsCoverMap w).1, w.space 0) * Real.sinh (misnerRapidity w) ∧
    w.space 1 = misnerRho ((adsCoverMap w).1, w.space 0) * Real.cosh (misnerRapidity w) := by
  obtain ⟨h1, h2⟩ := misner_pos hw
  have hq := (mem_kModel_coord _).1 (adsCoverMap_mem w)
  have hs : ∀ i, (adsCoverMap w).2.2 i = w.space i := fun _ => rfl
  rw [hs, hs] at hq
  have hx : 0 < (adsCoverMap w).1 := mul_pos (adsRad_pos _) (Real.cos_pos_of_mem_Ioo ⟨hw.1, hw.2.1⟩)
  have h3 := mul_pos h1 h2
  have h4 : 0 < (adsCoverMap w).1 ^ 2 - 1 - w.space 0 ^ 2 := by nlinarith
  have h5 : misnerRho ((adsCoverMap w).1, w.space 0) ^ 2 = w.space 1 ^ 2 - (adsCoverMap w).2.1 ^ 2 := by
    rw [misnerRho, Real.sq_sqrt h4.le]; linarith
  have h6 : 0 < misnerRho ((adsCoverMap w).1, w.space 0) := Real.sqrt_pos.2 h4
  set ρ := misnerRho ((adsCoverMap w).1, w.space 0)
  have hE : Real.exp (misnerRapidity w) ^ 2 =
      (w.space 1 + (adsCoverMap w).2.1) / (w.space 1 - (adsCoverMap w).2.1) := by
    rw [← Real.exp_nat_mul, misnerRapidity, ← Real.exp_log (div_pos h1 h2)]
    congr 1; push_cast; rw [Real.exp_log (div_pos h1 h2)]; ring
  have hE1 : ρ * Real.exp (misnerRapidity w) = w.space 1 + (adsCoverMap w).2.1 := by
    refine (sq_eq_sq₀ (by positivity) h1.le).1 ?_
    rw [mul_pow, hE, h5]; field_simp; ring
  have hE2 : ρ * Real.exp (-misnerRapidity w) = w.space 1 - (adsCoverMap w).2.1 := by
    have h7 : ρ * Real.exp (misnerRapidity w) * (ρ * Real.exp (-misnerRapidity w)) = ρ ^ 2 := by
      rw [mul_mul_mul_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; ring
    rw [hE1, h5] at h7
    exact mul_left_cancel₀ h1.ne' (by linarith)
  refine ⟨?_, h6, h5, ?_, ?_⟩
  · rw [Real.sqrt_lt' hx]; linarith
  · rw [Real.sinh_eq]; linarith
  · rw [Real.cosh_eq]; linarith

/-- **The data of the Misner case**: `U`, the boosts `Φ_s = adsBoost s`, the rapidity. -/
def misner : Datum where
  U := ⟨misnerDomain, isOpen_misnerDomain⟩
  γ := adsBTZGamma
  Φ := adsBoost
  f := misnerRapidity
  lift := isAdsLift_adsBoost
  add := adsBoost_add
  image s := by
    refine Subset.antisymm (image_subset_iff.2 fun w hw => adsBoost_mem_misner s hw) fun w hw => ?_
    refine ⟨adsBoost (-s) w, adsBoost_mem_misner (-s) hw, ?_⟩
    rw [← adsBoost_add, add_neg_cancel, adsBoost_zero]; rfl
  cont := continuousOn_misnerRapidity
  shift s w hw := by
    obtain ⟨-, h2, -, h4, h5⟩ := misner_spec (w := w) hw
    obtain ⟨-, k1, -, k2⟩ := adsBoost_coords s w
    refine misnerRapidity_eq h2 ?_ ?_
    · rw [k1, Real.sinh_add]; nth_rw 1 [h4, h5]; ring
    · rw [k2, Real.cosh_add]; nth_rw 1 [h4, h5]; ring

/-- The base `{(x₀, y₁) | x₀ > √(1 + y₁²)}`. -/
def misnerBase : Set (ℝ × ℝ) := {p | √(1 + p.2 ^ 2) < p.1}

/-- The ambient point `(x₀, ρ sinh φ, (y₁, ρ cosh φ))`. -/
def misnerAmb (p : (ℝ × ℝ) × ℝ) : KAmb 2 :=
  (p.1.1, (misnerRho p.1 * Real.sinh p.2,
    (WithLp.toLp 2 ![p.1.2, misnerRho p.1 * Real.cosh p.2] : EuclideanSpace ℝ (Fin 2))))

/-- The point of `U` over it, `θ = arctan (t/x₀)`. -/
def misnerLift (p : (ℝ × ℝ) × ℝ) : AdSCover 2 :=
  mk (Real.arctan (misnerRho p.1 * Real.sinh p.2 / p.1.1))
    (WithLp.toLp 2 ![p.1.2, misnerRho p.1 * Real.cosh p.2] : EuclideanSpace ℝ (Fin 2))

theorem misnerLift_spec {p : (ℝ × ℝ) × ℝ} (hp : p.1 ∈ misnerBase) :
    misnerLift p ∈ misnerDomain ∧ adsCoverMap (misnerLift p) = misnerAmb p ∧
      misnerRapidity (misnerLift p) = p.2 := by
  have h0 : √(1 + p.1.2 ^ 2) < p.1.1 := hp
  have hx : 0 < p.1.1 := (Real.sqrt_nonneg _).trans_lt h0
  have h1 : 0 < p.1.1 ^ 2 - 1 - p.1.2 ^ 2 := by rw [Real.sqrt_lt' hx] at h0; linarith
  have hρ : 0 < misnerRho p.1 := Real.sqrt_pos.2 h1
  have hρ2 : misnerRho p.1 ^ 2 = p.1.1 ^ 2 - 1 - p.1.2 ^ 2 := Real.sq_sqrt h1.le
  have hq : misnerAmb p ∈ kModel (-1) 2 := by
    rw [mem_kModel_coord]
    simp only [misnerAmb, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    linear_combination -(misnerRho p.1 ^ 2) * Real.cosh_sq_sub_sinh_sq p.2 - hρ2
  have e : misnerLift p = adsChartInv 0 (⟨misnerAmb p, hq⟩ : kModel (-1) 2) :=
    ext_iff'.2 ⟨by simp [misnerLift, adsChartInv, misnerAmb], rfl⟩
  have hc : adsCoverMap (misnerLift p) = misnerAmb p := by
    rw [e]
    exact congrArg Subtype.val (adsCover_adsChartInv (n := 0) (q := ⟨misnerAmb p, hq⟩)
      (by change (0 : ℝ) < (-1) ^ (0 : ℤ) * p.1.1; simpa using hx))
  have hs : (misnerLift p).space 1 = misnerRho p.1 * Real.cosh p.2 := rfl
  refine ⟨⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _, ?_⟩, hc, ?_⟩
  · rw [hc, hs]
    change |misnerRho p.1 * Real.sinh p.2| < _
    rw [abs_mul, abs_of_pos hρ, mul_lt_mul_iff_right₀ hρ, Real.abs_sinh]
    exact (Real.sinh_lt_cosh _).trans_eq (Real.cosh_abs _)
  · exact misnerRapidity_eq hρ (by rw [hc]; rfl) rfl

theorem injOn_adsCover_misner : InjOn adsCover misnerDomain := by
  intro z hz w hw h
  have key : ∀ z ∈ misnerDomain, z ∈ adsChart (d := 2) 0 := fun z hz => by
    have h1 := hz.1; have h2 := hz.2.1
    constructor <;> push_cast <;> linarith
  rw [← adsChartInv_adsCover (key z hz), h, adsChartInv_adsCover (key w hw)]

theorem continuousOn_misnerLift : ContinuousOn misnerLift {p | p.1 ∈ misnerBase} := by
  have hρ : Continuous fun p : (ℝ × ℝ) × ℝ => misnerRho p.1 := by unfold misnerRho; fun_prop
  have hS : Continuous fun p : (ℝ × ℝ) × ℝ => misnerRho p.1 * Real.sinh p.2 :=
    hρ.mul (Real.continuous_sinh.comp continuous_snd)
  have hC : Continuous fun p : (ℝ × ℝ) × ℝ => misnerRho p.1 * Real.cosh p.2 :=
    hρ.mul (Real.continuous_cosh.comp continuous_snd)
  refine AdSCover.continuous_mk.comp_continuousOn (ContinuousOn.prodMk
    (Real.continuous_arctan.comp_continuousOn (hS.continuousOn.div (by fun_prop) fun p hp => ?_))
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).continuousOn)
  · exact ((Real.sqrt_nonneg _).trans_lt hp).ne'
  · fin_cases i
    · exact continuous_fst.snd
    · exact hC

/-- **The coordinates `((x₀, y₁), f)` on `U`.** -/
def misnerCoord : misner.Coord misnerBase where
  homeo :=
    { toFun := fun w => (⟨((adsCoverMap w.1).1, w.1.space 0), (misner_spec w.2).1⟩, misnerRapidity w.1)
      invFun := fun p => ⟨misnerLift ((p.1 : ℝ × ℝ), p.2), (misnerLift_spec (p := ((p.1 : ℝ × ℝ), p.2)) p.1.2).1⟩
      left_inv := fun w => Subtype.ext (by
        obtain ⟨h1, -, -, h4, h5⟩ := misner_spec w.2
        obtain ⟨k1, k2, -⟩ := misnerLift_spec
          (p := (((adsCoverMap w.1).1, w.1.space 0), misnerRapidity w.1)) h1
        refine injOn_adsCover_misner k1 w.2 (Subtype.ext (k2.trans ?_))
        exact kAmb2_ext rfl h4.symm rfl h5.symm)
      right_inv := fun p => by
        obtain ⟨-, k2, k3⟩ := misnerLift_spec (p := ((p.1 : ℝ × ℝ), p.2)) p.1.2
        exact Prod.ext (Subtype.ext (Prod.ext (congrArg (fun q : KAmb 2 => q.1) k2) rfl)) k3
      continuous_toFun := (((continuous_fst.comp (continuous_adsCoverMap.comp continuous_subtype_val)).prodMk
        ((continuous_space_apply 0).comp continuous_subtype_val)).subtype_mk _).prodMk
        (continuousOn_misnerRapidity.comp_continuous continuous_subtype_val fun w => w.2)
      continuous_invFun := Continuous.subtype_mk (continuousOn_misnerLift.comp_continuous
        (f := fun p : misnerBase × ℝ => ((p.1 : ℝ × ℝ), p.2)) (by fun_prop) fun p => p.1.2) _ }
  snd _ := rfl
  fst s w := Subtype.ext (Prod.ext (adsBoost_coords s w.1).1 (adsBoost_coords s w.1).2.2.1)

/-- `{x₀ > √(1 + y₁²)} ≃ₜ ℝ × ]0, ∞[` by `(x₀, y₁) ↦ (y₁, x₀ − √(1 + y₁²))`. -/
def misnerBaseHomeo : misnerBase ≃ₜ ℝ × Ioi (0 : ℝ) where
  toFun p := ((p : ℝ × ℝ).2, ⟨(p : ℝ × ℝ).1 - √(1 + (p : ℝ × ℝ).2 ^ 2), mem_Ioi.2 (sub_pos.2 p.2)⟩)
  invFun q := ⟨((q.2 : ℝ) + √(1 + q.1 ^ 2), q.1), by
    have h : (0 : ℝ) < q.2 := q.2.2
    change √(1 + q.1 ^ 2) < (q.2 : ℝ) + √(1 + q.1 ^ 2)
    linarith⟩
  left_inv p := Subtype.ext (Prod.ext (sub_add_cancel _ _) rfl)
  right_inv q := Prod.ext rfl (Subtype.ext (add_sub_cancel_right _ _))
  continuous_toFun := (continuous_subtype_val.snd).prodMk (Continuous.subtype_mk (by fun_prop) _)
  continuous_invFun := continuous_induced_rng.2
    (by fun_prop : Continuous fun q : ℝ × Ioi (0 : ℝ) => ((q.2 : ℝ) + √(1 + q.1 ^ 2), q.1))

/-! ### The orbits of the boosts in `U` are future time-like -/

/-- **`KLt` along the orbits**: `π Φ_{s₂} w` is in the local chronological future of `π Φ_{s₁} w`, `s₁ < s₂` close. -/
theorem exists_klt_misner {w : AdSCover 2} (hw : w ∈ misnerDomain) : ∃ δ > 0, ∀ s₁ s₂, s₁ < s₂ → s₂ < s₁ + δ →
    KLt (-1) (adsCover (adsBoost s₁ w) : KAmb 2) (adsCover (adsBoost s₂ w) : KAmb 2) := by
  obtain ⟨hx, hρ, hρ2, ht, hy⟩ := misner_spec hw
  have hx0 : 0 < (adsCoverMap w).1 := (Real.sqrt_nonneg _).trans_lt hx
  set ρ := misnerRho ((adsCoverMap w).1, w.space 0)
  have hc : ∀ᶠ u : ℝ in 𝓝 0, ρ ^ 2 * (Real.cosh u - 1) < 2 :=
    (by fun_prop : Continuous fun u : ℝ => ρ ^ 2 * (Real.cosh u - 1)).continuousAt.eventually_lt
      continuousAt_const (by simp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hc
  refine ⟨δ, hδ, fun s₁ s₂ h12 h3 => ?_⟩
  have h4 := hball (y := s₂ - s₁) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
  have h5 : 1 < Real.cosh (s₂ - s₁) := Real.one_lt_cosh.2 (by linarith)
  have hq := (mem_kModel_coord _).1 (adsCoverMap_mem w)
  have hs : ∀ i, (adsCoverMap w).2.2 i = w.space i := fun _ => rfl
  rw [hs, hs] at hq
  obtain ⟨a0, a1, a2, a3⟩ := adsBoost_coords s₁ w
  obtain ⟨b0, b1, b2, b3⟩ := adsBoost_coords s₂ w
  have hP : kPolar (-1) (adsCover (adsBoost s₁ w) : KAmb 2) (adsCover (adsBoost s₂ w) : KAmb 2) =
      1 - ρ ^ 2 * (Real.cosh (s₂ - s₁) - 1) := by
    rw [kPolar_coord, Real.cosh_sub]
    simp only [coe_adsCover]
    have ha : ∀ i, (adsCoverMap (adsBoost s₁ w)).2.2 i = (adsBoost s₁ w).space i := fun _ => rfl
    have hb : ∀ i, (adsCoverMap (adsBoost s₂ w)).2.2 i = (adsBoost s₂ w).space i := fun _ => rfl
    rw [ha, ha, hb, hb, a0, a1, a2, a3, b0, b1, b2, b3, hρ2]
    linear_combination hq
  rw [klt_neg_one_iff (adsCover _).2 (adsCover _).2, hP]
  refine ⟨by linarith, by nlinarith [pow_pos hρ 2], ?_⟩
  simp only [adsTime, coe_adsCover, a0, a1, b0, b1]
  have k1 : ∀ s, Real.cosh s * (adsCoverMap w).2.1 + Real.sinh s * w.space 1 = ρ * Real.sinh (misnerRapidity w + s) :=
    fun s => by rw [Real.sinh_add]; nth_rw 1 [ht, hy]; ring
  rw [k1, k1, ← mul_sub, ← mul_sub]
  exact mul_pos hx0 (mul_pos hρ (sub_pos.2 (Real.sinh_lt_sinh.2 (by linarith))))

/-- **Every point of `U/⟨Φ_ζ⟩` is on a closed time-like curve**, the orbit `s ↦ [Φ_{s|ζ|} w]`. -/
theorem isClosedCurve_misner (hζ : ζ ≠ 0) (w : misner.Dom ζ) :
    (misner.quot hζ).IsClosedCurve (KLt (-1)) fun s => orbitMk (Multiplicative ℤ)
      (Datum.Dom.mk (adsBoost (s * |ζ|) w.pt) (adsBoost_mem_misner _ w.pt_mem) : misner.Dom ζ) := by
  obtain ⟨δ, hδ, h⟩ := exists_klt_misner w.pt_mem
  exact Datum.isClosedCurve_orbit misnerCoord hζ w hδ h

/-- **The velocity of the closed curve**: `s ↦ π Φ_{s|ζ|} w` has a derivative `v` with `⟨v, v⟩ = −ζ² (y₂² − t²)`, the same at
every `s`. -/
theorem hasDerivAt_misner_orbit (ζ : ℝ) (w : AdSCover 2) (s : ℝ) :
    ∃ v : KAmb 2, HasDerivAt (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w) : KAmb 2)) v s ∧
      kMetric (-1) v = -(ζ ^ 2 * (w.space 1 ^ 2 - (adsCoverMap w).2.1 ^ 2)) := by
  have hr : adsBTZRate (|ζ| * (2 * π)) = |ζ| := by unfold adsBTZRate; field_simp
  have h := (adsBTZKilling_flow (|ζ| * (2 * π)) (adsCoverMap w)).1 s
  rw [hr] at h
  have e : (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w) : KAmb 2)) =
      fun s => (adsBTZGamma (|ζ| * s) : KAmb 2 ≃ₗ[ℝ] KAmb 2) (adsCoverMap w) := by
    funext s; rw [mul_comm]; exact (isAdsLift_adsBoost _).coe w
  refine ⟨_, e ▸ h, ?_⟩
  rw [(adsBTZKilling_spec _ _).2, adsBTZMass, hr, sq_abs, adsBTZGamma_eq_toLp]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hs : (adsCoverMap w).2.2 1 = w.space 1 := rfl
  rw [hs]
  linear_combination (ζ ^ 2 * ((adsCoverMap w).2.1 ^ 2 - w.space 1 ^ 2)) * Real.cosh_sq_sub_sinh_sq (|ζ| * s)

/-- **The length of the closed curve** through `[w]` is `|ζ| √(y₂² − t²)`: the integral of `√(−⟨v, v⟩)`. -/
theorem integral_misner_orbit (ζ : ℝ) (w : AdSCover 2) :
    ∫ s in (0 : ℝ)..1, √(-kMetric (-1) (deriv (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w) : KAmb 2)) s)) =
      |ζ| * √(w.space 1 ^ 2 - (adsCoverMap w).2.1 ^ 2) := by
  have h : ∀ s : ℝ, √(-kMetric (-1) (deriv (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w) : KAmb 2)) s)) =
      |ζ| * √(w.space 1 ^ 2 - (adsCoverMap w).2.1 ^ 2) := fun s => by
    obtain ⟨v, hv, hm⟩ := hasDerivAt_misner_orbit ζ w s
    rw [hv.deriv, hm, neg_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rw [intervalIntegral.integral_congr fun s _ => h s, intervalIntegral.integral_const, sub_zero, one_smul]

/-! ### The half-planes `S_a` and the region `V` between two of them -/

/-- `f (Φ_s w) = f w + s` on `U`. -/
theorem misnerRapidity_adsBoost (s : ℝ) {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    misnerRapidity (adsBoost s w) = misnerRapidity w + s := misner.shift s w hw

/-- **The half-plane `S_a = {f = a}`** of `U`, `S_a = {t cosh a = y₂ sinh a}`. -/
def misnerHalfPlane (a : ℝ) : Set (AdSCover 2) := {w | w ∈ misnerDomain ∧ misnerRapidity w = a}

/-- **`S_a` is a half of a totally geodesic plane**: `{t cosh a = y₂ sinh a, |θ| < π/2, y₂ > 0}`. -/
theorem mem_misnerHalfPlane_iff {a : ℝ} {w : AdSCover 2} : w ∈ misnerHalfPlane a ↔
    (-(π / 2) < w.angle ∧ w.angle < π / 2) ∧ 0 < w.space 1 ∧
      (adsCoverMap w).2.1 * Real.cosh a = w.space 1 * Real.sinh a := by
  constructor
  · rintro ⟨hw, rfl⟩
    obtain ⟨-, h2, -, h4, h5⟩ := misner_spec hw
    refine ⟨⟨hw.1, hw.2.1⟩, (abs_nonneg _).trans_lt hw.2.2, ?_⟩
    nth_rw 1 [h4, h5]; ring
  · rintro ⟨h1, h2, h3⟩
    have hC := Real.cosh_pos a
    have ht : (adsCoverMap w).2.1 = w.space 1 / Real.cosh a * Real.sinh a := by field_simp; exact h3
    have hy : w.space 1 = w.space 1 / Real.cosh a * Real.cosh a := by field_simp
    have hd := div_pos h2 hC
    refine ⟨⟨h1.1, h1.2, ?_⟩, misnerRapidity_eq hd ht hy⟩
    rw [ht]; nth_rw 2 [hy]
    rw [abs_mul, abs_of_pos hd, mul_lt_mul_iff_right₀ hd, Real.abs_sinh]
    exact (Real.sinh_lt_cosh _).trans_eq (Real.cosh_abs _)

/-- **`Φ_s S_a = S_{a+s}`.** -/
theorem adsBoost_image_misnerHalfPlane (s a : ℝ) : adsBoost s '' misnerHalfPlane a = misnerHalfPlane (a + s) := by
  ext w
  constructor
  · rintro ⟨v, ⟨hv, rfl⟩, rfl⟩
    exact ⟨adsBoost_mem_misner s hv, misnerRapidity_adsBoost s hv⟩
  · rintro ⟨hw, h⟩
    refine ⟨adsBoost (-s) w, ⟨adsBoost_mem_misner _ hw, ?_⟩, ?_⟩
    · rw [misnerRapidity_adsBoost _ hw, h]; ring
    · rw [← adsBoost_add, add_neg_cancel, adsBoost_zero]; rfl

/-- The points of `U` with `f = 0` have `θ = 0`; more generally `f` has the sign of `θ`. -/
theorem misnerRapidity_pos_iff {w : AdSCover 2} (hw : w ∈ misnerDomain) :
    (0 < misnerRapidity w ↔ 0 < w.angle) ∧ (misnerRapidity w = 0 ↔ w.angle = 0) := by
  obtain ⟨-, h2, -, h4, -⟩ := misner_spec hw
  have hr := adsRad_pos w.space
  have h5 : adsRad w.space * Real.sin w.angle = misnerRho ((adsCoverMap w).1, w.space 0) *
      Real.sinh (misnerRapidity w) := h4
  have hpi := pi_pos
  have h6 : 0 < Real.sin w.angle ↔ 0 < w.angle := by
    refine ⟨fun h => ?_, fun h => Real.sin_pos_of_pos_of_lt_pi h (by linarith [hw.2.1])⟩
    by_contra hc
    exact absurd h (not_lt.2 (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hc) (by linarith [hw.1])))
  have h7 : Real.sin w.angle = 0 ↔ w.angle = 0 :=
    Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [hw.1]) (by linarith [hw.2.1])
  constructor
  · rw [← Real.sinh_pos_iff, ← mul_pos_iff_of_pos_left h2, ← h5, mul_pos_iff_of_pos_left hr, h6]
  · rw [← Real.sinh_eq_zero, ← mul_eq_zero_iff_left h2.ne', ← h5, mul_eq_zero_iff_left hr.ne', h7]

/-- The orbits rise in the chronological order of `ũAdS₃`. -/
theorem lt_adsBoost {w : AdSCover 2} (hw : w ∈ misnerDomain) {s : ℝ} (hs : 0 < s) :
    adsCoverCausality.lt ⊤ w (adsBoost s w) := by
  obtain ⟨δ, hδ, h⟩ := exists_klt_misner hw
  rw [adsCoverCausality_lt_iff]
  have hc : Continuous fun u : ℝ => adsBoost (u * s) w := by
    have := (misnerCoord.continuous_flow (ζ := 1) (Datum.Dom.mk w hw)).comp (continuous_id.mul (continuous_const (y := s)))
    exact Datum.Dom.continuous_pt.comp this
  refine Relation.TransGen.single ⟨fun u => adsBoost (u * s) w, ⟨hc.continuousOn, fun u _ =>
    ⟨δ / (2 * s), by positivity, fun a ha b hb hab => h _ _ (by nlinarith) ?_⟩⟩, fun _ _ => trivial, ?_, ?_⟩
  · have h3 : b - a < δ / s := by
      have h5 : δ / s = δ / (2 * s) + δ / (2 * s) := by field_simp; ring
      linarith [ha.1.1, hb.1.2]
    rw [lt_div_iff₀ hs] at h3
    linarith
  · simp only [zero_mul]; rw [adsBoost_zero]; rfl
  · simp only [one_mul]

/-- **`V`, the region between `S_a` and `S_b`, `a < b`, is the intersection of the future of `S_a` and the past of `S_b`**, in `ũAdS₃`
(l.1352–1353). -/
theorem misnerWedge_eq {a b : ℝ} (hab : a < b) : {w | w ∈ misnerDomain ∧ misnerRapidity w ∈ Ioo a b} =
    adsCoverCausality.Iplus ⊤ (misnerHalfPlane a) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane b) := by
  have hinv : ∀ (s : ℝ) (w : AdSCover 2), adsBoost s (adsBoost (-s) w) = w := fun s w => by
    rw [← adsBoost_add, add_neg_cancel, adsBoost_zero]; rfl
  ext w
  constructor
  · rintro ⟨hw, h1, h2⟩
    constructor
    · refine ⟨adsBoost (-(misnerRapidity w - a)) w, ⟨adsBoost_mem_misner _ hw, ?_⟩, ?_⟩
      · rw [misnerRapidity_adsBoost _ hw]; ring
      · have := lt_adsBoost (adsBoost_mem_misner (-(misnerRapidity w - a)) hw) (sub_pos.2 h1)
        rwa [hinv] at this
    · refine ⟨adsBoost (b - misnerRapidity w) w, ⟨adsBoost_mem_misner _ hw, ?_⟩, lt_adsBoost hw (sub_pos.2 h2)⟩
      rw [misnerRapidity_adsBoost _ hw]; ring
  · rintro ⟨h1, h2⟩
    have hS : ∀ c, adsBoost (-c) '' misnerHalfPlane c = misnerHalfPlane 0 := fun c => by
      rw [adsBoost_image_misnerHalfPlane, add_neg_cancel]
    have hS0 : ∀ z ∈ misnerHalfPlane 0, z.angle = 0 := fun z hz => (misnerRapidity_pos_iff hz.1).2.1 hz.2
    -- `Φ_{−a} w` is above `{θ = 0}`, `Φ_{−b} w` below
    have k1 : 0 < (adsBoost (-a) w).angle := by
      have := mem_image_of_mem (adsBoost (-a)) h1
      rw [(isAdsLift_adsBoost _).image_iplus, hS] at this
      obtain ⟨z, hz, hlt⟩ := this
      have := (adsSphDist_nonneg _ _).trans_lt (adsSphDist_lt_of_adsCoverCausality_lt hlt)
      rw [hS0 z hz] at this; linarith
    have k2 : (adsBoost (-b) w).angle < 0 := by
      have := mem_image_of_mem (adsBoost (-b)) h2
      rw [(isAdsLift_adsBoost _).image_iminus, hS] at this
      obtain ⟨z, hz, hlt⟩ := this
      have := (adsSphDist_nonneg _ _).trans_lt (adsSphDist_lt_of_adsCoverCausality_lt hlt)
      rw [hS0 z hz] at this; linarith
    set v := adsBoost (-b) w with hv
    have e : adsBoost (-a) w = adsBoost (b - a) v := by rw [hv, ← adsBoost_add, show b - a + -b = -a by ring]
    rw [e] at k1
    have n1 : v ∉ adsCoverCausality.Iplus ⊤ adsInstLift := fun h => by
      rw [mem_iplus_adsInstLift_iff] at h; linarith [h.1]
    have n2 : adsBoost (b - a) v ∉ adsCoverCausality.Iminus ⊤ adsInstLift := fun h => by
      rw [mem_iminus_adsInstLift_iff] at h; linarith [h.1]
    have n3 : v ∉ adsCoverCausality.Iminus ⊤ adsInstLift := (adsBoost_mem_futures _ _).2.not.1 n2
    have n4 : adsBoost (b - a) v ∉ adsCoverCausality.Iplus ⊤ adsInstLift := (adsBoost_mem_futures _ _).1.not.2 n1
    have hpi := pi_pos
    -- `t(v) < 0 < t(Φ v)`
    have t1 : (adsCoverMap v).2.1 < 0 ∧ -|v.space 1| ≤ (adsCoverMap v).2.1 := by
      rw [mem_iminus_adsInstLift_iff] at n3
      have h5 : -(π / 2) < v.angle := by
        by_contra hc; exact n3 ⟨k2, Or.inl (not_lt.1 hc)⟩
      refine ⟨mul_neg_of_pos_of_neg (adsRad_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt k2 (by linarith)), ?_⟩
      by_contra hc; exact n3 ⟨k2, Or.inr (by linarith)⟩
    have t2 : 0 < (adsCoverMap (adsBoost (b - a) v)).2.1 := by
      rw [mem_iplus_adsInstLift_iff] at n4
      have h5 : (adsBoost (b - a) v).angle < π / 2 := by
        by_contra hc; exact n4 ⟨k1, Or.inl (not_lt.1 hc)⟩
      exact mul_pos (adsRad_pos _) (Real.sin_pos_of_pos_of_lt_pi k1 (by linarith))
    rw [(adsBoost_coords (b - a) v).2.1] at t2
    have hC := Real.cosh_pos (b - a)
    have hSh : 0 < Real.sinh (b - a) := Real.sinh_pos_iff.2 (sub_pos.2 hab)
    have hSC := Real.sinh_lt_cosh (b - a)
    have y1 : 0 < v.space 1 := by
      by_contra hc
      nlinarith [mul_nonneg hSh.le (neg_nonneg.2 (not_lt.1 hc)), mul_pos hC (neg_pos.2 t1.1)]
    have hvU : v ∈ misnerDomain := by
      refine mem_misnerDomain_iff.2 ⟨n1, n3, ?_⟩
      rw [abs_of_pos y1] at t1
      rw [abs_of_neg t1.1]
      rcases t1.2.lt_or_eq with h | h
      · linarith
      · rw [← h] at t2; nlinarith
    have hwv : w = adsBoost b v := (hinv b w).symm
    have hwU : w ∈ misnerDomain := hwv ▸ adsBoost_mem_misner b hvU
    refine ⟨hwU, ?_, ?_⟩
    · have := (misnerRapidity_pos_iff (adsBoost_mem_misner (b - a) hvU)).1.2 k1
      rw [← e] at this
      have h5 := misnerRapidity_adsBoost (-a) hwU
      linarith
    · obtain ⟨p1, p2⟩ := misnerRapidity_pos_iff hvU
      have h6 : misnerRapidity v < 0 := by
        rcases lt_trichotomy (misnerRapidity v) 0 with h | h | h
        · exact h
        · linarith [p2.1 h]
        · linarith [p1.1 h]
      have h5 := misnerRapidity_adsBoost (-b) hwU
      rw [← hv] at h5
      linarith

/-- **`S_a` has boundary `c̃`**: its closure in `ũAdS₃` is the disjoint union `S_a ∪ c̃`. -/
theorem closure_misnerHalfPlane (a : ℝ) : closure (misnerHalfPlane a) = misnerHalfPlane a ∪ adsInstLift ∧
    Disjoint (misnerHalfPlane a) adsInstLift := by
  have h0 : misnerHalfPlane 0 = {w | w.angle = 0 ∧ 0 < w.space 1} := by
    ext w
    rw [mem_misnerHalfPlane_iff, Real.cosh_zero, Real.sinh_zero, mul_one, mul_zero]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have h4 : Real.sin w.angle = 0 := (mul_eq_zero.1 h3).resolve_left (adsRad_pos _).ne'
      exact ⟨(Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [pi_pos]) (by linarith [pi_pos])).1 h4, h2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨by rw [h1]; constructor <;> linarith [pi_pos], h2, ?_⟩
      change adsRad _ * Real.sin w.angle = 0
      rw [h1, Real.sin_zero, mul_zero]
  have hc : adsInstLift = {w | w.angle = 0 ∧ w.space 1 = 0} := by
    rw [adsInstLift_eq_range]
    ext w
    constructor
    · rintro ⟨b, rfl⟩; exact ⟨rfl, adsPhoton_smul_one b⟩
    · rintro ⟨h1, h2⟩; exact ⟨w.space 0, ext_iff'.2 ⟨h1.symm, (adsBTZ_space_eq h2).symm⟩⟩
  have h1 : closure (misnerHalfPlane 0) = misnerHalfPlane 0 ∪ adsInstLift := by
    have hcl : IsClosed {w : AdSCover 2 | w.angle = 0 ∧ 0 ≤ w.space 1} :=
      (isClosed_eq continuous_angle continuous_const).inter
        (isClosed_le continuous_const (continuous_space_apply 1))
    refine Subset.antisymm ?_ (union_subset subset_closure ?_)
    · refine (closure_minimal (fun w hw => ?_) hcl).trans fun w hw => ?_
      · rw [h0] at hw; exact ⟨hw.1, hw.2.le⟩
      · rw [h0, hc]
        rcases hw.2.lt_or_eq with h | h
        · exact Or.inl ⟨hw.1, h⟩
        · exact Or.inr ⟨hw.1, h.symm⟩
    · intro w hw
      rw [hc] at hw
      have hl : Tendsto (fun e : ℝ => mk 0 (w.space + e • eSp 1)) (𝓝[>] 0) (𝓝 w) := by
        have : Continuous fun e : ℝ => mk 0 (w.space + e • eSp 1) :=
          AdSCover.continuous_mk' continuous_const (by fun_prop)
        have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        have e : mk 0 (w.space + (0 : ℝ) • eSp 1) = w := ext_iff'.2 ⟨hw.1.symm, by simp⟩
        rwa [e] at h
      refine mem_closure_of_tendsto hl ?_
      filter_upwards [self_mem_nhdsWithin] with e he
      rw [h0]
      refine ⟨rfl, ?_⟩
      change 0 < w.space 1 + (e • eSp 1 : EuclideanSpace ℝ (Fin 2)) 1
      rw [hw.2]; simpa [eSp] using he
  have h2 : adsBoost a '' misnerHalfPlane 0 = misnerHalfPlane a := by
    rw [adsBoost_image_misnerHalfPlane, zero_add]
  have h3 : adsBoost a '' adsInstLift = adsInstLift := adsBoost_image_line a subset_union_left
  refine ⟨by rw [← h2, ← (adsBoost a).image_closure, h1, image_union, h2, h3], ?_⟩
  rw [Set.disjoint_left]
  intro w hw h
  rw [hc] at h
  linarith [(mem_misnerHalfPlane_iff.1 hw).2.1, h.2]

/-! ## 4. The third case, `E/⟨γ₀⟩` for the space-like `c̃` -/

/-- **`E = I⁺(c̃) ∩ I⁻(c̃₊)`, `c̃` space-like, with the boosts and the rapidity**, is a datum of the same construction. -/
def static : Datum where
  U := adsGeodOpens
  γ := adsBTZGamma
  Φ := adsBoost
  f := adsRapidity
  lift := isAdsLift_adsBoost
  add := adsBoost_add
  image s := by
    have hc : adsBoost s '' adsInstLift = adsInstLift := adsBoost_image_line s subset_union_left
    change adsBoost s '' adsGeodDomain = adsGeodDomain
    rw [adsGeodDomain, image_inter (adsBoost s).injective, (isAdsLift_adsBoost s).image_iplus,
      (isAdsLift_adsBoost s).image_iminus, (isAdsLift_adsBoost s).image_adsConjGeod, hc]
  cont := continuousOn_iff_continuous_restrict.2 (continuous_adsRapidity_pt 0)
  shift s w hw := by rw [adsBoost_eq s (Or.inl hw), adsRapidity_adsBTZMap s hw]

/-- The action of the construction is the one of `GX.adsBTZ`. -/
theorem static_pt_smul {ζ : ℝ} (n : Multiplicative ℤ) (w : static.Dom ζ) :
    (n • w).pt = (n • (AdSBTZDomain.mk w.pt w.pt_mem : AdSBTZDomain ζ)).pt :=
  adsBoost_eq _ (Or.inl w.pt_mem)

/-! ## 5. The statements in one piece, and the instances -/

/-- **The construction (0)**, for every datum `D` and every `ζ ≠ 0`: `n • w = Φ_{nζ} w` is an action of `ℤ` on `U` by lifts of elements of `G₋₁`,
by isomorphisms, free and properly discontinuous (both halves); the quotient is a regular Hausdorff singular κ-structure at
`κ = −1` and the class map is a local isomorphism at every point; every slice `{a < f ≤ a + |ζ|}` meets each orbit once. -/
theorem construction_printed (D : Datum) {ζ : ℝ} (hζ : ζ ≠ 0) :
    (∀ (n : Multiplicative ℤ) (w : D.Dom ζ), (n • w).pt = D.Φ (n.toAdd * ζ) w.pt ∧
      adsCover (n • w).pt = D.γ (n.toAdd * ζ) • adsCover w.pt) ∧
    (D.str ζ).IsQuotientAction (Multiplicative ℤ) ∧
    (∀ (n : Multiplicative ℤ) (w : D.Dom ζ), n • w = w → n = 1) ∧
    IsProperlyDiscontinuous (Multiplicative ℤ) (D.Dom ζ) ∧
    (D.quot hζ).sing = ∅ ∧ T2Space (Orbits (Multiplicative ℤ) (D.Dom ζ)) ∧
    (∀ x : D.Dom ζ, ∃ ψ : OpenPartialHomeomorph (D.Dom ζ) (Orbits (Multiplicative ℤ) (D.Dom ζ)),
      x ∈ ψ.source ∧ (ψ : D.Dom ζ → _) = orbitMk (Multiplicative ℤ) ∧ (D.str ζ).IsIso (D.quot hζ) ψ) ∧
    ∀ (a : ℝ) (w : D.Dom ζ), ∃! n : Multiplicative ℤ, D.f (n • w).pt ∈ Ioc a (a + |ζ|) :=
  ⟨fun _ _ => ⟨rfl, D.lift _ _⟩, Datum.isQuotientAction hζ, Datum.free hζ, Datum.isProperlyDiscontinuous hζ,
    Datum.quot_sing hζ, Datum.t2Space_quot hζ, Datum.exists_isIso_quot hζ, Datum.existsUnique_smul_mem hζ⟩

/-- **(1) The light-like case** (l.1450–1453), at the geodesic of record `c̃`, for every `ζ ≠ 0`; the quotient `E/⟨U_ζ⟩` is
`photon.quot`, with the properties of `construction_printed`.
(a) `E = I⁺(c̃) ∩ I⁻(c̃₊)`, on which `π` is injective, with image `{t − y₁ > 0}`; `U_ζ` fixes `c̃` pointwise.
(b) For `a₁ < a₂` with `a₂ − a₁ = |ζ|`: `U_{a₂−a₁}` carries `P₁` onto `P₂`, and `W ∪ P₂` meets each orbit of `⟨U_ζ⟩` once.
(c) `E/⟨U_ζ⟩ ≃ₜ (ℝ × ]0, ∞[) × ℝ/ζℤ` by `((x₀, n), a mod ζ)`, and it is homeomorphic to `(]−1, 1[ × S¹) × ℝ`.
(d) `Θ` is a homeomorphism of `{(τ, r, φ) | r > 0}`, `φ ∈ ℝ/2πℤ`, onto the whole quotient; `Θ(τ, r, φ mod 2π)` is the class of any point of
`E` with `x₀ = r τ`, `n = 2πr/|ζ|`, `a = ζφ/2π`, and there is one; and in every chart of the structure, at every point, the metric is
formula (2) of [BTZ] with `M = 0`, `J = 0`, `l = 1`. -/
theorem photon_printed {ζ : ℝ} (hζ : ζ ≠ 0) :
    ((photon.U : Set (AdSCover 2)) = adsCoverCausality.Iplus ⊤ adsPhotonGeod ∩
        adsCoverCausality.Iminus ⊤ (adsConjGeod adsPhotonGeod) ∧ InjOn adsCover (photon.U : Set (AdSCover 2)) ∧
      adsCover '' (photon.U : Set (AdSCover 2)) = {q : kModel (-1) 2 | 0 < (q : KAmb 2).2.1 - (q : KAmb 2).2.2 0} ∧
      ∀ w ∈ adsPhotonGeod, photon.Φ ζ w = w) ∧
    (∀ a₁ a₂ : ℝ, a₂ - a₁ = |ζ| →
      adsPhotonU (a₂ - a₁) '' adsLineLeaf adsPhotonGeod (adsPhotonPlane a₁) =
        adsLineLeaf adsPhotonGeod (adsPhotonPlane a₂) ∧
      ∀ w : photon.Dom ζ, ∃! n : Multiplicative ℤ, (n • w).pt ∈
        adsLineWedge adsPhotonGeod adsPhotonPlane a₁ a₂ ∪ adsLineLeaf adsPhotonGeod (adsPhotonPlane a₂)) ∧
    ((∀ w : photon.Dom ζ, ((photonCoord.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w)).1.1,
        ((photonCoord.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w)).1.2 : ℝ),
        (photonCoord.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w)).2) =
          ((adsCoverMap w.pt).1, adsPhotonN w.pt, (adsPhotonSlope w.pt : AddCircle ζ))) ∧
      Nonempty (Orbits (Multiplicative ℤ) (photon.Dom ζ) ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ)) ∧
    ((photonChart hζ).source = {p | 0 < p.2.1} ∧ (photonChart hζ).target = univ ∧
      (∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 →
        (∃ w : photon.Dom ζ, (adsCover w.pt : KAmb 2) = photonPsi ζ p) ∧
        ∀ w : photon.Dom ζ, (adsCover w.pt : KAmb 2) = photonPsi ζ p →
          photonChart hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) = orbitMk (Multiplicative ℤ) w) ∧
      ∀ p : ℝ × ℝ × ℝ, 0 < p.2.1 → ∀ e ∈ (photon.quot hζ).atlas,
        photonChart hζ (p.1, p.2.1, (p.2.2 : AddCircle (2 * π))) ∈ e.source →
        DifferentiableAt ℝ (fun q : ℝ × ℝ × ℝ =>
          (e (photonChart hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p ∧
        ∀ v, kMetric (-1) (fderiv ℝ (fun q : ℝ × ℝ × ℝ =>
          (e (photonChart hζ (q.1, q.2.1, (q.2.2 : AddCircle (2 * π)))) : KAmb 2)) p v) =
            btzMetric 0 0 1 p.2.1 v) := by
  refine ⟨⟨rfl, injOn_adsCover_photon, image_adsCover_photon, fun w hw => adsPhotonU_fix hw⟩,
    fun a₁ a₂ h => ⟨?_, fun w => ?_⟩, ⟨fun w => rfl, ⟨(photonCoord.orbitsHomeo ζ).trans (annulusHomeo hζ)⟩⟩,
    (photonChart_source_target hζ).1, (photonChart_source_target hζ).2,
    fun p hp => ⟨⟨_, photonLiftChart_spec hζ hp⟩, fun w hw => ?_⟩, fun p hp e he hs => photon_metric hζ hp he hs⟩
  · rw [isAdsPhotonData_record.image_leaf, add_sub_cancel]
  · have h1 := Datum.existsUnique_smul_mem hζ a₁ w
    rw [← h, add_sub_cancel] at h1
    refine (existsUnique_congr fun n => ?_).1 h1
    have hm : (n • w).pt ∈ adsBetween adsPhotonGeod := (n • w).pt_mem
    have h2 : a₁ < a₂ := by have := abs_pos.2 hζ; linarith
    rw [mem_union, mem_adsLineWedge_photon, mem_adsLineLeaf_photon]
    change adsPhotonSlope _ ∈ Ioc a₁ a₂ ↔ _
    simp only [hm, true_and]
    rw [← Ioo_union_right h2]; rfl
  · rw [photonChart_spec]
    refine congrArg _ (Datum.Dom.ext (injOn_adsCover_photon (Datum.Dom.pt_mem (photonLiftChart hζ p)) w.pt_mem (Subtype.ext ?_)))
    rw [photonLiftChart_spec hζ hp, hw]

/-- **(2) The Misner case** (l.1351–1358), at the space-like geodesic of record `c̃`, for every `ζ ≠ 0`; the quotient `U/⟨Φ_ζ⟩` is `misner.quot`, with
the properties of `construction_printed`.
(a) `U = {|θ| < π/2, |t| < y₂}` is the side `|t| < y₂` of the part of `ũAdS₃` outside `I⁺(c̃) ∪ I⁻(c̃)`; the boost `Φ_ζ` fixes `c̃` pointwise.
(b) For `a₁ < a₂` with `a₂ − a₁ = |ζ|`: the half-planes `S₁ = S_{a₁}`, `S₂ = S_{a₂}` have closures `S_i ∪ c̃`; the part of `U` between them is
`V = I⁺(S₁) ∩ I⁻(S₂)`; `Φ_{a₂−a₁}` carries `S₁` onto `S₂`; and `V ∪ S₂` meets each orbit of `⟨Φ_ζ⟩` once.
(c) `U/⟨Φ_ζ⟩ ≃ₜ {x₀ > √(1 + y₁²)} × ℝ/ζℤ` by `((x₀, y₁), f mod ζ)`, and it is homeomorphic to `(]−1, 1[ × S¹) × ℝ`.
(d) For every `w ∈ U`, `s ↦ [Φ_{s|ζ|} w]` is a closed time-like curve of the quotient; its velocity in `X₋₁` has the constant square
`−ζ²(y₂² − t²)`, and its length is `|ζ| √(y₂² − t²)`. So every point of the quotient is on a closed time-like curve. -/
theorem misner_printed {ζ : ℝ} (hζ : ζ ≠ 0) :
    ((misner.U : Set (AdSCover 2)) = {w | -(π / 2) < w.angle ∧ w.angle < π / 2 ∧ |(adsCoverMap w).2.1| < w.space 1} ∧
      (∀ w, w ∈ misner.U ↔ w ∉ adsCoverCausality.Iplus ⊤ adsInstLift ∧
        w ∉ adsCoverCausality.Iminus ⊤ adsInstLift ∧ |(adsCoverMap w).2.1| < w.space 1) ∧
      ∀ w ∈ adsInstLift, misner.Φ ζ w = w) ∧
    (∀ a₁ a₂ : ℝ, a₂ - a₁ = |ζ| →
      (∀ a, closure (misnerHalfPlane a) = misnerHalfPlane a ∪ adsInstLift) ∧
      {w | w ∈ misner.U ∧ misnerRapidity w ∈ Ioo a₁ a₂} =
        adsCoverCausality.Iplus ⊤ (misnerHalfPlane a₁) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane a₂) ∧
      adsBoost (a₂ - a₁) '' misnerHalfPlane a₁ = misnerHalfPlane a₂ ∧
      ∀ w : misner.Dom ζ, ∃! n : Multiplicative ℤ, (n • w).pt ∈
        (adsCoverCausality.Iplus ⊤ (misnerHalfPlane a₁) ∩ adsCoverCausality.Iminus ⊤ (misnerHalfPlane a₂)) ∪
          misnerHalfPlane a₂) ∧
    ((∀ w : misner.Dom ζ, (((misnerCoord.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w)).1 : ℝ × ℝ),
        (misnerCoord.orbitsHomeo ζ (orbitMk (Multiplicative ℤ) w)).2) =
          (((adsCoverMap w.pt).1, w.pt.space 0), (misnerRapidity w.pt : AddCircle ζ))) ∧
      Nonempty (Orbits (Multiplicative ℤ) (misner.Dom ζ) ≃ₜ (Ioo (-1 : ℝ) 1 × Circle) × ℝ)) ∧
    (∀ w : misner.Dom ζ,
      ((misner.quot hζ).IsClosedCurve (KLt (-1)) fun s => orbitMk (Multiplicative ℤ)
        (Datum.Dom.mk (adsBoost (s * |ζ|) w.pt) (adsBoost_mem_misner _ w.pt_mem) : misner.Dom ζ)) ∧
      (∀ s : ℝ, ∃ v : KAmb 2, HasDerivAt (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w.pt) : KAmb 2)) v s ∧
        kMetric (-1) v = -(ζ ^ 2 * (w.pt.space 1 ^ 2 - (adsCoverMap w.pt).2.1 ^ 2))) ∧
      ∫ s in (0 : ℝ)..1, √(-kMetric (-1)
          (deriv (fun s : ℝ => (adsCover (adsBoost (s * |ζ|) w.pt) : KAmb 2)) s)) =
        |ζ| * √(w.pt.space 1 ^ 2 - (adsCoverMap w.pt).2.1 ^ 2)) ∧
    ∀ o, ∃ γ, (misner.quot hζ).IsClosedCurve (KLt (-1)) γ ∧ γ 0 = o := by
  refine ⟨⟨rfl, fun w => mem_misnerDomain_iff, fun w hw => adsBoost_line ζ (Or.inl hw)⟩, fun a₁ a₂ h => ?_,
    ⟨fun w => rfl, ⟨((misnerCoord.orbitsHomeo ζ).trans (misnerBaseHomeo.prodCongr (Homeomorph.refl _))).trans
      (annulusHomeo hζ)⟩⟩,
    fun w => ⟨isClosedCurve_misner hζ w, hasDerivAt_misner_orbit ζ w.pt, integral_misner_orbit ζ w.pt⟩, fun o => ?_⟩
  · have h2 : a₁ < a₂ := by have := abs_pos.2 hζ; linarith
    refine ⟨fun a => (closure_misnerHalfPlane a).1, misnerWedge_eq h2, ?_, fun w => ?_⟩
    · rw [adsBoost_image_misnerHalfPlane, add_sub_cancel]
    · have h1 := Datum.existsUnique_smul_mem hζ a₁ w
      rw [← h, add_sub_cancel] at h1
      refine (existsUnique_congr fun n => ?_).1 h1
      have hm : (n • w).pt ∈ misnerDomain := (n • w).pt_mem
      rw [← misnerWedge_eq h2]
      change misnerRapidity _ ∈ Ioc a₁ a₂ ↔ (_ ∧ _) ∨ (_ ∧ _)
      simp only [hm, true_and]
      rw [← Ioo_union_right h2]; rfl
  · obtain ⟨w, rfl⟩ := Quotient.exists_rep o
    refine ⟨_, isClosedCurve_misner hζ w, congrArg (orbitMk (Multiplicative ℤ)) (Datum.Dom.ext ?_)⟩
    change adsBoost (0 * |ζ|) w.pt = w.pt
    rw [zero_mul, adsBoost_zero]; rfl

/-- The point `(x₀, n, a) = (0, 1, 0)` of `E`. -/
def photonPoint : photon.Dom 1 := Datum.Dom.mk (adsPhotonLift (0, 1, 0)) (adsPhotonLift_spec one_pos).1

/-- **Instance of (1), `ζ = 1`**: the point `(x₀, n, a) = (0, 1, 0)`, over `(0, 1, 0, 0)`, is on `P₀`; its image by `U₁` is
`(0, 1, 1)`, over `(0, 3/2, 1/2, 1)`, on `P₁`, a different point of the same class; this class is `Θ(0, 1/2π, 0 mod 2π)`, where the metric is
`−dτ²/4π² + 4π² dr² + dφ²/4π²`; and the quotient has the properties of `photon_printed` and `construction_printed`. -/
theorem photon_instance :
    (adsCoverMap photonPoint.pt = (0, mink3 1 0 0) ∧
      photonPoint.pt ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 0)) ∧
    (adsCoverMap (Multiplicative.ofAdd (1 : ℤ) • photonPoint).pt = (0, mink3 (3 / 2) (1 / 2) 1) ∧
      (Multiplicative.ofAdd (1 : ℤ) • photonPoint).pt ∈ adsLineLeaf adsPhotonGeod (adsPhotonPlane 1)) ∧
    Multiplicative.ofAdd (1 : ℤ) • photonPoint ≠ photonPoint ∧
    orbitMk (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ) • photonPoint) =
      orbitMk (Multiplicative ℤ) photonPoint ∧
    photonChart one_ne_zero (0, 1 / (2 * π), ((0 : ℝ) : AddCircle (2 * π))) =
      orbitMk (Multiplicative ℤ) photonPoint ∧
    (∀ v : ℝ × ℝ × ℝ, btzMetric 0 0 1 (1 / (2 * π)) v =
      -(v.1 ^ 2 / (4 * π ^ 2)) + 4 * π ^ 2 * v.2.1 ^ 2 + v.2.2 ^ 2 / (4 * π ^ 2)) ∧
    (photon.quot one_ne_zero).sing = ∅ := by
  have h0 : adsCoverMap photonPoint.pt = (0, mink3 1 0 0) := by
    refine (adsCoverMap_adsPhotonSec (adsPhotonAmb_mem (p := (0, 1, 0)) one_ne_zero)).trans ?_
    refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp [adsPhotonAmb]
  have hs : adsPhotonSlope photonPoint.pt = 0 := (adsPhotonLift_spec (p := (0, 1, 0)) one_pos).2.2.2
  have h1 : (Multiplicative.ofAdd (1 : ℤ) • photonPoint).pt = adsPhotonU 1 photonPoint.pt := by
    rw [Datum.pt_smul, toAdd_ofAdd, Int.cast_one, one_mul]; rfl
  have hs1 : adsPhotonSlope (Multiplicative.ofAdd (1 : ℤ) • photonPoint).pt = 1 := by
    have := Datum.f_smul (Multiplicative.ofAdd (1 : ℤ)) photonPoint
    change adsPhotonSlope _ = adsPhotonSlope _ + _ at this
    rw [this, hs]; simp
  refine ⟨⟨h0, mem_adsLineLeaf_photon.2 ⟨photonPoint.pt_mem, hs⟩⟩,
    ⟨?_, mem_adsLineLeaf_photon.2 ⟨(Multiplicative.ofAdd (1 : ℤ) • photonPoint).pt_mem, hs1⟩⟩, fun h => ?_, orbitMk_smul _ _, ?_, fun v => ?_,
    Datum.quot_sing _⟩
  · rw [h1]
    refine ((isAdsLift_adsPhotonU 1).coe _).trans ((adsPhotonGamma_apply 1 _).trans ?_)
    rw [coe_adsCover, h0]
    refine kAmb2_ext rfl ?_ ?_ ?_ <;> simp
    norm_num
  · have := toAdd_eq_zero.2 (Datum.free one_ne_zero _ _ h)
    exact absurd this (by decide)
  · refine ((photon_printed one_ne_zero).2.2.2.2.2.1 (0, 1 / (2 * π), 0) (by positivity)).2 photonPoint ?_
    rw [coe_adsCover, h0]
    refine kAmb2_ext ?_ ?_ ?_ ?_ <;> simp [photonPsi, adsPhotonAmb, rate]
  · rw [btzMetric_static]; field_simp; ring

/-- The point `(θ, y) = (0, (0, 1))` of `U`. -/
def misnerPoint : misner.Dom 1 := Datum.Dom.mk (mk 0 (!₂[0, 1] : EuclideanSpace ℝ (Fin 2))) (by
  refine ⟨?_, ?_, ?_⟩
  · simp [pi_pos]
  · simp [pi_pos]
  · simp [adsCoverMap])

/-- **Instance of (2), `ζ = 1`**: the point `t = 0`, `y₂ = 1`, `x₀ = √2`, `y₁ = 0` is on `S₀`, its image by `Φ₁` on `S₁`, a different point of
the same class; the closed time-like curve `s ↦ [Φ_s w]` through its class has length `1`. -/
theorem misner_instance :
    (adsCoverMap misnerPoint.pt = (√2, mink3 0 0 1) ∧ misnerPoint.pt ∈ misnerHalfPlane 0) ∧
    (Multiplicative.ofAdd (1 : ℤ) • misnerPoint).pt ∈ misnerHalfPlane 1 ∧
    Multiplicative.ofAdd (1 : ℤ) • misnerPoint ≠ misnerPoint ∧
    orbitMk (Multiplicative ℤ) (Multiplicative.ofAdd (1 : ℤ) • misnerPoint) =
      orbitMk (Multiplicative ℤ) misnerPoint ∧
    ((misner.quot one_ne_zero).IsClosedCurve (KLt (-1)) fun s => orbitMk (Multiplicative ℤ)
      (Datum.Dom.mk (adsBoost (s * |1|) misnerPoint.pt) (adsBoost_mem_misner _ misnerPoint.pt_mem) :
        misner.Dom 1)) ∧
    ∫ s in (0 : ℝ)..1, √(-kMetric (-1)
      (deriv (fun s : ℝ => (adsCover (adsBoost (s * |1|) misnerPoint.pt) : KAmb 2)) s)) = 1 := by
  have h0 : adsCoverMap misnerPoint.pt = (√2, mink3 0 0 1) := by
    have hr : adsRad (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) = √2 := by
      rw [adsRad, Causal.Flat.norm_sq_fin_two]; norm_num
    refine kAmb2_ext ?_ ?_ ?_ ?_
    · change adsRad (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) * Real.cos 0 = √2
      rw [hr, Real.cos_zero, mul_one]
    · change adsRad (!₂[0, 1] : EuclideanSpace ℝ (Fin 2)) * Real.sin 0 = 0
      rw [Real.sin_zero, mul_zero]
    · rfl
    · rfl
  have hy : misnerPoint.pt.space 1 = 1 := rfl
  have hf : misnerRapidity misnerPoint.pt = 0 := by simp [misnerRapidity, h0, hy]
  have hs1 : misnerRapidity (Multiplicative.ofAdd (1 : ℤ) • misnerPoint).pt = 1 := by
    have := Datum.f_smul (Multiplicative.ofAdd (1 : ℤ)) misnerPoint
    change misnerRapidity _ = misnerRapidity _ + _ at this
    rw [this, hf]; simp
  refine ⟨⟨h0, misnerPoint.pt_mem, hf⟩, ⟨(Multiplicative.ofAdd (1 : ℤ) • misnerPoint).pt_mem, hs1⟩, fun h => ?_, orbitMk_smul _ _,
    isClosedCurve_misner one_ne_zero misnerPoint, ?_⟩
  · have := toAdd_eq_zero.2 (Datum.free one_ne_zero _ _ h)
    exact absurd this (by decide)
  · rw [integral_misner_orbit, h0, hy]; simp

end ShiftQuotient

end GX
