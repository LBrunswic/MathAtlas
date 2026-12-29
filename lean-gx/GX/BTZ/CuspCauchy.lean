import GX.BTZ.CuspCap
import GX.BTZ.EGeZeroSpears
import GX.BTZ.EGeZeroExtensions
import GX.BTZ.E0Class
import GX.BTZ.EGeZeroAbsMax
import GX.BTZ.SpearFamily
import Causal.C0ExtensionSkeleton
import Causal.StrongCausalityCriteria
import Causal.CompactSlabs
import Causal.CExtConnexeCauchy.Basic
import Causal.Model.EAlphaCauchy

/-!
# btz § 2.3 and § 5.4: the surface with a cusp in each spear, in every `𝔼_{≥0}`-manifold

Target T-btz-cusp-cauchy (`papers/bbs/NOTES-3+1.md`, N77 § 4). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms. No row is
marked: this is the Cauchy surface that the proofs of `btzprop:abs_max` (l.1078), `btzcor:abs_max` (l.1083) and `btzprop:reg_complete` (l.1566) build.

> Then, a $\mass{}$-manifold is called Cauchy-compact (resp. Cauchy-complete) if there exists a smooth spacelike Cauchy-surface $\Sigma$ in $M$ which is
> compact (resp. metrically complete). (l.227)
>
> We can then construct a surface $\Sigma^*$ equal to $\Sigma$ outside the spear neighborhoods $\mathcal S_\Delta$ and equal to the graph obtained by
> the point $(ii)$ of Lemma \ref{lem:curve_extension} inside each $\mathcal S_\Delta$. The surface $\Sigma^*$ is metrically complete and, by Remark
> \ref{rem:curve_spear} and Corollary \ref{cor:intersect} […], a Cauchy-surface of $M^*$. (l.1091–1093)

## Results

* **The theorem.** `SpearFamily.isSmoothCauchySurface_star`: `M` a globally hyperbolic `𝔼_{≥0}`-manifold, `Σ` a smooth space-like Cauchy surface, a locally
  finite family of disjoint spears that covers `Σ ∩ sing₀(M)`, `Σ` a graph in each. `Σ*`, which is `T + g(r)` in the spears and `Σ` elsewhere, is a smooth
  space-like Cauchy surface of `reg_{>0}(M)`, metrically complete if `Σ` is. Finitely many spears or not, any radii of the cusps, massive points allowed.
* From the spear neighbourhoods of l.611: `exists_star`, `isCauchyComplete_reg`, `Σ` complete or compact.
* **`𝔼₀`, no spear given**: `isCauchyComplete_reg_e0`. If `M` is a connected Cauchy-maximal `𝔼₀`-manifold, Cauchy-complete or Cauchy-compact, `reg(M)` is
  Cauchy-complete, in the sense of l.227, with infinitely many BTZ lines too (`exists_spearFamily_e0`, from `GX/BTZ/SpearFamily.lean`).
* **l.227.** `IsSmoothCauchySurface`, `IsCauchyCompact`, `IsCauchyComplete`. `IsCauchyCompact.isCauchyComplete`; `continuous_len`, `eq_of_edist`: the length
  is a distance, at least as fine as the topology. `isCauchyComplete_regFlat`: it implies `Causal.Flat.IsCauchyComplete` for `GX.E0Class.regFlat M`.
  `IsSmoothCauchySurface.isC1SpacelikeCauchy`: for a compact surface of an `𝔼₀`-manifold it implies the `C¹` notion of DEC-107.
* **Instance** `exists_instance`: `𝔼_α ⊔ 𝔼₀`, a massive point and a BTZ point on `Σ`, all the hypotheses at once. `exists_instance_e0`: the maximal Cauchy
  extension of `𝔼₀` meets all the hypotheses of `isCauchyComplete_reg_e0`.

**The proof** is not the printed one, which leaves in general a crease along each circle. Cauchy: the set `low`, below `Σ*`, is open, a past set in the strict sense
(`low_of_curve`); a curve that meets neither `Σ*` nor the other side stays below it, so in a compact part of one spear. The height is monotone along `≼`; no
count of intersections, no compactness of `Σ`. Smooth: `T` is smooth because `∂_τ` is light-like, so `Σ` is transverse to it (`contDiffAt_of_graph`).
Complete: the vertical projection `Σ* → Σ` does not increase lengths (`edist_proj_le`), and `log r` is bounded by the length near the axis (`lg_le_length`).

## Hypothesis checklist

| paper | here |
|---|---|
| `M` an `𝔼_{≥0}`-manifold | ✓ `GX.EGeZeroBridge.IsSpacetime C`; not asked connected, except for `𝔼₀` with no spear given |
| globally hyperbolic | ⚠ reading (DEC-358): causal with compact diamonds, in the hypothesis and in the conclusion |
| smooth, space-like surface (l.227) | ✓ `IsSpacelikeSurface ⊤`: near each **regular** point the zero set, in a flat chart, of a `C^∞` function whose kernel is space-like (`IsSpacelikeAt`) |
| at a singular point | ⚠ weaker than the text: nothing is asked. L.227 does not define « space-like » there, the metric being undefined, but « smooth » has a sense, `M` being a smooth 3-manifold (l.395). `Σ*` is `Σ` near its massive points (`eventually_star_iff_of_sing`, last clause of `exists_star`) and has no BTZ point, so whatever more is asked of `Σ` there is kept. Nothing is lost for `𝔼₀`: `reg(M)` has no singular point |
| « metrically complete » | ✓ `CompleteSpace` for the distance `Len`: infimum of the lengths of the paths that are Lipschitz in the flat charts at their regular times, the singular times counted for nothing (DEC-31, DEC-119) |
| « Cauchy-surface » | ✓ `IsCauchySurface`: each inextensible causal curve meets it once |
| spears (l.611, l.685) | ✓ `IsGraphIn S R U`: an isomorphism `U → V` as in `GX.EGeZeroSpears.IsSpearNbhd`, and the conclusion of `btzlem:add_BTZ_param`, of which the continuity of `τ_Σ` alone is asked |
| « finitely many BTZ-lines », disjoint spears | ⚠ weakened: locally finite |
| `M*`, that is `reg_{>0}(M)` (l.596) | ✓ any open `O` with `O = regType M {β \| 0 < β}` |

## SCOPE (disclosed)

* That the spears exist (l.635), are disjoint and locally finite, and that `Σ` is a graph in them (l.685), is a hypothesis here for a general `𝔼_{≥0}`-manifold: it is
  proved, for `M` Cauchy-maximal, in `GX/BTZ/EGeZeroSpearFamily.lean` (`GX.EGeZeroSpearFamily.exists_spears`).
* L.1078 and l.1566 conclude « maximal » too: not here.
* `isCauchyComplete_reg_e0` asks `M` connected, which l.1084 does not say. By hand it is not needed, each component being treated apart; here it comes from the
  charted class, where the spears are found. Cauchy-maximal serves only to find the spears.
* `exists_instance` is not connected; no instance here has infinitely many BTZ lines (`GX.EGeZeroConservation.exists_instance_infinite` has), and
  none is Cauchy-compact with a BTZ line (`GX.LevelFour.exists_level_four_maximal` is).
* The converse of `isCauchyComplete_regFlat` is not proved: the surface there is only space-like Lipschitz.
* The reverse surgery, a cap at the end of each cusp (l.1609), is not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace MeasureTheory
open scoped Real ContDiff ENNReal NNReal

namespace CuspCauchy

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold
open Causal.Flat (localDensity localLength LocLipAt IsLocLip LocalLengthSpace pathLength)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

/-- The Minkowski form. -/
local notation "𝐪" => Causal.Flat.minkQ (d := 2)

universe u v w

attribute [local instance] causalStr

/-! ## 1. Curves: Lipschitz near a time -/

section Lip

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] {f : ℝ → E} {t : ℝ}

/-- `f` is Lipschitz near the time `t`. -/
def LipNear (f : ℝ → E) (t : ℝ) : Prop :=
  ∃ ε > (0 : ℝ), ∃ K : ℝ≥0, LipschitzOnWith K f (Icc (t - ε) (t + ε))

theorem lipNear_iff : LipNear f t ↔ ∃ K : ℝ≥0, ∃ s ∈ 𝓝 t, LipschitzOnWith K f s := by
  constructor
  · rintro ⟨ε, hε, K, hK⟩
    exact ⟨K, _, Icc_mem_nhds (by linarith) (by linarith), hK⟩
  · rintro ⟨K, s, hs, hK⟩
    obtain ⟨ε, hε, h⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
    exact ⟨ε, hε, K, hK.mono (by rwa [← Real.closedBall_eq_Icc])⟩

theorem LipNear.continuousAt (h : LipNear f t) : ContinuousAt f t := by
  obtain ⟨K, s, hs, hK⟩ := lipNear_iff.1 h
  exact hK.continuousOn.continuousAt hs

theorem LipNear.congr {g : ℝ → E} (h : LipNear f t) (hfg : f =ᶠ[𝓝 t] g) : LipNear g t := by
  obtain ⟨K, s, hs, hK⟩ := lipNear_iff.1 h
  refine lipNear_iff.2 ⟨K, s ∩ {x | f x = g x}, inter_mem hs hfg, fun x hx y hy => ?_⟩
  rw [← show f x = g x from hx.2, ← show f y = g y from hy.2]
  exact hK hx.1 hy.1

theorem LipNear.comp {g : E → F} {K : ℝ≥0} {s : Set E} (h : LipNear f t) (hs : s ∈ 𝓝 (f t))
    (hg : LipschitzOnWith K g s) : LipNear (g ∘ f) t := by
  obtain ⟨K', s', hs', hK'⟩ := lipNear_iff.1 h
  exact lipNear_iff.2 ⟨K * K', s' ∩ f ⁻¹' s, inter_mem hs' (h.continuousAt hs),
    hg.comp (hK'.mono inter_subset_left) fun x hx => hx.2⟩

theorem LipNear.comp_contDiffAt [NormedSpace ℝ E] [NormedSpace ℝ F] {g : E → F} (h : LipNear f t)
    (hg : ContDiffAt ℝ 1 g (f t)) : LipNear (g ∘ f) t := by
  obtain ⟨K, s, hs, hK⟩ := hg.exists_lipschitzOnWith
  exact h.comp hs hK

/-- Almost everywhere, a function is differentiable where it is Lipschitz nearby. -/
theorem ae_differentiableAt [NormedSpace ℝ E] [FiniteDimensional ℝ E] (f : ℝ → E) :
    ∀ᵐ t, LipNear f t → DifferentiableAt ℝ f t := by
  have h : ∀ (p q : ℚ) (n : ℕ), ∀ᵐ t, LipschitzOnWith n f (Ioo (p : ℝ) q) → t ∈ Ioo (p : ℝ) q →
      DifferentiableAt ℝ f t := by
    intro p q n
    by_cases hL : LipschitzOnWith n f (Ioo (p : ℝ) q)
    · filter_upwards [hL.ae_differentiableWithinAt_of_mem] with t ht _ hts
      exact (ht hts).differentiableAt (Ioo_mem_nhds hts.1 hts.2)
    · exact Eventually.of_forall fun t h => absurd h hL
  filter_upwards [ae_all_iff.2 fun p => ae_all_iff.2 fun q => ae_all_iff.2 fun n => h p q n] with t ht hL
  obtain ⟨ε, hε, K, hK⟩ := hL
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show t - ε < t by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < t + ε by linarith)
  obtain ⟨n, hn⟩ := exists_nat_ge K
  exact ht p q n ((hK.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩).weaken hn) ⟨hp2, hq1⟩

/-- A function that is Lipschitz near each time of a segment is Lipschitz on it. -/
theorem exists_lipschitzOnWith_Icc {a b : ℝ} (h : ∀ t ∈ Icc a b, LipNear f t) :
    ∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b) := by
  refine LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc fun t ht => ?_
  obtain ⟨K, s, hs, hK⟩ := lipNear_iff.1 (h t ht)
  exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hK⟩

end Lip

/-! ## 2. The flat charts at a point, and the printed coordinates -/

section Charts

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M]

/-- **A flat chart at `x`, applied to `y`**: a chart of the almost everywhere atlas when `x` is regular, and `0`
when `x` is singular. Nothing depends on the chart (`localDensity_eq`, `locLipAt_iff`). -/
noncomputable def flatAt (x y : M) : 𝐗 :=
  open Classical in if h : x ∈ Reg 𝐆 𝐗 M then (mem_support.1 h).choose y else 0

theorem flatAt_of_not_mem {x : M} (h : x ∉ Reg 𝐆 𝐗 M) (y : M) : flatAt x y = 0 := by simp [flatAt, h]

theorem exists_flatAt {x : M} (h : x ∈ Reg 𝐆 𝐗 M) : ∃ c ∈ aeAtlas 𝐆 𝐗 M, x ∈ c.source ∧ ∀ y, flatAt x y = c y :=
  ⟨_, (mem_support.1 h).choose_spec.1, (mem_support.1 h).choose_spec.2, fun y => by simp [flatAt, h]⟩

theorem minkQ_deriv_smul (g : 𝐆) (f : ℝ → 𝐗) (t : ℝ) : 𝐪 (deriv (fun s => g • f s) t) = 𝐪 (deriv f t) := by
  rw [Causal.Flat.deriv_isom_comp]
  exact Causal.Flat.lorentz.minkQ_apply (Causal.Flat.linearPart g).2 _

theorem minkQ_fderiv_smul (g : 𝐆) (p w : 𝐗) : 𝐪 (fderiv ℝ (fun v : 𝐗 => g • v) p w) = 𝐪 w := by
  have hl : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p
  have h1 := ((diffeoAt_smul g (p + (0 : ℝ) • w)).1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
  have h2 := minkQ_deriv_smul g (fun s : ℝ => p + s • w) 0
  rw [hl.deriv] at h2
  rw [← h2, show (fun s : ℝ => g • (p + s • w)) = (fun v : 𝐗 => g • v) ∘ fun s : ℝ => p + s • w from rfl, h1.deriv, zero_smul, add_zero]

theorem lipNear_smul (g : 𝐆) {f : ℝ → 𝐗} {t : ℝ} (h : LipNear f t) : LipNear (fun s => g • f s) t :=
  h.comp_contDiffAt (g := fun v : 𝐗 => g • v) ((diffeoAt_smul g (f t)).1.of_le le_top)

variable {γ : ℝ → M} {t : ℝ}

/-- **The length density of a curve at a regular time is that of any flat chart.** -/
theorem localDensity_eq (hγ : ContinuousAt γ t) {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M)
    (h : γ t ∈ c.source) :
    localDensity flatAt γ t = ENNReal.ofReal (Real.sqrt (𝐪 (deriv (fun s => c (γ s)) t))) := by
  obtain ⟨c₁, hc₁, h₁, h2⟩ := exists_flatAt (mem_support.2 ⟨c, hc, h⟩)
  obtain ⟨g, hg⟩ := EGeZeroSpears.eventually_chart_eq hc₁ hc h₁ h
  have h3 : (fun s => c (γ s)) =ᶠ[𝓝 t] fun s => g • c₁ (γ s) := hγ.eventually hg
  rw [h3.deriv_eq, minkQ_deriv_smul]
  simp only [localDensity, h2]

/-- At a singular time a curve has density `0`. -/
theorem localDensity_of_not_mem (h : γ t ∉ Reg 𝐆 𝐗 M) : localDensity flatAt γ t = 0 := by
  simp [localDensity, flatAt_of_not_mem h]

theorem locLipAt_of_not_mem (h : γ t ∉ Reg 𝐆 𝐗 M) : LocLipAt flatAt γ t := by
  refine ⟨1, one_pos, 0, ?_⟩
  simp only [flatAt_of_not_mem h]
  exact (LipschitzWith.const _).lipschitzOnWith

/-- « Lipschitz in charts » at a regular time does not depend on the chart. -/
theorem locLipAt_iff (hγ : ContinuousAt γ t) {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M)
    (h : γ t ∈ c.source) : LocLipAt flatAt γ t ↔ LipNear (fun s => c (γ s)) t := by
  obtain ⟨c₁, hc₁, h₁, h2⟩ := exists_flatAt (mem_support.2 ⟨c, hc, h⟩)
  have h0 : LocLipAt flatAt γ t ↔ LipNear (fun s => c₁ (γ s)) t := by
    unfold LocLipAt LipNear; simp only [h2]
  obtain ⟨g, hg⟩ := EGeZeroSpears.eventually_chart_eq hc₁ hc h₁ h
  have h3 : (fun s => c (γ s)) =ᶠ[𝓝 t] fun s => g • c₁ (γ s) := hγ.eventually hg
  rw [h0]
  refine ⟨fun h4 => (lipNear_smul g h4).congr h3.symm, fun h4 => (lipNear_smul g⁻¹ h4).congr ?_⟩
  filter_upwards [h3] with s hs
  rw [hs, inv_smul_smul]

/-- **A flat chart in the printed coordinates**: near a point `x`, `r(x) ≠ 0`, of a chart `e` into `𝔼_a`, a flat chart
is analytic in the coordinates of `e`, with invertible differential, and pulls the Minkowski metric back to `ds_a²`. -/
theorem flat_in_chart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) {x : M} (hx : x ∈ e.source)
    (h0 : (e x).2 ≠ 0) {c : OpenPartialHomeomorph M 𝐗} (hc : c ∈ aeAtlas 𝐆 𝐗 M) (hxc : x ∈ c.source) :
    DiffeoAt (fun q => c (e.symm q)) (e x) ∧
      ∀ v, 𝐪 (fderiv ℝ (fun q => c (e.symm q)) (e x) v) = ds2 a (e x) v := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set f : S → EAll a := fun y => (eCoord a).symm (e y) with hf
  have hfo : IsOpenEmbedding f := by
    refine (eCoord a).symm.isOpenEmbedding.comp ?_
    exact e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding
  have hxr : (⟨x, hx⟩ : S) ∈ Reg 𝐆 𝐗 S := by
    rw [reg_opensSingular]; exact mem_support.2 ⟨c, hc, hxc⟩
  obtain ⟨d, hd, d', hd', h1, h2, g₁, hg₁⟩ := exists_charts (isAEMorphism_opensSingular_val S)
    S.isOpen.isOpenEmbedding_subtypeVal hxr
  obtain ⟨k, hk, k', hk', h3, h4, g₂, hg₂⟩ := exists_charts he hfo hxr
  obtain ⟨g₃, hg₃⟩ := EGeZeroSpears.eventually_chart_eq hd hk h1 h3
  obtain ⟨g₄, hg₄⟩ := EGeZeroSpears.eventually_chart_eq hd' hc h2 hxc
  have hfx : eCoord a (f ⟨x, hx⟩) = e x := (eCoord a).apply_symm_apply _
  obtain ⟨g₅, hg₅⟩ := flat_chart (x := f ⟨x, hx⟩) (by rw [hfx]; exact h0) hk' h4
  rw [hfx] at hg₅
  have hev : ∀ᶠ y : S in 𝓝 ⟨x, hx⟩, c y = (g₄ * g₁ * g₃⁻¹ * g₂⁻¹ * g₅⁻¹) • flat a (e x) (e y) := by
    filter_upwards [hg₁, hg₂, hg₃, hfo.continuous.continuousAt.eventually hg₅,
      continuous_subtype_val.continuousAt.eventually hg₄] with y e1 e2 e3 e5 e4
    have e6 : eCoord a (f y) = e y := (eCoord a).apply_symm_apply _
    rw [e6] at e5
    rw [e5, show k' (f y) = g₂ • k y from e2, e3, e4, e1]
    simp only [mul_smul, inv_smul_smul]
  set g := g₄ * g₁ * g₃⁻¹ * g₂⁻¹ * g₅⁻¹ with hg
  have hev' : ∀ᶠ q in 𝓝 (e x), c (e.symm q) = g • flat a (e x) q := by
    have h5 : ∀ᶠ y in 𝓝 x, c y = g • flat a (e x) (e y) := by
      rw [← S.isOpen.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨x, hx⟩]
      exact hev
    have h6 : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
      have := e.continuousAt_symm (e.map_source hx)
      rwa [ContinuousAt, e.left_inv hx] at this
    filter_upwards [h6.eventually h5, e.open_target.mem_nhds (e.map_source hx)] with q hq hqt
    rw [hq, e.right_inv hqt]
  have hfl : DiffeoAt (flat a (e x)) (e x) :=
    ⟨contDiffAt_flat a h0 (div_self_mem_slit h0), exists_equiv_fderiv_flat a h0 (div_self_mem_slit h0)⟩
  refine ⟨((diffeoAt_smul g _).comp hfl).congr hev', fun v => ?_⟩
  have hd := (hfl.1.differentiableAt (by simp)).hasFDerivAt
  have hd2 := ((diffeoAt_smul g (flat a (e x) (e x))).1.differentiableAt (by simp)).hasFDerivAt
  have h7 : HasFDerivAt (fun q => c (e.symm q)) _ (e x) := (hd2.comp _ hd).congr_of_eventuallyEq hev'
  rw [h7.fderiv, ← minkQ_fderiv_flat a h0 (div_self_mem_slit h0)]
  exact minkQ_fderiv_smul g _ _

/-- The density in the printed coordinates, `√(ds_a²(v))`, `v` the velocity. -/
theorem localDensity_in_chart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) (hγ : ContinuousAt γ t)
    (hx : γ t ∈ e.source) (h0 : (e (γ t)).2 ≠ 0) (hr : γ t ∈ Reg 𝐆 𝐗 M) {v : ℝ × ℂ}
    (hv : HasDerivAt (fun s => e (γ s)) v t) :
    localDensity flatAt γ t = ENNReal.ofReal (Real.sqrt (ds2 a (e (γ t)) v)) := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hr
  obtain ⟨h1, h2⟩ := flat_in_chart he hx h0 hc hxc
  rw [localDensity_eq hγ hc hxc, ← h2]
  have h3 := (h1.1.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hv
  have h4 : (fun s => c (γ s)) =ᶠ[𝓝 t] (fun q => c (e.symm q)) ∘ fun s => e (γ s) := by
    filter_upwards [hγ.eventually (e.open_source.mem_nhds hx)] with s hs
    simp only [comp_apply]; rw [e.left_inv hs]
  rw [h4.deriv_eq, h3.deriv]

theorem locLipAt_in_chart {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart a e) (hγ : ContinuousAt γ t)
    (hx : γ t ∈ e.source) (h0 : (e (γ t)).2 ≠ 0) (hr : γ t ∈ Reg 𝐆 𝐗 M) :
    LocLipAt flatAt γ t ↔ LipNear (fun s => e (γ s)) t := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hr
  obtain ⟨h1, -⟩ := flat_in_chart he hx h0 hc hxc
  have hev := hγ.eventually (e.open_source.mem_nhds hx)
  rw [locLipAt_iff hγ hc hxc]
  constructor
  · intro h
    obtain ⟨h2, L, hL⟩ := h1
    obtain ⟨k, hk, hkp, hkl, -⟩ := exists_local_inverse (by simp) h2 hL
    rw [e.left_inv hx] at hk
    refine (h.comp_contDiffAt (g := k) (hk.of_le le_top)).congr ?_
    have h5 : ContinuousAt (fun s => e (γ s)) t := (e.continuousAt hx).comp hγ
    filter_upwards [h5.eventually hkl, hev] with s hs hse
    simp only [comp_apply]
    rwa [e.left_inv hse] at hs
  · intro h
    refine (h.comp_contDiffAt (h1.1.of_le le_top)).congr ?_
    filter_upwards [hev] with s hs
    simp only [comp_apply]; rw [e.left_inv hs]

end Charts

/-! ## 3. Smooth space-like surfaces -/

section Surface

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {n : ℕ∞} {S : Set M} {x : M}

/-- **`S` is, near `x`, a space-like surface of class `C^n`**: in a flat chart it is the zero set of a `C^n` function
whose kernel consists of space-like vectors, that is, all tangent vectors are space-like. The differential
is not `0` (`fderiv_ne_zero`), so the zero set is a surface with this tangent plane. -/
def IsSpacelikeAt (n : ℕ∞) (S : Set M) (x : M) : Prop :=
  ∃ c ∈ aeAtlas 𝐆 𝐗 M, x ∈ c.source ∧ ∃ F : 𝐗 → ℝ, ContDiffAt ℝ n F (c x) ∧
    (∀ w : 𝐗, w ≠ 0 → fderiv ℝ F (c x) w = 0 → 0 < 𝐪 w) ∧ ∀ᶠ y in 𝓝 x, y ∈ S ↔ F (c y) = 0

/-- The condition on the kernel excludes a zero differential. -/
theorem fderiv_ne_zero {F : 𝐗 → ℝ} {p : 𝐗} (h : ∀ w : 𝐗, w ≠ 0 → fderiv ℝ F p w = 0 → 0 < 𝐪 w) : fderiv ℝ F p ≠ 0 := by
  intro h0
  have h1 := h ((1 : ℝ), 0) (by simp) (by rw [h0]; rfl)
  simp [Causal.Flat.minkQ] at h1
  linarith

theorem IsSpacelikeAt.mem_reg (h : IsSpacelikeAt n S x) : x ∈ Reg 𝐆 𝐗 M := by
  obtain ⟨c, hc, hx, -⟩ := h; exact mem_support.2 ⟨c, hc, hx⟩

/-- The notion is local. -/
theorem IsSpacelikeAt.congr {S' : Set M} (h : IsSpacelikeAt n S x) (hS : ∀ᶠ y in 𝓝 x, y ∈ S' ↔ y ∈ S) : IsSpacelikeAt n S' x := by
  obtain ⟨c, hc, hx, F, h1, h2, h3⟩ := h
  exact ⟨c, hc, hx, F, h1, h2, by filter_upwards [hS, h3] with y e1 e2 using e1.trans e2⟩

variable {a : AIdx} {e : OpenPartialHomeomorph M (ℝ × ℂ)}

/-- In the printed coordinates of a chart into `𝔼_a`. -/
theorem IsSpacelikeAt.in_chart (hn : 1 ≤ n) (h : IsSpacelikeAt n S x) (he : IsEChart a e) (hx : x ∈ e.source)
    (h0 : (e x).2 ≠ 0) : ∃ G : ℝ × ℂ → ℝ, ContDiffAt ℝ n G (e x) ∧
      (∀ v, v ≠ 0 → fderiv ℝ G (e x) v = 0 → 0 < ds2 a (e x) v) ∧ ∀ᶠ q in 𝓝 (e x), e.symm q ∈ S ↔ G q = 0 := by
  obtain ⟨c, hc, hxc, F, h1, h2, h3⟩ := h
  obtain ⟨⟨h4, L, hL⟩, h5⟩ := flat_in_chart he hx h0 hc hxc
  have hp : c (e.symm (e x)) = c x := by rw [e.left_inv hx]
  have hT : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hx)
    rwa [ContinuousAt, e.left_inv hx] at this
  rw [← hp] at h1 h2
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  refine ⟨fun q => F (c (e.symm q)), h1.comp (e x) (h4.of_le (by simp)), fun v hv hv0 => ?_, ?_⟩
  · have h6 : HasFDerivAt (fun q => F (c (e.symm q))) _ (e x) :=
      ((h1.differentiableAt hn0).hasFDerivAt).comp (e x) (h4.differentiableAt (by simp)).hasFDerivAt
    rw [h6.fderiv] at hv0
    rw [← h5 v]
    refine h2 _ (fun h => hv ?_) hv0
    rw [hL.fderiv] at h
    exact L.injective (h.trans (map_zero _).symm)
  · filter_upwards [hT.eventually h3] with q hq using hq

/-- The same, from the printed coordinates. -/
theorem isSpacelikeAt_of_chart (hn : 1 ≤ n) (he : IsEChart a e) (hx : x ∈ e.source) (hr : x ∈ Reg 𝐆 𝐗 M) (h0 : (e x).2 ≠ 0) {G : ℝ × ℂ → ℝ}
    (h1 : ContDiffAt ℝ n G (e x)) (h2 : ∀ v, v ≠ 0 → fderiv ℝ G (e x) v = 0 → 0 < ds2 a (e x) v)
    (h3 : ∀ᶠ y in 𝓝 x, y ∈ S ↔ G (e y) = 0) : IsSpacelikeAt n S x := by
  obtain ⟨c, hc, hxc⟩ := mem_support.1 hr
  obtain ⟨h4, h5⟩ := flat_in_chart he hx h0 hc hxc
  have hp : c (e.symm (e x)) = c x := by rw [e.left_inv hx]
  have hTc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := c.continuousAt_symm (c.map_source hxc)
    rwa [ContinuousAt, c.left_inv hxc] at this
  have hinv : ∀ᶠ z in 𝓝 (c x), c (e.symm (e (c.symm z))) = z := by
    filter_upwards [hTc.eventually (e.open_source.mem_nhds hx), c.open_target.mem_nhds (c.map_source hxc)] with z hz hzc
    rw [e.left_inv hz, c.right_inv hzc]
  have h6 : DiffeoAt (fun z => e (c.symm z)) (c x) := by
    have := h4.inverse (k := fun z => e (c.symm z)) (by
      rw [hp]
      refine ContinuousAt.comp (g := e) (f := c.symm) ?_ (c.continuousAt_symm (c.map_source hxc))
      rw [c.left_inv hxc]; exact e.continuousAt hx) (by rw [hp, c.left_inv hxc]) (by rw [hp]; exact hinv)
    rwa [hp] at this
  have hq : e (c.symm (c x)) = e x := by rw [c.left_inv hxc]
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  have h7 := (h6.1.differentiableAt (by simp)).hasFDerivAt
  have h8 := (h4.1.differentiableAt (by simp)).hasFDerivAt
  set A := fderiv ℝ (fun z => e (c.symm z)) (c x) with hA
  have h9 : ∀ w, fderiv ℝ (fun q => c (e.symm q)) (e x) (A w) = w := by
    intro w
    have h10 : HasFDerivAt (fun z => c (e.symm (e (c.symm z)))) (ContinuousLinearMap.id ℝ 𝐗) (c x) :=
      (hasFDerivAt_id (c x)).congr_of_eventuallyEq (by filter_upwards [hinv] with z hz using hz)
    have h11 : HasFDerivAt (fun q => c (e.symm q)) (fderiv ℝ (fun q => c (e.symm q)) (e x)) (e (c.symm (c x))) := by
      rw [hq]; exact h8
    have h14 : HasFDerivAt (fun z => c (e.symm (e (c.symm z)))) _ (c x) :=
      HasFDerivAt.comp (g := fun q => c (e.symm q)) (f := fun z => e (c.symm z)) (c x) h11 h7
    exact congrArg (fun T : 𝐗 →L[ℝ] 𝐗 => T w) (h14.unique h10)
  have h1' : ContDiffAt ℝ n G (e (c.symm (c x))) := by rw [hq]; exact h1
  refine ⟨c, hc, hxc, fun z => G (e (c.symm z)), h1'.comp (c x) (h6.1.of_le (by simp)), fun w hw hw0 => ?_, ?_⟩
  · have h12 : HasFDerivAt (fun z => G (e (c.symm z))) _ (c x) := ((h1'.differentiableAt hn0).hasFDerivAt).comp (c x) h7
    rw [h12.fderiv, hq] at hw0
    have h13 := h2 (A w) (fun h => hw (by rw [← h9 w, h, map_zero])) hw0
    rwa [← h5, h9] at h13
  · filter_upwards [h3, c.open_source.mem_nhds hxc] with y hy hyc
    rw [hy, c.left_inv hyc]

/-- **A graph on a space-like surface is smooth**, up to the edge: if, near `z₀ ≠ 0` and on a set `B`, `T` is continuous and its graph is on `S`,
`T` is on `B` the restriction of a function that is `C^n` at `z₀`. The vertical lines are not space-like (`h1`), so `S` is transverse to them. -/
theorem exists_contDiffAt_of_graph (hn : 1 ≤ n) (he : IsEChart a e) {T : ℂ → ℝ} {z₀ : ℂ} (h0 : z₀ ≠ 0) {B : Set ℂ} (hT : ContinuousWithinAt T B z₀)
    (ht : ((T z₀, z₀) : ℝ × ℂ) ∈ e.target) (h1 : ds2 a (T z₀, z₀) (1, 0) ≤ 0) (h : IsSpacelikeAt n S (e.symm (T z₀, z₀)))
    (hz₀ : e.symm (T z₀, z₀) ∈ S) (hg : ∀ᶠ z in 𝓝[B] z₀, e.symm (T z, z) ∈ S) :
    ∃ T' : ℂ → ℝ, ContDiffAt ℝ n T' z₀ ∧ ∀ᶠ z in 𝓝[B] z₀, T z = T' z := by
  have hr : e (e.symm (T z₀, z₀)) = (T z₀, z₀) := e.right_inv ht
  obtain ⟨G, h2, h3, h4⟩ := h.in_chart hn he (e.map_target ht) (by rw [hr]; exact h0)
  rw [hr] at h2 h3 h4
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  set D := fderiv ℝ G (T z₀, z₀) with hD
  have hG := (h2.differentiableAt hn0).hasFDerivAt
  have hd : D (1, 0) ≠ 0 := fun h => absurd (h3 _ (by simp) h) (not_lt.2 h1)
  have hTc : Tendsto (fun z => (T z, z)) (𝓝[B] z₀) (𝓝 (T z₀, z₀)) := hT.tendsto.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hz : ∀ᶠ z in 𝓝[B] z₀, G (T z, z) = 0 := by
    filter_upwards [hg, hTc.eventually h4] with z e1 e2 using e2.1 e1
  have hz0 : G (T z₀, z₀) = 0 := h4.self_of_nhds.1 hz₀
  -- the map `(τ, z) ↦ (G(τ, z), z)` is a local diffeomorphism
  let Φ : ℝ × ℂ → ℝ × ℂ := fun q => (G q, q.2)
  have hΦ : ContDiffAt ℝ n Φ (T z₀, z₀) := h2.prodMk contDiffAt_snd
  have hsplit : ∀ v : ℝ × ℂ, D v = v.1 * D (1, 0) + D (0, v.2) := fun v => by
    have : v = v.1 • ((1 : ℝ), (0 : ℂ)) + ((0 : ℝ), v.2) := by ext <;> simp
    conv_lhs => rw [this, map_add, map_smul, smul_eq_mul]
  let B' : (ℝ × ℂ) →L[ℝ] ℝ × ℂ := D.prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hinj : Injective B' := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have e1 : D v = 0 := congrArg Prod.fst hv
    have e2 : v.2 = 0 := congrArg Prod.snd hv
    rw [hsplit, e2, show ((0 : ℝ), (0 : ℂ)) = 0 from rfl, map_zero, add_zero] at e1
    exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hd) e2
  let L : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := (LinearEquiv.ofInjectiveEndo B'.toLinearMap hinj).toContinuousLinearEquiv
  have hL : HasFDerivAt Φ (L : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) (T z₀, z₀) := by
    have : HasFDerivAt Φ B' (T z₀, z₀) := hG.prodMk hasFDerivAt_snd
    exact this
  obtain ⟨k, hk, hkp, hkl, -⟩ := exists_local_inverse hn0 hΦ hL
  have hG0 : Φ (T z₀, z₀) = (0, z₀) := by simp only [Φ, hz0]
  rw [hG0] at hk
  refine ⟨fun z => (k (0, z)).1, contDiffAt_fst.comp z₀ (hk.comp z₀ (contDiffAt_const.prodMk contDiffAt_id)), ?_⟩
  filter_upwards [hTc.eventually hkl, hz] with z e1 e2
  have : k (0, z) = (T z, z) := by rw [← e1]; simp only [Φ, e2]
  rw [this]

/-- **A graph on a space-like surface is smooth**, with a space-like tangent plane, at a point `z₀ ≠ 0` of an open set where it is a graph. -/
theorem contDiffAt_of_graph (hn : 1 ≤ n) (he : IsEChart a e) {T : ℂ → ℝ} {z₀ : ℂ} (h0 : z₀ ≠ 0) (hT : ContinuousAt T z₀)
    (ht : ((T z₀, z₀) : ℝ × ℂ) ∈ e.target) (h1 : ds2 a (T z₀, z₀) (1, 0) ≤ 0) (h : IsSpacelikeAt n S (e.symm (T z₀, z₀)))
    (hg : ∀ᶠ z in 𝓝 z₀, e.symm (T z, z) ∈ S) :
    ContDiffAt ℝ n T z₀ ∧ ∀ b : ℂ, b ≠ 0 → 0 < ds2 a (T z₀, z₀) (fderiv ℝ T z₀ b, b) := by
  obtain ⟨T', hT', hTT'⟩ := exists_contDiffAt_of_graph hn he h0 (B := univ) hT.continuousWithinAt ht h1 h hg.self_of_nhds (by rwa [nhdsWithin_univ])
  rw [nhdsWithin_univ] at hTT'
  have hTd : ContDiffAt ℝ n T z₀ := hT'.congr_of_eventuallyEq hTT'
  have hr : e (e.symm (T z₀, z₀)) = (T z₀, z₀) := e.right_inv ht
  obtain ⟨G, h2, h3, h4⟩ := h.in_chart hn he (e.map_target ht) (by rw [hr]; exact h0)
  rw [hr] at h2 h3 h4
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  have hz : ∀ᶠ z in 𝓝 z₀, G (T z, z) = 0 := by
    have hTc : Tendsto (fun z => (T z, z)) (𝓝 z₀) (𝓝 (T z₀, z₀)) := hT.prodMk_nhds tendsto_id
    filter_upwards [hg, hTc.eventually h4] with z e1 e2 using e2.1 e1
  refine ⟨hTd, fun b hb => h3 _ (fun h => hb (congrArg Prod.snd h)) ?_⟩
  have h5 : HasFDerivAt (fun z => G (T z, z)) _ z₀ := HasFDerivAt.comp (g := G) (f := fun z => (T z, z)) z₀ (h2.differentiableAt hn0).hasFDerivAt
    ((hTd.differentiableAt hn0).hasFDerivAt.prodMk (hasFDerivAt_id z₀))
  have h6 : HasFDerivAt (fun z => G (T z, z)) (0 : ℂ →L[ℝ] ℝ) z₀ := (hasFDerivAt_const 0 z₀).congr_of_eventuallyEq hz
  exact congrArg (fun T : ℂ →L[ℝ] ℝ => T b) (h5.unique h6)

/-- Conversely the graph of a `C^n` function with space-like tangent plane. -/
theorem isSpacelikeAt_of_graph (hn : 1 ≤ n) (he : IsEChart a e) (hx : x ∈ e.source) (hr : x ∈ Reg 𝐆 𝐗 M) (h0 : (e x).2 ≠ 0) {T : ℂ → ℝ}
    (hT : ContDiffAt ℝ n T (e x).2) (h1 : ∀ b : ℂ, b ≠ 0 → 0 < ds2 a (e x) (fderiv ℝ T (e x).2 b, b))
    (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ (e y).1 = T (e y).2) : IsSpacelikeAt n S x := by
  have hn0 : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
    have : n ≠ 0 := fun h => by simp [h] at hn
    exact_mod_cast this
  refine isSpacelikeAt_of_chart hn he hx hr h0 (G := fun q => q.1 - T q.2)
    (contDiffAt_fst.sub (hT.comp (e x) contDiffAt_snd)) (fun v hv hv0 => ?_) (by simpa only [sub_eq_zero] using hS)
  have h2 : HasFDerivAt (fun q : ℝ × ℂ => q.1 - T q.2) _ (e x) :=
    hasFDerivAt_fst.sub ((hT.differentiableAt hn0).hasFDerivAt.comp (e x) hasFDerivAt_snd)
  rw [h2.fderiv] at hv0
  have h3 : v.1 = fderiv ℝ T (e x).2 v.2 := sub_eq_zero.1 hv0
  have h4 : v = (fderiv ℝ T (e x).2 v.2, v.2) := Prod.ext h3 rfl
  rw [h4]
  refine h1 _ fun h => hv ?_
  rw [h4, h, map_zero]; rfl

end Surface

/-! ## 4. The printed metric of `𝔼₀`, and the cusp -/

section Cusp

/-- `dr(b)`, the differential of `r = |z|` at `z` on `b`. -/
noncomputable def dr (z b : ℂ) : ℝ := ‖z‖ * (b / z).re

theorem hasFDerivAt_norm {z : ℂ} (hz : z ≠ 0) : ∃ L : ℂ →L[ℝ] ℝ, HasFDerivAt (fun z : ℂ => ‖z‖) L z ∧ ∀ b, L b = dr z b := by
  obtain ⟨L, hL, hLv⟩ := hasFDerivAt_cylAt (p := ((0 : ℝ), z)) (w := ((0 : ℝ), z)) hz (div_self_mem_slit (p := ((0 : ℝ), z)) hz)
  have h1 := (hasFDerivAt_fst.comp _ (hasFDerivAt_snd.comp _ hL)).comp z ((hasFDerivAt_const (0 : ℝ) z).prodMk (hasFDerivAt_id z))
  refine ⟨_, h1, fun b => ?_⟩
  show (L (0, b)).2.1 = _
  rw [hLv]; rfl

/-- **`ds₀² = −2 dτ dr + |dz|²`.** -/
theorem ds2_none {p : ℝ × ℂ} (hp : p.2 ≠ 0) (v : ℝ × ℂ) : ds2 none p v = -2 * v.1 * dr p.2 v.2 + ‖v.2‖ ^ 2 := by
  have h1 : ‖v.2‖ ^ 2 = ‖p.2‖ ^ 2 * ((v.2 / p.2).re ^ 2 + (v.2 / p.2).im ^ 2) := by
    have h2 : ‖v.2 / p.2‖ ^ 2 = (v.2 / p.2).re ^ 2 + (v.2 / p.2).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← h2, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  rw [h1]
  simp only [ds2, ds2Cyl, cylDiff, dr]; ring

/-- The vertical lines of `𝔼₀` are light-like. -/
theorem ds2_none_vertical {p : ℝ × ℂ} (hp : p.2 ≠ 0) : ds2 none p (1, 0) = 0 := by simp [ds2_none hp, dr]

open BTZCuspCap E0Surgery

variable {ρ : ℝ} {T : ℂ → ℝ} {z : ℂ} {n : ℕ∞}

theorem contDiffAt_cuspC (hz : z ≠ 0) (hT : ContDiffAt ℝ n T z) : ContDiffAt ℝ n (cuspC ρ T) z :=
  hT.add ((contDiffAt_cuspG (norm_ne_zero_iff.2 hz)).comp z (contDiffAt_norm ℝ hz))

/-- **The cusp and the metric**: `ds²(dτ*, dz) = ds²(dτ, dz) − 2 g′ dr²`. -/
theorem fderiv_cuspC (hρ : 0 < ρ) (hz : z ≠ 0) (hT : DifferentiableAt ℝ T z) :
    ∃ e ≤ 0, (‖z‖ < ρ / 2 → e = -(1 / ‖z‖ ^ 2)) ∧ ∀ b, fderiv ℝ (cuspC ρ T) z b = fderiv ℝ T z b + e * dr z b := by
  obtain ⟨e, he, he0, he1⟩ := hasDerivAt_cuspG hρ (norm_pos_iff.2 hz)
  obtain ⟨L, hL, hLb⟩ := hasFDerivAt_norm hz
  have h1 : HasFDerivAt (cuspC ρ T) _ z := hT.hasFDerivAt.add (he.comp_hasFDerivAt z hL)
  refine ⟨e, he0, he1, fun b => ?_⟩
  rw [h1.fderiv]
  simp [hLb]

theorem ds2_cuspC (hρ : 0 < ρ) (hz : z ≠ 0) (hT : DifferentiableAt ℝ T z) (τ τ' : ℝ) (b : ℂ) :
    ds2 none (τ, z) (fderiv ℝ T z b, b) ≤ ds2 none (τ', z) (fderiv ℝ (cuspC ρ T) z b, b) ∧
    (‖z‖ < ρ / 2 → ds2 none (τ, z) (fderiv ℝ T z b, b) + (dr z b / ‖z‖) ^ 2 ≤
      ds2 none (τ', z) (fderiv ℝ (cuspC ρ T) z b, b)) := by
  obtain ⟨e, he, he1, h⟩ := fderiv_cuspC hρ hz hT
  rw [ds2_none hz, ds2_none hz]
  simp only [h]
  have h2 := mul_nonneg (neg_nonneg.2 he) (sq_nonneg (dr z b))
  refine ⟨by nlinarith, fun hr => ?_⟩
  have h3 : (dr z b / ‖z‖) ^ 2 = -e * dr z b ^ 2 := by rw [he1 hr]; field_simp
  rw [h3]; nlinarith

theorem differentiable_ofCyl : Differentiable ℝ ofCyl := by
  have : ContDiff ℝ 1 ofCyl := contDiff_fst.prodMk
    ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.comp contDiff_snd)).mul
      ((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul contDiff_const).cexp)
  exact this.differentiable one_ne_zero

/-- **The height above the graph increases along `≼`**, for a differentiable `T` with space-like tangent planes. -/
theorem heightIncr_of_ds2 {R : ℝ} (hT : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → DifferentiableAt ℝ T z)
    (hs : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ R → ∀ b : ℂ, b ≠ 0 → 0 < ds2 none (T z, z) (fderiv ℝ T z b, b)) : HeightIncr (polarFn T) R := by
  refine heightIncr_of_isSpacelikeGraph ⟨polarFn_periodic T, fun p hp hpR => ?_⟩
  set q : ℝ × ℝ × ℝ := (T ((p.1 : ℂ) * Complex.exp (p.2 * Complex.I)), p.1, p.2) with hq
  set z : ℂ := (p.1 : ℂ) * Complex.exp (p.2 * Complex.I) with hz
  have hz0 : z ≠ 0 := polar_ne_zero hp
  have hzR : ‖z‖ ≤ R := by rw [hz, norm_polar hp.le]; exact hpR
  have hcyl : DifferentiableAt ℝ ofCyl q := differentiable_ofCyl q
  have hin : HasFDerivAt (fun p' : ℝ × ℝ => (q.1, p'.1, p'.2)) ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))) p :=
    (hasFDerivAt_const q.1 p).prodMk (hasFDerivAt_id p)
  have h1 : HasFDerivAt (polarFn T) _ p := HasFDerivAt.comp (g := T) (f := fun p' : ℝ × ℝ => (ofCyl (q.1, p'.1, p'.2)).2) p
    (hT z hz0 hzR).hasFDerivAt (hasFDerivAt_snd.comp p (hcyl.hasFDerivAt.comp p hin))
  refine ⟨_, h1, (graphQuad_pos_iff hp).1 fun u w huw => ?_⟩
  set L := (fderiv ℝ T z).comp ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp ((fderiv ℝ ofCyl q).comp
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × ℝ))))) with hL
  set b : ℂ := (fderiv ℝ ofCyl q (0, u, w)).2 with hb
  have hLb : L (u, w) = fderiv ℝ T z b := rfl
  have hfst : ∀ h : ℝ × ℝ × ℝ, (fderiv ℝ ofCyl q h).1 = h.1 := fun h => by
    have : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (ofCyl q).1) _ q := hasFDerivAt_fst.comp q hcyl.hasFDerivAt
    exact congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℝ => A h) (this.unique hasFDerivAt_fst)
  have hsnd : ∀ t : ℝ, (fderiv ℝ ofCyl q (t, u, w)).2 = b := fun t => by
    have e1 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (ofCyl q).2) _ q := hasFDerivAt_snd.comp q hcyl.hasFDerivAt
    have e2 : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (ofCyl q).2) _ q :=
      HasFDerivAt.comp (g := fun p' : ℝ × ℝ => (ofCyl (0, p'.1, p'.2)).2) (f := fun q : ℝ × ℝ × ℝ => q.2) q
        (by
          have : DifferentiableAt ℝ (fun p' : ℝ × ℝ => (ofCyl (0, p'.1, p'.2)).2) q.2 :=
            differentiableAt_snd.comp q.2 ((differentiable_ofCyl _).comp q.2 ((differentiableAt_const _).prodMk differentiableAt_id))
          exact this.hasFDerivAt) hasFDerivAt_snd
    have e3 := e1.unique e2
    have e4 : ∀ h : ℝ × ℝ × ℝ, (fderiv ℝ ofCyl q h).2 = fderiv ℝ (fun p' : ℝ × ℝ => (ofCyl (0, p'.1, p'.2)).2) q.2 h.2 :=
      fun h => congrArg (fun A : (ℝ × ℝ × ℝ) →L[ℝ] ℂ => A h) e3
    rw [hb, e4, e4]
  have hb0 : b ≠ 0 := fun h0 => huw (by
    have h2 := cylDiff_fderiv_ofCyl (q := q) hp (0, u, w)
    have h3 : fderiv ℝ ofCyl q (0, u, w) = 0 := Prod.ext (hfst _) (by rw [← hb, h0]; rfl)
    rw [h3] at h2
    have h4 := congrArg Prod.snd h2
    simpa [cylDiff] using h4.symm)
  have h2 := hs z hz0 hzR b hb0
  have h3 : ((fderiv ℝ T z b, b) : ℝ × ℂ) = fderiv ℝ ofCyl q (fderiv ℝ T z b, u, w) :=
    Prod.ext (hfst (fderiv ℝ T z b, u, w)).symm (hsnd (fderiv ℝ T z b)).symm
  rw [h3, show ((T z, z) : ℝ × ℂ) = ofCyl q from rfl, ds2_ofCyl none hp] at h2
  rw [← hLb, clm_apply_pair] at h2
  simp only [ds2Cyl, graphQuad] at h2 ⊢
  rw [mul_comm (L (1, 0)), mul_comm (L (0, 1))]
  exact h2

end Cusp

/-! ## 5. A Cauchy surface that is a graph in spears -/

section Spears

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

open E0 E0Surgery BTZCuspCap

/-- **A spear in which `S` is a graph**: a chart `e` into `𝔼₀`, in the printed coordinates `(τ, z)`, `z = r e^{iθ}`, defined on a
neighbourhood of the spear of vertex `(v, 0)` and radius `R`, in which `S` is the graph of a continuous `T`, strictly above the head;
and the radius `ρ < R` of the cusp. -/
structure GraphSpear (S : Set M) where
  /-- The chart. -/
  e : OpenPartialHomeomorph M (ℝ × ℂ)
  /-- The height of the vertex. -/
  v : ℝ
  /-- The radius. -/
  R : ℝ
  /-- The radius of the cusp. -/
  ρ : ℝ
  /-- The function of which `S` is the graph. -/
  T : ℂ → ℝ
  isEChart : IsEChart none e
  ρ_pos : 0 < ρ
  ρ_lt : ρ < R
  subset : E0Spear.spear v R ⊆ e.target
  cont : ContinuousOn T (Metric.closedBall 0 R)
  above : ∀ z : ℂ, ‖z‖ ≤ R → v + ‖z‖ / 2 < T z
  graph : ∀ x ∈ E0Spear.spear v R, e.symm x ∈ S ↔ x.1 = T x.2

/-- **The causal facts of a Cauchy surface** of a globally hyperbolic `𝔼_{≥0}`-manifold. -/
theorem cauchy_facts (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) :
    C.IsAcausal S ∧ IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) ∧ (∀ y, y ∈ C.Jplus ⊤ S ∨ y ∈ C.Jminus ⊤ S) ∧
      ∀ y, y ∈ C.Jplus ⊤ S → y ∈ C.Jminus ⊤ S → y ∈ S := by
  have hA := singularFlatAxioms hM
  haveI := hM.t2; haveI := hM.secondCountable
  have hext := Causal.Causality.curvesExtend_of_t1_secondCountable C
  have hac := hS.isAcausal hA.causallyArcConnected hext
  refine ⟨hac, E0LM.sfa_isClosed_Jplus_cauchy hA hG hext hS, E0LM.sfa_isClosed_Jminus_cauchy hA hG hext hS,
    fun y => (Causal.Causality.IsCauchySurfaceOn.mem_Jplus_union_Jminus hS (q := y) trivial), ?_⟩
  rintro y ⟨z, hz, hzy⟩ ⟨w, hw, hyw⟩
  have h := hac z hz w hw (C.le_trans hzy hyw)
  subst h
  rw [hG.1 hyw hzy]; exact hz

/-- **A causal curve in a chart into `𝔼₀` is causal for `≼`.** -/
theorem le_of_curve (hM : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {c : ℝ → M} {s t : ℝ}
    (hst : s ≤ t) (hc : C.CausalCurveOn ⊤ c s t) (hO : ∀ u ∈ Icc s t, c u ∈ e.source) : Le (e (c s)) (e (c t)) := by
  obtain ⟨e₁, he₁, hs, h1⟩ := EGeZeroSpears.exists_isAEChart he ⟨_, hO s (left_mem_Icc.2 hst)⟩
  obtain ⟨C', hC', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hM.isEManifold)
  obtain rfl := huniq C hM.absolutelyMinimal (isNatural_iff.1 hM.isNatural)
  have h2 := hC'.2.1 none e₁ he₁
  have h3 : ∀ u ∈ Icc s t, e₁ (c u) = e (c u) := fun u hu => by
    rw [h1 _ (hO u hu)]; exact EGeZeroSpears.co.apply_symm_apply _
  have h4 := Causal.ChartIso.causalCurveOn_image h2 (W := Causal.chartSource e₁) le_rfl
    (Causal.CurveOn.restrict hc le_rfl le_rfl le_top fun u hu => by
      show _ ∈ e₁.source
      rw [hs]; exact hO u hu)
  have h5 := h4.le_of_le le_rfl hst le_rfl
  have h6 := e0_causality_le_iff.2 h5
  have h7 := E0.le_of_le h6
  simp only [comp_apply] at h7
  rwa [h3 s (left_mem_Icc.2 hst), h3 t (right_mem_Icc.2 hst)] at h7

/-- The parametrisation of an open part of `M` by an open set of `𝔼₀`. -/
theorem exists_param {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) :
    ∃ (W : Opens EGeZeroSpears.Mod0) (f : W → M), (W : Set EGeZeroSpears.Mod0) = {x | EGeZeroSpears.co x ∈ e.target} ∧ IsAEMorphism 𝐆 𝐗 f ∧
      IsOpenEmbedding f ∧ ∀ w : W, f w = e.symm (EGeZeroSpears.co w) := by
  set S : Opens M := ⟨e.source, e.open_source⟩ with hS
  set W : Opens EGeZeroSpears.Mod0 := ⟨{x | EGeZeroSpears.co x ∈ e.target}, e.open_target.preimage EGeZeroSpears.co.continuous⟩ with hW
  let κ : S ≃ₜ W :=
    { toFun := fun y => ⟨EGeZeroSpears.co.symm (e y), by
        show EGeZeroSpears.co _ ∈ e.target
        rw [Homeomorph.apply_symm_apply]; exact e.map_source y.2⟩
      invFun := fun w => ⟨e.symm (EGeZeroSpears.co w), e.map_target w.2⟩
      left_inv := fun y => Subtype.ext (by
        show e.symm (EGeZeroSpears.co (EGeZeroSpears.co.symm (e y))) = y
        rw [Homeomorph.apply_symm_apply, e.left_inv y.2])
      right_inv := fun w => Subtype.ext (by
        show EGeZeroSpears.co.symm (e (e.symm (EGeZeroSpears.co w))) = w
        rw [e.right_inv w.2, Homeomorph.symm_apply_apply])
      continuous_toFun := by
        refine Continuous.subtype_mk (EGeZeroSpears.co.symm.continuous.comp ?_) _
        exact continuousOn_iff_continuous_restrict.1 e.continuousOn
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact e.continuousOn_symm.comp_continuous (EGeZeroSpears.co.continuous.comp continuous_subtype_val) fun w => w.2 }
  have h1 : IsAEMorphism 𝐆 𝐗 (κ : S → W) := isAEMorphism_of_val_comp W he
  exact ⟨W, Subtype.val ∘ κ.symm, rfl, (isAEMorphism_opensSingular_val S).comp (IsAEMorphism.symm_of_homeomorph h1),
    S.isOpen.isOpenEmbedding_subtypeVal.comp κ.symm.isOpenEmbedding, fun w => rfl⟩

omit [SingularGXStructure 𝐆 𝐗 M] in
theorem img_eq {e : OpenPartialHomeomorph M (ℝ × ℂ)} {W : Opens EGeZeroSpears.Mod0} {f : W → M}
    (hW : (W : Set EGeZeroSpears.Mod0) = {x | EGeZeroSpears.co x ∈ e.target}) (hf : ∀ w : W, f w = e.symm (EGeZeroSpears.co w)) {A : Set E0}
    (hA : A ⊆ e.target) : EGeZeroSpears.img f (EGeZeroSpears.co ⁻¹' A) = e.symm '' A := by
  ext q
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨EGeZeroSpears.co w, hw, (hf w).symm⟩
  · rintro ⟨x, hx, rfl⟩
    have h1 : EGeZeroSpears.co.symm x ∈ (W : Set EGeZeroSpears.Mod0) := by
      rw [hW]; show EGeZeroSpears.co _ ∈ e.target; rw [Homeomorph.apply_symm_apply]; exact hA hx
    refine ⟨⟨_, h1⟩, show EGeZeroSpears.co (EGeZeroSpears.co.symm x) ∈ A by rwa [Homeomorph.apply_symm_apply], ?_⟩
    rw [hf]; simp

/-- The image of a spear by a chart is closed, in a globally hyperbolic manifold. -/
theorem isClosed_image_spear (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e)
    {v R : ℝ} (hR : 0 < R) (h : E0Spear.spear v R ⊆ e.target) : IsClosed (e.symm '' E0Spear.spear v R) := by
  obtain ⟨W, f, hW, hf, ho, hfe⟩ := exists_param he
  rw [← img_eq hW hfe h]
  exact EGeZeroSpears.isClosed_img hM hG hf ho hR (by rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear v R) => h hx)

/-- A closed subset of a spear has a closed image. -/
theorem isClosed_image_of_subset (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e)
    {v R : ℝ} (hR : 0 < R) (h : E0Spear.spear v R ⊆ e.target) {A : Set E0} (hA : IsClosed A) (hAs : A ⊆ E0Spear.spear v R) :
    IsClosed (e.symm '' A) := by
  have h1 : e.symm '' A = e.symm '' E0Spear.spear v R ∩ e ⁻¹' A := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, hAs hx, rfl⟩, by rw [mem_preimage, e.right_inv (h (hAs hx))]; exact hx⟩
    · rintro ⟨⟨x, hx, rfl⟩, h2⟩
      rw [mem_preimage, e.right_inv (h hx)] at h2
      exact ⟨x, h2, rfl⟩
  rw [h1]
  refine (e.continuousOn.mono ?_).preimage_isClosed_of_isClosed (isClosed_image_spear hM hG he hR h) hA
  rintro _ ⟨x, hx, rfl⟩; exact e.map_target (h hx)

theorem spear_mono {v R R' : ℝ} (h : R' ≤ R) : E0Spear.spear v R' ⊆ E0Spear.spear v R := fun _ hx => ⟨hx.1, hx.2.trans h⟩

namespace GraphSpear

variable (D : GraphSpear S)

theorem R_pos : 0 < D.R := D.ρ_pos.trans D.ρ_lt

/-- The spear, in `M`. -/
def body : Set M := D.e.symm '' E0Spear.spear D.v D.R

/-- The spear of radius `ρ`, in `M`. -/
def tube : Set M := D.e.symm '' E0Spear.spear D.v D.ρ

/-- The interior of the spear. -/
def inn : Set M := {y | y ∈ D.e.source ∧ D.v < fcoord (D.e y) ∧ rad (D.e y) < D.R}

/-- The function of the cusp, `T + g(r)`. -/
noncomputable def Tc : ℂ → ℝ := cuspC D.ρ D.T

/-- The cusp. -/
def cusp : Set M := {y | y ∈ D.inn ∧ (D.e y).2 ≠ 0 ∧ (D.e y).1 = D.Tc (D.e y).2}

theorem isOpen_inn : IsOpen D.inn := by
  have h : IsOpen {x : E0 | D.v < fcoord x ∧ rad x < D.R} :=
    (isOpen_lt continuous_const continuous_fcoord).inter (isOpen_lt continuous_rad continuous_const)
  exact D.e.isOpen_inter_preimage h

theorem inn_subset : D.inn ⊆ D.body := fun y hy => ⟨D.e y, ⟨hy.2.1.le, hy.2.2.le⟩, D.e.left_inv hy.1⟩

theorem tube_subset : D.tube ⊆ D.body := image_mono (spear_mono D.ρ_lt.le)

theorem tube_sub : E0Spear.spear D.v D.ρ ⊆ D.e.target := (spear_mono D.ρ_lt.le).trans D.subset

theorem mem_body {y : M} : y ∈ D.body ↔ y ∈ D.e.source ∧ D.e y ∈ E0Spear.spear D.v D.R := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨D.e.map_target (D.subset hx), by rwa [D.e.right_inv (D.subset hx)]⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, D.e.left_inv h1⟩

theorem mem_tube {y : M} : y ∈ D.tube ↔ y ∈ D.e.source ∧ D.e y ∈ E0Spear.spear D.v D.ρ := by
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨D.e.map_target (D.tube_sub hx), by rwa [D.e.right_inv (D.tube_sub hx)]⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, D.e.left_inv h1⟩

theorem T_le_Tc (z : ℂ) : D.T z ≤ D.Tc z := le_add_of_nonneg_right (cuspG_nonneg (norm_nonneg z))

theorem Tc_of_ge {z : ℂ} (h : D.ρ ≤ ‖z‖) : D.Tc z = D.T z := by simp [Tc, cuspC, cuspG_of_ge D.ρ_pos h]

theorem continuousAt_T {z : ℂ} (h : ‖z‖ < D.R) : ContinuousAt D.T z :=
  D.cont.continuousAt (Metric.closedBall_mem_nhds_of_mem (by simpa using h))

theorem continuousAt_Tc {z : ℂ} (h : ‖z‖ < D.R) (h0 : z ≠ 0) : ContinuousAt D.Tc z :=
  (D.continuousAt_T h).add ((contDiffAt_cuspG (n := 0) (norm_ne_zero_iff.2 h0)).continuousAt.comp continuous_norm.continuousAt)

theorem continuousAt_Tc_e {y : M} (h : y ∈ D.inn) (h0 : (D.e y).2 ≠ 0) : ContinuousAt (fun x => D.Tc (D.e x).2) y :=
  ContinuousAt.comp (g := D.Tc) (f := fun x => (D.e x).2) (D.continuousAt_Tc h.2.2 h0) (D.e.continuousAt h.1).snd

/-- On or above the graph, with `r < R`, one is in the interior of the spear. -/
theorem lt_fcoord {x : E0} (hr : rad x ≤ D.R) (h : D.T x.2 ≤ x.1) : D.v < fcoord x := by
  have := D.above x.2 hr
  simp only [fcoord, rad]; linarith

theorem mem_inn {y : M} (h : y ∈ D.e.source) (hr : rad (D.e y) < D.R) (hT : D.T (D.e y).2 ≤ (D.e y).1) : y ∈ D.inn :=
  ⟨h, D.lt_fcoord hr.le hT, hr⟩

theorem mem_iff {y : M} (h : y ∈ D.body) : y ∈ S ↔ (D.e y).1 = D.T (D.e y).2 := by
  obtain ⟨h1, h2⟩ := D.mem_body.1 h
  rw [← D.graph _ h2, D.e.left_inv h1]

/-- A singular point of the spear is a point of its axis. -/
theorem mem_sing_iff {y : M} (h : y ∈ D.body) : y ∈ Sing 𝐆 𝐗 M ↔ (D.e y).2 = 0 :=
  D.isEChart.mem_sing_iff EGeZeroSpears.none_ne_twoPi (D.mem_body.1 h).1

theorem mem_sing0_iff {y : M} (h : y ∈ D.body) : y ∈ singType M 0 ↔ (D.e y).2 = 0 := by
  rw [← D.mem_sing_iff h]
  exact ⟨fun h => h.1, fun h' => ⟨h', hasType_of_isEChart D.isEChart (D.mem_body.1 h).1⟩⟩

theorem mem_reg_iff {y : M} (h : y ∈ D.body) : y ∈ Reg 𝐆 𝐗 M ↔ (D.e y).2 ≠ 0 := by
  rw [ne_eq, ← D.mem_sing_iff h]; exact not_not.symm

/-- Vertical lines are causal in `M`. -/
theorem le_vertical (hM : IsSpacetime C) {τ τ' : ℝ} {z : ℂ} (h : τ ≤ τ') (hx : ((τ, z) : E0) ∈ E0Spear.spear D.v D.R) :
    C.le ⊤ (D.e.symm (τ, z)) (D.e.symm (τ', z)) := by
  have hmem : ∀ t, τ ≤ t → ((t, z) : E0) ∈ E0Spear.spear D.v D.R := fun t ht =>
    ⟨by have := hx.1; simp only [fcoord, rad] at this ⊢; linarith, hx.2⟩
  refine EGeZeroSpears.le_of_chart hM D.isEChart (O := ⟨D.e.target, D.e.open_target⟩) subset_rfl (D.subset hx) (D.subset (hmem _ h))
    (E0Spear.le_vertical h fun s hs => D.subset (hmem _ ?_))
  nlinarith [hs.1, hs.2]

variable (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S)
include hM hG hS

theorem mem_Jplus_iff {y : M} (h : y ∈ D.body) : y ∈ C.Jplus ⊤ S ↔ D.T (D.e y).2 ≤ (D.e y).1 := by
  obtain ⟨-, -, -, hcov, hint⟩ := cauchy_facts hM hG hS
  obtain ⟨h1, h2⟩ := D.mem_body.1 h
  have hT : ((D.T (D.e y).2, (D.e y).2) : E0) ∈ E0Spear.spear D.v D.R :=
    ⟨(D.lt_fcoord (x := (D.T (D.e y).2, (D.e y).2)) h2.2 le_rfl).le, h2.2⟩
  have hTS : D.e.symm (D.T (D.e y).2, (D.e y).2) ∈ S := (D.graph _ hT).2 rfl
  constructor
  · intro h3
    by_contra h4
    push Not at h4
    have h5 : y ∈ C.Jminus ⊤ S := by
      refine ⟨_, hTS, ?_⟩
      have := D.le_vertical hM (z := (D.e y).2) h4.le h2
      rwa [show (((D.e y).1, (D.e y).2) : ℝ × ℂ) = D.e y from rfl, D.e.left_inv h1] at this
    exact h4.ne ((D.mem_iff h).1 (hint y h3 h5))
  · intro h3
    refine ⟨_, hTS, ?_⟩
    have := D.le_vertical hM (z := (D.e y).2) h3 hT
    rwa [show (((D.e y).1, (D.e y).2) : ℝ × ℂ) = D.e y from rfl, D.e.left_inv h1] at this

theorem mem_Jminus_iff {y : M} (h : y ∈ D.body) : y ∈ C.Jminus ⊤ S ↔ (D.e y).1 ≤ D.T (D.e y).2 := by
  obtain ⟨-, -, -, hcov, hint⟩ := cauchy_facts hM hG hS
  obtain ⟨h1, h2⟩ := D.mem_body.1 h
  constructor
  · intro h3
    by_contra h4
    push Not at h4
    exact h4.ne' ((D.mem_iff h).1 (hint y ((D.mem_Jplus_iff hM hG hS h).2 h4.le) h3))
  · intro h3
    refine ⟨D.e.symm (D.T (D.e y).2, (D.e y).2), (D.graph _ ⟨(D.lt_fcoord (x := (D.T (D.e y).2, (D.e y).2)) h2.2 le_rfl).le, h2.2⟩).2 rfl, ?_⟩
    have := D.le_vertical hM (z := (D.e y).2) h3 h2
    rwa [show (((D.e y).1, (D.e y).2) : ℝ × ℂ) = D.e y from rfl, D.e.left_inv h1] at this

end GraphSpear

end Spears

/-! ## 6. The surface with the cusps, and its two sides -/

section Family

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

open E0 E0Surgery BTZCuspCap

/-- **A locally finite family of disjoint spears that covers `S ∩ sing₀(M)`**, `S` a graph in each. Any index type; finitely many or not. -/
structure SpearFamily (S : Set M) where
  /-- The indices. -/
  ι : Type w
  /-- The spears. -/
  D : ι → GraphSpear S
  disjoint : Pairwise fun i j => Disjoint (D i).body (D j).body
  locallyFinite : LocallyFinite fun i => (D i).body
  covers : S ∩ singType M 0 ⊆ ⋃ i, (D i).body

namespace SpearFamily

variable (F : SpearFamily.{u, w} S)

/-- **`Σ*`**: `Σ` off the spears of radii `ρ_i`, and the cusps. -/
def star : Set M := (S \ ⋃ i, (F.D i).tube) ∪ ⋃ i, (F.D i).cusp

theorem eq_of_mem {i j : F.ι} {y : M} (h : y ∈ (F.D i).body) (h' : y ∈ (F.D j).body) : i = j := by
  by_contra hij
  exact disjoint_left.1 (F.disjoint hij) h h'

variable {F}

theorem mem_star_iff_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) :
    y ∈ F.star ↔ ((F.D i).e y).2 ≠ 0 ∧ ((F.D i).e y).1 = (F.D i).Tc ((F.D i).e y).2 := by
  have hb := (F.D i).inn_subset h
  constructor
  · rintro (⟨h1, h2⟩ | h1)
    · have h3 : (F.D i).ρ < ‖((F.D i).e y).2‖ := by
        by_contra h4
        push Not at h4
        exact h2 (mem_iUnion.2 ⟨i, (F.D i).mem_tube.2 ⟨h.1, h.2.1.le, h4⟩⟩)
      exact ⟨norm_pos_iff.1 ((F.D i).ρ_pos.trans h3), by rw [(F.D i).Tc_of_ge h3.le]; exact ((F.D i).mem_iff hb).1 h1⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      obtain rfl := F.eq_of_mem hb ((F.D j).inn_subset hj.1)
      exact hj.2
  · exact fun h1 => Or.inr (mem_iUnion.2 ⟨i, h, h1⟩)

theorem mem_star_iff_of_not_tube {y : M} (h : y ∉ ⋃ i, (F.D i).tube) : y ∈ F.star ↔ y ∈ S := by
  constructor
  · rintro (h1 | h1)
    · exact h1.1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      have h3 : (F.D i).ρ < ‖((F.D i).e y).2‖ := by
        by_contra h4
        push Not at h4
        exact h (mem_iUnion.2 ⟨i, (F.D i).mem_tube.2 ⟨hi.1.1, hi.1.2.1.le, h4⟩⟩)
      rw [(F.D i).mem_iff ((F.D i).inn_subset hi.1), ← (F.D i).Tc_of_ge h3.le]
      exact hi.2.2
  · exact fun h1 => Or.inl ⟨h1, h⟩

variable (F)

theorem disjoint_sing {y : M} (h : y ∈ F.star) : y ∉ singType M 0 := by
  rcases h with ⟨h1, h2⟩ | h1
  · intro h3
    obtain ⟨i, hi⟩ := mem_iUnion.1 (F.covers ⟨h1, h3⟩)
    have h4 := ((F.D i).mem_sing0_iff hi).1 h3
    refine h2 (mem_iUnion.2 ⟨i, (F.D i).mem_tube.2 ⟨((F.D i).mem_body.1 hi).1, ((F.D i).mem_body.1 hi).2.1, ?_⟩⟩)
    rw [show rad ((F.D i).e y) = 0 from by simp [rad, h4]]; exact (F.D i).ρ_pos.le
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    rw [(F.D i).mem_sing0_iff ((F.D i).inn_subset hi.1)]
    exact hi.2.1

/-- The points strictly below `Σ*`: those not in `J⁺(Σ)`, and in the spears those below the cusp. -/
def low (C : Causal.Causality M) : Set M := (C.Jplus ⊤ S)ᶜ ∪ ⋃ i, {y | y ∈ (F.D i).inn ∧ ((F.D i).e y).2 ≠ 0 ∧ ((F.D i).e y).1 < (F.D i).Tc ((F.D i).e y).2}

/-- The points strictly above `Σ*`. -/
def up (C : Causal.Causality M) : Set M := ((C.Jminus ⊤ S)ᶜ \ ⋃ i, (F.D i).tube) ∪
  ⋃ i, {y | y ∈ (F.D i).inn ∧ ((F.D i).e y).2 ≠ 0 ∧ (F.D i).Tc ((F.D i).e y).2 < ((F.D i).e y).1}

variable (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S)
include hM hG

theorem isClosed_tubes : IsClosed (⋃ i, (F.D i).tube) :=
  (F.locallyFinite.subset fun i => (F.D i).tube_subset).isClosed_iUnion fun i =>
    isClosed_image_spear hM hG (F.D i).isEChart (F.D i).ρ_pos (F.D i).tube_sub

include hS

theorem isOpen_low : IsOpen (F.low C) := by
  obtain ⟨-, hJp, -⟩ := cauchy_facts hM hG hS
  refine hJp.isOpen_compl.union (isOpen_iUnion fun i => ?_)
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨h1, h2, h3⟩
  have he := (F.D i).e.continuousAt h1.1
  have hT := (F.D i).continuousAt_Tc_e h1 h2
  filter_upwards [(F.D i).isOpen_inn.mem_nhds h1, he.snd.eventually_ne h2,
    ContinuousAt.eventually_lt he.fst hT h3] with z e1 e2 e3 using ⟨e1, e2, e3⟩

theorem isOpen_up : IsOpen (F.up C) := by
  obtain ⟨-, -, hJm, -⟩ := cauchy_facts hM hG hS
  refine (hJm.isOpen_compl.sdiff (F.isClosed_tubes hM hG)).union (isOpen_iUnion fun i => ?_)
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨h1, h2, h3⟩
  have he := (F.D i).e.continuousAt h1.1
  have hT := (F.D i).continuousAt_Tc_e h1 h2
  filter_upwards [(F.D i).isOpen_inn.mem_nhds h1, he.snd.eventually_ne h2,
    ContinuousAt.eventually_lt hT he.fst h3] with z e1 e2 e3 using ⟨e1, e2, e3⟩

variable {F}

theorem mem_low_iff_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) (h0 : ((F.D i).e y).2 ≠ 0) :
    y ∈ F.low C ↔ ((F.D i).e y).1 < (F.D i).Tc ((F.D i).e y).2 := by
  have hb := (F.D i).inn_subset h
  constructor
  · rintro (h1 | h1)
    · rw [mem_compl_iff, (F.D i).mem_Jplus_iff hM hG hS hb, not_le] at h1
      exact h1.trans_le ((F.D i).T_le_Tc _)
    · obtain ⟨j, hj⟩ := mem_iUnion.1 h1
      obtain rfl := F.eq_of_mem hb ((F.D j).inn_subset hj.1)
      exact hj.2.2
  · exact fun h1 => Or.inr (mem_iUnion.2 ⟨i, h, h0, h1⟩)

theorem notMem_low_of_star {y : M} (h : y ∈ F.star) : y ∉ F.low C := by
  intro h'
  rcases h with ⟨h1, h2⟩ | h1
  · rcases h' with h3 | h3
    · exact h3 ⟨y, h1, C.le_refl trivial⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
      have h4 := (mem_star_iff_of_inn hi.1).1 (Or.inl ⟨h1, h2⟩)
      exact hi.2.2.ne h4.2
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact ((mem_low_iff_of_inn hM hG hS hi.1 hi.2.1).1 h').ne hi.2.2

theorem notMem_low_of_up {y : M} (h : y ∈ F.up C) : y ∉ F.low C := by
  intro h'
  rcases h with ⟨h1, h2⟩ | h1
  · rcases h' with h3 | h3
    · exact (((cauchy_facts hM hG hS).2.2.2.1 y).elim h3 h1).elim
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h3
      have h4 : (F.D i).ρ < ‖((F.D i).e y).2‖ := by
        by_contra h4
        push Not at h4
        exact h2 (mem_iUnion.2 ⟨i, (F.D i).mem_tube.2 ⟨hi.1.1, hi.1.2.1.le, h4⟩⟩)
      refine h1 (((F.D i).mem_Jminus_iff hM hG hS ((F.D i).inn_subset hi.1)).2 ?_)
      rw [← (F.D i).Tc_of_ge h4.le]; exact hi.2.2.le
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact lt_asymm ((mem_low_iff_of_inn hM hG hS hi.1 hi.2.1).1 h') hi.2.2

/-- A point that is not on a BTZ line is below, on, or above `Σ*`. -/
theorem mem_low_or (y : M) (h0 : y ∉ singType M 0) : y ∈ F.low C ∨ y ∈ F.star ∨ y ∈ F.up C := by
  by_cases h1 : y ∈ C.Jplus ⊤ S
  swap
  · exact Or.inl (Or.inl h1)
  by_cases h2 : ∃ i, y ∈ (F.D i).inn
  · obtain ⟨i, hi⟩ := h2
    have h3 : ((F.D i).e y).2 ≠ 0 := fun h => h0 (((F.D i).mem_sing0_iff ((F.D i).inn_subset hi)).2 h)
    rcases lt_trichotomy ((F.D i).e y).1 ((F.D i).Tc ((F.D i).e y).2) with h | h | h
    · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, hi, h3, h⟩))
    · exact Or.inr (Or.inl ((mem_star_iff_of_inn hi).2 ⟨h3, h⟩))
    · exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨i, hi, h3, h⟩)))
  · push Not at h2
    have h3 : y ∉ ⋃ i, (F.D i).tube := fun h => by
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have h4 := (F.D i).mem_tube.1 hi
      exact h2 i ((F.D i).mem_inn h4.1 (h4.2.2.trans_lt (F.D i).ρ_lt) (((F.D i).mem_Jplus_iff hM hG hS ((F.D i).tube_subset hi)).1 h1))
    by_cases h4 : y ∈ C.Jminus ⊤ S
    · exact Or.inr (Or.inl ((mem_star_iff_of_not_tube h3).2 ((cauchy_facts hM hG hS).2.2.2.2 y h1 h4)))
    · exact Or.inr (Or.inr (Or.inl ⟨h4, h3⟩))

/-- A point of `J⁺(Σ)`, off `Σ`, which is below or on `Σ*`, is in a spear between `Σ` and the cusp. -/
theorem exists_between {y : M} (h1 : y ∈ C.Jplus ⊤ S) (h2 : y ∈ F.low C ∨ y ∈ F.star ∧ y ∉ S) :
    ∃ i, y ∈ (F.D i).inn ∧ ((F.D i).e y).2 ≠ 0 ∧ rad ((F.D i).e y) ≤ (F.D i).ρ ∧ (F.D i).T ((F.D i).e y).2 ≤ ((F.D i).e y).1 ∧
      ((F.D i).e y).1 ≤ (F.D i).Tc ((F.D i).e y).2 := by
  have key : ∀ i, y ∈ (F.D i).inn → ((F.D i).e y).2 ≠ 0 → ((F.D i).e y).1 ≤ (F.D i).Tc ((F.D i).e y).2 →
      (((F.D i).e y).1 < (F.D i).Tc ((F.D i).e y).2 ∨ y ∉ S) → _ := fun i hi h0 h3 h4 => by
    have hT := ((F.D i).mem_Jplus_iff hM hG hS ((F.D i).inn_subset hi)).1 h1
    refine (⟨i, hi, h0, ?_, hT, h3⟩ : ∃ i, y ∈ (F.D i).inn ∧ ((F.D i).e y).2 ≠ 0 ∧ rad ((F.D i).e y) ≤ (F.D i).ρ ∧ (F.D i).T ((F.D i).e y).2 ≤ ((F.D i).e y).1 ∧
      ((F.D i).e y).1 ≤ (F.D i).Tc ((F.D i).e y).2)
    by_contra h5
    push Not at h5
    rw [(F.D i).Tc_of_ge (le_of_lt h5)] at h3 h4
    rcases h4 with h4 | h4
    · exact absurd h4 (not_lt.2 hT)
    · exact h4 (((F.D i).mem_iff ((F.D i).inn_subset hi)).2 (le_antisymm h3 hT))
  rcases h2 with h2 | ⟨h2, h3⟩
  · rcases h2 with h2 | h2
    · exact absurd h1 h2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact key i hi.1 hi.2.1 hi.2.2.le (Or.inl hi.2.2)
  · rcases h2 with h2 | h2
    · exact absurd h2.1 h3
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h2
      exact key i hi.1 hi.2.1 hi.2.2.le (Or.inr h3)

end SpearFamily

end Family

/-! ## 7. `Σ*` is a Cauchy surface of `reg_{>0}(M)` -/

section Cauchy

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

open E0 E0Surgery BTZCuspCap

namespace GraphSpear

variable (D : GraphSpear S)

/-- The part of the spear between `Σ` and the cusp, with `r ≤ ρ`. -/
def mid : Set M := {y | y ∈ D.inn ∧ (D.e y).2 ≠ 0 ∧ rad (D.e y) ≤ D.ρ ∧ D.T (D.e y).2 ≤ (D.e y).1 ∧ (D.e y).1 ≤ D.Tc (D.e y).2}

theorem exists_isClosed_mid (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) :
    ∃ Z : Set M, IsClosed Z ∧ ∀ y, y ∉ singType M 0 → (y ∈ Z ↔ y ∈ D.mid) := by
  let A : Set E0 := E0Spear.spear D.v D.ρ ∩ {x | x.2 = 0 ∨ (D.T x.2 ≤ x.1 ∧ x.1 ≤ D.Tc x.2)}
  have hA : IsClosed A := by
    refine isClosed_of_closure_subset fun x hx => ?_
    have h1 : x ∈ E0Spear.spear D.v D.ρ := (E0Spear.isClosed_spear _ _).closure_subset_iff.2 inter_subset_left hx
    refine ⟨h1, ?_⟩
    by_cases h0 : x.2 = 0
    · exact Or.inl h0
    right
    have hr : ‖x.2‖ < D.R := h1.2.trans_lt D.ρ_lt
    haveI : (𝓝[A] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
    have hev : ∀ᶠ z in 𝓝[A] x, D.T z.2 ≤ z.1 ∧ z.1 ≤ D.Tc z.2 := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (continuous_snd.continuousAt.eventually_ne h0)] with z hz hz0
      exact hz.2.resolve_left hz0
    have c1 : ContinuousAt (fun z : E0 => D.T z.2) x := ContinuousAt.comp (g := D.T) (D.continuousAt_T hr) continuousAt_snd
    have c2 : ContinuousAt (fun z : E0 => D.Tc z.2) x := ContinuousAt.comp (g := D.Tc) (D.continuousAt_Tc hr h0) continuousAt_snd
    have c3 : ContinuousAt (fun z : E0 => z.1) x := continuousAt_fst
    exact ⟨le_of_tendsto_of_tendsto (c1.mono_left nhdsWithin_le_nhds) (c3.mono_left nhdsWithin_le_nhds) (hev.mono fun z h => h.1),
      le_of_tendsto_of_tendsto (c3.mono_left nhdsWithin_le_nhds) (c2.mono_left nhdsWithin_le_nhds) (hev.mono fun z h => h.2)⟩
  refine ⟨D.e.symm '' A, isClosed_image_of_subset hM hG D.isEChart D.ρ_pos D.tube_sub hA inter_subset_left, fun y hy => ⟨?_, ?_⟩⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    have h1 : D.e (D.e.symm x) = x := D.e.right_inv (D.tube_sub hx)
    have h2 : D.e.symm x ∈ D.body := ⟨x, spear_mono D.ρ_lt.le hx, rfl⟩
    have h3 : x.2 ≠ 0 := fun h => hy ((D.mem_sing0_iff h2).2 (by rw [h1]; exact h))
    have h4 := hx'.resolve_left h3
    refine ⟨D.mem_inn (D.mem_body.1 h2).1 ?_ ?_, ?_⟩ <;> rw [h1]
    · exact hx.2.trans_lt D.ρ_lt
    · exact h4.1
    · exact ⟨h3, hx.2, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨D.e y, ⟨⟨h1.2.1.le, h3⟩, Or.inr h4⟩, D.e.left_inv h1.1⟩

/-- The part of `mid` with `r ≥ ε` is in a compact set of regular points. -/
theorem exists_isCompact_mid {ε : ℝ} (hε : 0 < ε) : ∃ Q : Set M, IsCompact Q ∧ ∀ y ∈ D.mid, ε ≤ rad (D.e y) → y ∈ Q := by
  let A : Set ℂ := Metric.closedBall 0 D.ρ ∩ {z | ε ≤ ‖z‖}
  have hA : IsCompact A := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_norm)
  have hAR : ∀ z ∈ A, ‖z‖ < D.R ∧ z ≠ 0 := fun z hz =>
    ⟨(mem_closedBall_zero_iff.1 hz.1).trans_lt D.ρ_lt, norm_pos_iff.1 (hε.trans_le hz.2)⟩
  let g : ℝ × ℂ → E0 := fun p => ((1 - p.1) * D.T p.2 + p.1 * D.Tc p.2, p.2)
  have hg : ContinuousOn g (Icc 0 1 ×ˢ A) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hAR p.2 hp.2
    have c1 : ContinuousAt (fun z : ℝ × ℂ => D.T z.2) p := ContinuousAt.comp (g := D.T) (D.continuousAt_T h1) continuousAt_snd
    have c2 : ContinuousAt (fun z : ℝ × ℂ => D.Tc z.2) p := ContinuousAt.comp (g := D.Tc) (D.continuousAt_Tc h1 h2) continuousAt_snd
    have c3 : ContinuousAt (fun z : ℝ × ℂ => z.1) p := continuousAt_fst
    exact ((((continuousAt_const.sub c3).mul c1).add (c3.mul c2)).prodMk continuousAt_snd).continuousWithinAt
  have hK := (isCompact_Icc.prod hA).image_of_continuousOn hg
  have hsp : g '' (Icc 0 1 ×ˢ A) ⊆ E0Spear.spear D.v D.R := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨h1, h2⟩ := hAR p.2 hp.2
    refine ⟨(D.lt_fcoord (x := g p) h1.le ?_).le, h1.le⟩
    show D.T p.2 ≤ (1 - p.1) * D.T p.2 + p.1 * D.Tc p.2
    nlinarith [D.T_le_Tc p.2, hp.1.1]
  refine ⟨D.e.symm '' (g '' (Icc 0 1 ×ˢ A)), hK.image_of_continuousOn (D.e.continuousOn_symm.mono (hsp.trans D.subset)), ?_⟩
  · rintro y ⟨h1, h2, h3, h4, h5⟩ h6
    refine ⟨D.e y, ?_, D.e.left_inv h1.1⟩
    have hz : (D.e y).2 ∈ A := ⟨mem_closedBall_zero_iff.2 h3, h6⟩
    rcases (h4.trans h5).eq_or_lt with h7 | h7
    · exact ⟨(0, (D.e y).2), ⟨⟨le_rfl, zero_le_one⟩, hz⟩, Prod.ext (by simp only [g]; linarith) rfl⟩
    · refine ⟨(((D.e y).1 - D.T (D.e y).2) / (D.Tc (D.e y).2 - D.T (D.e y).2), (D.e y).2), ⟨⟨?_, ?_⟩, hz⟩, Prod.ext ?_ rfl⟩
      · exact div_nonneg (by linarith) (by linarith)
      · exact (div_le_one (by linarith)).2 (by linarith)
      · simp only [g]
        have : D.Tc (D.e y).2 - D.T (D.e y).2 ≠ 0 := by linarith
        field_simp; ring

end GraphSpear

namespace SpearFamily

variable {F : SpearFamily.{u, w} S} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S)
include hM hG hS

/-- **Going down from a point above `Σ` and on or below the cusp one stays in the spear**, as long as one is above `Σ`. -/
theorem mem_mid_down {i : F.ι} {c : ℝ → M} {a b : ℝ} (hc : C.CausalCurveOn ⊤ c a b)
    (h0 : ∀ s ∈ Icc a b, c s ∉ singType M 0) (hJ : ∀ s ∈ Icc a b, c s ∈ C.Jplus ⊤ S)
    (hH : HeightIncr (polarFn (F.D i).Tc) (F.D i).ρ) (hb : c b ∈ (F.D i).mid) : ∀ s ∈ Icc a b, c s ∈ (F.D i).mid := by
  obtain ⟨Z, hZ, hZm⟩ := (F.D i).exists_isClosed_mid hM hG
  have hcont : ContinuousOn c (Icc a b) := hc.continuousOn C.isRelFamily_le
  -- run backwards
  have hneg : ∀ t ∈ Icc (-b) (-a), -t ∈ Icc a b := fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hsub : Icc (-b) (-a) ⊆ {t | c (-t) ∈ Z} := by
    refine IsClosed.Icc_subset_of_forall_exists_gt ?_ ?_ ?_
    · rw [inter_comm]
      exact (hcont.comp continuous_neg.continuousOn hneg).preimage_isClosed_of_isClosed isClosed_Icc hZ
    · rcases le_or_gt a b with h | h
      · show c (- -b) ∈ Z
        rw [neg_neg, hZm _ (h0 b (right_mem_Icc.2 h))]; exact hb
      · show c (- -b) ∈ Z
        rw [neg_neg]
        exact (hZm _ fun h' => hb.2.1 (((F.D i).mem_sing0_iff ((F.D i).inn_subset hb.1)).1 h')).2 hb
    · rintro t ⟨ht, ht'⟩ u hu
      have hs := hneg t ⟨ht'.1, ht'.2.le⟩
      have h1 := (hZm _ (h0 _ hs)).1 ht
      have h2 : ∀ᶠ s in 𝓝[Icc a b] (-t), c s ∈ (F.D i).inn := (hcont _ hs) ((F.D i).isOpen_inn.mem_nhds h1.1)
      obtain ⟨ε, hε, h3⟩ := Metric.mem_nhdsWithin_iff.1 h2
      set r := min (min u (-a)) (t + ε / 2) with hr
      have hr1 : t < r := lt_min (lt_min hu ht'.2) (by linarith)
      have hr2 : r ≤ u := (min_le_left _ _).trans (min_le_left _ _)
      have hr3 : r ≤ -a := (min_le_left _ _).trans (min_le_right _ _)
      have hr4 : r ≤ t + ε / 2 := min_le_right _ _
      have hrm : -r ∈ Icc a b := ⟨by linarith, by linarith [hs.2]⟩
      refine ⟨r, ?_, hr1, hr2⟩
      show c (-r) ∈ Z
      rw [hZm _ (h0 _ hrm)]
      have hinn : ∀ s ∈ Icc (-r) (-t), c s ∈ (F.D i).inn := fun s hs' => h3 ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2],
        ⟨hrm.1.trans hs'.1, hs'.2.trans hs.2⟩⟩
      have hrt : -r ≤ -t := by linarith
      have hle := le_of_curve hM (F.D i).isEChart hrt (Causal.CurveOn.restrict hc hrm.1 hs.2 le_rfl fun _ _ => trivial) fun s hs' => (hinn s hs').1
      have h4 := hinn _ (left_mem_Icc.2 hrt)
      have hb4 := (F.D i).inn_subset h4
      have h5 : ((F.D i).e (c (-r))).2 ≠ 0 := fun h => h0 _ hrm (((F.D i).mem_sing0_iff hb4).2 h)
      refine ⟨h4, h5, (rad_le_of_le hle).trans h1.2.2.1, ((F.D i).mem_Jplus_iff hM hG hS hb4).1 (hJ _ hrm), ?_⟩
      by_cases heq : (F.D i).e (c (-r)) = (F.D i).e (c (-t))
      · rw [heq]; exact h1.2.2.2.2
      · have h6 := hH _ _ hle (norm_pos_iff.2 h5) h1.2.2.1 heq
        rw [height_polarFn, height_polarFn] at h6
        linarith [h1.2.2.2.2]
  intro s hs
  have h1 : c (- -s) ∈ Z := hsub ⟨by linarith [hs.2], by linarith [hs.1]⟩
  rw [neg_neg] at h1
  exact (hZm _ (h0 s hs)).1 h1

/-- **`{below Σ*}` is a past set, strictly**: along a causal curve without BTZ point that ends below or on `Σ*`, the points
other than the last are below `Σ*`. -/
theorem low_of_curve (hH : ∀ i, HeightIncr (polarFn (F.D i).Tc) (F.D i).ρ) {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : C.CausalCurveOn ⊤ c a b)
    (h0 : ∀ s ∈ Icc a b, c s ∉ singType M 0) (hb : c b ∈ F.low C ∨ c b ∈ F.star) (hne : c a ≠ c b) : c a ∈ F.low C := by
  obtain ⟨hac, -, -, -, hint⟩ := cauchy_facts hM hG hS
  have hle : C.le ⊤ (c a) (c b) := hc.le_of_le le_rfl hab le_rfl
  by_cases hJ : ∀ s ∈ Icc a b, c s ∈ C.Jplus ⊤ S
  swap
  · push Not at hJ
    obtain ⟨s, hs, h1⟩ := hJ
    refine Or.inl fun h2 => h1 ?_
    obtain ⟨z, hz, h3⟩ := h2
    exact ⟨z, hz, C.le_trans h3 (hc.le_of_le le_rfl hs.1 hs.2)⟩
  by_cases hbS : c b ∈ S
  · exfalso
    have h1 := hint (c a) (hJ a (left_mem_Icc.2 hab)) ⟨c b, hbS, hle⟩
    exact hne (hac _ h1 _ hbS hle)
  obtain ⟨i, hi⟩ := exists_between hM hG hS (hJ b (right_mem_Icc.2 hab)) (hb.imp id fun h => ⟨h, hbS⟩)
  have h1 := mem_mid_down hM hG hS hc h0 hJ (hH i) hi
  have h2 := h1 a (left_mem_Icc.2 hab)
  rw [mem_low_iff_of_inn hM hG hS h2.1 h2.2.1]
  have h3 := le_of_curve hM (F.D i).isEChart hab hc fun s hs => (h1 s hs).1.1
  have h4 := hH i _ _ h3 (norm_pos_iff.2 h2.2.1) hi.2.2.1 fun h => hne (by
    rw [← (F.D i).e.left_inv h2.1.1, h, (F.D i).e.left_inv hi.1.1])
  rw [height_polarFn, height_polarFn] at h4
  linarith [hi.2.2.2.2]

/-- Going up from a point of the spear between `Σ` and the cusp, a curve that stays below `Σ*` stays in the spear. -/
theorem mem_mid_up {i : F.ι} {c : ℝ → M} {a b : ℝ} (hab : a ≤ b) (hc : C.CausalCurveOn ⊤ c a b)
    (h0 : ∀ s ∈ Icc a b, c s ∉ singType M 0) (hJ : ∀ s ∈ Icc a b, c s ∈ C.Jplus ⊤ S)
    (hL : ∀ s ∈ Icc a b, c s ∈ F.low C) (ha : c a ∈ (F.D i).mid) : ∀ s ∈ Icc a b, c s ∈ (F.D i).mid := by
  obtain ⟨Z, hZ, hZm⟩ := (F.D i).exists_isClosed_mid hM hG
  have hcont : ContinuousOn c (Icc a b) := hc.continuousOn C.isRelFamily_le
  have hsub : Icc a b ⊆ {t | c t ∈ Z} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ((hZm _ (h0 a (left_mem_Icc.2 hab))).2 ha) ?_
    · rw [inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc hZ
    · rintro t ⟨ht, ht'⟩
      have hs : t ∈ Icc a b := ⟨ht'.1, ht'.2.le⟩
      have h1 := (hZm _ (h0 _ hs)).1 ht
      have h2 : ∀ᶠ s in 𝓝[Icc a b] t, c s ∈ (F.D i).inn := (hcont _ hs) ((F.D i).isOpen_inn.mem_nhds h1.1)
      have h3 : 𝓝[>] t ≤ 𝓝[Icc a b] t :=
        (nhdsWithin_Ioc_eq_nhdsGT ht'.2).symm.le.trans (nhdsWithin_mono _ fun s hs' => ⟨ht'.1.trans hs'.1.le, hs'.2⟩)
      filter_upwards [h3 h2, h3 self_mem_nhdsWithin] with s hs1 hs2
      show c s ∈ Z
      have hb4 := (F.D i).inn_subset hs1
      rw [hZm _ (h0 _ hs2)]
      have h5 : ((F.D i).e (c s)).2 ≠ 0 := fun h => h0 _ hs2 (((F.D i).mem_sing0_iff hb4).2 h)
      have h6 := (mem_low_iff_of_inn hM hG hS hs1 h5).1 (hL _ hs2)
      have h7 := ((F.D i).mem_Jplus_iff hM hG hS hb4).1 (hJ _ hs2)
      refine ⟨hs1, h5, ?_, h7, h6.le⟩
      by_contra h8
      push Not at h8
      rw [(F.D i).Tc_of_ge (le_of_lt h8)] at h6
      exact absurd h6 (not_lt.2 h7)
  exact fun s hs => (hZm _ (h0 s hs)).1 (hsub hs)

/-- **`Σ*` is a Cauchy surface of `reg_{>0}(M)`**, for a surface `Σ` whose height in each spear increases strictly along `≼`. No
differentiability is used here, and no compactness. -/
theorem isCauchySurfaceOn_star (hH : ∀ i, HeightIncr (polarFn (F.D i).Tc) (F.D i).ρ) {R : Opens M} (hR : (R : Set M) = (singType M 0)ᶜ) :
    C.IsCauchySurfaceOn R F.star := by
  have hA := singularFlatAxioms hM
  haveI := hM.t2; haveI := hM.secondCountable
  obtain ⟨hac, hJp, hJm, hcov, hint⟩ := cauchy_facts hM hG hS
  have hRm : ∀ y, y ∈ R ↔ y ∉ singType M 0 := fun y => Set.ext_iff.1 hR y
  intro I c hc
  have hreg : ∀ s ∈ I, c s ∉ singType M 0 := fun s hs => (hRm _).1 (hc.1.mem hs)
  have hcM : ∀ a ∈ I, ∀ b ∈ I, C.CausalCurveOn ⊤ c a b := fun a ha b hb => Causal.CurveOn.mono_opens C.isRelFamily_le (hc.1.curve a ha b hb) le_top
  have hcI : ∀ a ∈ I, ∀ b ∈ I, ∀ s ∈ Icc a b, c s ∉ singType M 0 := fun a ha b hb s hs => hreg s (hc.1.ordConnected.out ha hb hs)
  have hple : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → C.le ⊤ (c a) (c b) := fun a ha b hb h => (hcM a ha b hb).le_of_le le_rfl h le_rfl
  -- at most one point
  have huniq : ∀ a ∈ I, ∀ b ∈ I, a ≤ b → c a ∈ F.star → c b ∈ F.star → c a = c b := fun a ha b hb hab h1 h2 => by
    by_contra hne
    exact notMem_low_of_star hM hG hS h1 (low_of_curve hM hG hS hH hab (hcM a ha b hb) (hcI a ha b hb) (Or.inr h2) hne)
  suffices hex : ∃ s ∈ I, c s ∈ F.star by
    obtain ⟨s, hs, h1⟩ := hex
    refine ⟨c s, ⟨⟨s, hs, rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    rcases le_total s t with h | h
    · exact (huniq s hs t ht h h1 h2).symm
    · exact huniq t ht s hs h h2 h1
  by_contra hno
  push Not at hno
  -- trim the curve, and extend it in `M`
  obtain ⟨I₀, hI₀I, r, hne, ho, htf, hrm, hrmono, hrid, hrc, -⟩ :=
    Causal.exists_tailFree_retraction hc.1.nonempty hc.1.ordConnected
      (fun a ha b hb => Causal.CurveOn.continuousOn C.isRelFamily_le (hc.1.curve a ha b hb))
  have hc₀ : C.Inextensible R I₀ c := hc.of_retraction hI₀I hne ho hrm hrmono hrid hrc
  have hanti : ∀ ⦃x y : M⦄, C.le ⊤ x y → C.le ⊤ y x → x = y := fun _ _ h1 h2 => hG.1 h1 h2
  obtain ⟨J, γ, ψ, hγ, -, hψ, -, hψm, hψo, heq⟩ :=
    Causal.Causality.exists_subArc_of_tailFree (hc₀.1.mono_opens (le_top : R ≤ ⊤)) htf
  have hclp := fun x => hG.isClosed_Jplus_singleton hA.tarentin x
  have hclm := fun x => hG.isClosed_Jminus_singleton hA.tarentin x
  -- no limit on a BTZ line to the future
  have hfut : ∀ s ∈ J, (∀ t ∈ I₀, ψ t < s) → γ s ∈ c '' I₀ := fun s hs hlt => by
    rcases hc₀.mem_image_or_tendsto_of_above le_top hanti htf hγ.1 hψ hψm hψo heq hs hlt with h | ⟨q, -, hqR, hlim⟩
    · exact h
    exfalso
    obtain ⟨t₀, ht₀⟩ := hne
    have hq : C.le ⊤ (c t₀) q := by
      have h1 : q ∈ closure (C.Jplus ⊤ {c t₀}) := mem_closure_iff_nhds.2 fun O hO => by
        obtain ⟨t₁, ht₁, h2⟩ := hlim O hO
        have h3 : max t₀ t₁ ∈ I₀ := by rcases max_choice t₀ t₁ with h | h <;> rw [h] <;> assumption
        exact ⟨c (max t₀ t₁), h2 _ h3 (le_max_right _ _), c t₀, rfl, hple _ (hI₀I ht₀) _ (hI₀I h3) (le_max_left _ _)⟩
      rw [(hclp _).closure_eq] at h1
      obtain ⟨_, rfl, h2⟩ := h1; exact h2
    exact hreg t₀ (hI₀I ht₀) (hA.mem_sing_zero_of_le (not_not.1 fun h => hqR ((hRm q).2 h)) hq)
  -- a point of the curve on `Σ`, or below the cusp and above `Σ`
  have hstart : ∃ t₁ ∈ I₀, c t₁ ∈ F.low C ∧ c t₁ ∈ C.Jplus ⊤ S := by
    have hSlow : ∀ t ∈ I₀, c t ∈ S → c t ∈ F.low C ∧ c t ∈ C.Jplus ⊤ S := fun t ht h => by
      refine ⟨?_, ⟨_, h, C.le_refl trivial⟩⟩
      rcases mem_low_or hM hG hS (F := F) (c t) (hreg t (hI₀I ht)) with h1 | h1 | h1
      · exact h1
      · exact absurd h1 (hno t (hI₀I ht))
      · exfalso
        rcases h1 with h1 | h1
        · exact h1.1 ⟨_, h, C.le_refl trivial⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
          have h2 := ((F.D i).mem_iff ((F.D i).inn_subset hi.1)).1 h
          exact absurd hi.2.2 (not_lt.2 (h2.le.trans ((F.D i).T_le_Tc _)))
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hS J γ hγ
    by_cases hsI : s ∈ ψ '' I₀
    · obtain ⟨t, ht, rfl⟩ := hsI
      rw [heq t ht] at hsS
      exact ⟨t, ht, hSlow t ht hsS⟩
    rcases Causal.forall_lt_or_forall_gt_of_notMem hψo hsI with h | h
    · obtain ⟨t, ht, h1⟩ := hfut s hs fun t ht => h _ ⟨t, ht, rfl⟩
      exact ⟨t, ht, hSlow t ht (by rw [h1]; exact hsS)⟩
    rcases hc₀.mem_image_or_tendsto_of_below le_top hanti htf hγ.1 hψ hψm hψo heq hs (fun t ht => h _ ⟨t, ht, rfl⟩) with ⟨t, ht, h1⟩ | ⟨q, -, hqR, hlim⟩
    · exact ⟨t, ht, hSlow t ht (by rw [h1]; exact hsS)⟩
    -- the curve starts at a BTZ point `q ≥ γ s`
    have hq0 : q ∈ singType M 0 := not_not.1 fun h => hqR ((hRm q).2 h)
    have hsc : ∀ t ∈ I₀, C.le ⊤ (γ s) (c t) := fun t ht => by
      rw [← heq t ht]; exact hγ.1.le_of_le hs (hψm ht) (h _ ⟨t, ht, rfl⟩).le
    have hsq : C.le ⊤ (γ s) q := by
      have h1 : q ∈ closure (C.Jplus ⊤ {γ s}) := mem_closure_iff_nhds.2 fun O hO => by
        obtain ⟨t₁, ht₁, h2⟩ := hlim O hO
        exact ⟨c t₁, h2 _ ht₁ le_rfl, γ s, rfl, hsc t₁ ht₁⟩
      rw [(hclp _).closure_eq] at h1
      obtain ⟨_, rfl, h2⟩ := h1; exact h2
    have hs0 : γ s ∈ singType M 0 := hA.mem_sing_zero_of_le hq0 hsq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (F.covers ⟨hsS, hs0⟩)
    set D := F.D i with hD
    have hq1 : q ∈ D.inn ∧ (D.e q).2 = 0 := by
      have e0 : (D.e (γ s)).2 = 0 := (D.mem_sing0_iff hi).1 hs0
      have e1 : (D.e (γ s)).1 = D.T 0 := by rw [← e0]; exact (D.mem_iff hi).1 hsS
      have e2 : D.v < D.T 0 := by simpa using D.above 0 (by simpa using D.R_pos.le)
      obtain ⟨W, f, hW, hf, hfo, hfe⟩ := exists_param D.isEChart
      have hsW : EGeZeroSpears.spear D.v D.R ⊆ W := by
        rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear D.v D.R) => D.subset hx
      have hvm := EGeZeroSpears.vertex_mem_spear D.R_pos.le (le_refl D.v)
      have hray := EGeZeroSpears.openRay_subset hM hG.1 hf hfo D.R_pos hsW
      have hvv : f ⟨EGeZeroSpears.vertex D.v, hsW hvm⟩ = D.e.symm (D.v, 0) := by rw [hfe, EGeZeroSpears.co_vertex]
      have hvb : D.e.symm (D.v, 0) ∈ D.body := ⟨_, E0Spear.axis_mem_spear D.R_pos.le le_rfl, rfl⟩
      have hvt := D.subset (E0Spear.axis_mem_spear D.R_pos.le (le_refl D.v))
      have hγe : D.e.symm (D.T 0, 0) = γ s := by
        rw [← D.e.left_inv (D.mem_body.1 hi).1]; congr 1; exact Prod.ext e1.symm e0.symm
      have hvs : C.le ⊤ (D.e.symm (D.v, 0)) (γ s) := by
        rw [← hγe]; exact D.le_vertical hM e2.le (E0Spear.axis_mem_spear D.R_pos.le le_rfl)
      have hv0 : D.e.symm (D.v, 0) ∈ singType M 0 := (D.mem_sing0_iff hvb).2 (by rw [D.e.right_inv hvt])
      have hvq := C.le_trans hvs hsq
      have hqv : q ≠ D.e.symm (D.v, 0) := fun h => by
        have h1 : γ s = D.e.symm (D.v, 0) := hG.1 (h ▸ hsq) hvs
        have h2 := congrArg (fun y => (D.e y).1) h1
        simp only [D.e.right_inv hvt] at h2
        rw [e1] at h2; exact e2.ne' h2
      have hcomp : q ∈ connectedComponentIn (Sing 𝐆 𝐗 M) (D.e.symm (D.v, 0)) := by
        rw [connectedComponentIn_sing hM.isEManifold hv0]
        have h1 := hA.Jminus_subset_component hq0 hvq
        rw [← connectedComponentIn_eq h1]; exact mem_connectedComponentIn hq0
      have h1 := hray (by rw [hvv]; exact ⟨hcomp, hvq, hqv⟩)
      rw [EGeZeroSpears.interior_img hfo, EGeZeroSpears.interior_spear D.R_pos] at h1
      obtain ⟨w, hw, rfl⟩ := h1
      have hw' : E0.rad (EGeZeroSpears.co w) < 2 * ((EGeZeroSpears.co w).1 - D.v) ∧ E0.rad (EGeZeroSpears.co w) < D.R := hw
      have hwt : EGeZeroSpears.co w ∈ D.e.target := by have := w.2; rw [← SetLike.mem_coe, hW] at this; exact this
      have h3 : D.e (f w) = EGeZeroSpears.co w := by rw [hfe, D.e.right_inv hwt]
      have h4 : f w ∈ D.inn := by
        refine ⟨by rw [hfe]; exact D.e.map_target hwt, ?_, ?_⟩ <;> rw [h3]
        · simp only [fcoord]; linarith [hw'.1]
        · exact hw'.2
      exact ⟨h4, (D.mem_sing0_iff (D.inn_subset h4)).1 hq0⟩
    -- near `q` the cusp is above
    have hev : ∀ᶠ y in 𝓝 q, y ∉ singType M 0 → y ∈ F.low C := by
      have he := D.e.continuousAt hq1.1.1
      have hR0 : ‖(0 : ℂ)‖ < D.R := by simpa using D.R_pos
      have h1 : Tendsto (fun y => (D.e y).2) (𝓝 q) (𝓝 0) := by have := he.snd; rwa [ContinuousAt, hq1.2] at this
      have h2 : ∀ᶠ y in 𝓝 q, D.T 0 - 1 < D.T (D.e y).2 := (h1.eventually ((D.continuousAt_T hR0).eventually (lt_mem_nhds (by linarith))))
      have h3 : ∀ᶠ y in 𝓝 q, (D.e y).1 < (D.e q).1 + 1 := he.fst.eventually (gt_mem_nhds (by linarith))
      have h4 : ∀ᶠ y in 𝓝 q, (D.e y).2 ≠ 0 → (D.e q).1 + 1 - (D.T 0 - 1) < cuspG D.ρ ‖(D.e y).2‖ := by
        have h5 := (tendsto_cuspG D.ρ_pos).eventually_gt_atTop ((D.e q).1 + 1 - (D.T 0 - 1))
        rw [eventually_nhdsWithin_iff] at h5
        have h6 : Tendsto (fun y => ‖(D.e y).2‖) (𝓝 q) (𝓝 0) := by simpa using h1.norm
        filter_upwards [h6.eventually h5] with y hy hy0 using hy (norm_pos_iff.2 hy0)
      filter_upwards [D.isOpen_inn.mem_nhds hq1.1, h2, h3, h4] with y e1 e2 e3 e4 hy
      have e5 : (D.e y).2 ≠ 0 := fun h => hy ((D.mem_sing0_iff (D.inn_subset e1)).2 h)
      refine (mem_low_iff_of_inn hM hG hS e1 e5).2 ?_
      have e6 := e4 e5
      show (D.e y).1 < D.T (D.e y).2 + cuspG D.ρ ‖(D.e y).2‖
      linarith
    obtain ⟨t₁, ht₁, h1⟩ := hlim _ hev
    exact ⟨t₁, ht₁, h1 t₁ ht₁ le_rfl (hreg t₁ (hI₀I ht₁)), _, hsS, hsc t₁ ht₁⟩
  obtain ⟨t₁, ht₁, hlow₁, hJ₁⟩ := hstart
  -- the curve does not meet `Σ*`, so it stays below
  have hall : ∀ t ∈ I₀, c t ∈ F.low C := by
    intro t ht
    have hcon : ContinuousOn c (uIcc t₁ t) := by
      rw [uIcc]; exact hc₀.1.continuousOn_Icc (by rcases min_choice t₁ t with h | h <;> rw [h] <;> assumption)
        (by rcases max_choice t₁ t with h | h <;> rw [h] <;> assumption)
    have hsub : c '' uIcc t₁ t ⊆ F.low C ∪ F.up C := by
      rintro _ ⟨s, hs, rfl⟩
      have hsI : s ∈ I₀ := ho.uIcc_subset ht₁ ht hs
      rcases mem_low_or hM hG hS (F := F) (c s) (hreg s (hI₀I hsI)) with h1 | h1 | h1
      · exact Or.inl h1
      · exact absurd h1 (hno s (hI₀I hsI))
      · exact Or.inr h1
    have h2 := (isPreconnected_uIcc.image c hcon).subset_left_of_subset_union (F.isOpen_low hM hG hS) (F.isOpen_up hM hG hS)
      (disjoint_left.2 fun y h1 h2 => notMem_low_of_up hM hG hS h2 h1) hsub ⟨c t₁, ⟨t₁, left_mem_uIcc, rfl⟩, hlow₁⟩
    exact h2 ⟨t, right_mem_uIcc, rfl⟩
  -- so it stays in a compact part of one spear
  obtain ⟨i, hi⟩ := exists_between hM hG hS hJ₁ (Or.inl hlow₁)
  obtain ⟨Q, hQc, hQ⟩ := (F.D i).exists_isCompact_mid (norm_pos_iff.2 hi.2.1)
  have hstay : ∀ t ∈ I₀, t₁ ≤ t → c t ∈ Q := fun t ht h => by
    have hsub : ∀ s ∈ Icc t₁ t, s ∈ I₀ := fun s hs => ho.out ht₁ ht hs
    have h1 := mem_mid_up hM hG hS h (hcM t₁ (hI₀I ht₁) t (hI₀I ht)) (fun s hs => hreg s (hI₀I (hsub s hs)))
      (fun s hs => by
        obtain ⟨z, hz, h2⟩ := hJ₁
        exact ⟨z, hz, C.le_trans h2 (hple _ (hI₀I ht₁) _ (hI₀I (hsub s hs)) hs.1)⟩) (fun s hs => hall s (hsub s hs)) hi
    refine hQ _ (h1 t (right_mem_Icc.2 h)) (rad_le_of_le (le_of_curve hM (F.D i).isEChart h (hcM t₁ (hI₀I ht₁) t (hI₀I ht)) fun s hs => (h1 s hs).1.1))
  obtain ⟨⟨s₁, hs₁, hleave⟩, -⟩ := hγ.forall_notMem_of_isCompact hA.causallyArcConnected hG.1 (hG.stronglyCausal hA.tarentin)
    hclp hclm hA.Jminus_ne_singleton hA.Jplus_ne_singleton hQc
  rcases le_or_gt s₁ (ψ t₁) with h | h
  · exact hleave _ (hψm ht₁) h (by rw [heq t₁ ht₁]; exact hstay t₁ ht₁ le_rfl)
  by_cases hsI : s₁ ∈ ψ '' I₀
  · obtain ⟨t, ht, rfl⟩ := hsI
    exact hleave _ hs₁ le_rfl (by rw [heq t ht]; exact hstay t ht ((hψ.lt_iff_lt ht₁ ht).1 h).le)
  rcases Causal.forall_lt_or_forall_gt_of_notMem hψo hsI with h1 | h1
  · obtain ⟨t, ht, h2⟩ := hfut s₁ hs₁ fun t ht => h1 _ ⟨t, ht, rfl⟩
    have hm : max t t₁ ∈ I₀ := by rcases max_choice t t₁ with h | h <;> rw [h] <;> assumption
    have h3 := hple _ (hI₀I ht) _ (hI₀I hm) (le_max_left t t₁)
    have h4 : C.le ⊤ (c (max t t₁)) (γ s₁) := by
      rw [← heq _ hm]; exact hγ.1.le_of_le (hψm hm) hs₁ (h1 _ ⟨_, hm, rfl⟩).le
    rw [h2] at h3
    exact hleave s₁ hs₁ le_rfl (by rw [hG.1 h3 h4]; exact hstay _ hm (le_max_right _ _))
  · exact absurd (h1 _ ⟨t₁, ht₁, rfl⟩) (not_lt.2 h.le)

end SpearFamily

end Cauchy

/-! ## 8. `Σ*` is smooth and space-like -/

section Smooth

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {n : ℕ∞}

open E0 E0Surgery BTZCuspCap

/-- **A space-like surface of class `C^n`** of an `𝔼_{≥0}`-manifold: one near each of its regular points. Nothing is asked at a
singular point: the metric is not defined there, but « smooth » would have a sense (l.395). `n = ∞` is « smooth ». -/
def IsSpacelikeSurface (n : ℕ∞) (S : Set M) : Prop := ∀ x ∈ S, x ∈ Reg 𝐆 𝐗 M → IsSpacelikeAt n S x

theorem ne_zero_of_one_le (hn : 1 ≤ n) : ((n : ℕ∞) : WithTop ℕ∞) ≠ 0 := by
  have : n ≠ 0 := fun h => by simp [h] at hn
  exact_mod_cast this

/-- The notion passes through an open embedding that is a morphism: it is that of an open part of `M`. -/
theorem IsSpacelikeAt.comap {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (hn : 1 ≤ n) {f : N → M} (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) {y : N} (h : IsSpacelikeAt n S (f y)) : IsSpacelikeAt n (f ⁻¹' S) y := by
  obtain ⟨c₁, hc₁, h1, F, hF, hF', hS⟩ := h
  have hy : y ∈ Reg 𝐆 𝐗 N := (EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding ho hf y).1 (mem_support.2 ⟨c₁, hc₁, h1⟩)
  obtain ⟨c, hc, c', hc', h2, h3, g, hg⟩ := exists_charts hf ho hy
  obtain ⟨g', hg'⟩ := EGeZeroSpears.eventually_chart_eq hc' hc₁ h3 h1
  have hev : ∀ᶠ z in 𝓝 y, c₁ (f z) = (g' * g) • c z := by
    filter_upwards [hg, ho.continuous.continuousAt.eventually hg'] with z e1 e2
    rw [e2, e1, mul_smul]
  set k := g' * g
  have hk := diffeoAt_smul k (c y)
  have hp : k • c y = c₁ (f y) := hev.self_of_nhds.symm
  rw [← hp] at hF hF'
  have hF1 : HasFDerivAt (fun p => F (k • p)) _ (c y) := ((hF.differentiableAt (ne_zero_of_one_le hn)).hasFDerivAt).comp (c y)
    (hk.1.differentiableAt (by simp)).hasFDerivAt
  refine ⟨c, hc, h2, fun p => F (k • p), hF.comp (c y) (hk.1.of_le (by simp)), fun w hw hw0 => ?_, ?_⟩
  · rw [hF1.fderiv] at hw0
    rw [← minkQ_fderiv_smul k (c y) w]
    refine hF' _ (fun h => hw ?_) hw0
    obtain ⟨-, L, hL⟩ := hk
    rw [hL.fderiv] at h
    exact L.injective (h.trans (map_zero _).symm)
  · filter_upwards [hev, ho.continuous.continuousAt.eventually hS] with z e1 e2
    rw [mem_preimage, e2, e1]

theorem IsSpacelikeSurface.comap {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (hn : 1 ≤ n) {f : N → M} (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) (h : IsSpacelikeSurface n S) : IsSpacelikeSurface n (f ⁻¹' S) := fun y hy hr =>
  (h (f y) hy ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding ho hf y).2 hr)).comap hn hf ho

namespace GraphSpear

variable (D : GraphSpear S)

theorem graph_mem_spear {z : ℂ} (hz : ‖z‖ ≤ D.R) : ((D.T z, z) : E0) ∈ E0Spear.spear D.v D.R := ⟨(D.lt_fcoord (x := (D.T z, z)) hz le_rfl).le, hz⟩

theorem Tc_mem_spear {z : ℂ} (hz : ‖z‖ ≤ D.R) : ((D.Tc z, z) : E0) ∈ E0Spear.spear D.v D.R :=
  ⟨(D.lt_fcoord (x := (D.Tc z, z)) hz (D.T_le_Tc z)).le, hz⟩

variable (hn : 1 ≤ n) (hS : IsSpacelikeSurface n S)
include hn hS

/-- `T` is smooth off the centre, with space-like tangent planes. -/
theorem contDiffAt_T {z : ℂ} (hz : ‖z‖ < D.R) (h0 : z ≠ 0) :
    ContDiffAt ℝ n D.T z ∧ ∀ b : ℂ, b ≠ 0 → 0 < ds2 none (D.T z, z) (fderiv ℝ D.T z b, b) := by
  have h1 := D.graph_mem_spear hz.le
  have h2 : D.e.symm (D.T z, z) ∈ S := (D.graph _ h1).2 rfl
  have h3 : D.e.symm (D.T z, z) ∈ Reg 𝐆 𝐗 M := by
    rw [D.mem_reg_iff ⟨_, h1, rfl⟩, D.e.right_inv (D.subset h1)]; exact h0
  refine contDiffAt_of_graph hn D.isEChart h0 (D.continuousAt_T hz) (D.subset h1) (ds2_none_vertical (p := (D.T z, z)) h0).le (hS _ h2 h3) ?_
  filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
  exact (D.graph _ (D.graph_mem_spear (le_of_lt hw))).2 rfl

theorem differentiableAt_T {z : ℂ} (hz : ‖z‖ < D.R) (h0 : z ≠ 0) : DifferentiableAt ℝ D.T z :=
  (D.contDiffAt_T hn hS hz h0).1.differentiableAt (ne_zero_of_one_le hn)

/-- The same for the cusp. -/
theorem contDiffAt_Tc {z : ℂ} (hz : ‖z‖ < D.R) (h0 : z ≠ 0) :
    ContDiffAt ℝ n D.Tc z ∧ ∀ (τ : ℝ) (b : ℂ), b ≠ 0 → 0 < ds2 none (τ, z) (fderiv ℝ D.Tc z b, b) := by
  obtain ⟨h1, h2⟩ := D.contDiffAt_T hn hS hz h0
  exact ⟨contDiffAt_cuspC h0 h1, fun τ b hb => (h2 b hb).trans_le
    (ds2_cuspC D.ρ_pos h0 (D.differentiableAt_T hn hS hz h0) (D.T z) τ b).1⟩

/-- The height above the cusp increases strictly along `≼`. -/
theorem heightIncr_Tc : HeightIncr (polarFn D.Tc) D.ρ := by
  have h1 : HeightIncr (polarFn D.T) D.ρ := heightIncr_of_ds2
    (fun z h0 hz => D.differentiableAt_T hn hS (hz.trans_lt D.ρ_lt) h0) fun z h0 hz => (D.contDiffAt_T hn hS (hz.trans_lt D.ρ_lt) h0).2
  have h2 := heightIncr_cuspFun D.ρ_pos h1
  have h3 : height (polarFn D.Tc) = height (cuspFun D.ρ (polarFn D.T)) := height_congr fun p hp => polarFn_cuspC hp
  intro x y h4 h5 h6 h7
  rw [h3]; exact h2 x y h4 h5 h6 h7

end GraphSpear

namespace SpearFamily

variable (F : SpearFamily.{u, w} S)

variable {F} in
theorem inn_of_star_tube {i : F.ι} {y : M} (h : y ∈ F.star) (h' : y ∈ (F.D i).tube) : y ∈ (F.D i).inn := by
  rcases h with h | h
  · exact absurd (mem_iUnion.2 ⟨i, h'⟩) h.2
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    obtain rfl := F.eq_of_mem ((F.D j).inn_subset hj.1) ((F.D i).tube_subset h')
    exact hj.1

variable {F} in
theorem inn_or_not_tube {y : M} (h : y ∈ F.star) : (∃ i, y ∈ (F.D i).inn) ∨ y ∉ ⋃ i, (F.D i).tube := by
  by_cases h1 : y ∈ ⋃ i, (F.D i).tube
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    exact Or.inl ⟨i, inn_of_star_tube h hi⟩
  · exact Or.inr h1

/-- Near a point off the spears of radii `ρ_i`, `Σ*` is `Σ`; in particular near a singular point of `Σ*`. -/
theorem eventually_star_iff (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {x : M} (hx : x ∉ ⋃ i, (F.D i).tube) :
    ∀ᶠ y in 𝓝 x, y ∈ F.star ↔ y ∈ S := by
  filter_upwards [(F.isClosed_tubes hM hG).isOpen_compl.mem_nhds hx] with y hy using mem_star_iff_of_not_tube hy

/-- The singular points of `Σ*` are singular points of `Σ`, off the spears. -/
theorem notMem_tube_of_sing {x : M} (hx : x ∈ F.star) (h : x ∈ Sing 𝐆 𝐗 M) : x ∉ ⋃ i, (F.D i).tube := fun h1 => by
  obtain ⟨i, hi⟩ := mem_iUnion.1 h1
  have h2 := inn_of_star_tube hx hi
  exact ((mem_star_iff_of_inn h2).1 hx).1 (((F.D i).mem_sing_iff ((F.D i).inn_subset h2)).1 h)

/-- **Near a singular point of `Σ*` the surface is `Σ`**: whatever is asked of `Σ` at its massive points holds for `Σ*`. -/
theorem eventually_star_iff_of_sing (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) {x : M} (hx : x ∈ F.star) (h : x ∈ Sing 𝐆 𝐗 M) :
    ∀ᶠ y in 𝓝 x, y ∈ F.star ↔ y ∈ S := F.eventually_star_iff hM hG (F.notMem_tube_of_sing hx h)

/-- **`Σ*` is a space-like surface, as smooth as `Σ`**, with no condition on the rims. -/
theorem isSpacelikeSurface_star (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hn : 1 ≤ n) (hS : IsSpacelikeSurface n S) :
    IsSpacelikeSurface n F.star := by
  intro x hx hr
  rcases inn_or_not_tube hx with ⟨i, hi⟩ | h
  · obtain ⟨h0, h1⟩ := (mem_star_iff_of_inn hi).1 hx
    obtain ⟨h2, h3⟩ := (F.D i).contDiffAt_Tc hn hS hi.2.2 h0
    refine isSpacelikeAt_of_graph hn (F.D i).isEChart hi.1 hr h0 h2 (fun b hb => h3 ((F.D i).e x).1 b hb) ?_
    filter_upwards [(F.D i).isOpen_inn.mem_nhds hi, ((F.D i).e.continuousAt hi.1).snd.eventually_ne h0] with y e1 e2
    rw [mem_star_iff_of_inn e1]; exact and_iff_right e2
  · have h1 := F.eventually_star_iff hM hG h
    exact (hS x (h1.self_of_nhds.1 hx) hr).congr h1

end SpearFamily

end Smooth

/-! ## 9. Lengths: the projection of the cusps on `Σ`, and the logarithm of the radius -/

section Length

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {n : ℕ∞}

open E0 E0Surgery BTZCuspCap

namespace SpearFamily

variable (F : SpearFamily.{u, w} S)

/-- **The vertical projection `Σ* → Σ`**: `(T + g, z) ↦ (T, z)` in the spears, the identity elsewhere. -/
noncomputable def proj (y : M) : M :=
  open Classical in if h : ∃ i, y ∈ (F.D i).inn then (F.D h.choose).e.symm ((F.D h.choose).T ((F.D h.choose).e y).2, ((F.D h.choose).e y).2) else y

/-- Its inverse. -/
noncomputable def lift (y : M) : M :=
  open Classical in if h : ∃ i, y ∈ (F.D i).inn then (F.D h.choose).e.symm ((F.D h.choose).Tc ((F.D h.choose).e y).2, ((F.D h.choose).e y).2) else y

variable {F}

theorem proj_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) : F.proj y = (F.D i).e.symm ((F.D i).T ((F.D i).e y).2, ((F.D i).e y).2) := by
  have h1 : ∃ i, y ∈ (F.D i).inn := ⟨i, h⟩
  have h2 : h1.choose = i := F.eq_of_mem ((F.D _).inn_subset h1.choose_spec) ((F.D i).inn_subset h)
  simp only [proj, dif_pos h1, h2]

theorem lift_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) : F.lift y = (F.D i).e.symm ((F.D i).Tc ((F.D i).e y).2, ((F.D i).e y).2) := by
  have h1 : ∃ i, y ∈ (F.D i).inn := ⟨i, h⟩
  have h2 : h1.choose = i := F.eq_of_mem ((F.D _).inn_subset h1.choose_spec) ((F.D i).inn_subset h)
  simp only [lift, dif_pos h1, h2]

theorem lt_rad_of_not_tube {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) (h' : y ∉ (F.D i).tube) : (F.D i).ρ < ‖((F.D i).e y).2‖ := by
  by_contra h4
  push Not at h4
  exact h' ((F.D i).mem_tube.2 ⟨h.1, h.2.1.le, h4⟩)

theorem proj_of_not_tube {y : M} (hy : y ∈ F.star) (h : y ∉ ⋃ i, (F.D i).tube) : F.proj y = y := by
  by_cases h1 : ∃ i, y ∈ (F.D i).inn
  · obtain ⟨i, hi⟩ := h1
    have h2 := lt_rad_of_not_tube hi fun h' => h (mem_iUnion.2 ⟨i, h'⟩)
    have h3 := ((mem_star_iff_of_inn hi).1 hy).2
    rw [(F.D i).Tc_of_ge h2.le] at h3
    rw [proj_of_inn hi, ← h3]; exact (F.D i).e.left_inv hi.1
  · simp only [proj, dif_neg h1]

theorem lift_of_not_tube {y : M} (hy : y ∈ S) (h : y ∉ ⋃ i, (F.D i).tube) : F.lift y = y := by
  by_cases h1 : ∃ i, y ∈ (F.D i).inn
  · obtain ⟨i, hi⟩ := h1
    have h2 := lt_rad_of_not_tube hi fun h' => h (mem_iUnion.2 ⟨i, h'⟩)
    have h3 := ((F.D i).mem_iff ((F.D i).inn_subset hi)).1 hy
    rw [lift_of_inn hi, (F.D i).Tc_of_ge h2.le, ← h3]; exact (F.D i).e.left_inv hi.1
  · simp only [lift, dif_neg h1]

/-- The projection of a point of a spear, in the coordinates. -/
theorem e_proj {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) : (F.D i).e (F.proj y) = ((F.D i).T ((F.D i).e y).2, ((F.D i).e y).2) ∧ F.proj y ∈ (F.D i).inn ∧ F.proj y ∈ S := by
  have hr : ‖((F.D i).e y).2‖ < (F.D i).R := h.2.2
  have h1 := (F.D i).graph_mem_spear hr.le
  have h2 := (F.D i).e.right_inv ((F.D i).subset h1)
  rw [proj_of_inn h]
  refine ⟨h2, (F.D i).mem_inn ((F.D i).e.map_target ((F.D i).subset h1)) ?_ ?_, ((F.D i).graph _ h1).2 rfl⟩ <;> rw [h2]
  exact h.2.2

theorem e_lift {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) (h0 : ((F.D i).e y).2 ≠ 0) :
    (F.D i).e (F.lift y) = ((F.D i).Tc ((F.D i).e y).2, ((F.D i).e y).2) ∧ F.lift y ∈ (F.D i).inn ∧ F.lift y ∈ F.star := by
  have hr : ‖((F.D i).e y).2‖ < (F.D i).R := h.2.2
  have h1 := (F.D i).Tc_mem_spear hr.le
  have h2 := (F.D i).e.right_inv ((F.D i).subset h1)
  rw [lift_of_inn h]
  have h3 : (F.D i).e.symm ((F.D i).Tc ((F.D i).e y).2, ((F.D i).e y).2) ∈ (F.D i).inn := by
    refine (F.D i).mem_inn ((F.D i).e.map_target ((F.D i).subset h1)) ?_ ?_ <;> rw [h2]
    · exact h.2.2
    · exact (F.D i).T_le_Tc _
  exact ⟨h2, h3, (mem_star_iff_of_inn h3).2 (by rw [h2]; exact ⟨h0, rfl⟩)⟩

theorem inn_or_not_tube' {y : M} (h : y ∈ S) : (∃ i, y ∈ (F.D i).inn) ∨ y ∉ ⋃ i, (F.D i).tube := by
  by_cases h1 : y ∈ ⋃ i, (F.D i).tube
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h1
    have h2 := (F.D i).mem_tube.1 hi
    exact Or.inl ⟨i, (F.D i).mem_inn h2.1 (h2.2.2.trans_lt (F.D i).ρ_lt) (((F.D i).mem_iff ((F.D i).tube_subset hi)).1 h).ge⟩
  · exact Or.inr h1

theorem proj_mem {y : M} (h : y ∈ F.star) : F.proj y ∈ S := by
  rcases inn_or_not_tube h with ⟨i, hi⟩ | h1
  · exact (e_proj hi).2.2
  · rw [proj_of_not_tube h h1]; exact (mem_star_iff_of_not_tube h1).1 h

theorem lift_mem {y : M} (h : y ∈ S) (h0 : y ∉ singType M 0) : F.lift y ∈ F.star := by
  rcases inn_or_not_tube' (F := F) h with ⟨i, hi⟩ | h1
  · exact (e_lift hi fun h2 => h0 (((F.D i).mem_sing0_iff ((F.D i).inn_subset hi)).2 h2)).2.2
  · rw [lift_of_not_tube h h1]; exact (mem_star_iff_of_not_tube h1).2 h

theorem lift_proj {y : M} (h : y ∈ F.star) : F.lift (F.proj y) = y := by
  rcases inn_or_not_tube h with ⟨i, hi⟩ | h1
  · obtain ⟨h2, h3, -⟩ := e_proj hi
    rw [lift_of_inn h3, h2, ← ((mem_star_iff_of_inn hi).1 h).2]; exact (F.D i).e.left_inv hi.1
  · rw [proj_of_not_tube h h1, lift_of_not_tube ((mem_star_iff_of_not_tube h1).1 h) h1]

theorem proj_lift {y : M} (h : y ∈ S) (h0 : y ∉ singType M 0) : F.proj (F.lift y) = y := by
  rcases inn_or_not_tube' (F := F) h with ⟨i, hi⟩ | h1
  · obtain ⟨h2, h3, -⟩ := e_lift hi fun h2 => h0 (((F.D i).mem_sing0_iff ((F.D i).inn_subset hi)).2 h2)
    rw [proj_of_inn h3, h2, ← ((F.D i).mem_iff ((F.D i).inn_subset hi)).1 h]; exact (F.D i).e.left_inv hi.1
  · rw [lift_of_not_tube h h1, proj_of_not_tube ((mem_star_iff_of_not_tube h1).2 h) h1]

theorem continuousAt_proj_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) : ContinuousAt F.proj y := by
  have hr : ‖((F.D i).e y).2‖ < (F.D i).R := h.2.2
  have h1 : ContinuousAt (fun x => (F.D i).e.symm ((F.D i).T ((F.D i).e x).2, ((F.D i).e x).2)) y := by
    refine ContinuousAt.comp (g := (F.D i).e.symm) (f := fun x => ((F.D i).T ((F.D i).e x).2, ((F.D i).e x).2))
      ((F.D i).e.continuousAt_symm ((F.D i).subset ((F.D i).graph_mem_spear hr.le))) ?_
    have h2 := ((F.D i).e.continuousAt h.1).snd
    exact (ContinuousAt.comp (g := (F.D i).T) (f := fun x => ((F.D i).e x).2) ((F.D i).continuousAt_T hr) h2).prodMk h2
  refine h1.congr ?_
  filter_upwards [(F.D i).isOpen_inn.mem_nhds h] with x hx using (proj_of_inn hx).symm

theorem continuousAt_lift_of_inn {i : F.ι} {y : M} (h : y ∈ (F.D i).inn) (h0 : ((F.D i).e y).2 ≠ 0) : ContinuousAt F.lift y := by
  have hr : ‖((F.D i).e y).2‖ < (F.D i).R := h.2.2
  have h1 : ContinuousAt (fun x => (F.D i).e.symm ((F.D i).Tc ((F.D i).e x).2, ((F.D i).e x).2)) y := by
    refine ContinuousAt.comp (g := (F.D i).e.symm) (f := fun x => ((F.D i).Tc ((F.D i).e x).2, ((F.D i).e x).2))
      ((F.D i).e.continuousAt_symm ((F.D i).subset ((F.D i).Tc_mem_spear hr.le))) ?_
    exact ((F.D i).continuousAt_Tc_e h h0).prodMk ((F.D i).e.continuousAt h.1).snd
  refine h1.congr ?_
  filter_upwards [(F.D i).isOpen_inn.mem_nhds h] with x hx using (lift_of_inn hx).symm

omit F in
/-- The family is countable. -/
theorem countable (F : SpearFamily.{u, w} S) (hM : IsSpacetime C) : Countable F.ι := by
  haveI := hM.secondCountable
  haveI := (singularFlatAxioms hM).locallyCompact
  exact countable_univ_iff.1 (F.locallyFinite.countable_univ fun i => ⟨_, _, E0Spear.axis_mem_spear (F.D i).R_pos.le le_rfl, rfl⟩)

section Global

variable (hM : IsSpacetime C) (hG : C.GloballyHyperbolic)
include hM hG

theorem continuousOn_proj : ContinuousOn F.proj F.star := by
  intro y hy
  rcases inn_or_not_tube hy with ⟨i, hi⟩ | h
  · exact (continuousAt_proj_of_inn hi).continuousWithinAt
  · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (proj_of_not_tube hy h)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((F.isClosed_tubes hM hG).isOpen_compl.mem_nhds h)] with x h1 h2 using proj_of_not_tube h1 h2

theorem continuousOn_lift : ContinuousOn F.lift (S \ singType M 0) := by
  rintro y ⟨hy, h0⟩
  rcases inn_or_not_tube' (F := F) hy with ⟨i, hi⟩ | h
  · exact (continuousAt_lift_of_inn hi fun h2 => h0 (((F.D i).mem_sing0_iff ((F.D i).inn_subset hi)).2 h2)).continuousWithinAt
  · refine continuousWithinAt_id.congr_of_eventuallyEq ?_ (lift_of_not_tube hy h)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((F.isClosed_tubes hM hG).isOpen_compl.mem_nhds h)] with x h1 h2 using lift_of_not_tube h1.1 h2

variable (hn : 1 ≤ n) (hS : IsSpacelikeSurface n S) {γ : ℝ → M} (hγ : Continuous γ) (hγS : ∀ t, γ t ∈ F.star)
include hn hS hγ hγS

omit hM hG in
/-- A curve of `Σ*` and its projection, in the coordinates of a spear. -/
theorem curve_in_spear {i : F.ι} {t : ℝ} (h : γ t ∈ (F.D i).inn) :
    γ t ∈ Reg 𝐆 𝐗 M ∧ F.proj (γ t) ∈ Reg 𝐆 𝐗 M ∧ ((F.D i).e (γ t)).2 ≠ 0 ∧ ‖((F.D i).e (γ t)).2‖ < (F.D i).R ∧
    (∀ᶠ s in 𝓝 t, (F.D i).e (F.proj (γ s)) = ((F.D i).T ((F.D i).e (γ s)).2, ((F.D i).e (γ s)).2)) ∧
    ∀ v : ℝ × ℂ, HasDerivAt (fun s => (F.D i).e (γ s)) v t → v.1 = fderiv ℝ (F.D i).Tc ((F.D i).e (γ t)).2 v.2 ∧
      HasDerivAt (fun s => (F.D i).e (F.proj (γ s))) (fderiv ℝ (F.D i).T ((F.D i).e (γ t)).2 v.2, v.2) t := by
  have h0 := ((mem_star_iff_of_inn h).1 (hγS t)).1
  have hr : ‖((F.D i).e (γ t)).2‖ < (F.D i).R := h.2.2
  have hinn : ∀ᶠ s in 𝓝 t, γ s ∈ (F.D i).inn := hγ.continuousAt.eventually ((F.D i).isOpen_inn.mem_nhds h)
  have h1 : ∀ᶠ s in 𝓝 t, (F.D i).e (F.proj (γ s)) = ((F.D i).T ((F.D i).e (γ s)).2, ((F.D i).e (γ s)).2) :=
    hinn.mono fun s hs => (e_proj hs).1
  refine ⟨((F.D i).mem_reg_iff ((F.D i).inn_subset h)).2 h0, ((F.D i).mem_reg_iff ((F.D i).inn_subset (e_proj h).2.1)).2 (by rw [(e_proj h).1]; exact h0),
    h0, hr, h1, fun v hv => ?_⟩
  have h2 : HasDerivAt (fun s => ((F.D i).e (γ s)).2) v.2 t := hv.snd
  have h3 : HasDerivAt (fun s => ((F.D i).e (γ s)).1) v.1 t := hv.fst
  have h4 := ((F.D i).contDiffAt_Tc hn hS hr h0).1.differentiableAt (ne_zero_of_one_le hn)
  have h5 := h4.hasFDerivAt.comp_hasDerivAt t h2
  constructor
  · refine h3.unique (h5.congr_of_eventuallyEq ?_)
    filter_upwards [hinn] with s hs using ((mem_star_iff_of_inn hs).1 (hγS s)).2
  · exact (((F.D i).differentiableAt_T hn hS hr h0).hasFDerivAt.comp_hasDerivAt t h2).prodMk h2 |>.congr_of_eventuallyEq h1

/-- The projection of a curve of `Σ*` that is Lipschitz in charts is Lipschitz in charts. -/
theorem locLipAt_proj {t : ℝ} (hL : LocLipAt flatAt γ t) : LocLipAt flatAt (fun s => F.proj (γ s)) t := by
  have hc : Continuous fun s => F.proj (γ s) := (continuousOn_proj hM hG).comp_continuous hγ hγS
  rcases inn_or_not_tube (hγS t) with ⟨i, hi⟩ | h
  · obtain ⟨h1, h2, h0, hr, h3, -⟩ := curve_in_spear hn hS hγ hγS hi
    have h4 := (locLipAt_in_chart (F.D i).isEChart hγ.continuousAt hi.1 h0 h1).1 hL
    refine (locLipAt_in_chart (F.D i).isEChart hc.continuousAt (e_proj hi).2.1.1 (by rw [(e_proj hi).1]; exact h0) h2).2 ?_
    have h5 : ContDiffAt ℝ 1 (fun q : ℝ × ℂ => ((F.D i).T q.2, q.2)) ((F.D i).e (γ t)) :=
      ((((F.D i).contDiffAt_T hn hS hr h0).1.of_le (by exact_mod_cast hn)).comp ((F.D i).e (γ t)) contDiffAt_snd).prodMk contDiffAt_snd
    exact (h4.comp_contDiffAt h5).congr (h3.mono fun s hs => hs.symm)
  · obtain ⟨ε, hε, K, hK⟩ := hL
    have h1 : ∀ᶠ s in 𝓝 t, F.proj (γ s) = γ s := by
      filter_upwards [hγ.continuousAt.eventually ((F.isClosed_tubes hM hG).isOpen_compl.mem_nhds h)] with s hs using proj_of_not_tube (hγS s) hs
    have h2 : LipNear (fun s => flatAt (γ t) (γ s)) t := ⟨ε, hε, K, hK⟩
    have h3 : LipNear (fun s => flatAt (F.proj (γ t)) (F.proj (γ s))) t := h2.congr (by
      filter_upwards [h1] with s hs
      rw [hs, h1.self_of_nhds])
    exact h3

/-- **The projection does not increase the density**, almost everywhere. -/
theorem ae_density_proj_le (hL : ∀ t, LocLipAt flatAt γ t) :
    ∀ᵐ t, localDensity flatAt (fun s => F.proj (γ s)) t ≤ localDensity flatAt γ t := by
  haveI := F.countable hM
  have hc : Continuous fun s => F.proj (γ s) := (continuousOn_proj hM hG).comp_continuous hγ hγS
  filter_upwards [ae_all_iff.2 fun i => ae_differentiableAt fun s => (F.D i).e (γ s)] with t ht
  rcases inn_or_not_tube (hγS t) with ⟨i, hi⟩ | h
  · obtain ⟨h1, h2, h0, hr, h3, h4⟩ := curve_in_spear hn hS hγ hγS hi
    have h5 := (ht i ((locLipAt_in_chart (F.D i).isEChart hγ.continuousAt hi.1 h0 h1).1 (hL t))).hasDerivAt
    set v := deriv (fun s => (F.D i).e (γ s)) t
    obtain ⟨h6, h7⟩ := h4 v h5
    rw [localDensity_in_chart (F.D i).isEChart hγ.continuousAt hi.1 h0 h1 h5,
      localDensity_in_chart (F.D i).isEChart hc.continuousAt (e_proj hi).2.1.1 (by rw [(e_proj hi).1]; exact h0) h2 h7, (e_proj hi).1]
    refine ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt ?_)
    have h8 := (ds2_cuspC (F.D i).ρ_pos h0 ((F.D i).differentiableAt_T hn hS hr h0) ((F.D i).T ((F.D i).e (γ t)).2) ((F.D i).e (γ t)).1 v.2).1
    refine h8.trans (le_of_eq ?_)
    show ds2 none ((F.D i).e (γ t)) (fderiv ℝ (F.D i).Tc ((F.D i).e (γ t)).2 v.2, v.2) = _
    rw [← h6]
  · refine le_of_eq ?_
    rw [Causal.Flat.localDensity_congr flatAt (c' := γ)]
    filter_upwards [hγ.continuousAt.eventually ((F.isClosed_tubes hM hG).isOpen_compl.mem_nhds h)] with s hs using proj_of_not_tube (hγS s) hs

/-- **`log min(r, ℓ)`**, `r` the radius in the `i`-th spear, extended by `log ℓ`. -/
noncomputable def lg (F : SpearFamily.{u, w} S) (i : F.ι) (l : ℝ) (y : M) : ℝ :=
  open Classical in if y ∈ (F.D i).inn then Real.log (min ‖((F.D i).e y).2‖ l) else Real.log l

/-- **The axis is at infinite distance**: `log min(r, ℓ)`, `ℓ < ρ_i/2`, varies along a curve of `Σ*` by at most its length. -/
theorem lg_le_length (hL : ∀ t, LocLipAt flatAt γ t) (i : F.ι) {l : ℝ} (hl : 0 < l) (hlρ : l < (F.D i).ρ / 2) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal |lg F i l (γ b) - lg F i l (γ a)| ≤ localLength flatAt γ a b := by
  have hρ := (F.D i).ρ_pos
  -- near a time out of the spear the function is constant
  have hout : ∀ t, γ t ∉ (F.D i).inn → ∀ᶠ s in 𝓝 t, lg F i l (γ s) = Real.log l := fun t h => by
    have h1 : γ t ∉ (F.D i).tube := fun h' => h (inn_of_star_tube (hγS t) h')
    have h2 := (isClosed_image_spear hM hG (F.D i).isEChart hρ (F.D i).tube_sub).isOpen_compl.mem_nhds h1
    filter_upwards [hγ.continuousAt.eventually h2] with s hs
    by_cases h3 : γ s ∈ (F.D i).inn
    · have h4 := lt_rad_of_not_tube h3 hs
      simp only [lg, if_pos h3]
      rw [min_eq_right (by linarith)]
    · simp only [lg, if_neg h3]
  have hin : ∀ t, γ t ∈ (F.D i).inn → ∀ᶠ s in 𝓝 t, lg F i l (γ s) = Real.log (min ‖((F.D i).e (γ s)).2‖ l) := fun t h => by
    filter_upwards [hγ.continuousAt.eventually ((F.D i).isOpen_inn.mem_nhds h)] with s hs
    simp only [lg, if_pos (show γ s ∈ (F.D i).inn from hs)]
  have hlip : ∀ t, LipNear (fun s => lg F i l (γ s)) t := fun t => by
    by_cases h : γ t ∈ (F.D i).inn
    · obtain ⟨h1, h2, h0, hr, h3, -⟩ := curve_in_spear hn hS hγ hγS h
      have h4 := (locLipAt_in_chart (F.D i).isEChart hγ.continuousAt h.1 h0 h1).1 (hL t)
      have h5 : LipschitzWith 1 fun q : ℝ × ℂ => min ‖q.2‖ l :=
        ((lipschitzWith_one_norm.comp LipschitzWith.prod_snd).weaken (by simp)).min_const l
      have h6 : LipNear (fun s => min ‖((F.D i).e (γ s)).2‖ l) t := h4.comp univ_mem h5.lipschitzOnWith
      have h7 : 0 < min ‖((F.D i).e (γ t)).2‖ l := lt_min (norm_pos_iff.2 h0) hl
      exact (h6.comp_contDiffAt (g := Real.log) (Real.contDiffAt_log.2 h7.ne')).congr ((hin t h).mono fun s hs => hs.symm)
    · refine LipNear.congr (f := fun _ => Real.log l) ⟨1, one_pos, 0, (LipschitzWith.const _).lipschitzOnWith⟩ ((hout t h).mono fun s hs => hs.symm)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_Icc (f := fun s => lg F i l (γ s)) (a := a) (b := b) fun t _ => hlip t
  have key := le_localLength_of_lipschitzOnWith flatAt γ hab zero_le_one hK ?_
  · simpa only [one_mul] using key
  filter_upwards [ae_differentiableAt fun s => (F.D i).e (γ s), ae_differentiableAt fun s => lg F i l (γ s)] with t h1 h2 _
  rw [one_mul]
  by_cases h : γ t ∈ (F.D i).inn
  swap
  · rw [Filter.EventuallyEq.deriv_eq (f := fun _ => Real.log l) (hout t h)]; simp
  obtain ⟨g1, g2, h0, hr, h3, h4⟩ := curve_in_spear hn hS hγ hγS h
  have h5 := (h1 ((locLipAt_in_chart (F.D i).isEChart hγ.continuousAt h.1 h0 g1).1 (hL t))).hasDerivAt
  set v := deriv (fun s => (F.D i).e (γ s)) t
  obtain ⟨h6, -⟩ := h4 v h5
  set r : ℝ → ℝ := fun s => ‖((F.D i).e (γ s)).2‖ with hrdef
  have hr0 : 0 < r t := norm_pos_iff.2 h0
  have hrc : ContinuousAt r t := ((((F.D i).e.continuousAt h.1).comp hγ.continuousAt).snd).norm
  rcases lt_or_ge l (r t) with h7 | h7
  · have : (fun s => lg F i l (γ s)) =ᶠ[𝓝 t] fun _ => Real.log l := by
      filter_upwards [hin t h, hrc.eventually (lt_mem_nhds h7)] with s e1 e2
      rw [e1, min_eq_right (le_of_lt e2)]
    rw [this.deriv_eq]; simp
  obtain ⟨L, hN, hLb⟩ := hasFDerivAt_norm h0
  have hr' : HasDerivAt r (dr ((F.D i).e (γ t)).2 v.2) t := by
    have := hN.comp_hasDerivAt t h5.snd
    rw [← hLb]; exact this
  set r' := dr ((F.D i).e (γ t)).2 v.2
  have hd : ENNReal.ofReal |r' / r t| ≤ localDensity flatAt γ t := by
    rw [localDensity_in_chart (F.D i).isEChart hγ.continuousAt h.1 h0 g1 h5]
    refine ENNReal.ofReal_le_ofReal (Real.le_sqrt_of_sq_le ?_)
    rw [sq_abs]
    have h8 := (ds2_cuspC (F.D i).ρ_pos h0 ((F.D i).differentiableAt_T hn hS hr h0) ((F.D i).T ((F.D i).e (γ t)).2) ((F.D i).e (γ t)).1 v.2).2
      (h7.trans_lt hlρ)
    have h9 : 0 ≤ ds2 none ((F.D i).T ((F.D i).e (γ t)).2, ((F.D i).e (γ t)).2) (fderiv ℝ (F.D i).T ((F.D i).e (γ t)).2 v.2, v.2) := by
      by_cases hb : v.2 = 0
      · rw [hb, map_zero, ds2_none (p := ((F.D i).T ((F.D i).e (γ t)).2, ((F.D i).e (γ t)).2)) h0]; simp
      · exact (((F.D i).contDiffAt_T hn hS hr h0).2 _ hb).le
    have h10 : ds2 none ((F.D i).e (γ t)) v = ds2 none (((F.D i).e (γ t)).1, ((F.D i).e (γ t)).2) (fderiv ℝ (F.D i).Tc ((F.D i).e (γ t)).2 v.2, v.2) := by
      rw [← h6]
    rw [h10]
    exact le_trans (by linarith) h8
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hd
  have hlog := hr'.log hr0.ne'
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (h2 (hlip t)).hasDerivAt).abs
    (hasDerivAt_iff_tendsto_slope.1 hlog).abs ?_
  have hrp : ∀ᶠ s in 𝓝[≠] t, 0 < r s := nhdsWithin_le_nhds (hrc.eventually (lt_mem_nhds hr0))
  filter_upwards [nhdsWithin_le_nhds (hin t h), hrp] with s e1 hs0
  simp only [slope_def_field, abs_div]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  rw [e1, (hin t h).self_of_nhds, min_eq_left h7]
  show |Real.log (min (r s) l) - Real.log (r t)| ≤ |Real.log (r s) - Real.log (r t)|
  rcases le_total (r s) l with h' | h'
  · rw [min_eq_left h']
  · rw [min_eq_right h']
    have e1 := Real.log_le_log hr0 h7
    have e2 := Real.log_le_log hl h'
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

end Global

end SpearFamily

end Length

/-! ## 10. The length metric of a surface -/

section Metric

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {S : Set M} {n : ℕ∞}

/-- The flat charts of `M` at the points of `S`, read on `S`. -/
noncomputable def devSys (S : Set M) (x y : S) : 𝐗 := flatAt (x : M) (y : M)

/-- **`S` with its length metric.** The length of a path of `S` that is Lipschitz in the flat charts at its regular times is the integral
of `√⟨γ′, γ′⟩` over these times: the singular points count for nothing. The distance is the infimum of the lengths. -/
abbrev Len (S : Set M) : Type u := LocalLengthSpace (devSys S)

/-- The point `x` of `S`, in the metric space. -/
noncomputable def Len.mk {S : Set M} (x : S) : Len S := (LocalLengthSpace.toSpace (φ := devSys S)).symm x

/-- **« metrically complete »** (l.227). -/
def IsMetricallyComplete (S : Set M) : Prop := CompleteSpace (Len S)

/-- A path of finite length, as a curve of `M`. -/
theorem exists_curve {x y : S} {ε : ℝ≥0∞} (h : edist (Len.mk x) (Len.mk y) < ε) :
    ∃ g : ℝ → M, Continuous g ∧ (∀ t, g t ∈ S) ∧ (∀ t, LocLipAt flatAt g t) ∧ g 0 = x ∧ g 1 = y ∧ localLength flatAt g 0 1 < ε := by
  obtain ⟨γ, hγ⟩ := iInf_lt_iff.1 h
  have hL : IsLocLip (devSys S) γ.extend := by
    by_contra h1
    rw [Causal.Flat.pathLength_of_not_isLocLip _ h1] at hγ
    exact absurd hγ (not_lt.2 le_top)
  rw [Causal.Flat.pathLength_of_isLocLip _ hL] at hγ
  exact ⟨fun t => (γ.extend t : M), continuous_subtype_val.comp γ.continuous_extend, fun t => (γ.extend t).2, hL,
    by simp; rfl, by simp; rfl, hγ⟩

/-- A curve of `S` bounds the distance of its ends. -/
theorem edist_le_of_curve {x y : S} {g : ℝ → M} (hg : Continuous g) (hS : ∀ t, g t ∈ S) (hL : ∀ t, LocLipAt flatAt g t) (h0 : g 0 = x) (h1 : g 1 = y) :
    edist (Len.mk x) (Len.mk y) ≤ localLength flatAt g 0 1 := by
  let γ : Path x y :=
    { toFun := fun t => ⟨g t, hS t⟩
      continuous_toFun := (hg.comp continuous_subtype_val).subtype_mk _
      source' := Subtype.ext h0
      target' := Subtype.ext h1 }
  set p : ℝ → ℝ := fun u => (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) with hp
  have hpL : LipschitzWith 1 p := LipschitzWith.projIcc zero_le_one
  have hext : (fun t => (γ.extend t : M)) = g ∘ p := rfl
  have hγL : IsLocLip (devSys S) γ.extend := fun t => by
    have := (hL (p t)).comp_lipschitz hpL
    exact this
  refine (iInf_le _ γ).trans ?_
  change pathLength (devSys S) γ ≤ _
  rw [Causal.Flat.pathLength_of_isLocLip _ hγL]
  refine le_of_eq ?_
  have h2 : localLength (devSys S) γ.extend 0 1 = localLength flatAt (g ∘ p) 0 1 := rfl
  rw [h2]
  refine Causal.Flat.localLength_congr flatAt fun t ht => ?_
  show g (p t) = g t
  rw [hp]; simp only [projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]

/-- Lengths are the same in an open part of `M`. -/
theorem localDensity_comp {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {f : N → M} (hf : IsAEMorphism 𝐆 𝐗 f)
    (ho : IsOpenEmbedding f) {g : ℝ → N} (hg : Continuous g) (t : ℝ) :
    localDensity flatAt (fun s => f (g s)) t = localDensity flatAt g t ∧ (LocLipAt flatAt (fun s => f (g s)) t ↔ LocLipAt flatAt g t) := by
  have hr := EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding ho hf (g t)
  by_cases h : g t ∈ Reg 𝐆 𝐗 N
  swap
  · have h' : f (g t) ∉ Reg 𝐆 𝐗 M := fun h1 => h (hr.1 h1)
    exact ⟨by rw [localDensity_of_not_mem h, localDensity_of_not_mem (γ := fun s => f (g s)) h'],
      iff_of_true (locLipAt_of_not_mem (γ := fun s => f (g s)) h') (locLipAt_of_not_mem h)⟩
  obtain ⟨c, hc, c', hc', h1, h2, k, hk⟩ := exists_charts hf ho h
  have hfg : ContinuousAt (fun s => f (g s)) t := (ho.continuous.comp hg).continuousAt
  have hev : (fun s => c' (f (g s))) =ᶠ[𝓝 t] fun s => k • c (g s) := hg.continuousAt.eventually hk
  rw [localDensity_eq hfg hc' h2, localDensity_eq hg.continuousAt hc h1, locLipAt_iff hfg hc' h2, locLipAt_iff hg.continuousAt hc h1,
    hev.deriv_eq, minkQ_deriv_smul]
  refine ⟨rfl, fun h3 => (lipNear_smul k⁻¹ (h3.congr hev)).congr (Eventually.of_forall fun s => ?_), fun h3 => (lipNear_smul k h3).congr hev.symm⟩
  exact inv_smul_smul k _

theorem minkQ_le_norm_sq (v : 𝐗) : 𝐪 v ≤ ‖v‖ ^ 2 := by
  have h1 : ‖v.2‖ ^ 2 ≤ ‖v‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_snd_le v) 2
  simp only [Causal.Flat.minkQ]; nlinarith [sq_nonneg v.1]

/-- **Near a regular point of `S`, the points of `S` are near for the length metric.** -/
theorem eventually_edist_lt (hn : 1 ≤ n) {x : S} (h : IsSpacelikeAt n S (x : M)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ y : S in 𝓝 x, edist (Len.mk x) (Len.mk y) < ε := by
  obtain ⟨c, hc, hxc, F, hF, hF', hS⟩ := h
  have hn0 := ne_zero_of_one_le hn
  have hs := hF.hasStrictFDerivAt hn0
  set D := fderiv ℝ F (c x) with hD
  have hrange : D.range = ⊤ := by
    have h1 := fderiv_ne_zero hF'
    exact LinearMap.range_eq_top.2 (LinearMap.surjective fun h2 => h1 (ContinuousLinearMap.coe_injective h2))
  have hFx : F (c x) = 0 := hS.self_of_nhds.1 x.2
  set ψ := hs.implicitFunction F D hrange (F (c x)) with hψ
  set κ : 𝐗 → D.ker := fun p => (hs.implicitToOpenPartialHomeomorph F D hrange p).2 with hκ
  have hψ0 : ψ 0 = c x := hs.implicitFunction_apply_image hrange
  have hψd : HasStrictFDerivAt ψ D.ker.subtypeL 0 := hs.to_implicitFunction hrange
  obtain ⟨K, s, hs0, hK⟩ := hψd.exists_lipschitzOnWith
  have hψF : ∀ᶠ k in 𝓝 (0 : D.ker), F (ψ k) = 0 := by
    have h1 := hs.map_implicitFunction_eq hrange
    have h2 : Tendsto (fun k : D.ker => (F (c x), k)) (𝓝 0) (𝓝 (F (c x), 0)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [h2.eventually h1] with k hk
    exact hk.trans hFx
  have hψS : ∀ᶠ k in 𝓝 (0 : D.ker), ψ k ∈ c.target ∧ c.symm (ψ k) ∈ S := by
    have h1 : Tendsto ψ (𝓝 0) (𝓝 (c x)) := by have := hψd.continuousAt; rwa [ContinuousAt, hψ0] at this
    have h2 : Tendsto c.symm (𝓝 (c x)) (𝓝 (x : M)) := by
      have := c.continuousAt_symm (c.map_source hxc); rwa [ContinuousAt, c.left_inv hxc] at this
    filter_upwards [h1.eventually (c.open_target.mem_nhds (c.map_source hxc)), (h2.comp h1).eventually hS, hψF] with k e1 e2 e3
    refine ⟨e1, e2.2 ?_⟩
    simp only [comp_apply]; rw [c.right_inv e1]; exact e3
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem hs0 hψS)
  have hκc : Tendsto (fun y : S => κ (c y)) (𝓝 x) (𝓝 0) := by
    have h1 : ContinuousAt κ (c x) := by
      exact ((hs.implicitToOpenPartialHomeomorph F D hrange).continuousAt (hs.mem_implicitToOpenPartialHomeomorph_source hrange)).snd
    have h2 : κ (c x) = 0 := by simp only [hκ]; rw [hs.implicitToOpenPartialHomeomorph_self hrange]
    have h3 : ContinuousAt (fun y : S => c (y : M)) x := (c.continuousAt hxc).comp continuous_subtype_val.continuousAt
    have h4 : ContinuousAt (fun y : S => κ (c y)) x := ContinuousAt.comp (g := κ) h1 h3
    rwa [ContinuousAt, h2] at h4
  have hinv : ∀ᶠ y : S in 𝓝 x, ψ (κ (c y)) = c y := by
    have h3 : ContinuousAt (fun y : S => c (y : M)) x := (c.continuousAt hxc).comp continuous_subtype_val.continuousAt
    filter_upwards [h3.eventually (hs.eq_implicitFunction hrange), continuous_subtype_val.continuousAt.eventually hS] with y e1 e2
    have e3 : F (c y) = F (c x) := by rw [hFx]; exact e2.1 y.2
    rw [e3] at e1; exact e1
  have hsmall : ∀ᶠ y : S in 𝓝 x, ENNReal.ofReal (K * ‖κ (c y)‖) < ε := by
    have h1 : Tendsto (fun y : S => ENNReal.ofReal (K * ‖κ (c y)‖)) (𝓝 x) (𝓝 0) := by
      have := ENNReal.tendsto_ofReal ((hκc.norm).const_mul (K : ℝ))
      simpa using this
    exact h1.eventually (gt_mem_nhds hε)
  filter_upwards [hκc.eventually (Metric.ball_mem_nhds 0 hδ), hinv, hsmall, continuous_subtype_val.continuousAt.eventually (c.open_source.mem_nhds hxc)]
    with y e1 e2 e3 e4
  set k := κ (c y) with hk
  set p : ℝ → ℝ := fun u => (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) with hp
  have hpL : LipschitzWith 1 p := LipschitzWith.projIcc zero_le_one
  have hp01 : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hmem : ∀ t, p t • k ∈ Metric.ball (0 : D.ker) δ := fun t => by
    have e1' : ‖k‖ < δ := by rw [← dist_zero_right]; exact e1
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hp01 t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp01 t).2).trans_lt e1'
  have hlin : LipschitzWith ‖k‖₊ fun t => p t • k := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [dist_eq_norm, show p a • k - p b • k = (p a - p b) • k from (sub_smul _ _ _).symm, norm_smul, coe_nnnorm, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have := hpL.dist_le_mul a b
    simpa [Real.dist_eq] using this
  have hG : LipschitzWith (K * ‖k‖₊) fun t => ψ (p t • k) :=
    lipschitzOnWith_univ.1 ((hK.comp hlin.lipschitzOnWith) fun t _ => (hball (hmem t)).1)
  set g : ℝ → M := fun t => c.symm (ψ (p t • k)) with hg
  have hcg : ∀ t, c (g t) = ψ (p t • k) := fun t => c.right_inv (hball (hmem t)).2.1
  have hgs : ∀ t, g t ∈ c.source := fun t => c.map_target (hball (hmem t)).2.1
  have hgc : Continuous g := c.continuousOn_symm.comp_continuous hG.continuous fun t => (hball (hmem t)).2.1
  have hgfun : (fun t => c (g t)) = fun t => ψ (p t • k) := funext hcg
  have hle := edist_le_of_curve (x := x) (y := y) hgc (fun t => (hball (hmem t)).2.2)
    (fun t => (locLipAt_iff hgc.continuousAt hc (hgs t)).2 (by rw [hgfun]; exact ⟨1, one_pos, _, hG.lipschitzOnWith⟩))
    (by simp only [hg, hp]; rw [projIcc_left]; simp [hψ0, c.left_inv hxc])
    (by simp only [hg, hp]; rw [projIcc_right]; simp only [one_smul]; rw [e2, c.left_inv e4])
  refine hle.trans_lt (lt_of_le_of_lt ?_ e3)
  have h5 : localLength flatAt g 0 1 = Causal.Flat.lorentzLength (fun t => ψ (p t • k)) 0 1 := by
    unfold localLength Causal.Flat.lorentzLength
    refine lintegral_congr fun t => ?_
    rw [localDensity_eq hgc.continuousAt hc (hgs t), hgfun]
  rw [h5]
  refine (Causal.Flat.lorentzLength_le_of_lipschitzWith hG 0 1).trans (le_of_eq ?_)
  congr 1; push_cast; ring

/-- **To leave a neighbourhood of a regular point of `S` costs some length.** -/
theorem exists_escape [T2Space M] (hn : 1 ≤ n) {x : M} (h : IsSpacelikeAt n S x) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ O' ∈ 𝓝 x, ∃ ε > (0 : ℝ), ∀ γ : ℝ → M, Continuous γ → (∀ t, γ t ∈ S) → (∀ t, LocLipAt flatAt γ t) → ∀ a b, a ≤ b →
      (γ a ∈ O' ∧ γ b ∉ O ∨ γ a ∉ O ∧ γ b ∈ O') → ENNReal.ofReal ε ≤ localLength flatAt γ a b := by
  obtain ⟨c, hc, hxc, F, hF, hF', hS⟩ := h
  have hF1 : ContDiffAt ℝ 1 F (c x) := hF.of_le (by exact_mod_cast hn)
  -- a uniform bound on the tangent vectors
  let sph : Set 𝐗 := Metric.sphere 0 1
  have hsph : IsCompact sph := isCompact_sphere 0 1
  have hker : IsCompact (sph ∩ {w | fderiv ℝ F (c x) w = 0}) := hsph.inter_right (isClosed_eq (fderiv ℝ F (c x)).continuous continuous_const)
  obtain ⟨m, hm, hmle⟩ := hker.exists_forall_le' (f := 𝐪) Causal.Flat.continuous_minkQ.continuousOn (a := 0)
    fun w hw => hF' w (fun h0 => by have := hw.1; simp [sph, h0] at this) hw.2
  have hunif : ∀ᶠ p in 𝓝 (c x), ∀ w ∈ sph, fderiv ℝ F p w ≠ 0 ∨ m / 2 < 𝐪 w := by
    refine hsph.eventually_forall_of_forall_eventually fun w hw => ?_
    by_cases h0 : fderiv ℝ F (c x) w = 0
    · have h1 : m / 2 < 𝐪 w := by have := hmle w ⟨hw, h0⟩; linarith
      filter_upwards [(Causal.Flat.continuous_minkQ.comp continuous_snd).continuousAt.eventually (lt_mem_nhds h1)] with z hz using Or.inr hz
    · have h1 : ContinuousAt (fun z : 𝐗 × 𝐗 => fderiv ℝ F z.1 z.2) (c x, w) := by
        have h2 : ContinuousAt (fun z : 𝐗 × 𝐗 => fderiv ℝ F z.1) (c x, w) :=
          ContinuousAt.comp (g := fderiv ℝ F) (hF1.continuousAt_fderiv one_ne_zero) continuousAt_fst
        exact h2.clm_apply continuousAt_snd
      filter_upwards [h1.eventually_ne h0] with z hz using Or.inl hz
  set κ : ℝ := Real.sqrt (m / 2) with hκ
  have hκ0 : 0 < κ := Real.sqrt_pos.2 (by linarith)
  have hbound : ∀ᶠ p in 𝓝 (c x), DifferentiableAt ℝ F p ∧ ∀ w, fderiv ℝ F p w = 0 → κ * ‖w‖ ≤ Real.sqrt (𝐪 w) := by
    filter_upwards [hunif, hF1.eventually (by simp)] with p h1 h2
    refine ⟨h2.differentiableAt one_ne_zero, fun w hw => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simp
    have hw1 : 0 < ‖w‖ := norm_pos_iff.2 hw0
    have h3 := (h1 (‖w‖⁻¹ • w) (by simp [sph, norm_smul, hw1.ne'])).resolve_left (by rw [map_smul, hw]; simp)
    rw [Causal.Flat.minkQ_smul] at h3
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, hκ, Real.sq_sqrt (by linarith)]
    have h4 : ‖w‖ ^ 2 * (‖w‖⁻¹ ^ 2 * 𝐪 w) = 𝐪 w := by field_simp
    nlinarith [mul_lt_mul_of_pos_left h3 (pow_pos hw1 2)]
  -- a ball of the chart, in `O` and where `S` is the zero set
  have hTc : Tendsto c.symm (𝓝 (c x)) (𝓝 x) := by
    have := c.continuousAt_symm (c.map_source hxc); rwa [ContinuousAt, c.left_inv hxc] at this
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem (c.open_target.mem_nhds (c.map_source hxc)) (hTc hO))
    (inter_mem (hTc.eventually hS.eventually_nhds) hbound))
  set K : Set M := c.symm '' Metric.closedBall (c x) r with hKdef
  have hK : IsClosed K := ((isCompact_closedBall (c x) r).image_of_continuousOn (c.continuousOn_symm.mono fun p hp => (hball hp).1.1)).isClosed
  have hKmem : ∀ y, y ∈ K ↔ y ∈ c.source ∧ ‖c y - c x‖ ≤ r := fun y => by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨c.map_target (hball hp).1.1, by rw [c.right_inv (hball hp).1.1, ← dist_eq_norm]; exact hp⟩
    · rintro ⟨h1, h2⟩
      exact ⟨c y, by rw [Metric.mem_closedBall, dist_eq_norm]; exact h2, c.left_inv h1⟩
  have hKO : K ⊆ O := by rintro _ ⟨p, hp, rfl⟩; exact (hball hp).1.2
  refine ⟨c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2), (c.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hxc, Metric.mem_ball_self (by linarith)⟩,
    κ * (r / 2), by positivity, fun γ hγ hγS hL a b hab hends => ?_⟩
  -- the distance to `c x`, cut at `r`
  classical
  set φ : ℝ → ℝ := fun t => if γ t ∈ c.source then min ‖c (γ t) - c x‖ r else r with hφ
  have hin : ∀ t, γ t ∈ c.source → φ =ᶠ[𝓝 t] fun s => min ‖c (γ s) - c x‖ r := fun t ht => by
    filter_upwards [hγ.continuousAt.eventually (c.open_source.mem_nhds ht)] with s hs
    simp only [hφ, if_pos (show γ s ∈ c.source from hs)]
  have hφout : ∀ t, γ t ∉ K → φ =ᶠ[𝓝 t] fun _ => r := fun t ht => by
    filter_upwards [hγ.continuousAt.eventually (hK.isOpen_compl.mem_nhds ht)] with s hs
    by_cases h1 : γ s ∈ c.source
    · simp only [hφ, if_pos h1]
      exact min_eq_right (le_of_lt (not_le.1 fun h2 => hs ((hKmem _).2 ⟨h1, h2⟩)))
    · simp only [hφ, if_neg h1]
  have hG : LipschitzWith 1 fun q : 𝐗 => min ‖q - c x‖ r := by
    have : LipschitzWith 1 fun q : 𝐗 => ‖q - c x‖ := by
      refine LipschitzWith.of_dist_le_mul fun p q => ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
      calc _ ≤ ‖(p - c x) - (q - c x)‖ := abs_norm_sub_norm_le _ _
        _ = _ := by rw [sub_sub_sub_cancel_right]
    exact this.min_const r
  have hφL : ∀ t, LipNear φ t := fun t => by
    by_cases h1 : γ t ∈ c.source
    · exact (((locLipAt_iff hγ.continuousAt hc h1).1 (hL t)).comp univ_mem hG.lipschitzOnWith).congr (hin t h1).symm
    · exact LipNear.congr ⟨1, one_pos, 0, (LipschitzWith.const r).lipschitzOnWith⟩ (hφout t fun h2 => h1 ((hKmem _).1 h2).1).symm
  obtain ⟨L, hLip⟩ := exists_lipschitzOnWith_Icc (f := φ) (a := a) (b := b) fun t _ => hφL t
  have key := E0Surgery.le_localLength_of_lipschitzOnWith flatAt γ hab hκ0.le hLip ?_
  · refine le_trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hκ0.le)) key
    have hsm : ∀ t, γ t ∈ c.source ∩ c ⁻¹' Metric.ball (c x) (r / 2) → φ t < r / 2 := fun t ht => by
      have h1 := ht.2
      rw [mem_preimage, Metric.mem_ball, dist_eq_norm] at h1
      simp only [hφ, if_pos ht.1]; exact (min_le_left _ _).trans_lt h1
    have hbig : ∀ t, γ t ∉ O → φ t = r := fun t ht => (hφout t fun h1 => ht (hKO h1)).self_of_nhds
    rcases hends with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have := hsm a h1; have h3 := hbig b h2
      rw [abs_of_nonneg (by linarith)]; linarith
    · have := hsm b h2; have h3 := hbig a h1
      rw [abs_of_nonpos (by linarith)]; linarith
  filter_upwards [ae_differentiableAt fun s => c (γ s), ae_differentiableAt φ] with t h1 h2 _
  by_cases ht : γ t ∈ K
  swap
  · rw [(hφout t ht).deriv_eq]; simp
  obtain ⟨h3, h4⟩ := (hKmem _).1 ht
  have h5 := (h1 ((locLipAt_iff hγ.continuousAt hc h3).1 (hL t))).hasDerivAt
  set w := deriv (fun s => c (γ s)) t with hw
  have hp : c (γ t) ∈ Metric.closedBall (c x) r := by rw [Metric.mem_closedBall, dist_eq_norm]; exact h4
  obtain ⟨-, hSnear, hFd, hFb⟩ := hball hp
  have hw0 : fderiv ℝ F (c (γ t)) w = 0 := by
    have h6 := hFd.hasFDerivAt.comp_hasDerivAt t h5
    refine h6.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_)
    have h7 : ∀ᶠ y in 𝓝 (γ t), y ∈ S ↔ F (c y) = 0 := by
      have h8 : ∀ᶠ y in 𝓝 (c.symm (c (γ t))), y ∈ S ↔ F (c y) = 0 := hSnear
      rwa [c.left_inv h3] at h8
    filter_upwards [hγ.continuousAt.eventually h7] with s hs using hs.1 (hγS s)
  have hdens : localDensity flatAt γ t = ENNReal.ofReal (Real.sqrt (𝐪 w)) := localDensity_eq hγ.continuousAt hc h3
  rw [hdens]
  refine ENNReal.ofReal_le_ofReal (le_trans (mul_le_mul_of_nonneg_left ?_ hκ0.le) (hFb w hw0))
  refine le_of_tendsto_of_tendsto (hasDerivAt_iff_tendsto_slope.1 (h2 (hφL t)).hasDerivAt).abs (hasDerivAt_iff_tendsto_slope.1 h5).norm ?_
  filter_upwards [nhdsWithin_le_nhds (hin t h3)] with s hs
  rw [slope_def_field, slope_def_module, abs_div, norm_smul, norm_inv, Real.norm_eq_abs, div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [hs, (hin t h3).self_of_nhds]
  have := hG.dist_le_mul (c (γ s)) (c (γ t))
  rwa [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm] at this

end Metric

/-! ## 11. `Σ*` is complete -/

section Complete

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {n : ℕ∞}

theorem isClosed_of_cauchy (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) : IsClosed S := by
  obtain ⟨-, h1, h2, -, h3⟩ := cauchy_facts hM hG hS
  have : S = C.Jplus ⊤ S ∩ C.Jminus ⊤ S := subset_antisymm (fun x hx => ⟨⟨x, hx, C.le_refl trivial⟩, ⟨x, hx, C.le_refl trivial⟩⟩) fun x hx => h3 x hx.1 hx.2
  rw [this]; exact h1.inter h2

/-- Two singular points joined by a connected set of singular points are not both on a Cauchy surface, unless equal. -/
theorem eq_of_joined (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {x y : M} (hx : x ∈ S) (hy : y ∈ S)
    {A : Set M} (hA : IsPreconnected A) (hAs : A ⊆ Sing 𝐆 𝐗 M) (hxA : x ∈ A) (hyA : y ∈ A) : y = x := by
  obtain ⟨hac, -⟩ := cauchy_facts hM hG hS
  obtain ⟨γ, h0, -, hγ, hr⟩ := exists_line hM (hAs hxA)
  obtain ⟨t, rfl⟩ : y ∈ range γ := hr ▸ hA.subset_connectedComponentIn hxA hAs hyA
  rcases le_total t 0 with h | h
  · have := hγ.1.le_of_le (mem_univ t) (mem_univ 0) h
    rw [h0] at this; exact hac _ hy _ hx this
  · have := hγ.1.le_of_le (mem_univ 0) (mem_univ t) h
    rw [h0] at this; exact (hac _ hx _ hy this).symm

/-- **To go from near a point of a space-like Cauchy surface out of a neighbourhood of it costs some length**, a singular point included. -/
theorem exists_length_lower (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
    {x : M} (hx : x ∈ S) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ O' ∈ 𝓝 x, ∃ ε > (0 : ℝ), ∀ γ : ℝ → M, Continuous γ → (∀ t, γ t ∈ S) → (∀ t, LocLipAt flatAt γ t) → ∀ a b, a ≤ b → γ a ∈ O' → γ b ∉ O →
      ENNReal.ofReal ε ≤ localLength flatAt γ a b := by
  haveI := hM.t2
  by_cases hr : x ∈ Reg 𝐆 𝐗 M
  · obtain ⟨O', hO', ε, hε, h⟩ := exists_escape hn (hs x hx hr) hO
    exact ⟨O', hO', ε, hε, fun γ h1 h2 h3 a b hab h4 h5 => h γ h1 h2 h3 a b hab (Or.inl ⟨h4, h5⟩)⟩
  -- a singular point
  obtain ⟨e, ⟨α, he⟩, hxe⟩ := IsEGeZeroManifold.exists_chart hM.isEManifold x
  have hα : α ≠ twoPi := by
    rintro rfl; exact hr ((he.mem_reg_iff hxe).2 (by rw [reg_twoPi]; trivial))
  have hx0 : (e x).2 = 0 := (he.mem_sing_iff hα hxe).1 hr
  have hTe : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have := e.continuousAt_symm (e.map_source hxe); rwa [ContinuousAt, e.left_inv hxe] at this
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (inter_mem (e.open_target.mem_nhds (e.map_source hxe)) (hTe hO))
  set Fr : Set M := e.symm '' Metric.sphere (e x) δ with hFr
  have hsub : Metric.sphere (e x) δ ⊆ Metric.closedBall (e x) δ := Metric.sphere_subset_closedBall
  have hFrc : IsCompact Fr := (isCompact_sphere (e x) δ).image_of_continuousOn (e.continuousOn_symm.mono fun p hp => (hball (hsub hp)).1)
  have hSF : IsCompact (S ∩ Fr) := hFrc.inter_left (isClosed_of_cauchy hM hG hS)
  have hreg : ∀ y ∈ S ∩ Fr, y ∈ Reg 𝐆 𝐗 M ∧ y ≠ x := by
    rintro _ ⟨hy, p, hp, rfl⟩
    have hpt := (hball (hsub hp)).1
    have hne : e.symm p ≠ x := fun h => by
      have h1 : p = e x := by rw [← h, e.right_inv hpt]
      rw [h1, Metric.mem_sphere, dist_self] at hp; exact hδ.ne hp
    refine ⟨?_, hne⟩
    by_contra hsing
    have hp0 : p.2 = 0 := by have := (he.mem_sing_iff hα (e.map_target hpt)).1 hsing; rwa [e.right_inv hpt] at this
    let seg : Set (ℝ × ℂ) := (fun t : ℝ => (t, (0 : ℂ))) '' uIcc (e x).1 p.1
    have hsegb : seg ⊆ Metric.closedBall (e x) δ := by
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, hx0, dist_self, max_eq_left dist_nonneg]
      have h1 : dist p.1 (e x).1 ≤ δ := (le_max_left _ _).trans (le_of_eq hp)
      refine le_trans ?_ h1
      rw [Real.dist_eq, Real.dist_eq]
      exact abs_sub_left_of_mem_uIcc ht
    have hsegc : IsPreconnected (e.symm '' seg) :=
      (isPreconnected_uIcc.image _ (continuous_id.prodMk continuous_const).continuousOn).image _ (e.continuousOn_symm.mono fun q hq => (hball (hsegb hq)).1)
    refine hne (eq_of_joined hM hG hS hx hy hsegc ?_ ⟨e x, ⟨_, left_mem_uIcc, Prod.ext rfl hx0.symm⟩, e.left_inv hxe⟩ ⟨p, ⟨_, right_mem_uIcc, Prod.ext rfl hp0.symm⟩, rfl⟩)
    rintro _ ⟨q, hq, rfl⟩
    have hqt := (hball (hsegb hq)).1
    rw [he.mem_sing_iff hα (e.map_target hqt), e.right_inv hqt]
    obtain ⟨t, -, rfl⟩ := hq; rfl
  -- a smaller neighbourhood of `x`
  set B : Set M := e.symm '' Metric.closedBall (e x) (δ / 2) with hBdef
  have hBsub : Metric.closedBall (e x) (δ / 2) ⊆ Metric.ball (e x) δ := Metric.closedBall_subset_ball (by linarith)
  have hBc : IsClosed B := ((isCompact_closedBall (e x) (δ / 2)).image_of_continuousOn
    (e.continuousOn_symm.mono fun p hp => (hball (Metric.ball_subset_closedBall (hBsub hp))).1)).isClosed
  have hBx : B ∈ 𝓝 x := by
    refine mem_of_superset ((e.isOpen_inter_preimage (Metric.isOpen_ball (x := e x) (ε := δ / 2))).mem_nhds ⟨hxe, Metric.mem_ball_self (by linarith)⟩) ?_
    rintro y ⟨h1, h2⟩
    exact ⟨e y, Metric.ball_subset_closedBall h2, e.left_inv h1⟩
  have hFB : ∀ y ∈ Fr, y ∉ B := by
    rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have h1 : q = p := e.symm.injOn (hball (Metric.ball_subset_closedBall (hBsub hq))).1 (hball (hsub hp)).1 hqp
    have h2 := hBsub hq
    rw [h1, Metric.mem_ball, show dist p (e x) = δ from hp] at h2
    exact lt_irrefl _ h2
  -- a bound to reach the frontier
  obtain ⟨ε, hε, h⟩ : ∃ ε > (0 : ℝ), ∀ γ : ℝ → M, Continuous γ → (∀ t, γ t ∈ S) → (∀ t, LocLipAt flatAt γ t) → ∀ a b, a ≤ b → γ a ∈ B → γ b ∈ S ∩ Fr →
      ENNReal.ofReal ε ≤ localLength flatAt γ a b := by
    refine hSF.induction_on (p := fun A => ∃ ε > (0 : ℝ), ∀ γ : ℝ → M, Continuous γ → (∀ t, γ t ∈ S) → (∀ t, LocLipAt flatAt γ t) → ∀ a b, a ≤ b →
      γ a ∈ B → γ b ∈ A → ENNReal.ofReal ε ≤ localLength flatAt γ a b) ⟨1, one_pos, fun _ _ _ _ _ _ _ _ h => h.elim⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨ε, hε, h⟩
      exact ⟨ε, hε, fun γ h1 h2 h3 a b h4 h5 h6 => h γ h1 h2 h3 a b h4 h5 (hAB h6)⟩
    · rintro A B ⟨ε, hε, h⟩ ⟨ε', hε', h'⟩
      refine ⟨min ε ε', lt_min hε hε', fun γ h1 h2 h3 a b h4 h5 h6 => ?_⟩
      rcases h6 with h6 | h6
      · exact (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans (h γ h1 h2 h3 a b h4 h5 h6)
      · exact (ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans (h' γ h1 h2 h3 a b h4 h5 h6)
    · intro y hy
      obtain ⟨h1, -⟩ := hreg y hy
      obtain ⟨O', hO', ε, hε, h⟩ := exists_escape hn (hs y hy.1 h1) (hBc.isOpen_compl.mem_nhds (hFB y hy.2))
      exact ⟨O', mem_nhdsWithin_of_mem_nhds hO', ε, hε, fun γ h3 h4 h5 a b h6 h7 h8 => h γ h3 h4 h5 a b h6 (Or.inr ⟨fun h9 => h9 h7, h8⟩)⟩
  refine ⟨B, hBx, ε, hε, fun γ h1 h2 h3 a b hab h4 h5 => ?_⟩
  -- the curve crosses the frontier
  obtain ⟨t, ht, hF⟩ : ∃ t ∈ Icc a b, γ t ∈ Fr := by
    by_contra hno
    push Not at hno
    have hK : IsClosed (e.symm '' Metric.closedBall (e x) δ) :=
      ((isCompact_closedBall (e x) δ).image_of_continuousOn (e.continuousOn_symm.mono fun p hp => (hball hp).1)).isClosed
    have hB : IsOpen (e.symm '' Metric.ball (e x) δ) :=
      e.symm.isOpen_image_of_subset_source Metric.isOpen_ball fun p hp => (hball (Metric.ball_subset_closedBall hp)).1
    have hsub2 : γ '' Icc a b ⊆ e.symm '' Metric.ball (e x) δ := by
      refine (isPreconnected_Icc.image γ h1.continuousOn).subset_left_of_subset_union hB hK.isOpen_compl ?_ ?_ ?_
      · exact disjoint_left.2 fun y hy hy' => hy' (image_mono Metric.ball_subset_closedBall hy)
      · rintro _ ⟨t, ht, rfl⟩
        by_cases h6 : γ t ∈ e.symm '' Metric.closedBall (e x) δ
        · left
          obtain ⟨p, hp, hpt⟩ := h6
          refine ⟨p, lt_of_le_of_ne hp fun h7 => hno t ht ⟨p, h7, hpt⟩, hpt⟩
        · exact Or.inr h6
      · exact ⟨γ a, ⟨a, left_mem_Icc.2 hab, rfl⟩, image_mono hBsub h4⟩
    obtain ⟨p, hp, hpb⟩ := hsub2 ⟨b, right_mem_Icc.2 hab, rfl⟩
    exact h5 (hpb ▸ (hball (Metric.ball_subset_closedBall hp)).2)
  refine (h γ h1 h2 h3 a t ht.1 h4 ⟨h2 t, hF⟩).trans ?_
  rw [Causal.Flat.localLength_add flatAt γ ht.1 ht.2]; exact le_self_add

/-- **The length metric of a space-like Cauchy surface is at least as fine as the topology of `M`.** So it is a distance, and
« metrically complete » needs no other clause. -/
theorem continuous_len (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S) :
    Continuous fun x : Len S => ((LocalLengthSpace.toSpace x : S) : M) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  intro O hO
  obtain ⟨O', hO', ε, hε, h⟩ := exists_length_lower hM hG hS hn hs (LocalLengthSpace.toSpace x : S).2 hO
  refine Filter.mem_map.2 (EMetric.mem_nhds_iff.2 ⟨ENNReal.ofReal ε, ENNReal.ofReal_pos.2 hε, fun y hy => ?_⟩)
  rw [Metric.mem_eball, edist_comm] at hy
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_curve (x := LocalLengthSpace.toSpace x) (y := LocalLengthSpace.toSpace y) hy
  by_contra h7
  exact absurd (h g h1 h2 h3 0 1 zero_le_one (by rw [h4]; exact mem_of_mem_nhds hO') (by rw [h5]; exact h7)) (not_le.2 h6)

namespace SpearFamily

variable {F : SpearFamily.{u, w} S}

theorem e_proj_snd {i : F.ι} {y : M} (hy : y ∈ F.star) (h : F.proj y ∈ (F.D i).inn) : y ∈ (F.D i).inn ∧ ((F.D i).e (F.proj y)).2 = ((F.D i).e y).2 := by
  rcases inn_or_not_tube hy with ⟨j, hj⟩ | h1
  · obtain ⟨h2, h3, -⟩ := e_proj hj
    obtain rfl := F.eq_of_mem ((F.D j).inn_subset h3) ((F.D i).inn_subset h)
    exact ⟨hj, by rw [h2]⟩
  · rw [proj_of_not_tube hy h1] at h ⊢; exact ⟨h, rfl⟩

/-- Curves of a surface of the open set `R` are curves of `M`. -/
theorem exists_curve_opens {R : Opens M} {S' : Set M} {x y : (Subtype.val ⁻¹' S' : Set R)} {ε : ℝ≥0∞} (h : edist (Len.mk x) (Len.mk y) < ε) :
    ∃ g : ℝ → M, Continuous g ∧ (∀ t, g t ∈ S') ∧ (∀ t, LocLipAt flatAt g t) ∧ g 0 = (x : R) ∧ g 1 = (y : R) ∧ localLength flatAt g 0 1 < ε := by
  have hval := isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) R
  have hvo := R.isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_curve h
  refine ⟨fun t => (g t : M), continuous_subtype_val.comp h1, h2, fun t => (localDensity_comp hval hvo h1 t).2.2 (h3 t), congrArg _ h4, congrArg _ h5, ?_⟩
  rwa [show localLength flatAt (fun t => (g t : M)) 0 1 = localLength flatAt g 0 1 from lintegral_congr fun t => (localDensity_comp hval hvo h1 t).1]

theorem edist_le_of_curve_opens {R : Opens M} {S' : Set M} (hS' : S' ⊆ R) {x y : (Subtype.val ⁻¹' S' : Set R)} {g : ℝ → M} (h1 : Continuous g)
    (h2 : ∀ t, g t ∈ S') (h3 : ∀ t, LocLipAt flatAt g t) (h4 : g 0 = (x : R)) (h5 : g 1 = (y : R)) : edist (Len.mk x) (Len.mk y) ≤ localLength flatAt g 0 1 := by
  have hval := isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) R
  have hvo := R.isOpen.isOpenEmbedding_subtypeVal
  set g' : ℝ → R := fun t => ⟨g t, hS' (h2 t)⟩ with hg'
  have h6 : Continuous g' := h1.subtype_mk _
  refine (edist_le_of_curve (S := (Subtype.val ⁻¹' S' : Set R)) (g := g') h6 h2 (fun t => (localDensity_comp hval hvo h6 t).2.1 (h3 t)) (Subtype.ext h4) (Subtype.ext h5)).trans (le_of_eq ?_)
  exact (lintegral_congr fun t => (localDensity_comp hval hvo h6 t).1).symm

theorem proj_not_sing0 {y : M} (h : y ∈ F.star) : F.proj y ∉ singType M 0 := by
  rcases inn_or_not_tube h with ⟨i, hi⟩ | h1
  · obtain ⟨h5, h6, -⟩ := e_proj hi
    rw [(F.D i).mem_sing0_iff ((F.D i).inn_subset h6), h5]
    exact ((mem_star_iff_of_inn hi).1 h).1
  · rw [proj_of_not_tube h h1]; exact F.disjoint_sing h

/-- A point whose projection is off the spears of radii `ρ_i` is its own projection. -/
theorem proj_eq_of_not_tube {y : M} (h : y ∈ F.star) (h1 : F.proj y ∉ ⋃ i, (F.D i).tube) : F.proj y = y := by
  rcases inn_or_not_tube h with ⟨i, hi⟩ | h'
  · obtain ⟨h5, h6, h7⟩ := e_proj hi
    have h8 := lt_rad_of_not_tube h6 fun h' => h1 (mem_iUnion.2 ⟨i, h'⟩)
    rw [h5] at h8
    refine proj_of_not_tube h fun h9 => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 h9
    obtain rfl := F.eq_of_mem ((F.D j).tube_subset hj) ((F.D i).inn_subset hi)
    exact absurd ((F.D j).mem_tube.1 hj).2.2 (not_le.2 h8)
  · exact proj_of_not_tube h h'

variable (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
  {R : Opens M} (hR : (R : Set M) = (singType M 0)ᶜ)

include hR in
theorem star_subset : F.star ⊆ R := fun y hy => by rw [hR]; exact F.disjoint_sing hy

include hM hG hn hs in
/-- **The axis of a spear is at infinite distance in `Σ*`**: if the projections of a Cauchy sequence converge, the limit is not a BTZ point. -/
theorem limit_not_sing0 {y : ℕ → (Subtype.val ⁻¹' F.star : Set R)} (hu : CauchySeq fun k => Len.mk (y k)) {z : M} (hz : z ∈ S)
    (hy : Tendsto (fun k => F.proj (y k : R)) atTop (𝓝 z)) : z ∉ singType M 0 := by
  intro h0
  obtain ⟨i, hi⟩ := mem_iUnion.1 (F.covers ⟨hz, h0⟩)
  set D := F.D i with hD
  have hz0 : (D.e z).2 = 0 := (D.mem_sing0_iff hi).1 h0
  have hzi : z ∈ D.inn := D.mem_inn (D.mem_body.1 hi).1 (by rw [show E0.rad (D.e z) = 0 from by simp [E0.rad, hz0]]; exact D.R_pos)
    ((D.mem_iff hi).1 hz).ge
  set a : ℕ → M := fun k => ((y k : R) : M) with ha
  have haS : ∀ k, a k ∈ F.star := fun k => (y k).2
  set l := D.ρ / 4 with hl
  have hl0 : 0 < l := by have := D.ρ_pos; positivity
  have hlρ : l < D.ρ / 2 := by have := D.ρ_pos; rw [hl]; linarith
  obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu 1 one_pos
  have hlow : ∀ k ≥ N, F.lg i l (a N) - 1 ≤ F.lg i l (a k) := fun k hk => by
    obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_curve_opens (hN k hk)
    have h7 := (lg_le_length hM hG hn hs h1 h2 h3 i hl0 hlρ zero_le_one).trans_lt h6
    rw [h4, h5, ENNReal.ofReal_lt_one] at h7
    have := (abs_lt.1 h7).2
    change F.lg i l (a N) - F.lg i l (a k) < 1 at this
    linarith
  have h1 : ∀ᶠ k in atTop, a k ∈ D.inn ∧ (D.e (F.proj (a k))).2 = (D.e (a k)).2 := by
    filter_upwards [hy.eventually (D.isOpen_inn.mem_nhds hzi)] with k hk using e_proj_snd (haS k) hk
  have h2 : Tendsto (fun k => ‖(D.e (a k)).2‖) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h3 : Tendsto (fun k => ‖(D.e (F.proj (a k))).2‖) atTop (𝓝 0) := by
        have := (((D.e.continuousAt hzi.1).snd).norm.tendsto).comp hy
        rwa [hz0, norm_zero] at this
      refine h3.congr' ?_
      filter_upwards [h1] with k hk
      rw [hk.2]
    · filter_upwards [h1] with k hk
      exact norm_pos_iff.2 ((mem_star_iff_of_inn hk.1).1 (haS k)).1
  have h3 := (Real.tendsto_log_nhdsGT_zero.comp h2).eventually_lt_atBot (F.lg i l (a N) - 1)
  have h4 : ∀ᶠ k in atTop, ‖(D.e (a k)).2‖ < l := (h2.mono_right nhdsWithin_le_nhds).eventually (gt_mem_nhds hl0)
  obtain ⟨k, e1, e2, e3, e4⟩ := (h1.and (h3.and (h4.and (eventually_ge_atTop N)))).exists
  have h5 := hlow k e4
  have h6 : F.lg i l (a k) = Real.log ‖(D.e (a k)).2‖ := by
    simp only [lg, if_pos (show a k ∈ (F.D i).inn from e1.1)]
    rw [min_eq_left (le_of_lt e3)]
  rw [h6] at h5
  exact absurd e2 (not_lt.2 h5)

include hM hG hn hs hR in
/-- If the projections converge in `M` to a point over which `Σ*` is regular, the sequence converges for the length. -/
theorem tendsto_of_reg {y : ℕ → (Subtype.val ⁻¹' F.star : Set R)} {z : M} (hz : z ∈ S) (h0 : z ∉ singType M 0) (hr : F.lift z ∈ Reg 𝐆 𝐗 M)
    (hy : Tendsto (fun k => F.proj (y k : R)) atTop (𝓝 z)) : ∃ w, Tendsto (fun k => Len.mk (y k)) atTop (𝓝 w) := by
  have hval := isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) R
  have hvo := R.isOpen.isOpenEmbedding_subtypeVal
  have hzs := lift_mem (F := F) hz h0
  let w : (Subtype.val ⁻¹' F.star : Set R) := ⟨⟨F.lift z, (star_subset hR hzs : _ ∈ R)⟩, hzs⟩
  have h1 : IsSpacelikeSurface (M := R) n (Subtype.val ⁻¹' F.star) := (F.isSpacelikeSurface_star hM hG hn hs).comap hn hval hvo
  have h2 : IsSpacelikeAt (M := R) n (Subtype.val ⁻¹' F.star) w.1 :=
    h1 w.1 w.2 ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding (M := R) hvo hval w.1).1 hr)
  have h3 : Tendsto y atTop (𝓝 w) := by
    rw [tendsto_subtype_rng, tendsto_subtype_rng]
    have h4 : Tendsto (fun k => F.lift (F.proj (y k : R))) atTop (𝓝 (F.lift z)) :=
      (continuousOn_lift hM hG (F := F) z ⟨hz, h0⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.2 ⟨hy, Eventually.of_forall fun k => ⟨proj_mem (y k).2, proj_not_sing0 (y k).2⟩⟩)
    exact h4.congr fun k => lift_proj (y k).2
  refine ⟨Len.mk w, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h3.eventually (eventually_edist_lt hn h2 hε))
  exact ⟨N, fun k hk => by rw [edist_comm]; exact hN k hk⟩

include hM hG hS hn hs hR in
/-- **A sequence of `Σ*` whose projections converge in `Σ` for the length, to a point that is not on a BTZ line, converges for the length.** -/
theorem tendsto_of_proj {y : ℕ → (Subtype.val ⁻¹' F.star : Set R)} {z : S} (h0 : (z : M) ∉ singType M 0)
    (hz : Tendsto (fun k => Len.mk (S := S) ⟨F.proj (y k : R), proj_mem (y k).2⟩) atTop (𝓝 (Len.mk z))) : ∃ w, Tendsto (fun k => Len.mk (y k)) atTop (𝓝 w) := by
  have hztop : Tendsto (fun k => F.proj (y k : R)) atTop (𝓝 (z : M)) := ((continuous_len hM hG hS hn hs).tendsto _).comp hz
  by_cases hr : F.lift z ∈ Reg 𝐆 𝐗 M
  · exact tendsto_of_reg hM hG hn hs hR z.2 h0 hr hztop
  -- a massive point: there `Σ*` is `Σ`
  have hzs := lift_mem (F := F) z.2 h0
  have h1 := F.notMem_tube_of_sing hzs hr
  have hzl : F.lift z = z := (proj_of_not_tube hzs h1).symm.trans (proj_lift z.2 h0)
  rw [hzl] at h1 hzs
  let w : (Subtype.val ⁻¹' F.star : Set R) := ⟨⟨z, (star_subset hR hzs : _ ∈ R)⟩, hzs⟩
  have hO := (F.isClosed_tubes hM hG).isOpen_compl.mem_nhds h1
  obtain ⟨O', hO', δ, hδ, h2⟩ := exists_length_lower hM hG hS hn hs z.2 hO
  refine ⟨Len.mk w, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := EMetric.tendsto_atTop.1 hz (min ε (ENNReal.ofReal δ)) (lt_min hε (ENNReal.ofReal_pos.2 hδ))
  refine ⟨N, fun k hk => ?_⟩
  have hk := hN k hk
  rw [edist_comm] at hk ⊢
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_curve hk
  have g7 : ∀ t ∈ Icc (0 : ℝ) 1, g t ∉ ⋃ i, (F.D i).tube := fun t ht h3 => by
    have h4 := h2 g g1 g2 g3 0 t ht.1 (by rw [g4]; exact mem_of_mem_nhds hO') fun h5 => h5 h3
    refine absurd (h4.trans ?_) (not_le.2 (g6.trans_le (min_le_right _ _)))
    rw [Causal.Flat.localLength_add flatAt g ht.1 ht.2]; exact le_self_add
  -- stop the curve at its ends
  set p : ℝ → ℝ := fun u => (projIcc (0 : ℝ) 1 zero_le_one u : ℝ) with hp
  have hpL : LipschitzWith 1 p := LipschitzWith.projIcc zero_le_one
  have hp01 : ∀ t, p t ∈ Icc (0 : ℝ) 1 := fun t => (projIcc (0 : ℝ) 1 zero_le_one t).2
  have hak : F.proj (y k : R) = (y k : R) := proj_eq_of_not_tube (y k).2 (by
    have h3 := g7 1 (right_mem_Icc.2 zero_le_one)
    rwa [g5] at h3)
  have hp0 : p 0 = 0 := by simp only [hp, projIcc_left]
  have hp1 : p 1 = 1 := by simp only [hp, projIcc_right]
  have h3 := edist_le_of_curve_opens (star_subset hR) (x := w) (y := y k) (g := g ∘ p) (g1.comp hpL.continuous)
    (fun t => (mem_star_iff_of_not_tube (g7 _ (hp01 t))).2 (g2 _)) (fun t => (g3 (p t)).comp_lipschitz hpL)
    (by rw [comp_apply, hp0]; exact g4) (by rw [comp_apply, hp1]; exact g5.trans hak)
  refine h3.trans_lt (lt_of_eq_of_lt ?_ (g6.trans_le (min_le_left _ _)))
  refine Causal.Flat.localLength_congr flatAt fun t ht => ?_
  rw [comp_apply]
  congr 1
  simp only [hp, projIcc_of_mem zero_le_one ⟨ht.1.le, ht.2.le⟩]

include hM hG hs in
/-- **`Σ* → Σ` does not increase the distances.** -/
theorem edist_proj_le (hn : 1 ≤ n) (x y : (Subtype.val ⁻¹' F.star : Set R)) :
    edist (Len.mk (S := S) ⟨F.proj (x : R), proj_mem x.2⟩) (Len.mk (S := S) ⟨F.proj (y : R), proj_mem y.2⟩) ≤ edist (Len.mk x) (Len.mk y) := by
  refine le_of_forall_gt fun ε hε => ?_
  obtain ⟨g, h1, h2, h3, h4, h5, h6⟩ := exists_curve_opens hε
  have h7 := edist_le_of_curve (S := S) (x := ⟨F.proj (x : R), proj_mem x.2⟩) (y := ⟨F.proj (y : R), proj_mem y.2⟩) (g := fun t => F.proj (g t))
    ((continuousOn_proj hM hG).comp_continuous h1 h2) (fun t => proj_mem (h2 t)) (fun t => locLipAt_proj hM hG hn hs h1 h2 (h3 t))
    (congrArg _ h4) (congrArg _ h5)
  refine h7.trans_lt (lt_of_le_of_lt ?_ h6)
  exact lintegral_mono_ae (ae_restrict_of_ae (ae_density_proj_le hM hG hn hs h1 h2 h3))

include hM hG hS hn hs hR in
/-- **`Σ*` is complete if `Σ` is**, whatever the number of spears and their radii. -/
theorem isMetricallyComplete_star (hc : IsMetricallyComplete S) : IsMetricallyComplete (Subtype.val ⁻¹' F.star : Set R) := by
  haveI : CompleteSpace (Len S) := hc
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  let y : ℕ → (Subtype.val ⁻¹' F.star : Set R) := fun k => LocalLengthSpace.toSpace (u k)
  have h1 : CauchySeq fun k => Len.mk (S := S) ⟨F.proj (y k : R), proj_mem (y k).2⟩ := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨N, fun j hj k hk => (edist_proj_le hM hG hs hn (y j) (y k)).trans_lt (hN j hj k hk)⟩
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete h1
  have hztop : Tendsto (fun k => F.proj (y k : R)) atTop (𝓝 ((LocalLengthSpace.toSpace z : S) : M)) := ((continuous_len hM hG hS hn hs).tendsto _).comp hz
  exact tendsto_of_proj hM hG hS hn hs hR (z := LocalLengthSpace.toSpace z)
    (limit_not_sing0 hM hG hn hs (y := y) hu (LocalLengthSpace.toSpace z).2 hztop) hz

end SpearFamily

end Complete

/-! ## 12. A compact surface is complete -/

section Compact

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {n : ℕ∞}

theorem locLipAt_congr {γ γ' : ℝ → M} {t : ℝ} (h : γ =ᶠ[𝓝 t] γ') (hL : LocLipAt flatAt γ t) : LocLipAt flatAt γ' t := by
  obtain ⟨ε, hε, K, hK⟩ := hL
  have h1 : LipNear (fun s => flatAt (γ t) (γ s)) t := ⟨ε, hε, K, hK⟩
  have h2 : LipNear (fun s => flatAt (γ' t) (γ' s)) t := h1.congr (by filter_upwards [h] with s hs; rw [hs, h.self_of_nhds])
  exact h2

/-- Two curves put end to end. -/
theorem locLipAt_glue {f g : ℝ → M} {τ : ℝ} (h : f τ = g τ) (hf : ∀ t, LocLipAt flatAt f t) (hg : ∀ t, LocLipAt flatAt g t) (t : ℝ) :
    LocLipAt flatAt (fun s => if s ≤ τ then f s else g s) t := by
  rcases lt_trichotomy t τ with ht | rfl | ht
  · refine locLipAt_congr ?_ (hf t)
    filter_upwards [Iio_mem_nhds ht] with s hs using (if_pos (le_of_lt hs)).symm
  · obtain ⟨ε₁, hε₁, K₁, h₁⟩ := hf t
    obtain ⟨ε₂, hε₂, K₂, h₂⟩ := hg t
    set ε := min ε₁ ε₂
    have hε : 0 < ε := lt_min hε₁ hε₂
    refine ⟨ε, hε, max K₁ K₂, Causal.Flat.LipschitzOnWith.Icc_union_Icc (b := t) ?_ ?_ (by linarith) (by linarith)⟩
    · refine Causal.Flat.lipschitzOnWith_congr_of_eqOn (fun s hs => ?_)
        ((h₁.mono (Icc_subset_Icc (by linarith [min_le_left ε₁ ε₂]) (by linarith))).weaken (le_max_left K₁ K₂))
      simp only [if_pos hs.2, if_pos (le_refl t)]
    · refine Causal.Flat.lipschitzOnWith_congr_of_eqOn (fun s hs => ?_)
        ((h₂.mono (Icc_subset_Icc (by linarith) (by linarith [min_le_right ε₁ ε₂]))).weaken (le_max_right K₁ K₂))
      simp only [if_pos (le_refl t), h]
      rcases hs.1.eq_or_lt with h3 | h3
      · rw [← h3, if_pos le_rfl, h]
      · rw [if_neg (not_le.2 h3)]
  · refine locLipAt_congr ?_ (hg t)
    filter_upwards [Ioi_mem_nhds ht] with s hs using (if_neg (not_le.2 hs)).symm

/-- The times `1 − 2^{−j}`. -/
noncomputable def tim (j : ℕ) : ℝ := 1 - (1 / 2) ^ j

theorem tim_succ (j : ℕ) : tim (j + 1) - tim j = (1 / 2) ^ (j + 1) := by simp only [tim, pow_succ]; ring

theorem tim_mono : Monotone tim := monotone_nat_of_le_succ fun j => by
  have := tim_succ j; have : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
  linarith

theorem tim_lt (j : ℕ) : tim j < 1 := by have : (0 : ℝ) < (1 / 2) ^ j := by positivity
                                         simp only [tim]; linarith

theorem tendsto_tim : Tendsto tim atTop (𝓝 1) := by
  have := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_sub 1
  rw [sub_zero] at this; exact this

theorem exists_lt_tim {t : ℝ} (h : t < 1) : ∃ j, t < tim j := (tendsto_tim.eventually (lt_mem_nhds h)).exists

/-- **An infinite path**: points `x_j` of `S` that converge in `M` to a singular point `z` of `S`, at distances `< a_j` one from the next, are at
distance at most `∑ a_j` from `z`. -/
theorem edist_le_tsum (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
    {x : ℕ → S} {z : S} (hz : (z : M) ∉ Reg 𝐆 𝐗 M) (hx : Tendsto (fun j => (x j : M)) atTop (𝓝 (z : M))) {a : ℕ → ℝ≥0∞}
    (ha : ∀ j, edist (Len.mk (x j)) (Len.mk (x (j + 1))) < a j) (hfin : ∑' j, a j ≠ ⊤) : edist (Len.mk (x 0)) (Len.mk z) ≤ ∑' j, a j := by
  choose g g1 g2 g3 g4 g5 g6 using fun j => exists_curve (ha j)
  -- the first pieces
  let G : ℕ → ℝ → M := fun j => Nat.rec (fun _ => (x 0 : M)) (fun j c t => if t ≤ tim j then c t else g j (2 ^ (j + 1) * t + -(2 ^ (j + 1) * tim j))) j
  have hG0 : ∀ t, G 0 t = x 0 := fun t => rfl
  have hGs : ∀ j t, G (j + 1) t = if t ≤ tim j then G j t else g j (2 ^ (j + 1) * t + -(2 ^ (j + 1) * tim j)) := fun j t => rfl
  have h2 : ∀ j : ℕ, (0 : ℝ) < 2 ^ (j + 1) := fun j => by positivity
  have hend : ∀ j : ℕ, (2 : ℝ) ^ (j + 1) * tim (j + 1) + -(2 ^ (j + 1) * tim j) = 1 := fun j => by
    rw [← sub_eq_add_neg, ← mul_sub, tim_succ, ← mul_pow]; norm_num
  have hval : ∀ j, G j (tim j) = x j := fun j => by
    cases j with
    | zero => rfl
    | succ j =>
      have h3 : ¬ tim (j + 1) ≤ tim j := by have := tim_succ j; have : (0 : ℝ) < (1 / 2) ^ (j + 1) := by positivity
                                            linarith
      rw [hGs, if_neg h3, hend, g5]
  have hjoin : ∀ j, G j (tim j) = g j (2 ^ (j + 1) * tim j + -(2 ^ (j + 1) * tim j)) := fun j => by rw [hval, add_neg_cancel, g4]
  have hGc : ∀ j, Continuous (G j) := fun j => by
    induction j with
    | zero => exact continuous_const
    | succ j ih =>
      refine Continuous.if_le ih ((g1 j).comp (by fun_prop)) continuous_id continuous_const fun t ht => ?_
      rw [show t = tim j from ht]; exact hjoin j
  have hGS : ∀ j t, G j t ∈ S := fun j => by
    induction j with
    | zero => exact fun _ => (x 0).2
    | succ j ih => intro t; rw [hGs]; split_ifs; exacts [ih t, g2 j _]
  have hGL : ∀ j t, LocLipAt flatAt (G j) t := fun j => by
    induction j with
    | zero => exact fun t => Causal.Flat.locLipAt_const flatAt _ t
    | succ j ih => exact locLipAt_glue (hjoin j) ih fun t => (g3 j _).comp_affine (h2 j)
  have hGk : ∀ j k, j ≤ k → ∀ t ≤ tim j, G k t = G j t := fun j k hjk t ht => by
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hk ih => rw [hGs, if_pos (ht.trans (tim_mono hk)), ih]
  have hlen : ∀ J k, J ≤ k → localLength flatAt (G k) (tim J) (tim k) ≤ ∑' j, a (j + J) := fun J k hJk => by
    have h3 : localLength flatAt (G k) (tim J) (tim k) ≤ ∑ j ∈ Finset.range (k - J), a (j + J) := by
      induction k, hJk using Nat.le_induction with
      | base => simp [localLength]
      | succ k hk ih =>
        rw [Causal.Flat.localLength_add flatAt _ (tim_mono hk) (tim_mono (Nat.le_succ k)), show k + 1 - J = (k - J) + 1 by omega, Finset.sum_range_succ]
        refine add_le_add ((le_of_eq ?_).trans ih) ?_
        · exact Causal.Flat.localLength_congr flatAt fun t ht => by rw [hGs, if_pos ht.2.le]
        · rw [show k - J + J = k by omega]
          refine (le_of_eq ?_).trans (g6 k).le
          rw [Causal.Flat.localLength_congr flatAt (c' := fun t => g k (2 ^ (k + 1) * t + -(2 ^ (k + 1) * tim k)))
            fun t ht => by rw [hGs, if_neg (not_le.2 ht.1)], Causal.Flat.localLength_comp_affine flatAt _ (h2 k), hend, add_neg_cancel]
    exact h3.trans (ENNReal.summable.sum_le_tsum _ fun _ _ => bot_le)
  -- the infinite path
  classical
  let H : ℝ → M := fun t => if h : t < 1 then G (exists_lt_tim h).choose t else z
  have hH : ∀ t j, t < tim j → H t = G j t := fun t j ht => by
    have h3 : t < 1 := ht.trans (tim_lt j)
    simp only [H, dif_pos h3]
    have h4 := (exists_lt_tim h3).choose_spec
    rcases le_total (exists_lt_tim h3).choose j with h5 | h5
    · exact (hGk _ _ h5 t h4.le).symm
    · exact hGk _ _ h5 t ht.le
  have hH1 : ∀ t, 1 ≤ t → H t = z := fun t ht => by simp only [H, dif_neg (not_lt.2 ht)]
  have hHev : ∀ t j, t < tim j → G j =ᶠ[𝓝 t] H := fun t j ht => by
    filter_upwards [Iio_mem_nhds ht] with s hs using (hH s j hs).symm
  have hHS : ∀ t, H t ∈ S := fun t => by
    rcases lt_or_ge t 1 with h | h
    · obtain ⟨j, hj⟩ := exists_lt_tim h; rw [hH t j hj]; exact hGS j t
    · rw [hH1 t h]; exact z.2
  have hHc : Continuous H := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    rcases lt_trichotomy t 1 with h | rfl | h
    · obtain ⟨j, hj⟩ := exists_lt_tim h
      exact (hGc j).continuousAt.congr (hHev t j hj)
    · intro O hO
      rw [hH1 1 le_rfl] at hO
      obtain ⟨O', hO', ε, hε, h3⟩ := exists_length_lower hM hG hS hn hs z.2 hO
      have h4 : ∀ᶠ J in atTop, ∑' j, a (j + J) < ENNReal.ofReal ε := (ENNReal.tendsto_sum_nat_add a hfin).eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hε))
      obtain ⟨J, e1, e2⟩ := (h4.and (hx.eventually hO')).exists
      refine Filter.mem_map.2 (mem_of_superset (Ioi_mem_nhds (tim_lt J)) fun t ht => ?_)
      rcases le_or_gt 1 t with h5 | h5
      · rw [mem_preimage, hH1 t h5]; exact mem_of_mem_nhds hO
      obtain ⟨k, hk⟩ := exists_lt_tim h5
      have hJk : J ≤ k := by
        by_contra h6
        exact absurd (tim_mono (le_of_lt (not_le.1 h6))) (not_le.2 (lt_trans ht hk))
      rw [mem_preimage, hH t k hk]
      by_contra h6
      have h7 := h3 (G k) (hGc k) (hGS k) (hGL k) (tim J) t (le_of_lt ht) (by rw [hGk J k hJk _ le_rfl, hval]; exact e2) h6
      refine absurd (h7.trans ?_) (not_le.2 e1)
      refine le_trans ?_ (hlen J k hJk)
      rw [Causal.Flat.localLength_add flatAt (G k) (le_of_lt ht) hk.le]; exact le_self_add
    · refine (continuousAt_const (y := (z : M))).congr ?_
      filter_upwards [Ioi_mem_nhds h] with s hs using (hH1 s (le_of_lt hs)).symm
  have hHL : ∀ t, LocLipAt flatAt H t := fun t => by
    rcases lt_or_ge t 1 with h | h
    · obtain ⟨j, hj⟩ := exists_lt_tim h
      exact locLipAt_congr (hHev t j hj) (hGL j t)
    · exact locLipAt_of_not_mem (by rw [hH1 t h]; exact hz)
  refine (edist_le_of_curve hHc hHS hHL ?_ (hH1 1 le_rfl)).trans ?_
  · rw [hH 0 1 (by simp [tim]; norm_num), hGk 0 1 zero_le_one 0 (by simp [tim]), hG0]
  -- the length
  have h3 : ∀ k, localLength flatAt H 0 (tim k) ≤ ∑' j, a j := fun k => by
    have h4 := hlen 0 k (Nat.zero_le k)
    simp only [add_zero, show tim 0 = 0 by simp [tim]] at h4
    rwa [Causal.Flat.localLength_congr flatAt fun t ht => hH t k ht.2]
  have h5 : Ioo (0 : ℝ) 1 = ⋃ k, Ioc 0 (tim k) := by
    ext t
    simp only [mem_Ioo, mem_iUnion, mem_Ioc]
    constructor
    · rintro ⟨h6, h7⟩; obtain ⟨k, hk⟩ := exists_lt_tim h7; exact ⟨k, h6, hk.le⟩
    · rintro ⟨k, h6, h7⟩; exact ⟨h6, h7.trans_lt (tim_lt k)⟩
  unfold localLength at h3 ⊢
  rw [setLIntegral_congr Ioo_ae_eq_Ioc.symm, h5, setLIntegral_iUnion_of_directed _ (monotone_nat_of_le_succ fun k => Ioc_subset_Ioc_right (tim_mono (Nat.le_succ k))).directed_le]
  exact iSup_le h3

/-- **A Cauchy sequence for the length that has a subsequence convergent in `M` converges for the length.** -/
theorem tendsto_len_of_subseq (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
    {x : ℕ → S} (hu : CauchySeq fun k => Len.mk (x k)) {z : S} {φ : ℕ → ℕ} (hφ : StrictMono φ) (hx : Tendsto (fun k => x (φ k)) atTop (𝓝 z)) :
    Tendsto (fun k => Len.mk (x k)) atTop (𝓝 (Len.mk z)) := by
  by_cases hz : (z : M) ∈ Reg 𝐆 𝐗 M
  · refine tendsto_nhds_of_cauchySeq_of_subseq hu hφ.tendsto_atTop (EMetric.tendsto_atTop.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hx.eventually (eventually_edist_lt hn (hs z z.2 hz) hε))
    exact ⟨N, fun k hk => by rw [comp_apply, edist_comm]; exact hN k hk⟩
  refine EMetric.tendsto_atTop.2 fun ε hε => ?_
  -- a fast subsequence
  obtain ⟨ε', hε', hε'ε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have hε'0 : (0 : ℝ≥0) < ε' := by exact_mod_cast hε'
  let a : ℕ → ℝ≥0∞ := fun j => (ε' : ℝ≥0∞) / 2 * 2⁻¹ ^ (j + 1)
  have ha0 : ∀ j, 0 < a j := fun j => ENNReal.mul_pos (ENNReal.div_pos (by exact_mod_cast hε'0.ne') (by norm_num)).ne' (by simp)
  have hasum : ∑' j, a j = (ε' : ℝ≥0∞) / 2 := by
    simp only [a]
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  choose N hN using fun j => EMetric.cauchySeq_iff.1 hu (a j) (ha0 j)
  obtain ⟨ψ, hψ, hψN⟩ : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, N j ≤ φ (ψ j) := by
    obtain ⟨ψ, h1, h2⟩ := extraction_forall_of_eventually (P := fun j k => N j ≤ φ k) fun j => hφ.tendsto_atTop.eventually_ge_atTop (N j)
    exact ⟨ψ, h1, h2⟩
  have h1 := edist_le_tsum hM hG hS hn hs (x := fun j => x (φ (ψ j))) hz ((continuous_subtype_val.tendsto _).comp (hx.comp hψ.tendsto_atTop)) (a := a)
    (fun j => hN j _ (hψN j) _ ((hψN j).trans (hφ.monotone (hψ.monotone (Nat.le_succ j))))) (by rw [hasum]; exact ENNReal.div_ne_top ENNReal.coe_ne_top (by norm_num))
  refine ⟨N 0, fun k hk => ?_⟩
  have h2 := hN 0 k hk _ (hψN 0)
  have h3 : a 0 ≤ (ε' : ℝ≥0∞) / 2 := by rw [← hasum]; exact ENNReal.le_tsum 0
  calc edist (Len.mk (x k)) (Len.mk z) ≤ edist (Len.mk (x k)) (Len.mk (x (φ (ψ 0)))) + edist (Len.mk (x (φ (ψ 0)))) (Len.mk z) := edist_triangle _ _ _
    _ ≤ (ε' : ℝ≥0∞) / 2 + (ε' : ℝ≥0∞) / 2 := add_le_add (h2.le.trans h3) (h1.trans hasum.le)
    _ = ε' := ENNReal.add_halves _
    _ < ε := hε'ε

/-- **A compact space-like Cauchy surface is metrically complete**, whatever its singular points. -/
theorem isMetricallyComplete_of_isCompact (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
    (hK : IsCompact S) : IsMetricallyComplete S := by
  haveI := hM.secondCountable
  haveI := isCompact_iff_compactSpace.1 hK
  refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
  obtain ⟨z, φ, hφ, hz⟩ := CompactSpace.tendsto_subseq fun k => (LocalLengthSpace.toSpace (u k) : S)
  exact ⟨Len.mk z, tendsto_len_of_subseq hM hG hS hn hs (x := fun k => LocalLengthSpace.toSpace (u k)) hu hφ hz⟩

end Compact

/-! ## 13. The definitions of l.227, and the theorem -/

section Main

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

/-- **A smooth space-like Cauchy surface** (l.227), smooth and space-like at its regular points; nothing is asked at a singular point, where the text has
« smooth » too (l.395). -/
structure IsSmoothCauchySurface (C : Causal.Causality M) (S : Set M) : Prop where
  cauchy : C.IsCauchySurface S
  spacelike : IsSpacelikeSurface ⊤ S

/-- **« there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is compact »** (l.227). -/
def IsCauchyCompact (C : Causal.Causality M) : Prop := ∃ S : Set M, IsSmoothCauchySurface C S ∧ IsCompact S

/-- **« there exists a smooth spacelike Cauchy-surface `Σ` in `M` which is […] metrically complete »** (l.227). -/
def IsCauchyComplete (C : Causal.Causality M) : Prop := ∃ S : Set M, IsSmoothCauchySurface C S ∧ IsMetricallyComplete S

/-- It implies the weak form of `GX/BTZ/EGeZeroAbsMax.lean`, of the same name, where the surface is any compact Cauchy surface. -/
theorem IsCauchyCompact.weak (h : IsCauchyCompact C) : EGeZeroAbsMax.IsCauchyCompact C := h.imp fun _ h => ⟨h.1.cauchy, h.2⟩

/-- In a globally hyperbolic manifold a compact smooth space-like Cauchy surface is metrically complete. -/
theorem IsSmoothCauchySurface.isMetricallyComplete (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (hK : IsCompact S) :
    IsMetricallyComplete S := isMetricallyComplete_of_isCompact hM hG hS.cauchy le_top hS.spacelike hK

/-- A globally hyperbolic Cauchy-compact manifold is Cauchy-complete, by the same surface. -/
theorem IsCauchyCompact.isCauchyComplete (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (h : IsCauchyCompact C) : IsCauchyComplete C := by
  obtain ⟨S, hS, hK⟩ := h
  exact ⟨S, hS, hS.isMetricallyComplete hM hG hK⟩

/-- **The length is a distance on a smooth space-like Cauchy surface**, and its topology is at least as fine as that of `M`. -/
theorem IsSmoothCauchySurface.eq_of_edist (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) {x y : S}
    (h : edist (Len.mk x) (Len.mk y) = 0) : x = y := by
  haveI := hM.t2
  have h1 : Inseparable (Len.mk x) (Len.mk y) := EMetric.inseparable_iff.2 h
  exact Subtype.ext ((h1.map (continuous_len hM hG hS.cauchy le_top hS.spacelike)).eq)

/-- **`Σ*` is a smooth space-like Cauchy surface of `reg_{>0}(M)`**, complete if `Σ` is. Any locally finite family of disjoint spears that covers
`Σ ∩ sing₀(M)`, finite or infinite, with any radii `ρ_i` of the cusps. -/
theorem SpearFamily.isSmoothCauchySurface_star (F : SpearFamily.{u, w} S) (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S)
    {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    IsSmoothCauchySurface (openCausality C O) (Subtype.val ⁻¹' F.star : Set O) ∧
      (IsMetricallyComplete S → IsMetricallyComplete (Subtype.val ⁻¹' F.star : Set O)) := by
  have hO' : (O : Set M) = (singType M 0)ᶜ := hO.trans (regType_pos_eq hM.isEManifold)
  exact ⟨⟨(isCauchySurfaceOn_star hM hG hS.cauchy (fun i => (F.D i).heightIncr_Tc (n := ⊤) le_top hS.spacelike) hO').toSubtype,
    (F.isSpacelikeSurface_star hM hG le_top hS.spacelike).comap le_top (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal⟩,
    fun hc => isMetricallyComplete_star hM hG hS.cauchy le_top hS.spacelike hO' hc⟩

/-- The cusp goes up to `+∞` along the axis. -/
theorem GraphSpear.tendsto_Tc (D : GraphSpear S) : Tendsto D.Tc (𝓝[≠] 0) atTop := by
  have h0 : ContinuousAt D.T 0 := D.continuousAt_T (by simpa using D.R_pos)
  have h1 : Tendsto (fun z : ℂ => ‖z‖) (𝓝[≠] 0) (𝓝[>] 0) := tendsto_norm_nhdsNE_zero
  exact (h0.tendsto.mono_left nhdsWithin_le_nhds).add_atTop ((BTZCuspCap.tendsto_cuspG D.ρ_pos).comp h1)

/-! ### The spears of l.611 -/

open EGeZeroSpears (IsSingIso spear pull co)

/-- **`S` is a graph in the spear neighbourhood `U`**: the conclusion of `lem:add_BTZ_param` (l.685–691) for one isomorphism `φ : U → V` as in the
definition of a spear neighbourhood (`GX.EGeZeroSpears.IsSpearNbhd.iso`): `φ(S ∩ U)` is the graph of a function on the closed disc, in the shaft, that is
strictly above the head. Only its continuity is asked; for a smooth `S` it is smooth off the centre (`GraphSpear.contDiffAt_T`). -/
def IsGraphIn (S : Set M) (R : ℝ) (U : Set M) : Prop :=
  0 < R ∧ ∃ (v : ℝ) (φ : U ≃ₜ spear v R) (T : ℂ → ℝ), IsSingIso φ ∧ frontier U = pull φ (EGeZeroSpears.head v R ∪ EGeZeroSpears.shaft v R) ∧
    ContinuousOn T (Metric.closedBall 0 R) ∧ (∀ z : ℂ, ‖z‖ ≤ R → v + ‖z‖ / 2 < T z) ∧
    ∀ x : spear v R, (φ.symm x : M) ∈ S ↔ (co x).1 = T (co x).2

/-- A spear neighbourhood in which `S` is a graph contains a `GraphSpear` a little smaller, with a cusp of radius as small as wanted. -/
theorem IsGraphIn.exists_graphSpear (hM : IsSpacetime C) {R : ℝ} {U : Set M} (h : IsGraphIn S R U) {r : ℝ} (hr : 0 < r) :
    ∃ D : GraphSpear S, D.body ⊆ U ∧ S ∩ singType M 0 ∩ interior U ⊆ D.body ∧ D.ρ ≤ r := by
  haveI : LocallyConnectedSpace M := hM.isEManifold.locallyConnectedSpace
  obtain ⟨hR, v, φ, T, hφ, hfr, hT, hab, hgr⟩ := h
  obtain ⟨-, hint⟩ := (EGeZeroSpears.frontier_eq_iff hR φ).1 hfr
  obtain ⟨e, he, hs, ht, h1, h2⟩ := EGeZeroSpears.exists_chart hR hφ hint
  have hR2 : 0 < R / 2 := by linarith
  -- a vertex a little higher
  obtain ⟨v', hv', hv'T⟩ : ∃ v' > v, ∀ z : ℂ, ‖z‖ ≤ R / 2 → v' + ‖z‖ / 2 < T z := by
    have hc : ContinuousOn (fun z : ℂ => T z - ‖z‖ / 2 - v) (Metric.closedBall 0 (R / 2)) :=
      ((hT.mono (Metric.closedBall_subset_closedBall (by linarith))).sub (by fun_prop)).sub continuousOn_const
    obtain ⟨m, hm, hmle⟩ := (isCompact_closedBall (0 : ℂ) (R / 2)).exists_forall_le' hc (a := 0) fun z hz => by
      have := hab z (by have := mem_closedBall_zero_iff.1 hz; linarith); linarith
    refine ⟨v + m / 2, by linarith, fun z hz => ?_⟩
    have := hmle z (mem_closedBall_zero_iff.2 hz)
    linarith
  have hsub : ∀ x ∈ E0Spear.spear v' (R / 2), co.symm x ∈ interior (spear v R) := fun x hx => by
    rw [EGeZeroSpears.interior_spear hR]
    have e1 : v' ≤ E0.fcoord x := hx.1
    have e2 : E0.rad x ≤ R / 2 := hx.2
    simp only [E0.fcoord] at e1
    show E0.rad (co (co.symm x)) < 2 * ((co (co.symm x)).1 - v) ∧ E0.rad (co (co.symm x)) < R
    rw [co.apply_symm_apply]
    exact ⟨by linarith, by linarith⟩
  have hsymm : ∀ x (hx : x ∈ E0Spear.spear v' (R / 2)), e.symm x = φ.symm ⟨co.symm x, interior_subset (hsub x hx)⟩ := fun x hx => by
    have := h2 ⟨co.symm x, interior_subset (hsub x hx)⟩ (hsub x hx)
    rwa [co.apply_symm_apply] at this
  let D : GraphSpear S :=
    { e := e, v := v', R := R / 2, ρ := min r (R / 4), T := T, isEChart := he
      ρ_pos := lt_min hr (by linarith)
      ρ_lt := (min_le_right _ _).trans_lt (by linarith)
      subset := fun x hx => by rw [ht]; exact hsub x hx
      cont := hT.mono (Metric.closedBall_subset_closedBall (by linarith))
      above := hv'T
      graph := fun x hx => by rw [hsymm x hx, hgr]; rw [co.apply_symm_apply] }
  refine ⟨D, ?_, ?_, min_le_left _ _⟩
  · rintro _ ⟨x, hx, rfl⟩
    show e.symm x ∈ U
    rw [hsymm x hx]; exact (φ.symm _).2
  · rintro y ⟨⟨hy, hy0⟩, hin⟩
    -- a BTZ point of `S` in `U` is `(T 0, 0)`
    have hyU := interior_subset hin
    set x : E0 := co (φ ⟨y, hyU⟩) with hx
    have hφy : (φ.symm (φ ⟨y, hyU⟩) : M) = y := by rw [φ.symm_apply_apply]
    have h3 : x.1 = T x.2 := by rw [hx, ← hgr, hφy]; exact hy
    have h5 : e y = x := h1 y hyU hin
    have hye : y ∈ e.source := by rw [hs]; exact hin
    have h6 : x.2 = 0 := by rw [← h5]; exact (he.mem_sing_iff EGeZeroSpears.none_ne_twoPi hye).1 hy0.1
    refine ⟨x, ⟨?_, ?_⟩, by rw [← h5]; exact e.left_inv hye⟩
    · have := hv'T 0 (by simpa using hR2.le)
      simp only [E0.fcoord, E0.rad, h6, norm_zero, h3]
      simp only [norm_zero] at this
      show v' ≤ _
      linarith
    · simp only [E0.rad, h6, norm_zero]; exact hR2.le

/-- **The surface `Σ*`, from spear neighbourhoods**: `M` globally hyperbolic, `Σ` a smooth space-like Cauchy surface that is complete or compact, and a
locally finite family of disjoint spear neighbourhoods, in each of which `Σ` is a graph, whose interiors cover `Σ ∩ sing₀(M)`. Then `reg_{>0}(M)` has a
smooth space-like complete Cauchy surface, equal to `Σ` out of the spears, and near each of its singular points. Finitely many spears or not. -/
theorem exists_star (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (hc : IsMetricallyComplete S ∨ IsCompact S)
    {ι : Type w} {U : ι → Set M} {R : ι → ℝ} (hU : ∀ i, IsGraphIn S (R i) (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hl : LocallyFinite U)
    (hcov : S ∩ singType M 0 ⊆ ⋃ i, interior (U i)) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    ∃ S' : Set O, IsSmoothCauchySurface (openCausality C O) S' ∧ IsMetricallyComplete S' ∧ (∀ y : O, (y : M) ∉ ⋃ i, U i → (y ∈ S' ↔ (y : M) ∈ S)) ∧
      ∀ y ∈ S', (y : M) ∈ Sing 𝐆 𝐗 M → ∀ᶠ z : O in 𝓝 y, z ∈ S' ↔ (z : M) ∈ S := by
  choose D hD hDc _ using fun i => (hU i).exists_graphSpear hM one_pos
  let F : SpearFamily.{u, w} S :=
    { ι := ι, D := D
      disjoint := fun i j hij => (hd hij).mono (hD i) (hD j)
      locallyFinite := hl.subset hD
      covers := fun y hy => by
        obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hy)
        exact mem_iUnion.2 ⟨i, hDc i ⟨hy, hi⟩⟩ }
  obtain ⟨h1, h2⟩ := F.isSmoothCauchySurface_star hM hG hS hO
  refine ⟨_, h1, h2 (hc.elim id (hS.isMetricallyComplete hM hG)), fun y hy => SpearFamily.mem_star_iff_of_not_tube fun h => hy ?_,
    fun y hy hs => continuous_subtype_val.continuousAt.eventually (F.eventually_star_iff_of_sing hM hG hy hs)⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨i, hD i ((D i).tube_subset hi)⟩

/-- **`reg_{>0}(M)` is Cauchy-complete**, as an `𝔼_{>0}`-manifold and a globally hyperbolic one. -/
theorem isCauchyComplete_reg (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (hc : IsMetricallyComplete S ∨ IsCompact S)
    {ι : Type w} {U : ι → Set M} {R : ι → ℝ} (hU : ∀ i, IsGraphIn S (R i) (U i)) (hd : Pairwise fun i j => Disjoint (U i) (U j)) (hl : LocallyFinite U)
    (hcov : S ∩ singType M 0 ⊆ ⋃ i, interior (U i)) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    IsSpacetime (openCausality C O) ∧ (openCausality C O).GloballyHyperbolic ∧ BTZType.IsEManifold O {β | 0 < β} ∧ IsCauchyComplete (openCausality C O) := by
  obtain ⟨h1, h2, h3, -⟩ := btzrem_reg_GH hM hG hO
  obtain ⟨S', h4, h5, -⟩ := exists_star hM hG hS hc hU hd hl hcov hO
  exact ⟨h2, h1, h3, S', h4, h5⟩

end Main

/-! ## 14. `𝔼₀`-manifolds: the spears are there, infinitely many or not -/

section EZero

open E0Class E0CBG E0Spear E0Surgery

attribute [local instance] e0YStr
attribute [local instance] btzE0Structure

/-- An a.e. isomorphism chart into `𝔼₀`, in the printed coordinates. -/
theorem isEChart_of_isAEChart {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {a : AIdx} {e : OpenPartialHomeomorph M (EAll a)}
    (he : Causal.IsAEChart 𝐆 𝐗 e) : IsEChart a (e.transHomeomorph (eCoord a)) := by
  set U : Opens M := ⟨e.source, e.open_source⟩
  set V : Opens (EAll a) := ⟨e.target, e.open_target⟩
  set φ : U ≃ₜ V := e.toHomeomorphSourceTarget
  have hφ := Causal.isAEMorphism_of_isAEChart he φ rfl fun _ => rfl
  rw [← causalStr_opens, ← causalStr_opens, ← isAEMorphism_iff_causal] at hφ
  haveI : LocallyConnectedSpace U := φ.isOpenEmbedding.locallyConnectedSpace
  have h1 := (isAEMorphism_opensSingular_val V).comp hφ
  have h2 : (fun y : U => (eCoord a).symm (e.transHomeomorph (eCoord a) y)) = Subtype.val ∘ φ := by
    funext y; exact (eCoord a).symm_apply_apply _
  show IsAEMorphism 𝐆 𝐗 (fun y : U => (eCoord a).symm (e.transHomeomorph (eCoord a) y))
  rw [h2]; exact h1

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

/-- A chart of the charted class, an injective morphism `ψ` on an open `W ⊆ Y`, as a chart into `𝔼₀` in the printed coordinates. -/
theorem exists_isEChart_of_isE0Mor [ChartedSpace E0Y M] (hM : IsSame M) [Nonempty M] {W : Set E0Y} {ψ : E0Y → M} (hW : IsOpen W) (hψ : IsE0Mor ψ W) (hi : InjOn ψ W) :
    ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart none e ∧ ∀ x : E0, E0.paperInY x ∈ W → x ∈ e.target ∧ e.symm x = ψ (E0.paperInY x) := by
  haveI : Nonempty E0Y := ⟨E0.paperInY (0, 0)⟩
  obtain ⟨h, h1, rfl, h2⟩ := (isE0Mor_injOn_iff isSame_e0Y hM hW).1 ⟨hψ, hi⟩
  refine ⟨_, isEChart_of_isAEChart ((isIsoChart_iff.1 h1).symm.trans isAEChart_e0Inr.symm), fun x hx => ?_⟩
  have h3 : E0.paperInY x = e0Inr ((eCoord none).symm x) := rfl
  rw [h3] at hx ⊢
  refine ⟨⟨?_, ?_⟩, (h2 hx).symm⟩
  · show (eCoord none).symm x ∈ e0Inr.source
    simp only [e0Inr, IsOpenEmbedding.toOpenPartialHomeomorph_source]; trivial
  · exact hx

/-- **The trace of a smooth space-like surface on the rim of a spear is `C¹`**: the condition under which `GX/BTZ/SpearFamily.lean` finds the spears. -/
theorem rimC1_of_isSpacelikeSurface [ConnectedSpace M] [ChartedSpace E0Y M] [HasGroupoid M e0Groupoid] (hM : IsSame M) {n : ℕ∞} (hn : 1 ≤ n) (hS : IsSpacelikeSurface n S) : RimC1 M S := by
  intro R v W ψ τS hR hW hsub hψ hi hc hab hgr
  haveI : Nonempty M := inferInstance
  obtain ⟨e, he, hex⟩ := exists_isEChart_of_isE0Mor hM hW hψ hi
  have hmem : ∀ x ∈ E0Spear.spear v R, x ∈ e.target ∧ e.symm x = ψ (E0.paperInY x) := fun x hx => hex x (hsub ⟨x, hx, rfl⟩)
  have hgm : ∀ z : ℂ, ‖z‖ ≤ R → ((τS z, z) : E0) ∈ E0Spear.spear v R := fun z hz =>
    ⟨by have := hab z hz; simp only [E0.fcoord, E0.rad]; linarith, hz⟩
  have hgS : ∀ z : ℂ, ‖z‖ ≤ R → e.symm (τS z, z) ∈ S := fun z hz => by
    rw [(hmem _ (hgm z hz)).2]; exact (hgr _ (hgm z hz)).2 rfl
  have hrim : ∀ θ : ℝ, ‖(R : ℂ) * Complex.exp (θ * Complex.I)‖ = R := fun θ => norm_rimPoint hR.le θ
  refine contDiff_iff_contDiffAt.2 fun θ => ?_
  set z₀ : ℂ := (R : ℂ) * Complex.exp (θ * Complex.I) with hz₀
  have h0 : z₀ ≠ 0 := norm_pos_iff.1 (by rw [hrim]; exact hR)
  have hzR : ‖z₀‖ ≤ R := (hrim θ).le
  have ht := (hmem _ (hgm z₀ hzR)).1
  have hreg : e.symm (τS z₀, z₀) ∈ Reg 𝐆 𝐗 M := by
    by_contra h
    have := (he.mem_sing_iff EGeZeroSpears.none_ne_twoPi (e.map_target ht)).1 h
    rw [e.right_inv ht] at this; exact h0 this
  obtain ⟨T', hT', hTT'⟩ := exists_contDiffAt_of_graph hn he h0 (hc z₀ (by simpa using hzR)) ht (ds2_none_vertical (p := (τS z₀, z₀)) h0).le
    (hS _ (hgS z₀ hzR) hreg) (hgS z₀ hzR) (by filter_upwards [self_mem_nhdsWithin] with z hz using hgS z (by simpa using hz))
  have hγ : ContDiff ℝ 1 fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I) := contDiff_const.mul ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp)
  have hT1 : ContDiffAt ℝ 1 T' ((fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I)) θ) := hT'.of_le (by exact_mod_cast hn)
  refine (hT1.comp θ hγ.contDiffAt).congr_of_eventuallyEq ?_
  have h2 : Tendsto (fun t : ℝ => (R : ℂ) * Complex.exp (t * Complex.I)) (𝓝 θ) (𝓝[Metric.closedBall 0 R] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨hγ.continuous.tendsto θ, Eventually.of_forall fun t => by simpa using (hrim t).le⟩
  filter_upwards [h2.eventually hTT'] with t ht' using ht'

variable [ConnectedSpace M]

/-- **The spears exist**: in a Cauchy-maximal globally hyperbolic `𝔼₀`-manifold every smooth space-like Cauchy surface has a locally finite family of
disjoint spears that covers its BTZ points, finitely many or not. -/
theorem exists_spearFamily_e0 (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) {A : Set ℝ} (hA : (0 : ℝ) ∈ A)
    (hmax : IsCauchyMaximal C A) (hS : IsSmoothCauchySurface C S) : Nonempty (SpearFamily.{0, 0} S) := by
  haveI := hC.t2; haveI := hC.secondCountable
  letI := e0ChartedSpace hM
  have h := isSame_e0ChartedSpace hM
  haveI := h.hasGroupoid
  have hmax' := (h.isCauchyMaximal_iff hC hA).1 hmax
  obtain ⟨-, -, rfl⟩ := h.isSpacetime_iff.1 hC
  obtain ⟨Dat⟩ := E0SpearFamily.exists_lfSurgeryData_of_rimC1 hG hS.cauchy (rimC1_of_isSpacelikeSurface h (n := ⊤) le_top hS.spacelike) hmax'
  haveI : Nonempty M := inferInstance
  choose e he hex using fun i => exists_isEChart_of_isE0Mor h (Dat.D i).isOpen (Dat.D i).mor (Dat.D i).inj
  have hmem : ∀ i, ∀ x ∈ E0Spear.spear (Dat.D i).v (Dat.D i).R, x ∈ (e i).target ∧ (e i).symm x = (Dat.D i).ψ (E0.paperInY x) :=
    fun i x hx => hex i x ((Dat.D i).spear_sub ⟨x, hx, rfl⟩)
  let D : Dat.ι → GraphSpear S := fun i =>
    { e := e i, v := (Dat.D i).v, R := (Dat.D i).R, ρ := (Dat.D i).R / 2, T := (Dat.D i).τS, isEChart := he i
      ρ_pos := half_pos (Dat.D i).pos
      ρ_lt := half_lt_self (Dat.D i).pos
      subset := fun x hx => (hmem i x hx).1
      cont := (Dat.D i).continuousOn
      above := fun z hz => by have := (Dat.D i).shaft z hz; linarith
      graph := fun x hx => by rw [(hmem i x hx).2]; exact (Dat.D i).graph x hx }
  have hbody : ∀ i, (D i).body = (Dat.D i).spearSet := fun i => by
    show (e i).symm '' _ = (Dat.D i).ψ '' (E0.paperInY '' _)
    rw [image_image]
    exact image_congr fun x hx => (hmem i x hx).2
  refine ⟨⟨Dat.ι, D, fun i j hij => ?_, ?_, fun y hy => ?_⟩⟩
  · show Disjoint (D i).body (D j).body
    rw [hbody, hbody]; exact Dat.disjoint hij
  · simp only [hbody]; exact Dat.locallyFinite
  · rw [h.singType_eq] at hy
    set i := Dat.pt.symm ⟨y, hy⟩ with hi
    obtain ⟨t, ht, hyt⟩ := Dat.pt_ray i
    rw [hi, Equiv.apply_symm_apply] at hyt
    refine mem_iUnion.2 ⟨i, ?_⟩
    rw [hbody]
    refine ⟨_, ⟨((Dat.D i).v + t, 0), E0Spear.axis_mem_spear (Dat.D i).pos.le (by linarith), rfl⟩, hyt.symm⟩

/-- **The regular part of a Cauchy-maximal `𝔼₀`-manifold is Cauchy-complete, in the sense of l.227**, as soon as `M` is Cauchy-complete or Cauchy-compact in
that sense; the surface is smooth, the BTZ lines may be infinitely many, and no spear is given. -/
theorem isCauchyComplete_reg_e0 (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) {A : Set ℝ} (hA : (0 : ℝ) ∈ A)
    (hmax : IsCauchyMaximal C A) (h : IsCauchyComplete C ∨ IsCauchyCompact C) :
    IsSpacetime (openCausality C (regOpens M)) ∧ (openCausality C (regOpens M)).GloballyHyperbolic ∧ IsCauchyComplete (openCausality C (regOpens M)) := by
  have hO : ((regOpens M : Opens M) : Set M) = regType M {β | 0 < β} := by
    rw [regType_pos_eq hC.isEManifold]
    ext x
    show x ∈ Reg 𝐆 𝐗 M ↔ ¬ x ∈ singType M 0
    constructor
    · exact fun h1 h2 => h2.1 h1
    · intro h1
      by_contra h2
      obtain ⟨β, hβ, h3⟩ := hM x h2
      exact h1 ⟨h2, (show β = 0 from hβ) ▸ h3⟩
  obtain ⟨S, hS, hc⟩ := h.elim id fun h => h.isCauchyComplete hC hG
  obtain ⟨F⟩ := exists_spearFamily_e0 hC hM hG hA hmax hS
  obtain ⟨h1, h2⟩ := F.isSmoothCauchySurface_star hC hG hS hO
  obtain ⟨h3, h4, -, -⟩ := btzrem_reg_GH hC hG hO
  exact ⟨h4, h3, _, h1, h2 hc⟩

end EZero

/-! ## 15. The flat sense: `Causal.Flat.IsCauchyComplete` -/

section Flat

open E0Class

/-- The kernel being space-like, the differential has a sign on the future cone. -/
theorem pos_or_neg_on_cone {D : 𝐗 →L[ℝ] ℝ} (h : ∀ w : 𝐗, w ≠ 0 → D w = 0 → 0 < 𝐪 w) :
    (∀ w : 𝐗, w ≠ 0 → Causal.Flat.IsFutureCausal w → 0 < D w) ∨ ∀ w : 𝐗, w ≠ 0 → Causal.Flat.IsFutureCausal w → 0 < (-D) w := by
  set e : 𝐗 := ((1 : ℝ), 0) with he
  have hne : ∀ w : 𝐗, w ≠ 0 → Causal.Flat.IsFutureCausal w → D w ≠ 0 := fun w h0 hw hD => absurd (h w h0 hD) (not_lt.2 hw.2)
  have hecone : Causal.Flat.IsFutureCausal e := by constructor <;> simp [he, Causal.Flat.minkQ]
  have hen : e ≠ 0 := by simp [he]
  -- the segment from `w` to `e` stays in the cone
  have key : ∀ w : 𝐗, w ≠ 0 → Causal.Flat.IsFutureCausal w → 0 < D w * D e := by
    intro w h0 hw
    have hw1 : 0 < w.1 := by
      rcases hw.1.eq_or_lt with h1 | h1
      · exfalso; apply h0
        have h2 := hw.2
        simp only [Causal.Flat.minkQ, ← h1] at h2
        have h3 : ‖w.2‖ ^ 2 ≤ 0 := by linarith
        exact Prod.ext h1.symm (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h3 (sq_nonneg _))))
      · exact h1
    have hwq : ‖w.2‖ ≤ w.1 := by
      have h2 := hw.2
      simp only [Causal.Flat.minkQ] at h2
      exact le_of_sq_le_sq (by linarith) hw1.le
    have hseg : ∀ s ∈ Icc (0 : ℝ) 1, (1 - s) • w + s • e ≠ 0 ∧ Causal.Flat.IsFutureCausal ((1 - s) • w + s • e) := by
      intro s hs
      have e1 : ((1 - s) • w + s • e).1 = (1 - s) * w.1 + s := by simp [he]
      have e2 : ((1 - s) • w + s • e).2 = (1 - s) • w.2 := by simp [he]
      have e3 : 0 < (1 - s) * w.1 + s := by
        rcases hs.1.eq_or_lt with h1 | h1
        · rw [← h1]; simpa using hw1
        · have := mul_nonneg (sub_nonneg.2 hs.2) hw1.le; linarith
      refine ⟨fun h1 => ?_, ?_, ?_⟩
      · have := congrArg Prod.fst h1; rw [e1] at this; exact e3.ne' this
      · rw [e1]; exact e3.le
      · simp only [Causal.Flat.minkQ]
        rw [e1, e2, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hs.2)]
        have h4 : (1 - s) * ‖w.2‖ ≤ (1 - s) * w.1 + s := by
          have := mul_le_mul_of_nonneg_left hwq (sub_nonneg.2 hs.2); linarith [hs.1]
        have h5 := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 hs.2) (norm_nonneg w.2)) h4 2
        linarith
    by_contra hneg
    push Not at hneg
    have hcont : ContinuousOn (fun s : ℝ => D ((1 - s) • w + s • e) * D e) (Icc 0 1) := by fun_prop
    have he2 : 0 < D e * D e := mul_self_pos.2 (hne e hen hecone)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc zero_le_one hcont (show (0 : ℝ) ∈ Icc _ _ from ⟨by simpa using hneg, by simpa using he2.le⟩)
    obtain ⟨h1, h2⟩ := hseg s hs
    rcases mul_eq_zero.1 hs0 with h3 | h3
    · exact hne _ h1 h2 h3
    · exact hne _ hen hecone h3
  rcases (hne e hen hecone).lt_or_gt with h1 | h1
  · right; intro w h0 hw
    have := key w h0 hw
    show 0 < -(D w)
    nlinarith
  · left; intro w h0 hw
    have := key w h0 hw
    exact pos_of_mul_pos_left this h1.le

section Charted

variable {N : Type u} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [ChartedSpace 𝐗 N] {S : Set N}

/-- A `C¹` space-like surface is space-like Lipschitz in the flat charts. -/
theorem isSpacelikeLipschitz_of (hA : ∀ x : N, chartAt 𝐗 x ∈ aeAtlas 𝐆 𝐗 N) {n : ℕ∞} (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S) : Causal.Flat.IsSpacelikeLipschitz 2 S := by
  refine Causal.Flat.Cla.isSpacelikeLipschitz_of_locally_coneIncreasing fun x hx => ?_
  obtain ⟨c, hc, hxc, F, hF, hF', hSF⟩ := hs x hx (mem_support.2 ⟨_, hA x, mem_chart_source 𝐗 x⟩)
  obtain ⟨g, hg⟩ := EGeZeroSpears.eventually_chart_eq (hA x) hc (mem_chart_source 𝐗 x) hxc
  set χ := chartAt 𝐗 x with hχ
  set p := χ x with hp
  have hk := diffeoAt_smul g p
  have hgp : g • p = c x := hg.self_of_nhds.symm
  have hF1 : ContDiffAt ℝ 1 (fun q => F (g • q)) p := by
    have h1 : ContDiffAt ℝ 1 F (g • p) := by rw [hgp]; exact hF.of_le (by exact_mod_cast hn)
    exact h1.comp p (hk.1.of_le (by simp))
  have hker : ∀ w : 𝐗, w ≠ 0 → fderiv ℝ (fun q => F (g • q)) p w = 0 → 0 < 𝐪 w := fun w hw hw0 => by
    have h1 : HasFDerivAt F (fderiv ℝ F (c x)) (g • p) := by rw [hgp]; exact (hF.differentiableAt (ne_zero_of_one_le hn)).hasFDerivAt
    have h2 : HasFDerivAt (fun q => F (g • q)) _ p := h1.comp p (hk.1.differentiableAt (by simp)).hasFDerivAt
    rw [h2.fderiv] at hw0
    rw [← minkQ_fderiv_smul g p w]
    refine hF' _ (fun h => hw ?_) hw0
    obtain ⟨-, L, hL⟩ := hk
    rw [hL.fderiv] at h
    exact L.injective (h.trans (map_zero _).symm)
  have hSF' : ∀ᶠ q in 𝓝 p, q ∈ χ.target ∧ (χ.symm q ∈ S ↔ F (g • q) = 0) := by
    have hT : Tendsto χ.symm (𝓝 p) (𝓝 x) := by
      have := χ.continuousAt_symm (χ.map_source (mem_chart_source 𝐗 x)); rwa [ContinuousAt, χ.left_inv (mem_chart_source 𝐗 x)] at this
    filter_upwards [χ.open_target.mem_nhds (χ.map_source (mem_chart_source 𝐗 x)), hT.eventually hSF, hT.eventually hg] with q e1 e2 e3
    refine ⟨e1, ?_⟩
    rw [e2, e3, χ.right_inv e1]
  -- a function that increases along the cone
  obtain ⟨f, hf, hfpos, hf0⟩ : ∃ f : 𝐗 → ℝ, ContDiffAt ℝ 1 f p ∧ (∀ w : 𝐗, w ≠ 0 → Causal.Flat.IsFutureCausal w → 0 < fderiv ℝ f p w) ∧
      ∀ q, f q = 0 ↔ F (g • q) = 0 := by
    rcases pos_or_neg_on_cone hker with h1 | h1
    · exact ⟨_, hF1, h1, fun q => Iff.rfl⟩
    · refine ⟨fun q => -F (g • q), hF1.neg, fun w h0 hw => ?_, fun q => neg_eq_zero⟩
      rw [show fderiv ℝ (fun q => -F (g • q)) p = -fderiv ℝ (fun q => F (g • q)) p from fderiv_neg]
      exact h1 w h0 hw
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨U, hUsub, hUo, hpU⟩ := mem_nhds_iff.1 (inter_mem (by simpa using hu) hSF')
  obtain ⟨ε, hε, k, hk0, hk1, hball, hinc⟩ := E0Surgery.exists_ball_isConeIncreasingOn hUo (hfu.mono fun q hq => by simpa using (hUsub hq).1) hpU hfpos
  refine ⟨Metric.ball p ε, f, k, hk0, hk1, Metric.isOpen_ball, Metric.mem_ball_self hε, fun q hq => (hUsub (hball hq)).2.1,
    hfu.continuousOn.mono fun q hq => by simpa using (hUsub (hball hq)).1, hinc, fun q hq => ?_⟩
  obtain ⟨-, h1, h2⟩ := hUsub (hball hq)
  rw [hf0, ← h2]
  constructor
  · rintro ⟨y, ⟨hyS, hyc⟩, rfl⟩
    rw [χ.left_inv hyc]; exact hyS
  · exact fun h3 => ⟨_, ⟨h3, χ.map_target h1⟩, χ.right_inv h1⟩

/-- The length of a path is the one of `Causal.Flat.chartSys`. -/
theorem pathLength_chartSys (hA : ∀ x : N, chartAt 𝐗 x ∈ aeAtlas 𝐆 𝐗 N) {x y : S} (γ : Path x y) :
    pathLength (Causal.Flat.chartSys 2 S) γ = pathLength (devSys S) γ := by
  have hγ : Continuous fun t => (γ.extend t : N) := continuous_subtype_val.comp γ.continuous_extend
  have h1 : IsLocLip (Causal.Flat.chartSys 2 S) γ.extend ↔ IsLocLip (devSys S) γ.extend := forall_congr' fun t =>
    (locLipAt_iff (γ := fun t => (γ.extend t : N)) hγ.continuousAt (hA _) (mem_chart_source 𝐗 _)).symm
  have h2 : ∀ t, localDensity (Causal.Flat.chartSys 2 S) γ.extend t = localDensity (devSys S) γ.extend t := fun t =>
    (localDensity_eq (γ := fun t => (γ.extend t : N)) hγ.continuousAt (hA _) (mem_chart_source 𝐗 _)).symm
  by_cases h : IsLocLip (devSys S) γ.extend
  · rw [Causal.Flat.pathLength_of_isLocLip _ h, Causal.Flat.pathLength_of_isLocLip _ (h1.2 h)]
    exact lintegral_congr fun t => h2 t
  · rw [Causal.Flat.pathLength_of_not_isLocLip _ h, Causal.Flat.pathLength_of_not_isLocLip _ fun h' => h (h1.1 h')]

/-- The two length spaces are the same. -/
def lenIso (hA : ∀ x : N, chartAt 𝐗 x ∈ aeAtlas 𝐆 𝐗 N) (S : Set N) : Causal.Flat.InducedLengthSpace 2 S ≃ᵢ Len S :=
  IsometryEquiv.mk (Equiv.refl _) fun _ _ => iInf_congr fun γ => (pathLength_chartSys hA γ).symm

/-- **A flat spacetime that is Cauchy-complete in the sense of l.227 is so in the sense of `Causal.Flat.IsCauchyComplete`**, by the same surface. -/
theorem isCauchyComplete_flat [HasGroupoid N (Causal.gxGroupoid 𝐆 𝐗)] (hA : ∀ e ∈ atlas 𝐗 N, e ∈ aeAtlas 𝐆 𝐗 N) {D : Causal.Causality N} (hO : IsSpacetime D)
    (hG : D.GloballyHyperbolic) (h : IsCauchyComplete D) : Causal.Flat.IsCauchyComplete 2 N := by
  obtain ⟨S, ⟨hS, hs⟩, hc⟩ := h
  obtain ⟨D', hD', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hO.isEManifold)
  have hDD : D = D' := huniq D hO.absolutelyMinimal (isNatural_iff.1 hO.isNatural)
  have hchart : ∀ e ∈ atlas 𝐗 N, Causal.ChartIso D (Causal.minkowski 2) e := fun e he => by
    rw [hDD]; exact hD'.1 e (hA e he)
  have hflat : D = Causal.Flat.flatCausality 2 N := Causal.Flat.eq_flatCausality D
    (fun e he => Causal.chartIso_of_mem_maximalAtlas Causal.minkowski_causallyArcConnected Causal.Flat.isom_strongMorphism hchart hO.absolutelyMinimal he) hO.absolutelyMinimal
  have hcA : ∀ x : N, chartAt 𝐗 x ∈ aeAtlas 𝐆 𝐗 N := fun x => hA _ (chart_mem_atlas 𝐗 x)
  haveI : CompleteSpace (Len S) := hc
  exact ⟨S, hflat ▸ hS, isSpacelikeLipschitz_of hcA (n := ⊤) le_top hs, (lenIso hcA S).completeSpace, (continuous_len hO hG hS le_top hs).comp (lenIso hcA S).continuous⟩

end Charted

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- The flat charts of `reg(M)` in `GX.E0Class.regFlat M` are charts of the almost everywhere atlas. -/
theorem mem_aeAtlas_of_regChartedSpace {e : OpenPartialHomeomorph (regOpens M) 𝐗}
    (he : e ∈ (E0Class.regChartedSpace (regOpens M) subset_rfl).atlas) : e ∈ aeAtlas 𝐆 𝐗 (regOpens M) := by
  obtain ⟨y, c, hc, rfl⟩ := he
  haveI : Nonempty (regOpens M) := ⟨y⟩
  have h1 := isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) (regOpens M)) (regOpens M).isOpen.isOpenEmbedding_subtypeVal
    (e := (regOpens M).openPartialHomeomorphSubtypeCoe ⟨y⟩) rfl
  exact h1.trans_chart_mem_aeAtlas hc

variable [T2Space M] [ConnectedSpace M]

/-- **When `reg(M)` is Cauchy-complete in the sense of l.227 it is so in the sense of `Causal.Flat.IsCauchyComplete`**, by the same surface: a smooth
space-like surface is a space-like Lipschitz one, the two lengths are the same. The converse is not proved: a complete Lipschitz surface need not be smooth. -/
theorem isCauchyComplete_regFlat (hO : IsSpacetime (openCausality C (regOpens M))) (hG : (openCausality C (regOpens M)).GloballyHyperbolic)
    (h : IsCauchyComplete (openCausality C (regOpens M))) : Causal.Flat.IsCauchyComplete 2 (regFlat M) := by
  letI := E0Class.regChartedSpace (regOpens M) subset_rfl
  haveI := E0Class.hasGroupoid_regChartedSpace (regOpens M) subset_rfl
  exact isCauchyComplete_flat (N := regOpens M) (fun e he => mem_aeAtlas_of_regChartedSpace he) hO hG h

/-- **L.227 and DEC-107**: in a connected `𝔼₀`-manifold a compact smooth space-like Cauchy surface is a `C¹` space-like one in the sense of
`GX.E0Class.IsC1SpacelikeCauchy`, the hypothesis of the older theorems. -/
theorem IsSmoothCauchySurface.isC1SpacelikeCauchy (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) {S : Set M} (hS : IsSmoothCauchySurface C S)
    (hK : IsCompact S) : IsC1SpacelikeCauchy C S := by
  letI := e0ChartedSpace hM
  have h := isSame_e0ChartedSpace hM
  haveI := h.hasGroupoid
  have hreg : Causal.Flat.IsSpacelikeLipschitz 2 {y : regFlat M | (show regOpens M from y).1 ∈ S} := by
    letI := E0Class.regChartedSpace (regOpens M) subset_rfl
    exact isSpacelikeLipschitz_of (N := regOpens M) (S := Subtype.val ⁻¹' S) (fun y => mem_aeAtlas_of_regChartedSpace (chart_mem_atlas 𝐗 y)) (n := ⊤) le_top
      (hS.spacelike.comap le_top (isAEMorphism_opensSingular_val _) (regOpens M).isOpen.isOpenEmbedding_subtypeVal)
  have hr := rimC1_of_isSpacelikeSurface h (n := ⊤) le_top hS.spacelike
  have hC' := h.isSpacetime_iff.1 hC
  exact (h.isC1SpacelikeCauchy_iff hC).2 ⟨hC'.2.2 ▸ hS.cauchy, hK, h.isSpacelikeLipschitz_iff.1 hreg, hr⟩
end Flat

/-! ## 16. Two instances: a massive particle and a BTZ line; the maximal Cauchy extension of `𝔼₀` -/

section Instance

attribute [local instance] sumStructure

open EGeZeroSpears (IsSingIso spear pull co vertex img Mod0)

/-- On the slices `t = const` the printed metrics are bounded below by the Euclidean one. -/
theorem exists_ds2_ge (a : AIdx) : ∃ k > (0 : ℝ), ∀ p : ℝ × ℂ, p.2 ≠ 0 → ∀ w : ℂ, k ^ 2 * ‖w‖ ^ 2 ≤ ds2 a p (0, w) := by
  have hsq : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ∀ w : ℂ, ‖w‖ ^ 2 = ‖p.2‖ ^ 2 * ((w / p.2).re ^ 2 + (w / p.2).im ^ 2) := fun p hp w => by
    have h2 : ‖w / p.2‖ ^ 2 = (w / p.2).re ^ 2 + (w / p.2).im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [← h2, norm_div, div_pow, mul_div_cancel₀ _ (by positivity)]
  rcases a with _ | α
  · exact ⟨1, one_pos, fun p hp w => by rw [ds2_none hp]; simp⟩
  · have hα : 0 < α.1 / (2 * π) := div_pos α.2 (by positivity)
    refine ⟨min 1 (α.1 / (2 * π)), lt_min one_pos hα, fun p hp w => ?_⟩
    set k := min 1 (α.1 / (2 * π))
    have hk0 : 0 ≤ k := (lt_min one_pos hα).le
    have h1 : k ^ 2 ≤ 1 := by
      have := pow_le_pow_left₀ hk0 (min_le_left 1 (α.1 / (2 * π))) 2; simpa using this
    have h2 : k ^ 2 ≤ (α.1 / (2 * π)) ^ 2 := pow_le_pow_left₀ hk0 (min_le_right _ _) 2
    rw [hsq p hp w]
    simp only [ds2, ds2Cyl, cylDiff]
    have e1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (‖p.2‖ * (w / p.2).re))
    have e2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (‖p.2‖ * (w / p.2).im))
    nlinarith

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {S : Set M} {a : AIdx} {j : EAll a → M}

/-- The chart of `M` on the image of `𝔼_a`. -/
theorem exists_chart_of_model (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) : ∃ e : OpenPartialHomeomorph M (ℝ × ℂ), IsEChart a e ∧ e.source = range j ∧
    ∀ x, e (j x) = eCoord a x := by
  refine ⟨_, isEChart_of_isAEChart (isAEChart_of_isOpenEmbedding hj ho (e := ho.toOpenPartialHomeomorph j) rfl).symm, ?_, fun x => ?_⟩
  · show (ho.toOpenPartialHomeomorph j).target = _
    simp
  · show eCoord a ((ho.toOpenPartialHomeomorph j).symm (j x)) = _
    rw [ho.toOpenPartialHomeomorph_left_inv]

/-- The slice `t = 0` is smooth and space-like. -/
theorem isSpacelikeAt_slice (ha : a ≠ twoPi) (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) (hS : ∀ x, j x ∈ S ↔ (eCoord a x).1 = 0) {x : EAll a}
    (hr : j x ∈ Reg 𝐆 𝐗 M) : IsSpacelikeAt ⊤ S (j x) := by
  obtain ⟨e, he, hs, hex⟩ := exists_chart_of_model hj ho
  have hxe : j x ∈ e.source := by rw [hs]; exact ⟨x, rfl⟩
  have h0 : (e (j x)).2 ≠ 0 := fun h => (he.mem_sing_iff ha hxe).2 h hr
  obtain ⟨k, hk, hkd⟩ := exists_ds2_ge a
  refine isSpacelikeAt_of_graph le_top he hxe hr h0 (T := fun _ => 0) contDiffAt_const (fun b hb => ?_) ?_
  · rw [show (fderiv ℝ (fun _ : ℂ => (0 : ℝ)) (e (j x)).2 b) = 0 by simp]
    exact lt_of_lt_of_le (by have := norm_pos_iff.2 hb; positivity) (hkd _ h0 b)
  · filter_upwards [e.open_source.mem_nhds hxe] with y hy
    rw [hs] at hy
    obtain ⟨x', rfl⟩ := hy
    rw [hS, hex]

/-- Along a curve of the slice the Euclidean distance is at most a constant times the length. -/
theorem exists_length_ge (ha : a ≠ twoPi) (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) (hS : ∀ x, j x ∈ S ↔ (eCoord a x).1 = 0) :
    ∃ k > (0 : ℝ), ∀ (g : ℝ → M) (x y : EAll a), Continuous g → (∀ t, g t ∈ S) → (∀ t, LocLipAt flatAt g t) → g 0 = j x → g 1 = j y → (∀ t, g t ∈ range j) →
      ENNReal.ofReal (k * ‖(eCoord a y).2 - (eCoord a x).2‖) ≤ localLength flatAt g 0 1 := by
  obtain ⟨e, he, hs, hex⟩ := exists_chart_of_model hj ho
  obtain ⟨k, hk, hkd⟩ := exists_ds2_ge a
  refine ⟨k, hk, fun g x y hg hgS hL h0 h1 hgj => ?_⟩
  have hge : ∀ t, g t ∈ e.source := fun t => by rw [hs]; exact hgj t
  have hec : Continuous fun t => e (g t) := e.continuousOn.comp_continuous hg hge
  set f : ℝ → ℂ := fun t => (e (g t)).2 with hf
  have hfc : Continuous f := continuous_snd.comp hec
  have hfst : ∀ t, (e (g t)).1 = 0 := fun t => by
    obtain ⟨z, hz⟩ := hgj t
    rw [← hz, hex]; exact (hS z).1 (hz ▸ hgS t)
  have hreg : ∀ t, f t ≠ 0 → g t ∈ Reg 𝐆 𝐗 M := fun t ht => by
    by_contra h; exact ht ((he.mem_sing_iff ha (hge t)).1 h)
  have key : ENNReal.ofReal ‖f 1 - f 0‖ ≤ ∫⁻ t in Ioc 0 1, ENNReal.ofReal k⁻¹ * localDensity flatAt g t := by
    refine ofReal_norm_sub_le_of_zeroFree hfc zero_le_one fun u v hu huv hv hz => ?_
    have hlip : ∀ t ∈ Icc u v, LipNear (fun s => e (g s)) t := fun t ht =>
      (locLipAt_in_chart he hg.continuousAt (hge t) (hz t ht) (hreg t (hz t ht))).1 (hL t)
    obtain ⟨K, hK⟩ := exists_lipschitzOnWith_Icc hlip
    have hK' : LipschitzOnWith (1 * K) f (Icc u v) := LipschitzWith.prod_snd.comp_lipschitzOnWith hK
    refine (ofReal_norm_sub_le_lintegral_of_lipschitzOnWith huv hK').trans (lintegral_mono_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (ae_differentiableAt fun s => e (g s))] with t ht hd
    have ht' : t ∈ Icc u v := ⟨ht.1.le, ht.2⟩
    have h2 := (hd (hlip t ht')).hasDerivAt
    set w := deriv (fun s => e (g s)) t
    have h2a : HasDerivAt (fun s => (e (g s)).1) w.1 t := h2.fst
    have h2b : HasDerivAt f w.2 t := h2.snd
    have h3 : w.1 = 0 := h2a.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall hfst))
    have h4 : deriv f t = w.2 := h2b.deriv
    rw [localDensity_in_chart he hg.continuousAt (hge t) (hz t ht') (hreg t (hz t ht')) h2, h4, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h5 := hkd (e (g t)) (hz t ht') w.2
    rw [show ((0 : ℝ), w.2) = w from Prod.ext h3.symm rfl] at h5
    have h6 : k * ‖w.2‖ ≤ Real.sqrt (ds2 a (e (g t)) w) := Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact h5)
    rw [← div_eq_inv_mul, le_div_iff₀ hk]; linarith
  have h2 : f 0 = (eCoord a x).2 := by simp only [hf]; rw [h0, hex]
  have h3 : f 1 = (eCoord a y).2 := by simp only [hf]; rw [h1, hex]
  rw [h2, h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at key
  rw [ENNReal.ofReal_mul hk.le]
  refine (mul_le_mul_right key _).trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hk.le, mul_inv_cancel₀ hk.ne', ENNReal.ofReal_one, one_mul]; rfl

/-- `{t = 0}` in `𝔼_a`. -/
def slice (a : AIdx) : Set (EAll a) := {x | (eCoord a x).1 = 0}

theorem isCauchySurface_slice : ∀ a : AIdx, (modelCausality a).IsCauchySurface (slice a)
  | none => E0Class.isCauchySurface_tau 0
  | some θ => by
    haveI : Fact (0 < θ.1) := ⟨θ.2⟩
    refine ((isCausalIso_modelIso (some θ)).isEMorphism.isCauchySurfaceOn_image_iff (modelIso (some θ)).injective.injOn (V := ⊤) (U := ⊤) le_rfl ?_ (subset_univ _)).2 ?_
    · rw [Opens.coe_top, Opens.coe_top, image_univ]; exact (modelIso (some θ)).surjective.range_eq.symm
    · have h1 : ∀ x : EAll (some θ), (modelIso (some θ) x).1 = (eCoord (some θ) x).1 := fun x => by
        obtain ⟨y, rfl⟩ := Quotient.mk''_surjective (s₁ := MulAction.orbitRel (GammaA θ.1) (DInfty × ℝ)) x
        rfl
      have h2 : modelIso (some θ) '' slice (some θ) = {z | z.1 = 0} := Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact (h1 x).trans hx)
        fun z hz => ⟨(modelIso (some θ)).symm z, by show (eCoord _ _).1 = 0; rw [← h1, Homeomorph.apply_symm_apply]; exact hz, (modelIso (some θ)).apply_symm_apply z⟩
      rw [h2]
      exact Causal.massive_isCauchySurface_slice 0

/-- The two slices of `𝔼_a ⊔ 𝔼_b`. -/
def slice₂ (a b : AIdx) : Set (EAll a ⊕ EAll b) := Sum.inl '' slice a ∪ Sum.inr '' slice b

theorem inl_mem_slice₂ {a b : AIdx} (x : EAll a) : (Sum.inl x : EAll a ⊕ EAll b) ∈ slice₂ a b ↔ (eCoord a x).1 = 0 := by
  simp [slice₂, slice]

theorem inr_mem_slice₂ {a b : AIdx} (x : EAll b) : (Sum.inr x : EAll a ⊕ EAll b) ∈ slice₂ a b ↔ (eCoord b x).1 = 0 := by
  simp [slice₂, slice]

theorem isCauchySurface_slice₂ (a b : AIdx) : (E0.sumCausality (modelCausality a) (modelCausality b)).IsCauchySurface (slice₂ a b) := by
  intro I c hc
  set D := E0.sumCausality (modelCausality a) (modelCausality b)
  have hpc : IsPreconnected (c '' I) := by
    refine isPreconnected_of_forall_pair ?_
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
    have hsub : uIcc s t ⊆ I := hc.1.ordConnected.uIcc_subset hs ht
    refine ⟨c '' uIcc s t, image_mono hsub, ⟨s, left_mem_uIcc, rfl⟩, ⟨t, right_mem_uIcc, rfl⟩, isPreconnected_uIcc.image c ?_⟩
    rw [uIcc]; exact hc.1.continuousOn_Icc (hsub ⟨le_rfl, min_le_max⟩) (hsub ⟨min_le_max, le_rfl⟩)
  let Wl : Opens (EAll a ⊕ EAll b) := ⟨range Sum.inl, isOpen_range_inl⟩
  let Wr : Opens (EAll a ⊕ EAll b) := ⟨range Sum.inr, isOpen_range_inr⟩
  have hl : D.IsCauchySurfaceOn Wl (Sum.inl '' slice a) :=
    (E0.isEMorphismOn_inl.isCauchySurfaceOn_image_iff Sum.inl_injective.injOn (V := ⊤) le_rfl (by simp [Wl]) (subset_univ _)).1 (isCauchySurface_slice a)
  have hr : D.IsCauchySurfaceOn Wr (Sum.inr '' slice b) :=
    (E0.isEMorphismOn_inr.isCauchySurfaceOn_image_iff Sum.inr_injective.injOn (V := ⊤) le_rfl (by simp [Wr]) (subset_univ _)).1 (isCauchySurface_slice b)
  have hcov : c '' I ⊆ (Wl : Set (EAll a ⊕ EAll b)) ∪ Wr := fun y _ => by rcases y with y | y <;> simp [Wl, Wr]
  have hdis : Disjoint (Wl : Set (EAll a ⊕ EAll b)) Wr := disjoint_left.2 fun y hy hy' => by
    obtain ⟨x, rfl⟩ := hy; obtain ⟨x', hx'⟩ := hy'; cases hx'
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  rcases hcov ⟨t₀, ht₀, rfl⟩ with h | h
  · have h1 := hpc.subset_left_of_subset_union Wl.isOpen Wr.isOpen hdis hcov ⟨_, ⟨t₀, ht₀, rfl⟩, h⟩
    obtain ⟨y, ⟨hy, hyS⟩, huniq⟩ := hl I c (hc.restrict le_top fun t ht => h1 ⟨t, ht, rfl⟩)
    refine ⟨y, ⟨hy, Or.inl hyS⟩, fun z hz => huniq z ⟨hz.1, ?_⟩⟩
    rcases hz.2 with h2 | h2
    · exact h2
    · exact absurd (h1 hz.1) fun h3 => by obtain ⟨x, rfl⟩ := h3; obtain ⟨x', -, hx'⟩ := h2; cases hx'
  · have h1 := hpc.subset_right_of_subset_union Wl.isOpen Wr.isOpen hdis hcov ⟨_, ⟨t₀, ht₀, rfl⟩, h⟩
    obtain ⟨y, ⟨hy, hyS⟩, huniq⟩ := hr I c (hc.restrict le_top fun t ht => h1 ⟨t, ht, rfl⟩)
    refine ⟨y, ⟨hy, Or.inr hyS⟩, fun z hz => huniq z ⟨hz.1, ?_⟩⟩
    rcases hz.2 with h2 | h2
    · exact absurd (h1 hz.1) fun h3 => by obtain ⟨x, rfl⟩ := h3; obtain ⟨x', -, hx'⟩ := h2; cases hx'
    · exact h2

/-- A Cauchy sequence of a slice that stays in one model converges. -/
theorem exists_tendsto_of_side {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (ha : a ≠ twoPi)
    (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) (hjc : IsClosed (range j)) (hjS : ∀ x, j x ∈ S ↔ (eCoord a x).1 = 0) {u : ℕ → S} (hu : CauchySeq fun k => Len.mk (u k))
    {N : ℕ} (hN : ∀ k ≥ N, (u k : M) ∈ range j) : ∃ y, Tendsto (fun k => Len.mk (u k)) atTop (𝓝 y) := by
  obtain ⟨k, hk, hlen⟩ := exists_length_ge ha hj ho hjS
  choose x hx using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have hcz : CauchySeq fun i => (eCoord a (x i)).2 := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have hε' : 0 < ENNReal.ofReal k * ε := ENNReal.mul_pos (ENNReal.ofReal_pos.2 hk).ne' hε.ne'
    obtain ⟨N', hN'⟩ := EMetric.cauchySeq_iff.1 hu _ hε'
    refine ⟨N', fun m hm n hn => ?_⟩
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_curve (hN' (n + N) (by omega) (m + N) (by omega))
    have hgj : ∀ t, g t ∈ range j := by
      have h1 : range g ⊆ range j := (isPreconnected_range g1).subset_isClopen ⟨hjc, ho.isOpen_range⟩ ⟨g 0, ⟨0, rfl⟩, by rw [g4]; exact ⟨_, hx n⟩⟩
      exact fun t => h1 ⟨t, rfl⟩
    have h2 := (hlen g (x n) (x m) g1 g2 g3 (g4.trans (hx n).symm) (g5.trans (hx m).symm) hgj).trans_lt g6
    rw [ENNReal.ofReal_mul hk.le] at h2
    have h3 := lt_of_mul_lt_mul_left' h2
    rwa [← dist_eq_norm, ← edist_dist] at h3
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcz
  have h0 : ∀ i, (eCoord a (x i)).1 = 0 := fun i => (hjS _).1 (by rw [hx i]; exact (u _).2)
  let q : EAll a := (eCoord a).symm (0, z)
  have hqS : j q ∈ S := (hjS q).2 (by simp [q])
  refine ⟨Len.mk ⟨j q, hqS⟩, tendsto_len_of_subseq hM hG hS.cauchy (n := ⊤) le_top hS.spacelike hu (φ := fun i => i + N) (strictMono_id.add_const N) ?_⟩
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun i => eCoord a (x i)) atTop (𝓝 (0, z)) := by
    refine (Tendsto.prodMk_nhds tendsto_const_nhds hz).congr fun i => ?_
    exact Prod.ext (h0 i).symm rfl
  have h2 : Tendsto (fun i => j ((eCoord a).symm (eCoord a (x i)))) atTop (𝓝 (j q)) := ((ho.continuous.comp (eCoord a).symm.continuous).tendsto _).comp h1
  refine h2.congr fun i => ?_
  rw [Homeomorph.symm_apply_apply, hx i]

/-- **All the hypotheses of `exists_star` hold together**, with a massive particle of any angle `α ≠ 2π` and a BTZ line on `Σ`: `𝔼_α ⊔ 𝔼₀`, `Σ` the two slices `t = 0`,
one spear of radius `1` around the BTZ line. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : SingularGXStructure 𝐆 𝐗 N) (D : Causal.Causality N) (S U : Set N) (O : Opens N),
      IsSpacetime D ∧ D.GloballyHyperbolic ∧ IsSmoothCauchySurface D S ∧ IsMetricallyComplete S ∧ IsGraphIn S 1 U ∧ S ∩ singType N 0 ⊆ interior U ∧
      (S ∩ singType N α).Nonempty ∧ (S ∩ singType N 0).Nonempty ∧ (O : Set N) = regType N {β | 0 < β} ∧
      ∃ S' : Set O, IsSmoothCauchySurface (openCausality D O) S' ∧ IsMetricallyComplete S' ∧ ∀ y : O, (y : N) ∉ U → (y ∈ S' ↔ (y : N) ∈ S) := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  have hn : (none : AIdx) ≠ twoPi := EGeZeroSpears.none_ne_twoPi
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  have hG : D.GloballyHyperbolic := globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  let S := slice₂ a none
  have hS : IsSmoothCauchySurface D S := by
    refine ⟨isCauchySurface_slice₂ a none, ?_⟩
    rintro (x | x) hx hr
    · exact isSpacelikeAt_slice ha isAEMorphism_inl IsOpenEmbedding.inl inl_mem_slice₂ hr
    · exact isSpacelikeAt_slice hn isAEMorphism_inr IsOpenEmbedding.inr inr_mem_slice₂ hr
  have hc : IsMetricallyComplete S := by
    refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    let v : ℕ → S := fun k => LocalLengthSpace.toSpace (u k)
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu 1 one_pos
    have hside : ∀ {A : Set (EAll a ⊕ EAll none)}, IsClopen A → (v N : EAll a ⊕ EAll none) ∈ A → ∀ k ≥ N, (v k : EAll a ⊕ EAll none) ∈ A := fun {A} hA hv k hk => by
      obtain ⟨g, g1, -, -, g4, g5, -⟩ := exists_curve (x := v k) (y := v N) (hN k hk)
      have h1 : range g ⊆ A := (isPreconnected_range g1).subset_isClopen hA ⟨g 1, ⟨1, rfl⟩, by rw [g5]; exact hv⟩
      rw [← g4]; exact h1 ⟨0, rfl⟩
    have hvN : (v N : EAll a ⊕ EAll none) ∈ range Sum.inl ∨ (v N : EAll a ⊕ EAll none) ∈ range Sum.inr := by
      rcases (v N : EAll a ⊕ EAll none) with y | y <;> simp
    rcases hvN with h | h
    · exact exists_tendsto_of_side hD hG hS ha isAEMorphism_inl IsOpenEmbedding.inl isClosed_range_inl inl_mem_slice₂ (u := v) hu
        (hside ⟨isClosed_range_inl, isOpen_range_inl⟩ h)
    · exact exists_tendsto_of_side hD hG hS hn isAEMorphism_inr IsOpenEmbedding.inr isClosed_range_inr inr_mem_slice₂ (u := v) hu
        (hside ⟨isClosed_range_inr, isOpen_range_inr⟩ h)
  -- the spear
  haveI := hD.isEManifold.locallyConnectedSpace
  haveI : LocallyConnectedSpace (⊤ : Opens Mod0) := (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal.locallyConnectedSpace
  let f : (⊤ : Opens Mod0) → EAll a ⊕ Mod0 := fun w => Sum.inr (w : Mod0)
  have hf : IsAEMorphism 𝐆 𝐗 f := IsAEMorphismOf.comp isAEMorphism_inr (isAEMorphism_opensSingular_val (⊤ : Opens Mod0))
  have ho : IsOpenEmbedding f := IsOpenEmbedding.inr.comp (⊤ : Opens Mod0).isOpen.isOpenEmbedding_subtypeVal
  have hW : spear (-1) 1 ⊆ (⊤ : Opens Mod0) := fun _ _ => trivial
  obtain ⟨φ, hφ, hφf, -, hint⟩ := EGeZeroSpears.exists_isSingIso hf ho one_pos hW
  let U : Set (EAll a ⊕ Mod0) := img f (spear (-1) 1)
  have hU : U = img f (spear (-1) 1) := rfl
  have hgr : IsGraphIn S 1 U := by
    refine ⟨one_pos, -1, φ, fun _ => 0, hφ, (EGeZeroSpears.frontier_eq_iff one_pos φ).2 ⟨EGeZeroSpears.isClosed_img hD hG hf ho one_pos hW, hint⟩,
      continuousOn_const, fun z hz => by linarith, fun x => ?_⟩
    have h1 : (φ.symm x : EAll a ⊕ Mod0) = Sum.inr (x : Mod0) := by
      rw [← hφf (φ.symm x)]; simp only [f, φ.apply_symm_apply]
    rw [h1]; exact inr_mem_slice₂ (a := a) (x : Mod0)
  have hinl : ∀ y : EAll a, (Sum.inl y : EAll a ⊕ Mod0) ∉ singType (EAll a ⊕ Mod0) 0 := fun y hy =>
    h0.ne' ((EGeZeroExtensions.hasType_iff_of_isOpenEmbedding isAEMorphism_inl IsOpenEmbedding.inl).2 (hasType_model a y) |>.unique hy.1 hy.2)
  have hcov : S ∩ singType (EAll a ⊕ Mod0) 0 ⊆ interior U := by
    rintro (y | y) ⟨hy, hy0⟩
    · exact absurd hy0 (hinl y)
    · have h1 : y ∈ Sing 𝐆 𝐗 Mod0 := (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding isAEMorphism_inr IsOpenEmbedding.inr).1 hy0 |>.1
      rw [EGeZeroSpears.sing_eq_range_vertex] at h1
      obtain ⟨t, rfl⟩ := h1
      have h3 : (co (vertex t)).1 = 0 := (inr_mem_slice₂ (a := a) (vertex t)).1 hy
      rw [EGeZeroSpears.co_vertex] at h3
      rw [hU, EGeZeroSpears.interior_img ho]
      exact ⟨⟨vertex t, trivial⟩, (EGeZeroSpears.vertex_mem_interior one_pos).2 (by rw [show t = 0 from h3]; norm_num), rfl⟩
  obtain ⟨O, hO⟩ := exists_opens_regType hD
  have hUU : (⋃ _ : Unit, U) = U := iUnion_const U
  obtain ⟨S', h3, h4, h5, -⟩ := exists_star hD hG hS (Or.inl hc) (ι := Unit) (U := fun _ => U) (R := fun _ => 1) (fun _ => hgr)
    (fun i j hij => absurd (Subsingleton.elim i j) hij) (locallyFinite_of_finite _) (by rw [iUnion_const]; exact hcov) hO
  refine ⟨EAll a ⊕ Mod0, _, _, D, S, U, O, hD, hG, hS, hc, hgr, hcov, ?_, ?_, hO, S', h3, h4, fun y hy => h5 y (by rwa [hUU])⟩
  · let x : EAll a := (eCoord a).symm (0, 0)
    have hx : x ∈ Sing 𝐆 𝐗 (EAll a) := fun h => (IsomFamily.mem_reg_iff ha x).1 h (by simp [x])
    exact ⟨Sum.inl x, (inl_mem_slice₂ x).2 (by simp [x]), mem_singType_image isAEMorphism_inl IsOpenEmbedding.inl ⟨hx, hasType_model a x⟩⟩
  · exact ⟨Sum.inr (vertex 0), (inr_mem_slice₂ (a := a) (vertex 0)).2 (congrArg Prod.fst (EGeZeroSpears.co_vertex 0)),
      EGeZeroSpears.map_vertex_mem hf ho (t := 0) trivial⟩

/-- The slice `t = 0` of a model `𝔼_a`, `a ≠ 2π`, embedded in a globally hyperbolic `M` is complete, if it is a smooth space-like Cauchy surface of `M`. -/
theorem isMetricallyComplete_slice {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : IsSmoothCauchySurface C S) (ha : a ≠ twoPi)
    (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) (hSj : S = j '' slice a) : IsMetricallyComplete S := by
  have hjS : ∀ x, j x ∈ S ↔ (eCoord a x).1 = 0 := fun x => by rw [hSj]; exact ho.injective.mem_set_image
  have hsub : ∀ {y : M}, y ∈ S → y ∈ range j := fun {y} hy => by rw [hSj] at hy; exact image_subset_range _ _ hy
  obtain ⟨k, hk, hlen⟩ := exists_length_ge ha hj ho hjS
  refine EMetric.complete_of_cauchySeq_tendsto fun u₀ hu => ?_
  let u : ℕ → S := fun k => LocalLengthSpace.toSpace (u₀ k)
  choose x hx using fun i : ℕ => hsub (u i).2
  have hcz : CauchySeq fun i => (eCoord a (x i)).2 := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have hε' : 0 < ENNReal.ofReal k * ε := ENNReal.mul_pos (ENNReal.ofReal_pos.2 hk).ne' hε.ne'
    obtain ⟨N', hN'⟩ := EMetric.cauchySeq_iff.1 hu _ hε'
    refine ⟨N', fun m hm n hn => ?_⟩
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_curve (x := u n) (y := u m) (hN' n hn m hm)
    have h2 := (hlen g (x n) (x m) g1 g2 g3 (g4.trans (hx n).symm) (g5.trans (hx m).symm) fun t => hsub (g2 t)).trans_lt g6
    rw [ENNReal.ofReal_mul hk.le] at h2
    have h3 := lt_of_mul_lt_mul_left' h2
    rwa [← dist_eq_norm, ← edist_dist] at h3
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcz
  have h0 : ∀ i, (eCoord a (x i)).1 = 0 := fun i => (hjS _).1 (by rw [hx i]; exact (u _).2)
  let q : EAll a := (eCoord a).symm (0, z)
  have hqS : j q ∈ S := (hjS q).2 (by simp [q])
  refine ⟨Len.mk ⟨j q, hqS⟩, tendsto_len_of_subseq (x := u) hM hG hS.cauchy (n := ⊤) le_top hS.spacelike hu (φ := id) strictMono_id ?_⟩
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun i => eCoord a (x i)) atTop (𝓝 (0, z)) := by
    refine (Tendsto.prodMk_nhds tendsto_const_nhds hz).congr fun i => ?_
    exact Prod.ext (h0 i).symm rfl
  have h2 : Tendsto (fun i => j ((eCoord a).symm (eCoord a (x i)))) atTop (𝓝 (j q)) := ((ho.continuous.comp (eCoord a).symm.continuous).tendsto _).comp h1
  refine h2.congr fun i => ?_
  rw [Homeomorph.symm_apply_apply, hx i]; rfl

/-- **An instance of `isCauchyComplete_reg_e0`**: the maximal Cauchy extension `M` of `𝔼₀` is a connected, globally hyperbolic, Cauchy-maximal `𝔼₀`-manifold with
a BTZ line; the slice `τ = 0` of `𝔼₀` is a smooth space-like complete Cauchy surface of `M` that meets it. So `reg(M)` is Cauchy-complete. -/
theorem exists_instance_e0 : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M) (S : Set M), IsSpacetime C ∧
    ConnectedSpace M ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ E0Class.IsCauchyMaximal C {0} ∧ IsSmoothCauchySurface C S ∧ IsMetricallyComplete S ∧
      (S ∩ singType M 0).Nonempty ∧ IsCauchyComplete (openCausality C (E0Class.regOpens M)) := by
  have hn : (none : AIdx) ≠ twoPi := EGeZeroSpears.none_ne_twoPi
  have hE := isSpacetime_model none
  haveI : ConnectedSpace (EAll none) := (eCoord none).symm.surjective.connectedSpace (eCoord none).symm.continuous
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hE) (globallyHyperbolic_model none)
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : E0Class.IsCauchyEmb (modelCausality none) C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hE hC).2 h2
  haveI := hφ.connectedSpace hC
  have hMA := hφ.isEManifold hC E0Class.isEManifold_model
  have hm : E0Class.IsCauchyMaximal C {0} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hMA).2 h3
  have hφo := hφ.isOpenEmbedding
  have hS : C.IsCauchySurface (φ '' slice none) := by
    haveI := hE.t2; haveI := hE.secondCountable; haveI := hC.t2; haveI := hC.secondCountable
    letI := E0Class.e0ChartedSpace E0Class.isEManifold_model
    letI := E0Class.e0ChartedSpace hMA
    have hs1 := E0Class.isSame_e0ChartedSpace E0Class.isEManifold_model
    have hs2 := E0Class.isSame_e0ChartedSpace hMA
    obtain ⟨-, -, e1⟩ := hs1.isSpacetime_iff.1 hE
    obtain ⟨-, -, e2⟩ := hs2.isSpacetime_iff.1 hC
    have h4 := isCauchySurface_slice none
    rw [e1] at hφ h4
    rw [e2] at hφ ⊢
    exact hφ.image hs1 hs2 h4
  have hS' : IsSmoothCauchySurface C (φ '' slice none) := by
    refine ⟨hS, ?_⟩
    rintro _ ⟨x, -, rfl⟩ hr
    exact isSpacelikeAt_slice hn hφ.isAEMorphism hφo (fun x => hφo.injective.mem_set_image) hr
  have hc := isMetricallyComplete_slice hC hφ.globallyHyperbolic_target hS' hn hφ.isAEMorphism hφo rfl
  refine ⟨M, _, _, C, _, hC, inferInstance, hMA, hφ.globallyHyperbolic_target, hm, hS', hc, ⟨φ ((eCoord none).symm (0, 0)), ⟨_, by simp [slice], rfl⟩, ?_⟩,
    (isCauchyComplete_reg_e0 hC hMA hφ.globallyHyperbolic_target (mem_singleton 0) hm (Or.inl ⟨_, hS', hc⟩)).2.2⟩
  refine mem_singType_image hφ.isAEMorphism hφo ⟨fun h => (IsomFamily.mem_reg_iff hn _).1 h (by simp), hasType_model none _⟩
end Instance

end CuspCauchy

end GX
