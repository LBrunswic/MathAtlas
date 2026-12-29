import GX.BTZ.EGeZeroSpearFamily
import GX.BTZ.EGeZeroBluntSpear
import GX.BTZ.MaxExtensionGeZero
import GX.BTZ.RegComplete

/-!
# btz § 5.4, l.1598–1604: every BTZ line of `M₁` has a spear neighbourhood whose regular part is in `M₀`, for every `𝔼_{≥0}`-manifold

`papers/btz/legacy/labeled/BTZ_1.tex`. Target `T-btz-cauchy-spear-m0`; the route is N77 § 5 of `papers/bbs/NOTES-3+1.md`. 0 `sorry`, standard axioms, no
hypothesis stands for a theorem. **No row is marked**: this is Step 1 of the proof of (i) ⇒ (iii) in l.1582; Step 2 is
`GX/BTZ/EGeZeroCaps.lean` and `GX/BTZ/EGeZeroConservation.lean`.

> Let $M_0:=\reg_{>0}(M)$ and assume $M_0$ is a globally hyperbolic Cauchy-complete Cauchy-maximal $\mass{>0}$-manifold. Consider, $M_1$ the maximal
> BTZ-extension of $M_0$ and $M_2$ the Cauchy-maximal extension of $M_1$. (l.1595–1596)
>
> Step 1 : every BTZ-line of $M_1$ admits a spear neighborhood. (l.1598)

## Main declarations

* `exists_isSpearNbhd`: Step 1. Any point `p` of a BTZ line `Δ` of `M₁` is the vertex of a spear neighbourhood `U` around `Δ`, and `U ⊆ Δ ∪ M₀`. `step1_printed`: the
  same with the `M` and the (i) of l.1583–1586.
* `spear_subset`: the same in `M₂`, or in any Cauchy extension of `M₁`: for a chart defined near a spear whose vertex is in `M₁`, a smaller spear of the same vertex has
  its regular part in `M₀` and its interior in `M₁`.
* **What Step 2 takes**: `CuspSpear S`, a spear of `M₁`, with a chart defined near all of it, in which `S` is the graph over the punctured closed disc of a function `τ`,
  smooth, space-like, above the rim of the head, `τ → +∞` at the axis. `exists_cuspSpears`: for `S = Σ₀` any smooth space-like Cauchy surface of `M₀`, one such spear
  around each BTZ line of `M₁`, pairwise disjoint, locally finite, of radii as small as wanted. `CuspSpear.shrink`, `CuspSpear.isSpearNbhd`.
* `tendsto_atTop_of_complete`: l.1602, « Since `Σ₀` is complete, […] `lim τ₀ = +∞` », for a chart defined near the graph only.
* `IsInner.exists_graph`, `IsInner.isCauchyEmb`, `conv_union`: the three other steps, below.
* `exists_instance`: all the hypotheses at once, with a BTZ point in `M₁`. `exists_hypotheses`: they come from (i) for an `M` with a BTZ point.

## The proof

`Y = M₂`; `A ⊆ Y` is `M₁`, causally convex; `M₀` is `A` less its BTZ points, so it is causally convex too, what is after a point that is not BTZ being not BTZ. The
chart is defined near a spear `𝒮` of `M₂` with its vertex in `A`.

1. `IsInner.exists_low`. Near the vertex the points of the head are in `M₀`, and strictly below `Σ₀`. For an in-falling null ray `τ - r/2 = b` of `M₀` ends on the axis,
   out of `M₀`, so it leaves the compact set `J⁺(Σ₀) ∩ J⁻(y)` of `M₀`; and its points of `J⁻(Σ₀)` are above the head near the vertex.
2. `IsInner.vertical_meets`, `IsInner.exists_graph`. So the vertical ray from a point of the head meets `Σ₀` before it leaves `M₀`, once. The trace of `Σ₀` is a graph
   `τ₀` over a punctured disc, continuous.
3. `IsInner.tendsto_atTop`. If `τ₀` is bounded along a sequence `zᵢ → 0`, `|zᵢ₊₁| ≤ |zᵢ|/2`, join its points on the graph by spirals (`edist_spiral_le`): the length is
   at most `(1 + 2π²)Δr − Δτ₀`, whose sum is finite. So the points converge in `Σ₀`; but in `M₂` a subsequence converges to a point of the axis.
4. `conv_union`. The head being in `A`, `M₁ ∪ Int(𝒮)` is causally convex in `M₂`, hence globally hyperbolic: one enters a spear by its head
   (`GX.EGeZeroTube.past_img_spear`).
5. `IsInner.isCauchyEmb`. `Σ₀` is a Cauchy surface of `V = M₀ ∪ reg(Int 𝒮)`: an inextensible curve of `V` that does not meet `M₀` is in `𝒮` above the graph, and its
   past stays in a compact set of `V`, by 3. `M₀` is Cauchy-maximal, so `V = M₀`.
6. So `M₁ ∪ Int(𝒮)` is a globally hyperbolic BTZ-extension of `M₁`, and `Int(𝒮) ⊆ M₁`. The spears whose vertex is above that of `𝒮` are in `M₁`, and then each point of
   the line is a vertex (`GX.EGeZeroAddParam.HasSpearChart.of_axis`).

**Against the printed text.** L.1601 applies the lemma of l.693 to `Σ₀` in a spear of which one does not know yet that the regular part is in `M₀` (OQ-143 (e)): steps
1 and 2 replace it. `V` replaces the `N` of l.1603, with the circles `𝒞', 𝒞''`; the « simple analysis » is step 5. No surface `Σ₁` is used.

## Hypothesis checklist

| paper | here |
|---|---|
| `M` a globally hyperbolic `𝔼_{≥0}`-manifold, `M₀ = reg_{>0}(M)` | ✓ `step1_printed`. In the others `M₀` is any globally hyperbolic `𝔼_{>0}`-manifold, connected or not |
| globally hyperbolic (l.224) | ⚠ reading: causal, with compact diamonds (DEC-358) |
| `M₀` Cauchy-complete (l.227) | ✓ `GX.CuspCauchy.IsCauchyComplete`, weaker than `GX.SmoothCauchy.IsSmoothCauchyComplete` (DEC-365), which `step1_printed` has |
| `M₀` Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal C₀ {β \| 0 < β}` |
| `M₁` the maximal BTZ-extension of `M₀` | ✓ any BTZ-embedding `ι : M₀ → M₁`, `M₁` BTZ-maximal (l.1273); one exists, `GX.EGeZeroBridge.btz_ext_nonneg` |
| `M₂` the Cauchy-maximal extension of `M₁` | ✓ constructed in the proof (`Causal.SingularComponents.exists_cauchyMax`) |
| spear neighbourhood (l.611–620) | ✓ `GX.EGeZeroSpears.IsSpearNbhd`, head and shaft corrected (DEC-116 (c), DEC-361) |

## SCOPE (disclosed)

* That `M₂ = M₁`, and that `M₁` is Cauchy-complete, is Step 2 (`GX/BTZ/EGeZeroConservation.lean`, `GX/BTZ/EGeZeroCaps.lean`).
* The carriers are in `Type`, as in `IsCauchyMaximal`.
* Completeness is used, in 3 only, and is needed, by hand: in `𝔼₀`, `M₀ = {τ < r/2, r > 0}` is Cauchy-maximal and its maximal BTZ-extension is `{τ < r/2}`, two theorems of
  `Causal.SingularBTZExample`, where they are `exM₁` and `exM₂`; `{τ < r/2}` contains no spear, the height being bounded on each vertical line.
* The instance has no massive point. `exists_hypotheses` reduces one to an `M` with a massive and a BTZ point whose `reg_{>0}(M)` is Cauchy-complete and Cauchy-maximal;
  the first is known for the `M` of `GX.EGeZeroSpearFamily.exists_instance_massive`, the second is the clause « Cauchy-maximal » of l.1566, `GX/BTZ/EGeZeroRegComplete.lean`; the instance is `GX.EGeZeroCaps.exists_instance`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace MeasureTheory
open scoped Real ContDiff ENNReal NNReal

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroBluntInside

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality
open EGeZeroSpears (none_ne_twoPi)
open CuspCauchy (IsSpacelikeSurface IsMetricallyComplete Len LipNear dr flatAt)
open Causal.Flat (localDensity localLength LocLipAt)

universe u v

/-! ## 1. The trace of a complete surface goes to `+∞` at the axis -/

section Trace

/-- The spiral from `w`: the radius goes from `|w|` to `|w| + Δ`, the angle turns by `α`. -/
noncomputable def spiral (w : ℂ) (Δ α s : ℝ) : ℂ := (w / (‖w‖ : ℂ)) * ((‖w‖ + s * Δ : ℝ) * Complex.exp ((α * s : ℝ) * Complex.I))

theorem norm_spiral {w : ℂ} (hw : w ≠ 0) {Δ α s : ℝ} (h : 0 ≤ ‖w‖ + s * Δ) : ‖spiral w Δ α s‖ = ‖w‖ + s * Δ := by
  have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [spiral, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_div, Complex.norm_real, Complex.norm_real, norm_norm, div_self h1, one_mul,
    mul_one, Real.norm_of_nonneg h]

theorem hasDerivAt_spiral (w : ℂ) (Δ α s : ℝ) : HasDerivAt (spiral w Δ α)
    ((w / (‖w‖ : ℂ)) * (((Δ : ℝ) + (‖w‖ + s * Δ : ℝ) * (α * Complex.I)) * Complex.exp ((α * s : ℝ) * Complex.I))) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((‖w‖ + s * Δ : ℝ) : ℂ)) (Δ : ℂ) s := by
    have := ((hasDerivAt_id s).mul_const Δ).const_add ‖w‖
    simpa using this.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => Complex.exp ((α * s : ℝ) * Complex.I)) (Complex.exp ((α * s : ℝ) * Complex.I) * (α * Complex.I)) s := by
    have h3 : HasDerivAt (fun s : ℝ => ((α * s : ℝ) : ℂ) * Complex.I) ((α : ℂ) * Complex.I) s := by
      have := ((hasDerivAt_id s).const_mul α).ofReal_comp.mul_const Complex.I
      simpa using this
    exact h3.cexp
  refine ((h1.mul h2).const_mul _).congr_deriv ?_
  ring

/-- The two numbers of `ds²` along the spiral: `r' = Δ` and `|z'|² = Δ² + α² r²`. -/
theorem spiral_speed {w : ℂ} (hw : w ≠ 0) {Δ α s : ℝ} (h : 0 < ‖w‖ + s * Δ) :
    dr (spiral w Δ α s) (deriv (spiral w Δ α) s) = Δ ∧ ‖deriv (spiral w Δ α) s‖ ^ 2 = Δ ^ 2 + (α * (‖w‖ + s * Δ)) ^ 2 := by
  have h1 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  have h2 : (w / (‖w‖ : ℂ)) ≠ 0 := div_ne_zero hw (by exact_mod_cast h1)
  have h3 : ((‖w‖ + s * Δ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have h4 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast h1
  rw [(hasDerivAt_spiral w Δ α s).deriv]
  constructor
  · rw [dr, norm_spiral hw h.le]
    have e : (w / (‖w‖ : ℂ)) * (((Δ : ℝ) + (‖w‖ + s * Δ : ℝ) * (α * Complex.I)) * Complex.exp ((α * s : ℝ) * Complex.I)) / spiral w Δ α s =
        ((Δ / (‖w‖ + s * Δ) : ℝ) : ℂ) + (α : ℝ) * Complex.I := by
      rw [spiral, Complex.ofReal_div]
      field_simp [Complex.exp_ne_zero]
    rw [e, show (((Δ / (‖w‖ + s * Δ) : ℝ) : ℂ) + (α : ℝ) * Complex.I).re = Δ / (‖w‖ + s * Δ) by
      simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]]
    exact mul_div_cancel₀ _ h.ne'
  · rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_div, Complex.norm_real, norm_norm, div_self h1, one_mul, mul_one, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp; ring

/-- **The length along the graph, over a spiral that at least doubles the radius**: with `K = 1 + 2π²`, at most `KΔ − (T(end) − T(start))`. -/
theorem sqrt_ds2_le {p : ℝ × ℂ} (hp : p.2 ≠ 0) {t Δ α r : ℝ} {b : ℂ} (hΔ : 0 < Δ) (h1 : dr p.2 b = Δ) (h2 : ‖b‖ ^ 2 = Δ ^ 2 + (α * r) ^ 2)
    (hα : |α| ≤ π) (hr : 0 ≤ r) (hr2 : r ≤ 2 * Δ) (h0 : 0 ≤ ds2 none p (t, b)) : Real.sqrt (ds2 none p (t, b)) ≤ (1 + 2 * π ^ 2) * Δ - t := by
  have e : ds2 none p (t, b) = -2 * t * Δ + (Δ ^ 2 + (α * r) ^ 2) := by rw [CuspCauchy.ds2_none hp, h1, h2]
  have h3 : (α * r) ^ 2 ≤ 4 * π ^ 2 * Δ ^ 2 := by
    rw [mul_pow, ← sq_abs α]
    have h4 : |α| ^ 2 ≤ π ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hα 2
    have h5 : r ^ 2 ≤ (2 * Δ) ^ 2 := pow_le_pow_left₀ hr hr2 2
    nlinarith [mul_le_mul h4 h5 (sq_nonneg _) (by positivity)]
  set X := ds2 none p (t, b)
  have h6 : 2 * Δ * ((1 + 2 * π ^ 2) * Δ - t) ≥ X + Δ ^ 2 := by nlinarith
  have h7 : Real.sqrt X * (2 * Δ) ≤ X + Δ ^ 2 := by nlinarith [sq_nonneg (Real.sqrt X - Δ), Real.sq_sqrt h0]
  nlinarith

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M} {n : ℕ∞}
  {e : OpenPartialHomeomorph M (ℝ × ℂ)} {T : ℂ → ℝ} {ρ : ℝ}

/-- A graph on a smooth space-like surface is smooth and space-like. -/
theorem contDiffAt_graph (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S) (he : IsEChart none e)
    (hT : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → ContinuousAt T z ∧ ((T z, z) : ℝ × ℂ) ∈ e.target ∧ e.symm (T z, z) ∈ S) {z : ℂ} (h0 : 0 < ‖z‖) (h1 : ‖z‖ < ρ) :
    ContDiffAt ℝ n T z ∧ ∀ b : ℂ, b ≠ 0 → 0 < ds2 none (T z, z) (fderiv ℝ T z b, b) := by
  obtain ⟨h2, h3, h4⟩ := hT z h0 h1
  have hz : z ≠ 0 := norm_pos_iff.1 h0
  have hr : e.symm (T z, z) ∈ Reg 𝐆 𝐗 M := by
    by_contra h
    have := (he.mem_sing_iff none_ne_twoPi (e.map_target h3)).1 h
    rw [e.right_inv h3] at this; exact hz this
  refine CuspCauchy.contDiffAt_of_graph hn he hz h2 h3 (CuspCauchy.ds2_none_vertical (p := (T z, z)) hz).le (hs _ h4 hr) ?_
  have h5 : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ρ} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  filter_upwards [h5.mem_nhds ⟨h0, h1⟩] with z' h' using (hT z' h'.1 h'.2).2.2

/-- **The length of a spiral of the graph** bounds the distance of its ends in the surface. -/
theorem edist_spiral_le (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S) (he : IsEChart none e)
    (hT : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → ContinuousAt T z ∧ ((T z, z) : ℝ × ℂ) ∈ e.target ∧ e.symm (T z, z) ∈ S) {w w' : ℂ} (h0 : 0 < ‖w‖)
    (h1 : 2 * ‖w‖ ≤ ‖w'‖) (h2 : ‖w'‖ < ρ) {x x' : S} (hx : (x : M) = e.symm (T w, w)) (hx' : (x' : M) = e.symm (T w', w')) :
    0 ≤ (1 + 2 * π ^ 2) * (‖w'‖ - ‖w‖) - (T w' - T w) ∧
      edist (Len.mk x) (Len.mk x') ≤ ENNReal.ofReal ((1 + 2 * π ^ 2) * (‖w'‖ - ‖w‖) - (T w' - T w)) := by
  have hw : w ≠ 0 := norm_pos_iff.1 h0
  set Δ := ‖w'‖ - ‖w‖ with hΔdef
  have hΔ : 0 < Δ := by linarith
  set α := Complex.arg (w' / w) with hα
  have hαπ : |α| ≤ π := Complex.abs_arg_le_pi _
  set sp := spiral w Δ α with hsp
  have hsp0 : sp 0 = w := by
    have : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    simp only [hsp, spiral]; simp; field_simp
  have hsp1 : sp 1 = w' := by
    have h3 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
    have h4 : (‖w‖ + 1 * Δ : ℝ) = ‖w‖ * ‖w' / w‖ := by rw [norm_div, hΔdef]; field_simp; ring
    have h5 := Complex.norm_mul_exp_arg_mul_I (w' / w)
    simp only [hsp, spiral]
    rw [h4, mul_one, Complex.ofReal_mul, mul_assoc, h5]
    field_simp
  have hnorm : ∀ s ∈ Icc (0 : ℝ) 1, ‖sp s‖ = ‖w‖ + s * Δ := fun s hs => norm_spiral hw (by nlinarith [hs.1])
  have hin : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ‖sp s‖ ∧ ‖sp s‖ < ρ := fun s hs => by
    rw [hnorm s hs]; constructor <;> nlinarith [hs.1, hs.2]
  have hsm : ∀ s ∈ Icc (0 : ℝ) 1, _ := fun s hs' => contDiffAt_graph hn hs he hT (hin s hs').1 (hin s hs').2
  have hspd : ∀ s, HasDerivAt sp (deriv sp s) s := fun s => (hasDerivAt_spiral w Δ α s).differentiableAt.hasDerivAt
  have hspc : ContDiff ℝ 1 sp := by
    have : ContDiff ℝ 1 (fun s : ℝ => (w / (‖w‖ : ℂ)) * ((‖w‖ + s * Δ : ℝ) * Complex.exp ((α * s : ℝ) * Complex.I))) := by
      have h3 : ContDiff ℝ 1 (fun s : ℝ => ((‖w‖ + s * Δ : ℝ) : ℂ)) := 
        Complex.ofRealCLM.contDiff.comp (f := fun s : ℝ => ‖w‖ + s * Δ) (contDiff_const.add (contDiff_id.mul contDiff_const))
      have h4 : ContDiff ℝ 1 (fun s : ℝ => ((α * s : ℝ) : ℂ)) := 
        Complex.ofRealCLM.contDiff.comp (f := fun s : ℝ => α * s) (contDiff_const.mul contDiff_id)
      exact contDiff_const.mul (h3.mul (h4.mul contDiff_const).cexp)
    exact this
  have hTd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => T (sp s)) (fderiv ℝ T (sp s) (deriv sp s)) s := fun s hs =>
    ((hsm s hs).1.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt.comp_hasDerivAt s (hspd s)
  -- the curve
  set cl : ℝ → ℝ := fun t => max 0 (min 1 t) with hcl
  have hclI : ∀ t, cl t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hclL : LipschitzWith 1 cl := (LipschitzWith.id.const_min 1).const_max 0
  have hcle : ∀ t ∈ Icc (0 : ℝ) 1, cl t = t := fun t ht => by simp only [hcl]; rw [min_eq_right ht.2, max_eq_right ht.1]
  set G : ℝ → ℝ × ℂ := fun t => (T (sp (cl t)), sp (cl t)) with hG
  have hGt : ∀ t, G t ∈ e.target := fun t => (hT _ (hin _ (hclI t)).1 (hin _ (hclI t)).2).2.1
  have hGL : ∀ t, LipNear G t := fun t => by
    have h3 : LipNear cl t := ⟨1, one_pos, 1, hclL.lipschitzOnWith⟩
    refine h3.comp_contDiffAt (g := fun s => (T (sp s), sp s)) ?_
    exact (((hsm _ (hclI t)).1.of_le (by exact_mod_cast hn)).comp (cl t) hspc.contDiffAt).prodMk hspc.contDiffAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t => (hGL t).continuousAt
  set g : ℝ → M := fun t => e.symm (G t) with hg
  have hgc : Continuous g := e.continuousOn_symm.comp_continuous hGc hGt
  have heg : ∀ t, e (g t) = G t := fun t => e.right_inv (hGt t)
  have hgs : ∀ t, g t ∈ e.source := fun t => e.map_target (hGt t)
  have hg0 : ∀ t, (e (g t)).2 ≠ 0 := fun t => by rw [heg]; exact norm_pos_iff.1 (hin _ (hclI t)).1
  have hgr : ∀ t, g t ∈ Reg 𝐆 𝐗 M := fun t => by
    by_contra h; exact hg0 t ((he.mem_sing_iff none_ne_twoPi (hgs t)).1 h)
  have hgL : ∀ t, LocLipAt flatAt g t := fun t =>
    (CuspCauchy.locLipAt_in_chart he hgc.continuousAt (hgs t) (hg0 t) (hgr t)).2 ((hGL t).congr (Eventually.of_forall fun s => (heg s).symm))
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have key := CuspCauchy.edist_le_of_curve (S := S) (x := x) (y := x') hgc (fun t => (hT _ (hin _ (hclI t)).1 (hin _ (hclI t)).2).2.2) hgL
    (by simp only [hg, hG]; rw [hcle 0 h01, hsp0, hx]) (by simp only [hg, hG]; rw [hcle 1 h11, hsp1, hx'])
  -- its length
  set K := 1 + 2 * π ^ 2 with hK
  set H : ℝ → ℝ := fun s => K * Δ * s - T (sp s) with hH
  set H' : ℝ → ℝ := fun s => K * Δ - fderiv ℝ T (sp s) (deriv sp s) with hH'
  have hHd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt H (H' s) s := fun s hs => by
    have := ((hasDerivAt_id s).const_mul (K * Δ)).sub (hTd s hs)
    rw [mul_one] at this; exact this
  have hdens : ∀ s ∈ Icc (0 : ℝ) 1, Real.sqrt (ds2 none (T (sp s), sp s) (fderiv ℝ T (sp s) (deriv sp s), deriv sp s)) ≤ H' s := fun s hs => by
    have h3 : 0 < ‖w‖ + s * Δ := by nlinarith [hs.1]
    obtain ⟨h4, h5⟩ := spiral_speed (α := α) hw h3
    have h6 : deriv sp s ≠ 0 := fun h => by
      rw [← hsp, h] at h5
      have : 0 < Δ ^ 2 := by positivity
      simp at h5; nlinarith [sq_nonneg (α * (‖w‖ + s * Δ))]
    exact sqrt_ds2_le (p := (T (sp s), sp s)) (norm_pos_iff.1 (hin s hs).1) hΔ h4 h5 hαπ h3.le (by nlinarith [hs.2]) ((hsm s hs).2 _ h6).le
  have hH0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 ≤ H' s := fun s hs => (Real.sqrt_nonneg _).trans (hdens s hs)
  have hHc : ContinuousOn H (Icc 0 1) := fun s hs => (hHd s hs).continuousAt.continuousWithinAt
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hHc (fun s hs => hHd s (Ioo_subset_Icc_self hs)) fun s hs => hH0 s (Ioo_subset_Icc_self hs)
  have hval : ∫ s in Ioc (0 : ℝ) 1, H' s = K * Δ - (T w' - T w) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hHc
      (fun s hs => hHd s (Ioo_subset_Icc_self hs)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 hint)]
    simp only [hH, hsp0, hsp1]; ring
  refine ⟨hval ▸ setIntegral_nonneg measurableSet_Ioc fun s hs => hH0 s (Ioc_subset_Icc_self hs), key.trans ?_⟩
  rw [← hval, ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => hH0 s (Ioc_subset_Icc_self hs)))]
  refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).2 ?_)
  have hne : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
  filter_upwards [hne] with t ht1 ht
  have htI : t ∈ Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have htc := Ioo_subset_Icc_self htI
  have h3 : HasDerivAt (fun s => e (g s)) (fderiv ℝ T (sp t) (deriv sp t), deriv sp t) t := by
    refine ((hTd t htc).prodMk (hspd t)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds htI.1 htI.2] with s hs
    rw [heg]; simp only [hG]; rw [hcle s (Ioo_subset_Icc_self hs)]
  rw [CuspCauchy.localDensity_in_chart he hgc.continuousAt (hgs t) (hg0 t) (hgr t) h3, heg]
  simp only [hG]; rw [hcle t htc]
  exact ENNReal.ofReal_le_ofReal (hdens t htc)

/-- **The trace of a complete surface goes to `+∞` at the axis** (l.1602, « Since `Σ₀` is complete, […] `lim τ₀ = +∞` »): `S` is a smooth space-like Cauchy surface,
metrically complete, and contains the graph of a continuous `T`, bounded below, over a punctured disc, in a chart into `𝔼₀` that is defined near this graph only. If the
points of the graph have no limit in `M` when they converge to the axis at a finite height, `T → +∞`. -/
theorem tendsto_atTop_of_complete (hM : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S)
    (hc : IsMetricallyComplete S) (he : IsEChart none e) (hρ : 0 < ρ)
    (hT : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → ContinuousAt T z ∧ ((T z, z) : ℝ × ℂ) ∈ e.target ∧ e.symm (T z, z) ∈ S) {a : ℝ}
    (ha : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → a ≤ T z)
    (hno : ∀ (u : ℕ → ℂ) (t : ℝ), (∀ i, 0 < ‖u i‖ ∧ ‖u i‖ < ρ) → Tendsto u atTop (𝓝 0) → Tendsto (fun i => T (u i)) atTop (𝓝 t) →
      ∀ m : M, ¬ Tendsto (fun i => e.symm (T (u i), u i)) atTop (𝓝 m)) : Tendsto T (𝓝[≠] 0) atTop := by
  rw [tendsto_atTop]
  intro A
  by_contra hA
  rw [Filter.not_eventually] at hA
  have hP : ∀ ε : ℝ, ∃ z : ℂ, 0 < ε → 0 < ‖z‖ ∧ ‖z‖ < ε ∧ T z < A := fun ε => by
    by_cases hε : 0 < ε
    · obtain ⟨z, h1, h2, h3⟩ := (hA.and_eventually (inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hε)) self_mem_nhdsWithin)).exists
      exact ⟨z, fun _ => ⟨norm_pos_iff.2 h3, by simpa using h2, not_le.1 h1⟩⟩
    · exact ⟨0, fun h => absurd h hε⟩
  choose P hP using hP
  set u : ℕ → ℂ := fun i => (fun z => P (‖z‖ / 2))^[i] (P ρ) with hu
  have hsucc : ∀ i, u (i + 1) = P (‖u i‖ / 2) := fun i => Function.iterate_succ_apply' _ _ _
  have hinv : ∀ i, 0 < ‖u i‖ ∧ ‖u i‖ < ρ ∧ T (u i) < A := fun i => by
    induction i with
    | zero => exact hP ρ hρ
    | succ i ih =>
      obtain ⟨h1, h2, h3⟩ := hP (‖u i‖ / 2) (half_pos ih.1)
      rw [hsucc]; exact ⟨h1, by linarith [ih.2.1], h3⟩
  have hhalf : ∀ i, 2 * ‖u (i + 1)‖ ≤ ‖u i‖ := fun i => by
    have := (hP (‖u i‖ / 2) (half_pos (hinv i).1)).2.1
    rw [hsucc]; linarith
  have hu0 : Tendsto u atTop (𝓝 0) := by
    have h1 : ∀ i, ‖u i‖ ≤ ‖u 0‖ * (1 / 2) ^ i := fun i => by
      induction i with
      | zero => simp
      | succ i ih => rw [pow_succ]; linarith [hhalf i]
    refine squeeze_zero_norm h1 ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)).const_mul ‖u 0‖
  let x : ℕ → S := fun i => ⟨e.symm (T (u i), u i), (hT _ (hinv i).1 (hinv i).2.1).2.2⟩
  set K := 1 + 2 * π ^ 2 with hK
  set d : ℕ → ℝ := fun i => K * (‖u i‖ - ‖u (i + 1)‖) - (T (u i) - T (u (i + 1))) with hd
  have hd1 : ∀ i, 0 ≤ d i ∧ edist (Len.mk (x (i + 1))) (Len.mk (x i)) ≤ ENNReal.ofReal (d i) := fun i =>
    edist_spiral_le hn hs he hT (hinv (i + 1)).1 (hhalf i) (hinv i).2.1 rfl rfl
  have hsum : Summable d := by
    refine summable_of_sum_range_le (c := K * ‖u 0‖ - T (u 0) + A) (fun i => (hd1 i).1) fun N => ?_
    have e1 : ∑ i ∈ Finset.range N, d i = (K * ‖u 0‖ - T (u 0)) - (K * ‖u N‖ - T (u N)) := by
      rw [← Finset.sum_range_sub' (fun i => K * ‖u i‖ - T (u i))]
      exact Finset.sum_congr rfl fun i _ => by simp only [hd]; ring
    rw [e1]
    have h1 : 0 ≤ K * ‖u N‖ := by positivity
    linarith [(hinv N).2.2]
  have hcs : CauchySeq fun i => Len.mk (x i) := by
    refine cauchySeq_of_edist_le_of_tsum_ne_top (fun i => ENNReal.ofReal (d i)) (fun i => ?_) ?_
    · rw [edist_comm]; exact (hd1 i).2
    · rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => (hd1 i).1) hsum]; exact ENNReal.ofReal_ne_top
  haveI : CompleteSpace (Len S) := hc
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcs
  have hlim := ((CuspCauchy.continuous_len hM hG hS hn hs).tendsto y).comp hy
  obtain ⟨t, -, φ, hφ, ht⟩ := (isCompact_Icc (a := a) (b := A)).tendsto_subseq (x := fun i => T (u i))
    fun i => ⟨ha _ (hinv i).1 (hinv i).2.1, (hinv i).2.2.le⟩
  exact hno (u ∘ φ) t (fun i => ⟨(hinv _).1, (hinv _).2.1⟩) (hu0.comp hφ.tendsto_atTop) ht _ (hlim.comp hφ.tendsto_atTop)

end Trace

/-! ## 2. Charts -/

section Charts

variable {M : Type u} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {N : Type v} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N]
  {C : Causal.Causality M}

/-- **A chart into `𝔼₀`, read in the source of an open embedding.** -/
theorem exists_pulled_chart [Nonempty N] {k : N → M} (hk : IsAEMorphism 𝐆 𝐗 k) (ho : IsOpenEmbedding k) {e : OpenPartialHomeomorph M (ℝ × ℂ)}
    (he : IsEChart none e) : ∃ e' : OpenPartialHomeomorph N (ℝ × ℂ), IsEChart none e' ∧ (∀ x, x ∈ e'.target ↔ x ∈ e.target ∧ e.symm x ∈ range k) ∧
      (∀ y, y ∈ e'.source ↔ k y ∈ e.source) ∧ (∀ y, e' y = e (k y)) ∧ ∀ x ∈ e'.target, k (e'.symm x) = e.symm x := by
  set κ := ho.toOpenPartialHomeomorph k with hκ
  set e' := κ.trans e with he'
  have hsrc : ∀ y, y ∈ e'.source ↔ k y ∈ e.source := fun y => by simp [he', hκ]
  have htar : ∀ x, x ∈ e'.target ↔ x ∈ e.target ∧ e.symm x ∈ range k := fun x => by
    rw [he', OpenPartialHomeomorph.trans_target]; simp [hκ]
  refine ⟨e', ?_, htar, hsrc, fun y => rfl, fun x hx => ?_⟩
  · let O : Opens N := ⟨e'.source, e'.open_source⟩
    let U : Opens M := ⟨e.source, e.open_source⟩
    haveI : LocallyConnectedSpace U := (EGeZeroSpears.co.symm.isOpenEmbedding.comp
      (e.open_target.isOpenEmbedding_subtypeVal.comp e.toHomeomorphSourceTarget.isOpenEmbedding)).locallyConnectedSpace
    let g : O → U := fun y => ⟨k y, (hsrc y).1 y.2⟩
    have hoO : IsOpenEmbedding (k ∘ (Subtype.val : O → N)) := ho.comp O.isOpen.isOpenEmbedding_subtypeVal
    haveI : LocallyConnectedSpace O := (IsOpenEmbedding.of_comp g U.isOpen.isOpenEmbedding_subtypeVal
      (show IsOpenEmbedding (Subtype.val ∘ g) from hoO)).locallyConnectedSpace
    have hkO : IsAEMorphism 𝐆 𝐗 (k ∘ (Subtype.val : O → N)) := hk.comp (isAEMorphism_opensSingular_val O)
    have hg : IsAEMorphism 𝐆 𝐗 g := isAEMorphism_of_val_comp U hkO
    have he0 : IsAEMorphism 𝐆 𝐗 (fun y : U => (eCoord none).symm (e y)) := he
    exact he0.comp hg
  · have h1 := e'.right_inv hx
    have h2 : k (e'.symm x) ∈ e.source := (hsrc _).1 (e'.map_target hx)
    rw [← e.left_inv h2]; exact congrArg e.symm h1

/-- The relations of `𝔼₀` between two points of a spear hold in `M`. -/
theorem le_spear (hM : IsSpacetime C) {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {v R : ℝ} (hsub : E0Spear.spear v R ⊆ e.target) {x y : E0}
    (hx : x ∈ E0Spear.spear v R) (hy : y ∈ E0Spear.spear v R) (h : E0.Le x y) : C.le ⊤ (e.symm x) (e.symm y) :=
  EGeZeroSpears.le_of_chart hM he (O := ⟨e.target, e.open_target⟩) subset_rfl (hsub hx) (hsub hy)
    (E0Spear.le_of_le_top_of_mem_spear hsub hx hy (E0.le_top_iff.2 h))

/-- `GX.EGeZeroTube.past_img_spear` for a chart: the past of a spear is made of the spear and of the past of its head. -/
theorem past_spear {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic)
    {e : OpenPartialHomeomorph M (ℝ × ℂ)} (he : IsEChart none e) {v R : ℝ} (hR : 0 < R)
    (hsub : E0Spear.spear v R ⊆ e.target) {y z : M} (hy : y ∈ e.symm '' E0Spear.spear v R) (hzy : C.le ⊤ z y) :
    z ∈ e.symm '' E0Spear.spear v R ∨ ∃ x ∈ E0Spear.spearHead v R, C.le ⊤ z (e.symm x) := by
  obtain ⟨W, f, hW, hf, hfo, hfe⟩ := CuspCauchy.exists_param he
  have hsW : EGeZeroSpears.spear v R ⊆ W := by
    rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear v R) => hsub hx
  have hhs : E0Spear.spearHead v R ⊆ e.target := fun x hx => hsub ⟨hx.1.ge, hx.2⟩
  have e1 := CuspCauchy.img_eq hW hfe hsub
  have e2 := CuspCauchy.img_eq hW hfe hhs
  rcases EGeZeroTube.past_img_spear hM hG hf hfo hR hsW (y := y) (z := z) (by rw [← e1] at hy; exact hy) hzy with h | ⟨w, hw, hzw⟩
  · left; rw [← e1]; exact h
  · right
    have hw' : w ∈ e.symm '' E0Spear.spearHead v R := by rw [← e2]; exact hw
    obtain ⟨x, hx, rfl⟩ := hw'
    exact ⟨x, hx, hzw⟩

end Charts

/-! ## 3. The setting, and the trace near the axis -/

section Inside

variable {M₀ Y : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] [TopologicalSpace Y] [SingularGXStructure 𝐆 𝐗 Y]
  {C₀ : Causal.Causality M₀} {D : Causal.Causality Y} {A : Opens Y} {k : M₀ → Y} {S₀ : Set M₀}

/-- **The setting of Step 1** (l.1596, « Without loss of generality, we assume `M₀ ⊂ M₁ ⊂ M₂` »): `Y` is `M₂`, `A ⊆ Y` is `M₁`, causally convex, and `k` is an
isomorphism of `M₀` onto `reg_{>0}(M₁)`, the set of the points of `A` that are not BTZ. -/
structure IsInner (C₀ : Causal.Causality M₀) (D : Causal.Causality Y) (A : Opens Y) (k : M₀ → Y) : Prop where
  source : IsSpacetime C₀
  target : IsSpacetime D
  gh_source : C₀.GloballyHyperbolic
  gh_target : D.GloballyHyperbolic
  mor : IsAEMorphism 𝐆 𝐗 k
  emb : IsOpenEmbedding k
  conv : D.CausallyConvexIn (A : Set Y) ⊤
  mem_range_iff : ∀ y, y ∈ range k ↔ y ∈ A ∧ y ∉ singType Y 0

omit [SingularGXStructure 𝐆 𝐗 Y] in
theorem conv_out {G : Set Y} (hG : D.CausallyConvexIn G ⊤) {a b y : Y} (ha : a ∈ G) (hb : b ∈ G) (h1 : D.le ⊤ a y) (h2 : D.le ⊤ y b) : y ∈ G :=
  hG.2 a ha b hb (Causal.Causality.mem_diamond.2 ⟨h1, h2⟩)

theorem mem_singType_chart {e : OpenPartialHomeomorph Y (ℝ × ℂ)} (he : IsEChart none e) {x : ℝ × ℂ} (hx : x ∈ e.target) :
    e.symm x ∈ singType Y 0 ↔ x.2 = 0 := by
  have h := he.mem_sing_iff none_ne_twoPi (e.map_target hx)
  rw [e.right_inv hx] at h
  exact ⟨fun h' => h.1 h'.1, fun h' => ⟨h.2 h', hasType_of_isEChart he (e.map_target hx)⟩⟩

theorem mem_spear_vert {v R t : ℝ} {z : ℂ} (h1 : ‖z‖ ≤ R) (h2 : v + ‖z‖ / 2 ≤ t) : ((t, z) : E0) ∈ E0Spear.spear v R :=
  ⟨by simp only [E0.fcoord, E0.rad]; linarith, h1⟩

namespace IsInner

variable (h : IsInner C₀ D A k)
include h

/-- `M₀` is causally convex in `M₂`: a point before a point that is not BTZ is not BTZ. -/
theorem conv_range : D.CausallyConvexIn (range k) ⊤ := by
  refine ⟨subset_univ _, fun a ha b hb y hy => ?_⟩
  obtain ⟨h1, h2⟩ := Causal.Causality.mem_diamond.1 hy
  exact (h.mem_range_iff y).2 ⟨conv_out h.conv ((h.mem_range_iff a).1 ha).1 ((h.mem_range_iff b).1 hb).1 h1 h2,
    fun hy0 => ((h.mem_range_iff a).1 ha).2 ((singularFlatAxioms h.target).mem_sing_zero_of_le hy0 h1)⟩

theorem le_iff (a b : M₀) : D.le ⊤ (k a) (k b) ↔ C₀.le ⊤ a b := by
  rw [← EGeZeroAbsMax.le_range_iff h.source h.target h.mor h.emb.injective (V := ⟨range k, h.emb.isOpen_range⟩) rfl a b]
  exact ⟨fun h' => Causal.Causality.le_of_causallyConvexIn (singularFlatAxioms h.target).causallyArcConnected h.conv_range subset_rfl
    ⟨a, rfl⟩ ⟨b, rfl⟩ h', D.le_mono le_top⟩

variable {e : OpenPartialHomeomorph Y (ℝ × ℂ)} {v R : ℝ} (he : IsEChart none e) (hR : 0 < R) (hsub : E0Spear.spear v R ⊆ e.target)
  (hS : C₀.IsCauchySurface S₀)
include he hR hsub hS

/-- **Near the vertex the points of the head are in `M₀`, strictly below `Σ₀`** (steps 2 and 3 of the route): an in-falling null ray `f = b` of `M₀` ends on the axis,
out of `M₀`, so it does not stay in the compact set `J⁺(Σ₀) ∩ J⁻(y)`. -/
theorem exists_low (hvA : e.symm (v, 0) ∈ A) : ∃ ρ, 0 < ρ ∧ ρ < R ∧ ∀ z : ℂ, ‖z‖ ≤ ρ → e.symm (v + ‖z‖ / 2, z) ∈ A ∧
    (z ≠ 0 → ∃ m : M₀, k m = e.symm (v + ‖z‖ / 2, z) ∧ m ∈ C₀.Jminus ⊤ S₀ ∧ m ∉ S₀) := by
  haveI := h.target.t2
  have hcs := EGeZeroTube.cauchySide h.source h.gh_source hS
  have hac := EGeZeroTube.isAcausal h.source h.gh_source hS
  have hvt : ((v, 0) : ℝ × ℂ) ∈ e.target := hsub (E0Spear.vertex_mem_spear hR.le)
  -- a neighbourhood of the vertex in `M₁`
  have hO : ∀ᶠ x in 𝓝 ((v, 0) : ℝ × ℂ), e.symm x ∈ A := (e.continuousAt_symm hvt).eventually (A.isOpen.mem_nhds hvA)
  obtain ⟨η, hη, hηA⟩ := Metric.eventually_nhds_iff.1 hO
  have hηA' : ∀ x : ℝ × ℂ, |x.1 - v| < η → ‖x.2‖ < η → e.symm x ∈ A := fun x h1 h2 => hηA (by
    rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]; exact max_lt h1 h2)
  set b := v + η / 2 with hb
  set s₀ := min (η / 2) (R / 2) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by linarith) (by linarith)
  have hs₀η : s₀ ≤ η / 2 := min_le_left _ _
  have hs₀R : s₀ ≤ R / 2 := min_le_right _ _
  have hvb : v < b := by linarith
  -- the in-falling ray `f = b`
  let q : ℝ → E0 := fun s => EGeZeroBluntSpear.pt b s
  have hqs : ∀ s ∈ Icc 0 s₀, q s ∈ E0Spear.spear v R := fun s hs =>
    ⟨by rw [EGeZeroBluntSpear.fcoord_pt b hs.1]; exact hvb.le, by rw [EGeZeroBluntSpear.rad_pt b hs.1]; linarith [hs.2]⟩
  have hq2 : ∀ s, 0 ≤ s → ‖(q s).2‖ = s := fun s hs => EGeZeroBluntSpear.rad_pt b hs
  have hqm : ∀ s ∈ Ioc 0 s₀, e.symm (q s) ∈ range k := fun s hs => by
    refine (h.mem_range_iff _).2 ⟨hηA' _ ?_ ?_, fun h0 => ?_⟩
    · show |b + s / 2 - v| < η
      rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · rw [hq2 s hs.1.le]; linarith [hs.2]
    · have := (mem_singType_chart he (hsub (hqs s ⟨hs.1.le, hs.2⟩))).1 h0
      have h1 := hq2 s hs.1.le
      rw [this, norm_zero] at h1; exact hs.1.ne h1
  haveI : Nonempty M₀ := ⟨(hqm s₀ ⟨hs₀0, le_rfl⟩).choose⟩
  choose! m hm using hqm
  have hmle : ∀ s ∈ Ioc 0 s₀, C₀.le ⊤ (m s) (m s₀) := fun s hs => by
    have h1 : s₀ ∈ Ioc 0 s₀ := ⟨hs₀0, le_rfl⟩
    rw [← h.le_iff, hm s hs, hm s₀ h1]
    exact le_spear h.target he hsub (hqs s ⟨hs.1.le, hs.2⟩) (hqs s₀ ⟨hs₀0.le, le_rfl⟩) (EGeZeroBluntSpear.pt_le b hs.1.le hs.2)
  obtain ⟨s₁, hs₁, hms₁⟩ : ∃ s ∈ Ioc 0 s₀, m s ∈ C₀.Jminus ⊤ S₀ := by
    by_contra hcon
    push Not at hcon
    have hK := (hcs.isCompact_future (m s₀)).image h.emb.continuous
    have hq0 : Tendsto (fun s => e.symm (q s)) (𝓝[>] 0) (𝓝 (e.symm (b, 0))) := by
      have h1 : Tendsto q (𝓝 0) (𝓝 ((b, 0) : E0)) := by
        have : Continuous q := by simp only [q, EGeZeroBluntSpear.pt]; fun_prop
        have h2 := this.tendsto 0
        rwa [show q 0 = ((b, 0) : E0) by simp [q, EGeZeroBluntSpear.pt]] at h2
      exact ((e.continuousAt_symm (hsub (E0Spear.axis_mem_spear hR.le hvb.le))).tendsto.comp h1).mono_left nhdsWithin_le_nhds
    have h2 : e.symm (b, 0) ∈ k '' (C₀.Jplus ⊤ S₀ ∩ C₀.Jminus ⊤ {m s₀}) := by
      refine hK.isClosed.mem_of_tendsto hq0 ?_
      filter_upwards [Ioc_mem_nhdsGT hs₀0] with s hs
      exact ⟨m s, ⟨(hcs.cover (m s)).resolve_right (hcon s hs), m s₀, rfl, hmle s hs⟩, hm s hs⟩
    obtain ⟨m', -, hm'⟩ := h2
    exact ((h.mem_range_iff _).1 ⟨m', hm'⟩).2 ((mem_singType_chart he (hsub (E0Spear.axis_mem_spear hR.le hvb.le))).2 rfl)
  obtain ⟨σ, hσ, hsσ⟩ := hms₁
  -- the points near the vertex
  have hc : Tendsto (fun z : ℂ => ((v + ‖z‖ / 2, z) : ℝ × ℂ)) (𝓝 0) (𝓝 (v, 0)) := by
    have : Continuous (fun z : ℂ => ((v + ‖z‖ / 2, z) : ℝ × ℂ)) := by fun_prop
    simpa using this.tendsto 0
  have hq1 : 0 < E0.rad (q s₁) := by rw [EGeZeroBluntSpear.rad_pt b hs₁.1.le]; exact hs₁.1
  have hq1' : v < E0.fcoord (q s₁) := by rw [EGeZeroBluntSpear.fcoord_pt b hs₁.1.le]; exact hvb
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 ((hc.eventually hO).and (hc.eventually (EGeZeroBluntSpear.eventually_le hq1 hq1')))
  refine ⟨min (ρ / 2) (R / 2), lt_min (by linarith) (by linarith), (min_le_right _ _).trans_lt (by linarith), fun z hz => ?_⟩
  have hzR : ‖z‖ ≤ R := hz.trans ((min_le_right _ _).trans (by linarith))
  obtain ⟨h1, h2⟩ := hρ' (y := z) (by rw [dist_zero_right]; linarith [hz.trans (min_le_left _ _)])
  have hzs : ((v + ‖z‖ / 2, z) : E0) ∈ E0Spear.spear v R := mem_spear_vert hzR le_rfl
  refine ⟨h1, fun hz0 => ?_⟩
  obtain ⟨m', hm'⟩ := (h.mem_range_iff _).2 ⟨h1, fun h0 => hz0 ((mem_singType_chart he (hsub hzs)).1 h0)⟩
  have h3 : C₀.le ⊤ m' (m s₁) := by
    rw [← h.le_iff, hm', hm s₁ hs₁]
    exact le_spear h.target he hsub hzs (hqs s₁ ⟨hs₁.1.le, hs₁.2⟩) h2
  refine ⟨m', hm', ⟨σ, hσ, C₀.le_trans h3 hsσ⟩, fun hmS => ?_⟩
  have h4 := hac _ hmS _ hσ (C₀.le_trans h3 hsσ)
  have h5 : m s₁ = m' := h.gh_source.1 (h4 ▸ hsσ) h3
  have h6 : (v + ‖z‖ / 2, z) = q s₁ := e.symm.injOn (hsub hzs) (hsub (hqs s₁ ⟨hs₁.1.le, hs₁.2⟩)) (by rw [← hm', ← hm s₁ hs₁, h5])
  have h7 := hq1'
  rw [← h6] at h7
  simp only [E0.fcoord, E0.rad] at h7; linarith

/-- **A vertical null ray of `M₂` that starts in `M₀` below `Σ₀` meets `Σ₀`**, before it leaves `M₀`. -/
theorem vertical_meets {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ ≤ R) {t₀ : ℝ} (ht₀ : v + ‖z‖ / 2 ≤ t₀) {m₀ : M₀} (hm₀ : k m₀ = e.symm (t₀, z))
    (hm₀S : m₀ ∈ C₀.Jminus ⊤ S₀) : ∃ t, t₀ ≤ t ∧ ∃ m ∈ S₀, k m = e.symm (t, z) := by
  haveI := h.target.t2
  have hcs := EGeZeroTube.cauchySide h.source h.gh_source hS
  obtain ⟨hac, hJp, hJm, hcov, hint⟩ := CuspCauchy.cauchy_facts h.source h.gh_source hS
  have hmem : ∀ t, t₀ ≤ t → ((t, z) : E0) ∈ E0Spear.spear v R := fun t ht => mem_spear_vert hz (ht₀.trans ht)
  have hreg : ∀ t, t₀ ≤ t → e.symm (t, z) ∉ singType Y 0 := fun t ht h0 => hz0 ((mem_singType_chart he (hsub (hmem t ht))).1 h0)
  have hle : ∀ s t, t₀ ≤ s → s ≤ t → D.le ⊤ (e.symm (s, z)) (e.symm (t, z)) := fun s t hs hst =>
    le_spear h.target he hsub (hmem s hs) (hmem t (hs.trans hst)) (EGeZeroBluntSpear.le_vert z hst)
  let γ : ℝ → Y := fun t => e.symm (max t t₀, z)
  have hγc : Continuous γ := e.continuousOn_symm.comp_continuous (by fun_prop) fun t => hsub (hmem _ (le_max_right t t₀))
  have hγ : ∀ t, t₀ ≤ t → γ t = e.symm (t, z) := fun t ht => by simp only [γ, max_eq_left ht]
  obtain ⟨t₁, ht₁, m₁, hm₁, hm₁S⟩ : ∃ t₁, t₀ ≤ t₁ ∧ ∃ m, k m = e.symm (t₁, z) ∧ m ∈ C₀.Jplus ⊤ S₀ := by
    by_contra hcon
    push Not at hcon
    have hK := (hcs.isCompact_past m₀).image h.emb.continuous
    have h1 : γ ⁻¹' range k = γ ⁻¹' (k '' (C₀.Jminus ⊤ S₀ ∩ C₀.Jplus ⊤ {m₀})) := by
      ext t
      refine ⟨fun ⟨m, hm⟩ => ⟨m, ⟨(hcov m).resolve_left (hcon _ (le_max_right t t₀) m hm), m₀, rfl, ?_⟩, hm⟩, fun ⟨m, _, hm⟩ => ⟨m, hm⟩⟩
      rw [← h.le_iff, hm₀, hm]; exact hle _ _ le_rfl (le_max_right t t₀)
    have h2 : IsClopen (γ ⁻¹' range k) := ⟨by rw [h1]; exact hK.isClosed.preimage hγc, h.emb.isOpen_range.preimage hγc⟩
    have h3 := h2.eq_univ ⟨t₀, m₀, hm₀.trans (hγ t₀ le_rfl).symm⟩
    rw [h1] at h3
    have hB := CuspCauchy.isClosed_image_spear h.target h.gh_target he hR hsub
    have h4 : IsCompact (Prod.fst ∘ e '' (k '' (C₀.Jminus ⊤ S₀ ∩ C₀.Jplus ⊤ {m₀}) ∩ e.symm '' E0Spear.spear v R)) := by
      refine (hK.inter_right hB).image_of_continuousOn (continuous_fst.comp_continuousOn (e.continuousOn.mono ?_))
      rintro _ ⟨-, x, hx, rfl⟩; exact e.map_target (hsub hx)
    obtain ⟨B, hB'⟩ := h4.bddAbove
    have h5 : t₀ ≤ max t₀ (B + 1) := le_max_left _ _
    have h6 := hB' ⟨γ (max t₀ (B + 1)), ⟨by have : max t₀ (B + 1) ∈ (univ : Set ℝ) := trivial
                                            rw [← h3] at this; exact this, by rw [hγ _ h5]; exact ⟨_, hmem _ h5, rfl⟩⟩, rfl⟩
    rw [comp_apply, hγ _ h5, e.right_inv (hsub (hmem _ h5))] at h6
    have := le_max_right t₀ (B + 1)
    simp only at h6; linarith
  have hr : ∀ t : Icc t₀ t₁, ∃ m, k m = e.symm (t, z) := fun t =>
    conv_out h.conv_range ⟨m₀, rfl⟩ ⟨m₁, rfl⟩ (by rw [hm₀]; exact hle _ _ le_rfl t.2.1) (by rw [hm₁]; exact hle _ _ t.2.1 t.2.2)
  choose δ hδ using hr
  have hδc : Continuous δ := by
    refine h.emb.isInducing.continuous_iff.2 ?_
    have : k ∘ δ = fun t : Icc t₀ t₁ => γ t := by funext t; rw [comp_apply, hδ, hγ _ t.2.1]
    rw [this]; exact hγc.comp continuous_subtype_val
  haveI : PreconnectedSpace (Icc t₀ t₁) := Subtype.preconnectedSpace isPreconnected_Icc
  obtain ⟨t, -, ht⟩ := isPreconnected_closed_iff.1 (isPreconnected_univ (α := Icc t₀ t₁)) _ _ (hJp.preimage hδc) (hJm.preimage hδc) (fun t _ => hcov (δ t))
    ⟨⟨t₁, ht₁, le_rfl⟩, trivial, by
      show δ ⟨t₁, ht₁, le_rfl⟩ ∈ C₀.Jplus ⊤ S₀
      rw [h.emb.injective ((hδ ⟨t₁, ht₁, le_rfl⟩).trans hm₁.symm)]; exact hm₁S⟩
    ⟨⟨t₀, le_rfl, ht₁⟩, trivial, by
      show δ ⟨t₀, le_rfl, ht₁⟩ ∈ C₀.Jminus ⊤ S₀
      rw [h.emb.injective ((hδ ⟨t₀, le_rfl, ht₁⟩).trans hm₀.symm)]; exact hm₀S⟩
  exact ⟨t, t.2.1, δ t, hint _ ht.1 ht.2, hδ t⟩

/-- **The trace of `Σ₀` is a graph over a punctured disc** (l.1601), before one knows that the regular part of the spear is in `M₀`. -/
theorem exists_graph (hvA : e.symm (v, 0) ∈ A) : ∃ (ρ : ℝ) (τ : ℂ → ℝ), 0 < ρ ∧ ρ < R ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → e.symm (v + ‖z‖ / 2, z) ∈ A) ∧
    ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → v + ‖z‖ / 2 < τ z ∧ ContinuousAt τ z ∧ ∃ m ∈ S₀, k m = e.symm (τ z, z) := by
  obtain ⟨ρ, hρ, hρR, hlow⟩ := h.exists_low he hR hsub hS hvA
  obtain ⟨hac, hJp, hJm, hcov, hint⟩ := CuspCauchy.cauchy_facts h.source h.gh_source hS
  have hex : ∀ z : ℂ, ∃ t : ℝ, 0 < ‖z‖ → ‖z‖ ≤ ρ → v + ‖z‖ / 2 < t ∧ ∃ m ∈ S₀, k m = e.symm (t, z) := fun z => by
    by_cases hz : 0 < ‖z‖ ∧ ‖z‖ ≤ ρ
    · obtain ⟨m₀, h1, h2, h3⟩ := (hlow z hz.2).2 (norm_pos_iff.1 hz.1)
      obtain ⟨t, ht, m, hm, hmt⟩ := h.vertical_meets he hR hsub hS (norm_pos_iff.1 hz.1) (hz.2.trans hρR.le) le_rfl h1 h2
      refine ⟨t, fun _ _ => ⟨lt_of_le_of_ne ht fun h' => h3 ?_, m, hm, hmt⟩⟩
      rw [h.emb.injective (h1.trans (by rw [h', hmt]))]; exact hm
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hz⟩
  choose τ hτ using hex
  refine ⟨ρ, τ, hρ, hρR, fun z hz => (hlow z hz).1, fun z h0 h1 => ?_⟩
  obtain ⟨h2, m, hm, hmz⟩ := hτ z h0 h1.le
  refine ⟨h2, ?_, m, hm, hmz⟩
  have hopen : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ρ} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hnear := hopen.mem_nhds ⟨h0, h1⟩
  have hspt : ∀ {z : ℂ} {t : ℝ}, ‖z‖ < ρ → v + ‖z‖ / 2 ≤ t → ((t, z) : E0) ∈ E0Spear.spear v R := fun h1 h2 => mem_spear_vert (h1.le.trans hρR.le) h2
  have hle : ∀ {z : ℂ} {s t : ℝ}, ‖z‖ < ρ → v + ‖z‖ / 2 ≤ s → s ≤ t → D.le ⊤ (e.symm (s, z)) (e.symm (t, z)) := fun h1 h2 h3 =>
    le_spear h.target he hsub (hspt h1 h2) (hspt h1 (h2.trans h3)) (EGeZeroBluntSpear.le_vert _ h3)
  have hcont : ∀ {t : ℝ}, v + ‖z‖ / 2 ≤ t → ContinuousAt (fun z' : ℂ => e.symm (t, z')) z := fun ht =>
    ContinuousAt.comp (f := fun z' : ℂ => ((_, z') : ℝ × ℂ)) (e.continuousAt_symm (hsub (hspt h1 ht))) (by fun_prop)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · set a' := max a ((τ z + (v + ‖z‖ / 2)) / 2) with ha'
    have h3 : a' < τ z := max_lt ha (by linarith)
    have h4 : v + ‖z‖ / 2 < a' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    obtain ⟨m₀, h5, -, -⟩ := (hlow z h1.le).2 (norm_pos_iff.1 h0)
    obtain ⟨m', hm'⟩ := conv_out h.conv_range ⟨m₀, rfl⟩ ⟨m, rfl⟩ (by rw [h5]; exact hle h1 le_rfl h4.le) (by rw [hmz]; exact hle h1 h4.le h3.le)
    have h6 : m' ∉ C₀.Jplus ⊤ S₀ := fun h' => by
      have h7 : m' ∈ S₀ := hint m' h' ⟨m, hm, by rw [← h.le_iff, hm', hmz]; exact hle h1 h4.le h3.le⟩
      have h8 := hac _ h7 _ hm (by rw [← h.le_iff, hm', hmz]; exact hle h1 h4.le h3.le)
      have h9 := e.symm.injOn (hsub (hspt h1 h4.le)) (hsub (hspt h1 h2.le)) (hm'.symm.trans (by rw [h8, hmz]))
      exact h3.ne (congrArg Prod.fst h9)
    have hU : ∀ᶠ z' in 𝓝 z, e.symm (a', z') ∈ k '' (C₀.Jplus ⊤ S₀)ᶜ :=
      (hcont h4.le).eventually ((h.emb.isOpenMap _ hJp.isOpen_compl).mem_nhds ⟨m', h6, hm'⟩)
    have hlt : ∀ᶠ z' in 𝓝 z, v + ‖z'‖ / 2 < a' := (show Continuous fun z' : ℂ => v + ‖z'‖ / 2 by fun_prop).continuousAt.eventually (gt_mem_nhds h4)
    filter_upwards [hU, hlt, hnear] with z' ⟨n, hn, hnz⟩ hz' hz''
    obtain ⟨h7, m₁, hm₁, hmz₁⟩ := hτ z' hz''.1 hz''.2.le
    refine (le_max_left _ _).trans_lt (show a' < τ z' from not_le.1 fun h8 => hn ⟨m₁, hm₁, ?_⟩)
    rw [← h.le_iff, hnz, hmz₁]; exact hle hz''.2 h7.le h8
  · obtain ⟨b', hb1, hb2, hb3⟩ : ∃ b', τ z < b' ∧ b' < b ∧ e.symm (b', z) ∈ range k := by
      have h3 : ContinuousAt (fun t : ℝ => e.symm (t, z)) (τ z) :=
        ContinuousAt.comp (f := fun t : ℝ => ((t, z) : ℝ × ℂ)) (e.continuousAt_symm (hsub (hspt h1 h2.le))) (by fun_prop)
      obtain ⟨b', h4, h5⟩ := (((h3.eventually (h.emb.isOpen_range.mem_nhds ⟨m, hmz⟩)).filter_mono (nhdsWithin_le_nhds (s := Ioi (τ z)))).and (Ioo_mem_nhdsGT hb)).exists
      exact ⟨b', h5.1, h5.2, h4⟩
    obtain ⟨m', hm'⟩ := hb3
    have h4 : v + ‖z‖ / 2 < b' := h2.trans hb1
    have h6 : m' ∉ C₀.Jminus ⊤ S₀ := fun h' => by
      have h5 : C₀.le ⊤ m m' := by rw [← h.le_iff, hm', hmz]; exact hle h1 h2.le hb1.le
      have h7 : m' ∈ S₀ := hint m' ⟨m, hm, h5⟩ h'
      have h8 := hac _ hm _ h7 h5
      have h9 := e.symm.injOn (hsub (hspt h1 h4.le)) (hsub (hspt h1 h2.le)) (hm'.symm.trans (by rw [← h8, hmz]))
      exact hb1.ne' (congrArg Prod.fst h9)
    have hU : ∀ᶠ z' in 𝓝 z, e.symm (b', z') ∈ k '' (C₀.Jminus ⊤ S₀)ᶜ :=
      (hcont h4.le).eventually ((h.emb.isOpenMap _ hJm.isOpen_compl).mem_nhds ⟨m', h6, hm'⟩)
    have hlt : ∀ᶠ z' in 𝓝 z, v + ‖z'‖ / 2 < b' := (show Continuous fun z' : ℂ => v + ‖z'‖ / 2 by fun_prop).continuousAt.eventually (gt_mem_nhds h4)
    filter_upwards [hU, hlt, hnear] with z' ⟨n, hn, hnz⟩ hz' hz''
    obtain ⟨h7, m₁, hm₁, hmz₁⟩ := hτ z' hz''.1 hz''.2.le
    refine (show τ z' < b' from not_le.1 fun h8 => hn ⟨m₁, hm₁, ?_⟩).trans hb2
    rw [← h.le_iff, hnz, hmz₁]; exact hle hz''.2 hz'.le h8

/-- **`Σ₀` being complete, its trace goes to `+∞` at the axis** (l.1602). -/
theorem tendsto_atTop {n : ℕ∞} (hn : 1 ≤ n) (hs : IsSpacelikeSurface n S₀) (hc : IsMetricallyComplete S₀) {ρ : ℝ} {τ : ℂ → ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    (hτ : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → v + ‖z‖ / 2 < τ z ∧ ContinuousAt τ z ∧ ∃ m ∈ S₀, k m = e.symm (τ z, z)) : Tendsto τ (𝓝[≠] 0) atTop := by
  haveI := h.target.t2
  obtain ⟨m₁, -⟩ : ∃ m, m ∈ S₀ := by
    obtain ⟨-, -, m, hm, -⟩ := hτ ((ρ / 2 : ℝ) : ℂ) (by simp; linarith) (by simp [abs_of_pos hρ]; linarith)
    exact ⟨m, hm⟩
  haveI : Nonempty M₀ := ⟨m₁⟩
  obtain ⟨e', he', htar, -, -, hinv⟩ := exists_pulled_chart h.mor h.emb he
  have hmem : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → ((τ z, z) : ℝ × ℂ) ∈ e'.target := fun z h0 h1 => by
    obtain ⟨h2, -, m, -, hm⟩ := hτ z h0 h1
    exact (htar _).2 ⟨hsub (mem_spear_vert (h1.le.trans hρR.le) h2.le), m, hm⟩
  refine tendsto_atTop_of_complete h.source h.gh_source hS hn hs hc he' hρ (fun z h0 h1 => ?_) (a := v) (fun z h0 h1 => ?_) fun u t hu hu0 ht m hm => ?_
  · obtain ⟨-, h3, m, hmS, hm⟩ := hτ z h0 h1
    refine ⟨h3, hmem z h0 h1, ?_⟩
    rw [h.emb.injective ((hinv _ (hmem z h0 h1)).trans hm.symm)]; exact hmS
  · linarith [(hτ z h0 h1).1]
  · have h1 : Tendsto (fun i => k (e'.symm (τ (u i), u i))) atTop (𝓝 (k m)) := (h.emb.continuous.tendsto m).comp hm
    have hvt : v ≤ t := ge_of_tendsto' ht fun i => by linarith [(hτ _ (hu i).1 (hu i).2).1, (hu i).1]
    have hts := hsub (E0Spear.axis_mem_spear hR.le hvt)
    have h2 : Tendsto (fun i => e.symm (τ (u i), u i)) atTop (𝓝 (e.symm (t, 0))) :=
      (e.continuousAt_symm hts).tendsto.comp (ht.prodMk_nhds hu0)
    have h3 := tendsto_nhds_unique (h1.congr fun i => hinv _ (hmem _ (hu i).1 (hu i).2)) h2
    exact ((h.mem_range_iff _).1 ⟨m, h3⟩).2 ((mem_singType_chart he hts).2 rfl)

end IsInner

/-! ## 4. `M₁ ∪ Int(𝒮)` and its regular part -/

/-- The interior of the spear of vertex `(v, 0)` and radius `ρ`, in a chart. -/
def spIn (e : OpenPartialHomeomorph Y (ℝ × ℂ)) (v ρ : ℝ) : Set Y := {y | y ∈ e.source ∧ v < E0.fcoord (e y) ∧ E0.rad (e y) < ρ}

omit [SingularGXStructure 𝐆 𝐗 Y] in
theorem isOpen_spIn (e : OpenPartialHomeomorph Y (ℝ × ℂ)) (v ρ : ℝ) : IsOpen (spIn e v ρ) := by
  have h : IsOpen {x : E0 | v < E0.fcoord x ∧ E0.rad x < ρ} :=
    (isOpen_lt continuous_const E0.continuous_fcoord).inter (isOpen_lt E0.continuous_rad continuous_const)
  exact e.isOpen_inter_preimage h

omit [SingularGXStructure 𝐆 𝐗 Y] in
theorem mem_spIn {e : OpenPartialHomeomorph Y (ℝ × ℂ)} {v ρ : ℝ} {x : E0} (hx : x ∈ e.target) :
    e.symm x ∈ spIn e v ρ ↔ v < E0.fcoord x ∧ E0.rad x < ρ := by
  unfold spIn; rw [mem_setOf_eq, e.right_inv hx]; exact ⟨fun h => h.2, fun h => ⟨e.map_target hx, h⟩⟩

omit [SingularGXStructure 𝐆 𝐗 Y] in
/-- A point of the spear is on the head, or in the interior when `r < ρ`. -/
theorem head_or_spIn {e : OpenPartialHomeomorph Y (ℝ × ℂ)} {v R ρ : ℝ} (hsub : E0Spear.spear v R ⊆ e.target) {x : E0} (hx : x ∈ E0Spear.spear v R)
    (hr : E0.rad x < ρ) : x = (v + ‖x.2‖ / 2, x.2) ∨ e.symm x ∈ spIn e v ρ := by
  rcases (show v ≤ E0.fcoord x from hx.1).eq_or_lt with h | h
  · left; refine Prod.ext ?_ rfl; simp only [E0.fcoord, E0.rad] at h; simp only; linarith
  · exact Or.inr ((mem_spIn (hsub hx)).2 ⟨h, hr⟩)

/-- **`M₁ ∪ Int(𝒮)` is causally convex in `M₂`** (l.1604, « Notice `M₁ ∪ Int(𝒮₁)` is a globally hyperbolic BTZ-extension of `M₁` »), as soon as the head of `𝒮` is in
`M₁`: a causal curve that enters the spear enters it by the head, and each point of the spear is above a point of the head. -/
theorem conv_union (hD : IsSpacetime D) (hG : D.GloballyHyperbolic) {G : Set Y} (hGc : D.CausallyConvexIn G ⊤) {e : OpenPartialHomeomorph Y (ℝ × ℂ)}
    (he : IsEChart none e) {v R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ ≤ R) (hsub : E0Spear.spear v R ⊆ e.target)
    (hhead : ∀ z : ℂ, ‖z‖ ≤ ρ → e.symm (v + ‖z‖ / 2, z) ∈ G) : D.CausallyConvexIn (G ∪ spIn e v ρ) ⊤ := by
  have hbelow : ∀ a ∈ G ∪ spIn e v ρ, ∃ a' ∈ G, D.le ⊤ a' a := by
    rintro a (ha | ⟨h1, h2, h3⟩)
    · exact ⟨a, ha, D.le_refl trivial⟩
    · refine ⟨_, hhead (e a).2 (le_of_lt h3), ?_⟩
      have h4 : v + ‖(e a).2‖ / 2 ≤ (e a).1 := by simp only [E0.fcoord, E0.rad] at h2; linarith
      have h5 := le_spear hD he hsub (mem_spear_vert ((le_of_lt h3).trans hρR) le_rfl) (mem_spear_vert ((le_of_lt h3).trans hρR) h4)
        (EGeZeroBluntSpear.le_vert (e a).2 h4)
      rwa [show (((e a).1, (e a).2) : ℝ × ℂ) = e a from rfl, e.left_inv h1] at h5
  refine ⟨subset_univ _, fun a ha b hb y hy => ?_⟩
  obtain ⟨hay, hyb⟩ := Causal.Causality.mem_diamond.1 hy
  obtain ⟨a', ha', haa⟩ := hbelow a ha
  have h1 := D.le_trans haa hay
  rcases hb with hb | ⟨hb1, hb2, hb3⟩
  · exact Or.inl (conv_out hGc ha' hb h1 hyb)
  set r := (E0.rad (e b) + ρ) / 2 with hr
  have hr0 : 0 < r := by have := E0.rad_nonneg (e b); linarith
  have hrρ : r < ρ := by linarith
  have hsr : E0Spear.spear v r ⊆ E0Spear.spear v R := CuspCauchy.spear_mono (hrρ.le.trans hρR)
  have hhead' : ∀ x ∈ E0Spear.spear v r, x = (v + ‖x.2‖ / 2, x.2) → e.symm x ∈ G := fun x hx h => by
    rw [h]; exact hhead _ (hx.2.trans hrρ.le)
  rcases past_spear hD hG he hr0 (hsr.trans hsub) (y := b) ⟨e b, ⟨hb2.le, by linarith⟩, e.left_inv hb1⟩ hyb with ⟨x, hx, rfl⟩ | ⟨x, hx, hyx⟩
  · rcases head_or_spIn (hsr.trans hsub) hx (hx.2.trans_lt hrρ) with h | h
    · exact Or.inl (hhead' x hx h)
    · exact Or.inr h
  · have hx' : x ∈ E0Spear.spear v r := ⟨hx.1.ge, hx.2⟩
    refine Or.inl (conv_out hGc ha' (hhead' x hx' (Prod.ext ?_ rfl)) h1 hyx)
    have := hx.1; simp only [E0.fcoord, E0.rad] at this; simp only; linarith

namespace IsInner

variable (h : IsInner C₀ D A k) {e : OpenPartialHomeomorph Y (ℝ × ℂ)} {v R ρ : ℝ} (he : IsEChart none e) (hsub : E0Spear.spear v R ⊆ e.target)
  (hS : C₀.IsCauchySurface S₀) (hρ : 0 < ρ) (hρR : ρ < R) (hhead : ∀ z : ℂ, ‖z‖ ≤ ρ → e.symm (v + ‖z‖ / 2, z) ∈ A) {V : Opens Y}
  (hV : ∀ y, y ∈ V ↔ (y ∈ A ∨ y ∈ spIn e v ρ) ∧ y ∉ singType Y 0)
include h he hsub hρ hρR hhead hV

theorem conv_V : D.CausallyConvexIn (V : Set Y) ⊤ := by
  have h1 := conv_union h.target h.gh_target h.conv he hρ hρR.le hsub hhead
  refine ⟨subset_univ _, fun a ha b hb y hy => ?_⟩
  obtain ⟨h2, h3⟩ := Causal.Causality.mem_diamond.1 hy
  exact (hV y).2 ⟨conv_out h1 ((hV a).1 ha).1 ((hV b).1 hb).1 h2 h3, fun hy0 => ((hV a).1 ha).2 ((singularFlatAxioms h.target).mem_sing_zero_of_le hy0 h2)⟩

include hS

/-- **`Σ₀` is a Cauchy surface of `V = M₀ ∪ reg(Int 𝒮)`** (l.1603, « a simple analysis […] shows `Σ₀` is a Cauchy-surface of `N` », for a larger set than the printed `N`).
An inextensible curve of `V` that meets `M₀` meets `Σ₀` there. One that does not is above the graph, in the spear; to the past the radius and the height decrease, so
it stays in a compact set of `V`, since `τ → +∞` at the axis. -/
theorem isCauchyEmb {τ : ℂ → ℝ} (hτ : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → v + ‖z‖ / 2 < τ z ∧ ∃ m ∈ S₀, k m = e.symm (τ z, z)) (hlim : Tendsto τ (𝓝[≠] 0) atTop)
    {kV : M₀ → V} (hkV : ∀ m, (kV m : Y) = k m) : E0Class.IsCauchyEmb C₀ (openCausality D V) kV := by
  have hR : 0 < R := hρ.trans hρR
  haveI := h.target.t2
  haveI := h.source.isEManifold.locallyConnectedSpace
  have hVs := EGeZeroTube.isSpacetime_open h.target V
  have hVc := h.conv_V he hsub hρ hρR hhead hV
  have hVG := EGeZeroTube.globallyHyperbolic_open h.target h.gh_target hVc
  haveI := hVs.t2
  have hval : (Subtype.val ∘ kV) = k := funext hkV
  have hmor : IsAEMorphism 𝐆 𝐗 kV := isAEMorphism_of_val_comp V (by rw [hval]; exact h.mor)
  have hemb : IsOpenEmbedding kV := IsOpenEmbedding.of_comp _ V.isOpen.isOpenEmbedding_subtypeVal (by have h1 := h.emb; rwa [← hval] at h1)
  have hleV : ∀ a b : V, (openCausality D V).le ⊤ a b ↔ D.le ⊤ (a : Y) b := EGeZeroTube.le_opens_iff h.target hVc
  refine ⟨h.gh_source, hVG, hmor, hemb, S₀, hS, ?_⟩
  have hac := EGeZeroTube.isAcausal h.source h.gh_source hS
  let B : Opens V := ⟨range kV, hemb.isOpen_range⟩
  have hB : (openCausality D V).IsCauchySurfaceOn B (kV '' S₀) :=
    (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism h.source hVs hmor hemb.injective) hemb.injective.injOn (V := ⊤) le_rfl (U := B)
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ S₀)).1 hS
  intro I c hc
  have hple : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (openCausality D V).le ⊤ (c s) (c t) := fun s hs t ht hst => hc.1.le_of_le hs ht hst
  have huniq : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → c s ∈ kV '' S₀ → c t ∈ kV '' S₀ → c s = c t := by
    rintro s hs t ht hst ⟨m, hm, hms⟩ ⟨m', hm', hmt⟩
    have h1 := (hleV _ _).1 (hple s hs t ht hst)
    rw [← hms, ← hmt, hkV, hkV, h.le_iff] at h1
    rw [← hms, ← hmt, hac _ hm _ hm' h1]
  suffices hex : ∃ s ∈ I, c s ∈ kV '' S₀ by
    obtain ⟨s, hs, h1⟩ := hex
    refine ⟨c s, ⟨⟨s, hs, rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨⟨t, ht, rfl⟩, h2⟩
    rcases le_total s t with h' | h'
    · exact (huniq s hs t ht h' h1 h2).symm
    · exact huniq t ht s hs h' h2 h1
  by_cases hmeet : ∃ t₀ ∈ I, c t₀ ∈ B
  · obtain ⟨t₀, ht₀, hB₀⟩ := hmeet
    obtain ⟨_, ⟨⟨s, hs, rfl⟩, hsS⟩, -⟩ := hB _ c
      (Causal.Causality.inextensible_ordConnectedComponent_of_le (U := ⊤) (fun x y h₁ h₂ => hVG.1 h₁ h₂) le_top hc ht₀ hB₀)
    exact ⟨s, (ordConnectedComponent_subset hs).1, hsS⟩
  exfalso
  push Not at hmeet
  have hnot : ∀ s ∈ I, (c s : Y) ∉ range k := fun s hs ⟨m, hm⟩ => hmeet s hs ⟨m, Subtype.ext ((hkV m).trans hm)⟩
  have hout : ∀ s ∈ I, (c s : Y) ∉ A := fun s hs hA => hnot s hs ((h.mem_range_iff _).2 ⟨hA, ((hV _).1 (c s).2).2⟩)
  have hinn : ∀ s ∈ I, (c s : Y) ∈ spIn e v ρ := fun s hs => ((hV _).1 (c s).2).1.resolve_left (hout s hs)
  obtain ⟨t₀, ht₀⟩ := hc.1.nonempty
  set x₀ := e (c t₀ : Y) with hx₀
  obtain ⟨hs₀, hf₀, hr₀⟩ := hinn t₀ ht₀
  have hx₀e : e.symm x₀ = c t₀ := e.left_inv hs₀
  have hreg : ∀ s ∈ I, (e (c s : Y)).2 ≠ 0 := fun s hs h0 => ((hV _).1 (c s).2).2 (by
    rw [← e.left_inv (hinn s hs).1]; exact (mem_singType_chart he (e.map_source (hinn s hs).1)).2 h0)
  have hrp : 0 < E0.rad x₀ := norm_pos_iff.2 (hreg t₀ ht₀)
  have hrR : E0.rad x₀ ≤ R := (hr₀.trans hρR).le
  have hsr : E0Spear.spear v (E0.rad x₀) ⊆ e.target := (CuspCauchy.spear_mono hrR).trans hsub
  -- above the graph
  have habove : ∀ s ∈ I, τ (e (c s : Y)).2 < (e (c s : Y)).1 := fun s hs => by
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hinn s hs
    have h0 : 0 < ‖(e (c s : Y)).2‖ := norm_pos_iff.2 (hreg s hs)
    have h4 : v + ‖(e (c s : Y)).2‖ / 2 ≤ (e (c s : Y)).1 := by simp only [E0.fcoord, E0.rad] at h2; linarith
    obtain ⟨-, m, -, hm⟩ := hτ _ h0 h3
    have hzR : ‖(e (c s : Y)).2‖ ≤ R := (show ‖(e (c s : Y)).2‖ < ρ from h3).le.trans hρR.le
    have h5 := le_spear h.target he hsub (mem_spear_vert hzR le_rfl) (mem_spear_vert hzR h4) (EGeZeroBluntSpear.le_vert _ h4)
    have h6 := le_spear h.target he hsub (mem_spear_vert hzR h4) (mem_spear_vert hzR (h4.trans hcon)) (EGeZeroBluntSpear.le_vert _ hcon)
    rw [show (((e (c s : Y)).1, (e (c s : Y)).2) : ℝ × ℂ) = e (c s : Y) from rfl, e.left_inv h1] at h5 h6
    exact hout s hs (conv_out h.conv (hhead _ (le_of_lt h3)) ((h.mem_range_iff _).1 ⟨m, hm⟩).1 h5 h6)
  -- the compact set
  obtain ⟨r₁, hr₁, hτr⟩ : ∃ r₁ > 0, ∀ z : ℂ, z ≠ 0 → ‖z‖ < r₁ → x₀.1 < τ z := by
    obtain ⟨r₁, h1, h2⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hlim.eventually_gt_atTop x₀.1))
    exact ⟨r₁, h1, fun z hz hzr => h2 (by rwa [dist_zero_right]) hz⟩
  set Q : Set E0 := E0Spear.spear v (E0.rad x₀) ∩ {x | x.1 ≤ x₀.1} ∩ {x | r₁ ≤ ‖x.2‖} with hQ
  have hQc : IsCompact (e.symm '' Q) :=
    ((E0Spear.isCompact_spear_inter_le v (E0.rad x₀) x₀.1).inter_right (isClosed_le continuous_const (by fun_prop))).image_of_continuousOn
      (e.continuousOn_symm.mono fun x hx => hsr hx.1.1)
  have hQV : e.symm '' Q ⊆ range (Subtype.val : V → Y) := by
    rintro _ ⟨x, ⟨⟨hx1, hx2⟩, hx3⟩, rfl⟩
    rw [Subtype.range_coe]
    refine (hV _).2 ⟨?_, fun h0 => ?_⟩
    · rcases head_or_spIn hsr hx1 (hx1.2.trans_lt hr₀) with h' | h'
      · left; rw [h']; exact hhead _ (hx1.2.trans hr₀.le)
      · exact Or.inr h'
    · have := (mem_singType_chart he (hsr hx1)).1 h0
      rw [mem_setOf_eq, this, norm_zero] at hx3; linarith
  have hK : IsCompact ((Subtype.val : V → Y) ⁻¹' (e.symm '' Q)) := V.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_preimage' hQc hQV
  -- the past of the curve is in it
  have hstay : ∀ s ∈ I, s ≤ t₀ → c s ∈ (Subtype.val : V → Y) ⁻¹' (e.symm '' Q) := fun s hs hst => by
    have h1 : ∀ u ∈ I, u ≤ t₀ → e (c u : Y) ∈ E0Spear.spear v (E0.rad x₀) := fun u hu hut => by
      have h2 := (hleV _ _).1 (hple u hu t₀ ht₀ hut)
      rcases past_spear h.target h.gh_target he hrp hsr (y := (c t₀ : Y)) ⟨x₀, ⟨hf₀.le, le_rfl⟩, hx₀e⟩ h2 with ⟨x, hx, hxu⟩ | ⟨x, hx, hux⟩
      · rw [← hxu, e.right_inv (hsr hx)]; exact hx
      · exfalso
        obtain ⟨h3, h4, h5⟩ := hinn u hu
        have h6 : v + ‖(e (c u : Y)).2‖ / 2 ≤ (e (c u : Y)).1 := by simp only [E0.fcoord, E0.rad] at h4; linarith
        have hzR : ‖(e (c u : Y)).2‖ ≤ R := (show ‖(e (c u : Y)).2‖ < ρ from h5).le.trans hρR.le
        have h7 := le_spear h.target he hsub (mem_spear_vert hzR le_rfl) (mem_spear_vert hzR h6) (EGeZeroBluntSpear.le_vert _ h6)
        rw [show (((e (c u : Y)).1, (e (c u : Y)).2) : ℝ × ℂ) = e (c u : Y) from rfl, e.left_inv h3] at h7
        have h8 : x = (v + ‖x.2‖ / 2, x.2) := by
          refine Prod.ext ?_ rfl
          have := hx.1; simp only [E0.fcoord, E0.rad] at this; simp only; linarith
        exact hout u hu (conv_out h.conv (hhead _ (le_of_lt h5)) (by rw [h8]; exact hhead _ (hx.2.trans hr₀.le)) h7 hux)
    have hcY : D.CausalCurveOn ⊤ (fun u => (c u : Y)) s t₀ :=
      (EGeZeroAbsMax.isEMorphism hVs h.target (isAEMorphism_opensSingular_val V) Subtype.val_injective).causalCurveOn_comp le_rfl (U := ⊤) (fun _ _ => mem_univ _)
        (hc.1.curve s hs t₀ ht₀)
    have h2 := CuspCauchy.le_of_curve h.target he hst hcY fun u hu => (hinn u (hc.1.ordConnected.out hs ht₀ hu)).1
    have h3 := (E0.calculus_le (E0.le_top_iff.2 h2)).2.2.1
    refine ⟨e (c s : Y), ⟨⟨h1 s hs hst, h3⟩, ?_⟩, e.left_inv (hinn s hs).1⟩
    by_contra hcon
    exact absurd ((hτr _ (hreg s hs) (not_le.1 hcon)).trans (habove s hs)) (not_lt.2 h3)
  have hA := singularFlatAxioms hVs
  obtain ⟨-, ⟨s₁, hs₁, hleave⟩⟩ := hc.forall_notMem_of_isCompact hA.causallyArcConnected hVG.1 (hVG.stronglyCausal hA.tarentin)
    (fun x => hVG.isClosed_Jplus_singleton hA.tarentin x) (fun x => hVG.isClosed_Jminus_singleton hA.tarentin x) hA.Jminus_ne_singleton hA.Jplus_ne_singleton hK
  have hm : min s₁ t₀ ∈ I := by rcases min_choice s₁ t₀ with h' | h' <;> rw [h'] <;> assumption
  exact hleave _ hm (min_le_left _ _) (hstay _ hm (min_le_right _ _))

end IsInner

end Inside

/-! ## 5. Step 1 -/

section Step1

open EGeZeroSpears (IsSpearNbhd openRay)
open EGeZeroAddParam (HasSpearChart)

variable {M₀ M₁ : Type} [TopologicalSpace M₀] [SingularGXStructure 𝐆 𝐗 M₀] [TopologicalSpace M₁] [SingularGXStructure 𝐆 𝐗 M₁]
  {C₀ : Causal.Causality M₀} {C₁ : Causal.Causality M₁} {ι : M₀ → M₁}

/-- A BTZ-embedding is open. -/
theorem isOpenEmbedding_of_btz (h₀ : IsSpacetime C₀) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) : IsOpenEmbedding ι := by
  haveI := h₀.t2; haveI := h₁.t2
  exact (EGeZeroExtensions.isEmbedding_iff_injective h₀.isEManifold h₁.isEManifold hι.isAEMorphism).2.2 hι.injective

/-- **`M₀` is `reg_{>0}(M₁)`**, when it has no BTZ point (l.1595–1596). -/
theorem mem_range_iff_of_btz (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (y : M₁) :
    y ∈ range ι ↔ y ∉ singType M₁ 0 := by
  refine ⟨?_, fun hy => by_contra fun h => hy (hι.compl_range_subset h)⟩
  rintro ⟨m, rfl⟩ hy
  haveI := h₀.isEManifold.locallyConnectedSpace
  have h1 := (EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding hι.isAEMorphism (isOpenEmbedding_of_btz h₀ h₁ hι)).1 hy
  obtain ⟨β, hβ, h2⟩ := hE m h1.1
  exact (ne_of_gt (show 0 < β from hβ)) (h2.unique h1.1 h1.2)

section Two

variable {Y : Type} [TopologicalSpace Y] [SingularGXStructure 𝐆 𝐗 Y] {D : Causal.Causality Y} {j : M₁ → Y}

/-- The setting of l.1596: `M₀ → M₁ → M₂`, a BTZ-embedding followed by a Cauchy embedding. -/
theorem isInner (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hD : IsSpacetime D)
    (hj : E0Class.IsCauchyEmb C₁ D j) {A : Opens Y} (hA : (A : Set Y) = range j) : IsInner C₀ D A (j ∘ ι) where
  source := h₀
  target := hD
  gh_source := hι.globallyHyperbolic_source
  gh_target := hj.globallyHyperbolic_target
  mor := by
    haveI := h₀.isEManifold.locallyConnectedSpace; haveI := h₁.isEManifold.locallyConnectedSpace
    exact hj.isAEMorphism.comp hι.isAEMorphism
  emb := hj.isOpenEmbedding.comp (isOpenEmbedding_of_btz h₀ h₁ hι)
  conv := hA ▸ EGeZeroTube.causallyConvexIn_range h₁ hD hj
  mem_range_iff y := by
    have hs := fun x => EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (α := 0) (x := x) hj.isAEMorphism hj.isOpenEmbedding
    rw [← SetLike.mem_coe, hA]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨⟨_, rfl⟩, fun hy => (mem_range_iff_of_btz h₀ hE h₁ hι _).1 ⟨m, rfl⟩ ((hs _).1 hy)⟩
    · rintro ⟨⟨x, rfl⟩, hy⟩
      obtain ⟨m, rfl⟩ := (mem_range_iff_of_btz h₀ hE h₁ hι x).2 fun hx => hy ((hs x).2 hx)
      exact ⟨m, rfl⟩

/-- **Step 1 in `M₂`** (l.1600–1604): `M₀` is a globally hyperbolic, Cauchy-complete, Cauchy-maximal `𝔼_{>0}`-manifold, `M₁` a maximal BTZ-extension of `M₀`, `M₂` any
Cauchy extension of `M₁`. In a chart of `M₂` defined near a spear whose vertex is in `M₁`, a spear of smaller radius `ρ` and of the same vertex is such that:
its head is in `M₁`; the regular part of its interior is in `M₀`; its interior is in `M₁`. -/
theorem spear_subset (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁) (hD : IsSpacetime D)
    (hj : E0Class.IsCauchyEmb C₁ D j) {e : OpenPartialHomeomorph Y (ℝ × ℂ)} (he : IsEChart none e) {v R : ℝ} (hR : 0 < R) (hsub : E0Spear.spear v R ⊆ e.target)
    (hv : e.symm (v, 0) ∈ range j) : ∃ ρ, 0 < ρ ∧ ρ < R ∧ (∀ z : ℂ, ‖z‖ ≤ ρ → e.symm (v + ‖z‖ / 2, z) ∈ range j) ∧
      (∀ y ∈ spIn e v ρ, y ∉ singType Y 0 → y ∈ range (j ∘ ι)) ∧ spIn e v ρ ⊆ range j := by
  haveI := hD.t2; haveI := hD.isEManifold.locallyConnectedSpace
  haveI := h₀.isEManifold.locallyConnectedSpace; haveI := h₁.isEManifold.locallyConnectedSpace
  obtain ⟨S₀, hS₀, hSc⟩ := hc
  let A : Opens Y := ⟨range j, hj.isOpenEmbedding.isOpen_range⟩
  have h := isInner h₀ hE h₁ hι hD hj (A := A) rfl
  obtain ⟨ρ, τ, hρ, hρR, hhead, hτ⟩ := h.exists_graph he hR hsub hS₀.cauchy hv
  have hlim := h.tendsto_atTop he hR hsub hS₀.cauchy (n := ⊤) le_top hS₀.spacelike hSc hρ hρR hτ
  have hG := hj.globallyHyperbolic_target
  -- `V = M₀ ∪ reg(Int 𝒮)`, and `V = M₀`
  let V : Opens Y := ⟨(range j ∪ spIn e v ρ) ∩ (singType Y 0)ᶜ,
    (hj.isOpenEmbedding.isOpen_range.union (isOpen_spIn e v ρ)).inter (isClosed_singType hD.isEManifold 0).isOpen_compl⟩
  have hV : ∀ y, y ∈ V ↔ (y ∈ A ∨ y ∈ spIn e v ρ) ∧ y ∉ singType Y 0 := fun y => Iff.rfl
  have hreg : ∀ y ∈ spIn e v ρ, y ∉ singType Y 0 → y ∈ range (j ∘ ι) := fun y hy hy0 => by
    have hVE : BTZType.IsEManifold V {β | 0 < β} := fun x hx => by
      obtain ⟨α, hα, hxα⟩ := (EGeZeroTube.isSpacetime_open hD V).isEManifold x hx
      rcases (show 0 ≤ α from hα).lt_or_eq with h0 | rfl
      · exact ⟨α, h0, hxα⟩
      · exact absurd (mem_singType_image (isAEMorphism_opensSingular_val V) V.isOpen.isOpenEmbedding_subtypeVal ⟨hx, hxα⟩) x.2.2
    let kV : M₀ → V := fun m => ⟨j (ι m), Or.inl ⟨_, rfl⟩, ((h.mem_range_iff _).1 ⟨m, rfl⟩).2⟩
    obtain ⟨m, hm⟩ := hmax V (openCausality D V) kV (EGeZeroTube.isSpacetime_open hD V) hVE
      (h.isCauchyEmb he hsub hS₀.cauchy hρ hρR hhead hV (fun z h0 h1 => ⟨(hτ z h0 h1).1, (hτ z h0 h1).2.2⟩) hlim fun _ => rfl) ⟨y, Or.inr hy, hy0⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  refine ⟨ρ, hρ, hρR, hhead, hreg, fun y hy => ?_⟩
  -- `M₁ ∪ Int(𝒮)` is a globally hyperbolic BTZ-extension of `M₁`
  let U : Opens Y := ⟨range j ∪ spIn e v ρ, hj.isOpenEmbedding.isOpen_range.union (isOpen_spIn e v ρ)⟩
  have hUc : D.CausallyConvexIn (U : Set Y) ⊤ := conv_union hD hG h.conv he hρ hρR.le hsub hhead
  let jU : M₁ → U := fun x => ⟨j x, Or.inl ⟨x, rfl⟩⟩
  obtain ⟨x, hx⟩ := hmax₁ U (openCausality D U) jU (EGeZeroTube.isSpacetime_open hD U)
    ⟨hj.globallyHyperbolic_source, EGeZeroTube.globallyHyperbolic_open hD hG hUc, isAEMorphism_of_val_comp U hj.isAEMorphism,
      fun a b hab => hj.isOpenEmbedding.injective (congrArg Subtype.val hab), fun z hz => by
        by_contra hz0
        have hzj : (z : Y) ∉ range j := fun ⟨x, hx⟩ => hz ⟨x, Subtype.ext hx⟩
        obtain ⟨m, hm⟩ := hreg z (z.2.resolve_left hzj) fun h0 =>
          hz0 ((EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val U) U.isOpen.isOpenEmbedding_subtypeVal).1 h0)
        exact hzj ⟨ι m, hm⟩⟩ ⟨y, Or.inr hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end Two

/-- **A spear in which a surface `S` has a cusp**, the data that Step 2 replaces by a cap: a chart `e` into `𝔼₀` defined near the whole spear of vertex `(v, 0)` and
radius `R`, in which `S` is the graph over the punctured closed disc of a function `τ`, smooth, space-like, above the rim of the head, with `τ → +∞` at the axis. `smooth` is said at each point, which
for `C^∞` gives no open set at the rim: where one is asked (`GX.BTZCuspCap.cap_in_spear`), take a smaller radius, `shrink`, and the open disc of radius `R`. -/
structure CuspSpear (S : Set M₁) where
  /-- The chart. -/
  e : OpenPartialHomeomorph M₁ (ℝ × ℂ)
  /-- The height of the vertex. -/
  v : ℝ
  /-- The radius. -/
  R : ℝ
  /-- The function of which `S` is the graph. -/
  τ : ℂ → ℝ
  isEChart : IsEChart none e
  R_pos : 0 < R
  subset : E0Spear.spear v R ⊆ e.target
  above : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → v + R / 2 < τ z
  smooth : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → ContDiffAt ℝ ∞ τ z
  spacelike : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ R → ∀ b : ℂ, b ≠ 0 → 0 < ds2 none (τ z, z) (fderiv ℝ τ z b, b)
  tendsto : Tendsto τ (𝓝[≠] 0) atTop
  graph : ∀ x ∈ E0Spear.spear v R, e.symm x ∈ S ↔ x.2 ≠ 0 ∧ x.1 = τ x.2

namespace CuspSpear

variable {S : Set M₁} (Q : CuspSpear S)

/-- The spear, in `M₁`. -/
def body : Set M₁ := Q.e.symm '' E0Spear.spear Q.v Q.R

/-- The vertex, in `M₁`. -/
noncomputable def vertex : M₁ := Q.e.symm (Q.v, 0)

/-- The same spear with a smaller radius. -/
def shrink {r : ℝ} (hr : 0 < r) (hrR : r ≤ Q.R) : CuspSpear S where
  e := Q.e
  v := Q.v
  R := r
  τ := Q.τ
  isEChart := Q.isEChart
  R_pos := hr
  subset := (CuspCauchy.spear_mono hrR).trans Q.subset
  above z h0 h1 := by linarith [Q.above z h0 (h1.trans hrR)]
  smooth z h0 h1 := Q.smooth z h0 (h1.trans hrR)
  spacelike z h0 h1 := Q.spacelike z h0 (h1.trans hrR)
  tendsto := Q.tendsto
  graph x hx := Q.graph x (CuspCauchy.spear_mono hrR hx)

/-- It is a spear neighbourhood in the sense of l.611–620, around the BTZ line of its vertex. -/
theorem isSpearNbhd (h₁ : IsSpacetime C₁) (hG : C₁.GloballyHyperbolic) :
    IsSpearNbhd C₁ (connectedComponentIn (Sing 𝐆 𝐗 M₁) Q.vertex) Q.vertex Q.R Q.body := by
  obtain ⟨W, f, hW, hf, hfo, hfe⟩ := CuspCauchy.exists_param Q.isEChart
  have hsW : EGeZeroSpears.spear Q.v Q.R ⊆ W := by
    rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear Q.v Q.R) => Q.subset hx
  have h1 := EGeZeroSpears.isSpearNbhd_of_chart h₁ hG hf hfo Q.R_pos hsW
  have h2 : EGeZeroSpears.img f (EGeZeroSpears.spear Q.v Q.R) = Q.body := CuspCauchy.img_eq hW hfe Q.subset
  have h3 : f ⟨EGeZeroSpears.vertex Q.v, hsW (EGeZeroSpears.vertex_mem_spear Q.R_pos.le le_rfl)⟩ = Q.vertex := by
    rw [hfe, EGeZeroSpears.co_vertex]; rfl
  rwa [h2, h3] at h1

end CuspSpear

attribute [local instance] causalStr in
/-- **Every BTZ point of `M₁` is the vertex of a spear of `M₁`**, in the form with a chart defined near the whole spear. -/
theorem hasSpearChart (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁) {p : M₁}
    (hp : p ∈ singType M₁ 0) : HasSpearChart p := by
  haveI : Nonempty M₁ := ⟨p⟩
  -- `M₂`, the maximal Cauchy extension of `M₁`, and `lem:tube` in it
  obtain ⟨Y, _, s, D, j, hD', hj', hY, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 h₁) hι.globallyHyperbolic_target
  letI : SingularGXStructure 𝐆 𝐗 Y := (strEquiv 𝐆 𝐗 Y).symm s
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 hD'
  have hj : E0Class.IsCauchyEmb C₁ D j := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding h₁ hD).2 hj'
  have hYm : E0Class.IsCauchyMaximal D {α | 0 ≤ α} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hD.isEManifold).2 hY
  obtain ⟨v, R, hR, W, f, hW, hfa, hfo, hfv⟩ := EGeZeroTube.exists_spear_chart hD hj.globallyHyperbolic_target hYm
    (mem_singType_image hj.isAEMorphism hj.isOpenEmbedding hp)
  obtain ⟨e, he, -, het, hef⟩ := EGeZeroSpears.exists_chart_of_map hfa hfo ⟨_, hW (EGeZeroSpears.vertex_mem_spear hR.le le_rfl)⟩
  have hsub : E0Spear.spear v R ⊆ e.target := fun x hx => by
    rw [het]; exact hW (show EGeZeroSpears.co _ ∈ _ by rwa [Homeomorph.apply_symm_apply])
  have hev : e.symm (v, 0) = j p := by
    rw [← hfv, ← (hef _).2, EGeZeroSpears.co_vertex]
  obtain ⟨ρ, hρ, -, hhead, -, hin⟩ := spear_subset h₀ hE hc hmax h₁ hι hmax₁ hD hj he hR hsub ⟨p, hev.symm⟩
  -- the chart in `M₁`
  obtain ⟨e₁, he₁, htar, -, -, hinv⟩ := exists_pulled_chart hj.isAEMorphism hj.isOpenEmbedding he
  have hax : ∀ t ∈ Ici v, ((t, 0) : ℝ × ℂ) ∈ e₁.target := fun t ht => by
    have h1 := E0Spear.axis_mem_spear hR.le (show v ≤ t from ht)
    refine (htar _).2 ⟨hsub h1, ?_⟩
    rcases (show v ≤ t from ht).eq_or_lt with h2 | h2
    · rw [← h2, hev]; exact ⟨p, rfl⟩
    · exact hin ((mem_spIn (hsub h1)).2 ⟨by simpa [E0.fcoord, E0.rad] using h2, by simpa [E0.rad] using hρ⟩)
  have hup : HasSpearChart (e₁.symm (v + 1, 0)) := by
    refine ⟨v + 1, min (ρ / 2) R, e₁, lt_min (half_pos hρ) hR, he₁, fun x hx => ?_, rfl⟩
    have hx1 : v + 1 ≤ E0.fcoord x := hx.1
    have hxs : x ∈ E0Spear.spear v R := ⟨by linarith, hx.2.trans (min_le_right _ _)⟩
    exact (htar x).2 ⟨hsub hxs, hin ((mem_spIn (hsub hxs)).2 ⟨by linarith, (hx.2.trans (min_le_left _ _)).trans_lt (half_lt_self hρ)⟩)⟩
  have h1 := HasSpearChart.of_axis h₁ hι.globallyHyperbolic_target he₁ (I := Ici v) ordConnected_Ici hax (a := v + 1) (b := v)
    (show v ≤ v + 1 by linarith) (le_refl v) hup
  have h2 : e₁.symm (v, 0) = p := hj.isOpenEmbedding.injective ((hinv _ (hax v (le_refl v))).trans hev)
  rwa [h2] at h1

/-- **The spear of `M₁` with the trace of `Σ₀`**: when `p` is the vertex of a spear of `M₁`, `Σ₀`, any smooth space-like Cauchy surface of `M₀ = reg_{>0}(M₁)`, has a cusp in a
smaller spear of the same vertex. -/
theorem exists_cuspSpear_of_chart (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) {S₀ : Set M₀}
    (hS₀ : CuspCauchy.IsSmoothCauchySurface C₀ S₀) {p : M₁} (hp : HasSpearChart p) : ∃ Q : CuspSpear (ι '' S₀), Q.vertex = p := by
  obtain ⟨v, R, e, hR, he, hsub, hev⟩ := hp
  have hιo := isOpenEmbedding_of_btz h₀ h₁ hι
  have hmem := mem_range_iff_of_btz h₀ hE h₁ hι
  have hbr : ∀ x ∈ E0Spear.spear v R, x.2 ≠ 0 → e.symm x ∈ range ι := fun x hx hx0 =>
    (hmem _).2 fun h => hx0 ((mem_singType_chart he (hsub hx)).1 h)
  haveI : Nonempty M₀ := ⟨(hbr (v + ‖((R : ℝ) : ℂ)‖ / 2, (R : ℂ)) (mem_spear_vert (by simp [abs_of_pos hR]) le_rfl) (by simpa using hR.ne')).choose⟩
  obtain ⟨e₀, he₀, htar, -, -, hinv⟩ := exists_pulled_chart hι.isAEMorphism hιo he
  have hbt : E0BluntSpear.bspear v R ⊆ e₀.target := fun x hx =>
    (htar x).2 ⟨hsub ⟨hx.1, hx.2.2⟩, hbr x ⟨hx.1, hx.2.2⟩ (norm_pos_iff.1 hx.2.1)⟩
  have hle : EGeZeroBluntSpear.innO v R ≤ EGeZeroAddParam.dom e₀ := fun x hx => hbt (EGeZeroBluntSpear.inn_subset v R hx)
  have hPar : EGeZeroBluntSpear.IsPar v R e₀.symm :=
    { pos := hR
      cont := e₀.continuousOn_symm.mono hbt
      inj := e₀.symm.injOn.mono hbt
      mor := (EGeZeroAddParam.isAEMorphism_inv he₀).comp (isAEMorphism_opensInclusion hle)
      emb := (EGeZeroAddParam.isOpenEmbedding_inv e₀).comp (EGeZeroExtensions.isOpenEmbedding_opensInclusion hle) }
  obtain ⟨ρ, τ, hρ, hρR, hτc, hτp, hlim, hgr⟩ := hPar.exists_graph h₀ hι.globallyHyperbolic_source hE hS₀.cauchy
  have hopen : IsOpen {z : ℂ | 0 < ‖z‖ ∧ ‖z‖ < ρ} := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hT : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < ρ → ContinuousAt τ z ∧ ((τ z, z) : ℝ × ℂ) ∈ e₀.target ∧ e₀.symm (τ z, z) ∈ S₀ := fun z h0 h1 => by
    have hz : ((τ z, z) : E0) ∈ E0BluntSpear.bspear v ρ := EGeZeroBluntSpear.mem_bspear_mk h0 h1.le (by linarith [(hτp z h0 h1.le).1])
    exact ⟨hτc.continuousAt (mem_of_superset (hopen.mem_nhds ⟨h0, h1⟩) fun z' h' => ⟨h'.1, h'.2.le⟩), hbt (E0BluntSpear.bspear_mono hρR.le hz), (hgr _ hz).2 rfl⟩
  have hsm := fun (z : ℂ) (h0 : 0 < ‖z‖) (h1 : ‖z‖ ≤ ρ / 2) => contDiffAt_graph (n := ⊤) le_top hS₀.spacelike he₀ hT h0 (h1.trans_lt (half_lt_self hρ))
  refine ⟨⟨e, v, ρ / 2, τ, he, half_pos hρ, (CuspCauchy.spear_mono (by linarith)).trans hsub, fun z h0 h1 => by linarith [(hτp z h0 (by linarith)).1],
    fun z h0 h1 => (hsm z h0 h1).1, fun z h0 h1 => (hsm z h0 h1).2, hlim, fun x hx => ?_⟩, hev⟩
  have hxR : x ∈ E0Spear.spear v R := CuspCauchy.spear_mono (by linarith) hx
  constructor
  · rintro ⟨m, hm, hmx⟩
    have hx0 : x.2 ≠ 0 := fun h0 => (hmem _).1 ⟨m, hmx⟩ ((mem_singType_chart he (hsub hxR)).2 h0)
    have hxb : x ∈ E0BluntSpear.bspear v ρ := ⟨hx.1, norm_pos_iff.2 hx0, hx.2.trans (by linarith)⟩
    refine ⟨hx0, (hgr x hxb).1 ?_⟩
    rw [hιo.injective ((hinv x (hbt (E0BluntSpear.bspear_mono hρR.le hxb))).trans hmx.symm)]; exact hm
  · rintro ⟨hx0, hx1⟩
    have hxb : x ∈ E0BluntSpear.bspear v ρ := ⟨hx.1, norm_pos_iff.2 hx0, hx.2.trans (by linarith)⟩
    exact ⟨_, (hgr x hxb).2 hx1, hinv x (hbt (E0BluntSpear.bspear_mono hρR.le hxb))⟩

/-- **Step 1** (l.1598, « every BTZ-line of `M₁` admits a spear neighborhood »), for every `𝔼_{≥0}`-manifold: `M₀` a globally hyperbolic `𝔼_{>0}`-manifold, massive
particles included, Cauchy-complete and Cauchy-maximal; `ι : M₀ → M₁` a maximal BTZ-extension. For any BTZ line `Δ` of `M₁` and any `p ∈ Δ` there is a spear
neighbourhood around `Δ` of vertex `p`, and its regular part, that is what is not on `Δ`, is in `M₀`. -/
theorem exists_isSpearNbhd (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁)
    {Δ : Set M₁} (hΔ : EGeZeroSpears.IsBTZLine Δ) {p : M₁} (hp : p ∈ Δ) :
    ∃ (R : ℝ) (U : Set M₁), IsSpearNbhd C₁ Δ p R U ∧ U ⊆ Δ ∪ range ι := by
  obtain ⟨S₀, hS₀, hSc⟩ := hc
  have hp0 := hΔ.subset h₁.isEManifold hp
  obtain ⟨Q, hQ⟩ := exists_cuspSpear_of_chart h₀ hE h₁ hι hS₀ (hasSpearChart h₀ hE ⟨S₀, hS₀, hSc⟩ hmax h₁ hι hmax₁ hp0)
  have hN := Q.isSpearNbhd h₁ hι.globallyHyperbolic_target
  rw [hQ, ← hΔ.eq_of_mem hp] at hN
  refine ⟨Q.R, Q.body, hN, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  by_cases h0 : Q.e.symm x ∈ singType M₁ 0
  · left
    have hx2 := (mem_singType_chart Q.isEChart (Q.subset hx)).1 h0
    have hx1 : Q.v ≤ x.1 := by have := hx.1; simp only [E0.fcoord, E0.rad, hx2, norm_zero] at this; linarith
    have hax : ∀ t ∈ Ici Q.v, ((t, 0) : ℝ × ℂ) ∈ Q.e.target := fun t ht => Q.subset (E0Spear.axis_mem_spear Q.R_pos.le ht)
    have hcon : ContinuousOn (fun t : ℝ => Q.e.symm (t, 0)) (Ici Q.v) := Q.e.continuousOn_symm.comp (by fun_prop) hax
    have hsub := (isPreconnected_Ici.image _ hcon).subset_connectedComponentIn (F := Sing 𝐆 𝐗 M₁) (x := p) ⟨Q.v, le_refl Q.v, hQ⟩ (by
      rintro _ ⟨t, ht, rfl⟩
      exact ((mem_singType_chart Q.isEChart (hax t ht)).2 rfl).1)
    rw [hΔ.eq_of_mem hp]
    refine hsub ⟨x.1, hx1, ?_⟩
    show Q.e.symm (x.1, 0) = Q.e.symm x
    rw [← hx2]
  · exact Or.inr ((mem_range_iff_of_btz h₀ hE h₁ hι _).2 h0)

/-- **One spear, as small as wanted**: `b` a BTZ point of a Cauchy surface `Σ₁` of `M₁`, `O` a neighbourhood of `b`, `ε > 0`. -/
theorem exists_cuspSpear_in_dom (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁)
    {S₀ : Set M₀} (hS₀ : CuspCauchy.IsSmoothCauchySurface C₀ S₀) {S₁ : Set M₁} (hS₁ : C₁.IsCauchySurface S₁) {b : M₁} (hbS : b ∈ S₁) (hb : b ∈ singType M₁ 0)
    {O : Set M₁} (hO : IsOpen O) (hbO : b ∈ O) {ε : ℝ} (hε : 0 < ε) : ∃ Q : CuspSpear (ι '' S₀), Q.R ≤ ε ∧
      IsSpearNbhd C₁ (connectedComponentIn (Sing 𝐆 𝐗 M₁) b) Q.vertex Q.R Q.body ∧ b ∈ interior Q.body ∧ Q.body ⊆ EGeZeroTube.dom C₁ S₁ O := by
  have hG := hι.globallyHyperbolic_target
  haveI := h₁.t2
  obtain ⟨e₀, t, η, he₀, hη, hbe, hbt, -, hax⟩ := EGeZeroSpearFamily.exists_axis h₁ hb
  have hb' : e₀.symm (t, 0) = b := by rw [← hbt, e₀.left_inv hbe]
  have ht : ((t, 0) : ℝ × ℂ) ∈ e₀.target := hax t (by simpa using hη)
  -- the vertex, on the axis, a little below `b`
  have hcont : ContinuousAt (fun s : ℝ => e₀.symm (s, 0)) t :=
    ContinuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) (e₀.continuousAt_symm ht) (by fun_prop)
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually ((EGeZeroTube.isOpen_dom h₁ hG hS₁ hO).mem_nhds
    (show e₀.symm (t, 0) ∈ EGeZeroTube.dom C₁ S₁ O by rw [hb']; exact EGeZeroTube.mem_dom h₁ hG hS₁ hbS hbO)))
  obtain ⟨s, hst, hsδ, hsη⟩ : ∃ s < t, t - s < δ ∧ t - s < η :=
    ⟨t - min δ η / 2, by linarith [lt_min hδ hη], by linarith [min_le_left δ η, lt_min hδ hη], by linarith [min_le_right δ η, lt_min hδ hη]⟩
  have hI : ∀ u ∈ Icc s t, ((u, 0) : ℝ × ℂ) ∈ e₀.target := fun u hu => hax u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hss : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have hpdom : e₀.symm (s, 0) ∈ EGeZeroTube.dom C₁ S₁ O := hδO (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hpb : C₁.le ⊤ (e₀.symm (s, 0)) b := hb' ▸ EGeZeroSpears.le_of_axis h₁ he₀ hst.le hI
  have hne : e₀.symm (s, 0) ≠ b := fun h => hst.ne (congrArg Prod.fst (e₀.symm.injOn (hI s hss) ht (h.trans hb'.symm)))
  have hsing : ∀ u ∈ Icc s t, e₀.symm (u, 0) ∈ Sing 𝐆 𝐗 M₁ := fun u hu => ((mem_singType_chart he₀ (hI u hu)).2 rfl).1
  have hpΔ : e₀.symm (s, 0) ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) b := by
    have hc : ContinuousOn (fun u : ℝ => e₀.symm (u, 0)) (Icc s t) := e₀.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun u hu => hI u hu
    exact (isPreconnected_Icc.image _ hc).subset_connectedComponentIn ⟨t, right_mem_Icc.2 hst.le, hb'⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hsing u hu) ⟨s, hss, rfl⟩
  have hΔ : EGeZeroSpears.IsBTZLine (connectedComponentIn (Sing 𝐆 𝐗 M₁) b) := ⟨b, hb, rfl⟩
  obtain ⟨Q, hQ⟩ := exists_cuspSpear_of_chart h₀ hE h₁ hι hS₀ (hasSpearChart h₀ hE hc hmax h₁ hι hmax₁ ((mem_singType_chart he₀ (hI s hss)).2 rfl))
  -- the radius
  obtain ⟨W, f, hW, hf, hfo, hfe⟩ := CuspCauchy.exists_param Q.isEChart
  have hsW : EGeZeroSpears.spear Q.v Q.R ⊆ W := by
    rw [hW]; exact fun (x : EGeZeroSpears.Mod0) (hx : EGeZeroSpears.co x ∈ E0Spear.spear Q.v Q.R) => Q.subset hx
  obtain ⟨R', hR', hR'R, hdom⟩ := EGeZeroTube.exists_spear_subset_dom h₁ hG hf hfo Q.R_pos hsW hS₁ hO (by rw [hfe, EGeZeroSpears.co_vertex]; show Q.vertex ∈ _; rw [hQ]; exact hpdom)
  have hr : 0 < min R' ε := lt_min hR' hε
  have hrR : min R' ε ≤ Q.R := (min_le_left _ _).trans hR'R
  have hN := (Q.shrink hr hrR).isSpearNbhd h₁ hG
  have hv : (Q.shrink hr hrR).vertex = e₀.symm (s, 0) := hQ
  rw [hv, ← hΔ.eq_of_mem hpΔ, ← hv] at hN
  refine ⟨Q.shrink hr hrR, min_le_right _ _, hN, ?_, fun y hy => hdom ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 hN.mem_nhdsSet ⟨mem_connectedComponentIn hb.1, by rw [hv]; exact hpb, by rw [hv]; exact hne.symm⟩
  · have h2 : EGeZeroSpears.img f (EGeZeroSpears.spear Q.v R') = Q.e.symm '' E0Spear.spear Q.v R' :=
      CuspCauchy.img_eq hW hfe ((CuspCauchy.spear_mono hR'R).trans Q.subset)
    rw [h2]; exact image_mono (CuspCauchy.spear_mono (min_le_left _ _)) hy

/-- **What Step 2 takes** (l.1609, « Since every BTZ-line `Δ` of `M₁` admits a spear neighborhood `𝒮_Δ` »): `Σ₀` any smooth space-like Cauchy surface of `M₀`, `Σ₁` any
Cauchy surface of `M₁`. Each BTZ line of `M₁` meets `Σ₁` in one point `b`; there is a family of spear neighbourhoods `𝒮_b` in `M₁`, one around each BTZ line, pairwise
disjoint, locally finite, of radii as small as wanted, with `b` in the interior of `𝒮_b`, in each of which `Σ₀` is a smooth space-like graph over the punctured closed
disc that goes to `+∞` at the axis. -/
theorem exists_cuspSpears (h₀ : IsSpacetime C₀) (hE : BTZType.IsEManifold M₀ {β | 0 < β}) (hc : CuspCauchy.IsCauchyComplete C₀)
    (hmax : E0Class.IsCauchyMaximal C₀ {β | 0 < β}) (h₁ : IsSpacetime C₁) (hι : EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι) (hmax₁ : IsBTZMaximal.{0, 0} C₁)
    {S₀ : Set M₀} (hS₀ : CuspCauchy.IsSmoothCauchySurface C₀ S₀) {S₁ : Set M₁} (hS₁ : C₁.IsCauchySurface S₁) {ε : ↥(S₁ ∩ singType M₁ 0) → ℝ} (hε : ∀ b, 0 < ε b) :
    (∀ p ∈ singType M₁ 0, ∃! b : ↥(S₁ ∩ singType M₁ 0), p ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) (b : M₁)) ∧
    ∃ Q : ↥(S₁ ∩ singType M₁ 0) → CuspSpear (ι '' S₀), (∀ b, (Q b).R ≤ ε b) ∧
      (∀ b : ↥(S₁ ∩ singType M₁ 0), IsSpearNbhd C₁ (connectedComponentIn (Sing 𝐆 𝐗 M₁) (b : M₁)) (Q b).vertex (Q b).R (Q b).body) ∧
      (∀ b : ↥(S₁ ∩ singType M₁ 0), (b : M₁) ∈ interior (Q b).body) ∧ (Pairwise fun b c => Disjoint (Q b).body (Q c).body) ∧ LocallyFinite fun b => (Q b).body := by
  have hG := hι.globallyHyperbolic_target
  haveI := h₁.t2; haveI := h₁.secondCountable
  haveI := (singularFlatAxioms h₁).locallyCompact
  letI := metrizableSpaceMetric M₁
  refine ⟨fun p hp => ?_, ?_⟩
  · obtain ⟨γ, -, -, hγ, hr⟩ := exists_line h₁ hp.1
    obtain ⟨b, ⟨⟨t, -, htb⟩, hbS⟩, huniq⟩ := hS₁ univ γ hγ
    have hbp : b ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) p := hr ▸ ⟨t, htb⟩
    have hb0 : b ∈ singType M₁ 0 := connectedComponentIn_subset _ _ (by rwa [connectedComponentIn_sing h₁.isEManifold hp] at hbp)
    refine ⟨⟨b, hbS, hb0⟩, ?_, fun c hc => Subtype.ext (huniq _ ⟨?_, c.2.1⟩)⟩
    · show p ∈ connectedComponentIn _ b
      rw [← connectedComponentIn_eq hbp]; exact mem_connectedComponentIn hp.1
    · have h2 : (c : M₁) ∈ connectedComponentIn (Sing 𝐆 𝐗 M₁) p := by
        rw [← connectedComponentIn_eq hc]; exact mem_connectedComponentIn c.2.2.1
      rw [← hr] at h2
      obtain ⟨u, hu⟩ := h2
      exact ⟨u, trivial, hu⟩
  · obtain ⟨O, h1, h2, h3, h4⟩ := EGeZeroSpearFamily.exists_disjoint_nhds (EGeZeroSpearFamily.exists_nhds_subset h₁ hG hS₁)
    choose Q h5 h6 h7 h8 using fun b : ↥(S₁ ∩ singType M₁ 0) =>
      exists_cuspSpear_in_dom h₀ hE hc hmax h₁ hι hmax₁ hS₀ hS₁ b.2.1 b.2.2 (h1 b) (h2 b) (hε b)
    exact ⟨Q, h5, h6, h7, fun b c hbc => (EGeZeroSpearFamily.disjoint_dom h₁ hG hS₁ (h3 hbc)).mono (h8 b) (h8 c),
      (EGeZeroSpearFamily.locallyFinite_dom h₁ hG hS₁ h4).subset h8⟩

/-- **Step 1 as printed** (l.1583–1586, l.1595–1604): `M` a globally hyperbolic `𝔼_{≥0}`-manifold, `M₀ = reg_{>0}(M)`; if (i) `M₀` is Cauchy-complete and
Cauchy-maximal, then every BTZ line of `M₁`, a maximal BTZ-extension of `M₀`, has a spear neighbourhood, of vertex any of its points, whose regular part is in `M₀`. -/
theorem step1_printed {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} (hM : IsSpacetime C) (hG : C.GloballyHyperbolic)
    {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) (hc : SmoothCauchy.IsSmoothCauchyComplete (openCausality C O))
    (hmax : E0Class.IsCauchyMaximal (openCausality C O) {β | 0 < β}) {κ : O → M₁} (h₁ : IsSpacetime C₁)
    (hκ : EGeZeroBridge.IsBTZEmbedding (openCausality C O) C₁ κ) (hmax₁ : IsBTZMaximal.{0, 0} C₁) {Δ : Set M₁} (hΔ : EGeZeroSpears.IsBTZLine Δ) {p : M₁}
    (hp : p ∈ Δ) : ∃ (R : ℝ) (U : Set M₁), IsSpearNbhd C₁ Δ p R U ∧ U ⊆ Δ ∪ range κ :=
  exists_isSpearNbhd (btzrem_reg_GH hM hG hO).2.1 (btzrem_reg_GH hM hG hO).2.2.1 hc.weak hmax h₁ hκ hmax₁ hΔ hp

end Step1

/-! ## 6. An instance -/

section Instance

attribute [local instance] causalStr

open E0Class (regOpens regFlat IsCauchyEmb IsCauchyMaximal)

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

omit [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] in
/-- The causality of a manifold with flat charts in its atlas is that of the flat spacetime. -/
theorem flatCausality_eq {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [ChartedSpace 𝐗 N] [HasGroupoid N (Causal.gxGroupoid 𝐆 𝐗)]
    (hA : ∀ e ∈ atlas 𝐗 N, e ∈ aeAtlas 𝐆 𝐗 N) {D : Causal.Causality N} (hO : IsSpacetime D) : D = Causal.Flat.flatCausality 2 N := by
  obtain ⟨D', hD', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hO.isEManifold)
  have hDD : D = D' := huniq D hO.absolutelyMinimal (isNatural_iff.1 hO.isNatural)
  have hchart : ∀ e ∈ atlas 𝐗 N, Causal.ChartIso D (Causal.minkowski 2) e := fun e he => by
    rw [hDD]; exact hD'.1 e (hA e he)
  exact Causal.Flat.eq_flatCausality D
    (fun e he => Causal.chartIso_of_mem_maximalAtlas Causal.minkowski_causallyArcConnected Causal.Flat.isom_strongMorphism hchart hO.absolutelyMinimal he) hO.absolutelyMinimal

/-- The causality of `reg(M)` is that of the flat spacetime. -/
theorem flatCausality_regFlat [T2Space M] [ConnectedSpace M] (hC : IsSpacetime C) :
    openCausality C (regOpens M) = Causal.Flat.flatCausality 2 (regFlat M) := by
  letI := E0Class.regChartedSpace (regOpens M) subset_rfl
  haveI := E0Class.hasGroupoid_regChartedSpace (regOpens M) subset_rfl
  exact flatCausality_eq (N := regOpens M) (fun e he => CuspCauchy.mem_aeAtlas_of_regChartedSpace he) (EGeZeroTube.isSpacetime_open hC (regOpens M))

/-- An a.e. morphism `φ : reg(M) → N`, `N` without singular point, is a local isometry of flat spacetimes. -/
theorem isLocalIsometry_reg [T2Space M] [ConnectedSpace M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [T2Space N] [ConnectedSpace N]
    {φ : regOpens M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (ho : IsOpenEmbedding φ) (hN : ∀ y : N, y ∈ regOpens N) :
    Causal.Flat.IsLocalIsometry 2 (M := regFlat M) (N := regFlat N) (fun x : regOpens M => (⟨φ x, hN _⟩ : regOpens N)) := by
  refine Causal.Flat.isLocalIsometry_iff_eventually.2 ⟨ho.continuous.subtype_mk _, fun x => ?_⟩
  haveI : Nonempty (regOpens M) := ⟨x⟩
  have hk := isAEChart_of_isOpenEmbedding hφ ho (e := ho.toOpenPartialHomeomorph φ) rfl
  have hi := isAEChart_of_isOpenEmbedding (isAEMorphism_opensSingular_val (G := 𝐆) (X := 𝐗) (regOpens M)) (regOpens M).isOpen.isOpenEmbedding_subtypeVal
    (e := (regOpens M).isOpen.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph Subtype.val) rfl
  have h1 := (mem_support.1 (show regOpens M from x).2).choose_spec
  have h2 := (mem_support.1 (hN (φ x))).choose_spec
  obtain ⟨g, hg⟩ := (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (regOpens M)).1.1.eventually_smul_eq (hi.trans_chart_mem_aeAtlas h1.1) (hk.trans_chart_mem_aeAtlas h2.1)
    ⟨trivial, h1.2⟩ ⟨trivial, h2.2⟩
  exact ⟨g, hg⟩

/-- **`reg(M)` is Cauchy-maximal**, for `M` a connected Cauchy-maximal `𝔼₀`-manifold: `GX.E0RegComplete.gh_mgh_regM`, in the words of this file, for the instance. For every
`𝔼_{≥0}`-manifold it is the target T-btz-egezero-reg-complete. -/
theorem isCauchyMaximal_reg [ConnectedSpace M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hmax : IsCauchyMaximal C {0}) : IsCauchyMaximal (openCausality C (regOpens M)) {β | 0 < β} := by
  haveI := hC.t2; haveI := hC.secondCountable
  have hmgh : Causal.Flat.MGH (regFlat M) := by
    letI := E0Class.e0ChartedSpace hM
    have hs := E0Class.isSame_e0ChartedSpace hM
    haveI := hs.hasGroupoid
    have hm := (hs.isCauchyMaximal_iff hC (mem_singleton _)).1 hmax
    obtain ⟨S, hS⟩ := exists_isCauchySurface hC hG
    obtain ⟨-, -, rfl⟩ := hs.isSpacetime_iff.1 hC
    exact hs.mgh_iff.2 (E0RegComplete.gh_mgh_regM hG hS hm).2
  intro N _ _ D φ hD _ hφ
  haveI := hD.t2
  haveI := hφ.connectedSpace hD
  have hN0 : Sing 𝐆 𝐗 N = ∅ := by
    have h1 : BTZType.IsEManifold (regOpens M) ∅ := fun x hx => absurd x.2 (by rwa [sing_opensSingular] at hx)
    have h2 := hφ.isEManifold hD h1
    exact eq_empty_iff_forall_notMem.2 fun x hx => by obtain ⟨α, hα, -⟩ := h2 x hx; exact hα
  have hNr : ∀ y : N, y ∈ regOpens N := fun y => by
    show y ∈ Reg 𝐆 𝐗 N
    by_contra h
    have : y ∈ Sing 𝐆 𝐗 N := h
    rw [hN0] at this; exact this
  have hNt : regOpens N = ⊤ := top_unique fun y _ => hNr y
  let f : regOpens M → regOpens N := fun x => ⟨φ x, hNr _⟩
  haveI := (EGeZeroTube.isSpacetime_open hC (regOpens M)).isEManifold.locallyConnectedSpace
  have hfa : IsAEMorphism 𝐆 𝐗 f := isAEMorphism_of_val_comp _ hφ.isAEMorphism
  have hfi : Injective f := fun a b hab => hφ.isOpenEmbedding.injective (congrArg Subtype.val hab)
  have hNs := EGeZeroTube.isSpacetime_open hD (regOpens N)
  have hNG : (openCausality D (regOpens N)).GloballyHyperbolic := EGeZeroTube.globallyHyperbolic_open hD hφ.globallyHyperbolic_target
    ⟨subset_univ _, fun _ _ _ _ y _ => hNr y⟩
  obtain ⟨S, hS, hS'⟩ := hφ.exists_cauchy
  have hSf : (openCausality D (regOpens N)).IsCauchySurface (f '' S) := by
    have h1 : D.IsCauchySurfaceOn (regOpens N) (φ '' S) := by rw [hNt]; exact hS'
    have h2 : (Subtype.val ⁻¹' (φ '' S) : Set (regOpens N)) = f '' S := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ => ⟨x, hx, Subtype.ext hxy⟩, fun ⟨x, hx, hxy⟩ => ⟨x, hx, congrArg Subtype.val hxy⟩⟩
    rw [← h2]; exact h1.toSubtype
  have hiso : Causal.Flat.IsLocalIsometry 2 (M := regFlat M) (N := regFlat N) f := isLocalIsometry_reg hφ.isAEMorphism hφ.isOpenEmbedding hNr
  have hcau : Causal.IsCauchyEmbedding (Causal.Flat.flatCausality 2 (regFlat M)) (Causal.Flat.flatCausality 2 (regFlat N)) f := by
    have h1 : Causal.IsCauchyEmbedding (openCausality C (regOpens M)) (openCausality D (regOpens N)) f :=
      ⟨hφ.globallyHyperbolic_source, hNG, EGeZeroAbsMax.isEMorphism (EGeZeroTube.isSpacetime_open hC _) hNs hfa hfi, hfi, S, hS, hSf⟩
    rw [flatCausality_regFlat hC, flatCausality_regFlat hD] at h1
    exact h1
  intro y
  obtain ⟨x, hx⟩ := hmgh.2 (regFlat N) f ⟨⟨hiso, hfi⟩, hcau⟩ ⟨y, hNr y⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- **Where the hypotheses come from**: `M` a globally hyperbolic `𝔼_{≥0}`-manifold with a BTZ point, such that `M₀ = reg_{>0}(M)` is Cauchy-complete and
Cauchy-maximal, (i) of l.1583. Then a maximal BTZ-extension `M₁` of `M₀` has a BTZ point, else `M₀` would be BTZ-maximal, against `M₀ ⊂ M`; and it has the massive types
of `M`. -/
theorem exists_hypotheses (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) (hb : (singType M 0).Nonempty) :
    ∃ (M₁ : Type) (_ : TopologicalSpace M₁) (_ : SingularGXStructure 𝐆 𝐗 M₁) (C₁ : Causal.Causality M₁) (ι : O → M₁), IsSpacetime C₁ ∧
      EGeZeroBridge.IsBTZEmbedding (openCausality C O) C₁ ι ∧ IsBTZMaximal.{0, 0} C₁ ∧ (singType M₁ 0).Nonempty ∧
      ∀ α : ℝ, 0 < α → (singType M α).Nonempty → (singType M₁ α).Nonempty := by
  haveI := hC.t2; haveI := hC.isEManifold.locallyConnectedSpace
  obtain ⟨b, hb⟩ := hb
  obtain ⟨g1, g2, g3, -⟩ := btzrem_reg_GH hC hG hO
  obtain ⟨M₁, _, _, C₁, ι, h₁, hι, hmax₁, -⟩ := btz_ext_nonneg.{0, 0, 0} g2 g1
  have hιo := isOpenEmbedding_of_btz g2 h₁ hι
  have hOm : ∀ z : M, z ∉ singType M 0 → z ∈ O := fun z hz => by rw [← SetLike.mem_coe, hO, regType_pos_eq hC.isEManifold]; exact hz
  haveI := h₁.isEManifold.locallyConnectedSpace
  refine ⟨M₁, _, _, C₁, ι, h₁, hι, hmax₁, ?_, fun α hα ⟨x, hx⟩ => ?_⟩
  · by_contra hne
    have hsurj : Surjective ι := fun y => (mem_range_iff_of_btz g2 g3 h₁ hι y).2 fun hy => hne ⟨y, hy⟩
    let H : O ≃ₜ M₁ := (Equiv.ofBijective ι ⟨hι.injective, hsurj⟩).toHomeomorphOfIsInducing hιo.isInducing
    have hHa : IsAEMorphism 𝐆 𝐗 (H.symm : M₁ → O) := IsAEMorphism.symm_of_homeomorph (show IsAEMorphism 𝐆 𝐗 (H : O → M₁) from hι.isAEMorphism)
    obtain ⟨y, hy⟩ := hmax₁ M C (Subtype.val ∘ H.symm) hC ⟨hι.globallyHyperbolic_target, hG, (isAEMorphism_opensSingular_val _).comp hHa,
      Subtype.val_injective.comp H.symm.injective, fun z hz => by_contra fun h0 => hz ⟨H ⟨z, hOm z h0⟩, by simp⟩⟩ b
    have h2 : b ∈ (O : Set M) := hy ▸ (H.symm y).2
    rw [hO, regType_pos_eq hC.isEManifold] at h2
    exact h2 hb
  · have hxO : x ∈ O := hOm x fun h0 => hα.ne (h0.2.unique h0.1 hx.2)
    exact ⟨ι ⟨x, hxO⟩, mem_singType_image hι.isAEMorphism hιo
      ((EGeZeroExtensions.mem_singType_iff_of_isOpenEmbedding (isAEMorphism_opensSingular_val O) O.isOpen.isOpenEmbedding_subtypeVal).1 hx)⟩

/-- **An instance of all the hypotheses at once, with a BTZ line in `M₁`**: `M₀ = reg(M)`, `M` the maximal Cauchy extension of `𝔼₀`, and `M₁` a maximal BTZ-extension of
`M₀`. -/
theorem exists_instance : ∃ (M₀ M₁ : Type) (_ : TopologicalSpace M₀) (_ : TopologicalSpace M₁) (_ : SingularGXStructure 𝐆 𝐗 M₀) (_ : SingularGXStructure 𝐆 𝐗 M₁)
    (C₀ : Causal.Causality M₀) (C₁ : Causal.Causality M₁) (ι : M₀ → M₁), IsSpacetime C₀ ∧ BTZType.IsEManifold M₀ {β | 0 < β} ∧
      CuspCauchy.IsCauchyComplete C₀ ∧ IsCauchyMaximal C₀ {β | 0 < β} ∧ IsSpacetime C₁ ∧ EGeZeroBridge.IsBTZEmbedding C₀ C₁ ι ∧ IsBTZMaximal.{0, 0} C₁ ∧
      (singType M₁ 0).Nonempty := by
  obtain ⟨M, _, _, C, S, hC, _, hM, hG, hmax, hS, hSc, ⟨b, hbS, hb⟩, hc⟩ := CuspCauchy.exists_instance_e0
  have hO : ((regOpens M : Opens M) : Set M) = regType M {β | 0 < β} := by
    rw [regType_pos_eq hC.isEManifold]
    ext x
    show x ∈ Reg 𝐆 𝐗 M ↔ ¬ x ∈ singType M 0
    refine ⟨fun h1 h2 => h2.1 h1, fun h1 => by_contra fun h2 => ?_⟩
    obtain ⟨β, hβ, h3⟩ := hM x h2
    exact h1 ⟨h2, (show β = 0 from hβ) ▸ h3⟩
  obtain ⟨M₁, _, _, C₁, ι, h₁, hι, hmax₁, hne, -⟩ := exists_hypotheses hC hG hO ⟨b, hb⟩
  exact ⟨regOpens M, M₁, _, _, _, _, _, C₁, ι, (btzrem_reg_GH hC hG hO).2.1, (btzrem_reg_GH hC hG hO).2.2.1, hc, isCauchyMaximal_reg hC hM hG hmax, h₁, hι, hmax₁, hne⟩

end Instance

end EGeZeroBluntInside
end GX
