import Lorentz.InteriorDiameter.Profile
import Lorentz.InteriorReach
import Lorentz.QuasilinearSlice

/-!
# The set `N` of Step 2 of Theorem 4.11, and its Cauchy surfaces

Programme target T-loc-schw-interior-infinite-diameter (`programme/roadmap.toml`; layer 3, model `schwarzschild`). Source: Sbierski, arXiv 1507.00601,
`papers/sbierski-schwarzschild/legacy/orig/InexSchwarzschild2.tex`, the proof of Theorem 4.11, Step 2, `:1864–1921`. **No label is marked.**

> We choose $r_1 \in (0,r_0)$ such that $0>r^*_\mathrm{int}(r_1) > -\frac{\lambda}{2}$ and set $N:=[\{r \leq r_1\} \cap  \{u^*_\mathrm{int} < r^*_\mathrm{int}(r_1) - (t_0 - \lambda)\}
> \cap \{v^*_\mathrm{int} < r^*_\mathrm{int}(r_1) +(t_0 + \lambda)\}] \cup [ \{r_1 < r < r_0\} \cap \{u^*_\mathrm{int} > r^*_\mathrm{int}(r_1) - (t_0 + \lambda)\} \cap \{v^*_\mathrm{int} >
> r^*_\mathrm{int}(r_1) +(t_0 - \lambda)\}]$. Clearly $N$ is connected and it is also not difficult to verify that $N$ is globally hyperbolic with Cauchy hypersurface $\Sigma = (t_0 -
> \lambda, t_0 + \lambda) \times \{r_1\} \times \Sd$. (`:1872–1879`)

* `StepData`: the parameters. `StepData.region`: `N`, as printed. `mem_region_iff`: `r < r₀` and `|t - t₀| < λ - |r^*_int(r) - r^*_int(r₁)|`.
* `N` is open, connected (`connectedSpace_region`), causally convex in `M_int`, globally hyperbolic in ETT's sense (`globallyHyperbolic_region`).
* `StepData.IsProfile f`: the functions whose graphs `{r = f(t)}` are Cauchy surfaces: the constant `r₁` and the `f_n`. **`isCauchySurface_graph`**: the graph is a Cauchy surface of `M_int`;
  **`isCauchySurface_region`**: of the spacetime `(N, g)`, for ETT's notion.
* **`exists_isProfile`**: the functions `f_n` exist.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| `d ≥ 3`, `m > 0` | ✓ carried |
| `t₀`, `λ > 0`, `0 < r₁ < r₀ < r₊`, `r^*_int(r₁) > -λ/2` | ✓ `StepData` |
| `f_n` smooth, `ℝ → ]0, r₁]`, `= r₁` for `|t - t₀| > 7λ/8` | ⚠ weakened in `IsProfile`: `= r₁` for `|t - t₀| ≥ λ`; a positive lower bound |
| `{r = f_n(t)}` spacelike | ✓ `|f′| < |D(f)|`, equivalent (`intMetric_graph_pos_iff`) |

## SCOPE (disclosed)

* The Cauchy hypersurfaces of Definition 2.12 are in `InteriorDiameter.Diameter`. Here the notion is ETT's, for all causal curves, which asks more.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Module Filter InnerProductGeometry
open scoped Manifold ContDiff Lorentz.WarpedProduct

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

namespace Schwarzschild

/-! ### The parameters and the region -/

/-- **The parameters of the construction** (`:1867–1872`): `t₀`, `λ > 0`, and `0 < r₁ < r₀ < r₊` with `0 > r^*_int(r₁) > -λ/2`. -/
structure StepData (d : ℕ) (m : ℝ) where
  /-- The time `t₀`. -/
  t₀ : ℝ
  /-- The half-width `λ`. -/
  lam : ℝ
  /-- The radius `r₀`. -/
  r₀ : ℝ
  /-- The radius `r₁`. -/
  r₁ : ℝ
  lam_pos : 0 < lam
  r₁_pos : 0 < r₁
  r₁_lt : r₁ < r₀
  r₀_lt : r₀ < rPlus d m
  small : -(lam / 2) < rStarInt d m r₁

variable {d : ℕ} {m : ℝ}

/-- **The set `N`**, as printed (`:1874–1878`): the part `{r ≤ r₁}` is bounded by the null hypersurfaces through the edges of
`]t₀ - λ, t₀ + λ[ × {r₁}` to the future, the part `{r₁ < r < r₀}` by those to the past and by `{r = r₀}`. -/
def StepData.regionSet (R : StepData d m) : Set (Interior d m) :=
  ({x | x.1.1.2 ≤ R.r₁} ∩ {x | uStarInt d m x.1.1 < rStarInt d m R.r₁ - (R.t₀ - R.lam)} ∩ {x | vStarInt d m x.1.1 < rStarInt d m R.r₁ + (R.t₀ + R.lam)}) ∪
    ({x | R.r₁ < x.1.1.2 ∧ x.1.1.2 < R.r₀} ∩ {x | rStarInt d m R.r₁ - (R.t₀ + R.lam) < uStarInt d m x.1.1} ∩
      {x | rStarInt d m R.r₁ + (R.t₀ - R.lam) < vStarInt d m x.1.1})

variable [hd : Fact (3 ≤ d)] [hm : Fact (0 < m)] (R : StepData d m)

namespace StepData

omit hd hm in
theorem r₀_pos : 0 < R.r₀ := R.r₁_pos.trans R.r₁_lt

omit hd hm in
theorem r₁_lt_rPlus : R.r₁ < rPlus d m := R.r₁_lt.trans R.r₀_lt

/-- **`N` in one formula**: `r < r₀` and `|t - t₀| < λ - |r^*_int(r) - r^*_int(r₁)|`. -/
theorem mem_regionSet_iff {x : Interior d m} :
    x ∈ R.regionSet ↔ x.1.1.2 < R.r₀ ∧ |x.1.1.1 - R.t₀| < R.lam - |rStarInt d m x.1.1.2 - rStarInt d m R.r₁| := by
  have hx : x.1.1.2 ∈ Ico 0 (rPlus d m) := ⟨x.1.2.1.le, x.1.2.2⟩
  have h1 : R.r₁ ∈ Ico 0 (rPlus d m) := ⟨R.r₁_pos.le, R.r₁_lt_rPlus⟩
  have h01 := R.r₁_lt
  simp only [regionSet, mem_union, mem_inter_iff, mem_setOf_eq, uStarInt, vStarInt, abs_lt]
  rcases le_or_gt x.1.1.2 R.r₁ with h | h
  · have h2 : rStarInt d m R.r₁ ≤ rStarInt d m x.1.1.2 := strictAntiOn_rStarInt.antitoneOn hx h1 h
    rw [abs_of_nonneg (sub_nonneg.2 h2)]
    constructor
    · rintro (⟨⟨-, h3⟩, h4⟩ | ⟨⟨⟨h3, -⟩, -⟩, -⟩)
      · exact ⟨by linarith, by linarith, by linarith⟩
      · exact absurd h3 (not_lt.2 h)
    · rintro ⟨-, h3, h4⟩; exact .inl ⟨⟨h, by linarith⟩, by linarith⟩
  · have h2 : rStarInt d m x.1.1.2 < rStarInt d m R.r₁ := strictAntiOn_rStarInt h1 hx h
    rw [abs_of_neg (sub_neg.2 h2)]
    constructor
    · rintro (⟨⟨h3, -⟩, -⟩ | ⟨⟨⟨-, h5⟩, h3⟩, h4⟩)
      · exact absurd h (not_lt.2 h3)
      · exact ⟨h5, by linarith, by linarith⟩
    · rintro ⟨h5, h3, h4⟩; exact .inr ⟨⟨⟨h, h5⟩, by linarith⟩, by linarith⟩

omit hd hm in
theorem continuous_rStarInt_radius [Fact (3 ≤ d)] [Fact (0 < m)] : Continuous fun x : Interior d m ↦ rStarInt d m x.1.1.2 :=
  continuousOn_rStarInt.comp_continuous (by fun_prop) fun x ↦ ⟨x.1.2.1.le, x.1.2.2⟩

theorem isOpen_regionSet : IsOpen R.regionSet := by
  have h : R.regionSet = {x : Interior d m | x.1.1.2 < R.r₀} ∩ {x | |x.1.1.1 - R.t₀| < R.lam - |rStarInt d m x.1.1.2 - rStarInt d m R.r₁|} := by
    ext x; exact R.mem_regionSet_iff
  rw [h]
  refine (isOpen_lt (by fun_prop) continuous_const).inter (isOpen_lt (by fun_prop) (continuous_const.sub (continuous_abs.comp ?_)))
  exact continuous_rStarInt_radius.sub continuous_const

/-- **The region `N`** as an open subset of `M_int`. -/
def region : Opens (Interior d m) := ⟨R.regionSet, R.isOpen_regionSet⟩

theorem mem_region_iff {x : Interior d m} :
    x ∈ R.region ↔ x.1.1.2 < R.r₀ ∧ |x.1.1.1 - R.t₀| < R.lam - |rStarInt d m x.1.1.2 - rStarInt d m R.r₁| := R.mem_regionSet_iff

/-- `N ⊆ ]t₀ - λ, t₀ + λ[ × ]0, r₀[ × S^{d-1}`. -/
theorem abs_lt_of_mem_region {x : Interior d m} (hx : x ∈ R.region) : |x.1.1.1 - R.t₀| < R.lam ∧ x.1.1.2 < R.r₀ := by
  obtain ⟨h1, h2⟩ := R.mem_region_iff.1 hx
  exact ⟨by linarith [abs_nonneg (rStarInt d m x.1.1.2 - rStarInt d m R.r₁)], h1⟩

/-- `N` is spherically symmetric: whether a point is in `N` does not depend on its angle. -/
theorem mem_region_iff_of_angle (p : intPlane d m) (θ θ' : Sph d) : ((p, θ) : Interior d m) ∈ R.region ↔ ((p, θ') : Interior d m) ∈ R.region := by
  rw [mem_region_iff, mem_region_iff]

/-! ### `N` is causally convex, globally hyperbolic, connected -/

/-- **`N` is causally convex in `M_int`**: with `x`, `z ∈ N` it contains every `y` with `x ≤ y ≤ z`. -/
theorem causallyConvexIn_region : (intTime d m).causality.CausallyConvexIn (R.region : Set (Interior d m)) ⊤ := by
  refine ⟨subset_univ _, fun x hx z hz y hy ↦ ?_⟩
  obtain ⟨hxy, hyz⟩ := Causal.Causality.mem_diamond.1 hy
  obtain ⟨h1, h2⟩ := R.mem_region_iff.1 hx
  obtain ⟨-, h4⟩ := R.mem_region_iff.1 hz
  have a1 := int_abs_le_of_le hxy
  have a2 := int_abs_le_of_le hyz
  have b1 : y.1.1.2 ≤ x.1.1.2 := (int_le_of_le hxy).1.elim (fun h ↦ by rw [h]) le_of_lt
  refine R.mem_region_iff.2 ⟨b1.trans_lt h1, ?_⟩
  have c1 := abs_nonneg (y.1.1.1 - x.1.1.1)
  have c2 := abs_nonneg (z.1.1.1 - y.1.1.1)
  rcases le_total (rStarInt d m R.r₁) (rStarInt d m y.1.1.2) with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    rw [abs_of_nonneg (a := rStarInt d m z.1.1.2 - rStarInt d m R.r₁) (by linarith)] at h4
    have := abs_sub_le y.1.1.1 z.1.1.1 R.t₀
    rw [abs_sub_comm y.1.1.1 z.1.1.1] at this
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 h)]
    rw [abs_of_nonpos (a := rStarInt d m x.1.1.2 - rStarInt d m R.r₁) (by linarith)] at h2
    have := abs_sub_le y.1.1.1 x.1.1.1 R.t₀
    linarith

/-- `N` is globally hyperbolic in ETT's sense, as an open subset of `M_int`. -/
theorem globallyHyperbolicOn_region : (intTime d m).causality.GloballyHyperbolicOn R.region :=
  .of_causallyConvexIn (intTime d m).causality_causallyArcConnected (Causal.Causality.globallyHyperbolicOn_top.2 intTime_globallyHyperbolic) R.causallyConvexIn_region

/-- **The spacetime `(N, g)` is globally hyperbolic in ETT's sense**, which is O'Neill's. -/
theorem globallyHyperbolic_region : ((intTime d m).restrict R.region).causality.GloballyHyperbolic := by
  rw [TimeOrientation.restrict_causality]
  exact Causal.Causality.globallyHyperbolic_toSubtype R.globallyHyperbolicOn_region

/-- **`N` is connected** (`:1879`): along `r` every point goes to `{r = r₁}`. -/
instance connectedSpace_region : ConnectedSpace R.region := by
  refine isConnected_iff_connectedSpace.1 ?_
  have h1p : 0 < R.r₁ ∧ R.r₁ < rPlus d m := ⟨R.r₁_pos, R.r₁_lt_rPlus⟩
  let G : ℝ × Sph d → Interior d m := radLevel h1p
  have hG : Continuous G := (contMDiff_radLevel h1p 1).continuous
  obtain ⟨θ₀⟩ : Nonempty (Sph d) := inferInstance
  have hS : IsConnected (G '' (Ioo (R.t₀ - R.lam) (R.t₀ + R.lam) ×ˢ (univ : Set (Sph d)))) :=
    ((isConnected_Ioo (by linarith [R.lam_pos])).prod isConnected_univ).image _ hG.continuousOn
  have hGN : ∀ t θ, |t - R.t₀| < R.lam → G (t, θ) ∈ R.region := fun t θ h ↦ by
    refine R.mem_region_iff.2 ⟨R.r₁_lt, ?_⟩
    change |t - R.t₀| < R.lam - |rStarInt d m R.r₁ - rStarInt d m R.r₁|
    simpa using h
  have hbase : G (R.t₀, θ₀) ∈ R.region := hGN _ _ (by simpa using R.lam_pos)
  refine ⟨⟨_, hbase⟩, isPreconnected_of_forall (G (R.t₀, θ₀)) fun x hx ↦ ?_⟩
  -- the radial segment from `x` to `{r = r₁}`
  have hseg : ∀ r ∈ uIcc x.1.1.2 R.r₁, 0 < r ∧ r < rPlus d m := fun r hr ↦
    ⟨(lt_min x.1.2.1 R.r₁_pos).trans_le hr.1, hr.2.trans_lt (max_lt x.1.2.2 R.r₁_lt_rPlus)⟩
  let c : uIcc x.1.1.2 R.r₁ → Interior d m := fun r ↦ (⟨(x.1.1.1, r.1), hseg r.1 r.2⟩, x.2)
  have hc : Continuous c := by fun_prop
  have hcc : IsPreconnected (range c) := by
    haveI : PreconnectedSpace (uIcc x.1.1.2 R.r₁) := isPreconnected_iff_preconnectedSpace.1 isPreconnected_uIcc
    exact isPreconnected_range hc
  obtain ⟨h1, h2⟩ := R.mem_region_iff.1 hx
  have hcN : range c ⊆ R.region := by
    rintro _ ⟨⟨r, hr⟩, rfl⟩
    refine R.mem_region_iff.2 ⟨hr.2.trans_lt (max_lt h1 R.r₁_lt), ?_⟩
    change |x.1.1.1 - R.t₀| < R.lam - |rStarInt d m r - rStarInt d m R.r₁|
    refine h2.trans_le (sub_le_sub_left ?_ _)
    have hr' : r ∈ Ico 0 (rPlus d m) := ⟨(hseg r hr).1.le, (hseg r hr).2⟩
    have hx' : x.1.1.2 ∈ Ico 0 (rPlus d m) := ⟨x.1.2.1.le, x.1.2.2⟩
    have h1' : R.r₁ ∈ Ico 0 (rPlus d m) := ⟨R.r₁_pos.le, R.r₁_lt_rPlus⟩
    have hanti := (strictAntiOn_rStarInt (d := d) (m := m)).antitoneOn
    rcases le_total x.1.1.2 R.r₁ with h | h
    · rw [uIcc_of_le h] at hr
      have e1 := hanti hx' hr' hr.1
      have e2 := hanti hr' h1' hr.2
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · rw [uIcc_of_ge h] at hr
      have e1 := hanti hr' hx' hr.2
      have e2 := hanti h1' hr' hr.1
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hxt := (R.abs_lt_of_mem_region hx).1
  have hxt' := abs_lt.1 hxt
  have m1 : G (R.t₀, θ₀) ∈ G '' (Ioo (R.t₀ - R.lam) (R.t₀ + R.lam) ×ˢ (univ : Set (Sph d))) :=
    ⟨(R.t₀, θ₀), ⟨⟨by linarith [R.lam_pos], by linarith [R.lam_pos]⟩, mem_univ _⟩, rfl⟩
  have m2 : G (x.1.1.1, x.2) ∈ G '' (Ioo (R.t₀ - R.lam) (R.t₀ + R.lam) ×ˢ (univ : Set (Sph d))) :=
    ⟨(x.1.1.1, x.2), ⟨⟨by linarith [hxt'.1], by linarith [hxt'.2]⟩, mem_univ _⟩, rfl⟩
  have m3 : G (x.1.1.1, x.2) ∈ range c := ⟨⟨R.r₁, right_mem_uIcc⟩, rfl⟩
  have m4 : x ∈ range c := ⟨⟨x.1.1.2, left_mem_uIcc⟩, rfl⟩
  refine ⟨_, union_subset ?_ hcN, .inl m1, .inr m4, hS.isPreconnected.union _ m2 m3 hcc⟩
  rintro _ ⟨⟨t, θ⟩, ⟨ht, -⟩, rfl⟩
  exact hGN t θ (abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end StepData

/-! ### Graphs `{r = f(t)}` -/

/-- **A profile**: a smooth function `f : ℝ → ]0, r₁]` with a positive lower bound, equal to `r₁` for `|t - t₀| ≥ λ`, such that `{r = f(t)}` is spacelike,
`|f′| < |D(f)|` (`intMetric_graph_pos_iff`). The paper's `f_n` (`:1881–1887`) and the constant `r₁` are of this kind. -/
structure StepData.IsProfile (f : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ f
  exists_pos : ∃ a > 0, ∀ t, a ≤ f t
  le : ∀ t, f t ≤ R.r₁
  eq : ∀ t, R.lam ≤ |t - R.t₀| → f t = R.r₁
  spacelike : ∀ t, |deriv f t| < -D d m (f t)

namespace StepData.IsProfile

variable {R} {f : ℝ → ℝ} (hf : R.IsProfile f)
include hf

omit hd hm in
theorem mem (t : ℝ) : 0 < f t ∧ f t < rPlus d m := by
  obtain ⟨a, ha, h⟩ := hf.exists_pos
  exact ⟨ha.trans_le (h t), (hf.le t).trans_lt R.r₁_lt_rPlus⟩

/-- `r^*_int ∘ f` has a slope `< 1` in absolute value. -/
theorem abs_sub_lt {s t : ℝ} (hst : s ≠ t) : |rStarInt d m (f t) - rStarInt d m (f s)| < |t - s| := by
  have hder : ∀ t, HasDerivAt (fun t ↦ rStarInt d m (f t)) ((D d m (f t))⁻¹ * deriv f t) t := fun t ↦
    (hasDerivAt_rStarInt (hf.mem t).1 (hf.mem t).2).comp t (hf.contDiff.differentiable (by simp) t).hasDerivAt
  have hb : ∀ t, |(D d m (f t))⁻¹ * deriv f t| < 1 := fun t ↦ by
    have h1 := D_neg (d := d) (m := m) (hf.mem t).1 (hf.mem t).2
    rw [abs_mul, abs_inv, abs_of_neg h1, inv_mul_lt_iff₀ (neg_pos.2 h1), mul_one]
    exact hf.spacelike t
  have key : ∀ s t, s < t → |rStarInt d m (f t) - rStarInt d m (f s)| < t - s := by
    intro s t hst
    have h1 : StrictMono fun t ↦ t - rStarInt d m (f t) := strictMono_of_deriv_pos fun t ↦ by
      rw [(show HasDerivAt (fun t ↦ t - rStarInt d m (f t)) _ t from (hasDerivAt_id t).sub (hder t)).deriv]; linarith [(abs_lt.1 (hb t)).2]
    have h2 : StrictMono fun t ↦ t + rStarInt d m (f t) := strictMono_of_deriv_pos fun t ↦ by
      rw [(show HasDerivAt (fun t ↦ t + rStarInt d m (f t)) _ t from (hasDerivAt_id t).add (hder t)).deriv]; linarith [(abs_lt.1 (hb t)).1]
    have h3 := h1 hst
    have h4 := h2 hst
    simp only at h3 h4
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  rcases hst.lt_or_gt with h | h
  · rw [abs_of_pos (sub_pos.2 h)]; exact key s t h
  · rw [abs_sub_comm, abs_sub_comm t s, abs_of_pos (sub_pos.2 h)]; exact key t s h

/-- `r^*_int(r₁) ≤ r^*_int(f(t)) < r^*_int(r₁) + λ - |t - t₀|` for `|t - t₀| < λ`: the graph is in `N` there. -/
theorem rStarInt_bounds (t : ℝ) : rStarInt d m R.r₁ ≤ rStarInt d m (f t) ∧ (|t - R.t₀| < R.lam → rStarInt d m (f t) - rStarInt d m R.r₁ < R.lam - |t - R.t₀|) := by
  have h1 := hf.mem t
  refine ⟨strictAntiOn_rStarInt.antitoneOn ⟨h1.1.le, h1.2⟩ ⟨R.r₁_pos.le, R.r₁_lt_rPlus⟩ (hf.le t), fun ht ↦ ?_⟩
  have hl := R.lam_pos
  rcases le_total R.t₀ t with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at ht ⊢
    have h2 := hf.abs_sub_lt (s := R.t₀ + R.lam) (t := t) (by linarith)
    rw [hf.eq (R.t₀ + R.lam) (by rw [add_sub_cancel_left, abs_of_pos hl]), abs_of_nonpos (a := t - (R.t₀ + R.lam)) (by linarith)] at h2
    linarith [(abs_lt.1 h2).2]
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at ht ⊢
    have h2 := hf.abs_sub_lt (s := R.t₀ - R.lam) (t := t) (by linarith)
    rw [hf.eq (R.t₀ - R.lam) (by rw [show R.t₀ - R.lam - R.t₀ = -R.lam by ring, abs_neg, abs_of_pos hl]), abs_of_nonneg (a := t - (R.t₀ - R.lam)) (by linarith)] at h2
    linarith [(abs_lt.1 h2).2]

/-- **`{r = f(t)}` is a Cauchy surface of `M_int`**, for the continuous causal curves (ETT's notion): `r^*_int(r) - r^*_int(f(t))` increases along `≤`, and takes both
signs along an inextensible curve, which meets every `{r = r′}`. -/
theorem isCauchySurface_graph : (intTime d m).causality.IsCauchySurface {x : Interior d m | x.1.1.2 = f x.1.1.1} := by
  let F : Interior d m → ℝ := fun x ↦ rStarInt d m x.1.1.2 - rStarInt d m (f x.1.1.1)
  have hFc : Continuous F := by
    refine continuous_rStarInt_radius.sub ?_
    exact continuousOn_rStarInt.comp_continuous (hf.contDiff.continuous.comp (by fun_prop)) fun x ↦ ⟨(hf.mem _).1.le, (hf.mem _).2⟩
  have hF0 : ∀ x : Interior d m, F x = 0 ↔ x.1.1.2 = f x.1.1.1 := fun x ↦ by
    rw [sub_eq_zero]
    exact strictAntiOn_rStarInt.injOn.eq_iff ⟨x.1.2.1.le, x.1.2.2⟩ ⟨(hf.mem _).1.le, (hf.mem _).2⟩
  have hmono : ∀ {x y : Interior d m}, (intTime d m).causality.le ⊤ x y → x = y ∨ F x < F y := by
    intro x y hxy
    rcases (int_le_of_le hxy).1 with h | h
    · exact .inl h
    · right
      have h1 := int_abs_le_of_le hxy
      have h2 := strictAntiOn_rStarInt (d := d) (m := m) ⟨y.1.2.1.le, y.1.2.2⟩ ⟨x.1.2.1.le, x.1.2.2⟩ h
      change _ - _ < _ - _
      rcases eq_or_ne x.1.1.1 y.1.1.1 with h3 | h3
      · rw [h3]; linarith
      · have h4 := (abs_lt.1 ((hf.abs_sub_lt h3).trans_le h1)).2
        linarith
  obtain ⟨a, ha, hfa⟩ := hf.exists_pos
  have har : a < rPlus d m := (hfa 0).trans_lt (hf.mem 0).2
  intro I c hc
  have hcc : ContinuousOn (fun s ↦ F (c s)) I := hFc.comp_continuousOn hc.1.continuousOn
  -- a point beyond the graph, and one before it
  obtain ⟨_, ⟨⟨s₁, hs₁, rfl⟩, h1⟩, -⟩ := int_isCauchySurface (d := d) (m := m) (r₀ := a / 2) (by linarith) (by linarith) I c hc
  obtain ⟨_, ⟨⟨s₂, hs₂, rfl⟩, h2⟩, -⟩ := int_isCauchySurface (d := d) (m := m) (r₀ := R.r₀) R.r₀_pos R.r₀_lt I c hc
  have h1' : 0 < F (c s₁) := sub_pos.2 (strictAntiOn_rStarInt ⟨(c s₁).1.2.1.le, (c s₁).1.2.2⟩ ⟨(hf.mem _).1.le, (hf.mem _).2⟩ (by
    rw [show (c s₁).1.1.2 = a / 2 from h1]; linarith [hfa (c s₁).1.1.1]))
  have h2' : F (c s₂) < 0 := sub_neg.2 (strictAntiOn_rStarInt ⟨(hf.mem _).1.le, (hf.mem _).2⟩ ⟨(c s₂).1.2.1.le, (c s₂).1.2.2⟩ (by
    rw [show (c s₂).1.1.2 = R.r₀ from h2]; exact (hf.le _).trans_lt R.r₁_lt))
  obtain ⟨s, hs, hs0⟩ := hc.1.ordConnected.isPreconnected.intermediate_value hs₂ hs₁ hcc ⟨h2'.le, h1'.le⟩
  refine ⟨c s, ⟨⟨s, hs, rfl⟩, (hF0 _).1 hs0⟩, ?_⟩
  rintro _ ⟨⟨r, hr, rfl⟩, hr0⟩
  have hr0' : F (c r) = 0 := (hF0 _).2 hr0
  rcases le_total r s with h | h
  · exact (hmono (hc.1.le_of_le hr hs h)).elim id fun h3 ↦ by simp only [hr0', hs0] at h3; exact absurd h3 (lt_irrefl _)
  · exact (hmono (hc.1.le_of_le hs hr h)).elim Eq.symm fun h3 ↦ by simp only [hr0', hs0] at h3; exact absurd h3 (lt_irrefl _)

/-- A point of the graph is in `N` if and only if `|t - t₀| < λ`. -/
theorem mem_region_iff {x : Interior d m} (hx : x.1.1.2 = f x.1.1.1) : x ∈ R.region ↔ |x.1.1.1 - R.t₀| < R.lam := by
  refine ⟨fun h ↦ (R.abs_lt_of_mem_region h).1, fun h ↦ R.mem_region_iff.2 ⟨by rw [hx]; exact (hf.le _).trans_lt R.r₁_lt, ?_⟩⟩
  obtain ⟨h1, h2⟩ := hf.rStarInt_bounds x.1.1.1
  rw [hx, abs_of_nonneg (sub_nonneg.2 h1)]
  linarith [h2 h]

/-- **`{r = f(t)}` is a Cauchy surface of the open set `N`**, ETT's notion. -/
theorem isCauchySurfaceOn_region : (intTime d m).causality.IsCauchySurfaceOn R.region {x : Interior d m | x.1.1.2 = f x.1.1.1} := by
  refine Causal.Causality.IsCauchySurfaceOn.of_causallyConvexIn_of_related (B := ⊤) hf.isCauchySurface_graph R.causallyConvexIn_region fun s hs x hx h ↦ ?_
  refine (hf.mem_region_iff hs).2 (not_le.1 fun hle ↦ ?_)
  have hs1 : s.1.1.2 = R.r₁ := by rw [show s.1.1.2 = f s.1.1.1 from hs]; exact hf.eq _ hle
  have h1 := (R.mem_region_iff.1 hx).2
  have h2 : |s.1.1.1 - x.1.1.1| ≤ |rStarInt d m x.1.1.2 - rStarInt d m R.r₁| := by
    rcases h with h | h
    · have := int_abs_le_of_le h
      rw [hs1] at this
      rw [abs_sub_comm]; exact this.trans (le_abs_self _)
    · have := int_abs_le_of_le h
      rw [hs1] at this
      rw [abs_sub_comm (rStarInt d m x.1.1.2)]; exact this.trans (le_abs_self _)
  have h3 := abs_sub_le s.1.1.1 x.1.1.1 R.t₀
  linarith

/-- The same in the spacetime `(N, g)`. -/
theorem isCauchySurface_region : ((intTime d m).restrict R.region).causality.IsCauchySurface {x : R.region | x.1.1.1.2 = f x.1.1.1.1} := by
  rw [TimeOrientation.restrict_causality]
  exact hf.isCauchySurfaceOn_region.toSubtype

end StepData.IsProfile

/-- The constant `r₁` is a profile: its graph is `Σ`. -/
theorem StepData.isProfile_const : R.IsProfile fun _ ↦ R.r₁ where
  contDiff := contDiff_const
  exists_pos := ⟨R.r₁, R.r₁_pos, fun _ ↦ le_rfl⟩
  le _ := le_rfl
  eq _ _ := rfl
  spacelike t := by rw [deriv_const, abs_zero]; exact neg_pos.2 (D_neg R.r₁_pos R.r₁_lt_rPlus)

/-- **The functions `f_n` exist** (`:1881–1887`): for `0 < ε ≤ r₁` a smooth `f : ℝ → ]0, r₁]` with `f = ε` for `|t - t₀| ≤ λ/4`, `f = r₁` for `|t - t₀| ≥ 7λ/8`, and
`{r = f(t)}` spacelike. This uses `r^*_int(r₁) > -λ/2`: in the coordinate `r^*_int` the graph has to rise by less than `λ/2` over a length `5λ/8`. -/
theorem StepData.exists_isProfile {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ R.r₁) : ∃ f, R.IsProfile f ∧ (∀ t, |t - R.t₀| ≤ R.lam / 4 → f t = ε) ∧
    (∀ t, 7 / 8 * R.lam ≤ |t - R.t₀| → f t = R.r₁) := by
  have hl := R.lam_pos
  have h1' : R.r₁ ∈ Ioo 0 (rPlus d m) := ⟨R.r₁_pos, R.r₁_lt_rPlus⟩
  have hε' : ε ∈ Ioo 0 (rPlus d m) := ⟨hε, hε1.trans_lt R.r₁_lt_rPlus⟩
  set a := rStarInt d m R.r₁ with ha
  set b := rStarInt d m ε with hb
  have hab : a ≤ b := strictAntiOn_rStarInt.antitoneOn (Ioo_subset_Ico_self hε') (Ioo_subset_Ico_self h1') hε1
  have hb0 : b < 0 := rStarInt_neg hε'.1 hε'.2
  have hsm := R.small
  let ψ : ℝ → ℝ := fun t ↦ a + (b - a) * plateauFn ((t - R.t₀) / R.lam)
  have hψ : ∀ t, a ≤ ψ t ∧ ψ t ≤ b := fun t ↦ by
    obtain ⟨p0, p1⟩ := plateauFn_mem ((t - R.t₀) / R.lam)
    constructor
    · have := mul_nonneg (sub_nonneg.2 hab) p0; simp only [ψ]; linarith
    · have := mul_le_mul_of_nonneg_left p1 (sub_nonneg.2 hab); simp only [ψ]; linarith
  have hψ0 : ∀ t, ψ t < 0 := fun t ↦ (hψ t).2.trans_lt hb0
  have hψs : ContDiff ℝ ∞ ψ := contDiff_const.add (contDiff_const.mul (contDiff_plateauFn.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have habs : ∀ t, |(t - R.t₀) / R.lam| = |t - R.t₀| / R.lam := fun t ↦ by rw [abs_div, abs_of_pos hl]
  have hder : ∀ t, HasDerivAt ψ ((b - a) * (deriv plateauFn ((t - R.t₀) / R.lam) * (1 / R.lam))) t := fun t ↦
    (((contDiff_plateauFn.differentiable (by simp) _).hasDerivAt.comp t (((hasDerivAt_id t).sub_const R.t₀).div_const R.lam)).const_mul (b - a)).const_add a
  have hslope : ∀ t, |(b - a) * (deriv plateauFn ((t - R.t₀) / R.lam) * (1 / R.lam))| < 1 := fun t ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hab), abs_of_pos (one_div_pos.2 hl), ← mul_assoc, mul_one_div, div_lt_one hl]
    calc (b - a) * |deriv plateauFn ((t - R.t₀) / R.lam)| ≤ (b - a) * 2 := mul_le_mul_of_nonneg_left (abs_deriv_plateauFn_le _) (sub_nonneg.2 hab)
      _ < R.lam := by linarith
  have hψ1 : ∀ t, |t - R.t₀| ≤ R.lam / 4 → ψ t = b := fun t ht ↦ by
    simp only [ψ]; rw [plateauFn_eq_one (by rw [habs, div_le_iff₀ hl]; linarith)]; ring
  have hψ2 : ∀ t, 7 / 8 * R.lam ≤ |t - R.t₀| → ψ t = a := fun t ht ↦ by
    simp only [ψ]; rw [plateauFn_eq_zero (by rw [habs, le_div_iff₀ hl]; linarith)]; ring
  have hanti := (strictAntiOn_radiusInt (d := d) (m := m)).antitoneOn
  have ha0 : a < 0 := hab.trans_lt hb0
  have hra : radiusInt d m a = R.r₁ := radiusInt_rStarInt h1'
  have hrb : radiusInt d m b = ε := radiusInt_rStarInt hε'
  refine ⟨fun t ↦ radiusInt d m (ψ t), ⟨?_, ⟨ε, hε, fun t ↦ ?_⟩, fun t ↦ ?_, fun t ht ↦ ?_, fun t ↦ ?_⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · exact contDiffOn_radiusInt.comp_contDiff hψs hψ0
  · rw [← hrb]; exact hanti (hψ0 t) hb0 (hψ t).2
  · rw [← hra]; exact hanti ha0 (hψ0 t) (hψ t).1
  · rw [hψ2 t (by linarith), hra]
  · have h2 : HasDerivAt (fun t ↦ radiusInt d m (ψ t)) _ t := (hasDerivAt_radiusInt (hψ0 t)).comp t (hder t)
    have h3 := radiusInt_mem (d := d) (m := m) (hψ0 t)
    have h4 := neg_pos.2 (D_neg h3.1 h3.2)
    rw [h2.deriv, abs_mul, abs_of_neg (neg_pos.1 h4)]
    exact mul_lt_of_lt_one_right h4 (hslope t)
  · simp only; rw [hψ1 t ht, hrb]
  · simp only; rw [hψ2 t ht, hra]

end Schwarzschild

end Lorentz
