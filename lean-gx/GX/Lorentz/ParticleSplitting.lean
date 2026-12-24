import GX.Lorentz.LineAtlasBridge
import GX.Lorentz.CauchyReach
import GX.Lorentz.SmoothTimeFunction

/-!
# BBS § 6.4: a globally hyperbolic singular AdS spacetime with particles is `S × ℝ`, along singular or time-like lines

* `bbscor:splitting` — `colI_v1.tex:2552` — `exists_splitting_of_isGloballyHyperbolicFor`, « ≈ » being a homeomorphism, `C^∞`
  off the lines. The statement of record is `GX.SplittingSmooth.exists_splitting_diffeomorph` (DEC-344): a diffeomorphism,
  the points of the lines included.

In the readings DEC-339, of which (a) is replaced by DEC-344. Target `T-bbs-s6-lens-foliation` (`roadmap/roadmap.toml`, paper `bbs`). `l.` is a
line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only.

> If `(M, g₀)` is globally hyperbolic, there is a decomposition `M ≈ S × ℝ` where every level `S × {∗}` is a
> Cauchy surface, and very vertical line `{∗} × ℝ` is a singular line or a time-like line. (l.2554–2556)

The proof is the printed one (l.2560–2570): a time-like field `Z`, tangent to the lines, and its flow. The field is
another one: near the lines it is vertical in the static charts, and the gradient of `T` is not used.

## Main declarations

`M` is Hausdorff and second countable, `A` a particle structure at κ = −1, `C` its Causality of record.
* **`IsSplitting A C T F`**, `F : M ≃ₜ T⁻¹(0) × ℝ`: the second coordinate is `T`; each vertical is an inextensible
  chronological curve; it is a whole component of the singular set if it has a singular point; if not it is in the
  regular part, `C^∞`, with a time-like velocity in every chart; `F` is a `C^∞` diffeomorphism off the lines.
* **`exists_splitting`**: there is one for every `T` continuous, strictly increasing along the causal curves, with
  Cauchy levels, `C^∞` off the lines with `dT(v) > 0` for `v ≠ 0` future causal.
* **`exists_splitting_of_isGloballyHyperbolicFor`**: from « globally hyperbolic » (l.2465), by
  `GX.SmoothTimeFunction.exists_smoothTimeFunction`; the levels are Cauchy surfaces of record, `C^∞` off the lines.
* **`IsSplitting.exists_homeomorph_onto`**: for every Cauchy surface `S₀`, smooth or not, a homeomorphism `M ≃ₜ S₀ × ℝ`
  with the same levels and the same vertical lines.
* **`IsSplitting.exists_retraction`**: a continuous retraction of `M` on any Cauchy surface, smooth or not, whose
  fibres are inextensible chronological curves, each in the singular set or in the regular part.
  `IsSplitting.exists_slab`: a compact set is between two levels.
* § 1, `IsCurveField`, `IsCurveField.exists_homeomorph`: topology only. Curves parametrised by `T`, unique,
  with continuous local flows, which have a limit at every finite end: they are global and `M ≃ₜ T⁻¹(0) × ℝ`.
* § 2, `line_time`, and § 3, **`vel_eq`**: near a line, the verticals of a static chart about it do not depend on the
  chart. `vel e Γ z` is the vertical velocity of `e` read in the chart `Γ` to `ũAdS₃`. `trans_spec`: a change of charts
  is `C^∞`; `trans_timelike`, `map_vertical`.
* § 4, `IsVertField`, **`exists_vertField`**: a time-like field, `C^∞` off the lines, vertical near them.
* § 5–7: `IsVertField.normalise`, `dT(Z) = 1`; `IsCurveAt`; `exists_dist_lt`: a `C¹` time-like path is slower
  than light; `box_regular`, `box_line`: local flows; `exists_limit`: no curve ends; `isCurveField`.
* § 8, **`IsLocFlow.contDiffAt`**: the flow of a `C^∞` field on a Banach space is `C^∞` in the initial point.
* Instance: `exists_splitting_instance`, `ℝ × HypPlaneCone θ`, not compact, with a singular vertical.

The proof. Static verticals are averaged by a locally finite sum of bumps, `C^∞` off the lines. At a point of a line all
the boxes that count are about this line, and there their verticals agree: by causality two such charts have the same
time up to a constant, since `t ± d` are the times at which the light cone of a point meets the line, and the line has a
coordinate canonical up to translation (`GX.TimelikeLineChart`); a linear map that preserves the cones and `dt` fixes
`∂_t`. With `dT(Z) = 1` a curve of the field without end before the time `b` would be an inextensible curve
that misses `T⁻¹(b)`. So the flow is complete, and `F(x) = (Θ(x, 0), T(x))`, `F⁻¹(σ, t) = Θ(σ, t)`: no compactness is
used. The differential of the flow is the flow on the frames, whence `C^∞` by induction.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold with only massive particles, no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`: not printed, visible hypotheses, DEC-339 (c) |
| globally hyperbolic (l.2465) | ✓ `A.IsGloballyHyperbolicFor C` |
| `M ≈ S × ℝ` | ✓ a homeomorphism, a `C^∞` diffeomorphism off the lines, see (a); `S = T⁻¹(0)`, see (b) |
| every level is a Cauchy surface | ✓ `IsSmoothCauchySurfaceFor`, every `t ∈ ℝ` |
| a vertical line is a singular line | ✓ a connected component of `A.sing` |
| or a time-like line | ✓ regular, `C^∞`, time-like velocity, inextensible |
| `F(x) = (p(x), T(x))`, `p` along the orbits of `Z` (l.2568–2569) | ✓ |

## SCOPE (disclosed)

* **(a) `≈`**. The proof says « diffeomorphism » (l.2569). `F` is one off the lines. At the points of the lines it is a
  homeomorphism, and no smoothness is claimed here: `T` is only known to be continuous there. For the `C^∞` structure of
  `GX.ParticleAtlas` there are `T` and `F` for which `F` is a diffeomorphism, the lines included: `GX.SplittingSmooth`.
* **(b) `S`** is not introduced in the statement. Here it is a level of `T`, a Cauchy surface of record, `C^∞` off the
  lines. For any other Cauchy surface, `IsSplitting.exists_homeomorph_onto`, a homeomorphism; smoothness is not stated.
* **(c)** `exists_isLineChart` repeats the construction of `GX.SlicePush.exists_isStaticChart_singular`, for one more
  clause, the time on the line; one of the two goes when that file is next opened.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped ContDiff NNReal
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.RadialGraph GX.AdSCover GX.GraphReplace
open GX.SmoothGraph GX.CauchySmoothing GX.CauchyTrap GX.TimeStep

namespace GX.ParticleSplitting

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. A field of curves parametrised by a function -/

section Abstract

variable {M : Type*} [TopologicalSpace M]

/-- **A field of curves parametrised by `T`**: `P c s` says that near the time `s` the curve `c` follows the field. -/
structure IsCurveField (T : M → ℝ) (P : (ℝ → M) → ℝ → Prop) : Prop where
  eventually : ∀ {c s}, P c s → ∀ᶠ s' in 𝓝 s, P c s'
  congr : ∀ {c c' : ℝ → M} {s}, P c s → c' =ᶠ[𝓝 s] c → P c' s
  continuousAt : ∀ {c s}, P c s → ContinuousAt c s
  param : ∀ {c s}, P c s → T (c s) = s
  unique : ∀ {c c' : ℝ → M} {s}, P c s → P c' s → c s = c' s → c =ᶠ[𝓝 s] c'
  box : ∀ x, ∃ φ : M × ℝ → M, ∃ V ∈ 𝓝 x, ∃ ε > 0, ContinuousOn φ (V ×ˢ Ioo (T x - ε) (T x + ε)) ∧
    ∀ y ∈ V, T y ∈ Ioo (T x - ε) (T x + ε) ∧ φ (y, T y) = y ∧ ∀ t ∈ Ioo (T x - ε) (T x + ε), P (fun s => φ (y, s)) t
  limit_right : ∀ {c a b}, a < b → (∀ s ∈ Ioo a b, P c s) → ∃ x, Tendsto c (𝓝[<] b) (𝓝 x)
  limit_left : ∀ {c a b}, a < b → (∀ s ∈ Ioo a b, P c s) → ∃ x, Tendsto c (𝓝[>] a) (𝓝 x)

namespace IsCurveField

variable {T : M → ℝ} {P : (ℝ → M) → ℝ → Prop} (h : IsCurveField T P)
include h

/-- Two curves of the field that meet agree, on an interval. -/
theorem eqOn [T2Space M] {c c' : ℝ → M} {I : Set ℝ} (hI' : IsPreconnected I) (h1 : ∀ s ∈ I, P c s)
    (h2 : ∀ s ∈ I, P c' s) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h0 : c s₀ = c' s₀) : EqOn c c' I := by
  have hc : ContinuousOn c I := fun s hs => (h.continuousAt (h1 s hs)).continuousWithinAt
  have hc' : ContinuousOn c' I := fun s hs => (h.continuousAt (h2 s hs)).continuousWithinAt
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.1 hI'
  have hcl : IsClosed {s : I | c s = c' s} := isClosed_eq (continuousOn_iff_continuous_restrict.1 hc)
    (continuousOn_iff_continuous_restrict.1 hc')
  have hop : IsOpen {s : I | c s = c' s} := isOpen_iff_mem_nhds.2 fun s hs =>
    continuous_subtype_val.continuousAt.eventually (h.unique (h1 s s.2) (h2 s s.2) hs)
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨⟨s₀, hs₀⟩, h0⟩
  exact fun s hs => (this ▸ mem_univ (⟨s, hs⟩ : I) : (⟨s, hs⟩ : I) ∈ {s : I | c s = c' s})

/-- A curve of the field over a bounded interval can be continued to the right. -/
theorem extend_right (hT : Continuous T) {c : ℝ → M} {a b m : ℝ} (hm : m ∈ Ioo a b)
    (hc : ∀ s ∈ Ioo a b, P c s) : ∃ c' : ℝ → M, ∃ ε > 0, c' m = c m ∧ ∀ s ∈ Ioo a (b + ε), P c' s := by
  have hab : a < b := hm.1.trans hm.2
  obtain ⟨x, hx⟩ := h.limit_right hab hc
  have hT' : Tendsto (T ∘ c) (𝓝[<] b) (𝓝 (T x)) := (hT.tendsto x).comp hx
  have hTx : T x = b := tendsto_nhds_unique (hT'.congr' (by
    filter_upwards [Ioo_mem_nhdsLT hab] with s hs using h.param (hc s hs))) nhdsWithin_le_nhds
  obtain ⟨φ, V, hV, ε, hε, -, hφ⟩ := h.box x
  rw [hTx] at hφ
  have hev : ∀ᶠ s in 𝓝[<] b, s ∈ Ioo (max m (b - ε)) b := Ioo_mem_nhdsLT (max_lt hm.2 (by linarith))
  obtain ⟨s₁, hs, hsV⟩ := (hev.and (hx hV)).exists
  have hsm : m < s₁ := (le_max_left _ _).trans_lt hs.1
  have hs1 : s₁ ∈ Ioo a b := ⟨hm.1.trans hsm, hs.2⟩
  obtain ⟨-, h2, h3⟩ := hφ _ hsV
  rw [h.param (hc s₁ hs1)] at h2
  have hbε : b - ε < s₁ := (le_max_right _ _).trans_lt hs.1
  have hP1 := h3 s₁ ⟨hbε, by linarith [hs.2]⟩
  have heq := h.unique hP1 (hc s₁ hs1) h2
  refine ⟨fun s => if s < s₁ then c s else φ (c s₁, s), ε, hε, if_pos hsm, fun s hs' => ?_⟩
  rcases lt_trichotomy s s₁ with h0 | rfl | h0
  · refine h.congr (hc s ⟨hs'.1, h0.trans hs.2⟩) ?_
    filter_upwards [gt_mem_nhds h0] with u hu using if_pos hu
  · refine h.congr hP1 ?_
    filter_upwards [heq] with u hu
    by_cases h0 : u < s
    · simp only [if_pos h0]; exact hu.symm
    · simp only [if_neg h0]
  · refine h.congr (h3 s ⟨by linarith, hs'.2⟩) ?_
    filter_upwards [lt_mem_nhds h0] with u hu using if_neg (not_lt.2 (le_of_lt hu))

/-- A curve of the field over a bounded interval can be continued to the left. -/
theorem extend_left (hT : Continuous T) {c : ℝ → M} {a b m : ℝ} (hm : m ∈ Ioo a b)
    (hc : ∀ s ∈ Ioo a b, P c s) : ∃ c' : ℝ → M, ∃ ε > 0, c' m = c m ∧ ∀ s ∈ Ioo (a - ε) b, P c' s := by
  have hab : a < b := hm.1.trans hm.2
  obtain ⟨x, hx⟩ := h.limit_left hab hc
  have hT' : Tendsto (T ∘ c) (𝓝[>] a) (𝓝 (T x)) := (hT.tendsto x).comp hx
  have hTx : T x = a := tendsto_nhds_unique (hT'.congr' (by
    filter_upwards [Ioo_mem_nhdsGT hab] with s hs using h.param (hc s hs))) nhdsWithin_le_nhds
  obtain ⟨φ, V, hV, ε, hε, -, hφ⟩ := h.box x
  rw [hTx] at hφ
  have hev : ∀ᶠ s in 𝓝[>] a, s ∈ Ioo a (min m (a + ε)) := Ioo_mem_nhdsGT (lt_min hm.1 (by linarith))
  obtain ⟨s₁, hs, hsV⟩ := (hev.and (hx hV)).exists
  have hsm : s₁ < m := hs.2.trans_le (min_le_left _ _)
  have hs1 : s₁ ∈ Ioo a b := ⟨hs.1, hsm.trans hm.2⟩
  obtain ⟨-, h2, h3⟩ := hφ _ hsV
  rw [h.param (hc s₁ hs1)] at h2
  have hbε : s₁ < a + ε := hs.2.trans_le (min_le_right _ _)
  have hP1 := h3 s₁ ⟨by linarith [hs.1], hbε⟩
  have heq := h.unique hP1 (hc s₁ hs1) h2
  refine ⟨fun s => if s₁ < s then c s else φ (c s₁, s), ε, hε, if_pos hsm, fun s hs' => ?_⟩
  rcases lt_trichotomy s s₁ with h0 | rfl | h0
  · refine h.congr (h3 s ⟨hs'.1, by linarith⟩) ?_
    filter_upwards [gt_mem_nhds h0] with u hu using if_neg (not_lt.2 (le_of_lt hu))
  · refine h.congr hP1 ?_
    filter_upwards [heq] with u hu
    by_cases h0 : s < u
    · simp only [if_pos h0]; exact hu.symm
    · simp only [if_neg h0]
  · refine h.congr (hc s ⟨hs.1.trans h0, hs'.2⟩) ?_
    filter_upwards [lt_mem_nhds h0] with u hu using if_pos hu

/-- **Every curve of the field is defined for all times.** -/
theorem exists_global [T2Space M] (hT : Continuous T) (x : M) : ∃ c : ℝ → M, c (T x) = x ∧ ∀ s, P c s := by
  set Q : ℝ → Prop := fun r => ∃ c : ℝ → M, c (T x) = x ∧ ∀ s ∈ Ioo (T x - r) (T x + r), P c s with hQ
  have hmono : ∀ r r', r' ≤ r → Q r → Q r' := fun r r' hr ⟨c, h1, h2⟩ =>
    ⟨c, h1, fun s hs => h2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  obtain ⟨φ, V, hV, ε, hε, -, hφ⟩ := h.box x
  have hQε : Q ε := by
    obtain ⟨-, h2, h3⟩ := hφ x (mem_of_mem_nhds hV)
    exact ⟨_, h2, h3⟩
  have hext : ∀ r > 0, Q r → ∃ r' > r, Q r' := by
    rintro r hr ⟨c, h1, h2⟩
    obtain ⟨c', ε₁, hε₁, h3, h4⟩ := h.extend_right hT (m := T x) ⟨by linarith, by linarith⟩ h2
    obtain ⟨c'', ε₂, hε₂, h5, h6⟩ := h.extend_left hT (m := T x) ⟨by linarith, by linarith⟩ h4
    refine ⟨r + min ε₁ ε₂, by linarith [lt_min hε₁ hε₂], c'', h5.trans (h3.trans h1), fun s hs => h6 s ⟨?_, ?_⟩⟩
    · linarith [hs.1, min_le_right ε₁ ε₂]
    · linarith [hs.2, min_le_left ε₁ ε₂]
  -- on every open interval of radius `R` if on the smaller ones
  have hsup : ∀ R > 0, (∀ r < R, Q r) → Q R := by
    intro R hR hr
    haveI : Nonempty M := ⟨x⟩
    choose! c c1 c2 using hr
    have hin : ∀ s ∈ Ioo (T x - R) (T x + R), (|s - T x| + R) / 2 < R ∧ |s - T x| < (|s - T x| + R) / 2 := by
      intro s hs
      have : |s - T x| < R := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      constructor <;> linarith
    have hrr : ∀ r < R, ∀ r' < R, ∀ u, |u - T x| < r → |u - T x| < r' → c r u = c r' u := by
      intro r hr r' hr' u hu hu'
      have hm := lt_min hu hu'
      have h0 : 0 < min r r' := (abs_nonneg _).trans_lt hm
      refine h.eqOn (I := Ioo (T x - min r r') (T x + min r r')) isPreconnected_Ioo (fun s hs => c2 r hr s ?_)
        (fun s hs => c2 r' hr' s ?_) (s₀ := T x) ⟨by linarith, by linarith⟩ (by rw [c1 r hr, c1 r' hr']) ?_
      · exact ⟨by linarith [hs.1, min_le_left r r'], by linarith [hs.2, min_le_left r r']⟩
      · exact ⟨by linarith [hs.1, min_le_right r r'], by linarith [hs.2, min_le_right r r']⟩
      · obtain ⟨k1, k2⟩ := abs_lt.1 hm; exact ⟨by linarith, by linarith⟩
    refine ⟨fun s => c ((|s - T x| + R) / 2) s, c1 _ (by simp only [sub_self, abs_zero]; linarith), fun s hs => ?_⟩
    obtain ⟨k1, k2⟩ := hin s hs
    have k3 := abs_lt.1 k2
    refine h.congr (c2 _ k1 s ⟨by linarith, by linarith⟩) ?_
    have hev : ∀ᶠ u in 𝓝 s, |u - T x| < (|s - T x| + R) / 2 :=
      (by fun_prop : Continuous fun u : ℝ => |u - T x|).continuousAt.eventually (gt_mem_nhds k2)
    filter_upwards [hev, Ioo_mem_nhds hs.1 hs.2] with u hu hu'
    exact hrr _ (hin u hu').1 _ k1 u (hin u hu').2 hu
  have hall : ∀ r, Q r := by
    by_contra hno
    push Not at hno
    obtain ⟨r₀, hr₀⟩ := hno
    set B : Set ℝ := {r | ¬ Q r} with hB
    have hBb : ∀ r ∈ B, ε ≤ r := fun r hr => by
      by_contra h0; exact hr (hmono ε r (not_le.1 h0).le hQε)
    have hBne : B.Nonempty := ⟨r₀, hr₀⟩
    have hR : ε ≤ sInf B := le_csInf hBne hBb
    have hQR := hsup (sInf B) (by linarith) fun r hr => by
      by_contra h0; exact absurd (csInf_le ⟨ε, hBb⟩ h0) (not_le.2 hr)
    obtain ⟨r', h1, h2⟩ := hext _ (by linarith) hQR
    obtain ⟨r, hr, hrr⟩ := exists_lt_of_csInf_lt hBne h1
    exact hr (hmono r' r hrr.le h2)
  -- glue
  choose c c1 c2 using hall
  have hrr : ∀ r r' u, |u - T x| < r → |u - T x| < r' → c r u = c r' u := by
    intro r r' u hu hu'
    have hm := lt_min hu hu'
    have h0 : 0 < min r r' := (abs_nonneg _).trans_lt hm
    refine h.eqOn (I := Ioo (T x - min r r') (T x + min r r')) isPreconnected_Ioo (fun s hs => c2 r s ?_)
      (fun s hs => c2 r' s ?_) (s₀ := T x) ⟨by linarith, by linarith⟩ (by rw [c1 r, c1 r']) ?_
    · exact ⟨by linarith [hs.1, min_le_left r r'], by linarith [hs.2, min_le_left r r']⟩
    · exact ⟨by linarith [hs.1, min_le_right r r'], by linarith [hs.2, min_le_right r r']⟩
    · obtain ⟨k1, k2⟩ := abs_lt.1 hm; exact ⟨by linarith, by linarith⟩
  refine ⟨fun s => c (|s - T x| + 1) s, c1 _, fun s => ?_⟩
  have k3 := abs_lt.1 (lt_add_one |s - T x|)
  refine h.congr (c2 (|s - T x| + 1) s ⟨by linarith, by linarith⟩) ?_
  have hev : ∀ᶠ u in 𝓝 s, |u - T x| < |s - T x| + 1 :=
    (by fun_prop : Continuous fun u : ℝ => |u - T x|).continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [hev] with u hu
  exact hrr _ _ u (lt_add_one _) hu

/-- **The splitting given by a field of curves**: `x ↦ (the point of its curve in T⁻¹(0), T x)` is a homeomorphism. -/
theorem exists_homeomorph [T2Space M] (hT : Continuous T) :
    ∃ F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ, (∀ x, (F x).2 = T x) ∧ (∀ σ : (T ⁻¹' {0} : Set M), F.symm (σ, 0) = σ) ∧
      ∀ (σ : (T ⁻¹' {0} : Set M)) s, P (fun s => F.symm (σ, s)) s := by
  choose Θ h1 h2 using h.exists_global hT
  have huniq : ∀ (c : ℝ → M) (x : M), (∀ s, P c s) → c (T x) = x → c = Θ x := fun c x hc h0 =>
    funext fun s => h.eqOn isPreconnected_univ (fun s _ => hc s) (fun s _ => h2 x s) (s₀ := T x) trivial
      (h0.trans (h1 x).symm) trivial
  have hTΘ : ∀ x s, T (Θ x s) = s := fun x s => h.param (h2 x s)
  have hflow : ∀ x s, Θ (Θ x s) = Θ x := fun x s => (huniq (Θ x) (Θ x s) (h2 x) (by rw [hTΘ])).symm
  -- continuity
  have hcont : Continuous fun p : M × ℝ => Θ p.1 p.2 := by
    -- in a box
    have key : ∀ x₀ s₁, ∃ ε > 0, ∀ s ∈ Ioo (s₁ - ε) (s₁ + ε), ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, s) →
        ∀ t ∈ Ioo (s₁ - ε) (s₁ + ε), ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, t) := by
      intro x₀ s₁
      obtain ⟨φ, V, hV, ε, hε, hφc, hφ⟩ := h.box (Θ x₀ s₁)
      rw [hTΘ] at hφc hφ
      have hev : ∀ᶠ s in 𝓝 s₁, Θ x₀ s ∈ interior V :=
        (h.continuousAt (h2 x₀ s₁)).eventually (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hV))
      obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff_ball.1 hev
      refine ⟨min ε δ, lt_min hε hδ, fun s hs hcs t ht => ?_⟩
      have hsε : ∀ u ∈ Ioo (s₁ - min ε δ) (s₁ + min ε δ), u ∈ Ioo (s₁ - ε) (s₁ + ε) := fun u hu =>
        ⟨by linarith [hu.1, min_le_left ε δ], by linarith [hu.2, min_le_left ε δ]⟩
      have hsV : Θ x₀ s ∈ interior V := hδV s (by
        rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hs.1, min_le_right ε δ], by linarith [hs.2, min_le_right ε δ]⟩)
      have hcx : ContinuousAt (fun x => Θ x s) x₀ :=
        ContinuousAt.comp (f := fun x : M => (x, s)) (g := fun p : M × ℝ => Θ p.1 p.2) hcs (by fun_prop)
      have hloc : ∀ᶠ p : M × ℝ in 𝓝 (x₀, t), Θ p.1 p.2 = φ (Θ p.1 s, p.2) := by
        have e1 : ∀ᶠ p : M × ℝ in 𝓝 (x₀, t), Θ p.1 s ∈ V :=
          (ContinuousAt.comp (f := fun p : M × ℝ => p.1) (g := fun x => Θ x s) (x := (x₀, t)) hcx
            continuous_fst.continuousAt).eventually (mem_interior_iff_mem_nhds.1 hsV)
        have e2 : ∀ᶠ p : M × ℝ in 𝓝 (x₀, t), p.2 ∈ Ioo (s₁ - ε) (s₁ + ε) :=
          continuous_snd.continuousAt.eventually (Ioo_mem_nhds (hsε t ht).1 (hsε t ht).2)
        filter_upwards [e1, e2] with p hp1 hp2
        obtain ⟨-, k2, k3⟩ := hφ _ hp1
        rw [hTΘ] at k2
        exact (h.eqOn isPreconnected_Ioo (fun u hu => k3 u hu) (fun u _ => h2 p.1 u) (hsε s hs) k2 hp2).symm
      refine ContinuousAt.congr ?_ (hloc.mono fun p hp => hp.symm)
      have hφt : ContinuousAt φ (Θ x₀ s, t) := hφc.continuousAt (prod_mem_nhds (mem_interior_iff_mem_nhds.1 hsV)
        (Ioo_mem_nhds (hsε t ht).1 (hsε t ht).2))
      exact ContinuousAt.comp (f := fun p : M × ℝ => (Θ p.1 s, p.2)) hφt
        ((ContinuousAt.comp (f := fun p : M × ℝ => p.1) (g := fun x => Θ x s) (x := (x₀, t)) hcx
          continuous_fst.continuousAt).prodMk continuous_snd.continuousAt)
    refine continuous_iff_continuousAt.2 fun ⟨x₀, s₀⟩ => ?_
    have hop : IsOpen {s | ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, s)} := isOpen_iff_mem_nhds.2 fun s hs => by
      obtain ⟨ε, hε, hk⟩ := key x₀ s
      exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith))
        fun t ht => hk s ⟨by linarith, by linarith⟩ hs t ht
    have hcl : IsClosed {s | ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, s)} := by
      refine isClosed_iff_nhds.2 fun s hs => ?_
      obtain ⟨ε, hε, hk⟩ := key x₀ s
      obtain ⟨u, hu, hu'⟩ := hs _ (Ioo_mem_nhds (by linarith : s - ε < s) (by linarith : s < s + ε))
      exact hk u hu hu' s ⟨by linarith, by linarith⟩
    have hne : ({s | ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, s)} : Set ℝ).Nonempty := by
      refine ⟨T x₀, ?_⟩
      obtain ⟨φ, V, hV, ε, hε, hφc, hφ⟩ := h.box x₀
      have hI : Ioo (T x₀ - ε) (T x₀ + ε) ∈ 𝓝 (T x₀) := Ioo_mem_nhds (by linarith) (by linarith)
      show ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, T x₀)
      refine ContinuousAt.congr (hφc.continuousAt (prod_mem_nhds hV hI)) ?_
      filter_upwards [prod_mem_nhds hV hI] with p hp
      obtain ⟨k1, k2, k3⟩ := hφ _ hp.1
      exact h.eqOn isPreconnected_Ioo (fun u hu => k3 u hu) (fun u _ => h2 p.1 u) k1 (k2.trans (h1 p.1).symm) hp.2
    have := IsClopen.eq_univ ⟨hcl, hop⟩ hne
    exact (this ▸ mem_univ s₀ : s₀ ∈ {s | ContinuousAt (fun p : M × ℝ => Θ p.1 p.2) (x₀, s)})
  refine ⟨{ toFun := fun x => (⟨Θ x 0, hTΘ x 0⟩, T x), invFun := fun p => Θ p.1 p.2, left_inv := fun x => ?_,
            right_inv := fun p => ?_, continuous_toFun := ?_, continuous_invFun := ?_ }, fun x => rfl, fun σ => ?_,
    fun σ s => h2 (σ : M) s⟩
  · show Θ (Θ x 0) (T x) = x
    rw [hflow, h1]
  · have h0 : Θ (Θ p.1 p.2) 0 = p.1 := by
      rw [hflow]
      have : T p.1 = 0 := p.1.2
      have h3 := h1 (p.1 : M)
      rwa [this] at h3
    exact Prod.ext (Subtype.ext h0) (hTΘ _ _)
  · exact (Continuous.subtype_mk (hcont.comp (by fun_prop : Continuous fun x : M => (x, (0 : ℝ)))) _).prodMk hT
  · exact hcont.comp (by fun_prop : Continuous fun p : (T ⁻¹' {0} : Set M) × ℝ => ((p.1 : M), p.2))
  · show Θ σ 0 = σ
    have : T (σ : M) = 0 := σ.2
    have h3 := h1 (σ : M)
    rwa [this] at h3

end IsCurveField
end Abstract

/-! ## 2. The verticals about a line do not depend on the static chart -/

section Line

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **`e` is a static chart about a line**, over `X`, `a` the foot of the line, whose time is on the line the
coordinate of a line chart. -/
structure IsLineChart (A : SingularKStructure (-1) M) {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    (e : OpenPartialHomeomorph M (ℝ × X)) (a : X) (ν : X → ℝ) (w₀ : 𝔼) : Prop where
  chart : IsStaticChart A e a ν w₀
  sing_iff : ∀ y ∈ e.source, (e y).2 = a ↔ y ∈ A.sing
  time : ∃ R : TimelikeLineChart A, ∀ y ∈ e.source, y ∈ R.V ∧ (y ∈ A.sing → (e y).1 = R.τ y)

/-- `GX.SlicePush.exists_isStaticChart_singular`, with the time on the line. -/
theorem exists_isLineChart (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ (α : ℝ) (_ : Fact (0 < α)) (e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)), x ∈ e.source ∧
      IsLineChart A e SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0 := by
  obtain ⟨L, _, C₀, Δ, ⟨φ, hxφ, hφO, hφ⟩, hp⟩ := hA x hx
  have hp' : Causal.Flat.minkQ (C₀.pt : Causal.Minkowski 2) < 0 := hp
  haveI hα : Fact (0 < C₀.coneAngle) := ⟨C₀.coneAngle_pos_of_timelike hp'⟩
  haveI := C₀.nonempty
  obtain ⟨P⟩ := Δ.nonempty_pushAngle hp'
  obtain ⟨ε₀, hε₀, hgood⟩ := P.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  set ls := P.lineStaticChart h hT with hls
  set W := P.lineWin h hT (φ x) (Real.pi / 4) with hW
  have hφxb : φ x ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hφO
  have hφxW : φ x ∈ W := P.mem_lineWin_self h hT hφxb (by positivity)
  have hWb : (W : Set (Susp (BiSusp L))) ⊆ ls.source := P.lineWin_subset_ball h hT _ _
  set s : Set M := φ.source ∩ φ ⁻¹' W with hsdef
  have hs : IsOpen s := φ.isOpen_inter_preimage W.isOpen
  set e := (φ.trans ls).restrOpen s hs with hedef
  have hes : e.source = s := by
    rw [hedef, OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.trans_source]
    ext y
    exact ⟨fun hy => hy.2, fun hy => ⟨⟨hy.1, hWb hy.2⟩, hy⟩⟩
  have happ : ∀ y, e y = ls (φ y) := fun _ => rfl
  have hsφ : ∀ y ∈ e.source, y ∈ φ.source ∧ φ y ∈ W := fun y hy => by
    rw [hes] at hy; exact hy
  have hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing := fun y hy => by
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    rw [happ, hls, P.lineStaticChart_apply h hT (hWb hyW)]
    rw [P.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨φ y, hWb hyW⟩]
    exact hφ.1 y hyφ
  have hTL : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C₀, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp'⟩
  have hiso : ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
      Causal.ChartIso C (Causal.staticCausality (SphHemiCone C₀.coneAngle)) e := fun C hC =>
    chartIso_restrOpen (E0.chartIso_trans
      (hφ.chartIso (D := (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hTL) hC rfl)
      (P.chartIso_lineStaticChart h hT rfl)) hs
  have hxs : x ∈ e.source := by rw [hes]; exact ⟨hxφ, hφxW⟩
  have hvert : ∀ (p : SphHemiCone C₀.coneAngle) (t₀ t₁ : ℝ), t₀ < t₁ → (∀ τ ∈ Icc t₀ t₁, (τ, p) ∈ e.target) →
      A.IsCurve (KLt (-1)) fun u => e.symm (t₀ + (t₁ - t₀) * u, p) := by
    intro p t₀ t₁ ht hseg
    set V := Causal.chartSource e with hVd
    have hV : (V : Set M) ⊆ e.source := subset_rfl
    have hVφ : (V : Set M) ⊆ φ.source := fun y hy => (hsφ y (hV hy)).1
    set WV := Causal.chartImage φ V with hWV
    have hWVW : WV ≤ W := by
      intro z hz
      obtain ⟨y, -, hyV, rfl, -⟩ := Causal.exists_of_mem_chartImage hz
      exact (hsφ y (hV hyV)).2
    have hsub : (Causal.chartImage e V : Set (ℝ × SphHemiCone C₀.coneAngle)) ⊆
        Causal.chartImage ls WV := by
      rintro _ ⟨y, ⟨-, hyV⟩, rfl⟩
      exact ⟨φ y, ⟨hWb (hsφ y (hV hyV)).2, ⟨y, ⟨hVφ hyV, hyV⟩, rfl⟩⟩, rfl⟩
    have hg : Causal.StaticCurve 0 (Causal.chartImage e V : Set _) (fun _ => p) t₀ t₁ :=
      ⟨fun τ _ τ' _ => by simp, fun τ hτ => ⟨e.symm (τ, p), ⟨e.map_target (hseg τ hτ),
        e.map_target (hseg τ hτ)⟩, e.right_inv (hseg τ hτ)⟩⟩
    have hg' : Causal.StaticCurve 0 (Causal.chartImage ls WV : Set _) (fun _ => p) t₀ t₁ :=
      ⟨hg.lip, fun τ hτ => hsub (hg.mem τ hτ)⟩
    obtain ⟨-, hlt⟩ := P.isCurve_lineStaticGraph h hT hcos (le_refl (Real.pi / 4)) hWVW zero_le_one ht hg'
    have hmem : ∀ u ∈ Icc (0 : ℝ) 1, P.lineStaticGraph h hT t₀ t₁ (fun _ => p) u ∈ φ '' V := by
      intro u hu
      have hτ : t₀ + (t₁ - t₀) * u ∈ Icc t₀ t₁ := ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩
      obtain ⟨y, ⟨hys, hyV⟩, hye⟩ := hg.mem _ hτ
      refine ⟨y, hyV, ?_⟩
      show φ y = ls.symm _
      rw [← hye, happ, ls.left_inv (hWb (hsφ y hys).2)]
    exact (hφ.isCurve_symm_comp (isKInvariant_klt (-1)) hVφ
      ((Δ.isCurve_kSuspStructure_iff (isKInvariant_klt (-1))).2 (hlt one_pos)) hmem).1
  have hrad : ∀ p : SphHemiCone C₀.coneAngle, SphHemiCone.rad p < Real.pi / 2 := SphHemiCone.rad_lt
  refine ⟨C₀.coneAngle, hα, e, hxs, ⟨hiso, ?_, fun y hy => (hsing y hy).2,
    fun y hy y' hy' he hs => (hsing y' hy').1 (he ▸ (hsing y hy).2 hs), hvert, ?_, fun p =>
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two (SphHemiCone.rad_nonneg p) (hrad p).le, ?_, ?_⟩,
    hsing, ⟨L, C₀, Δ, φ, hφ, hp'⟩, fun y hy => ⟨(hsφ y hy).1, fun hys => ?_⟩⟩
  · intro y hy hys
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    have hyb : φ y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := hWb hyW
    have hys' : φ y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun h' => hys ((hφ.1 y hyφ).1 h')
    obtain ⟨φ₀, δ, hδα, hδ2, hyΓ⟩ := P.exists_mem_regChart_source h hT hyb hys'
    refine ⟨φ.trans (P.regChart h hT φ₀ δ hδα hδ2), SphHemiCone.sector C₀.coneAngle φ₀ δ,
      fun p => sphHemiConeTwoPiIso (SphHemiCone.sectorMap C₀.coneAngle (2 * Real.pi) φ₀ p),
      ⟨hφ.trans (P.isIso_regChart h hT φ₀ δ hδα hδ2), SphHemiCone.isOpen_sector _ _,
        fun p hp q hq => ?_, fun p _ => ?_, fun z hz hzU => ?_⟩,
      ((P.mem_regChart_source h hT φ₀ δ hδα hδ2).1 hyΓ).2⟩
    · rw [sphHemiConeTwoPiIso.dist_eq]
      exact SphHemiCone.dist_sectorMap hδα hδ2 hp hq
    · rw [sub_zero]
      exact SphHemiConePoint.norm_gnomonic _
    · obtain ⟨hzφ, hzW⟩ := hsφ z hz
      refine ⟨⟨hzφ, (P.mem_regChart_source h hT φ₀ δ hδα hδ2).2 ⟨hWb hzW, hzU⟩⟩, ?_⟩
      have := P.adsStaticHomeo_regChart h hT (φ₀ := φ₀) hδα hδ2 (φ z)
      have h2 := congrArg adsStaticHomeo.symm this
      rw [Homeomorph.symm_apply_apply] at h2
      exact h2
  · refine continuous_iff_continuousAt.2 fun p => ?_
    have hc : Real.cos (SphHemiCone.rad p) ≠ 0 := (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [Real.pi_pos, SphHemiCone.rad_nonneg p], hrad p⟩).ne'
    exact ContinuousAt.comp (f := SphHemiCone.rad) (Real.continuousAt_tan.2 hc)
      SphHemiCone.continuous_rad.continuousAt
  · show Real.tan (SphHemiCone.rad SphHemiCone.apex) = 0
    rw [SphHemiCone.rad_eq_zero.2 rfl, Real.tan_zero]
  · refine fun ε hε => ⟨ε, hε, fun p hp => ?_⟩
    rw [dist_comm]
    exact (Real.le_tan (SphHemiCone.rad_nonneg p) (hrad p)).trans_lt hp
  · -- the time on the line
    obtain ⟨hyφ, hyW⟩ := hsφ y hy
    have h1 : φ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := (hφ.1 y hyφ).2 hys
    rw [Δ.kSuspStructure_sing_eq (-1)] at h1
    obtain ⟨u, hu⟩ := h1
    have hub : singLine L u ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := hu ▸ hWb hyW
    show (ls (φ y)).1 = C₀.lineCoord (φ y)
    rw [← hu, C₀.lineCoord_singLine, hls, P.lineStaticChart_apply h hT hub,
      P.lineStaticHomeo_singLine h hT (hcos u hub) hub]

/-- One half of the comparison of two charts about a line. -/
theorem line_time_aux {X X' : Type} [MetricSpace X] [Causal.GeodesicSpace X] [MetricSpace X']
    [Causal.GeodesicSpace X'] {e : OpenPartialHomeomorph M (ℝ × X)} {e' : OpenPartialHomeomorph M (ℝ × X')}
    {a : X} {a' : X'} {ν : X → ℝ} {ν' : X' → ℝ} {w₀ w₀' : 𝔼} (h : IsLineChart A e a ν w₀)
    (h' : IsLineChart A e' a' ν' w₀') (hC : C.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing)
    (hxe : x ∈ e.source) {k : ℝ} {O : Opens M} (hxO : x ∈ O)
    (hO' : (O : Set M) ⊆ e'.source) (hk : ∀ y ∈ O, y ∈ A.sing → (e' y).1 = (e y).1 + k) :
    ∀ᶠ z in 𝓝 x, dist (e' z).2 a' + |(e' z).1 - (e z).1 - k| ≤ dist (e z).2 a := by
  have hxa : (e x).2 = a := (h.sing_iff x hxe).2 hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm O.isOpen) (e x)
    ⟨e.map_source hxe, by show e.symm (e x) ∈ O; rwa [e.left_inv hxe]⟩
  have hev : ∀ᶠ z in 𝓝 x, z ∈ e.source ∧ e z ∈ ball (e x) (r / 4) :=
    Filter.Eventually.and (e.open_source.mem_nhds hxe)
      ((e.continuousAt hxe).eventually (ball_mem_nhds _ (by linarith)))
  filter_upwards [hev] with z ⟨hze, hzb⟩
  obtain ⟨k1, k2⟩ := mem_ball_prod.1 hzb
  rw [hxa] at k2
  set d := dist (e z).2 a with hd
  have hd0 : 0 ≤ d := dist_nonneg
  have hball : ∀ s, |s| ≤ r / 4 → ball ((e z).1 + s, (e z).2) (r / 4) ⊆ ball (e x) r := fun s hs w hw => by
    obtain ⟨m1, m2⟩ := mem_ball_prod.1 hw
    refine mem_ball_prod.2 ⟨?_, ?_⟩
    · have := abs_lt.1 k1; have := abs_lt.1 m1; have := abs_le.1 hs
      simp only at *
      rw [abs_lt]; constructor <;> linarith
    · rw [hxa]; simp only at m2
      linarith [dist_triangle w.2 (e z).2 a]
  have hax : ∀ s, |s| ≤ d → ((e z).1 + s, a) ∈ ball (e x) r := fun s hs => mem_ball_prod.2 ⟨by
    have := abs_lt.1 k1; have := abs_le.1 hs
    simp only
    rw [abs_lt]; constructor <;> linarith, by rw [hxa, dist_self]; exact hr⟩
  have hball' : ∀ s, |s| ≤ d → ball ((e z).1 + s, a) (r / 4) ⊆ ball (e x) r := fun s hs w hw => by
    obtain ⟨m1, m2⟩ := mem_ball_prod.1 hw
    refine mem_ball_prod.2 ⟨?_, ?_⟩
    · have := abs_lt.1 k1; have := abs_lt.1 m1; have := abs_le.1 hs
      simp only at *
      rw [abs_lt]; constructor <;> linarith
    · rw [hxa]; simp only at m2; linarith
  have hez : e.symm ((e z).1, (e z).2) = z := e.left_inv hze
  -- the points of the line
  have hq : ∀ s, |s| ≤ d → e.symm ((e z).1 + s, a) ∈ O ∧ (e' (e.symm ((e z).1 + s, a))).2 = a' ∧
      (e' (e.symm ((e z).1 + s, a))).1 = (e z).1 + s + k := fun s hs => by
    obtain ⟨m1, m2⟩ := hb (hax s hs)
    have m3 : e.symm ((e z).1 + s, a) ∈ A.sing := (h.sing_iff _ (e.map_target m1)).1 (by rw [e.right_inv m1])
    exact ⟨m2, (h'.sing_iff _ (hO' m2)).2 m3, by rw [hk _ m2 m3, e.right_inv m1]⟩
  have hO's : O ≤ Causal.chartSource e' := hO'
  have h1 : C.le O z (e.symm ((e z).1 + d, a)) := by
    have := (rel_of_ball (h.chart.iso C hC) (N := O) (p := ((e z).1, (e z).2)) (q := ((e z).1 + d, a)) (δ := r / 4)
      (fun w hw => (hb (hball 0 (by rw [abs_zero]; linarith) (by rwa [add_zero]))).1)
      (fun w hw => (hb (hball 0 (by rw [abs_zero]; linarith) (by rwa [add_zero]))).2)
      (by simp only [add_sub_cancel_left]; exact k2)).1 (by simp only [add_sub_cancel_left]; exact le_rfl)
    rwa [hez] at this
  have h2 : C.le O (e.symm ((e z).1 + -d, a)) z := by
    have := (rel_of_ball (h.chart.iso C hC) (N := O) (p := ((e z).1 + -d, a)) (q := ((e z).1, (e z).2)) (δ := r / 4)
      (fun w hw => (hb (hball' (-d) (by rw [abs_neg, abs_of_nonneg hd0]) hw)).1)
      (fun w hw => (hb (hball' (-d) (by rw [abs_neg, abs_of_nonneg hd0]) hw)).2)
      (by simp only; linarith)).1 (by simp only; rw [dist_comm, ← hd]; linarith)
    rwa [hez] at this
  obtain ⟨p1, p2, p3⟩ := hq d (abs_of_nonneg hd0).le
  obtain ⟨n1, n2, n3⟩ := hq (-d) (by rw [abs_neg, abs_of_nonneg hd0])
  have g1 := ((h'.chart.iso C hC O hO's _ (C.le_mem_left h1) _ (C.le_mem_right h1)).1.1 h1).dist_le
  have g2 := ((h'.chart.iso C hC O hO's _ (C.le_mem_left h2) _ (C.le_mem_right h2)).1.1 h2).dist_le
  rw [p2, p3] at g1
  rw [n2, n3, dist_comm] at g2
  have : |(e' z).1 - (e z).1 - k| ≤ d - dist (e' z).2 a' := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

/-- **Two charts about a line have the same time**, up to a constant, near a common point of the line. -/
theorem line_time {X X' : Type} [MetricSpace X] [Causal.GeodesicSpace X] [MetricSpace X']
    [Causal.GeodesicSpace X'] {e : OpenPartialHomeomorph M (ℝ × X)} {e' : OpenPartialHomeomorph M (ℝ × X')}
    {a : X} {a' : X'} {ν : X → ℝ} {ν' : X' → ℝ} {w₀ w₀' : 𝔼} (h : IsLineChart A e a ν w₀)
    (h' : IsLineChart A e' a' ν' w₀') (hC : C.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing)
    (hxe : x ∈ e.source) (hxe' : x ∈ e'.source) : ∃ k : ℝ, ∀ᶠ z in 𝓝 x, (e' z).1 = (e z).1 + k := by
  obtain ⟨R, hR⟩ := h.time
  obtain ⟨R', hR'⟩ := h'.time
  obtain ⟨k, hk⟩ := R.exists_τ_add R' x ⟨⟨hx, (hR x hxe).1⟩, (hR' x hxe').1⟩
  have hse : ∀ᶠ z in 𝓝 x, z ∈ e.source := e.open_source.mem_nhds hxe
  have hse' : ∀ᶠ z in 𝓝 x, z ∈ e'.source := e'.open_source.mem_nhds hxe'
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (hk.and (hse.and hse'))
  have hkO : ∀ y ∈ O, y ∈ A.sing → (e' y).1 = (e y).1 + k := fun y hy hys => by
    rw [(hR' y (hO y hy).2.2).2 hys, (hR y (hO y hy).2.1).2 hys, (hO y hy).1 hys]
  have h1 := line_time_aux h h' hC hx hxe (O := ⟨O, hOo⟩) hxO (fun y hy => (hO y hy).2.2) hkO
  have h2 := line_time_aux h' h hC hx hxe' (O := ⟨O, hOo⟩) (k := -k) hxO (fun y hy => (hO y hy).2.1)
    fun y hy hys => by rw [hkO y hy hys]; ring
  refine ⟨k, ?_⟩
  filter_upwards [h1, h2] with z k1 k2
  have k3 := abs_nonneg ((e z).1 - (e' z).1 - -k)
  have : |(e' z).1 - (e z).1 - k| ≤ 0 := by linarith
  linarith [abs_nonpos_iff.1 this]

end Line

/-! ## 3. Velocities in the charts, and the vertical velocity of a static chart -/

section Velocity

/-! ### The cones -/

/-- The Riemannian square `|w|² − ⟨y, w⟩²/(1 + |y|²)` of the gnomonic plane at `y`. -/
def spQ (y w : 𝔼) : ℝ := ‖w‖ ^ 2 - inner ℝ y w ^ 2 / adsRad y ^ 2

/-- **The future time-like vectors `v = (θ̇, ẏ)`** at a point of gnomonic coordinate `y`. -/
def IsFutureTimelike (y : 𝔼) (v : ℝ × 𝔼) : Prop := 0 < v.1 ∧ spQ y v.2 < adsRad y ^ 2 * v.1 ^ 2

theorem isFutureCausal_iff_spQ {y : 𝔼} {v : ℝ × 𝔼} :
    IsFutureCausal y v ↔ 0 ≤ v.1 ∧ spQ y v.2 ≤ adsRad y ^ 2 * v.1 ^ 2 := by
  rw [IsFutureCausal, spQ, sub_le_iff_le_add]

theorem IsFutureTimelike.causal {y : 𝔼} {v : ℝ × 𝔼} (h : IsFutureTimelike y v) : IsFutureCausal y v :=
  isFutureCausal_iff_spQ.2 ⟨h.1.le, h.2.le⟩

theorem IsFutureTimelike.ne_zero {y : 𝔼} {v : ℝ × 𝔼} (h : IsFutureTimelike y v) : v ≠ 0 := fun h0 => by
  have := h.1; rw [h0] at this; exact lt_irrefl _ this

theorem spQ_smul (y w : 𝔼) (c : ℝ) : spQ y (c • w) = c ^ 2 * spQ y w := by
  rw [spQ, spQ, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]; ring

theorem spQ_neg (y w : 𝔼) : spQ y (-w) = spQ y w := by
  rw [← neg_one_smul ℝ w, spQ_smul]; norm_num

theorem spQ_nonneg (y w : 𝔼) : 0 ≤ spQ y w ∧ (spQ y w = 0 → w = 0) := by
  have h1 := adsRad_sq y
  have h2 := inner_sq_le y w
  have h3 : 0 < adsRad y ^ 2 := pow_pos (adsRad_pos y) 2
  have h4 : ‖w‖ ^ 2 ≤ adsRad y ^ 2 * spQ y w := by
    rw [spQ, mul_sub, mul_div_cancel₀ _ h3.ne', h1]; nlinarith
  refine ⟨nonneg_of_mul_nonneg_right ((sq_nonneg _).trans h4) h3, fun h0 => ?_⟩
  rw [h0, mul_zero] at h4
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg _)))

theorem spQ_sub (y a b : 𝔼) : spQ y (a - b) + spQ y (a + b) = 2 * spQ y a + 2 * spQ y b := by
  have := parallelogram_law_with_norm ℝ a b
  simp only [spQ, inner_sub_right, inner_add_right]
  have h1 : (inner ℝ y a - inner ℝ y b) ^ 2 / adsRad y ^ 2 + (inner ℝ y a + inner ℝ y b) ^ 2 / adsRad y ^ 2 =
      2 * (inner ℝ y a ^ 2 / adsRad y ^ 2) + 2 * (inner ℝ y b ^ 2 / adsRad y ^ 2) := by ring
  linarith

theorem isFutureTimelike_vertical (y : 𝔼) : IsFutureTimelike y (1, 0) := by
  refine ⟨one_pos, ?_⟩
  have := pow_pos (adsRad_pos y) 2
  simpa [spQ] using this

/-- Sums with positive coefficients. -/
theorem IsFutureTimelike.add {y : 𝔼} {v v' : ℝ × 𝔼} (h : IsFutureTimelike y v) (h' : IsFutureTimelike y v') :
    IsFutureTimelike y (v + v') := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h1', h2'⟩ := h'
  refine ⟨add_pos h1 h1', ?_⟩
  have h3 := pow_pos (adsRad_pos y) 2
  -- the two scaled vectors
  set a := v'.1 • v.2 with ha
  set b := v.1 • v'.2 with hb
  have h4 := (spQ_nonneg y (a - b)).1
  have h5 := spQ_sub y a b
  have e1 : spQ y (v.2 + v'.2) = spQ y v.2 + spQ y v'.2 + (spQ y (a + b) - spQ y (a - b)) / (2 * (v.1 * v'.1)) := by
    simp only [ha, hb, spQ, ← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, real_inner_comm v.2 v'.2]
    simp
    field_simp
    ring
  have e2 : spQ y a < v'.1 ^ 2 * (adsRad y ^ 2 * v.1 ^ 2) := by
    rw [ha, spQ_smul]; exact mul_lt_mul_of_pos_left h2 (by positivity)
  have e3 : spQ y b < v.1 ^ 2 * (adsRad y ^ 2 * v'.1 ^ 2) := by
    rw [hb, spQ_smul]; exact mul_lt_mul_of_pos_left h2' (by positivity)
  have e4 : (spQ y (a + b) - spQ y (a - b)) / (2 * (v.1 * v'.1)) ≤ 2 * (adsRad y ^ 2 * (v.1 * v'.1)) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  show spQ y (v.2 + v'.2) < adsRad y ^ 2 * (v.1 + v'.1) ^ 2
  rw [e1]
  nlinarith

theorem IsFutureTimelike.smul {y : 𝔼} {v : ℝ × 𝔼} (h : IsFutureTimelike y v) {c : ℝ} (hc : 0 < c) :
    IsFutureTimelike y (c • v) := by
  refine ⟨mul_pos hc h.1, ?_⟩
  show spQ y (c • v.2) < adsRad y ^ 2 * (c * v.1) ^ 2
  rw [spQ_smul]
  have := mul_lt_mul_of_pos_left h.2 (pow_pos hc 2)
  linarith

theorem continuous_spQ : Continuous fun p : 𝔼 × 𝔼 => spQ p.1 p.2 := by
  have h1 : ∀ p : 𝔼 × 𝔼, adsRad p.1 ^ 2 ≠ 0 := fun p => (pow_pos (adsRad_pos p.1) 2).ne'
  have h2 : Continuous (adsRad (d := 2)) := continuous_adsRad
  unfold spQ
  exact (continuous_snd.norm.pow 2).sub (((continuous_fst.inner continuous_snd).pow 2).div
    ((h2.comp continuous_fst).pow 2) h1)

/-- The time-like vectors are an open set. -/
theorem isOpen_isFutureTimelike : IsOpen {p : 𝔼 × (ℝ × 𝔼) | IsFutureTimelike p.1 p.2} := by
  have h2 : Continuous (adsRad (d := 2)) := continuous_adsRad
  exact (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)).inter
    (isOpen_lt (continuous_spQ.comp (by fun_prop : Continuous fun p : 𝔼 × (ℝ × 𝔼) => (p.1, p.2.2)))
      (((h2.comp continuous_fst).pow 2).mul ((continuous_fst.comp continuous_snd).pow 2)))

/-- **A linear map onto, which preserves the future causal vectors, preserves the time-like ones.** -/
theorem IsFutureTimelike.map {y y' : 𝔼} {D : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼} (hD : ∀ v, IsFutureCausal y v → IsFutureCausal y' (D v))
    (hsurj : ∃ u, D u = (1, 0)) {v : ℝ × 𝔼} (h : IsFutureTimelike y v) : IsFutureTimelike y' (D v) := by
  obtain ⟨u, hu⟩ := hsurj
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, IsFutureTimelike y (v - δ • u) := by
    have hc : Continuous fun δ : ℝ => ((y, v - δ • u) : 𝔼 × (ℝ × 𝔼)) := by fun_prop
    exact (hc.continuousAt.eventually (isOpen_isFutureTimelike.mem_nhds (by simpa using h))).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨δ, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  have hδ : 0 < δ := h3
  have h4 := isFutureCausal_iff_spQ.1 (hD _ h2.causal)
  rw [map_sub, map_smul, hu] at h4
  simp only [Prod.fst_sub, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero, Prod.snd_sub, sub_zero] at h4
  have h5 := pow_pos (adsRad_pos y') 2
  refine ⟨by linarith [h4.1], h4.2.trans_lt (mul_lt_mul_of_pos_left ?_ h5)⟩
  nlinarith [h4.1]

/-- **A linear bijection which preserves the cones and the time preserves the vertical vector.** -/
theorem map_vertical {y y' : 𝔼} {D E : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼} (hD : ∀ v, IsFutureCausal y v → IsFutureCausal y' (D v))
    (hE : ∀ v, IsFutureCausal y' v → IsFutureCausal y (E v)) (hDE : ∀ v, D (E v) = v)
    (hD1 : ∀ v, (D v).1 = v.1) : D (1, 0) = (1, 0) := by
  set w := (D (1, 0)).2 with hw
  have hD0 : D (1, 0) = (1, w) := Prod.ext (hD1 _) rfl
  by_contra hne
  have hw0 : w ≠ 0 := fun h => hne (by rw [hD0, h])
  have hq : 0 < spQ y' w := (spQ_nonneg y' w).1.lt_of_ne fun h => hw0 ((spQ_nonneg y' w).2 h.symm)
  have hr := adsRad_pos y'
  set l := adsRad y' / Real.sqrt (spQ y' w) with hl
  have hl0 : 0 < l := div_pos hr (Real.sqrt_pos.2 hq)
  have hlq : l ^ 2 * spQ y' w = adsRad y' ^ 2 := by
    rw [hl, div_pow, Real.sq_sqrt hq.le, div_mul_cancel₀ _ hq.ne']
  have h1 : IsFutureCausal y' (1, -(l • w)) := isFutureCausal_iff_spQ.2 ⟨zero_le_one, by
    show spQ y' (-(l • w)) ≤ _
    rw [spQ_neg, spQ_smul, hlq]; simp⟩
  set u := (E (1, -(l • w))).2 with hu
  have hE1 : E (1, -(l • w)) = (1, u) := Prod.ext (by rw [← hD1, hDE]) rfl
  have h2 := isFutureCausal_iff_spQ.1 (hE _ h1)
  rw [hE1] at h2
  have h3 : IsFutureCausal y (1, -u) := isFutureCausal_iff_spQ.2 ⟨h2.1, by
    show spQ y (-u) ≤ _
    rw [spQ_neg]; exact h2.2⟩
  have h4 : D (1, -u) = (1, (2 + l) • w) := by
    have e1 : ((1, -u) : ℝ × 𝔼) = (2 : ℝ) • (1, 0) - (1, u) := by
      refine Prod.ext ?_ ?_ <;> simp; norm_num
    rw [e1, map_sub, map_smul, hD0, ← hE1, hDE]
    refine Prod.ext ?_ ?_
    · simp; norm_num
    · simp [add_smul, two_smul]
  have h5 := (isFutureCausal_iff_spQ.1 (hD _ h3)).2
  rw [h4] at h5
  simp only [spQ_smul, one_pow, mul_one] at h5
  nlinarith [mul_pos hl0 hq]

/-! ### Changes of charts -/

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- The coordinates of a point in a chart to `ũAdS₃`. -/
def toC (Γ : OpenPartialHomeomorph M (AdSCover 2)) (z : M) : ℝ × 𝔼 := coords (Γ z)

/-- The point of given coordinates. -/
def fromC (Γ : OpenPartialHomeomorph M (AdSCover 2)) (p : ℝ × 𝔼) : M := Γ.symm (mk p.1 p.2)

theorem continuous_coords : Continuous coords := continuous_angle.prodMk continuous_space

theorem fromC_toC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {z : M} (hz : z ∈ Γ.source) : fromC Γ (toC Γ z) = z :=
  Γ.left_inv hz

theorem toC_fromC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {p : ℝ × 𝔼} (hp : mk p.1 p.2 ∈ Γ.target) :
    toC Γ (fromC Γ p) = p := by
  rw [toC, fromC, Γ.right_inv hp]; rfl

theorem continuousAt_toC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {z : M} (hz : z ∈ Γ.source) :
    ContinuousAt (toC Γ) z := continuous_coords.continuousAt.comp (Γ.continuousAt hz)

theorem continuousAt_fromC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {p : ℝ × 𝔼} (hp : mk p.1 p.2 ∈ Γ.target) :
    ContinuousAt (fromC Γ) p :=
  ContinuousAt.comp (f := fun p : ℝ × 𝔼 => (mk p.1 p.2 : AdSCover 2)) (Γ.continuousAt_symm hp)
    continuous_mk.continuousAt

theorem mem_target_toC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {z : M} (hz : z ∈ Γ.source) :
    (mk (toC Γ z).1 (toC Γ z).2 : AdSCover 2) ∈ Γ.target := Γ.map_source hz

theorem isOpen_target_coords (Γ : OpenPartialHomeomorph M (AdSCover 2)) :
    IsOpen {p : ℝ × 𝔼 | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} := Γ.open_target.preimage continuous_mk

/-- The change of coordinates from `Γ` to `Γ'`. -/
def trans (Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)) (p : ℝ × 𝔼) : ℝ × 𝔼 := toC Γ' (fromC Γ p)

theorem trans_toC {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} {z : M} (hz : z ∈ Γ.source) :
    trans Γ Γ' (toC Γ z) = toC Γ' z := by rw [trans, fromC_toC hz]

/-- **A change of coordinates is `C^∞` and preserves the future causal vectors.** -/
theorem trans_spec {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') {z : M} (hz : z ∈ Γ.source) (hz' : z ∈ Γ'.source) :
    ContDiffAt ℝ ∞ (trans Γ Γ') (toC Γ z) ∧ ∀ v, IsFutureCausal (Γ z).space v →
      IsFutureCausal (Γ' z).space (fderiv ℝ (trans Γ Γ') (toC Γ z) v) := by
  obtain ⟨Φ, h1, h2, h3, h4⟩ := exists_transition hΓ' hΓ hz' hz
  have key : trans Γ Γ' =ᶠ[𝓝 (toC Γ z)] Φ := by
    have e0 : ∀ᶠ p in 𝓝 (toC Γ z), (mk (Φ p).1 (Φ p).2 : AdSCover 2) ∈ Γ'.target := by
      refine h1.continuousAt.eventually ((isOpen_target_coords Γ').mem_nhds ?_)
      rw [h2]; exact mem_target_toC hz'
    have e1 := h3 fun w => (toC Γ' w).1
    have e2 := h3 fun w => (toC Γ' w).2 0
    have e3 := h3 fun w => (toC Γ' w).2 1
    filter_upwards [e0, e1, e2, e3] with p k0 k1 k2 k3
    have k : toC Γ' (Γ'.symm (mk (Φ p).1 (Φ p).2)) = Φ p := toC_fromC k0
    simp only [readIn, Function.comp_apply, k] at k1 k2 k3
    refine Prod.ext k1 ?_
    ext i
    fin_cases i
    · exact k2
    · exact k3
  refine ⟨h1.congr_of_eventuallyEq key, fun v hv => ?_⟩
  rw [key.fderiv_eq]; exact (h4 v hv).1

theorem trans_comp {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') {z : M} (hz : z ∈ Γ.source) (hz' : z ∈ Γ'.source) (v : ℝ × 𝔼) :
    fderiv ℝ (trans Γ Γ') (toC Γ z) (fderiv ℝ (trans Γ' Γ) (toC Γ' z) v) = v := by
  have h1 := (trans_spec hΓ hΓ' hz hz').1.differentiableAt infty_ne
  have h2 := (trans_spec hΓ' hΓ hz' hz).1.differentiableAt infty_ne
  have h3 : trans Γ Γ' ∘ trans Γ' Γ =ᶠ[𝓝 (toC Γ' z)] id := by
    have e1 : ∀ᶠ p in 𝓝 (toC Γ' z), fromC Γ' p ∈ Γ.source := by
      have := continuousAt_fromC (mem_target_toC hz')
      rw [ContinuousAt, fromC_toC hz'] at this
      exact this.eventually (Γ.open_source.mem_nhds hz)
    filter_upwards [e1, (isOpen_target_coords Γ').mem_nhds (mem_target_toC hz')] with p k1 k2
    show toC Γ' (fromC Γ (toC Γ (fromC Γ' p))) = p
    rw [fromC_toC k1, toC_fromC k2]
  rw [← trans_toC (Γ' := Γ) hz'] at h1 ⊢
  have h4 := (h1.hasFDerivAt.comp _ h2.hasFDerivAt).unique ((hasFDerivAt_id _).congr_of_eventuallyEq h3)
  exact congrArg (fun L : ℝ × 𝔼 →L[ℝ] ℝ × 𝔼 => L v) h4

theorem trans_timelike {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') {z : M} (hz : z ∈ Γ.source) (hz' : z ∈ Γ'.source) {v : ℝ × 𝔼}
    (hv : IsFutureTimelike (Γ z).space v) :
    IsFutureTimelike (Γ' z).space (fderiv ℝ (trans Γ Γ') (toC Γ z) v) :=
  hv.map (trans_spec hΓ hΓ' hz hz').2 ⟨_, trans_comp hΓ hΓ' hz hz' _⟩

/-- **The velocity of a curve in another chart.** -/
theorem hasDerivAt_trans {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') {c : ℝ → M} {s : ℝ} (hc : ContinuousAt c s) (hz : c s ∈ Γ.source)
    (hz' : c s ∈ Γ'.source) {v : ℝ × 𝔼} (h : HasDerivAt (fun u => toC Γ (c u)) v s) :
    HasDerivAt (fun u => toC Γ' (c u)) (fderiv ℝ (trans Γ Γ') (toC Γ (c s)) v) s := by
  have h1 := ((trans_spec hΓ hΓ' hz hz').1.differentiableAt infty_ne).hasFDerivAt.comp_hasDerivAt s h
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hc.eventually (Γ.open_source.mem_nhds hz)] with u hu
  exact (trans_toC hu).symm

/-! ### The vertical velocity of a static chart -/

variable {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}

/-- The vertical of `e` through `z`. -/
def vert (e : OpenPartialHomeomorph M (ℝ × X)) (z : M) (s : ℝ) : M := e.symm ((e z).1 + s, (e z).2)

/-- **The vertical velocity of `e`** at `z`, in the chart `Γ`. -/
def vel (e : OpenPartialHomeomorph M (ℝ × X)) (Γ : OpenPartialHomeomorph M (AdSCover 2)) (z : M) : ℝ × 𝔼 :=
  deriv (fun s => toC Γ (vert e z s)) 0

theorem vert_zero {z : M} (hz : z ∈ e.source) : vert e z 0 = z := by
  rw [vert, add_zero]; exact e.left_inv hz

theorem continuousAt_vert {z : M} (hz : z ∈ e.source) : ContinuousAt (vert e z) 0 := by
  have h1 : ContinuousAt e.symm ((e z).1 + 0, (e z).2) := by
    rw [add_zero]; exact e.continuousAt_symm (e.map_source hz)
  exact ContinuousAt.comp (f := fun s : ℝ => ((e z).1 + s, (e z).2)) h1 (by fun_prop)

/-- In a sector chart it is `∂_θ`. -/
theorem hasDerivAt_vert_sector {Γ₀ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}
    (h : IsSector A e ν w₀ Γ₀ U i) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U) :
    HasDerivAt (fun s => toC Γ₀ (vert e z s)) (1, 0) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => ((e z).1 + s, (i (e z).2).coord)) ((1, 0) : ℝ × 𝔼) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add _).prodMk (hasDerivAt_const _ _)
  refine h1.congr_of_eventuallyEq ?_
  have h2 : ∀ᶠ s : ℝ in 𝓝 0, ((e z).1 + s, (e z).2) ∈ e.target :=
    (by fun_prop : Continuous fun s : ℝ => ((e z).1 + s, (e z).2)).continuousAt.eventually
      (e.open_target.mem_nhds (by simpa using e.map_source hz))
  filter_upwards [h2] with s hs
  have h3 : e (vert e z s) = ((e z).1 + s, (e z).2) := e.right_inv hs
  have h4 := (h.chart _ (e.map_target hs) (by show (e (vert e z s)).2 ∈ U; rw [h3]; exact hzU)).2
  show coords (Γ₀ (vert e z s)) = _
  rw [show Γ₀ (vert e z s) = _ from h4, show e (e.symm ((e z).1 + s, (e z).2)) = _ from h3]; rfl

/-- **The vertical velocity**, from the sector chart. -/
theorem hasDerivAt_vert {Γ₀ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}
    (h : IsSector A e ν w₀ Γ₀ U i) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U)
    {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) (hzΓ : z ∈ Γ.source) :
    HasDerivAt (fun s => toC Γ (vert e z s)) (vel e Γ z) 0 ∧
      vel e Γ z = fderiv ℝ (trans Γ₀ Γ) (toC Γ₀ z) (1, 0) := by
  have h1 := hasDerivAt_trans h.isIso hΓ (continuousAt_vert hz) (by rw [vert_zero hz]; exact (h.chart z hz hzU).1)
    (by rw [vert_zero hz]; exact hzΓ) (hasDerivAt_vert_sector h hz hzU)
  rw [vert_zero hz] at h1
  exact ⟨h1.differentiableAt.hasDerivAt, h1.deriv⟩

/-- It is time-like, and changes as it should. -/
theorem vel_spec {Γ₀ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}
    (h : IsSector A e ν w₀ Γ₀ U i) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U)
    {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) (hzΓ : z ∈ Γ.source) :
    IsFutureTimelike (Γ z).space (vel e Γ z) ∧
      ∀ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ' → z ∈ Γ'.source →
        vel e Γ' z = fderiv ℝ (trans Γ Γ') (toC Γ z) (vel e Γ z) := by
  obtain ⟨h1, h2⟩ := hasDerivAt_vert h hz hzU hΓ hzΓ
  refine ⟨?_, fun Γ' hΓ' hz' => ?_⟩
  · rw [h2]
    exact trans_timelike h.isIso hΓ (h.chart z hz hzU).1 hzΓ (isFutureTimelike_vertical _)
  · have h3 := hasDerivAt_trans hΓ hΓ' (continuousAt_vert hz) (by rw [vert_zero hz]; exact hzΓ)
      (by rw [vert_zero hz]; exact hz') h1
    rw [vert_zero hz] at h3
    exact h3.deriv

/-- **It is `C^∞`**, read in `Γ`. -/
theorem contDiffAt_vel {Γ₀ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}
    (h : IsSector A e ν w₀ Γ₀ U i) {z : M} (hz : z ∈ e.source) (hzU : (e z).2 ∈ U)
    {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) (hzΓ : z ∈ Γ.source) :
    ContDiffAt ℝ ∞ (fun p => vel e Γ (fromC Γ p)) (toC Γ z) := by
  have hz₀ := (h.chart z hz hzU).1
  have h1 := (trans_spec h.isIso hΓ hz₀ hzΓ).1
  have h2 := (trans_spec hΓ h.isIso hzΓ hz₀).1
  have h3 : ContDiffAt ℝ ∞ (fun q => fderiv ℝ (trans Γ₀ Γ) q (1, 0)) (toC Γ₀ z) :=
    (h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  rw [← trans_toC (Γ' := Γ₀) hzΓ] at h3
  refine (h3.comp _ h2).congr_of_eventuallyEq ?_
  have h4 : ContinuousAt (fromC Γ) (toC Γ z) := continuousAt_fromC (mem_target_toC hzΓ)
  rw [ContinuousAt, fromC_toC hzΓ] at h4
  filter_upwards [h4.eventually (Γ.open_source.mem_nhds hzΓ), h4.eventually (e.open_source.mem_nhds hz),
    (h4.eventually ((continuous_snd.continuousAt.comp (e.continuousAt hz)).eventually (h.isOpen.mem_nhds hzU)))]
    with p k1 k2 k3
  exact (hasDerivAt_vert h k2 k3 hΓ k1).2

/-- **The verticals about a line do not depend on the static chart**: near a common point of the line, two
charts about it have the same vertical velocity. -/
theorem vel_eq [Causal.GeodesicSpace X] {X' : Type} [MetricSpace X']
    [Causal.GeodesicSpace X'] {e' : OpenPartialHomeomorph M (ℝ × X')}
    {a : X} {a' : X'} {ν' : X' → ℝ} {w₀' : 𝔼} (h : IsLineChart A e a ν w₀)
    (h' : IsLineChart A e' a' ν' w₀') (hC : C.toPrecausality = A.precausality) {x : M} (hx : x ∈ A.sing)
    (hxe : x ∈ e.source) (hxe' : x ∈ e'.source) :
    ∀ᶠ z in 𝓝 x, z ∉ A.sing → ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
      z ∈ Γ.source → vel e' Γ z = vel e Γ z := by
  obtain ⟨k, hk⟩ := line_time h h' hC hx hxe hxe'
  filter_upwards [hk.eventually_nhds, e.open_source.mem_nhds hxe, e'.open_source.mem_nhds hxe']
    with z hkz hze hze' hzs Γ hΓ hzΓ
  obtain ⟨Γ₀, U, i, hs, hzU⟩ := h.chart.sector z hze hzs
  obtain ⟨Γ₁, U', i', hs', hzU'⟩ := h'.chart.sector z hze' hzs
  have hz₀ := (hs.chart z hze hzU).1
  have hz₁ := (hs'.chart z hze' hzU').1
  -- the differential keeps the time
  have hD := trans_spec hs.isIso hs'.isIso hz₀ hz₁
  have h4 : ContinuousAt (fromC Γ₀) (toC Γ₀ z) := continuousAt_fromC (mem_target_toC hz₀)
  rw [ContinuousAt, fromC_toC hz₀] at h4
  have h5 : (fun p => (trans Γ₀ Γ₁ p).1) =ᶠ[𝓝 (toC Γ₀ z)] fun p => p.1 + k := by
    filter_upwards [(isOpen_target_coords Γ₀).mem_nhds (mem_target_toC hz₀), h4.eventually hkz,
      h4.eventually (e.open_source.mem_nhds hze), h4.eventually (e'.open_source.mem_nhds hze'),
      (h4.eventually ((continuous_snd.continuousAt.comp (e.continuousAt hze)).eventually (hs.isOpen.mem_nhds hzU))),
      (h4.eventually ((continuous_snd.continuousAt.comp (e'.continuousAt hze')).eventually
        (hs'.isOpen.mem_nhds hzU')))] with p k0 k1 k2 k3 k4 k5
    have m1 := congrArg (fun w : AdSCover 2 => w.angle) (hs.chart _ k2 k4).2
    have m2 := congrArg (fun w : AdSCover 2 => w.angle) (hs'.chart _ k3 k5).2
    have m3 := congrArg Prod.fst (toC_fromC k0)
    simp only [angle_mk] at m1 m2
    show (Γ₁ (fromC Γ₀ p)).angle = _
    rw [m2, k1, ← m1]
    exact congrArg (· + k) m3
  have h6 : ∀ v, (fderiv ℝ (trans Γ₀ Γ₁) (toC Γ₀ z) v).1 = v.1 := fun v => by
    have e1 := hasFDerivAt_fst.comp (toC Γ₀ z) (hD.1.differentiableAt infty_ne).hasFDerivAt
    have e2 : HasFDerivAt (fun p : ℝ × 𝔼 => p.1 + k) (ContinuousLinearMap.fst ℝ ℝ 𝔼) (toC Γ₀ z) :=
      hasFDerivAt_fst.add_const k
    exact congrArg (fun L : ℝ × 𝔼 →L[ℝ] ℝ => L v) (e1.unique (e2.congr_of_eventuallyEq h5))
  have h7 := map_vertical hD.2 (trans_spec hs'.isIso hs.isIso hz₁ hz₀).2
    (trans_comp hs.isIso hs'.isIso hz₀ hz₁) h6
  have h8 : vel e Γ₁ z = vel e' Γ₁ z := by
    rw [(hasDerivAt_vert hs hze hzU hs'.isIso hz₁).2, h7]
    exact (hasDerivAt_vert_sector hs' hze' hzU').deriv.symm
  rw [(vel_spec hs hze hzU hs'.isIso hz₁).2 Γ hΓ hzΓ, (vel_spec hs' hze' hzU' hs'.isIso hz₁).2 Γ hΓ hzΓ, h8]

end Velocity

/-! ## 4. A time-like field, vertical about the lines -/

section Field

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- A profile, constant near `0`, positive exactly before `r`. -/
theorem exists_profile {r : ℝ} (hr : 0 < r) : ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ᶠ s in 𝓝 0, H s = H 0) ∧
    (∀ s, |deriv H s| < 1) ∧ (∀ s, 0 ≤ H s) ∧ ∀ s, 0 < H s ↔ s < r := by
  set G : ℝ → ℝ := fun s => Real.smoothTransition (2 - 2 * s / r) with hG
  have hGc : ContDiff ℝ ∞ G := Real.smoothTransition.contDiff.comp (by fun_prop)
  have h1 : ∀ s < r / 2, G s = 1 := fun s hs => Real.smoothTransition.one_of_one_le (by
    have : 2 * s / r ≤ 1 := (div_le_one hr).2 (by linarith)
    linarith)
  have h2 : ∀ s, r ≤ s → G s = 0 := fun s hs => Real.smoothTransition.zero_of_nonpos (by
    have : 2 ≤ 2 * s / r := (le_div_iff₀ hr).2 (by linarith)
    linarith)
  have h3 : ∀ s < r, 0 < G s := fun s hs => Real.smoothTransition.pos_of_pos (by
    have : 2 * s / r < 2 := (div_lt_iff₀ hr).2 (by linarith)
    linarith)
  have h0 : ∀ s, 0 ≤ G s := fun s => Real.smoothTransition.nonneg _
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := r)).exists_bound_of_continuousOn
    (f := deriv G) (hGc.continuous_deriv (by simp)).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, hr.le⟩)
  have hK' : ∀ s, |deriv G s| ≤ K := fun s => by
    rcases lt_or_ge s 0 with hs | hs
    · have : G =ᶠ[𝓝 s] fun _ => 1 := by
        filter_upwards [gt_mem_nhds hs] with u hu using h1 u (by linarith)
      rw [this.deriv_eq, deriv_const, abs_zero]; exact hK0
    rcases le_or_gt s r with hs' | hs'
    · exact hK s ⟨hs, hs'⟩
    · have : G =ᶠ[𝓝 s] fun _ => 0 := by
        filter_upwards [lt_mem_nhds hs'] with u hu using h2 u hu.le
      rw [this.deriv_eq, deriv_const, abs_zero]; exact hK0
  have hK1 : 0 < K + 1 := by linarith
  refine ⟨fun s => (K + 1)⁻¹ * G s, contDiff_const.mul hGc, ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩
  · filter_upwards [gt_mem_nhds (half_pos hr)] with s hs
    rw [h1 s hs, h1 0 (half_pos hr)]
  · rw [deriv_const_mul _ (hGc.differentiable infty_ne s), abs_mul, abs_of_pos (inv_pos.2 hK1),
      inv_mul_lt_iff₀ hK1]
    linarith [hK' s]
  · exact mul_nonneg (inv_pos.2 hK1).le (h0 s)
  · refine ⟨fun h => ?_, fun h => mul_pos (inv_pos.2 hK1) (h3 s h)⟩
    by_contra hs
    simp only [h2 s (not_lt.1 hs), mul_zero, lt_irrefl] at h

/-- **A static chart at `x`**, about its line if `x` is on one, regular if not, with a ball of centres of caps. -/
structure VertBox (A : SingularKStructure (-1) M) (x : M) where
  /-- the base -/
  X : Type
  [ms : MetricSpace X]
  [gs : Causal.GeodesicSpace X]
  /-- the chart -/
  e : OpenPartialHomeomorph M (ℝ × X)
  /-- the centre -/
  a : X
  /-- the radius function -/
  ν : X → ℝ
  /-- the centre of the sectors -/
  w₀ : 𝔼
  /-- the radius -/
  ρ : ℝ
  chart : IsStaticChart A e a ν w₀
  mem : x ∈ e.source
  ρ_pos : 0 < ρ
  target : closedBall (e x) ρ ⊆ e.target
  compact : IsCompact (closedBall (e x) ρ)
  centre : IsCapCentre A e ν w₀ (e x).2 ρ
  line : x ∈ A.sing → IsLineChart A e a ν w₀
  sing : ∀ z ∈ e.source, z ∈ A.sing → x ∈ A.sing

attribute [instance] VertBox.ms VertBox.gs

theorem exists_vertBox_aux {x : M} {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] [LocallyCompactSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {a : X} {ν : X → ℝ} {w₀ : 𝔼} (h : IsStaticChart A e a ν w₀)
    (hx : x ∈ e.source) (hcap : ∃ ρ > 0, IsCapCentre A e ν w₀ (e x).2 ρ)
    (hl : x ∈ A.sing → IsLineChart A e a ν w₀) (hs : ∀ z ∈ e.source, z ∈ A.sing → x ∈ A.sing) :
    Nonempty (VertBox A x) := by
  obtain ⟨ρ₁, h1, h2⟩ := hcap
  obtain ⟨ρ₂, h3, h4⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hx)
  obtain ⟨ρ₃, h5, h6⟩ := Metric.exists_isCompact_closedBall (e x)
  have hm : 0 < min ρ₁ (min (ρ₂ / 2) ρ₃) := lt_min h1 (lt_min (by linarith) h5)
  refine ⟨⟨X, e, a, ν, w₀, min ρ₁ (min (ρ₂ / 2) ρ₃), h, hx, hm, ?_, ?_, fun G g1 g2 g3 y hy =>
    h2 G g1 g2 g3 y (hy.trans_le (min_le_left _ _)), hl, hs⟩⟩
  · refine (closedBall_subset_ball ?_).trans h4
    have := (min_le_right ρ₁ (min (ρ₂ / 2) ρ₃)).trans (min_le_left _ _)
    linarith
  · exact h6.of_isClosed_subset isClosed_closedBall
      (closedBall_subset_closedBall ((min_le_right _ _).trans (min_le_right _ _)))

theorem exists_vertBox (hA : A.IsParticleStructure) (x : M) : Nonempty (VertBox A x) := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, _, e, hxe, hl⟩ := exists_isLineChart hA hx
    exact exists_vertBox_aux hl.chart hxe ⟨1, one_pos, by
      rw [(hl.sing_iff x hxe).2 hx]; exact isCapCentre_apex hl.chart hl.sing_iff 1⟩ (fun _ => hl) fun _ _ _ => hx
  · obtain ⟨e, ν, w₀, hxe, hchart, hreg⟩ := exists_isStaticChart_regular hx
    obtain ⟨ρ, h1, -, h2⟩ := exists_isCapCentre_regular hchart ⟨x, hxe, hreg hxe, rfl⟩ univ_mem
    exact exists_vertBox_aux hchart hxe ⟨ρ, h1, h2⟩ (fun h => absurd h hx) fun z hz hzs => absurd hzs (hreg hz)

namespace VertBox

variable {x : M} (b : VertBox A x)

/-- The open box of radius `r`. -/
def box (r : ℝ) : Set M := b.e.source ∩ b.e ⁻¹' ball (b.e x) r

/-- The closed box. -/
def cbox (r : ℝ) : Set M := b.e.symm '' closedBall (b.e x) r

theorem isOpen_box (r : ℝ) : IsOpen (b.box r) := b.e.isOpen_inter_preimage isOpen_ball

theorem box_subset {r : ℝ} : b.box r ⊆ b.cbox r := fun _ hz => ⟨_, ball_subset_closedBall hz.2, b.e.left_inv hz.1⟩

theorem mem_of_cbox {r : ℝ} (hr : r < b.ρ) {z : M} (hz : z ∈ b.cbox r) : z ∈ b.e.source ∧ b.e z ∈ ball (b.e x) b.ρ := by
  obtain ⟨p, hp, rfl⟩ := hz
  have := b.target (closedBall_subset_closedBall hr.le hp)
  exact ⟨b.e.map_target this, by rw [b.e.right_inv this]; exact closedBall_subset_ball hr hp⟩

theorem isCompact_cbox {r : ℝ} (hr : r ≤ b.ρ) : IsCompact (b.cbox r) :=
  (b.compact.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall hr)).image_of_continuousOn
    (b.e.continuousOn_symm.mono ((closedBall_subset_closedBall hr).trans b.target))

theorem hasBasis : (𝓝 x).HasBasis (fun r : ℝ => 0 < r ∧ r < b.ρ) b.box := by
  refine ⟨fun W => ⟨fun hW => ?_, fun ⟨r, hr, h⟩ => mem_of_superset ((b.isOpen_box r).mem_nhds
    ⟨b.mem, mem_ball_self hr.1⟩) h⟩⟩
  have h1 : b.e.symm ⁻¹' W ∈ 𝓝 (b.e x) := by
    have := b.e.continuousAt_symm (b.e.map_source b.mem)
    rw [ContinuousAt, b.e.left_inv b.mem] at this
    exact this hW
  obtain ⟨r, hr, h2⟩ := Metric.mem_nhds_iff.1 h1
  have := b.ρ_pos
  refine ⟨min r (b.ρ / 2), ⟨lt_min hr (by linarith), (min_le_right _ _).trans_lt (by linarith)⟩, fun z hz => ?_⟩
  have h3 : b.e.symm (b.e z) ∈ W := h2 (ball_subset_ball (min_le_left _ _) hz.2)
  rwa [b.e.left_inv hz.1] at h3

/-- **A function positive exactly in the box**, `C^∞` at the regular points. -/
theorem exists_bump [T2Space M] {r : ℝ} (hr : 0 < r) (hrρ : r < b.ρ) : ∃ f : M → ℝ, (∀ z, 0 ≤ f z) ∧
    (∀ z, 0 < f z ↔ z ∈ b.box r) ∧ ∀ z ∉ A.sing, IsSmoothAt A f z := by
  classical
  obtain ⟨H, h1, h2, h3, h4, h5⟩ := exists_profile hr
  obtain ⟨H', h1', -, -, h4', h5'⟩ := exists_profile (pow_pos hr 2)
  set t₀ := (b.e x).1
  set y₀ := (b.e x).2
  set f : M → ℝ := fun z => if z ∈ b.e.source then H' (((b.e z).1 - t₀) ^ 2) * H (dist (b.e z).2 y₀) else 0 with hf
  have hpos : ∀ z, 0 < f z ↔ z ∈ b.box r := fun z => by
    by_cases hz : z ∈ b.e.source
    · have h6 : f z = H' (((b.e z).1 - t₀) ^ 2) * H (dist (b.e z).2 y₀) := if_pos hz
      have h7 : z ∈ b.box r ↔ |(b.e z).1 - t₀| < r ∧ dist (b.e z).2 y₀ < r :=
        ⟨fun h => mem_ball_prod.1 h.2, fun h => ⟨hz, mem_ball_prod.2 h⟩⟩
      rw [h6, h7]
      have h8 : |(b.e z).1 - t₀| < r ↔ ((b.e z).1 - t₀) ^ 2 < r ^ 2 := by
        rw [sq_lt_sq, abs_of_pos hr]
      rw [h8, ← h5', ← h5]
      refine ⟨fun h => ?_, fun h => mul_pos h.1 h.2⟩
      have m1 := (h4' (((b.e z).1 - t₀) ^ 2)).lt_of_ne fun h0 => by rw [← h0, zero_mul] at h; exact lt_irrefl _ h
      exact ⟨m1, (pos_iff_pos_of_mul_pos h).1 m1⟩
    · have h6 : f z = 0 := if_neg hz
      rw [h6]
      exact ⟨fun h => absurd h (lt_irrefl _), fun h => absurd h.1 hz⟩
  have hnn : ∀ z, 0 ≤ f z := fun z => by
    by_cases hz : z ∈ b.e.source
    · simp only [hf, if_pos hz]; exact mul_nonneg (h4' _) (h4 _)
    · simp only [hf, if_neg hz]; exact le_rfl
  refine ⟨f, hnn, hpos, fun z hzs => ?_⟩
  by_cases hz : z ∈ b.cbox r
  swap
  · refine (isSmoothAt_const 0).congr ?_
    filter_upwards [(b.isCompact_cbox hrρ.le).isClosed.isOpen_compl.mem_nhds hz] with u hu
    exact le_antisymm (not_lt.1 fun h => hu (b.box_subset ((hpos u).1 h))) (hnn u)
  obtain ⟨hze, hzb⟩ := b.mem_of_cbox hrρ hz
  obtain ⟨Γ, U, i, hsec, hzU, u, N, hN, hu, hw⟩ :=
    b.centre H h1 h2 h3 (b.e z).2 (mem_ball_prod.1 hzb).2 ⟨z, hze, hzs, rfl⟩
  obtain ⟨hzΓ, hΓz⟩ := hsec.chart z hze hzU
  have hread : readIn f Γ =ᶠ[𝓝 (coords (Γ z))] fun p => H' ((p.1 - t₀) ^ 2) * u p.2 := by
    have hU : ∀ᶠ z' in 𝓝 z, (b.e z').2 ∈ U :=
      (continuous_snd.continuousAt.comp (b.e.continuousAt hze)).eventually (hsec.isOpen.mem_nhds hzU)
    filter_upwards [(tendsto_symm hzΓ).eventually (hU.and (b.e.open_source.mem_nhds hze)),
      (tendsto_mk_coords (Γ z)).eventually (Γ.open_target.mem_nhds (Γ.map_source hzΓ))] with p hp hpt
    obtain ⟨k1, k2⟩ := hp
    have k5 := (hsec.chart _ k2 k1).2
    rw [Γ.right_inv hpt] at k5
    obtain ⟨k6, k7⟩ := AdSCover.ext_iff'.1 k5
    simp only [angle_mk, space_mk] at k6 k7
    have k8 := (hw _ k1).2
    simp only at k8
    show f _ = _
    rw [show f (Γ.symm (AdSCover.mk p.1 p.2)) = _ from if_pos k2, k8, ← k6, ← k7]
  refine isSmoothAt_of_chart hsec.isIso hzΓ (ContDiffAt.congr_of_eventuallyEq ?_ hread)
  have hsp : (coords (Γ z)).2 = (i (b.e z).2).coord := by rw [hΓz]; rfl
  have hu1 : ContDiffAt ℝ ∞ u (coords (Γ z)).2 := by rw [hsp]; exact (hu _ (hw _ hzU).1).1
  exact (h1'.contDiffAt.comp _ ((contDiffAt_fst.sub contDiffAt_const).pow 2)).mul (hu1.comp _ contDiffAt_snd)

end VertBox

/-- **A time-like field off the lines, vertical about the lines**: a vector for every chart to `ũAdS₃` and every
regular point, which changes with the chart as a velocity. -/
structure IsVertField (A : SingularKStructure (-1) M)
    (Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼) : Prop where
  smooth : ∀ z ∉ A.sing, ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → z ∈ Γ.source →
    ContDiffAt ℝ ∞ (fun p => Z Γ (fromC Γ p)) (toC Γ z)
  timelike : ∀ z ∉ A.sing, ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → z ∈ Γ.source →
    IsFutureTimelike (Γ z).space (Z Γ z)
  change : ∀ z ∉ A.sing, ∀ Γ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
    A.IsIso adsCoverStructure Γ' → z ∈ Γ.source → z ∈ Γ'.source →
      Z Γ' z = fderiv ℝ (trans Γ Γ') (toC Γ z) (Z Γ z)
  vertical : ∀ x ∈ A.sing, ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
    (e : OpenPartialHomeomorph M (ℝ × X)) (a : X) (ν : X → ℝ) (w₀ : 𝔼), IsLineChart A e a ν w₀ ∧ x ∈ e.source ∧
      ∀ᶠ z in 𝓝 x, z ∉ A.sing → ∃ k : ℝ, 0 < k ∧ ∀ Γ : OpenPartialHomeomorph M (AdSCover 2),
        A.IsIso adsCoverStructure Γ → z ∈ Γ.source → Z Γ z = k • vel e Γ z

theorem sum_timelike {ι : Type*} (F : Finset ι) {f : ι → ℝ} {v : ι → ℝ × 𝔼} {y : 𝔼} (h0 : ∀ i, 0 ≤ f i)
    (h1 : ∃ i ∈ F, 0 < f i) (h2 : ∀ i ∈ F, IsFutureTimelike y (v i)) :
    IsFutureTimelike y (∑ i ∈ F, f i • v i) := by
  classical
  have h3 : ∑ i ∈ F, f i • v i = ∑ i ∈ F.filter (fun i => 0 < f i), f i • v i := by
    refine (Finset.sum_filter_of_ne fun i _ hne => ?_).symm
    refine (h0 i).lt_of_ne fun h => hne ?_
    rw [← h, zero_smul]
  rw [h3]
  obtain ⟨i, hi, hi0⟩ := h1
  refine Finset.sum_induction_nonempty _ (IsFutureTimelike y) (fun _ _ h h' => h.add h')
    ⟨i, Finset.mem_filter.2 ⟨hi, hi0⟩⟩ fun j hj => ?_
  obtain ⟨k1, k2⟩ := Finset.mem_filter.1 hj
  exact (h2 j k1).smul k2

/-- **There is a time-like field, `C^∞` off the lines, vertical about them.** -/
theorem exists_vertField [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    ∃ Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼, IsVertField A Z := by
  classical
  haveI : LocallyCompactSpace M := (isLocStatic_particle hA hC).locallyCompactSpace
  have b : ∀ x, VertBox A x := fun x => (exists_vertBox hA x).some
  obtain ⟨ι, c, r, hr, hcov, hfin⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis fun x => (b x).hasBasis
  choose f f0 f1 f2 using fun j => (b (c j)).exists_bump (hr j).1 (hr j).2
  set Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼 := fun Γ z => ∑ᶠ j, f j z • vel (b (c j)).e Γ z with hZ
  -- near a point the sum is finite
  have hloc : ∀ z₀, ∃ F : Finset ι, (∀ j ∈ F, z₀ ∈ (b (c j)).cbox (r j)) ∧ (∃ j ∈ F, 0 < f j z₀) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ Γ, Z Γ z = ∑ j ∈ F, f j z • vel (b (c j)).e Γ z := by
    intro z₀
    obtain ⟨O, hO, hOf⟩ := hfin z₀
    set F := hOf.toFinset.filter fun j => z₀ ∈ (b (c j)).cbox (r j) with hF
    refine ⟨F, fun j hj => (Finset.mem_filter.1 hj).2, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov.symm ▸ mem_univ z₀)
      exact ⟨j, Finset.mem_filter.2 ⟨hOf.mem_toFinset.2 ⟨z₀, hj, mem_of_mem_nhds hO⟩, (b (c j)).box_subset hj⟩,
        (f1 j z₀).2 hj⟩
    · have h1 : ∀ᶠ z in 𝓝 z₀, ∀ j ∈ hOf.toFinset, z₀ ∉ (b (c j)).cbox (r j) → z ∉ (b (c j)).cbox (r j) := by
        refine (Filter.eventually_all_finset _).2 fun j _ => ?_
        by_cases hj : z₀ ∈ (b (c j)).cbox (r j)
        · exact Eventually.of_forall fun z h => absurd hj h
        · filter_upwards [((b (c j)).isCompact_cbox (hr j).2.le).isClosed.isOpen_compl.mem_nhds hj] with z hz _
            using hz
      filter_upwards [h1, hO] with z h2 hzO Γ
      refine finsum_eq_sum_of_support_subset _ fun j hj => ?_
      have h3 : 0 < f j z := (f0 j z).lt_of_ne fun h => hj (by simp only [← h, zero_smul])
      have h4 := (f1 j z).1 h3
      have h5 : j ∈ hOf.toFinset := hOf.mem_toFinset.2 ⟨z, h4, hzO⟩
      refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨h5, ?_⟩)
      by_contra h6
      exact h2 j h5 h6 ((b (c j)).box_subset h4)
  have hsec : ∀ j z, z ∈ (b (c j)).cbox (r j) → z ∉ A.sing → z ∈ (b (c j)).e.source ∧
      ∃ Γ U i, IsSector A (b (c j)).e (b (c j)).ν (b (c j)).w₀ Γ U i ∧ ((b (c j)).e z).2 ∈ U := fun j z hz hzs => by
    have h1 := ((b (c j)).mem_of_cbox (hr j).2 hz).1
    exact ⟨h1, (b (c j)).chart.sector z h1 hzs⟩
  refine ⟨Z, fun z hzs Γ hΓ hzΓ => ?_, fun z hzs Γ hΓ hzΓ => ?_, fun z hzs Γ Γ' hΓ hΓ' hzΓ hzΓ' => ?_, fun x hx => ?_⟩
  · obtain ⟨F, h1, -, h3⟩ := hloc z
    have h4 : ContinuousAt (fromC Γ) (toC Γ z) := continuousAt_fromC (mem_target_toC hzΓ)
    rw [ContinuousAt, fromC_toC hzΓ] at h4
    refine ContDiffAt.congr_of_eventuallyEq (ContDiffAt.sum (s := F)
      (f := fun j p => f j (fromC Γ p) • vel (b (c j)).e Γ (fromC Γ p)) fun j hj => ?_) ?_
    · obtain ⟨k1, Γ₀, U, i, k2, k3⟩ := hsec j z (h1 j hj) hzs
      exact (f2 j z hzs Γ hΓ hzΓ).smul (contDiffAt_vel k2 k1 k3 hΓ hzΓ)
    · filter_upwards [h4.eventually h3] with p hp using hp Γ
  · obtain ⟨F, h1, h2, h3⟩ := hloc z
    rw [h3.self_of_nhds Γ]
    refine sum_timelike F (fun j => f0 j z) h2 fun j hj => ?_
    obtain ⟨k1, Γ₀, U, i, k2, k3⟩ := hsec j z (h1 j hj) hzs
    exact (vel_spec k2 k1 k3 hΓ hzΓ).1
  · obtain ⟨F, h1, -, h3⟩ := hloc z
    rw [h3.self_of_nhds Γ, h3.self_of_nhds Γ', map_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    obtain ⟨k1, Γ₀, U, i, k2, k3⟩ := hsec j z (h1 j hj) hzs
    rw [map_smul, (vel_spec k2 k1 k3 hΓ hzΓ).2 Γ' hΓ' hzΓ']
  · obtain ⟨F, h1, ⟨j₀, hj₀, hf₀⟩, h3⟩ := hloc x
    have hline : ∀ j ∈ F, x ∈ (b (c j)).e.source ∧ IsLineChart A (b (c j)).e (b (c j)).a (b (c j)).ν (b (c j)).w₀ :=
      fun j hj => by
        have k1 := ((b (c j)).mem_of_cbox (hr j).2 (h1 j hj)).1
        exact ⟨k1, (b (c j)).line ((b (c j)).sing x k1 hx)⟩
    obtain ⟨m1, m2⟩ := hline j₀ hj₀
    refine ⟨_, _, _, (b (c j₀)).e, _, _, _, m2, m1, ?_⟩
    have h4 : ∀ᶠ z in 𝓝 x, ∀ j ∈ F, z ∉ A.sing → ∀ Γ : OpenPartialHomeomorph M (AdSCover 2),
        A.IsIso adsCoverStructure Γ → z ∈ Γ.source → vel (b (c j)).e Γ z = vel (b (c j₀)).e Γ z :=
      (Filter.eventually_all_finset _).2 fun j hj => vel_eq m2 (hline j hj).2 hC hx m1 (hline j hj).1
    filter_upwards [h3, h4, ((b (c j₀)).isOpen_box (r j₀)).mem_nhds ((f1 j₀ x).1 hf₀)] with z k1 k2 k3 hzs
    refine ⟨∑ j ∈ F, f j z, Finset.sum_pos' (fun j _ => f0 j z) ⟨j₀, hj₀, (f1 j₀ z).2 k3⟩, fun Γ hΓ hzΓ => ?_⟩
    rw [k1 Γ, Finset.sum_smul]
    exact Finset.sum_congr rfl fun j hj => by rw [k2 j hj hzs Γ hΓ hzΓ]

end Field

/-! ## 5. The field parametrised by a time function, and its curves -/

section Curves

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : M → ℝ} {Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼}

theorem notMem_sing_of_chart {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    {z : M} (hz : z ∈ Γ.source) : z ∉ A.sing := fun hs => by
  have := (hΓ.1 z hz).2 hs
  simp at this

/-- `dT(Z) = 1`. -/
def IsUnitFor (A : SingularKStructure (-1) M) (T : M → ℝ)
    (Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼) : Prop :=
  ∀ z ∉ A.sing, ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ → z ∈ Γ.source →
    fderiv ℝ (readIn T Γ) (toC Γ z) (Z Γ z) = 1

/-- **The field can be normalised by `dT(Z) = 1`.** -/
theorem IsVertField.normalise (hZ : IsVertField A Z) (hTs : IsSmoothOffLines A T) (hTi : ∀ x ∉ A.sing, IsIncAt A T x) :
    ∃ Z', IsVertField A Z' ∧ IsUnitFor A T Z' := by
  set R : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ := fun Γ z => fderiv ℝ (readIn T Γ) (toC Γ z) (Z Γ z) with hR
  have hpos : ∀ z ∉ A.sing, ∀ Γ : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
      z ∈ Γ.source → 0 < R Γ z := fun z hz Γ hΓ hzΓ => by
    have h := hZ.timelike z hz Γ hΓ hzΓ
    exact hTi z hz Γ hΓ hzΓ _ h.causal h.ne_zero
  have hch : ∀ z ∉ A.sing, ∀ Γ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
      A.IsIso adsCoverStructure Γ' → z ∈ Γ.source → z ∈ Γ'.source → R Γ' z = R Γ z := by
    intro z hz Γ Γ' hΓ hΓ' hzΓ hzΓ'
    have h1 : readIn T Γ =ᶠ[𝓝 (toC Γ z)] readIn T Γ' ∘ trans Γ Γ' := by
      have h4 : ContinuousAt (fromC Γ) (toC Γ z) := continuousAt_fromC (mem_target_toC hzΓ)
      rw [ContinuousAt, fromC_toC hzΓ] at h4
      filter_upwards [h4.eventually (Γ'.open_source.mem_nhds hzΓ')] with p hp
      show T (fromC Γ p) = T (fromC Γ' (toC Γ' (fromC Γ p)))
      rw [fromC_toC hp]
    have h2 := (hTs z hz Γ' hΓ' hzΓ').differentiableAt infty_ne
    have h3 := (trans_spec hΓ hΓ' hzΓ hzΓ').1.differentiableAt infty_ne
    show fderiv ℝ (readIn T Γ') (toC Γ' z) (Z Γ' z) = fderiv ℝ (readIn T Γ) (toC Γ z) (Z Γ z)
    rw [h1.fderiv_eq, fderiv_comp _ (by rw [trans_toC hzΓ]; exact h2) h3, trans_toC hzΓ,
      hZ.change z hz Γ Γ' hΓ hΓ' hzΓ hzΓ']
    rfl
  refine ⟨fun Γ z => (R Γ z)⁻¹ • Z Γ z, ⟨fun z hz Γ hΓ hzΓ => ?_, fun z hz Γ hΓ hzΓ => ?_,
    fun z hz Γ Γ' hΓ hΓ' hzΓ hzΓ' => ?_, fun x hx => ?_⟩, fun z hz Γ hΓ hzΓ => ?_⟩
  · have h1 := hZ.smooth z hz Γ hΓ hzΓ
    have h2 : ContDiffAt ℝ ∞ (fun p => fderiv ℝ (readIn T Γ) p (Z Γ (fromC Γ p))) (toC Γ z) :=
      ((hTs z hz Γ hΓ hzΓ).fderiv_right (m := ∞) (by simp)).clm_apply h1
    have h3 : ContDiffAt ℝ ∞ (fun p => R Γ (fromC Γ p)) (toC Γ z) := by
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_target_coords Γ).mem_nhds (mem_target_toC hzΓ)] with p hp
      show fderiv ℝ (readIn T Γ) (toC Γ (fromC Γ p)) _ = _
      rw [toC_fromC hp]
    refine (h3.inv ?_).smul h1
    rw [fromC_toC hzΓ]; exact (hpos z hz Γ hΓ hzΓ).ne'
  · exact (hZ.timelike z hz Γ hΓ hzΓ).smul (inv_pos.2 (hpos z hz Γ hΓ hzΓ))
  · rw [hch z hz Γ Γ' hΓ hΓ' hzΓ hzΓ', hZ.change z hz Γ Γ' hΓ hΓ' hzΓ hzΓ', map_smul]
  · obtain ⟨X, i1, i2, e, a, ν, w₀, h1, h2, h3⟩ := hZ.vertical x hx
    refine ⟨X, i1, i2, e, a, ν, w₀, h1, h2, h3.mono fun z hz hzs => ?_⟩
    obtain ⟨k, hk, hk'⟩ := hz hzs
    obtain ⟨Γ₀, hzΓ₀, -, hΓ₀⟩ := exists_isIso_adsCover hzs
    refine ⟨(R Γ₀ z)⁻¹ * k, mul_pos (inv_pos.2 (hpos z hzs Γ₀ hΓ₀ hzΓ₀)) hk, fun Γ hΓ hzΓ => ?_⟩
    rw [hch z hzs Γ₀ Γ hΓ₀ hΓ hzΓ₀ hzΓ, hk' Γ hΓ hzΓ, smul_smul]
  · rw [map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (hpos z hz Γ hΓ hzΓ).ne'

/-- **A curve of the field at the time `s`**: it is at time `s` for `T`, and at a regular point it has the velocity
of the field, in every chart. -/
def HasVel (A : SingularKStructure (-1) M) (T : M → ℝ) (Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼)
    (c : ℝ → M) (s : ℝ) : Prop :=
  ContinuousAt c s ∧ T (c s) = s ∧ (c s ∉ A.sing → ∀ Γ : OpenPartialHomeomorph M (AdSCover 2),
    A.IsIso adsCoverStructure Γ → c s ∈ Γ.source → HasDerivAt (fun u => toC Γ (c u)) (Z Γ (c s)) s)

/-- **A curve of the field near the time `s`**: at a point of the lines it stays in the lines. -/
def IsCurveAt (A : SingularKStructure (-1) M) (T : M → ℝ) (Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼)
    (c : ℝ → M) (s : ℝ) : Prop :=
  (∀ᶠ u in 𝓝 s, HasVel A T Z c u) ∧ (c s ∈ A.sing → ∀ᶠ u in 𝓝 s, c u ∈ A.sing)

theorem IsCurveAt.eventually {c : ℝ → M} {s : ℝ} (h : IsCurveAt A T Z c s) : ∀ᶠ u in 𝓝 s, IsCurveAt A T Z c u := by
  by_cases hs : c s ∈ A.sing
  · filter_upwards [h.1.eventually_nhds, (h.2 hs).eventually_nhds] with u h1 h2 using ⟨h1, fun _ => h2⟩
  · filter_upwards [h.1.eventually_nhds,
      h.1.self_of_nhds.1.eventually (A.isClosed_sing.isOpen_compl.mem_nhds hs)] with u h1 h2
    exact ⟨h1, fun h3 => absurd h3 h2⟩

theorem IsCurveAt.congr {c c' : ℝ → M} {s : ℝ} (h : IsCurveAt A T Z c s) (he : c' =ᶠ[𝓝 s] c) :
    IsCurveAt A T Z c' s := by
  refine ⟨?_, fun h1 => ?_⟩
  · filter_upwards [h.1, he.eventuallyEq_nhds] with u ⟨h1, h2, h3⟩ h4
    refine ⟨h1.congr h4.symm, by rw [h4.self_of_nhds]; exact h2, fun h5 Γ hΓ h6 => ?_⟩
    rw [h4.self_of_nhds] at h5 h6 ⊢
    exact (h3 h5 Γ hΓ h6).congr_of_eventuallyEq (h4.mono fun v hv => by simp only [hv])
  · rw [he.self_of_nhds] at h1
    filter_upwards [h.2 h1, he] with u h2 h3
    rw [h3]; exact h2

/-! ### The curves are time-like -/

/-- **A `C¹` time-like path goes slower than light**, for the distance of the hemisphere. -/
theorem exists_dist_lt {p v : ℝ → ℝ × 𝔼} {s₀ : ℝ} (hd : ∀ᶠ s in 𝓝 s₀, HasDerivAt p (v s) s) (hv : ContinuousAt v s₀)
    (ht : IsFutureTimelike (p s₀).2 (v s₀)) : ∃ δ > 0, ∀ u u', s₀ - δ < u → u < u' → u' < s₀ + δ →
      dist (AdSHemi.of (p u).2) (AdSHemi.of (p u').2) < (p u').1 - (p u).1 := by
  have hpc := hd.self_of_nhds.continuousAt
  -- a larger velocity is still time-like
  obtain ⟨K, hK1, hK⟩ : ∃ K : ℝ, 1 < K ∧ IsFutureTimelike (p s₀).2 ((v s₀).1, K • (v s₀).2) := by
    have hc : Continuous fun K : ℝ => (((p s₀).2, ((v s₀).1, K • (v s₀).2)) : 𝔼 × (ℝ × 𝔼)) := by fun_prop
    have h1 := (hc.continuousAt (x := 1)).eventually (isOpen_isFutureTimelike.mem_nhds (by simpa using ht))
    obtain ⟨K, h2, h3⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin : ∀ᶠ K : ℝ in 𝓝[>] 1, K ∈ Ioi (1 : ℝ))).exists
    exact ⟨K, h3, h2⟩
  have h1 : ∀ᶠ s in 𝓝 s₀, IsFutureTimelike (p s).2 ((v s).1, K • (v s).2) := by
    have hc : ContinuousAt (fun s => (((p s).2, ((v s).1, K • (v s).2)) : 𝔼 × (ℝ × 𝔼))) s₀ :=
      (continuous_snd.continuousAt.comp hpc).prodMk ((continuous_fst.continuousAt.comp hv).prodMk
        ((continuous_snd.continuousAt.comp hv).const_smul K))
    exact hc.eventually (isOpen_isFutureTimelike.mem_nhds hK)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hd.and h1)
  rw [Real.ball_eq_Ioo] at hball
  refine ⟨δ, hδ, fun u u' hu huu hu' => ?_⟩
  have hin : ∀ s ∈ Icc u u', s ∈ Ioo (s₀ - δ) (s₀ + δ) := fun s hs => ⟨hu.trans_le hs.1, hs.2.trans_lt hu'⟩
  have hcont : ContinuousOn p (Icc u u') := fun s hs => (hball s (hin s hs)).1.continuousAt.continuousWithinAt
  have hfst : StrictMonoOn (fun s => (p s).1) (Icc u u') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_fst.comp_continuousOn hcont) fun s hs => ?_
    rw [interior_Icc] at hs
    obtain ⟨k1, k2⟩ := hball s (hin s (Ioo_subset_Icc_self hs))
    have : HasDerivAt (fun s => (p s).1) (v s).1 s := (ContinuousLinearMap.fst ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivAt s k1
    rw [this.deriv]; exact k2.1
  set y₀ := (p u).2 with hy₀
  obtain ⟨κ, hκ1, hκK⟩ := exists_between hK1
  -- the last time at `y₀`
  have hBc : IsCompact (Icc u u' ∩ (fun s => (p s).2) ⁻¹' {y₀}) := isCompact_Icc.of_isClosed_subset
    ((continuous_snd.comp_continuousOn hcont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
    inter_subset_left
  obtain ⟨s₁, ⟨hs₁, hs₁y⟩, hs₁m⟩ := hBc.exists_isGreatest ⟨u, ⟨le_rfl, huu.le⟩, rfl⟩
  have hs₁y' : (p s₁).2 = y₀ := hs₁y
  rcases hs₁.2.eq_or_lt with h0 | h0
  · rw [← h0, hs₁y', dist_self, sub_pos]
    rw [← h0] at huu
    exact hfst ⟨le_rfl, hs₁.1.trans hs₁.2⟩ hs₁ huu
  set f : ℝ → ℝ := fun s => (p s).1 - κ * hemiDist y₀ (p s).2 with hf
  have hsub : Icc s₁ u' ⊆ Icc u u' := Icc_subset_Icc_left hs₁.1
  have hfm : StrictMonoOn f (Icc s₁ u') := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ fun s hs => ?_
    · exact (continuous_fst.comp_continuousOn (hcont.mono hsub)).sub (continuousOn_const.mul
        ((continuous_hemiDist y₀).comp_continuousOn (continuous_snd.comp_continuousOn (hcont.mono hsub))))
    · rw [interior_Icc] at hs
      have hsI := hsub (Ioo_subset_Icc_self hs)
      obtain ⟨k1, k2⟩ := hball s (hin s hsI)
      have hne : (p s).2 ≠ y₀ := fun h => absurd (hs₁m ⟨hsI, h⟩) (not_le.2 hs.1)
      have k3 : HasDerivAt (fun s => (p s).1) (v s).1 s := (ContinuousLinearMap.fst ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivAt s k1
      have k4 : HasDerivAt (fun s => (p s).2) (v s).2 s := (ContinuousLinearMap.snd ℝ ℝ 𝔼).hasFDerivAt.comp_hasDerivAt s k1
      have k5 := ((contDiffAt_hemiDist hne).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt s k4
      have k6 : HasDerivAt f ((v s).1 - κ * fderiv ℝ (hemiDist y₀) (p s).2 (v s).2) s := k3.sub (k5.const_mul κ)
      rw [k6.deriv, sub_pos]
      have hKpos : 0 < K := by linarith
      have k7 : |κ / K| < 1 := by
        rw [abs_of_pos (div_pos (by linarith) hKpos)]; exact (div_lt_one hKpos).2 hκK
      have k8 := k2.causal.lt k2.ne_zero (slopeLT_smul_fderiv_hemiDist hne k7)
      simp only [smul_apply, map_smul, smul_eq_mul] at k8
      rwa [show K * (κ / K * fderiv ℝ (hemiDist y₀) (p s).2 (v s).2) = κ * fderiv ℝ (hemiDist y₀) (p s).2 (v s).2 by
        field_simp] at k8
  have h2 : f s₁ < f u' := hfm ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  have h3 : (p u).1 ≤ (p s₁).1 := hfst.monotoneOn ⟨le_rfl, huu.le⟩ hs₁ hs₁.1
  simp only [hf, hs₁y', hemiDist_self, mul_zero, sub_zero] at h2
  have h4 := hemiDist_nonneg y₀ (p u').2
  have h5 : dist (AdSHemi.of (p u).2) (AdSHemi.of (p u').2) = hemiDist y₀ (p u').2 := dist_comm _ _
  rw [h5]
  nlinarith

/-- **Near each time a curve of the field goes to the chronological future**, in every neighbourhood of its point. -/
theorem IsCurveAt.lt (hC : C.toPrecausality = A.precausality) (hZ : IsVertField A Z)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {c : ℝ → M} {s : ℝ}
    (h : IsCurveAt A T Z c s) {N : Opens M} (hN : c s ∈ N) :
    ∃ δ > 0, ∀ u u', s - δ < u → u < u' → u' < s + δ → C.lt N (c u) (c u') := by
  have hcc : ContinuousAt c s := h.1.self_of_nhds.1
  by_cases hs : c s ∈ A.sing
  · obtain ⟨X, i1, i2, e, a, ν, w₀, h1, h2, -⟩ := hZ.vertical _ hs
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm N.isOpen) (e (c s))
      ⟨e.map_source h2, by show e.symm (e (c s)) ∈ N; rwa [e.left_inv h2]⟩
    have h3 : ∀ᶠ u in 𝓝 s, c u ∈ e.source ∧ e (c u) ∈ ball (e (c s)) (r / 4) :=
      (hcc.eventually (e.open_source.mem_nhds h2)).and
        (((e.continuousAt h2).comp hcc).eventually (ball_mem_nhds _ (by linarith)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and ((h.2 hs).and h.1))
    rw [Real.ball_eq_Ioo] at hball
    refine ⟨δ, hδ, fun u u' hu huu hu' => ?_⟩
    obtain ⟨⟨a1, a2⟩, a3, -, a4, -⟩ := hball u ⟨hu, by linarith⟩
    obtain ⟨⟨b1, b2⟩, b3, -, b4, -⟩ := hball u' ⟨by linarith, hu'⟩
    have ha := (h1.sing_iff _ a1).2 a3
    have hb' := (h1.sing_iff _ b1).2 b3
    obtain ⟨a5, -⟩ := mem_ball_prod.1 a2
    obtain ⟨b5, -⟩ := mem_ball_prod.1 b2
    have hac := (h1.sing_iff _ h2).2 hs
    rw [abs_lt] at a5 b5
    have hkey : ∀ q q' : M, q ∈ e.source → q' ∈ e.source → q ∈ A.sing → q' ∈ A.sing →
        e q ∈ ball (e (c s)) (r / 4) → e q' ∈ ball (e (c s)) (r / 4) → (e q).1 < (e q').1 → C.lt N q q' := by
      intro q q' q1 q1' q2 q2' q3 q3' hlt
      have m1 := (h1.sing_iff _ q1).2 q2
      have m1' := (h1.sing_iff _ q1').2 q2'
      obtain ⟨m2, m3⟩ := mem_ball_prod.1 q3
      obtain ⟨m2', -⟩ := mem_ball_prod.1 q3'
      rw [abs_lt] at m2 m2'
      have hsub : ball (e q) (r / 2) ⊆ ball (e (c s)) r := by
        refine ball_subset_ball' ?_
        have := mem_ball.1 q3
        linarith
      have := (rel_of_ball (h1.chart.iso C hC) (N := N) (p := e q) (q := e q') (δ := r / 2)
        (fun w hw => (hb (hsub hw)).1) (fun w hw => (hb (hsub hw)).2) (by linarith)).2
          (by rw [m1, m1', dist_self]; linarith)
      rwa [e.left_inv q1, e.left_inv q1'] at this
    rcases lt_trichotomy (e (c u)).1 (e (c u')).1 with h0 | h0 | h0
    · exact hkey _ _ a1 b1 a3 b3 a2 b2 h0
    · have : c u = c u' := e.injOn a1 b1 (Prod.ext h0 (ha.trans hb'.symm))
      rw [this, b4] at a4; exact absurd a4 huu.ne'
    · have h4 := hkey _ _ b1 a1 b3 a3 b2 a2 h0
      have h5 := hT _ _ (C.le_mono le_top (C.le_of_lt h4)) fun h6 => by rw [h6] at h0; exact lt_irrefl _ h0
      rw [a4, b4] at h5; exact absurd h5 huu.not_gt
  · obtain ⟨Γ, hsΓ, hΓs, hΓ⟩ := exists_isIso_adsCover hs
    set e : OpenPartialHomeomorph M (ℝ × AdSHemi 2) := Γ.trans adsStaticHomeo.toOpenPartialHomeomorph with he
    have hes : e.source = Γ.source := by simp [he]
    have hea : ∀ z, e z = ((toC Γ z).1, AdSHemi.of (toC Γ z).2) := fun z => rfl
    have hiso : Causal.ChartIso C (Causal.staticCausality (AdSHemi 2)) e :=
      ChartIso.trans_isCausalIso (hΓ.chartIso hC rfl) isCausalIso_adsStaticHomeo
    have h2 : c s ∈ e.source := hes ▸ hsΓ
    obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm N.isOpen) (e (c s))
      ⟨e.map_source h2, by show e.symm (e (c s)) ∈ N; rwa [e.left_inv h2]⟩
    have h3 : ∀ᶠ u in 𝓝 s, c u ∈ e.source ∧ e (c u) ∈ ball (e (c s)) (r / 4) :=
      (hcc.eventually (e.open_source.mem_nhds h2)).and
        (((e.continuousAt h2).comp hcc).eventually (ball_mem_nhds _ (by linarith)))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h3
    rw [Real.ball_eq_Ioo] at hball
    have hd : ∀ᶠ u in 𝓝 s, HasDerivAt (fun u => toC Γ (c u)) (Z Γ (c u)) u := by
      filter_upwards [h.1, hcc.eventually (Γ.open_source.mem_nhds hsΓ)] with u h4 h5
      exact h4.2.2 (hΓs h5) Γ hΓ h5
    have hv : ContinuousAt (fun u => Z Γ (c u)) s := by
      have h4 := (hZ.smooth _ hs Γ hΓ hsΓ).continuousAt
      have h5 : ContinuousAt (fun u => Z Γ (fromC Γ (toC Γ (c u)))) s :=
        ContinuousAt.comp (f := fun u => toC Γ (c u)) (g := fun p => Z Γ (fromC Γ p)) h4
          ((continuousAt_toC hsΓ).comp hcc)
      refine h5.congr ?_
      filter_upwards [hcc.eventually (Γ.open_source.mem_nhds hsΓ)] with u hu
      rw [fromC_toC hu]
    obtain ⟨δ', hδ', hlt⟩ := exists_dist_lt hd hv (hZ.timelike _ hs Γ hΓ hsΓ)
    refine ⟨min δ δ', lt_min hδ hδ', fun u u' hu huu hu' => ?_⟩
    have m1 := min_le_left δ δ'
    have m2 := min_le_right δ δ'
    obtain ⟨a1, a2⟩ := hball u ⟨by linarith, by linarith⟩
    obtain ⟨b1, b2⟩ := hball u' ⟨by linarith, by linarith⟩
    have h6 := hlt u u' (by linarith) huu (by linarith)
    have hsub : ball (e (c u)) (r / 2) ⊆ ball (e (c s)) r := by
      refine ball_subset_ball' ?_
      have := mem_ball.1 a2
      linarith
    have a5 := abs_lt.1 (mem_ball_prod.1 a2).1
    have b5 := abs_lt.1 (mem_ball_prod.1 b2).1
    have := (rel_of_ball hiso (N := N) (p := e (c u)) (q := e (c u')) (δ := r / 2)
      (fun w hw => (hb (hsub hw)).1) (fun w hw => (hb (hsub hw)).2) (by linarith)).2 h6
    rwa [e.left_inv a1, e.left_inv b1] at this

/-- **The curves of the field are chronological curves.** -/
theorem chronalCurveOn (hC : C.toPrecausality = A.precausality) (hZ : IsVertField A Z)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {c : ℝ → M} {a b : ℝ}
    (h : ∀ s ∈ Icc a b, IsCurveAt A T Z c s) : C.ChronalCurveOn ⊤ c a b where
  mem _ _ := trivial
  rel s hs N _ hN := by
    obtain ⟨δ, hδ, hk⟩ := (h s hs).lt hC hZ hT hN
    exact ⟨s - δ, s + δ, by linarith, by linarith, fun u _ u' _ h1 h2 h3 => hk u u' h1 h2 h3⟩

end Curves

/-! ## 6. The curves of the field: uniqueness, local flow, no end -/

section Flow

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : M → ℝ} {Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼}

/-- In a chart, a vertical segment in a ball of the target increases `T`. -/
theorem lt_of_vertical_ball {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
    {a : X} {ν : X → ℝ} {w₀ : 𝔼} (h : IsStaticChart A e a ν w₀) (hC : C.toPrecausality = A.precausality)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {c : ℝ × X} {r : ℝ} (hb : ball c r ⊆ e.target) {y : X} {t t' : ℝ}
    (h1 : (t, y) ∈ ball c r) (h2 : (t', y) ∈ ball c r) (hlt : t < t') : T (e.symm (t, y)) < T (e.symm (t', y)) := by
  refine hT _ _ (C.le_of_lt (lt_of_vertical h hC y hlt fun τ hτ => hb (mem_ball_of_between h1 h2 hτ))) fun h0 => ?_
  have := congrArg Prod.fst (e.symm.injOn (hb h1) (hb h2) h0)
  exact hlt.ne this

/-- `T` is injective on a line, near a point. -/
theorem sing_injOn (hC : C.toPrecausality = A.precausality) (hZ : IsVertField A Z)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {x : M} (hx : x ∈ A.sing) :
    ∃ V ∈ 𝓝 x, ∀ y ∈ V, ∀ y' ∈ V, y ∈ A.sing → y' ∈ A.sing → T y = T y' → y = y' := by
  obtain ⟨X, i1, i2, e, a, ν, w₀, h1, h2, -⟩ := hZ.vertical _ hx
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source h2)
  refine ⟨e.source ∩ e ⁻¹' ball (e x) r, (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨h2, mem_ball_self hr⟩,
    fun y hy y' hy' hs hs' h0 => ?_⟩
  have e1 : ((e y).1, a) = e y := Prod.ext rfl ((h1.sing_iff y hy.1).2 hs).symm
  have e2 : ((e y').1, a) = e y' := Prod.ext rfl ((h1.sing_iff y' hy'.1).2 hs').symm
  have m1 : ((e y).1, a) ∈ ball (e x) r := by rw [e1]; exact hy.2
  have m2 : ((e y').1, a) ∈ ball (e x) r := by rw [e2]; exact hy'.2
  have key := fun {t t'} => lt_of_vertical_ball h1.chart hC hT hb (y := a) (t := t) (t' := t')
  rcases lt_trichotomy (e y).1 (e y').1 with h | h | h
  · have := key m1 m2 h
    rw [e1, e2, e.left_inv hy.1, e.left_inv hy'.1] at this
    exact absurd h0 this.ne
  · exact e.injOn hy.1 hy'.1 (by rw [← e1, ← e2, h])
  · have := key m2 m1 h
    rw [e1, e2, e.left_inv hy.1, e.left_inv hy'.1] at this
    exact absurd h0 this.ne'

/-- **Two curves of the field that meet agree near this time.** -/
theorem IsCurveAt.unique (hC : C.toPrecausality = A.precausality) (hZ : IsVertField A Z)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) {c c' : ℝ → M} {s : ℝ} (h : IsCurveAt A T Z c s)
    (h' : IsCurveAt A T Z c' s) (h0 : c s = c' s) : c =ᶠ[𝓝 s] c' := by
  have hc := h.1.self_of_nhds.1
  have hc' := h'.1.self_of_nhds.1
  by_cases hs : c s ∈ A.sing
  · obtain ⟨V, hV, hinj⟩ := sing_injOn hC hZ hT hs
    filter_upwards [hc.eventually hV, hc'.eventually (h0 ▸ hV), h.2 hs, h'.2 (h0 ▸ hs), h.1, h'.1]
      with u k1 k2 k3 k4 k5 k6
    exact hinj _ k1 _ k2 k3 k4 (k5.2.1.trans k6.2.1.symm)
  · obtain ⟨Γ, hsΓ, hΓs, hΓ⟩ := exists_isIso_adsCover hs
    have hsm : ContDiffAt ℝ 1 (fun p => Z Γ (fromC Γ p)) (toC Γ (c s)) :=
      (hZ.smooth _ hs Γ hΓ hsΓ).of_le (by simp)
    obtain ⟨K, S, hS, hL⟩ := hsm.exists_lipschitzOnWith
    have key : ∀ {d : ℝ → M}, IsCurveAt A T Z d s → d s = c s → ∀ᶠ u in 𝓝 s,
        (HasDerivAt (fun u => toC Γ (d u)) (Z Γ (fromC Γ (toC Γ (d u)))) u ∧ toC Γ (d u) ∈ S) ∧ d u ∈ Γ.source := by
      intro d hd hds
      have hdc := hd.1.self_of_nhds.1
      have hsΓ' : d s ∈ Γ.source := hds ▸ hsΓ
      filter_upwards [hd.1, hdc.eventually (Γ.open_source.mem_nhds hsΓ'),
        ((continuousAt_toC hsΓ').comp hdc).eventually (hds ▸ hS)] with u k1 k2 k3
      rw [fromC_toC k2]
      exact ⟨⟨k1.2.2 (hΓs k2) Γ hΓ k2, k3⟩, k2⟩
    have h1 := key h rfl
    have h2 := key h' h0.symm
    have h3 := ODE_solution_unique_of_eventually (v := fun _ p => Z Γ (fromC Γ p)) (s := fun _ => S) (K := K) (t₀ := s)
      (Eventually.of_forall fun _ => hL) (h1.mono fun _ k => k.1) (h2.mono fun _ k => k.1) (by simp only [h0])
    filter_upwards [h1, h2, h3] with u k1 k2 k3
    rw [← fromC_toC k1.2, ← fromC_toC k2.2, k3]

/-- **The local flow at a regular point.** -/
theorem box_regular (hZ : IsVertField A Z) (hTc : Continuous T) (hTs : IsSmoothOffLines A T) (hun : IsUnitFor A T Z)
    {x : M} (hx : x ∉ A.sing) :
    ∃ φ : M × ℝ → M, ∃ V ∈ 𝓝 x, ∃ ε > 0, ContinuousOn φ (V ×ˢ Ioo (T x - ε) (T x + ε)) ∧
      ∀ y ∈ V, T y ∈ Ioo (T x - ε) (T x + ε) ∧ φ (y, T y) = y ∧
        ∀ t ∈ Ioo (T x - ε) (T x + ε), IsCurveAt A T Z (fun s => φ (y, s)) t := by
  obtain ⟨Γ, hxΓ, hΓs, hΓ⟩ := exists_isIso_adsCover hx
  set F : ℝ × 𝔼 → ℝ × 𝔼 := fun p => Z Γ (fromC Γ p) with hF
  set p₀ := toC Γ x with hp₀
  have hsm : ContDiffAt ℝ 1 F p₀ := (hZ.smooth _ hx Γ hΓ hxΓ).of_le (by simp)
  obtain ⟨ε₁, hε₁, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hsm
  obtain ⟨α, hα, hαc⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  set G : Set (ℝ × 𝔼) := {p | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} with hG
  have hGo : IsOpen G := isOpen_target_coords Γ
  -- the solutions stay in the chart
  have hI1 : Icc (0 - ε₁) (0 + ε₁) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have hα0 : ContinuousAt α (p₀, 0) := hαc.continuousAt (prod_mem_nhds (closedBall_mem_nhds _ hr) hI1)
  have hα00 : α (p₀, 0) = p₀ := (hα p₀ (mem_closedBall_self hr.le)).1
  have hG0 : ∀ᶠ q in 𝓝 (p₀, (0 : ℝ)), α q ∈ G := hα0.eventually (hGo.mem_nhds (by rw [hα00]; exact mem_target_toC hxΓ))
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 hG0
  set ε := min ε₁ (min ε₂ r) / 2 with hε
  have hm : 0 < min ε₁ (min ε₂ r) := lt_min hε₁ (lt_min hε₂ hr)
  have hε0 : 0 < ε := by rw [hε]; linarith
  have m1 : 2 * ε ≤ ε₁ := by rw [hε]; linarith [min_le_left ε₁ (min ε₂ r)]
  have m2 : 2 * ε ≤ ε₂ := by rw [hε]; linarith [(min_le_right ε₁ (min ε₂ r)).trans (min_le_left _ _)]
  have m3 : 2 * ε ≤ r := by rw [hε]; linarith [(min_le_right ε₁ (min ε₂ r)).trans (min_le_right _ _)]
  set V : Set M := {y | (y ∈ Γ.source ∧ toC Γ y ∈ ball p₀ ε) ∧ T y ∈ Ioo (T x - ε) (T x + ε)} with hV
  have hVn : V ∈ 𝓝 x := by
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ Γ.source := Γ.open_source.mem_nhds hxΓ
    exact (h1.and ((continuousAt_toC hxΓ).eventually (ball_mem_nhds _ hε0))).and
      (hTc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  -- the solution from `y`
  have hsol : ∀ p ∈ ball p₀ ε, ∀ u, |u| < 2 * ε → α (p, u) ∈ G ∧ HasDerivAt (fun u => α (p, u)) (F (α (p, u))) u := by
    intro p hp u hu
    have hu' := abs_lt.1 hu
    refine ⟨hball _ (mem_ball.2 ?_), ?_⟩
    · rw [Prod.dist_eq, dist_zero_right, Real.norm_eq_abs]
      exact max_lt (by linarith [mem_ball.1 hp]) (hu.trans_le m2)
    · exact ((hα p (ball_subset_closedBall (ball_subset_ball (by linarith) hp))).2 u
        ⟨by linarith, by linarith⟩).hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))
  have hTα : ∀ p ∈ ball p₀ ε, p ∈ G → ∀ u, |u| < 2 * ε → T (fromC Γ (α (p, u))) = T (fromC Γ p) + u := by
    intro p hp hpG u hu
    have hd : ∀ v ∈ Ioo (-(2 * ε)) (2 * ε), HasDerivAt (fun v => T (fromC Γ (α (p, v))) - v) 0 v := fun v hv => by
      obtain ⟨k1, k2⟩ := hsol p hp v (abs_lt.2 hv)
      have hzΓ : fromC Γ (α (p, v)) ∈ Γ.source := Γ.map_target k1
      have hz := hΓs hzΓ
      have k3 := (hTs _ hz Γ hΓ hzΓ).differentiableAt infty_ne
      have k5 := hun _ hz Γ hΓ hzΓ
      rw [show coords (Γ (fromC Γ (α (p, v)))) = α (p, v) from toC_fromC k1] at k3
      rw [toC_fromC k1] at k5
      have k4 := k3.hasFDerivAt.comp_hasDerivAt v k2
      rw [show fderiv ℝ (readIn T Γ) (α (p, v)) (F (α (p, v))) = 1 from k5] at k4
      have k6 := k4.sub (hasDerivAt_id v)
      rw [sub_self] at k6
      exact k6
    have hcon := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun v hv => (hd v hv).differentiableAt.differentiableWithinAt) (fun v hv => (hd v hv).deriv)
      (x := u) (y := 0) (abs_lt.1 hu) ⟨by linarith, by linarith⟩
    rw [(hα p (ball_subset_closedBall (ball_subset_ball (by linarith) hp))).1] at hcon
    linarith
  refine ⟨fun q => fromC Γ (α (toC Γ q.1, q.2 - T q.1)), V, hVn, ε, hε0, ?_, fun y hy => ⟨hy.2, ?_, fun t ht => ?_⟩⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine ContinuousAt.continuousWithinAt ?_
    have hu : |t - T y| < 2 * ε := abs_lt.2 ⟨by linarith [ht.1, hy.2.2], by linarith [ht.2, hy.2.1]⟩
    have h1 : ContinuousAt α (toC Γ y, t - T y) := by
      have hu' := abs_lt.1 hu
      refine hαc.continuousAt (prod_mem_nhds ?_ (Icc_mem_nhds (by linarith) (by linarith)))
      exact mem_of_superset (isOpen_ball.mem_nhds hy.1.2) (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith)))
    have h2 : ContinuousAt (fun q : M × ℝ => (toC Γ q.1, q.2 - T q.1)) (y, t) :=
      (ContinuousAt.comp (f := fun q : M × ℝ => q.1) (x := (y, t)) (continuousAt_toC hy.1.1)
        continuous_fst.continuousAt).prodMk (by fun_prop)
    exact ContinuousAt.comp (f := fun q : M × ℝ => α (toC Γ q.1, q.2 - T q.1))
      (continuousAt_fromC (hsol _ hy.1.2 _ hu).1) (ContinuousAt.comp (f := fun q : M × ℝ => (toC Γ q.1, q.2 - T q.1)) h1 h2)
  · show fromC Γ (α (toC Γ y, T y - T y)) = y
    rw [sub_self, (hα _ (ball_subset_closedBall (ball_subset_ball (by linarith) hy.1.2))).1, fromC_toC hy.1.1]
  · have hvel : ∀ s ∈ Ioo (T x - ε) (T x + ε),
        HasVel A T Z (fun s => fromC Γ (α (toC Γ y, s - T y))) s ∧ fromC Γ (α (toC Γ y, s - T y)) ∉ A.sing := by
      intro s hs
      have hu : |s - T y| < 2 * ε := abs_lt.2 ⟨by linarith [hs.1, hy.2.2], by linarith [hs.2, hy.2.1]⟩
      obtain ⟨k1, k2⟩ := hsol _ hy.1.2 _ hu
      have hzΓ : fromC Γ (α (toC Γ y, s - T y)) ∈ Γ.source := Γ.map_target k1
      have hz := hΓs hzΓ
      have k3 : HasDerivAt (fun s => α (toC Γ y, s - T y)) (F (α (toC Γ y, s - T y))) s := by
        have := k2.scomp s ((hasDerivAt_id s).sub_const (T y))
        rwa [one_smul] at this
      have hcs : ContinuousAt (fun s => fromC Γ (α (toC Γ y, s - T y))) s :=
        ContinuousAt.comp (f := fun s => α (toC Γ y, s - T y)) (continuousAt_fromC k1) k3.continuousAt
      have k4 : HasDerivAt (fun s => toC Γ (fromC Γ (α (toC Γ y, s - T y)))) (F (α (toC Γ y, s - T y))) s := by
        refine k3.congr_of_eventuallyEq ?_
        filter_upwards [k3.continuousAt.eventually (hGo.mem_nhds k1)] with v hv using toC_fromC hv
      refine ⟨⟨hcs, ?_, fun _ Γ' hΓ' hzΓ' => ?_⟩, hz⟩
      · show T (fromC Γ (α (toC Γ y, s - T y))) = s
        rw [hTα _ hy.1.2 (mem_target_toC hy.1.1) _ hu, fromC_toC hy.1.1]; ring
      · have k5 := hasDerivAt_trans hΓ hΓ' hcs hzΓ hzΓ' k4
        rw [hZ.change _ hz Γ Γ' hΓ hΓ' hzΓ hzΓ']
        exact k5
    refine ⟨?_, fun h => absurd h (hvel t ht).2⟩
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hvel s hs).1

/-- **A continuous function, strictly increasing in the first variable, has a continuous inverse in this variable.** -/
theorem exists_inverse {X : Type} [MetricSpace X] {g : ℝ × X → ℝ} {c : ℝ × X} {r : ℝ} (hr : 0 < r)
    (hg : ContinuousOn g (ball c r)) (hm : ∀ y t t', (t, y) ∈ ball c r → (t', y) ∈ ball c r → t < t' → g (t, y) < g (t', y)) :
    ∃ (N : Set X) (ε : ℝ) (τ : X × ℝ → ℝ), IsOpen N ∧ c.2 ∈ N ∧ 0 < ε ∧
      ContinuousOn τ (N ×ˢ Ioo (g c - ε) (g c + ε)) ∧ ∀ y ∈ N, ∀ t ∈ Ioo (g c - ε) (g c + ε),
        (τ (y, t), y) ∈ ball c r ∧ g (τ (y, t), y) = t := by
  set r' := r / 2 with hr'
  have hr0 : 0 < r' := by rw [hr']; linarith
  have hin : ∀ t, |t - c.1| ≤ r' → ∀ y ∈ ball c.2 r, (t, y) ∈ ball c r := fun t ht y hy =>
    (mem_ball_prod (p := (t, y))).2 ⟨(by linarith : |t - c.1| < r), hy⟩
  have hc2 : c.2 ∈ ball c.2 r := mem_ball_self hr
  have hcm : g (c.1 - r', c.2) < g c := hm c.2 _ _ (hin _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr0]) _ hc2)
    (mem_ball_self hr) (by linarith)
  have hcp : g c < g (c.1 + r', c.2) := hm c.2 _ _ (mem_ball_self hr)
    (hin _ (by rw [add_sub_cancel_left, abs_of_pos hr0]) _ hc2) (by linarith)
  obtain ⟨ε, hε, hε1, hε2⟩ : ∃ ε > 0, ε < g c - g (c.1 - r', c.2) ∧ ε < g (c.1 + r', c.2) - g c := by
    refine ⟨min (g c - g (c.1 - r', c.2)) (g (c.1 + r', c.2) - g c) / 2, ?_, ?_, ?_⟩
    · have := lt_min (sub_pos.2 hcm) (sub_pos.2 hcp); linarith
    · have := lt_min (sub_pos.2 hcm) (sub_pos.2 hcp)
      linarith [min_le_left (g c - g (c.1 - r', c.2)) (g (c.1 + r', c.2) - g c)]
    · have := lt_min (sub_pos.2 hcm) (sub_pos.2 hcp)
      linarith [min_le_right (g c - g (c.1 - r', c.2)) (g (c.1 + r', c.2) - g c)]
  have hgy : ∀ t, |t - c.1| ≤ r' → ContinuousOn (fun y => g (t, y)) (ball c.2 r) := fun t ht =>
    hg.comp (by fun_prop) fun y hy => hin t ht y hy
  have hgt : ∀ y ∈ ball c.2 r, ContinuousOn (fun t => g (t, y)) (Icc (c.1 - r') (c.1 + r')) := fun y hy =>
    hg.comp (by fun_prop) fun t ht => hin t (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) y hy
  have ha1 : |c.1 - r' - c.1| ≤ r' := by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hr0]
  have ha2 : |c.1 + r' - c.1| ≤ r' := by rw [add_sub_cancel_left, abs_of_pos hr0]
  set N : Set X := (ball c.2 r ∩ (fun y => g (c.1 - r', y)) ⁻¹' Iio (g c - ε)) ∩
    (ball c.2 r ∩ (fun y => g (c.1 + r', y)) ⁻¹' Ioi (g c + ε)) with hN
  have hNo : IsOpen N := ((hgy _ ha1).isOpen_inter_preimage isOpen_ball isOpen_Iio).inter
    ((hgy _ ha2).isOpen_inter_preimage isOpen_ball isOpen_Ioi)
  have hex : ∀ q : X × ℝ, ∃ τ, q.1 ∈ N → q.2 ∈ Ioo (g c - ε) (g c + ε) →
      τ ∈ Icc (c.1 - r') (c.1 + r') ∧ g (τ, q.1) = q.2 := by
    rintro ⟨y, t⟩
    by_cases h : y ∈ N ∧ t ∈ Ioo (g c - ε) (g c + ε)
    · have k1 : g (c.1 - r', y) < g c - ε := h.1.1.2
      have k2 : g c + ε < g (c.1 + r', y) := h.1.2.2
      obtain ⟨τ, h1, h2⟩ := intermediate_value_Icc (by linarith) (hgt y h.1.1.1)
        (show t ∈ Icc (g (c.1 - r', y)) (g (c.1 + r', y)) from ⟨by linarith [h.2.1], by linarith [h.2.2]⟩)
      exact ⟨τ, fun _ _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose τ hτ using hex
  refine ⟨N, ε, τ, hNo, ⟨⟨hc2, by show g (c.1 - r', c.2) < g c - ε; linarith⟩, hc2,
    by show g c + ε < g (c.1 + r', c.2); linarith⟩, hε, ?_, fun y hy t ht => ?_⟩
  swap
  · obtain ⟨h1, h2⟩ := hτ (y, t) hy ht
    exact ⟨hin _ (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) y hy.1.1, h2⟩
  rintro ⟨y₀, t₀⟩ ⟨hy₀, ht₀⟩
  refine ContinuousAt.continuousWithinAt ?_
  obtain ⟨h1, h2⟩ := hτ (y₀, t₀) hy₀ ht₀
  simp only at h1 h2
  have k1 : g (c.1 - r', y₀) < t₀ := lt_trans hy₀.1.2 ht₀.1
  have k2 : t₀ < g (c.1 + r', y₀) := lt_trans ht₀.2 hy₀.2.2
  have hne1 : c.1 - r' < τ (y₀, t₀) := h1.1.lt_of_ne fun h => by rw [← h] at h2; exact absurd h2 k1.ne
  have hne2 : τ (y₀, t₀) < c.1 + r' := h1.2.lt_of_ne fun h => by rw [h] at h2; exact absurd h2 k2.ne'
  have hev : ∀ᶠ q : X × ℝ in 𝓝 (y₀, t₀), q.1 ∈ N ∧ q.2 ∈ Ioo (g c - ε) (g c + ε) :=
    (hNo.prod isOpen_Ioo).mem_nhds ⟨hy₀, ht₀⟩
  have hgc : ∀ h, |h - c.1| ≤ r' → ContinuousAt (fun q : X × ℝ => g (h, q.1)) (y₀, t₀) := fun h hh =>
    ContinuousAt.comp (f := fun q : X × ℝ => q.1) (g := fun y => g (h, y)) (x := (y₀, t₀))
      ((hgy h hh).continuousAt (isOpen_ball.mem_nhds hy₀.1.1)) continuous_fst.continuousAt
  refine tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
  · obtain ⟨h, hh1, hh2⟩ := exists_between (max_lt hl hne1)
    have hhr : |h - c.1| ≤ r' := abs_le.2 ⟨by linarith [le_max_right l (c.1 - r')], by linarith [h1.2]⟩
    have h3 : g (h, y₀) < t₀ := by
      rw [← h2]
      exact hm y₀ _ _ (hin h hhr y₀ hy₀.1.1) (hin _ (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) y₀ hy₀.1.1) hh2
    filter_upwards [hev, (hgc h hhr).eventually_lt continuous_snd.continuousAt h3] with q ⟨q1, q2⟩ q3
    obtain ⟨q4, q5⟩ := hτ q q1 q2
    refine (le_max_left _ _).trans_lt (hh1.trans ?_)
    by_contra h4
    rcases (not_lt.1 h4).eq_or_lt with h5 | h5
    · rw [h5] at q5; exact absurd q5 (ne_of_lt q3)
    · have := hm q.1 _ _ (hin _ (abs_le.2 ⟨by linarith [q4.1], by linarith [q4.2]⟩) q.1 q1.1.1) (hin h hhr q.1 q1.1.1) h5
      rw [q5] at this; exact absurd this (lt_asymm q3)
  · obtain ⟨h, hh1, hh2⟩ := exists_between (lt_min hl hne2)
    have hhr : |h - c.1| ≤ r' := abs_le.2 ⟨by linarith [h1.1], by linarith [min_le_right l (c.1 + r')]⟩
    have h3 : t₀ < g (h, y₀) := by
      conv_lhs => rw [← h2]
      exact hm y₀ _ _ (hin _ (abs_le.2 ⟨by linarith [h1.1], by linarith [h1.2]⟩) y₀ hy₀.1.1) (hin h hhr y₀ hy₀.1.1) hh1
    filter_upwards [hev, continuous_snd.continuousAt.eventually_lt (hgc h hhr) h3] with q ⟨q1, q2⟩ q3
    obtain ⟨q4, q5⟩ := hτ q q1 q2
    refine lt_of_lt_of_le ?_ (hh2.le.trans (min_le_left _ _))
    by_contra h4
    rcases (not_lt.1 h4).eq_or_lt with h5 | h5
    · rw [← h5] at q5; exact absurd q5 (ne_of_gt q3)
    · have := hm q.1 _ _ (hin h hhr q.1 q1.1.1) (hin _ (abs_le.2 ⟨by linarith [q4.1], by linarith [q4.2]⟩) q.1 q1.1.1) h5
      rw [q5] at this; exact absurd this (lt_asymm q3)

/-- **The local flow at a point of a line**: the verticals of a static chart. -/
theorem box_line (hC : C.toPrecausality = A.precausality) (hZ : IsVertField A Z) (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hTs : IsSmoothOffLines A T) (hu : IsUnitFor A T Z)
    {x : M} (hx : x ∈ A.sing) :
    ∃ φ : M × ℝ → M, ∃ V ∈ 𝓝 x, ∃ ε > 0, ContinuousOn φ (V ×ˢ Ioo (T x - ε) (T x + ε)) ∧
      ∀ y ∈ V, T y ∈ Ioo (T x - ε) (T x + ε) ∧ φ (y, T y) = y ∧
        ∀ t ∈ Ioo (T x - ε) (T x + ε), IsCurveAt A T Z (fun s => φ (y, s)) t := by
  obtain ⟨X, i1, i2, e, a, ν, w₀, h1, h2, h3⟩ := hZ.vertical _ hx
  have h4 : ∀ᶠ z in 𝓝 x, z ∈ e.source := e.open_source.mem_nhds h2
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (h3.and h4)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm hOo) (e x)
    ⟨e.map_source h2, by show e.symm (e x) ∈ O; rwa [e.left_inv h2]⟩
  have hbt : ball (e x) r ⊆ e.target := fun p hp => (hb hp).1
  set g : ℝ × X → ℝ := fun p => T (e.symm p) with hg
  have hgx : g (e x) = T x := by rw [hg]; simp only [e.left_inv h2]
  have hm := fun y t t' (h1' : (t, y) ∈ ball (e x) r) (h2' : (t', y) ∈ ball (e x) r) (h : t < t') =>
    lt_of_vertical_ball h1.chart hC hT hbt h1' h2' h
  obtain ⟨N, ε, τ, hNo, hxN, hε, hτc, hτ⟩ := exists_inverse hr
    (hTc.comp_continuousOn (e.continuousOn_symm.mono hbt)) hm
  rw [show (T ∘ e.symm) (e x) = T x from hgx] at hτc hτ
  set V : Set M := {y | ((y ∈ e.source ∧ e y ∈ ball (e x) r) ∧ (e y).2 ∈ N) ∧ T y ∈ Ioo (T x - ε) (T x + ε)} with hV
  have hVn : V ∈ 𝓝 x := ((h4.and ((e.continuousAt h2).eventually (ball_mem_nhds _ hr))).and
    ((continuous_snd.continuousAt.comp (e.continuousAt h2)).eventually (hNo.mem_nhds hxN))).and
      (hTc.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith)))
  refine ⟨fun q => e.symm (τ ((e q.1).2, q.2), (e q.1).2), V, hVn, ε, hε, ?_, fun y hy => ⟨hy.2, ?_, fun t ht => ?_⟩⟩
  · rintro ⟨y, t⟩ ⟨hy, ht⟩
    refine ContinuousAt.continuousWithinAt ?_
    have k1 : ContinuousAt (fun q : M × ℝ => (e q.1).2) (y, t) :=
      ContinuousAt.comp (f := fun q : M × ℝ => q.1) (g := fun z => (e z).2) (x := (y, t))
        (continuous_snd.continuousAt.comp (e.continuousAt hy.1.1.1)) continuous_fst.continuousAt
    have k2 : ContinuousAt (fun q : M × ℝ => τ ((e q.1).2, q.2)) (y, t) :=
      ContinuousAt.comp (f := fun q : M × ℝ => ((e q.1).2, q.2)) (g := τ) (x := (y, t))
        (hτc.continuousAt ((hNo.prod isOpen_Ioo).mem_nhds ⟨hy.1.2, ht⟩)) (k1.prodMk continuous_snd.continuousAt)
    exact ContinuousAt.comp (f := fun q : M × ℝ => (τ ((e q.1).2, q.2), (e q.1).2)) (x := (y, t))
      (e.continuousAt_symm (hbt (hτ _ hy.1.2 t ht).1)) (k2.prodMk k1)
  · obtain ⟨k1, k2⟩ := hτ _ hy.1.2 _ hy.2
    have k3 : g ((e y).1, (e y).2) = T y := by rw [hg]; exact congrArg T (e.left_inv hy.1.1.1)
    have k4 : τ ((e y).2, T y) = (e y).1 := by
      rcases lt_trichotomy (τ ((e y).2, T y)) (e y).1 with h | h | h
      · exact absurd ((Eq.trans_lt (Eq.symm k2) (hm _ _ _ k1 hy.1.1.2 h)).trans_eq k3) (lt_irrefl _)
      · exact h
      · exact absurd ((Eq.trans_lt (Eq.symm k3) (hm _ _ _ hy.1.1.2 k1 h)).trans_eq k2) (lt_irrefl _)
    show e.symm (τ ((e y).2, T y), (e y).2) = y
    rw [k4]; exact e.left_inv hy.1.1.1
  · set y₀ := (e y).2 with hy₀
    set c : ℝ → M := fun s => e.symm (τ (y₀, s), y₀) with hc
    have hec : ∀ s ∈ Ioo (T x - ε) (T x + ε), c s ∈ e.source ∧ e (c s) = (τ (y₀, s), y₀) ∧ c s ∈ O := fun s hs => by
      obtain ⟨m1, m2⟩ := hb (hτ _ hy.1.2 s hs).1
      exact ⟨e.map_target m1, e.right_inv m1, m2⟩
    have hsing : ∀ s ∈ Ioo (T x - ε) (T x + ε), c s ∈ A.sing ↔ y₀ = a := fun s hs => by
      obtain ⟨m1, m2, -⟩ := hec s hs
      rw [← h1.sing_iff _ m1, m2]
    have hτs : ∀ s ∈ Ioo (T x - ε) (T x + ε), ContinuousAt (fun s => τ (y₀, s)) s := fun s hs =>
      ContinuousAt.comp (f := fun s : ℝ => (y₀, s)) (g := τ)
        (hτc.continuousAt ((hNo.prod isOpen_Ioo).mem_nhds ⟨hy.1.2, hs⟩)) (by fun_prop)
    have hvel : ∀ s ∈ Ioo (T x - ε) (T x + ε), HasVel A T Z c s := by
      intro s hs
      obtain ⟨m1, m2, m3⟩ := hec s hs
      have hcs : ContinuousAt c s := ContinuousAt.comp (f := fun s => (τ (y₀, s), y₀))
        (e.continuousAt_symm (hbt (hτ _ hy.1.2 s hs).1)) ((hτs s hs).prodMk continuousAt_const)
      have hTcs : ∀ u ∈ Ioo (T x - ε) (T x + ε), T (c u) = u := fun u hu => (hτ _ hy.1.2 u hu).2
      refine ⟨hcs, hTcs s hs, fun hzs Γ hΓ hzΓ => ?_⟩
      obtain ⟨k, hk, hkZ⟩ := (hO _ m3).1 hzs
      obtain ⟨Γ₀, U, i, hsec, hzU⟩ := h1.chart.sector _ m1 hzs
      have hv := (hasDerivAt_vert hsec m1 hzU hΓ hzΓ).1
      have hv0 := vert_zero (e := e) m1
      -- the derivative of `T` along the vertical is `1/k`
      have k1 := (hTs _ hzs Γ hΓ hzΓ).differentiableAt infty_ne
      have k2 : HasDerivAt (fun u => T (vert e (c s) u)) k⁻¹ 0 := by
        have k3 : HasFDerivAt (readIn T Γ) (fderiv ℝ (readIn T Γ) (toC Γ (c s))) (toC Γ (vert e (c s) 0)) := by
          rw [hv0]; exact k1.hasFDerivAt
        have k4 := k3.comp_hasDerivAt (0 : ℝ) hv
        have k5 := hu _ hzs Γ hΓ hzΓ
        rw [hkZ Γ hΓ hzΓ, map_smul, smul_eq_mul] at k5
        rw [eq_inv_of_mul_eq_one_right k5] at k4
        refine k4.congr_of_eventuallyEq ?_
        filter_upwards [(continuousAt_vert m1).eventually (by rw [hv0]; exact Γ.open_source.mem_nhds hzΓ)] with u hu'
        show T _ = T (fromC Γ (toC Γ (vert e (c s) u)))
        rw [fromC_toC hu']
      have hvc : ∀ u ∈ Ioo (T x - ε) (T x + ε), vert e (c s) (τ (y₀, u) - τ (y₀, s)) = c u := fun u _ => by
        rw [vert, m2]; simp only [add_sub_cancel]; rfl
      -- the inverse function
      have k6 : HasDerivAt (fun u => τ (y₀, u) - τ (y₀, s)) k s := by
        have k7 : HasDerivAt (fun u => T (vert e (c s) u)) k⁻¹ (τ (y₀, s) - τ (y₀, s)) := by rw [sub_self]; exact k2
        have := HasDerivAt.of_local_left_inverse ((hτs s hs).sub continuousAt_const) k7 (inv_pos.2 hk).ne' (by
          filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu'
          rw [hvc u hu', hTcs u hu'])
        rwa [inv_inv] at this
      have k8 : HasDerivAt (fun u => toC Γ (vert e (c s) u)) (vel e Γ (c s)) (τ (y₀, s) - τ (y₀, s)) := by
        rw [sub_self]; exact hv
      have k9 := k8.scomp s k6
      rw [hkZ Γ hΓ hzΓ]
      refine k9.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu'
      show toC Γ (c u) = toC Γ (vert e (c s) (τ (y₀, u) - τ (y₀, s)))
      rw [hvc u hu']
    refine ⟨?_, fun h => ?_⟩
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using hvel s hs
    · filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hsing s hs).2 ((hsing t ht).1 h)

end Flow

/-! ## 7. The curves have no end, and the splitting -/

section End

variable {M : Type*} [TopologicalSpace M]

/-- **A causal half-curve without limit goes above a Cauchy surface.** -/
theorem exists_mem_future [T2Space M] [SecondCountableTopology M] {C : Causal.Causality M} (hl : IsLocStatic C)
    {S P F : Set M} (hs : IsSided C S P F) (hS : C.IsCauchySurface S) {γ : ℝ → M}
    (hγ : ∀ n : ℕ, C.CausalCurveOn ⊤ γ 0 n) (hlim : ∀ w, ¬ Tendsto γ atTop (𝓝 w)) : ∃ s, 0 ≤ s ∧ γ s ∈ F := by
  classical
  have hpush : GX.CylindricalRetract.IsPushable C := GX.CylindricalRetract.LocStatic.isPushable hl
  obtain ⟨Ψ, -, a2, a3, a4⟩ := GX.CylindricalRetract.exists_flow fun x => (hpush x).1
  obtain ⟨Φ, -, b2, b3, b4⟩ := GX.CylindricalRetract.exists_flow fun x => (hpush x).2
  obtain ⟨s, hs0, hsF⟩ := GX.CylindricalRetract.reach hs hS (Ψ := fun s q => if q = γ 0 then γ (max s 0) else Ψ s q) (Φ := Φ)
    (fun s hs q => by
      by_cases h : q = γ 0
      · simp only [if_pos h]; rw [max_eq_right hs, h]
      · simp only [if_neg h]; exact a2 s hs q)
    (fun q n => by
      by_cases h : q = γ 0
      · simp only [if_pos h]
        exact (hγ n).congr fun s hs => by rw [max_eq_left hs.1]
      · simp only [if_neg h]; exact a3 q n)
    (fun q w => by
      by_cases h : q = γ 0
      · simp only [if_pos h]
        exact fun ht => hlim w (ht.congr' (by
          filter_upwards [eventually_ge_atTop 0] with s hs
          rw [max_eq_left hs]))
      · simp only [if_neg h]; exact a4 q w) b2 b3 b4 (γ 0)
  simp only [if_true, max_eq_left hs0] at hsF
  exact ⟨s, hs0, hsF⟩

/-- **A causal curve over a bounded interval which does not go above a Cauchy surface has a limit.** -/
theorem exists_limit [T2Space M] [SecondCountableTopology M] {C : Causal.Causality M} (hl : IsLocStatic C)
    {S P F : Set M} (hs : IsSided C S P F) (hS : C.IsCauchySurface S) {c : ℝ → M} {m b : ℝ} (hmb : m < b)
    (hc : ∀ s < b, C.CausalCurveOn ⊤ c m s) (hF : ∀ s ∈ Ico m b, c s ∉ F) : ∃ x, Tendsto c (𝓝[<] b) (𝓝 x) := by
  by_contra hno
  push Not at hno
  have hbm : 0 < b - m := sub_pos.2 hmb
  set ρ : ℝ → ℝ := fun u => b - (b - m) / (u + 1) with hρ
  have hρ0 : ρ 0 = m := by simp [hρ]
  have hρb : ∀ u, 0 ≤ u → ρ u ∈ Ico m b := fun u hu => by
    have h1 : 0 < u + 1 := by linarith
    have h2 : (b - m) / (u + 1) ≤ b - m := div_le_self hbm.le (by linarith)
    have h3 : 0 < (b - m) / (u + 1) := div_pos hbm h1
    exact ⟨by simp only [hρ]; linarith, by simp only [hρ]; linarith⟩
  have hρm : ∀ n : ℕ, StrictMonoOn ρ (Icc 0 n) := fun n u hu u' _ h => by
    have h1 : 0 < u + 1 := by linarith [hu.1]
    have h2 := div_lt_div_of_pos_left hbm h1 (show u + 1 < u' + 1 by linarith)
    simp only [hρ]; linarith
  have hρc : ∀ n : ℕ, ContinuousOn ρ (Icc 0 n) := fun n => continuousOn_const.sub
    (continuousOn_const.div (by fun_prop) fun u hu => by have := hu.1; positivity)
  obtain ⟨u, hu, huF⟩ := exists_mem_future hl hs hS (γ := fun u => c (ρ u))
    (fun n => Causal.CurveOn.comp_strictMonoOn (by rw [hρ0]; exact hc _ (hρb n (by positivity)).2) (hρm n) (hρc n))
    fun w ht => hno w (by
      have h1 : Tendsto (fun s : ℝ => (b - m) / (b - s) - 1) (𝓝[<] b) atTop := by
        refine tendsto_atTop_add_const_right _ _ (Tendsto.const_mul_atTop hbm (tendsto_inv_nhdsGT_zero.comp ?_))
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun s : ℝ => b - s := by fun_prop
          simpa using (this.tendsto b).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with s hs
          exact sub_pos.2 (show s < b from hs)
      refine (ht.comp h1).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have h2 : 0 < b - s := sub_pos.2 (show s < b from hs)
      show c (b - (b - m) / ((b - m) / (b - s) - 1 + 1)) = c s
      rw [sub_add_cancel, div_div_cancel₀ hbm.ne', sub_sub_cancel])
  exact hF _ (hρb u hu) huF

variable {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : M → ℝ} {Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼}

/-- **The curves of a time-like field, parametrised by a Cauchy time function**, are defined for all times and
depend continuously on the point. -/
theorem isCurveField [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t}))
    (hTs : IsSmoothOffLines A T) (hZ : IsVertField A Z) (hu : IsUnitFor A T Z) :
    IsCurveField T (IsCurveAt A T Z) := by
  have hl := isLocStatic_particle hA hC
  have hsd : ∀ t, IsSided C (T ⁻¹' {t}) {x | T x < t} {x | t < T x} := fun t => by
    obtain ⟨h1, h2, h3⟩ := isTopCauchySurfaceFor_level hA hC hT hlev t
    obtain ⟨-, h4, -⟩ := sides_and_graph hA hC h1.2.2.2.2.1 h1.2.2.2.2.2
    rwa [h2, h3] at h4
  have hcau : ∀ {c : ℝ → M} {a b s s' : ℝ}, (∀ u ∈ Ioo a b, IsCurveAt A T Z c u) → a < s → s' < b →
      C.CausalCurveOn ⊤ c s s' := fun h h1 h2 =>
    (chronalCurveOn hC hZ hT fun u hu => h u ⟨h1.trans_le hu.1, hu.2.trans_lt h2⟩).causalCurveOn
  refine ⟨IsCurveAt.eventually, IsCurveAt.congr, fun h => h.1.self_of_nhds.1, fun h => h.1.self_of_nhds.2.1,
    IsCurveAt.unique hC hZ hT, fun x => ?_, fun {c a b} hab hc => ?_, fun {c a b} hab hc => ?_⟩
  · by_cases hx : x ∈ A.sing
    · exact box_line hC hZ hTc hT hTs hu hx
    · exact box_regular hZ hTc hTs hu hx
  · refine exists_limit hl (hsd b) (hlev b) (m := (a + b) / 2) (by linarith)
      (fun s hs => hcau hc (by linarith) hs) fun s hs h => ?_
    have h1 : T (c s) = s := (hc s ⟨by linarith [hs.1], hs.2⟩).1.self_of_nhds.2.1
    have h2 : b < T (c s) := h
    linarith [hs.2]
  · have hF : ∀ s ∈ Ico (-((a + b) / 2)) (-a), c (-s) ∉ {x | T x < a} := fun s hs h => by
      have h1 : T (c (-s)) = -s := (hc (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩).1.self_of_nhds.2.1
      have h2 : T (c (-s)) < a := h
      linarith [hs.2]
    have hcd : ∀ s < -a, C.dual.CausalCurveOn ⊤ (fun s => c (-s)) (-((a + b) / 2)) s := fun s hs => by
      refine Causal.CurveOn.neg (r := C.le) (W := ⊤) (c := c) (a := -((a + b) / 2)) (b := s) ?_
      rw [neg_neg]
      exact hcau hc (by linarith) (by linarith)
    obtain ⟨x, hx⟩ := exists_limit (C := C.dual) hl.dual (hsd a).dual
      (Causal.Causality.dual_isCauchySurfaceOn.2 (hlev a)) (by linarith) hcd hF
    have h1 : Tendsto (fun s : ℝ => -s) (𝓝[>] a) (𝓝[<] (-a)) := tendsto_neg_nhdsGT
    exact ⟨x, (hx.comp h1).congr fun s => by simp only [Function.comp_apply, neg_neg]⟩

/-- **A curve of the field is `C^∞` at the regular points, with a time-like velocity.** -/
theorem IsCurveAt.contDiffAt (hZ : IsVertField A Z) {c : ℝ → M} {t : ℝ} (h : IsCurveAt A T Z c t) (hs : c t ∉ A.sing)
    {Γ : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ) (hc : c t ∈ Γ.source) :
    ContDiffAt ℝ ∞ (fun u => toC Γ (c u)) t ∧ IsFutureTimelike (Γ (c t)).space (deriv (fun u => toC Γ (c u)) t) := by
  have h0 := h.1.self_of_nhds
  refine ⟨?_, by rw [(h0.2.2 hs Γ hΓ hc).deriv]; exact hZ.timelike _ hs Γ hΓ hc⟩
  set U : Set (ℝ × 𝔼) := {p | (mk p.1 p.2 : AdSCover 2) ∈ Γ.target} with hU
  have hf : ContDiffOn ℝ ∞ (fun p => Z Γ (fromC Γ p)) U := fun p hp => by
    have h1 : fromC Γ p ∈ Γ.source := Γ.map_target hp
    have h2 := hZ.smooth _ (notMem_sing_of_chart hΓ h1) Γ hΓ h1
    rw [toC_fromC hp] at h2
    exact h2.contDiffWithinAt
  have h1 : ∀ᶠ u in 𝓝 t, HasVel A T Z c u ∧ c u ∈ Γ.source := h.1.and (h0.1.eventually (Γ.open_source.mem_nhds hc))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 h1
  rw [Real.ball_eq_Ioo] at hball
  have hin : ∀ u ∈ Icc (t - δ / 2) (t + δ / 2), HasVel A T Z c u ∧ c u ∈ Γ.source := fun u hu =>
    hball u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2 := ODE.contDiffOn_enat_Icc_of_hasDerivWithinAt (n := ⊤) (f := fun _ p => Z Γ (fromC Γ p)) (u := U)
    (α := fun u => toC Γ (c u)) (tmin := t - δ / 2) (tmax := t + δ / 2)
    (hf.comp contDiff_snd.contDiffOn fun q hq => hq.2)
    (fun u hu => by
      obtain ⟨k1, k2⟩ := hin u hu
      have := k1.2.2 (notMem_sing_of_chart hΓ k2) Γ hΓ k2
      simp only [fromC_toC k2]
      exact this.hasDerivWithinAt) fun u hu => mem_target_toC (hin u hu).2
  exact h2.contDiffAt (Icc_mem_nhds (by linarith) (by linarith))

end End

/-! ## 8. The flow of a `C^∞` field is `C^∞` in the initial point -/

section SmoothFlow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The derivative in the initial point, at a time `t ≥ 0`**: the solution `u` of the linearised equation. -/
theorem hasFDerivAt_flow_aux {f : E → E} {Df : E → E →L[ℝ] E} {φ : E → ℝ → E} {u : ℝ → E →L[ℝ] E} {x : E} {t : ℝ}
    {S : Set E} {K : ℝ≥0} (hK : 0 < K) (ht : 0 ≤ t)
    (h1 : ∀ᶠ x' in 𝓝 x, φ x' 0 = x' ∧ ∀ s ∈ Icc 0 t, φ x' s ∈ S ∧ HasDerivAt (φ x') (f (φ x' s)) s)
    (h2 : ∀ s ∈ Icc 0 t, ContinuousAt (fun q : E × ℝ => φ q.1 q.2) (x, s)) (h3 : LipschitzOnWith K f S)
    (h4 : ∀ y ∈ S, HasStrictFDerivAt f (Df y) y ∧ ‖Df y‖ ≤ K ∧ ContinuousAt Df y) (h5 : u 0 = ContinuousLinearMap.id ℝ E)
    (h6 : ∀ s ∈ Icc 0 t, HasDerivAt u ((Df (φ x s)).comp (u s)) s) : HasFDerivAt (fun x' => φ x' t) (u t) x := by
  obtain ⟨hx0, hx⟩ := h1.self_of_nhds
  have hK' : (0 : ℝ) < K := hK
  -- two solutions
  have hdist : ∀ᶠ x' in 𝓝 x, ∀ s ∈ Icc 0 t, ‖φ x' s - φ x s‖ ≤ Real.exp (K * t) * ‖x' - x‖ := by
    filter_upwards [h1] with x' ⟨h7, h8⟩ s hs
    have := dist_le_of_trajectories_ODE_of_mem (v := fun _ => f) (s := fun _ => S) (K := K) (f := φ x') (g := φ x)
      (a := 0) (b := t) (δ := ‖x' - x‖) (fun _ _ => h3)
      (fun s hs => (h8 s hs).2.continuousAt.continuousWithinAt) (fun s hs => (h8 s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => (h8 s (Ico_subset_Icc_self hs)).1)
      (fun s hs => (hx s hs).2.continuousAt.continuousWithinAt) (fun s hs => (hx s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => (hx s (Ico_subset_Icc_self hs)).1) (by rw [h7, hx0, dist_eq_norm]) s hs
    rw [dist_eq_norm, sub_zero, mul_comm] at this
    refine this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _))
    exact mul_le_mul_of_nonneg_left hs.2 hK'.le
  -- the remainder of `f`, uniformly along the solution
  have hrem : ∀ η > 0, ∀ᶠ x' in 𝓝 x, ∀ s ∈ Icc 0 t,
      ‖f (φ x' s) - f (φ x s) - Df (φ x s) (φ x' s - φ x s)‖ ≤ η * ‖φ x' s - φ x s‖ := by
    intro η hη
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun s₀ hs₀ => ?_
    obtain ⟨k1, -, k2⟩ := h4 _ (hx s₀ hs₀).1
    have c1 : Tendsto (fun q : E × ℝ => (φ q.1 q.2, φ x q.2)) (𝓝 (x, s₀)) (𝓝 (φ x s₀, φ x s₀)) := by
      have c2 : ContinuousAt (fun q : E × ℝ => φ x q.2) (x, s₀) :=
        ContinuousAt.comp (f := fun q : E × ℝ => q.2) (g := φ x) (hx s₀ hs₀).2.continuousAt continuous_snd.continuousAt
      exact (h2 s₀ hs₀).prodMk c2
    have e1 := c1.eventually (k1.isLittleO.def (half_pos hη))
    have e2 : ∀ᶠ q : E × ℝ in 𝓝 (x, s₀), ‖Df (φ x q.2) - Df (φ x s₀)‖ < η / 2 := by
      have c3 : ContinuousAt (fun q : E × ℝ => Df (φ x q.2)) (x, s₀) :=
        ContinuousAt.comp (f := fun q : E × ℝ => φ x q.2) (g := Df) k2
          (ContinuousAt.comp (f := fun q : E × ℝ => q.2) (g := φ x) (hx s₀ hs₀).2.continuousAt
            continuous_snd.continuousAt)
      have := c3.eventually (ball_mem_nhds _ (half_pos hη))
      simpa only [mem_ball, dist_eq_norm] using this
    filter_upwards [e1, e2] with q k3 k4
    set w := φ q.1 q.2 - φ x q.2 with hw
    have k5 : f (φ q.1 q.2) - f (φ x q.2) - Df (φ x q.2) w =
        (f (φ q.1 q.2) - f (φ x q.2) - Df (φ x s₀) w) - (Df (φ x q.2) - Df (φ x s₀)) w := by
      rw [sub_apply]; abel
    rw [k5]
    have k6 := (Df (φ x q.2) - Df (φ x s₀)).le_opNorm w
    have k7 := mul_le_mul_of_nonneg_right k4.le (norm_nonneg w)
    have k8 := norm_sub_le (f (φ q.1 q.2) - f (φ x q.2) - Df (φ x s₀) w) ((Df (φ x q.2) - Df (φ x s₀)) w)
    linarith
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set G := Real.exp (K * t) / K * (Real.exp (K * t) - 1) with hG
  have hG0 : 0 ≤ G := by
    have : 1 ≤ Real.exp (K * t) := Real.one_le_exp (by positivity)
    exact mul_nonneg (by positivity) (by linarith)
  set η := ε / (G + 1) with hη
  have hη0 : 0 < η := div_pos hε (by linarith)
  filter_upwards [hdist, hrem η hη0, h1] with x' k1 k2 ⟨k3, k4⟩
  have hgr := dist_le_of_approx_trajectories_ODE_of_mem (v := fun s z => Df (φ x (s)) z) (s := fun _ => univ) (K := K)
    (f := fun s => φ x' s - φ x s) (f' := fun s => f (φ x' s) - f (φ x s)) (g := fun s => u s (x' - x))
    (g' := fun s => Df (φ x s) (u s (x' - x))) (a := 0) (b := t) (δ := 0) (εf := η * (Real.exp (K * t) * ‖x' - x‖))
    (εg := 0)
    (fun s hs => ((Df (φ x s)).lipschitz.weaken (h4 _ (hx s (Ico_subset_Icc_self hs)).1).2.1).lipschitzOnWith)
    (fun s hs => ((k4 s hs).2.continuousAt.sub (hx s hs).2.continuousAt).continuousWithinAt)
    (fun s hs => ((k4 s (Ico_subset_Icc_self hs)).2.sub (hx s (Ico_subset_Icc_self hs)).2).hasDerivWithinAt)
    (fun s hs => by
      rw [dist_eq_norm]
      exact (k2 s (Ico_subset_Icc_self hs)).trans (mul_le_mul_of_nonneg_left (k1 s (Ico_subset_Icc_self hs)) hη0.le))
    (fun _ _ => trivial)
    (fun s hs => ((h6 s hs).continuousAt.clm_apply continuousAt_const).continuousWithinAt)
    (fun s hs => by
      have := (h6 s (Ico_subset_Icc_self hs)).clm_apply (hasDerivAt_const s (x' - x))
      simpa using this.hasDerivWithinAt)
    (fun s _ => by rw [dist_self]) (fun _ _ => trivial)
    (by simp only [k3, hx0, h5, ContinuousLinearMap.id_apply, dist_self]; exact le_rfl) t ⟨ht, le_rfl⟩
  rw [dist_eq_norm, gronwallBound_of_K_ne_0 hK'.ne', sub_zero] at hgr
  simp only [zero_mul, zero_add, add_zero] at hgr
  refine hgr.trans ?_
  have e1 : η * (Real.exp (K * t) * ‖x' - x‖) / K * (Real.exp (K * t) - 1) = η * G * ‖x' - x‖ := by
    rw [hG]; field_simp
  rw [e1]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

/-- **`φ` is the flow of `f` near `(x₀, 0)`.** -/
def IsLocFlow (f : E → E) (φ : E × ℝ → E) (x₀ : E) : Prop :=
  ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), φ (q.1, 0) = q.1 ∧ ContinuousAt φ q ∧ HasDerivAt (fun t => φ (q.1, t)) (f (φ q)) q.2

theorem exists_isLocFlow [CompleteSpace E] {f : E → E} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) : ∃ φ, IsLocFlow f φ x₀ := by
  obtain ⟨ε, hε, a, r, L, K, hr, hPL⟩ := IsPicardLindelof.of_contDiffAt_one hf
  obtain ⟨α, hα, hαc⟩ := (hPL 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨α, ?_⟩
  have h1 : ball x₀ r ×ˢ Ioo (0 - ε) (0 + ε) ∈ 𝓝 (x₀, (0 : ℝ)) :=
    prod_mem_nhds (ball_mem_nhds _ hr) (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [h1] with q hq
  obtain ⟨h2, h3⟩ := hα q.1 (ball_subset_closedBall hq.1)
  have h4 : Icc (0 - ε) (0 + ε) ∈ 𝓝 q.2 := Icc_mem_nhds hq.2.1 hq.2.2
  exact ⟨h2, hαc.continuousAt (prod_mem_nhds (mem_of_superset (isOpen_ball.mem_nhds hq.1) ball_subset_closedBall) h4),
    (h3 q.2 (Ioo_subset_Icc_self hq.2)).hasDerivAt h4⟩

theorem IsLocFlow.unique {f : E → E} {φ ψ : E × ℝ → E} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) (h : IsLocFlow f φ x₀)
    (h' : IsLocFlow f ψ x₀) : φ =ᶠ[𝓝 (x₀, 0)] ψ := by
  obtain ⟨K, S, hS, hL⟩ := hf.exists_lipschitzOnWith
  have h1 : ∀ {φ : E × ℝ → E}, IsLocFlow f φ x₀ → ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), φ q ∈ S := fun {φ} h =>
    h.self_of_nhds.2.1.eventually (by rw [h.self_of_nhds.1]; exact hS)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 ((h.and (h1 h)).and (h'.and (h1 h')))
  filter_upwards [ball_mem_nhds _ hδ] with q hq
  have hq' : dist q.1 x₀ < δ ∧ |q.2| < δ := by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs] at hq; exact hq
  have hin : ∀ t ∈ Ioo (-δ) δ, (q.1, t) ∈ ball (x₀, (0 : ℝ)) δ := fun t ht => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]; exact ⟨hq'.1, abs_lt.2 ht⟩
  have h0 : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨by linarith, hδ⟩
  exact ODE_solution_unique_of_mem_Ioo (v := fun _ => f) (s := fun _ => S) (K := K) (fun _ _ => hL) h0
    (fun t ht => ⟨(hb _ (hin t ht)).1.1.2.2, (hb _ (hin t ht)).1.2⟩)
    (fun t ht => ⟨(hb _ (hin t ht)).2.1.2.2, (hb _ (hin t ht)).2.2⟩)
    (((hb _ (hin 0 h0)).1.1.1).trans ((hb _ (hin 0 h0)).2.1.1).symm) (abs_lt.1 hq'.2)

/-- The field on the points and the frames. -/
def frameField (f : E → E) (p : E × (E →L[ℝ] E)) : E × (E →L[ℝ] E) := (f p.1, (fderiv ℝ f p.1).comp p.2)

/-- **The flow on the frames gives the differential of the flow.** -/
theorem IsLocFlow.hasFDerivAt {f : E → E} {Φ : (E × (E →L[ℝ] E)) × ℝ → E × (E →L[ℝ] E)} {x₀ : E}
    (hf : ContDiffAt ℝ ∞ f x₀) (h : IsLocFlow (frameField f) Φ (x₀, ContinuousLinearMap.id ℝ E)) :
    IsLocFlow f (fun q => (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1) x₀ ∧
    ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), HasFDerivAt (fun q : E × ℝ => (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1)
      (((Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).2).coprod
        (ContinuousLinearMap.toSpanSingleton ℝ (f (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1))) q := by
  set I := ContinuousLinearMap.id ℝ E with hI
  set ι : E × ℝ → (E × (E →L[ℝ] E)) × ℝ := fun q => ((q.1, I), q.2) with hι
  have hιc : Continuous ι := by fun_prop
  set φ : E → ℝ → E := fun x t => (Φ ((x, I), t)).1 with hφ
  set u : E → ℝ → E →L[ℝ] E := fun x t => (Φ ((x, I), t)).2 with hu
  have h1 : ∀ᶠ q : E × ℝ in 𝓝 (x₀, 0), Φ (ι (q.1, 0)) = (q.1, I) ∧ ContinuousAt Φ (ι q) ∧
      HasDerivAt (fun t => Φ ((q.1, I), t)) (frameField f (Φ (ι q))) q.2 :=
    (hιc.continuousAt (x := (x₀, (0 : ℝ)))).eventually h
  have hcΦ : ∀ q : E × ℝ, ContinuousAt Φ (ι q) → ContinuousAt (fun q => Φ (ι q)) q := fun q hq =>
    ContinuousAt.comp (f := ι) hq hιc.continuousAt
  have h2 : ∀ q : E × ℝ, HasDerivAt (fun t => Φ ((q.1, I), t)) (frameField f (Φ (ι q))) q.2 →
      HasDerivAt (φ q.1) (f (φ q.1 q.2)) q.2 ∧ HasDerivAt (u q.1) ((fderiv ℝ f (φ q.1 q.2)).comp (u q.1 q.2)) q.2 :=
    fun q hq => ⟨(ContinuousLinearMap.fst ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt _ hq,
      (ContinuousLinearMap.snd ℝ E (E →L[ℝ] E)).hasFDerivAt.comp_hasDerivAt _ hq⟩
  have hflow : IsLocFlow f (fun q => (Φ ((q.1, I), q.2)).1) x₀ := by
    filter_upwards [h1] with q ⟨k1, k2, k3⟩
    exact ⟨congrArg Prod.fst k1, continuous_fst.continuousAt.comp (hcΦ q k2), (h2 q k3).1⟩
  refine ⟨hflow, ?_⟩
  -- a good neighbourhood
  have hf1 : ContDiffAt ℝ 1 f x₀ := hf.of_le (by simp)
  obtain ⟨K₀, S₀, hS₀, hL₀⟩ := hf1.exists_lipschitzOnWith
  have hDc : ContinuousAt (fderiv ℝ f) x₀ := (hf.fderiv_right (m := 0) (by simp)).continuousAt
  have hbd : ∀ᶠ y in 𝓝 x₀, ‖fderiv ℝ f y‖ < ‖fderiv ℝ f x₀‖ + 1 :=
    hDc.norm.eventually (gt_mem_nhds (lt_add_one _))
  have hstr : ∀ᶠ y in 𝓝 x₀, HasStrictFDerivAt f (fderiv ℝ f y) y ∧ ContinuousAt (fderiv ℝ f) y := by
    filter_upwards [hf1.eventually (by simp)] with y hy
    exact ⟨hy.hasStrictFDerivAt one_ne_zero, (hy.fderiv_right (m := 0) (by simp)).continuousAt⟩
  set K : ℝ≥0 := max K₀ ⟨‖fderiv ℝ f x₀‖ + 1, by positivity⟩ with hK
  have hKpos : 0 < K := lt_of_lt_of_le (show (0 : ℝ) < ‖fderiv ℝ f x₀‖ + 1 by positivity) (le_max_right K₀ _)
  set S : Set E := S₀ ∩ {y | ‖fderiv ℝ f y‖ < ‖fderiv ℝ f x₀‖ + 1 ∧ HasStrictFDerivAt f (fderiv ℝ f y) y ∧
    ContinuousAt (fderiv ℝ f) y} with hS
  have hSn : S ∈ 𝓝 x₀ := inter_mem hS₀ (hbd.and hstr)
  have hSL : LipschitzOnWith K f S := (hL₀.mono inter_subset_left).weaken (le_max_left _ _)
  have hSD : ∀ y ∈ S, HasStrictFDerivAt f (fderiv ℝ f y) y ∧ ‖fderiv ℝ f y‖ ≤ K ∧ ContinuousAt (fderiv ℝ f) y :=
    fun y hy => ⟨hy.2.2.1, hy.2.1.le.trans (le_max_right (K₀ : ℝ) _), hy.2.2.2⟩
  have hS2 : ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), φ q.1 q.2 ∈ S := by
    have := hflow.self_of_nhds
    exact this.2.1.eventually (by rw [this.1]; exact hSn)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff_ball.1 (h1.and hS2)
  have hin : ∀ x t, dist x x₀ < δ → |t| < δ → (x, t) ∈ ball (x₀, (0 : ℝ)) δ := fun x t h1 h2 => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs]; exact ⟨h1, h2⟩
  -- the derivative in the point
  have hpart : ∀ x t, dist x x₀ < δ → |t| < δ → HasFDerivAt (fun x' => φ x' t) (u x t) x := by
    intro x t hx ht
    have hxn : ∀ᶠ x' in 𝓝 x, dist x' x₀ < δ := isOpen_ball.mem_nhds hx
    rcases le_total 0 t with h0 | h0
    · refine hasFDerivAt_flow_aux (f := f) (Df := fderiv ℝ f) (φ := φ) (u := u x) hKpos h0 ?_ (fun s hs => ?_) hSL hSD ?_
        fun s hs => ?_
      · filter_upwards [hxn] with x' hx'
        refine ⟨congrArg Prod.fst (hb _ (hin x' 0 hx' (by rw [abs_zero]; exact hδ))).1.1, fun s hs => ?_⟩
        have hs' : |s| < δ := by rw [abs_of_nonneg hs.1]; rw [abs_of_nonneg h0] at ht; linarith [hs.2]
        obtain ⟨⟨-, -, k1⟩, k2⟩ := hb _ (hin x' s hx' hs')
        exact ⟨k2, (h2 (x', s) k1).1⟩
      · have hs' : |s| < δ := by rw [abs_of_nonneg hs.1]; rw [abs_of_nonneg h0] at ht; linarith [hs.2]
        exact continuous_fst.continuousAt.comp (hcΦ (x, s) (hb _ (hin x s hx hs')).1.2.1)
      · exact congrArg Prod.snd (hb _ (hin x 0 hx (by rw [abs_zero]; exact hδ))).1.1
      · have hs' : |s| < δ := by rw [abs_of_nonneg hs.1]; rw [abs_of_nonneg h0] at ht; linarith [hs.2]
        exact (h2 (x, s) (hb _ (hin x s hx hs')).1.2.2).2
    · have key := hasFDerivAt_flow_aux (f := fun y => -f y) (Df := fun y => -fderiv ℝ f y) (φ := fun x s => φ x (-s))
        (u := fun s => u x (-s)) (x := x) (t := -t) (S := S) hKpos (by linarith) ?_ (fun s hs => ?_) ?_ ?_ ?_ fun s hs => ?_
      · simpa only [neg_neg] using key
      · filter_upwards [hxn] with x' hx'
        refine ⟨by simp only [neg_zero]; exact congrArg Prod.fst (hb _ (hin x' 0 hx' (by rw [abs_zero]; exact hδ))).1.1,
          fun s hs => ?_⟩
        have hs' : |(-s)| < δ := by rw [abs_neg, abs_of_nonneg hs.1]; rw [abs_of_nonpos h0] at ht; linarith [hs.2]
        obtain ⟨⟨-, -, k1⟩, k2⟩ := hb _ (hin x' (-s) hx' hs')
        refine ⟨k2, ?_⟩
        have := ((h2 (x', -s) k1).1).scomp s (hasDerivAt_neg s)
        rwa [neg_one_smul] at this
      · have hs' : |(-s)| < δ := by rw [abs_neg, abs_of_nonneg hs.1]; rw [abs_of_nonpos h0] at ht; linarith [hs.2]
        exact ContinuousAt.comp (f := fun q : E × ℝ => (q.1, -q.2)) (x := (x, s))
          (continuous_fst.continuousAt.comp (hcΦ (x, -s) (hb _ (hin x (-s) hx hs')).1.2.1)) (by fun_prop)
      · exact hSL.neg
      · exact fun y hy => ⟨(hSD y hy).1.neg, by rw [norm_neg]; exact (hSD y hy).2.1, (hSD y hy).2.2.neg⟩
      · simp only [neg_zero]; exact congrArg Prod.snd (hb _ (hin x 0 hx (by rw [abs_zero]; exact hδ))).1.1
      · have hs' : |(-s)| < δ := by rw [abs_neg, abs_of_nonneg hs.1]; rw [abs_of_nonpos h0] at ht; linarith [hs.2]
        have := ((h2 (x, -s) (hb _ (hin x (-s) hx hs')).1.2.2).2).scomp s (hasDerivAt_neg s)
        rw [neg_one_smul] at this
        rwa [ContinuousLinearMap.neg_comp]
  -- the joint derivative
  filter_upwards [isOpen_ball.mem_nhds (mem_ball_self (x := (x₀, (0 : ℝ))) hδ)] with q hq
  have hsplit : ∀ q ∈ ball (x₀, (0 : ℝ)) δ, dist q.1 x₀ < δ ∧ |q.2| < δ := fun q hq => by
    rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, Real.norm_eq_abs] at hq; exact hq
  have hqn := isOpen_ball.mem_nhds hq
  have hc := hcΦ q (hb q hq).1.2.1
  have hfc : ContinuousAt f (φ q.1 q.2) := (hSD _ (hb q hq).2).1.hasFDerivAt.continuousAt
  have hc1 : ContinuousAt (fun q : E × ℝ => φ q.1 q.2) q := continuous_fst.continuousAt.comp hc
  refine (hasStrictFDerivAt_uncurry_coprod (f := φ) (f₁ := u)
    (f₂ := fun x t => ContinuousLinearMap.toSpanSingleton ℝ (f (φ x t))) (u := q) ?_ ?_ ?_ ?_).hasFDerivAt
  · filter_upwards [hqn] with v hv
    exact hpart v.1 v.2 (hsplit v hv).1 (hsplit v hv).2
  · filter_upwards [hqn] with v hv
    exact ((h2 v (hb v hv).1.2.2).1).hasFDerivAt
  · exact continuous_snd.continuousAt.comp hc
  · have h7 : Continuous fun e : E => ContinuousLinearMap.toSpanSingleton ℝ e :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous
    exact h7.continuousAt.comp (ContinuousAt.comp (f := fun q : E × ℝ => φ q.1 q.2) (g := f) hfc hc1)

theorem contDiffAt_frameField {f : E → E} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀) (B : E →L[ℝ] E) :
    ContDiffAt ℝ ∞ (frameField f) (x₀, B) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × (E →L[ℝ] E) => f p.1) (x₀, B) := hf.comp _ contDiffAt_fst
  have h2 : ContDiffAt ℝ ∞ (fun p : E × (E →L[ℝ] E) => fderiv ℝ f p.1) (x₀, B) :=
    ContDiffAt.comp (f := fun p : E × (E →L[ℝ] E) => p.1) (g := fderiv ℝ f) _
      (hf.fderiv_right (m := ∞) (by simp)) contDiffAt_fst
  exact h1.prodMk (h2.clm_comp contDiffAt_snd)

theorem exists_isLocFlow_contDiffAt (n : ℕ) : ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (x₀ : E), ContDiffAt ℝ ∞ f x₀ → ∃ φ, IsLocFlow f φ x₀ ∧ ContDiffAt ℝ n φ (x₀, 0) := by
  induction n with
  | zero =>
    intro E _ _ _ f x₀ hf
    obtain ⟨φ, hφ⟩ := exists_isLocFlow (hf.of_le (by simp))
    exact ⟨φ, hφ, contDiffAt_zero.2 ⟨_, hφ, fun q hq => hq.2.1.continuousWithinAt⟩⟩
  | succ n ih =>
    intro E _ _ _ f x₀ hf
    obtain ⟨Φ, h1, h2⟩ := ih (E × (E →L[ℝ] E)) (frameField f) (x₀, ContinuousLinearMap.id ℝ E) (contDiffAt_frameField hf _)
    obtain ⟨h3, h4⟩ := h1.hasFDerivAt hf
    refine ⟨_, h3, ?_⟩
    have h5 : ContDiffAt ℝ n (fun q : E × ℝ => Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)) (x₀, 0) :=
      ContDiffAt.comp (f := fun q : E × ℝ => ((q.1, ContinuousLinearMap.id ℝ E), q.2)) _ h2
        ((contDiffAt_fst.prodMk contDiffAt_const).prodMk contDiffAt_snd)
    have h6 : ContDiffAt ℝ n (fun q : E × ℝ => f (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1) (x₀, 0) := by
      refine ContDiffAt.comp (f := fun q : E × ℝ => (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1) (g := f) _ ?_ h5.fst
      have h8 : (Φ ((x₀, ContinuousLinearMap.id ℝ E), 0)).1 = x₀ := h3.self_of_nhds.1
      show ContDiffAt ℝ n f (Φ ((x₀, ContinuousLinearMap.id ℝ E), 0)).1
      rw [h8]
      exact hf.of_le (by exact_mod_cast le_top)
    refine contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨_, h4, fun q hq => hq⟩, ?_⟩
    have h7 : ContDiffAt ℝ n (fun q : E × ℝ => ContinuousLinearMap.toSpanSingleton ℝ
        (f (Φ ((q.1, ContinuousLinearMap.id ℝ E), q.2)).1)) (x₀, 0) :=
      (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.contDiffAt.comp _ h6
    simp only [← ContinuousLinearMap.comp_fst_add_comp_snd]
    exact (h5.snd.clm_comp contDiffAt_const).add (h7.clm_comp contDiffAt_const)

/-- **The flow of a `C^∞` field is `C^∞`**, in the initial point and the time. -/
theorem IsLocFlow.contDiffAt [CompleteSpace E] {f : E → E} {φ : E × ℝ → E} {x₀ : E} (hf : ContDiffAt ℝ ∞ f x₀)
    (h : IsLocFlow f φ x₀) (n : ℕ) : ContDiffAt ℝ n φ (x₀, 0) := by
  obtain ⟨ψ, h1, h2⟩ := exists_isLocFlow_contDiffAt n E f x₀ hf
  exact h2.congr_of_eventuallyEq (h.unique (hf.of_le (by simp)) h1)

end SmoothFlow

/-! ## 9. The splitting -/

section Splitting

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : M → ℝ} {Z : OpenPartialHomeomorph M (AdSCover 2) → M → ℝ × 𝔼}

/-- **`F : M → S × ℝ` is a splitting along time-like lines**, `S = T⁻¹(0)`: the second coordinate is `T`, the first
is the identity on `S`; each vertical line `F⁻¹({σ} × ℝ)` is an inextensible chronological curve; it is a singular
line, a whole component of the singular set, if `σ` is singular; if not it is in the regular part, `C^∞`, with a
time-like velocity in every chart; `F` is a `C^∞` diffeomorphism off the lines, in the sense that
`(x, t) ↦ F⁻¹(pr₁ F(x), t)` is `C^∞` there (`t = 0`: the projection; `x ∈ S`: the inverse). -/
structure IsSplitting (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : M → ℝ)
    (F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ) : Prop where
  time : ∀ x, (F x).2 = T x
  base : ∀ σ : (T ⁻¹' {0} : Set M), F.symm (σ, 0) = σ
  inextensible : ∀ σ, C.Inextensible ⊤ univ fun t => F.symm (σ, t)
  chronal : ∀ σ a b, C.ChronalCurveOn ⊤ (fun t => F.symm (σ, t)) a b
  sing_iff : ∀ σ t, F.symm (σ, t) ∈ A.sing ↔ (σ : M) ∈ A.sing
  line : ∀ σ : (T ⁻¹' {0} : Set M), (σ : M) ∈ A.sing →
    range (fun t => F.symm (σ, t)) = connectedComponentIn A.sing σ
  timelike : ∀ σ t, F.symm (σ, t) ∉ A.sing → ∀ Γ : OpenPartialHomeomorph M (AdSCover 2),
    A.IsIso adsCoverStructure Γ → F.symm (σ, t) ∈ Γ.source →
      ContDiffAt ℝ ∞ (fun u => toC Γ (F.symm (σ, u))) t ∧
        IsFutureTimelike (Γ (F.symm (σ, t))).space (deriv (fun u => toC Γ (F.symm (σ, u))) t)
  smooth : ∀ x t, x ∉ A.sing → ∀ Γ Γ' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ →
    A.IsIso adsCoverStructure Γ' → x ∈ Γ.source → F.symm ((F x).1, t) ∈ Γ'.source →
      ContDiffAt ℝ ∞ (fun q : (ℝ × 𝔼) × ℝ => toC Γ' (F.symm ((F (fromC Γ q.1)).1, q.2))) (toC Γ x, t)

theorem tendsto_fromC {Γ : OpenPartialHomeomorph M (AdSCover 2)} {z : M} (hz : z ∈ Γ.source) :
    Tendsto (fromC Γ) (𝓝 (toC Γ z)) (𝓝 z) := by
  have := continuousAt_fromC (mem_target_toC hz)
  rwa [ContinuousAt, fromC_toC hz] at this

/-- The flow `Θ`, parametrised by the difference of the times, read in a chart. -/
def flowIn (T : M → ℝ) (Θ : M → ℝ → M) (Γ : OpenPartialHomeomorph M (AdSCover 2)) (q : (ℝ × 𝔼) × ℝ) : ℝ × 𝔼 :=
  toC Γ (Θ (fromC Γ q.1) (T (fromC Γ q.1) + q.2))

/-- Near `(z, 0)` it is `C^∞`: it is the flow of the field. -/
theorem contDiffAt_flowIn (hZ : IsVertField A Z) (hTcont : Continuous T) {Θ : M → ℝ → M}
    (hΘc : Continuous fun q : M × ℝ => Θ q.1 q.2) (hΘ0 : ∀ y, Θ y (T y) = y)
    (h3 : ∀ y s, IsCurveAt A T Z (Θ y) s) {Γ : OpenPartialHomeomorph M (AdSCover 2)}
    (hΓ : A.IsIso adsCoverStructure Γ) {z : M} (hz : z ∈ Γ.source) (n : ℕ) :
    ContDiffAt ℝ n (flowIn T Θ Γ) (toC Γ z, 0) := by
  have hzs := notMem_sing_of_chart hΓ hz
  refine IsLocFlow.contDiffAt (f := fun p => Z Γ (fromC Γ p)) (hZ.smooth z hzs Γ hΓ hz) ?_ n
  have g1 : ContinuousAt (fun q : (ℝ × 𝔼) × ℝ => Θ (fromC Γ q.1) (T (fromC Γ q.1) + q.2)) (toC Γ z, 0) := by
    have g2 : ContinuousAt (fun q : (ℝ × 𝔼) × ℝ => fromC Γ q.1) (toC Γ z, 0) :=
      ContinuousAt.comp (f := fun q : (ℝ × 𝔼) × ℝ => q.1) (g := fromC Γ) (continuousAt_fromC (mem_target_toC hz))
        continuous_fst.continuousAt
    exact hΘc.continuousAt.comp (g2.prodMk ((hTcont.continuousAt.comp g2).add continuous_snd.continuousAt))
  have g3 : ∀ᶠ q : (ℝ × 𝔼) × ℝ in 𝓝 (toC Γ z, 0), (mk q.1.1 q.1.2 : AdSCover 2) ∈ Γ.target :=
    continuous_fst.continuousAt.eventually ((isOpen_target_coords Γ).mem_nhds (mem_target_toC hz))
  have g4 : ∀ᶠ q : (ℝ × 𝔼) × ℝ in 𝓝 (toC Γ z, 0), Θ (fromC Γ q.1) (T (fromC Γ q.1) + q.2) ∈ Γ.source := by
    refine g1.eventually (Γ.open_source.mem_nhds ?_)
    show Θ (fromC Γ (toC Γ z)) (T (fromC Γ (toC Γ z)) + 0) ∈ Γ.source
    rw [fromC_toC hz, add_zero, hΘ0]; exact hz
  filter_upwards [g3, g4] with q k1 k2
  refine ⟨?_, ?_, ?_⟩
  · show toC Γ (Θ (fromC Γ q.1) (T (fromC Γ q.1) + 0)) = q.1
    rw [add_zero, hΘ0, toC_fromC k1]
  · have g2 : ContinuousAt (fun q : (ℝ × 𝔼) × ℝ => fromC Γ q.1) q :=
      ContinuousAt.comp (f := fun q : (ℝ × 𝔼) × ℝ => q.1) (g := fromC Γ) (continuousAt_fromC k1)
        continuous_fst.continuousAt
    exact ContinuousAt.comp (g := toC Γ) (continuousAt_toC k2)
      (hΘc.continuousAt.comp (g2.prodMk ((hTcont.continuousAt.comp g2).add continuous_snd.continuousAt)))
  · have k3 := (h3 (fromC Γ q.1) (T (fromC Γ q.1) + q.2)).1.self_of_nhds.2.2 (notMem_sing_of_chart hΓ k2) Γ hΓ k2
    have k4 := k3.scomp q.2 ((hasDerivAt_id q.2).const_add (T (fromC Γ q.1)))
    rw [one_smul] at k4
    show HasDerivAt (fun t => toC Γ (Θ (fromC Γ q.1) (T (fromC Γ q.1) + t))) (Z Γ (fromC Γ (toC Γ _))) q.2
    rw [fromC_toC k2]
    exact k4

/-- The smoothness of `(x, t) ↦ Θ x t` does not depend on the charts. -/
theorem contDiffAt_flow_chart {Θ : M → ℝ → M} (hΘc : Continuous fun q : M × ℝ => Θ q.1 q.2) {x : M}
    {n : ℕ} {s : ℝ} {Γ₁ Γ₁' : OpenPartialHomeomorph M (AdSCover 2)} (i1 : A.IsIso adsCoverStructure Γ₁)
    (i1' : A.IsIso adsCoverStructure Γ₁') (m1 : x ∈ Γ₁.source) (m1' : Θ x s ∈ Γ₁'.source)
    (h : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => toC Γ₁' (Θ (fromC Γ₁ q.1) q.2)) (toC Γ₁ x, s))
    {Γ₂ Γ₂' : OpenPartialHomeomorph M (AdSCover 2)} (i2 : A.IsIso adsCoverStructure Γ₂)
    (i2' : A.IsIso adsCoverStructure Γ₂') (m2 : x ∈ Γ₂.source) (m2' : Θ x s ∈ Γ₂'.source) :
    ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => toC Γ₂' (Θ (fromC Γ₂ q.1) q.2)) (toC Γ₂ x, s) := by
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have e1 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => (trans Γ₂ Γ₁ q.1, q.2)) (toC Γ₂ x, s) :=
    (((trans_spec i2 i1 m2 m1).1.of_le hn).comp (toC Γ₂ x, s) contDiffAt_fst).prodMk contDiffAt_snd
  have e2 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => toC Γ₁' (Θ (fromC Γ₁ (trans Γ₂ Γ₁ q.1)) q.2)) (toC Γ₂ x, s) := by
    refine ContDiffAt.comp (f := fun q : (ℝ × 𝔼) × ℝ => (trans Γ₂ Γ₁ q.1, q.2))
      (g := fun q : (ℝ × 𝔼) × ℝ => toC Γ₁' (Θ (fromC Γ₁ q.1) q.2)) (toC Γ₂ x, s) ?_ e1
    show ContDiffAt ℝ n _ (trans Γ₂ Γ₁ (toC Γ₂ x), s)
    rw [trans_toC m2]; exact h
  have e3 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => trans Γ₁' Γ₂' (toC Γ₁' (Θ (fromC Γ₁ (trans Γ₂ Γ₁ q.1)) q.2)))
      (toC Γ₂ x, s) := by
    refine ContDiffAt.comp (g := trans Γ₁' Γ₂') _ ?_ e2
    show ContDiffAt ℝ n _ (toC Γ₁' (Θ (fromC Γ₁ (trans Γ₂ Γ₁ (toC Γ₂ x))) s))
    rw [trans_toC m2, fromC_toC m1]
    exact (trans_spec i1' i2' m1' m2').1.of_le hn
  refine e3.congr_of_eventuallyEq ?_
  have g2 : Tendsto (fun q : (ℝ × 𝔼) × ℝ => fromC Γ₂ q.1) (𝓝 (toC Γ₂ x, s)) (𝓝 x) :=
    (tendsto_fromC m2).comp continuous_fst.continuousAt
  have g3 : Tendsto (fun q : (ℝ × 𝔼) × ℝ => Θ (fromC Γ₂ q.1) q.2) (𝓝 (toC Γ₂ x, s)) (𝓝 (Θ x s)) :=
    (hΘc.tendsto (x, s)).comp (g2.prodMk_nhds continuous_snd.continuousAt)
  filter_upwards [g2.eventually (Γ₁.open_source.mem_nhds m1), g3.eventually (Γ₁'.open_source.mem_nhds m1')] with q k1 k2
  show _ = toC Γ₂' (fromC Γ₁' (toC Γ₁' (Θ (fromC Γ₁ (toC Γ₁ (fromC Γ₂ q.1))) q.2)))
  rw [fromC_toC k1, fromC_toC k2]

/-- **The splitting along the curves of a field is `C^∞` off the lines.** -/
theorem contDiffAt_splitting (hZ : IsVertField A Z) (hTs : IsSmoothOffLines A T)
    {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (h1 : ∀ x, (F x).2 = T x)
    (h3 : ∀ (σ : (T ⁻¹' {0} : Set M)) s, IsCurveAt A T Z (fun s => F.symm (σ, s)) s)
    (hsing : ∀ (σ : (T ⁻¹' {0} : Set M)) t, F.symm (σ, t) ∈ A.sing ↔ (σ : M) ∈ A.sing) {x : M} (hx : x ∉ A.sing) (t : ℝ)
    {Γ Γ' : OpenPartialHomeomorph M (AdSCover 2)} (hΓ : A.IsIso adsCoverStructure Γ)
    (hΓ' : A.IsIso adsCoverStructure Γ') (hxΓ : x ∈ Γ.source) (hxΓ' : F.symm ((F x).1, t) ∈ Γ'.source) :
    ContDiffAt ℝ ∞ (fun q : (ℝ × 𝔼) × ℝ => toC Γ' (F.symm ((F (fromC Γ q.1)).1, q.2))) (toC Γ x, t) := by
  set Θ : M → ℝ → M := fun y s => F.symm ((F y).1, s) with hΘ
  have hΘc : Continuous fun q : M × ℝ => Θ q.1 q.2 :=
    F.symm.continuous.comp ((continuous_fst.comp (F.continuous.comp continuous_fst)).prodMk continuous_snd)
  have hΘ0 : ∀ y, Θ y (T y) = y := fun y => by
    show F.symm ((F y).1, T y) = y; rw [← h1]; exact F.symm_apply_apply y
  have hTΘ : ∀ y s, T (Θ y s) = s := fun y s => by rw [← h1, hΘ]; simp only [F.apply_symm_apply]
  have hflow : ∀ y s, Θ (Θ y s) = Θ y := fun y s => by simp only [hΘ, F.apply_symm_apply]
  have hreg : ∀ y ∉ A.sing, ∀ s, Θ y s ∉ A.sing := fun y hy s h => hy (by
    have := (hsing (F y).1 (F y).2).2 ((hsing _ _).1 h)
    rwa [show F.symm ((F y).1, (F y).2) = y from F.symm_apply_apply y] at this)
  have hTcont : Continuous T := by
    have : T = fun x => (F x).2 := funext fun x => (h1 x).symm
    rw [this]; exact continuous_snd.comp F.continuous
  have hloc := fun (Γ : OpenPartialHomeomorph M (AdSCover 2)) (hΓ : A.IsIso adsCoverStructure Γ) (z : M)
    (hz : z ∈ Γ.source) (n : ℕ) => contDiffAt_flowIn hZ hTcont hΘc hΘ0 (fun y s => h3 (F y).1 s) hΓ hz n
  refine contDiffAt_infty.2 fun n => ?_
  have hn : ((n : ℕ∞) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  set G : Set ℝ := {s | ∀ Γ₁' : OpenPartialHomeomorph M (AdSCover 2), A.IsIso adsCoverStructure Γ₁' → Θ x s ∈ Γ₁'.source →
    ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => toC Γ₁' (Θ (fromC Γ q.1) q.2)) (toC Γ x, s)} with hG
  -- one step
  have key : ∀ s₁, ∃ ε > 0, ∀ s ∈ Ioo (s₁ - ε) (s₁ + ε), s ∈ G → ∀ t ∈ Ioo (s₁ - ε) (s₁ + ε), t ∈ G := by
    intro s₁
    obtain ⟨Γ₁, hz, -, hΓ₁⟩ := exists_isIso_adsCover (hreg x hx s₁)
    have e1 := (hloc Γ₁ hΓ₁ _ hz n).eventually (by simp)
    have hcur : Continuous fun s => Θ x s := hΘc.comp (by fun_prop : Continuous fun s : ℝ => (x, s))
    -- `(s, t) ↦ (Θ x s, t − s)`
    have e2 : ContinuousAt (fun r : ℝ × ℝ => (toC Γ₁ (Θ x r.1), r.2 - r.1)) (s₁, s₁) :=
      (ContinuousAt.comp (f := fun r : ℝ × ℝ => Θ x r.1) (g := toC Γ₁) (continuousAt_toC hz)
        (hcur.comp continuous_fst).continuousAt).prodMk (by fun_prop)
    have e3 : ∀ᶠ r : ℝ × ℝ in 𝓝 (s₁, s₁), ContDiffAt ℝ n (flowIn T Θ Γ₁) (toC Γ₁ (Θ x r.1), r.2 - r.1) ∧
        Θ x r.1 ∈ Γ₁.source ∧ Θ x r.2 ∈ Γ₁.source := by
      refine (e2.eventually (by simpa only [sub_self] using e1)).and ?_
      exact ((((hcur.comp continuous_fst).tendsto (s₁, s₁)).eventually (Γ₁.open_source.mem_nhds hz))).and
        (((hcur.comp continuous_snd).tendsto (s₁, s₁)).eventually (Γ₁.open_source.mem_nhds hz))
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 e3
    refine ⟨ε, hε, fun s hs hsG t ht => ?_⟩
    obtain ⟨k1, k2, k3⟩ := hb (s, t) (by
      rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
      exact ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩)
    intro Γ₁' hΓ₁' ht'
    refine contDiffAt_flow_chart hΘc hΓ hΓ₁ hxΓ k3 ?_ hΓ hΓ₁' hxΓ ht'
    have k4 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => (toC Γ₁ (Θ (fromC Γ q.1) s), q.2 - s)) (toC Γ x, t) :=
      (ContDiffAt.comp (f := fun q : (ℝ × 𝔼) × ℝ => (q.1, s))
        (g := fun q : (ℝ × 𝔼) × ℝ => toC Γ₁ (Θ (fromC Γ q.1) q.2)) (toC Γ x, t) (hsG Γ₁ hΓ₁ k2)
        (contDiffAt_fst.prodMk contDiffAt_const)).prodMk (contDiffAt_snd.sub contDiffAt_const)
    have k5 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => flowIn T Θ Γ₁ (toC Γ₁ (Θ (fromC Γ q.1) s), q.2 - s)) (toC Γ x, t) := by
      refine ContDiffAt.comp (g := flowIn T Θ Γ₁) _ ?_ k4
      show ContDiffAt ℝ n _ (toC Γ₁ (Θ (fromC Γ (toC Γ x)) s), t - s)
      rw [fromC_toC hxΓ]; exact k1
    refine k5.congr_of_eventuallyEq ?_
    have g3 : Tendsto (fun q : (ℝ × 𝔼) × ℝ => Θ (fromC Γ q.1) s) (𝓝 (toC Γ x, t)) (𝓝 (Θ x s)) :=
      (hΘc.tendsto (x, s)).comp (((tendsto_fromC hxΓ).comp (continuous_fst.tendsto (toC Γ x, t))).prodMk_nhds tendsto_const_nhds)
    filter_upwards [g3.eventually (Γ₁.open_source.mem_nhds k2)] with q hq
    show _ = toC Γ₁ (Θ (fromC Γ₁ (toC Γ₁ (Θ (fromC Γ q.1) s))) (T (fromC Γ₁ (toC Γ₁ (Θ (fromC Γ q.1) s))) + (q.2 - s)))
    rw [fromC_toC hq, hflow, hTΘ, add_sub_cancel]
  have hop : IsOpen G := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨ε, hε, hk⟩ := key s
    exact mem_of_superset (Ioo_mem_nhds (by linarith) (by linarith)) fun t ht => hk s ⟨by linarith, by linarith⟩ hs t ht
  have hcl : IsClosed G := isClosed_iff_nhds.2 fun s hs => by
    obtain ⟨ε, hε, hk⟩ := key s
    obtain ⟨u, hu, hu'⟩ := hs _ (Ioo_mem_nhds (by linarith : s - ε < s) (by linarith : s < s + ε))
    exact hk u hu hu' s ⟨by linarith, by linarith⟩
  have hne : G.Nonempty := by
    refine ⟨T x, fun Γ₁' hΓ₁' ht' => ?_⟩
    refine contDiffAt_flow_chart hΘc hΓ hΓ hxΓ (by rw [hΘ0]; exact hxΓ) ?_ hΓ hΓ₁' hxΓ ht'
    have k4 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => (q.1, q.2 - readIn T Γ q.1)) (toC Γ x, T x) :=
      contDiffAt_fst.prodMk (contDiffAt_snd.sub
        (ContDiffAt.comp (f := fun q : (ℝ × 𝔼) × ℝ => q.1) (g := readIn T Γ) (toC Γ x, T x)
          ((hTs x hx Γ hΓ hxΓ).of_le hn) contDiffAt_fst))
    have k5 : ContDiffAt ℝ n (fun q : (ℝ × 𝔼) × ℝ => flowIn T Θ Γ (q.1, q.2 - readIn T Γ q.1)) (toC Γ x, T x) := by
      refine ContDiffAt.comp (g := flowIn T Θ Γ) _ ?_ k4
      show ContDiffAt ℝ n _ (toC Γ x, T x - T (fromC Γ (toC Γ x)))
      rw [fromC_toC hxΓ, sub_self]; exact hloc Γ hΓ x hxΓ n
    refine k5.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
    show _ = toC Γ (Θ (fromC Γ q.1) (T (fromC Γ q.1) + (q.2 - T (fromC Γ q.1))))
    rw [add_sub_cancel]
  have := IsClopen.eq_univ ⟨hcl, hop⟩ hne
  exact (this ▸ mem_univ t : t ∈ G) Γ' hΓ' hxΓ'

/-- **The splitting `M ≈ S × ℝ` along time-like lines**, for every Cauchy time function `T`, `C^∞` off the lines with
`dT > 0` on the future causal vectors, `S = T⁻¹(0)`. -/
theorem exists_splitting [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hTc : Continuous T)
    (hT : ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) (hlev : ∀ t, C.IsCauchySurface (T ⁻¹' {t}))
    (hTs : IsSmoothOffLines A T) (hTi : ∀ x ∉ A.sing, IsIncAt A T x) :
    ∃ F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ, IsSplitting A C T F := by
  obtain ⟨Z₀, hZ₀⟩ := exists_vertField hA hC
  obtain ⟨Z, hZ, hu⟩ := hZ₀.normalise hTs hTi
  have hfield := isCurveField hA hC hTc hT hlev hTs hZ hu
  obtain ⟨F, h1, h2, h3⟩ := hfield.exists_homeomorph hTc
  have hTF : ∀ p, T (F.symm p) = p.2 := fun p => by rw [← h1, F.apply_symm_apply]
  have hcc : ∀ σ, Continuous fun t => F.symm (σ, t) := fun σ => F.symm.continuous.comp (by fun_prop)
  have hchr : ∀ σ a b, C.ChronalCurveOn ⊤ (fun t => F.symm (σ, t)) a b := fun σ a b =>
    chronalCurveOn hC hZ hT fun s _ => h3 σ s
  -- a vertical is in the lines or off them
  have hsing : ∀ σ t, F.symm (σ, t) ∈ A.sing ↔ (σ : M) ∈ A.sing := fun σ t => by
    have hcl : IsClosed {t | F.symm (σ, t) ∈ A.sing} := A.isClosed_sing.preimage (hcc σ)
    have hop : IsOpen {t | F.symm (σ, t) ∈ A.sing} := isOpen_iff_mem_nhds.2 fun s hs => (h3 σ s).2 hs
    have h0 : (0 : ℝ) ∈ {t | F.symm (σ, t) ∈ A.sing} ↔ (σ : M) ∈ A.sing := by
      show F.symm (σ, 0) ∈ A.sing ↔ _; rw [h2]
    rcases isClopen_iff.1 ⟨hcl, hop⟩ with h | h
    · rw [h] at h0
      exact ⟨fun h4 => ((h ▸ h4 : t ∈ (∅ : Set ℝ))).elim, fun h4 => (h0.2 h4).elim⟩
    · rw [h] at h0
      exact ⟨fun _ => h0.1 trivial, fun _ => (h ▸ mem_univ t : t ∈ {t | F.symm (σ, t) ∈ A.sing})⟩
  refine ⟨F, h1, h2, fun σ => ?_, hchr, hsing, fun σ hσ => ?_, fun σ t hσ Γ hΓ ht => (h3 σ t).contDiffAt hZ hσ hΓ ht,
    fun x t hx Γ Γ' hΓ hΓ' hxΓ hxΓ' => contDiffAt_splitting hZ hTs h1 h3 hsing hx t hΓ hΓ' hxΓ hxΓ'⟩
  · refine Causal.LineDevelopment.inextensible_of_not_tendsto
      ⟨univ_nonempty, ordConnected_univ, fun a _ b _ => (hchr σ a b).causalCurveOn⟩ (fun x _ h => ?_) fun x _ h => ?_
    · have := (hTc.tendsto x).comp h
      simp only [Function.comp_def, hTF] at this
      exact not_tendsto_nhds_of_tendsto_atTop tendsto_id _ this
    · have := (hTc.tendsto x).comp h
      simp only [Function.comp_def, hTF] at this
      exact not_tendsto_nhds_of_tendsto_atBot tendsto_id _ this
  · refine Subset.antisymm ?_ fun x hx => ?_
    · refine IsPreconnected.subset_connectedComponentIn (isPreconnected_range (hcc σ)) ⟨0, h2 σ⟩ ?_
      rintro _ ⟨t, rfl⟩
      exact (hsing σ t).2 hσ
    · -- the points of the lines in `T⁻¹(0)` are isolated
      set D : Set (T ⁻¹' {0} : Set M) := {τ | (τ : M) ∈ A.sing} with hD
      have hDd : IsDiscrete D := by
        refine IsDiscrete.of_nhdsWithin fun τ hτ => ?_
        obtain ⟨V, hV, hinj⟩ := sing_injOn hC hZ hT (show (τ : M) ∈ A.sing from hτ)
        refine Filter.le_pure_iff.2 (mem_nhdsWithin_iff_exists_mem_nhds_inter.2
          ⟨_, continuous_subtype_val.continuousAt.preimage_mem_nhds hV, ?_⟩)
        rintro τ' ⟨h4, h5⟩
        exact Subtype.ext (hinj _ h4 _ (mem_of_mem_nhds hV) h5 hτ
          ((show T τ' = 0 from τ'.2).trans (show T τ = 0 from τ.2).symm))
      have hF1 : MapsTo (fun y => (F y).1) (connectedComponentIn A.sing σ) D := fun y hy => by
        have h4 := connectedComponentIn_subset _ _ hy
        rw [← F.symm_apply_apply y] at h4
        exact (hsing (F y).1 (F y).2).1 h4
      obtain ⟨τ, -, h5⟩ := isPreconnected_connectedComponentIn.eqOn_const_of_mapsTo hDd
        (continuous_fst.comp F.continuous).continuousOn hF1 ⟨σ, hσ⟩
      have h6 : (F x).1 = σ := by
        have e1 : (F x).1 = τ := h5 hx
        have e2 : (F (σ : M)).1 = τ := h5 (mem_connectedComponentIn hσ)
        have e3 : F (σ : M) = (σ, 0) := by rw [← h2 σ, F.apply_symm_apply]
        rw [e1, ← e2, e3]
      exact ⟨(F x).2, by simp only [← h6]; exact F.symm_apply_apply x⟩

end Splitting

/-! ## 10. Globally hyperbolic particle spacetimes, any Cauchy surface, an instance -/

section Final

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M} {T : M → ℝ}

/-- **A globally hyperbolic particle spacetime splits**: a Cauchy time function `T`, `C^∞` off the lines, and
`F : M ≃ₜ T⁻¹(0) × ℝ` along time-like lines (`IsSplitting`), every level `F⁻¹(S × {t})` a Cauchy surface of record,
`C^∞` off the lines. -/
theorem exists_splitting_of_isGloballyHyperbolicFor [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hG : A.IsGloballyHyperbolicFor C) :
    ∃ (T : M → ℝ) (F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ), C.IsCauchyTimeFunction T ∧ IsSmoothOffLines A T ∧
      IsSplitting A C T F ∧ ∀ t, IsSmoothCauchySurfaceFor A C {x | (F x).2 = t} := by
  obtain ⟨S, hS⟩ := hG
  have hC := hS.1
  obtain ⟨T, h1, h2, h3, h4, -, h6⟩ :=
    GX.SmoothTimeFunction.exists_smoothTimeFunction hA ⟨S, isTopCauchySurfaceFor_of_record hS⟩
  obtain ⟨F, hF⟩ := exists_splitting hA hC h1.1.continuous h2 (fun t => (h6 t).1.2.2.2.2.2) h3 h4
  refine ⟨T, F, h1, h3, hF, fun t => ?_⟩
  have : {x | (F x).2 = t} = T ⁻¹' {t} := by ext x; simp [hF.time]
  rw [this]; exact h6 t

/-- **Any Cauchy surface `S₀`, smooth or not, is a continuous graph** in a splitting: it meets each vertical line
once, at a height which is a continuous function. -/
theorem IsSplitting.exists_height [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (hF : IsSplitting A C T F) {S₀ : Set M} (hS₀ : IsTopCauchySurfaceFor A C S₀) :
    ∃ g : (T ⁻¹' {0} : Set M) → ℝ, Continuous g ∧ ∀ σ t, F.symm (σ, t) ∈ S₀ ↔ t = g σ := by
  obtain ⟨hu, hs, -⟩ := sides_and_graph hA hS₀.1 hS₀.2.2.2.2.1 hS₀.2.2.2.2.2
  have hex : ∀ σ : (T ⁻¹' {0} : Set M), ∃ t, F.symm (σ, t) ∈ S₀ := fun σ => by
    obtain ⟨_, ⟨⟨t, -, rfl⟩, ht⟩, -⟩ := hS₀.2.2.2.2.2 univ _ (hF.inextensible σ)
    exact ⟨t, ht⟩
  choose g hg using hex
  have hlt : ∀ σ s t, s < t → C.lt ⊤ (F.symm (σ, s)) (F.symm (σ, t)) := fun σ s t h =>
    (hF.chronal σ s t).lt_of_lt le_rfl h le_rfl
  have hguniq : ∀ σ t, F.symm (σ, t) ∈ S₀ → t = g σ := fun σ t ht => by
    rcases lt_trichotomy t (g σ) with h | h | h
    · exact absurd (hlt σ _ _ h) (hs.isAchronal _ ht _ (hg σ))
    · exact h
    · exact absurd (hlt σ _ _ h) (hs.isAchronal _ (hg σ) _ ht)
  have hpast : ∀ σ t, F.symm (σ, t) ∈ C.Iminus ⊤ S₀ → t < g σ := fun σ t ht => by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h0 | h0
    · exact disjoint_left.1 hs.disjoint_past ht (h0 ▸ hg σ)
    · exact disjoint_left.1 hs.disjoint ht ⟨_, hg σ, hlt σ _ _ h0⟩
  have hfut : ∀ σ t, F.symm (σ, t) ∈ C.Iplus ⊤ S₀ → g σ < t := fun σ t ht => by
    by_contra h
    rcases (not_lt.1 h).eq_or_lt with h0 | h0
    · exact disjoint_left.1 hs.disjoint_future (h0 ▸ hg σ) ht
    · exact disjoint_left.1 hs.disjoint ⟨_, hg σ, hlt σ _ _ h0⟩ ht
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.2 fun σ => tendsto_order.2 ⟨fun l hl => ?_, fun l hl => ?_⟩
    · have hc : Continuous fun τ => F.symm (τ, l) := F.symm.continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.eventually (hs.isOpen_past.mem_nhds ⟨_, hg σ, hlt σ _ _ hl⟩)] with τ hτ
        using hpast τ l hτ
    · have hc : Continuous fun τ => F.symm (τ, l) := F.symm.continuous.comp (by fun_prop)
      filter_upwards [hc.continuousAt.eventually (hs.isOpen_future.mem_nhds ⟨_, hg σ, hlt σ _ _ hl⟩)] with τ hτ
        using hfut τ l hτ
  exact ⟨g, hgc, fun σ t => ⟨hguniq σ t, fun h => h ▸ hg σ⟩⟩

/-- **The splitting over any Cauchy surface `S₀`**, smooth or not: `M ≃ₜ S₀ × ℝ`, with the levels and the vertical lines
of the given splitting. -/
theorem IsSplitting.exists_homeomorph_onto [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (hF : IsSplitting A C T F) {S₀ : Set M} (hS₀ : IsTopCauchySurfaceFor A C S₀) :
    ∃ G : M ≃ₜ S₀ × ℝ, (∀ x, (G x).2 = T x) ∧ ∀ (σ : S₀) t, G.symm (σ, t) = F.symm ((F σ).1, t) := by
  obtain ⟨g, hgc, hg⟩ := hF.exists_height hA hS₀
  have hF1 : Continuous fun x => (F x).1 := continuous_fst.comp F.continuous
  have hfix : ∀ x ∈ S₀, F.symm ((F x).1, g (F x).1) = x := fun x hx => by
    have h1 : F.symm ((F x).1, (F x).2) = x := F.symm_apply_apply x
    rw [← (hg (F x).1 (F x).2).1 (by rw [h1]; exact hx)]; exact h1
  let e : (T ⁻¹' {0} : Set M) ≃ₜ S₀ :=
    { toFun := fun σ => ⟨F.symm (σ, g σ), (hg σ _).2 rfl⟩
      invFun := fun x => (F x).1
      left_inv := fun σ => by simp only [F.apply_symm_apply]
      right_inv := fun x => Subtype.ext (hfix x x.2)
      continuous_toFun := (F.symm.continuous.comp (continuous_id.prodMk hgc)).subtype_mk _
      continuous_invFun := hF1.comp continuous_subtype_val }
  exact ⟨F.trans (e.prodCongr (Homeomorph.refl ℝ)), fun x => hF.time x, fun σ t => rfl⟩

/-- **The retraction on any Cauchy surface `S₀`**, smooth or not, along the lines of a splitting: `π : M → M`
continuous, onto `S₀`, the identity on `S₀`, each fibre the image of an inextensible chronological curve, which is in
the singular set or in the regular part. -/
theorem IsSplitting.exists_retraction [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (hF : IsSplitting A C T F) {S₀ : Set M} (hS₀ : IsTopCauchySurfaceFor A C S₀) :
    ∃ π : M → M, Continuous π ∧ (∀ x, π x ∈ S₀) ∧ (∀ x ∈ S₀, π x = x) ∧
      ∀ x ∈ S₀, ∃ c : ℝ → M, C.Inextensible ⊤ univ c ∧ (∀ a b, C.ChronalCurveOn ⊤ c a b) ∧ π ⁻¹' {x} = range c ∧
        (range c ⊆ A.sing ∨ range c ⊆ A.singᶜ) := by
  obtain ⟨g, hgc, hg⟩ := hF.exists_height hA hS₀
  have hF1 : Continuous fun x => (F x).1 := continuous_fst.comp F.continuous
  have hfix : ∀ x ∈ S₀, F.symm ((F x).1, g (F x).1) = x := fun x hx => by
    have h1 : F.symm ((F x).1, (F x).2) = x := F.symm_apply_apply x
    rw [← (hg (F x).1 (F x).2).1 (by rw [h1]; exact hx)]; exact h1
  refine ⟨fun x => F.symm ((F x).1, g (F x).1), F.symm.continuous.comp (hF1.prodMk (hgc.comp hF1)),
    fun x => (hg _ _).2 rfl, hfix, fun x hx => ⟨fun t => F.symm ((F x).1, t), hF.inextensible _, hF.chronal _, ?_, ?_⟩⟩
  · ext y
    simp only [mem_preimage, mem_singleton_iff, mem_range]
    refine ⟨fun h => ⟨(F y).2, ?_⟩, ?_⟩
    · have h1 := congrArg (fun z => (F z).1) h
      simp only [F.apply_symm_apply] at h1
      rw [← h1]; exact F.symm_apply_apply y
    · rintro ⟨t, rfl⟩
      simp only [F.apply_symm_apply]
      exact hfix x hx
  · by_cases h : ((F x).1 : M) ∈ A.sing
    · left; rintro _ ⟨t, rfl⟩; exact (hF.sing_iff _ t).2 h
    · right; rintro _ ⟨t, rfl⟩ h'; exact h ((hF.sing_iff _ t).1 h')

/-- **The levels exhaust `M`**: a compact set is between two of them. -/
theorem IsSplitting.exists_slab {F : M ≃ₜ (T ⁻¹' {0} : Set M) × ℝ} (hF : IsSplitting A C T F) {K : Set M}
    (hK : IsCompact K) : ∃ n : ℕ, K ⊆ {x | -(n : ℝ) < T x ∧ T x < n} := by
  have hT : Continuous T := by
    have : T = fun x => (F x).2 := funext fun x => (hF.time x).symm
    rw [this]; exact continuous_snd.comp F.continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hT.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt B
  exact ⟨n, fun x hx => abs_lt.1 ((hB x hx).trans_lt hn)⟩

open HypPlaneCone in
/-- **Instance**: `ℝ × HypPlaneCone θ`, any `θ > 0`, with a particle, whose Cauchy surfaces are not compact: all the
hypotheses hold at once, and there is a splitting; one of its lines is singular. -/
theorem exists_splitting_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      A.IsGloballyHyperbolicFor C ∧ ∃ (T : ℝ × HypPlaneCone θ → ℝ)
        (F : (ℝ × HypPlaneCone θ) ≃ₜ (T ⁻¹' {0} : Set (ℝ × HypPlaneCone θ)) × ℝ), C.IsCauchyTimeFunction T ∧
        IsSplitting A C T F ∧ (∀ t, IsSmoothCauchySurfaceFor A C {x | (F x).2 = t}) ∧
        (∃ σ : (T ⁻¹' {0} : Set (ℝ × HypPlaneCone θ)), (σ : ℝ × HypPlaneCone θ) ∈ A.sing) ∧
        ∃ σ : (T ⁻¹' {0} : Set (ℝ × HypPlaneCone θ)), (σ : ℝ × HypPlaneCone θ) ∉ A.sing := by
  intro A C
  obtain ⟨-, -, hA, ⟨z, hz⟩, hG, -⟩ := GX.SmoothTimeFunction.exists_smoothTimeFunction_instance θ
  obtain ⟨T, F, h1, -, hF, h2⟩ := exists_splitting_of_isGloballyHyperbolicFor hA hG
  have key : ∀ y, y ∈ A.sing ↔ ((F y).1 : ℝ × HypPlaneCone θ) ∈ A.sing := fun y => by
    rw [← hF.sing_iff (F y).1 (F y).2]
    exact iff_of_eq (congrArg (· ∈ A.sing) (F.symm_apply_apply y).symm)
  obtain ⟨b, hb⟩ : ∃ b : HypPlaneCone θ, b ≠ apex := by
    refine ⟨polarHomeo.symm 1, fun h => ?_⟩
    have := congrArg polarHomeo h
    rw [Homeomorph.apply_symm_apply, polarHomeo_apex] at this
    exact one_ne_zero this
  have hreg : ((0, b) : ℝ × HypPlaneCone θ) ∉ A.sing := fun h => hb h.2
  exact ⟨inferInstance, inferInstance, hA, hG, T, F, h1, hF, h2, ⟨_, (key z).1 hz⟩, ⟨_, fun h => hreg ((key _).2 h)⟩⟩

end Final

end GX.ParticleSplitting
