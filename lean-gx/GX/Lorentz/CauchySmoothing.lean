import GX.Lorentz.CauchyTrap
import GX.Lorentz.GraphReplace
import GX.Lorentz.RadialGraph
import GX.Lorentz.CountableCofinality
import GX.Lorentz.SmoothGraph
import GX.BBS.CauchyPrinted

/-!
# BBS § 6.4: a non-smooth Cauchy surface of a particle structure can be made `C^∞`, in any neighbourhood, by a homeomorphism of the spacetime

* **`bbsrem:defined_cauchy_surfaces_smooth`** — `colI_v1.tex:2469` — `defined_cauchy_surfaces_smooth`.

In the readings of record DEC-337. Target `T-bbs-s6-cauchy-smooth` (`roadmap/roadmap.toml`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N69 § 4, rewritten by the audit of `T-bbs-s7-slice-pushoff-cauchy`); `l.` is a
line of `papers/bbs/legacy/labeled/colI_v1.tex`. **0 `sorry`**, standard axioms only.

> We defined Cauchy surfaces as smooth objects for further requirements in this paper, but this definition
> can be generalized for non-smooth locally achronal closed subsets. This more general definition leads to
> the same notion of globally hyperbolic spacetimes, i.e. singular spacetimes admitting a non-smooth Cauchy
> surface also admits a smooth one. (l.2470–2473)

The definition that is generalized: « A space-like surface `S` is a Cauchy surface if it is acausal and
intersects every inextendible causal curve in `M` » (l.2451); a space-like surface is closed, edgeless,
locally acausal, and its intersection with the regular part is « a smooth embedded space-like surface »
(l.2368–2369). The class: `M` « denotes a singular AdS manifold admitting as singularities only massive
particules and no interaction » (l.2276–2277).

## Main declarations

* **`GX.CauchySmoothing.defined_cauchy_surfaces_smooth`**: the remark, in the readings of SCOPE (a)–(c).
* `IsTopCauchySurfaceFor A C S`: a Cauchy surface, smooth or not: `IsCauchySurfaceFor` with « closed, locally
  achronal » in the place of « space-like surface ». `isTopCauchySurfaceFor_iff_printed`: this is the printed
  definition, « meets » for « meets exactly once »; `isTopCauchySurfaceFor_iff`: « achronal, met exactly
  once » suffices, « closed », « locally achronal » and « acausal » follow.
* `IsSmoothCauchySurfaceFor A C S`: a smooth one: of record, and `C^∞` off the singular lines
  (`GX.SmoothGraph.IsSpacelikeSmooth`). `isSmoothCauchySurfaceFor_iff_printed`: this is l.2451 with the
  space-like surfaces of l.2368–2369, « smooth » being `C^∞`.
* `exists_isTopCauchySurfaceFor_iff_smooth`: one exists iff a smooth one exists.
  `isGloballyHyperbolicFor_iff_smooth`, `exists_isTopCauchySurfaceFor_iff`: iff one of record exists;
  `exists_isTopCauchySurfaceFor_iff_isGloballyHyperbolic`: with no `C` given.
* **`exists_isSmoothCauchySurfaceFor`**: in every open `O ⊇ S`, a smooth Cauchy surface `H(S)`, `H` a
  homeomorphism of `M` that keeps the singular set, `z ≪ H(z)` on `S`. `S` compact or not.
* The proof. One chart: `exists_caps_max`, `exists_good_over` (a strict graph is raised by a finite `C^∞`
  maximum with radial caps; it becomes `C^∞` of slope `< 1` over a compact set, and stays so where it was),
  `exists_isCapCentre_regular`, `isCapCentre_apex`. A ball fixed before the surface:
  `exists_graph_of_isSided`. `Box`: a step of the smoothing, with the marks that keep it possible after the
  other steps; `exists_box` at every point, on a line or not; `exists_boxes`, a locally finite sequence.
  `exists_steps`: the recursion. `exists_smoothing`: the infinite composition of the steps, for any closed
  surface with sides that fill `M`. `exists_obstacle`: the limit is a Cauchy surface and is in `O`.
* `secondCountable_iff`: for an `M` with such an `S`, « `M` second countable » is « `S` second countable ».
* Instance: `exists_smoothing_instance`, `ℝ × HypPlaneCone θ`, a surface with a cone point, not compact,
  through the particle, not a Cauchy surface of record.

How the infinite sequence works. The boxes are fixed first. A function `φ` with compact sublevel sets is
`≥ k` on the support of the box `k`; a function `θ` is `1` on the future marks of all the boxes and `0` off
`F`; a function `χ_i` is `1` on the nucleus of the box `i` and `0` off its good part. The step `k` changes
them by at most `2^(−k−1)`, `2^(−k−2)`, `2^(−k−2)`. So near each point only finitely many steps act, the marks
stay in the future side, and each point of `S` is in the good part of its box when the turn of this box
comes; there a cap wins strictly, or the point was good before; no later step spoils it.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular AdS manifold with only massive particles and no interaction (l.2276–2277) | ⚠ weakened: `A.IsParticleStructure` at κ = −1, any cone angle |
| « manifold » | ✓ `T2Space M`, `SecondCountableTopology M`, visible hypotheses, see (b); DEC-337 (c) |
| the causal curves of `M` | ✓ any `C` with `C.toPrecausality = A.precausality`; it exists and is unique |
| « non-smooth locally achronal closed subsets » (l.2471) | ✓ `IsClosed S`, `A.IsLocallyAchronal S`; « edgeless » (l.2368), which the remark does not repeat, is not asked |
| « acausal » (l.2451) | ✓ `A.IsAcausal S`, kept in the general definition: a choice, DEC-337 (a), see (a) |
| « intersects every inextendible causal curve » (l.2451) | ✓ `C.Inextensible ⊤`, as in the definition of record |
| « the same notion of globally hyperbolic spacetimes » | ✓ equivalences, with the smooth surfaces and with those of record; DEC-337 (b) |
| « also admits a smooth one » | ✓ `C^∞` off the lines, see (c); stronger: in every `O ⊇ S`, `H(S)` |

## SCOPE (disclosed)

* **(a) « Acausal » is kept: a choice.** The remark does not repeat it. Without any such clause two disjoint
  levels of a static spacetime, each a Cauchy surface, would together be one. With « achronal » in its place
  the notion is wider: a surface may contain pieces of light rays. Surfaces that are only achronal are **not
  treated**, and it is not claimed that the text excludes them: the graphs here are strict,
  `|f y − f y'| < d(y, y')`.
* **(b) Second countable is asked.** It is not claimed that it follows from the other hypotheses when `M` is
  connected.
* **(c) « Smooth »** (l.2369, no class printed) is `C^∞` at the regular points. At the points of the lines the
  surface has the clauses of l.2368 only, locally acausal and edgeless; no tangent cone is described there
  (DEC-337 (d)).
* **(d) `H(S)` is above `S`**; that there is one below is not stated. `H` is not claimed to be isotopic to the
  identity.
* **(e) The instance** is refused by the definition of record at a regular point, `(0, b)`; on the lines that
  definition asks no tangent plane.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.CauchyTrap
open GX.RadialGraph GX.GraphReplace GX.SmoothGraph
open scoped ContDiff

namespace GX.CauchySmoothing

local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 0. Cauchy surfaces, smooth or not -/

section Def

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S : Set M}

/-- **A Cauchy surface, smooth or not** (l.2470–2472): `IsCauchySurfaceFor` with « closed, locally
achronal » in the place of « space-like surface », the other clauses kept. -/
def IsTopCauchySurfaceFor (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M) : Prop :=
  C.toPrecausality = A.precausality ∧ (IsClosed S ∧ A.IsLocallyAchronal S) ∧ A.IsAcausal S ∧
    C.IsAcausal S ∧ C.IsAchronal S ∧ C.IsCauchySurface S

theorem isTopCauchySurfaceFor_of_record (h : A.IsCauchySurfaceFor C S) : IsTopCauchySurfaceFor A C S :=
  ⟨h.1, ⟨h.2.1.1, h.2.1.isLocallyAchronal⟩, h.2.2⟩

/-- **« Closed », « locally achronal » and « acausal » follow** from « achronal » and « met exactly once
by every inextensible causal curve ». -/
theorem isTopCauchySurfaceFor_iff [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    IsTopCauchySurfaceFor A C S ↔ C.IsAchronal S ∧ C.IsCauchySurface S := by
  refine ⟨fun h => h.2.2.2.2, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨-, hs, -, hcl, hac⟩ := sides_and_graph hA hC h1 h2
  have hac' := hs.isAcausal_record hC
  exact ⟨hC, ⟨hcl, hac'.isAchronal.isLocallyAchronal⟩, hac', hac, h1, h2⟩

/-- **The printed form**: closed, locally achronal, acausal for the causal curves of the paper, met by
every inextensible causal curve. -/
theorem isTopCauchySurfaceFor_iff_printed (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    IsTopCauchySurfaceFor A C S ↔ (IsClosed S ∧ A.IsLocallyAchronal S) ∧ A.IsAcausal S ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (c '' I ∩ S).Nonempty := by
  have hle : ∀ {x y}, C.le ⊤ x y ↔ A.precausality.le ⊤ x y := by rw [← hC]
  have hlt : ∀ {x y}, C.lt ⊤ x y ↔ A.precausality.lt ⊤ x y := by rw [← hC]
  refine ⟨fun h => ⟨h.2.1, h.2.2.1, fun I c hc => (h.2.2.2.2.2 I c hc).exists⟩, fun ⟨h1, h2, h3⟩ => ?_⟩
  have hac : C.IsAcausal S := fun x hx y hy hxy =>
    GX.CauchyPrinted.isAcausal_precausality_all (by norm_num) h2 x hx y hy (hle.1 hxy)
  refine ⟨hC, h1, h2, hac, fun x hx y hy hxy =>
    (GX.CauchyPrinted.isAchronal_precausality_iff (by norm_num) h2).2
      (fun x _ => hA.not_isInteraction x) x hx y hy (hlt.1 hxy), fun I c hc => ?_⟩
  obtain ⟨_, ⟨s, hs, rfl⟩, hsS⟩ := h3 I c hc
  refine ⟨c s, ⟨⟨s, hs, rfl⟩, hsS⟩, ?_⟩
  rintro _ ⟨⟨s', hs', rfl⟩, hsS'⟩
  rcases le_total s s' with h | h
  · exact (hac _ hsS _ hsS' (hc.1.le_of_le hs hs' h)).symm
  · exact hac _ hsS' _ hsS (hc.1.le_of_le hs' hs h)

/-- For a Cauchy surface, rough or not, « `M` second countable » is « `S` second countable ». -/
theorem secondCountable_iff [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hS : C.IsCauchySurface S) :
    SecondCountableTopology M ↔ SecondCountableTopology S := by
  obtain rfl : C = A.adsParticleCausality hA :=
    causality_eq_of_toPrecausality_eq (hC.trans (A.adsParticleCausality_toPrecausality hA).symm)
  exact hA.secondCountableTopology_iff_of_isCauchySurface_of_t2Space hS

end Def

/-! ## 1. The smoothing of a strict graph in one chart, by finitely many caps -/

section Caps

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}

/-- `y` is the foot of a regular point of the chart. -/
def IsRegFoot (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (y : X) : Prop :=
  ∃ z ∈ e.source, z ∉ A.sing ∧ (e z).2 = y

/-- **`b` is the centre of caps of radius `ρ`**: for `G` of class `C^∞` with `|G′| < 1` and
constant near `0`, the graph of `G ∘ d(·, b)` is `C^∞` of slope `< 1` at the regular feet at distance `< ρ`
from `b`. -/
def IsCapCentre (A : SingularKStructure (-1) M) (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ)
    (w₀ : 𝔼) (b : X) (ρ : ℝ) : Prop :=
  ∀ G : ℝ → ℝ, ContDiff ℝ ∞ G → (∀ᶠ s in 𝓝 0, G s = G 0) → (∀ s, |deriv G s| < 1) →
    ∀ y, dist y b < ρ → IsRegFoot A e y → HasSmoothSlope A e ν w₀ (fun x => G (dist x b)) y

/-- **Finitely many caps, one after the other.** `f` is strict on the open `B`; the function `w b` of
each `b ∈ t` is strict on `B`, below `f + ε`, below `f − η` at distance `≥ ρ b` from `b`, and `C^∞` of
slope `< 1` at the regular feet nearer to `b`. The iterated `C^∞` maximum `g` is strict, `f` off the balls,
above `f` and the caps, keeps « `C^∞` of slope `< 1` », and at a regular foot where it fails `g ≤ f + |t| η`. -/
theorem exists_caps_max {B : Set X} (hB : IsOpen B) {f : X → ℝ}
    (hf : ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → |f y - f y'| < dist y y') {w : X → X → ℝ} {ρ : X → ℝ}
    {ε η : ℝ} (hη : 0 < η) (hε : 0 < ε) (t : Finset X)
    (h1 : ∀ b ∈ t, ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → |w b y - w b y'| < dist y y')
    (h2 : ∀ b ∈ t, ∀ y ∈ B, w b y ≤ f y + ε)
    (h3 : ∀ b ∈ t, ∀ y ∈ B, ρ b ≤ dist y b → w b y + η < f y)
    (h4 : ∀ b ∈ t, ∀ y ∈ B, dist y b < ρ b → IsRegFoot A e y → HasSmoothSlope A e ν w₀ (w b) y) :
    ∃ g : X → ℝ, (∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → |g y - g y'| < dist y y') ∧
      (∀ y ∈ B, f y ≤ g y ∧ g y ≤ f y + ε + t.card * η) ∧ (∀ b ∈ t, ∀ y ∈ B, w b y ≤ g y) ∧
      (∀ y ∈ B, (∀ b ∈ t, ρ b ≤ dist y b) → g y = f y) ∧
      (∀ y ∈ B, IsRegFoot A e y → HasSmoothSlope A e ν w₀ f y → HasSmoothSlope A e ν w₀ g y) ∧
      ∀ y ∈ B, IsRegFoot A e y → HasSmoothSlope A e ν w₀ g y ∨ g y ≤ f y + t.card * η := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨f, hf, fun y _ => ⟨le_rfl, by simp [hε.le]⟩, by simp, fun _ _ _ => rfl,
      fun _ _ _ h => h, fun _ _ _ => Or.inr (by simp)⟩
  | insert b t hbt ih =>
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := ih (fun c hc => h1 c (Finset.mem_insert_of_mem hc))
      (fun c hc => h2 c (Finset.mem_insert_of_mem hc)) (fun c hc => h3 c (Finset.mem_insert_of_mem hc))
      fun c hc => h4 c (Finset.mem_insert_of_mem hc)
    have hb := Finset.mem_insert_self b t
    have hcard : ((insert b t).card : ℝ) = t.card + 1 := by
      rw [Finset.card_insert_of_notMem hbt]; push_cast; ring
    have gc : ∀ y ∈ B, ContinuousAt g y := fun y hy =>
      (GX.GraphReplace.lipschitz_of_strict g1).continuousAt (hB.mem_nhds hy)
    have wc : ∀ y ∈ B, ContinuousAt (w b) y := fun y hy =>
      (GX.GraphReplace.lipschitz_of_strict (h1 b hb)).continuousAt (hB.mem_nhds hy)
    -- the slope clause is kept
    have hkeep : ∀ y ∈ B, IsRegFoot A e y → HasSmoothSlope A e ν w₀ g y →
        HasSmoothSlope A e ν w₀ (fun x => smax η (g x) (w b x)) y := by
      intro y hy hr hg
      rcases lt_or_ge (dist y b) (ρ b) with hd | hd
      · have hw := h4 b hb y hy hd hr
        obtain ⟨z, hz, -, rfl⟩ := hr
        exact HasSmoothSlope.smax hz hg hw
      · have hlt : w b y + η < g y := (h3 b hb y hy hd).trans_le (g2 y hy).1
        refine HasSmoothSlope.congr hg ?_
        filter_upwards [((wc y hy).add continuousAt_const).eventually_lt (gc y hy) hlt] with x hx
        have hx : w b x + η < g x := hx
        rw [smax_eq_max hη (by rw [abs_of_nonneg (by linarith)]; linarith), max_eq_left (by linarith)]
    refine ⟨fun x => smax η (g x) (w b x), fun y hy y' hy' hne => abs_smax_sub_lt
      (g1 y hy y' hy' hne) (h1 b hb y hy y' hy' hne), fun y hy => ⟨?_, ?_⟩, fun c hc y hy => ?_,
      fun y hy hd => ?_, fun y hy hr hfy => hkeep y hy hr (g5 y hy hr hfy), fun y hy hr => ?_⟩
    · exact (g2 y hy).1.trans ((le_max_left _ _).trans (smax_mem hη _ _).1)
    · refine (smax_mem hη _ _).2.trans ?_
      have k1 := (g2 y hy).2
      have k2 := h2 b hb y hy
      have k3 : (0 : ℝ) ≤ t.card * η := by positivity
      have : max (g y) (w b y) ≤ f y + ε + t.card * η := max_le k1 (by linarith)
      rw [hcard]; linarith
    · rcases Finset.mem_insert.1 hc with rfl | hc
      · exact (le_max_right _ _).trans (smax_mem hη _ _).1
      · exact (g3 c hc y hy).trans ((le_max_left _ _).trans (smax_mem hη _ _).1)
    · have k1 := g4 y hy fun c hc => hd c (Finset.mem_insert_of_mem hc)
      have k2 := h3 b hb y hy (hd b hb)
      simp only
      rw [k1, smax_eq_max hη (by rw [abs_of_nonneg (by linarith)]; linarith), max_eq_left (by linarith)]
    · rcases g6 y hy hr with h | h
      · exact Or.inl (hkeep y hy hr h)
      rcases lt_or_ge (g y + η) (w b y) with hw | hw
      · have hd : dist y b < ρ b := by
          by_contra hd
          have := h3 b hb y hy (not_lt.1 hd)
          linarith [(g2 y hy).1]
        exact Or.inl (HasSmoothSlope.smax_of_lt hη (gc y hy) (h4 b hb y hy hd hr) (wc y hy) hw)
      · refine Or.inr ((smax_le_add hη hw).trans ?_)
        rw [hcard]; linarith

/-- **One chart, a rough strict graph made smooth over a compact set.** `f` strict on a compact `K ⊇ B`,
`B` open; `N' ⊆ B` compact, `N ⊆ B` with a ball about each point of `N'` in `N`; every point of `N'` is a
centre of caps. For every `ε > 0` there is a strict `g`, `f ≤ g ≤ f + ε`, `g = f` off `N`, `f < g` on `N'`,
`C^∞` of slope `< 1` at every regular foot of `N'` and at every one of `B` where `f` is. -/
theorem exists_good_over {B K N N' : Set X} (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K)
    {f : X → ℝ} (hf : ∀ y ∈ K, ∀ y' ∈ K, y ≠ y' → |f y - f y'| < dist y y') (hN' : IsCompact N')
    (hN'B : N' ⊆ B) (hc : ∀ b ∈ N', ∃ ρ > 0, ball b ρ ⊆ N ∧ IsCapCentre A e ν w₀ b ρ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ g : X → ℝ, (∀ y ∈ B, ∀ y' ∈ B, y ≠ y' → |g y - g y'| < dist y y') ∧
      (∀ y ∈ B, f y ≤ g y ∧ g y ≤ f y + ε) ∧ (∀ y ∈ B, y ∉ N → g y = f y) ∧ (∀ y ∈ N', f y < g y) ∧
      (∀ y ∈ N', IsRegFoot A e y → HasSmoothSlope A e ν w₀ g y) ∧
      ∀ y ∈ B, IsRegFoot A e y → HasSmoothSlope A e ν w₀ f y → HasSmoothSlope A e ν w₀ g y := by
  choose! ρ hρ hρN hρc using hc
  have hcap : ∀ b ∈ N', ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ᶠ s in 𝓝 0, G s = G 0) ∧ (∀ s, |deriv G s| < 1) ∧
      f b < G 0 ∧ (∀ y ∈ K, G (dist y b) ≤ f y + ε / 2) ∧
      ∃ μ > 0, ∀ y ∈ K, ρ b ≤ dist y b → G (dist y b) + μ ≤ f y := fun b hb =>
    exists_cap hK hf (hBK (hN'B hb)) (hρ b hb) (by linarith)
  choose! G G1 G2 G3 G4 G5 μ hμ G6 using hcap
  have hfB : ContinuousOn f B := (GX.GraphReplace.lipschitz_of_strict hf).mono hBK
  -- the nuclei, with half of the height as margin
  let V : X → Set X := fun b => {y | y ∈ B ∧ f y + (G b 0 - f b) / 2 < G b (dist y b)}
  have hV : ∀ b ∈ N', V b ∈ 𝓝 b := fun b hb => by
    have hBb := hB.mem_nhds (hN'B hb)
    refine inter_mem hBb (Filter.Tendsto.eventually_lt
      ((hfB.continuousAt hBb).add continuousAt_const)
      (ContinuousAt.comp (f := fun y => dist y b) (g := G b) (G1 b hb).continuous.continuousAt
        (by fun_prop : Continuous fun y => dist y b).continuousAt) ?_)
    show f b + (G b 0 - f b) / 2 < G b (dist b b)
    rw [dist_self]; linarith [G4 b hb]
  obtain ⟨t, htN, htc⟩ := hN'.elim_nhds_subcover V hV
  -- `η` below the margins
  obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η > 0, (∀ b ∈ t, η < μ b) ∧
      (∀ b ∈ t, t.card * η < (G b 0 - f b) / 2) ∧ t.card * η < ε / 2 := by
    have e1 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ b ∈ t, η < μ b := (Finset.eventually_all t).2 fun b hb =>
      nhdsWithin_le_nhds (gt_mem_nhds (hμ b (htN b hb)))
    have hl : Tendsto (fun η : ℝ => t.card * η) (𝓝[>] 0) (𝓝 0) := by
      have : Continuous fun η : ℝ => (t.card : ℝ) * η := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have e2 : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ b ∈ t, t.card * η < (G b 0 - f b) / 2 :=
      (Finset.eventually_all t).2 fun b hb =>
        hl.eventually (gt_mem_nhds (by linarith [G4 b (htN b hb)]))
    have e3 := hl.eventually (gt_mem_nhds (show 0 < ε / 2 by linarith))
    obtain ⟨η, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
    exact ⟨η, h4, h1, h2, h3⟩
  have hstr : ∀ b ∈ t, ∀ y ∈ B, ∀ y' ∈ B, y ≠ y' →
      |G b (dist y b) - G b (dist y' b)| < dist y y' := fun b hb y _ y' _ hne => by
    refine abs_comp_dist_sub_lt (R := max (dist y b) (dist y' b) + 1)
      (G1 b (htN b hb)).continuous.continuousOn (fun s _ =>
        ⟨(G1 b (htN b hb)).differentiable infty_ne s, G3 b (htN b hb) s⟩) ?_ ?_ hne
    · rw [mem_ball]; linarith [le_max_left (dist y b) (dist y' b)]
    · rw [mem_ball]; linarith [le_max_right (dist y b) (dist y' b)]
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_caps_max (A := A) (e := e) (ν := ν) (w₀ := w₀) hB
    (fun y hy y' hy' => hf y (hBK hy) y' (hBK hy')) (w := fun b y => G b (dist y b)) (ρ := ρ) hη
    (show 0 < ε / 2 by linarith) t hstr (fun b hb y hy => G5 b (htN b hb) y (hBK hy))
    (fun b hb y hy hd => by linarith [G6 b (htN b hb) y (hBK hy) hd, hη1 b hb])
    fun b hb y _ hd hr => hρc b (htN b hb) (G b) (G1 b (htN b hb)) (G2 b (htN b hb)) (G3 b (htN b hb))
      y hd hr
  have hab : ∀ y ∈ N', f y + t.card * η < g y := fun y hy => by
    obtain ⟨b, hb, hyV⟩ := mem_iUnion₂.1 (htc hy)
    linarith [hyV.2, g3 b hb y hyV.1, hη2 b hb]
  have h0 : (0 : ℝ) ≤ t.card * η := by positivity
  refine ⟨g, g1, fun y hy => ⟨(g2 y hy).1, by linarith [(g2 y hy).2]⟩, fun y hy hyN => g4 y hy
    fun b hb => ?_, fun y hy => by linarith [hab y hy], fun y hy hr => ?_, g5⟩
  · by_contra hd
    exact hyN (hρN b (htN b hb) (not_le.1 hd))
  · exact (g6 y (hN'B hy) hr).resolve_right (not_le.2 (hab y hy))

/-- **Every regular foot is a centre of caps**, in any static chart: the cap is in one sector. -/
theorem exists_isCapCentre_regular [Causal.GeodesicSpace X] {a : X} (hchart : IsStaticChart A e a ν w₀)
    {b : X} (hb : IsRegFoot A e b) {n : Set X} (hn : n ∈ 𝓝 b) :
    ∃ ρ > 0, ball b ρ ⊆ n ∧ IsCapCentre A e ν w₀ b ρ := by
  obtain ⟨z, hz, hzs, rfl⟩ := hb
  obtain ⟨Γ, U, i, hsec, hzU⟩ := hchart.sector z hz hzs
  obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hn (hsec.isOpen.mem_nhds hzU))
  exact ⟨ρ, hρ, hb.trans inter_subset_left, fun G h1 h2 h3 y hy _ =>
    hasSmoothSlope_radial hsec hzU (hb hy).2 h1 h3 h2⟩

/-- **The apex of a chart about a line is a centre of caps.** -/
theorem isCapCentre_apex {α : ℝ} [Fact (0 < α)] {e' : OpenPartialHomeomorph M (ℝ × SphHemiCone α)}
    (hchart : IsStaticChart A e' SphHemiCone.apex (fun p => Real.tan (SphHemiCone.rad p)) 0)
    (hap : ∀ y ∈ e'.source, (e' y).2 = SphHemiCone.apex ↔ y ∈ A.sing) (ρ : ℝ) :
    IsCapCentre A e' (fun p => Real.tan (SphHemiCone.rad p)) 0 SphHemiCone.apex ρ := by
  rintro G h1 - h3 _ - ⟨z, hz, hzs, rfl⟩
  exact hasSmoothSlope_radial_singular hchart hz (fun h => hzs ((hap z hz).1 h)) h1 h3

end Caps

/-! ## 2. A sided surface is a strict graph on a ball fixed before it; the limit of rough surfaces -/

section Graph

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼} {c : ℝ × X} {S P F : Set M}

/-- **A sided surface is a strict graph on a ball fixed before the surface.** The ball of radius `3r`
about `c` is in the target, that of radius `r` in `P ∪ S ∪ F`, and over each point `y` of the base ball
the point `(lo y, y)` of the ball is in `P` and `(hi y, y)` in `F`, `lo y < hi y`. Nothing else is asked of `S`: it may
be rough, and it need not meet the centre. -/
theorem exists_graph_of_isSided (hs : IsSided C S P F) (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality) {r : ℝ} (ht : ball c (3 * r) ⊆ e.target)
    (hU : ∀ p ∈ ball c r, e.symm p ∈ P ∪ S ∪ F) {lo hi : X → ℝ}
    (hlo : ∀ y ∈ ball c.2 r, c.1 - r < lo y ∧ e.symm (lo y, y) ∈ P)
    (hhi : ∀ y ∈ ball c.2 r, hi y < c.1 + r ∧ e.symm (hi y, y) ∈ F)
    (hlt : ∀ y ∈ ball c.2 r, lo y < hi y) :
    ∃ f : X → ℝ, (∀ p ∈ ball c r, e.symm p ∈ S ↔ p.1 = f p.2) ∧
      (∀ y ∈ ball c.2 r, f y ∈ Ioo (lo y) (hi y)) ∧
      ∀ y ∈ ball c.2 r, ∀ y' ∈ ball c.2 r, y ≠ y' → |f y - f y'| < dist y y' := by
  have hmem : ∀ y ∈ ball c.2 r, ∀ t, c.1 - r < t → t < c.1 + r → (t, y) ∈ ball c r :=
    fun y hy t h1 h2 => mem_ball_iff.2 ⟨by
      rw [mem_ball, Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩, hy⟩
  have hsub : ball c r ⊆ e.target := fun p hp => ht (by
    have hr : 0 < r := pos_of_mem_ball hp
    exact ball_subset_ball (by linarith) hp)
  have huniq : ∀ p ∈ ball c r, ∀ q ∈ ball c r, p.2 = q.2 → e.symm p ∈ S → e.symm q ∈ S →
      p.1 = q.1 := by
    have key : ∀ y t t', (t, y) ∈ ball c r → (t', y) ∈ ball c r → e.symm (t, y) ∈ S →
        e.symm (t', y) ∈ S → ¬ t < t' := fun y t t' h1 h2 h3 h4 h => hs.isAchronal _ h3 _ h4
      (lt_of_vertical hchart hC y h fun τ hτ => hsub (mem_ball_of_between h1 h2 hτ))
    rintro ⟨t, y⟩ hp ⟨t', y'⟩ hq h hpS hqS
    obtain rfl : y = y' := h
    exact le_antisymm (not_lt.1 (key y t' t hq hp hqS hpS)) (not_lt.1 (key y t t' hp hq hpS hqS))
  have hex : ∀ y ∈ ball c.2 r, ∃ t ∈ Ioo (lo y) (hi y), e.symm (t, y) ∈ S := by
    intro y hy
    have hb : ∀ t ∈ Icc (lo y) (hi y), (t, y) ∈ ball c r := fun t ht' =>
      hmem y hy t ((hlo y hy).1.trans_le ht'.1) (ht'.2.trans_lt (hhi y hy).1)
    have hc : ContinuousOn (fun t => e.symm (t, y)) (Icc (lo y) (hi y)) :=
      e.continuousOn_symm.comp (by fun_prop) fun t h => hsub (hb t h)
    by_contra hno
    push Not at hno
    have hle := (hlt y hy).le
    obtain ⟨_, ⟨t, -, rfl⟩, h1, h2⟩ := (isPreconnected_Icc.image _ hc) P F hs.isOpen_past
      hs.isOpen_future (by
        rintro _ ⟨t, h, rfl⟩
        rcases hU _ (hb t h) with (h' | h') | h'
        · exact Or.inl h'
        · refine absurd h' (hno t ⟨h.1.lt_of_ne ?_, h.2.lt_of_ne ?_⟩)
          · rintro rfl; exact disjoint_left.1 hs.disjoint_past (hlo y hy).2 h'
          · rintro rfl; exact disjoint_left.1 hs.disjoint_future h' (hhi y hy).2
        · exact Or.inr h')
      ⟨_, ⟨_, ⟨le_rfl, hle⟩, rfl⟩, (hlo y hy).2⟩ ⟨_, ⟨_, ⟨hle, le_rfl⟩, rfl⟩, (hhi y hy).2⟩
    exact disjoint_left.1 hs.disjoint h1 h2
  choose! f hf hfS using hex
  have hfb : ∀ y ∈ ball c.2 r, (f y, y) ∈ ball c r := fun y hy =>
    hmem y hy _ ((hlo y hy).1.trans (hf y hy).1) ((hf y hy).2.trans (hhi y hy).1)
  refine ⟨f, fun p hp => ⟨fun h => huniq p hp (f p.2, p.2) (hfb _ (mem_ball_iff.1 hp).2) rfl h
    (hfS _ (mem_ball_iff.1 hp).2), fun h => ?_⟩, hf, ?_⟩
  · have := hfS _ (mem_ball_iff.1 hp).2
    rwa [← h] at this
  have key : ∀ y ∈ ball c.2 r, ∀ y' ∈ ball c.2 r, y ≠ y' → f y' - f y < dist y y' := by
    intro y hy y' hy' hne
    by_contra hcon
    push Not at hcon
    have h1 := hfb y hy
    have h2 := hfb y' hy'
    have hx := e.map_target (hsub h1)
    have hx' := e.map_target (hsub h2)
    have hst : Causal.staticLe (e '' (e.source ∩ (Causal.chartSource e : Set M))) (f y, y)
        (f y', y') := by
      refine Causal.staticLe_of_ball (ρ := 2 * r) (fun z hz => ?_)
        (by simp only; linarith [dist_nonneg (x := y) (y := y')]) hcon ?_
      · have hzt : z ∈ e.target := ht (by
          have := dist_triangle z (f y, y) c
          rw [mem_ball] at h1 ⊢; linarith)
        exact ⟨e.symm z, ⟨e.map_target hzt, e.map_target hzt⟩, e.right_inv hzt⟩
      · have k1 := (mem_ball_iff.1 h1).1
        have k2 := (mem_ball_iff.1 h2).1
        rw [mem_ball, Real.dist_eq, abs_lt] at k1 k2
        simp only at k1 k2 ⊢; linarith [k1.1, k2.2]
    have hle : C.le (Causal.chartSource e) (e.symm (f y, y)) (e.symm (f y', y')) := by
      refine (hchart.iso C hC _ le_rfl _ hx _ hx').1.2 ?_
      rw [e.right_inv (hsub h1), e.right_inv (hsub h2)]
      exact hst
    have := congrArg e (hs.isAcausal _ (hfS y hy) _ (hfS y' hy') (C.le_mono le_top hle))
    rw [e.right_inv (hsub h1), e.right_inv (hsub h2)] at this
    exact hne (congrArg Prod.snd this)
  intro y hy y' hy' hne
  rw [abs_lt]
  have h1 := key y hy y' hy' hne
  have h2 := key y' hy' y hy hne.symm
  rw [dist_comm] at h2
  exact ⟨by linarith, h2⟩

end Graph

section Limit

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F : Set M} {K : ℕ → Set M} {r : ℕ → ℝ} {g : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ} {φ : M → ℝ}
  {H : M ≃ₜ M}

/-- **The clauses of a smooth space-like surface, at a point of the limit surface, are those of a finite chain**, the finite
surfaces being rough or not. -/
theorem smoothClausesAt_limit_iff (h : SlicePushOffSeq.IsPushSeq C S P F K r g ℓ φ H) {n : ℕ} {z : M}
    (hn : φ z + 1 < n) : SmoothClausesAt A (H '' S) z ↔ SmoothClausesAt A (stack g r n '' S) z := by
  have hO : IsOpen {w | φ w + 1 < n} :=
    isOpen_lt (h.continuous_exh.add continuous_const) continuous_const
  have key : ∀ w ∈ {w | φ w + 1 < n}, w ∈ H '' S ↔ w ∈ stack g r n '' S := fun w hw =>
    h.mem_image_iff S (le_of_lt hw)
  exact ⟨smoothClausesAt_congr hO hn fun w hw => (key w hw).symm,
    smoothClausesAt_congr hO hn key⟩

/-- **The limit of rough surfaces is a smooth space-like surface** if each point of the limit has these
clauses on some finite surface after which nothing changes near it. -/
theorem isSmoothSpacelikeSurface_limit (h : SlicePushOffSeq.IsPushSeq C S P F K r g ℓ φ H)
    (hS : IsClosed S) (hcl : ∀ z ∈ H '' S, ∃ n : ℕ, φ z + 1 < n ∧
      SmoothClausesAt A (stack g r n '' S) z) : IsSmoothSpacelikeSurface A (H '' S) :=
  isSmoothSpacelikeSurface_of_clausesAt (H.isClosed_image.2 hS) fun z hz => by
    obtain ⟨n, hn, hc⟩ := hcl z hz
    exact (smoothClausesAt_limit_iff h hn).2 hc

end Limit

/-! ## 3. The end of the argument: what is left to ask of the limit -/

section End

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S : Set M}

/-- **The end of the argument.** `S` a Cauchy surface, rough or not, `O ⊇ S` open. There is a closed `Z`
in the future of `S` such that the limit `H(S)` of a sequence of pushes, if it is a space-like surface of
record and `Z` is still in its future side, is a Cauchy surface of record in `O`. -/
theorem exists_obstacle [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S) (hS : C.IsCauchySurface S)
    {O : Set M} (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ Z, IsClosed Z ∧ Z ⊆ C.Iplus ⊤ S ∧ ∀ {K : ℕ → Set M} {r : ℕ → ℝ} {g : ℕ → ℝ → M ≃ₜ M}
      {ℓ : ℕ → M → ℝ} {φ : M → ℝ} {H : M ≃ₜ M},
      IsPushSeq C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) K r g ℓ φ H → A.IsSpacelikeSurface (H '' S) →
      Z ⊆ H '' C.Iplus ⊤ S → A.IsCauchySurfaceFor C (H '' S) ∧ H '' S ⊆ O := by
  obtain ⟨hu, hs, -, -, -⟩ := sides_and_graph hA hC hach hS
  obtain ⟨O₀, hO₀, hSO₀, htrap⟩ := exists_nhds_isCauchySurface_particle hA hC hach hS
  have hP : (C.Iminus ⊤ S)ᶜ = S ∪ C.Iplus ⊤ S := GX.CylindricalRetract.compl_eq hs hu |>.symm
  refine ⟨(O ∩ O₀)ᶜ ∩ (C.Iminus ⊤ S)ᶜ, (hO.inter hO₀).isClosed_compl.inter
    hs.isOpen_past.isClosed_compl, fun z hz => ?_, fun {K r g ℓ φ H} hH hsp hZ => ?_⟩
  · have h1 := hz.2
    rw [hP] at h1
    exact h1.resolve_left fun h => hz.1 ⟨hSO h, hSO₀ h⟩
  have hs' := hH.sided
  have hreg : (S ∪ C.Iplus ⊤ S) ∩ (H '' C.Iminus ⊤ S ∪ H '' S) ⊆ O ∩ O₀ := by
    rintro z ⟨hz, hz'⟩
    by_contra hn
    have hzF := hZ ⟨hn, hP ▸ hz⟩
    rcases hz' with h | h
    · exact disjoint_left.1 hs'.disjoint h hzF
    · exact disjoint_left.1 hs'.disjoint_future h hzF
  have hsub : S ⊆ H '' C.Iminus ⊤ S ∪ H '' S := by
    rw [union_comm]; exact hH.subset_past
  refine ⟨isCauchySurfaceFor_of_isSided hC hsp hs' (htrap _ _ _ hs' (by rw [hH.image_union, hu])
    (Or.inl ⟨hsub, hreg.trans inter_subset_right⟩)), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hle := hH.le_limit 0 z
  rw [stack_zero] at hle
  exact (hreg ⟨hs.le_mem hle (Or.inl hz), Or.inr ⟨z, hz, rfl⟩⟩).1

end End

/-! ## 4. The boxes -/

section Boxes

variable {M : Type*} [TopologicalSpace M] [T2Space M]

/-- **A smoothing box** for `(S, P, F)`: a compact support `K`, an open `D`, an open `V` with closure in
`D`, compact marks `Tp ⊆ F` and `Tm ⊆ P`, all fixed before any other surface. The clause `step`: every
surface `S'` with sides `P'`, `F'` that fill `M`, `Tp ⊆ F'` and `Tm ⊆ P'`, is raised by a replacement with
support `K`, which changes finitely many given continuous functions by at most `ε`, gives the clauses of a
smooth space-like surface to the image of every point of `S' ∩ D`, moves it, and keeps them where they are. -/
structure Box (A : SingularKStructure (-1) M) (C : Causal.Causality M) (P F : Set M) where
  /-- the support -/
  K : Set M
  /-- where the surface becomes good -/
  D : Set M
  /-- the nucleus -/
  V : Set M
  /-- the marks in the future -/
  Tp : Set M
  /-- the marks in the past -/
  Tm : Set M
  isCompact_supp : IsCompact K
  isOpen_core : IsOpen D
  isOpen_nucleus : IsOpen V
  closure_subset : closure V ⊆ D
  isCompact_top : IsCompact Tp
  top_subset : Tp ⊆ F
  bot_subset : Tm ⊆ P
  step : ∀ S' P' F' : Set M, IsSided C S' P' F' → P' ∪ S' ∪ F' = univ → Tp ⊆ F' → Tm ⊆ P' →
    ∀ Φ : Set (M → ℝ), Φ.Finite → (∀ ψ ∈ Φ, Continuous ψ) → ∀ ε > 0,
      ∃ (γ : ℝ → M ≃ₜ M) (ℓ : M → ℝ), IsRaising A S' K γ ℓ ∧
        (∀ ψ ∈ Φ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, |ψ (γ u z) - ψ z| ≤ ε) ∧
        (∀ z ∈ S', z ∈ D → SmoothClausesAt A (γ 1 '' S') (γ 1 z) ∧ ℓ z ≠ 0) ∧
        ∀ z ∈ S', SmoothClausesAt A S' z → SmoothClausesAt A (γ 1 '' S') (γ 1 z)

variable {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S P F : Set M}

/-- All that must be locally finite. -/
def Box.W (b : Box A C P F) : Set M := b.K ∪ b.D ∪ b.Tp

section Chart

variable {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {a₀ : X} {ν : X → ℝ} {w₀ : 𝔼}

/-- **The step in one chart**, `f` strict on `ball c.2 r` and `S'` its graph on `ball c r`; `f` is in
`]c.1 − 5r/8, c.1 + 5r/8[` over the ball of radius `r/4`. -/
theorem exists_step (hchart : IsStaticChart A e a₀ ν w₀)
    (hC : C.toPrecausality = A.precausality)
    (hcap : ∀ z ∈ e.source, ∀ n ∈ 𝓝 (e z).2, ∃ ρ > 0, ball (e z).2 ρ ⊆ n ∧ IsCapCentre A e ν w₀ (e z).2 ρ)
    {c : ℝ × X} {r : ℝ} (hr : 0 < r) (ht : ball c r ⊆ e.target) (hK : IsCompact (closedBall c.2 r))
    {S' : Set M} {f : X → ℝ} (hS : ∀ p ∈ ball c r, e.symm p ∈ S' ↔ p.1 = f p.2)
    (hf : ∀ y ∈ ball c.2 r, ∀ y' ∈ ball c.2 r, y ≠ y' → |f y - f y'| < dist y y')
    (hfN : ∀ y ∈ closedBall c.2 (r / 4), f y ∈ Ioo (c.1 - 5 * r / 8) (c.1 + 5 * r / 8))
    {Φ : Set (M → ℝ)} (hΦ : Φ.Finite) (hΦc : ∀ ψ ∈ Φ, Continuous ψ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : ℝ → M ≃ₜ M) (ℓ : M → ℝ), IsRaising A S'
        (e.symm '' (Icc (c.1 - 11 * r / 16) (c.1 + 11 * r / 16) ×ˢ closedBall c.2 (r / 4))) γ ℓ ∧
      (∀ ψ ∈ Φ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ z, |ψ (γ u z) - ψ z| ≤ ε) ∧
      (∀ z ∈ S', z ∈ e.source ∩ e ⁻¹' (Ioo (c.1 - 11 * r / 16) (c.1 + 11 * r / 16) ×ˢ ball c.2 (r / 8)) →
        SmoothClausesAt A (γ 1 '' S') (γ 1 z) ∧ ℓ z ≠ 0) ∧
      ∀ z ∈ S', SmoothClausesAt A S' z → SmoothClausesAt A (γ 1 '' S') (γ 1 z) := by
  set a := c.1 - 11 * r / 16 with ha
  set b := c.1 + 11 * r / 16 with hb
  set N := closedBall c.2 (r / 4) with hN
  have hNc : IsCompact N := hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))
  have hbr : ball c (3 * r / 4) ⊆ ball c r := ball_subset_ball (by linarith)
  have hNb : N ⊆ ball c.2 (3 * r / 4) := closedBall_subset_ball (by linarith)
  have hNt : Icc a b ×ˢ N ⊆ e.target := fun p hp => ht (mem_ball_iff.2 ⟨by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hp.1.1, hp.1.2],
    closedBall_subset_ball (by linarith) hp.2⟩)
  -- one bound for all the functions
  obtain ⟨η, hη, hroom⟩ : ∃ η > 0, ∀ ψ ∈ Φ, ∀ {f g : X → ℝ} {c : ℝ × X} {R : ℝ}
      (H : IsReplacement e f g c R a b N), (∀ y ∈ N, |g y - f y| ≤ η) → ∀ u ∈ Icc (0 : ℝ) 1, ∀ z,
        |ψ (H.push u z) - ψ z| ≤ ε := by
    induction Φ, hΦ using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, fun ψ h => absurd h (notMem_empty _)⟩
    | @insert ψ Φ _ _ ih =>
      obtain ⟨η₁, h1, k1⟩ := ih fun ψ h => hΦc ψ (mem_insert_of_mem _ h)
      obtain ⟨η₂, h2, k2⟩ := IsReplacement.exists_room (e := e) hNc hNt (hΦc ψ (mem_insert _ _)) hε
      refine ⟨min η₁ η₂, lt_min h1 h2, fun ψ' h f g c R H hle => ?_⟩
      rcases h with rfl | h
      · exact k2 H fun y hy => (hle y hy).trans (min_le_right _ _)
      · exact k1 ψ' h H fun y hy => (hle y hy).trans (min_le_left _ _)
  have hε' : 0 < min η (r / 16) := lt_min hη (by linarith)
  have hfoot : ∀ y ∈ ball c.2 r, ∃ z ∈ e.source, (e z).2 = y := fun y hy => by
    have h : (c.1, y) ∈ e.target := ht (mem_ball_iff.2 ⟨mem_ball_self hr, hy⟩)
    exact ⟨_, e.map_target h, by rw [e.right_inv h]⟩
  have hKb : closedBall c.2 (3 * r / 4) ⊆ ball c.2 r := closedBall_subset_ball (by linarith)
  obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := exists_good_over (A := A) (e := e) (ν := ν) (w₀ := w₀)
    (B := ball c.2 (3 * r / 4)) (K := closedBall c.2 (3 * r / 4)) (N := N) (N' := closedBall c.2 (r / 8))
    isOpen_ball ball_subset_closedBall
    (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith)))
    (fun y hy y' hy' => hf y (hKb hy) y' (hKb hy'))
    (hK.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith)))
    (closedBall_subset_ball (by linarith)) (fun y hy => by
      obtain ⟨z, hz, rfl⟩ := hfoot y (closedBall_subset_ball (by linarith) hy)
      refine hcap z hz N (mem_of_superset (isOpen_ball.mem_nhds (show (e z).2 ∈ ball c.2 (r / 4) from
        closedBall_subset_ball (by linarith) hy)) ball_subset_closedBall)) hε'
  have hgf : ∀ y ∈ N, f y ≤ g y ∧ g y ≤ f y + min η (r / 16) := fun y hy => g2 y (hNb hy)
  have H : IsReplacement e f g c (3 * r / 4) a b N :=
    ⟨hbr.trans ht, fun y hy y' hy' => hf y (hKb (ball_subset_closedBall hy)) y'
      (hKb (ball_subset_closedBall hy')), g1, hNc, hNb, g3, by linarith, by linarith,
      fun y hy => ⟨by linarith [(hfN y hy).1], by linarith [(hfN y hy).2]⟩, fun y hy =>
        ⟨by linarith [(hfN y hy).1, (hgf y hy).1],
          by linarith [(hfN y hy).2, (hgf y hy).2, min_le_right η (r / 16)]⟩⟩
  have hS' : ∀ p ∈ ball c (3 * r / 4), e.symm p ∈ S' ↔ p.1 = f p.2 := fun p hp => hS p (hbr hp)
  have him := H.graph_image hS'
  -- the image of a point of the support that is on the surface
  have hpt : ∀ z ∈ S', z ∈ H.supp → (e z).1 = f (e z).2 ∧ H.homeo z = e.symm (g (e z).2, (e z).2) := by
    intro z hzS hz
    obtain ⟨m1, m2⟩ := H.supp_subset hz
    have h3 : (e z).1 = f (e z).2 := (hS' _ m2).1 (by rwa [e.left_inv m1])
    have hzN := (H.mem_supp_iff.1 hz).2.2
    refine ⟨h3, ?_⟩
    obtain ⟨k1, k2⟩ := H.apply_of_mem m1
    rw [← e.left_inv k1, k2, replaceFun_of_mem hzN, h3, bend_self (H.mem_left _ hzN)]
  -- the clauses from the slope
  have hcl : ∀ y ∈ N, (IsRegFoot A e y → HasSmoothSlope A e ν w₀ g y) →
      SmoothClausesAt A (H.homeo '' S') (e.symm (g y, y)) := by
    intro y hy h
    have hgy : (g y, y) ∈ ball c (3 * r / 4) :=
      H.mem_ball_of_mem_Icc (Ioo_subset_Icc_self (H.mem_right y hy)) (hNb hy)
    by_cases hs : e.symm (g y, y) ∈ A.sing
    · exact ⟨clausesAt_of_strict hchart hC H.ball_subset g1 him hgy fun h' => absurd hs h',
        fun h' => absurd hs h'⟩
    · exact smoothClausesAt_of_hasSmoothSlope hchart hC isOpen_ball H.ball_subset him hgy
        (h ⟨_, e.map_target (H.ball_subset hgy), hs, by rw [e.right_inv (H.ball_subset hgy)]⟩)
  refine ⟨H.push, H.speed, ⟨X, _, _, e, a₀, ν, w₀, f, g, c, _, a, b, N, H, hchart, hS',
    fun y hy => (hgf y hy).1, rfl, rfl, rfl⟩, fun ψ hψ => hroom ψ hψ H fun y hy => ?_, fun z hzS hz => ?_,
    fun z hzS hz => ?_⟩
  · rw [abs_of_nonneg (by linarith [(hgf y hy).1])]
    linarith [(hgf y hy).2, min_le_left η (r / 16)]
  · have hy8 : (e z).2 ∈ closedBall c.2 (r / 8) := ball_subset_closedBall hz.2.2
    have hyN : (e z).2 ∈ N := closedBall_subset_closedBall (by linarith) hy8
    have hzK : z ∈ H.supp := H.mem_supp_iff.2 ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hyN⟩
    constructor
    · rw [H.push_one, (hpt z hzS hzK).2]
      exact hcl _ hyN (g5 _ hy8)
    · rw [H.speed_of_mem hzK, abs_ne_zero]
      exact (sub_pos.2 (g4 _ hy8)).ne'
  · rw [H.push_one]
    by_cases hw : H.homeo z ∈ H.sharpen.supp
    · have hwK : H.homeo z ∈ H.supp := by
        obtain ⟨h1, h2, h3⟩ := H.sharpen.mem_supp_iff.1 hw
        exact H.mem_supp_iff.2 ⟨h1, h2, H.moved_subset h3⟩
      have hzK : z ∈ H.supp := by
        by_contra h
        rw [H.eq_self_of_notMem h] at hwK
        exact h hwK
      obtain ⟨h1, h2⟩ := hpt z hzS hzK
      obtain ⟨m1, m2⟩ := H.supp_subset hzK
      have hyN := (H.mem_supp_iff.1 hzK).2.2
      rw [h2]
      refine hcl _ hyN fun hr => g6 _ (hNb hyN) hr ?_
      obtain ⟨z', hz', hzs', he⟩ := hr
      have hzs : z ∉ A.sing := fun h => hzs' (hchart.mem_sing z m1 z' hz' he.symm h)
      exact hasSmoothSlope_of_graph hchart m1 hzs hzS (hz.2 hzs) (isOpen_ball.mem_nhds m2) hS'
    · have hwz : H.homeo z = z := by
        refine H.homeo.injective (H.eq_self fun h => hw (H.sharpen.mem_supp_iff.2 ⟨h.1, h.2.1,
          subset_closure ⟨H.subset h.2.2.1, h.2.2.2⟩⟩))
      rw [hwz]
      refine smoothClausesAt_congr H.sharpen.isCompact_supp.isClosed.isOpen_compl (hwz ▸ hw) (fun w hw => ?_) hz
      exact H.mem_image_iff S' fun k => hw (H.sharpen.mem_supp_iff.2 ⟨k.1, k.2.1,
        subset_closure ⟨H.subset k.2.2.1, k.2.2.2⟩⟩)

/-- **The box in one chart**, in a given neighbourhood `W` of `x ∈ S`. -/
theorem exists_box_of_chart [LocallyCompactSpace M] [LocallyCompactSpace X]
    (hs : IsSided C S P F) (hC : C.toPrecausality = A.precausality) (hchart : IsStaticChart A e a₀ ν w₀)
    (hcap : ∀ z ∈ e.source, ∀ n ∈ 𝓝 (e z).2, ∃ ρ > 0, ball (e z).2 ρ ⊆ n ∧ IsCapCentre A e ν w₀ (e z).2 ρ)
    {x : M} (hxe : x ∈ e.source) (hxS : x ∈ S) {W : Set M} (hW : W ∈ 𝓝 x) :
    ∃ b : Box A C P F, x ∈ b.V ∧ b.W ⊆ W := by
  obtain ⟨f, ρ, hgr⟩ := exists_isGraphAt_of_isSided hs (hchart.iso C hC) hxe hxS
  obtain ⟨K₀, hK₀, hK₀x⟩ := exists_compact_mem_nhds (e x).2
  obtain ⟨ρ₂, hρ₂, hKb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hK₀x
  have hW' : e.symm ⁻¹' W ∈ 𝓝 (e x) := by
    have := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at this
    exact this hW
  obtain ⟨ρ₃, hρ₃, hWb⟩ := Metric.mem_nhds_iff.1 hW'
  set c := e x with hc
  obtain ⟨r, hr, hr1, hr2, hr3⟩ : ∃ r > 0, 3 * r ≤ ρ ∧ r ≤ ρ₂ ∧ 3 * r ≤ ρ₃ := by
    refine ⟨min (ρ / 3) (min ρ₂ (ρ₃ / 3)), lt_min (by linarith [hgr.1]) (lt_min hρ₂ (by linarith)), ?_, ?_, ?_⟩
    · linarith [min_le_left (ρ / 3) (min ρ₂ (ρ₃ / 3))]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · linarith [(min_le_right (ρ / 3) (min ρ₂ (ρ₃ / 3))).trans (min_le_right _ _)]
  have hKc : IsCompact (closedBall c.2 r) :=
    hK₀.of_isClosed_subset isClosed_closedBall ((closedBall_subset_closedBall hr2).trans hKb)
  have h3t : ball c (3 * r) ⊆ e.target := (ball_subset_ball hr1).trans hgr.2.1
  have h3W : ∀ p ∈ ball c (3 * r), e.symm p ∈ W := fun p hp => hWb (ball_subset_ball hr3 hp)
  have hin : ∀ y ∈ closedBall c.2 r, ∀ t, |t - c.1| ≤ r → (t, y) ∈ ball c (3 * r) := fun y hy t h =>
    mem_ball_iff.2 ⟨by rw [mem_ball, Real.dist_eq]; linarith, closedBall_subset_ball (by linarith) hy⟩
  have hfc : c.1 = f c.2 := (hgr.2.2.1 _ (mem_ball_self hgr.1)).1 (by rw [e.left_inv hxe]; exact hxS)
  have hfd : ∀ y ∈ closedBall c.2 r, |f y - c.1| < (dist y c.2 + r) / 2 := fun y hy => by
    have hd : dist y c.2 ≤ r := hy
    by_cases h : y = c.2
    · rw [h, ← hfc, sub_self, abs_zero, dist_self]; linarith
    · have := hgr.2.2.2 y (closedBall_subset_ball (by linarith) hy) _ (mem_ball_self hgr.1) h
      rw [← hfc] at this; linarith
  have hside : ∀ y ∈ closedBall c.2 r, ∀ t, |t - c.1| ≤ r →
      (e.symm (t, y) ∈ F ↔ f y < t) ∧ (e.symm (t, y) ∈ P ↔ t < f y) := fun y hy t h => by
    have hd : dist y c.2 ≤ r := hy
    exact (sides_iff hs hchart hC h3t (fun p hp => hgr.2.2.1 p (ball_subset_ball hr1 hp)) (hin y hy t h)
      (hin y hy _ (by linarith [hfd y hy]))).2
  have h0 : ∀ y ∈ closedBall c.2 r, 0 ≤ (dist y c.2 + r) / 2 ∧ (dist y c.2 + r) / 2 ≤ r := fun y hy => by
    have hd : dist y c.2 ≤ r := hy
    constructor <;> linarith [dist_nonneg (x := y) (y := c.2)]
  have hup : ∀ y ∈ closedBall c.2 r, |c.1 + (dist y c.2 + r) / 2 - c.1| ≤ r := fun y hy => by
    rw [add_sub_cancel_left, abs_of_nonneg (h0 y hy).1]; exact (h0 y hy).2
  have hdn : ∀ y ∈ closedBall c.2 r, |c.1 - (dist y c.2 + r) / 2 - c.1| ≤ r := fun y hy => by
    rw [sub_sub_cancel_left, abs_neg, abs_of_nonneg (h0 y hy).1]; exact (h0 y hy).2
  set D : Set M := e.source ∩ e ⁻¹' (Ioo (c.1 - 11 * r / 16) (c.1 + 11 * r / 16) ×ˢ ball c.2 (r / 8))
    with hD
  have hDo : IsOpen D := e.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_ball)
  have hxD : x ∈ D := ⟨hxe, ⟨by show _ < c.1; linarith, by show c.1 < _; linarith⟩, mem_ball_self (by linarith)⟩
  obtain ⟨V, hV, hVc, hVD⟩ := exists_mem_nhds_isClosed_subset (hDo.mem_nhds hxD)
  have hbox : ∀ t ∈ Icc (c.1 - 11 * r / 16) (c.1 + 11 * r / 16), |t - c.1| ≤ r := fun t h => by
    rw [abs_le]; constructor <;> linarith [h.1, h.2]
  have h4 : closedBall c.2 (r / 4) ⊆ closedBall c.2 r := closedBall_subset_closedBall (by linarith)
  let b : Box A C P F :=
    { K := e.symm '' (Icc (c.1 - 11 * r / 16) (c.1 + 11 * r / 16) ×ˢ closedBall c.2 (r / 4))
      D := D
      V := interior V
      Tp := (fun y => e.symm (c.1 + (dist y c.2 + r) / 2, y)) '' closedBall c.2 r
      Tm := (fun y => e.symm (c.1 - (dist y c.2 + r) / 2, y)) '' closedBall c.2 r
      isCompact_supp := (isCompact_Icc.prod (hKc.of_isClosed_subset isClosed_closedBall h4)).image_of_continuousOn
        (e.continuousOn_symm.mono fun p hp => h3t (hin _ (h4 hp.2) _ (hbox _ hp.1)))
      isOpen_core := hDo
      isOpen_nucleus := isOpen_interior
      closure_subset := (closure_minimal interior_subset hVc).trans hVD
      isCompact_top := hKc.image_of_continuousOn (e.continuousOn_symm.comp (by fun_prop)
        fun y hy => h3t (hin y hy _ (hup y hy)))
      top_subset := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hside y hy _ (hup y hy)).1.2 (by linarith [(abs_lt.1 (hfd y hy)).2])
      bot_subset := by
        rintro _ ⟨y, hy, rfl⟩
        exact (hside y hy _ (hdn y hy)).2.2 (by linarith [(abs_lt.1 (hfd y hy)).1])
      step := by
        intro S' P' F' hs' hu' hTp hTm Φ hΦ hΦc ε hε
        obtain ⟨f', h1, h2, h3⟩ := exists_graph_of_isSided hs' hchart hC h3t
          (fun p _ => hu' ▸ mem_univ _) (lo := fun y => c.1 - (dist y c.2 + r) / 2)
          (hi := fun y => c.1 + (dist y c.2 + r) / 2)
          (fun y hy => ⟨by have := mem_ball.1 hy; linarith,
            hTm ⟨y, ball_subset_closedBall hy, rfl⟩⟩)
          (fun y hy => ⟨by have := mem_ball.1 hy; linarith,
            hTp ⟨y, ball_subset_closedBall hy, rfl⟩⟩)
          (fun y _ => by linarith [dist_nonneg (x := y) (y := c.2)])
        refine exists_step hchart hC hcap hr ((ball_subset_ball (by linarith)).trans h3t) hKc h1 h3
          (fun y hy => ?_) hΦ hΦc hε
        have hd : dist y c.2 ≤ r / 4 := hy
        have := h2 y (closedBall_subset_ball (by linarith) hy)
        exact ⟨by linarith [this.1], by linarith [this.2]⟩ }
  refine ⟨b, mem_interior_iff_mem_nhds.2 hV, ?_⟩
  rintro z ((⟨p, hp, rfl⟩ | hz) | ⟨y, hy, rfl⟩)
  · exact h3W _ (hin _ (h4 hp.2) _ (hbox _ hp.1))
  · have := h3W (e z) (hin _ (ball_subset_closedBall (ball_subset_ball (by linarith) hz.2.2)) _
      (hbox _ (Ioo_subset_Icc_self hz.2.1)))
    rwa [e.left_inv hz.1] at this
  · exact h3W _ (hin y hy _ (hup y hy))

/-- The box that does nothing: it only needs a static chart. -/
theorem exists_emptyBox_of_chart (hchart : IsStaticChart A e a₀ ν w₀) :
    ∃ b : Box A C P F, b.W = ∅ := by
  have H : IsReplacement e (fun _ => 0) (fun _ => 0) (0, a₀) 0 1 (-1) ∅ :=
    ⟨by simp, by simp, by simp, isCompact_empty, empty_subset _, by simp, by simp, by simp,
      by simp, by simp⟩
  have hK : H.supp = ∅ := by simp [IsReplacement.supp]
  refine ⟨⟨∅, ∅, ∅, ∅, ∅, isCompact_empty, isOpen_empty, isOpen_empty, by simp, isCompact_empty,
    empty_subset _, empty_subset _, fun S' P' F' _ _ _ _ Φ _ _ ε hε => ⟨H.push, H.speed, ⟨X, _, _, e, a₀, ν,
      w₀, _, _, _, _, _, _, _, H, hchart, by simp, by simp, hK.symm, rfl, rfl⟩, fun ψ _ u _ z => ?_,
      fun z _ h => h.elim, fun z _ hz => ?_⟩⟩, by simp [Box.W]⟩
  · rw [H.push_eq_self u (by rw [hK]; exact notMem_empty _), sub_self, abs_zero]; exact hε.le
  · have h : ∀ z, H.push 1 z = z := fun z => H.push_eq_self 1 (by rw [hK]; exact notMem_empty _)
    rw [h z, show H.push 1 '' S' = S' by rw [image_congr fun z _ => h z, image_id']]
    exact hz

end Chart

/-- **At every point of a sided surface there is a box**, in any neighbourhood; line points included. -/
theorem exists_box [LocallyCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F) {x : M} (hxS : x ∈ S) {W : Set M}
    (hW : W ∈ 𝓝 x) : ∃ b : Box A C P F, x ∈ b.V ∧ b.W ⊆ W := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, _, e, hxe, -, hchart, hap, -⟩ := exists_isStaticChart_singular hA hx
    refine exists_box_of_chart hs hC hchart (fun z hz n hn => ?_) hxe hxS hW
    by_cases hzs : z ∈ A.sing
    · obtain ⟨ρ, hρ, hb⟩ := Metric.mem_nhds_iff.1 hn
      refine ⟨ρ, hρ, hb, ?_⟩
      rw [(hap z hz).2 hzs]
      exact isCapCentre_apex hchart hap ρ
    · exact exists_isCapCentre_regular hchart ⟨z, hz, hzs, rfl⟩ hn
  · obtain ⟨e, ν, w₀, hxe, hchart, hreg⟩ := exists_isStaticChart_regular hx
    exact exists_box_of_chart hs hC hchart (fun z hz n hn =>
      exists_isCapCentre_regular hchart ⟨z, hz, hreg hz, rfl⟩ hn) hxe hxS hW

theorem exists_emptyBox (hA : A.IsParticleStructure) (x : M) :
    ∃ b : Box A C P F, b.W = ∅ := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, _, e, -, -, hchart, -⟩ := exists_isStaticChart_singular hA hx
    exact exists_emptyBox_of_chart hchart
  · obtain ⟨e, ν, w₀, -, hchart, -⟩ := exists_isStaticChart_regular hx
    exact exists_emptyBox_of_chart hchart

/-- **The boxes, all fixed before any step**: a locally finite sequence whose nuclei cover `S`, compact or
not. -/
theorem exists_boxes [LocallyCompactSpace M] [SigmaCompactSpace M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F)
    (hcl : IsClosed S) (hne : S.Nonempty) :
    ∃ b : ℕ → Box A C P F, (LocallyFinite fun i => (b i).W) ∧ ∀ z ∈ S, ∃ k, z ∈ (b k).V := by
  obtain ⟨x₀, -⟩ := hne
  obtain ⟨b₀, hb₀⟩ := exists_emptyBox (C := C) (P := P) (F := F) hA x₀
  let E := (CompactExhaustion.choice M).shiftr
  have hE0 : E 0 = ∅ := rfl
  have hEm : ∀ m, E (m - 1) ⊆ interior (E m) := fun m => by
    cases m with
    | zero => rw [show 0 - 1 = 0 from rfl, hE0]; exact empty_subset _
    | succ m => exact E.subset_interior_succ m
  let T : ℕ → Set M := fun m => S ∩ (E (m + 1) \ interior (E m))
  have hTc : ∀ m, IsCompact (T m) := fun m =>
    ((E.isCompact (m + 1)).diff isOpen_interior).inter_left hcl
  have hbox : ∀ m, ∀ x ∈ T m, ∃ b : Box A C P F, x ∈ b.V ∧ b.W ⊆ (E (m - 1))ᶜ := by
    rintro m x ⟨hx, -, hxE⟩
    exact exists_box hA hC hs hx ((E.isCompact _).isClosed.isOpen_compl.mem_nhds fun h => hxE (hEm m h))
  haveI : Nonempty (Box A C P F) := ⟨b₀⟩
  choose! B hBV hBE using hbox
  have hcov := fun m => (hTc m).elim_nhds_subcover (fun x => (B m x).V) fun x hx =>
    (B m x).isOpen_nucleus.mem_nhds (hBV m x hx)
  choose t htT htc using hcov
  obtain ⟨enc, henc⟩ := exists_injective_nat (Σ m, t m)
  classical
  let b : ℕ → Box A C P F := fun k => if h : ∃ i, enc i = k then B h.choose.1 h.choose.2 else b₀
  have hb : ∀ i : Σ m, t m, b (enc i) = B i.1 i.2 := fun i => by
    have hi : ∃ j, enc j = enc i := ⟨i, rfl⟩
    have e : hi.choose = i := henc hi.choose_spec
    show (if h : ∃ j, enc j = enc i then B h.choose.1 h.choose.2 else b₀) = _
    rw [dif_pos hi, e]
  refine ⟨b, fun x => ?_, fun z hz => ?_⟩
  · obtain ⟨n, hn⟩ := E.exists_mem_nhds x
    refine ⟨E n, hn, ?_⟩
    refine (Finset.finite_toSet (((Finset.range (n + 1)).sigma fun m => (t m).attach).image
        fun i : (Σ m, t m) => enc i)).subset ?_
    rintro k ⟨y, hyK, hyE⟩
    by_cases h : ∃ i, enc i = k
    · obtain ⟨i, rfl⟩ := h
      refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, ?_, rfl⟩)
      refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 ?_, Finset.mem_attach _ _⟩
      by_contra hlt
      simp only [hb i] at hyK
      exact hBE i.1 i.2 (htT _ _ i.2.2) hyK (E.subset (by omega) hyE)
    · have : b k = b₀ := dif_neg h
      simp only [this, hb₀] at hyK
      exact absurd hyK (notMem_empty _)
  · have hzT : z ∈ T (E.find z - 1) := by
      have h0 : E.find z ≠ 0 := fun h => by
        have := E.mem_find z
        rw [h, hE0] at this
        exact this
      refine ⟨hz, ?_, fun h => ?_⟩
      · rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]; exact E.mem_find z
      · have := E.mem_iff_find_le.1 (interior_subset h)
        omega
    obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (htc _ hzT)
    exact ⟨enc ⟨_, x, hx⟩, by rw [hb]; exact hzx⟩

end Boxes

/-! ## 5. The recursion -/

section Recursion

variable {M : Type*} [TopologicalSpace M]

/-- **A recursion on the homeomorphism already built.** If from each `h` with `Inv k h` there is a next step
`γ`, `ℓ` with the property `R k h`, and `Inv (k + 1)` holds after it, there is a sequence of steps, each made
after the preceding ones. -/
theorem exists_steps {Inv : ℕ → (M ≃ₜ M) → Prop} {R : ℕ → (M ≃ₜ M) → (ℝ → M ≃ₜ M) → (M → ℝ) → Prop}
    (h0 : Inv 0 (Homeomorph.refl M))
    (hstep : ∀ k h, Inv k h → ∃ γ ℓ, R k h γ ℓ ∧ Inv (k + 1) (h.trans (γ 1))) :
    ∃ (γ : ℕ → ℝ → M ≃ₜ M) (ℓ : ℕ → M → ℝ), ∀ k, Inv k (stack γ (fun _ => 1) k) ∧
      R k (stack γ (fun _ => 1) k) (γ k) (ℓ k) := by
  haveI : Nonempty (ℝ → M ≃ₜ M) := ⟨fun _ => Homeomorph.refl M⟩
  choose! G L hG using hstep
  let st : ℕ → M ≃ₜ M := fun k => Nat.rec (Homeomorph.refl M) (fun k h => h.trans (G k h 1)) k
  have hst : ∀ k, stack (fun k => G k (st k)) (fun _ => 1) k = st k := fun k => by
    induction k with
    | zero => rfl
    | succ k ih =>
      show (stack (fun k => G k (st k)) (fun _ => 1) k).trans _ = _
      rw [ih]
  have hI : ∀ k, Inv k (st k) := fun k => by
    induction k with
    | zero => exact h0
    | succ k ih => exact (hG k _ ih).2
  exact ⟨fun k => G k (st k), fun k => L k (st k), fun k => by
    rw [hst]; exact ⟨hI k, (hG k _ (hI k)).1⟩⟩

variable {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S P F : Set M}

/-- A raising is the identity off its support, and keeps the support and the singular set. -/
theorem IsRaising.facts [T2Space M] {K : Set M} {γ : ℝ → M ≃ₜ M} {ℓ : M → ℝ} (h : IsRaising A S K γ ℓ)
    (u : ℝ) (z : M) : (z ∉ K → γ u z = z) ∧ (z ∈ K → γ u z ∈ K) ∧ (γ u z ∈ A.sing ↔ z ∈ A.sing) := by
  obtain ⟨X, _, _, e, a₀, ν, w₀, f, g, c, R, a, b, N, H, hchart, -, -, rfl, rfl, -⟩ := h
  refine ⟨fun hz => H.push_eq_self u hz, fun hz => ?_, (H.interp u).mem_sing_iff hchart z⟩
  by_contra hn
  have h1 := (H.push u).injective (H.push_eq_self u hn)
  exact hn (h1.symm ▸ hz)

/-- **The smoothing of a sided surface**, rough or not, compact or not. `S` closed, with sides `P`, `F`
that fill `M`, `Z ⊆ F` closed. There is an infinite composition `H` of raisings whose limit `H(S)` is a
smooth space-like surface, `C^∞` off the lines; `Z` is still in its future side, every point of `S` has
moved to its chronological future, and the singular set is kept. -/
theorem exists_smoothing [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ)
    (hcl : IsClosed S) (hne : S.Nonempty) {Z : Set M} (hZ : IsClosed Z) (hZF : Z ⊆ F) :
    ∃ (K : ℕ → Set M) (γ : ℕ → ℝ → M ≃ₜ M) (ℓ : ℕ → M → ℝ) (φ : M → ℝ) (H : M ≃ₜ M),
      IsPushSeq C S P F K (fun _ => 1) γ ℓ φ H ∧ IsSmoothSpacelikeSurface A (H '' S) ∧ Z ⊆ H '' F ∧
      (∀ z ∈ S, C.lt ⊤ z (H z)) ∧ ∀ z, H z ∈ A.sing ↔ z ∈ A.sing := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨b, hlf, hcov⟩ := exists_boxes hA hC hs hcl hne
  have hKW : ∀ i, (b i).K ⊆ (b i).W := fun i z h => Or.inl (Or.inl h)
  have hDW : ∀ i, (b i).D ⊆ (b i).W := fun i z h => Or.inl (Or.inr h)
  have hTW : ∀ i, (b i).Tp ⊆ (b i).W := fun i z h => Or.inr h
  obtain ⟨φ, hφ, hφc, hφK⟩ := exists_exhaustion (hlf.subset hKW)
  -- the marks
  have hTcl : IsClosed (Z ∪ ⋃ i, (b i).Tp) :=
    hZ.union ((hlf.subset hTW).isClosed_iUnion fun i => (b i).isCompact_top.isClosed)
  have hTF : Z ∪ ⋃ i, (b i).Tp ⊆ F := union_subset hZF (iUnion_subset fun i => (b i).top_subset)
  obtain ⟨θ, hθ0, hθ1, -⟩ := exists_continuous_zero_one_of_isClosed hs.isOpen_future.isClosed_compl hTcl
    (disjoint_left.2 fun z h h' => h (hTF h'))
  have hχ := fun i => exists_continuous_zero_one_of_isClosed (b i).isOpen_core.isClosed_compl
    (isClosed_closure (s := (b i).V)) (disjoint_left.2 fun z h h' => h ((b i).closure_subset h'))
  choose χ hχ0 hχ1 _ using hχ
  have hpow : ∀ k : ℕ, ((1 : ℝ) / 2) ^ (k + 1) = 2 * (1 / 2) ^ (k + 2) := fun k => by
    rw [pow_succ _ (k + 1)]; ring
  have hpos : ∀ k : ℕ, (0 : ℝ) < (1 / 2) ^ k := fun k => by positivity
  -- the accumulated change of a function
  have hadd : ∀ (ψ : M → ℝ) (k : ℕ) (h : M ≃ₜ M) (γ : M ≃ₜ M),
      (∀ z, |ψ (h z) - ψ z| ≤ 1 / 2 - (1 / 2) ^ (k + 1)) → (∀ z, |ψ (γ z) - ψ z| ≤ (1 / 2) ^ (k + 2)) →
        ∀ z, |ψ (h.trans γ z) - ψ z| ≤ 1 / 2 - (1 / 2) ^ (k + 1 + 1) := by
    intro ψ k h γ h1 h2 z
    have k1 := h1 z
    have k2 := h2 (h z)
    have k3 := abs_sub_le (ψ (γ (h z))) (ψ (h z)) (ψ z)
    rw [hpow] at k1
    rw [show k + 1 + 1 = k + 2 from rfl, Homeomorph.trans_apply]
    linarith
  -- the marks in the future side
  have hmark : ∀ (h : M ≃ₜ M) (k : ℕ), (∀ z, |θ (h z) - θ z| ≤ 1 / 2 - (1 / 2) ^ (k + 1)) →
      Z ∪ ⋃ i, (b i).Tp ⊆ h '' F := fun h k hh t ht => by
    refine ⟨h.symm t, ?_, h.apply_symm_apply t⟩
    by_contra hF
    have h2 := hh (h.symm t)
    rw [h.apply_symm_apply, hθ1 ht, hθ0 hF] at h2
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, abs_one] at h2
    linarith [hpos (k + 1)]
  let Inv : ℕ → (M ≃ₜ M) → Prop := fun k h => IsSided C (h '' S) (h '' P) (h '' F) ∧
    h '' P ∪ h '' S ∪ h '' F = univ ∧ P ⊆ h '' P ∧ (∀ z, |θ (h z) - θ z| ≤ 1 / 2 - (1 / 2) ^ (k + 1)) ∧
    ∀ i z, |χ i (h z) - χ i z| ≤ 1 / 2 - (1 / 2) ^ (k + 1)
  let R : ℕ → (M ≃ₜ M) → (ℝ → M ≃ₜ M) → (M → ℝ) → Prop := fun k h γ ℓ =>
    IsRaising A (h '' S) (b k).K γ ℓ ∧ (∀ z, ∀ u ∈ Icc (0 : ℝ) 1, |φ (γ u z) - φ z| ≤ (1 / 2) ^ (k + 1)) ∧
      (∀ z ∈ h '' S, z ∈ (b k).D → SmoothClausesAt A (γ 1 '' (h '' S)) (γ 1 z) ∧ ℓ z ≠ 0) ∧
      ∀ z ∈ h '' S, SmoothClausesAt A (h '' S) z → SmoothClausesAt A (γ 1 '' (h '' S)) (γ 1 z)
  have h0 : Inv 0 (Homeomorph.refl M) := by
    refine ⟨by simpa using hs, by simpa using hu, by simp, fun z => by simp, fun i z => by simp⟩
  have hstep : ∀ k h, Inv k h → ∃ γ ℓ, R k h γ ℓ ∧ Inv (k + 1) (h.trans (γ 1)) := by
    rintro k h ⟨i1, i2, i3, i4, i5⟩
    have hfin : {i | ((b i).D ∩ (b k).K).Nonempty}.Finite :=
      (hlf.subset hDW).finite_nonempty_inter_compact (b k).isCompact_supp
    obtain ⟨γ, ℓ, r1, r2, r3, r4⟩ := (b k).step _ _ _ i1 i2
      (((subset_iUnion (fun i => (b i).Tp) k).trans subset_union_right).trans (hmark h k i4))
      ((b k).bot_subset.trans i3)
      (insert φ (insert ⇑θ ((fun i => ⇑(χ i)) '' {i | ((b i).D ∩ (b k).K).Nonempty})))
      (((hfin.image _).insert _).insert _) (by
        rintro ψ (rfl | rfl | ⟨i, -, rfl⟩)
        · exact hφ
        · exact θ.continuous
        · exact (χ i).continuous) _ (hpos (k + 2))
    have hu1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hP := r1.isPushStep i1 hC
    have e : ∀ T : Set M, h.trans (γ 1) '' T = γ 1 '' (h '' T) := fun T => by
      rw [image_image]; rfl
    refine ⟨γ, ℓ, ⟨r1, fun z u hu => ?_, r3, r4⟩, ?_, ?_, ?_, hadd _ k h _ i4 fun z => ?_,
      fun i => hadd _ k h _ (i5 i) fun z => ?_⟩
    · have := r2 φ (mem_insert _ _) u hu z
      rw [hpow]; linarith [hpos (k + 2)]
    · rw [e, e, e]; exact hP.sided_push
    · rw [e, e, e, hP.image_union' 1, i2]
    · rw [e]; exact i3.trans hP.past_subset_image
    · exact r2 _ (mem_insert_of_mem _ (mem_insert _ _)) 1 hu1 z
    · by_cases hi : ((b i).D ∩ (b k).K).Nonempty
      · exact r2 _ (mem_insert_of_mem _ (mem_insert_of_mem _ ⟨i, hi, rfl⟩)) 1 hu1 z
      · have hoff : ∀ w ∈ (b k).K, χ i w = 0 := fun w hw => hχ0 i fun h => hi ⟨w, h, hw⟩
        by_cases hz : z ∈ (b k).K
        · rw [hoff z hz, hoff _ ((IsRaising.facts r1 1 z).2.1 hz), sub_self, abs_zero]; exact (hpos _).le
        · rw [(IsRaising.facts r1 1 z).1 hz, sub_self, abs_zero]; exact (hpos _).le
  obtain ⟨γ, ℓ, hall⟩ := exists_steps h0 hstep
  have hR := isPushRoom hs hC (fun k => (hall k).2.1) hφ hφc (fun k z hz => hφK k z hz)
    fun k => (hall k).2.2.1
  obtain ⟨H, hH⟩ := hR.exists_limit
  -- every point of `S` is in the good part of its box, when the turn of the box comes
  have hgood : ∀ z ∈ S, ∃ i, stack γ (fun _ => 1) i z ∈ (b i).D := fun z hz => by
    obtain ⟨i, hi⟩ := hcov z hz
    refine ⟨i, ?_⟩
    by_contra hn
    have h1 := (hall i).1.2.2.2.2 i z
    rw [hχ0 i hn, hχ1 i (subset_closure hi)] at h1
    simp only [Pi.one_apply, Pi.zero_apply, zero_sub, abs_neg, abs_one] at h1
    linarith [hpos (i + 1)]
  refine ⟨_, γ, ℓ, φ, H, hH, isSmoothSpacelikeSurface_limit hH hcl ?_, fun t ht => ?_, fun z hz => ?_, fun z => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨i, hi⟩ := hgood z hz
    have key : ∀ n, i + 1 ≤ n →
        SmoothClausesAt A (stack γ (fun _ => 1) n '' S) (stack γ (fun _ => 1) n z) := fun n hn => by
      induction n, hn using Nat.le_induction with
      | base =>
        rw [image_stack_succ, stack_succ]
        exact ((hall i).2.2.2.1 _ ⟨z, hz, rfl⟩ hi).1
      | succ n _ ih =>
        rw [image_stack_succ, stack_succ]
        exact (hall n).2.2.2.2 _ ⟨z, hz, rfl⟩ ih
    obtain ⟨n, hn, h1, h2⟩ := exists_index φ z (H z) (i + 1)
    refine ⟨n, by linarith, ?_⟩
    have := key n hn
    rwa [← hH.limit n z (by linarith)] at this
  · obtain ⟨n, -, hn, -⟩ := exists_index φ t t 0
    rw [hH.mem_image_iff _ (n := n) (by linarith)]
    exact hmark _ n (hall n).1.2.2.2.1 (Or.inl ht)
  · obtain ⟨i, hi⟩ := hgood z hz
    have h1 := (hH.step i).lt_push ⟨z, hz, rfl⟩ ((hall i).2.2.2.1 _ ⟨z, hz, rfl⟩ hi).2
      ⟨zero_le_one, le_rfl⟩ one_ne_zero
    have h2 : C.lt ⊤ (stack γ (fun _ => 1) i z) (H z) := by
      rcases hH.eq_or_lt (i + 1) z with h | h
      · rw [h]; exact h1
      · exact C.lt_trans h1 h
    rcases (hH.chain i).eq_or_lt_stack (Nat.zero_le i) le_rfl z with h | h
    · rwa [h] at h2
    · exact C.lt_trans h h2
  · obtain ⟨n, -, hn, -⟩ := exists_index φ z z 0
    rw [hH.limit n z (by linarith)]
    have key : ∀ n, stack γ (fun _ => 1) n z ∈ A.sing ↔ z ∈ A.sing := fun n => by
      induction n with
      | zero => exact Iff.rfl
      | succ n ih => rw [stack_succ]; exact (IsRaising.facts (hall n).2.1 1 _).2.2.trans ih
    exact key n

end Recursion

/-! ## 6. The statements -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S : Set M}

/-- **A smooth Cauchy surface**: a Cauchy surface of record which is a `C^∞` embedded space-like surface off
the singular lines. -/
def IsSmoothCauchySurfaceFor (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S : Set M) : Prop :=
  A.IsCauchySurfaceFor C S ∧ IsSpacelikeSmooth A (S ∩ A.singᶜ)

/-- **The printed definition** (l.2451) with « smooth » (l.2369) read `C^∞`: a smooth space-like surface,
acausal, met by every inextensible causal curve. -/
theorem isSmoothCauchySurfaceFor_iff_printed (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) :
    IsSmoothCauchySurfaceFor A C S ↔ IsSmoothSpacelikeSurface A S ∧ A.IsAcausal S ∧
      ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (c '' I ∩ S).Nonempty := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨isSmoothSpacelikeSurface_iff.2 ⟨h1.2.1, h2⟩, h1.2.2.1, fun I c hc => (h1.2.2.2.2.2 I c hc).exists⟩
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := isSmoothSpacelikeSurface_iff.1 h1
    have ht := (isTopCauchySurfaceFor_iff_printed hA hC).2 ⟨⟨h4.1, h4.isLocallyAchronal⟩, h2, h3⟩
    exact ⟨⟨hC, h4, ht.2.2⟩, h5⟩

/-- **Smoothing a Cauchy surface.** `M` Hausdorff and second countable, `A` a particle structure at κ = −1,
`C` its Causality of record, `S` achronal and met exactly once by every inextensible causal curve: rough or
not, compact or not. In every open `O ⊇ S` there is a smooth Cauchy surface `H(S)`, `C^∞` off the lines, `H` a
homeomorphism of `M` that keeps the singular set and sends each point of `S` to its chronological future. -/
theorem exists_isSmoothCauchySurfaceFor [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S) (hS : C.IsCauchySurface S)
    {O : Set M} (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ H : M ≃ₜ M, IsSmoothCauchySurfaceFor A C (H '' S) ∧ H '' S ⊆ O ∧ (∀ z ∈ S, C.lt ⊤ z (H z)) ∧
      ∀ z, H z ∈ A.sing ↔ z ∈ A.sing := by
  obtain ⟨hu, hs, -, hcl, hac⟩ := sides_and_graph hA hC hach hS
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨Homeomorph.refl M, by
      rw [image_empty]
      exact ⟨isCauchySurfaceFor_of_isSided hC (isSpacelikeSurface_of_clausesAt hcl fun z hz => hz.elim) hs hS,
        fun z hz => hz.1.elim⟩, by simp, fun z hz => hz.elim, fun z => Iff.rfl⟩
  obtain ⟨Z, hZ, hZF, hend⟩ := exists_obstacle hA hC hach hS hO hSO
  obtain ⟨K, γ, ℓ, φ, H, hH, hsp, hZH, hlt, hsing⟩ := exists_smoothing hA hC hs hu hcl hne hZ hZF
  obtain ⟨hsp1, hsp2⟩ := isSmoothSpacelikeSurface_iff.1 hsp
  obtain ⟨h1, h2⟩ := hend hH hsp1 hZH
  exact ⟨H, ⟨h1, hsp2⟩, h2, hlt, hsing⟩

/-- **A Cauchy surface, smooth or not, exists if and only if a smooth one exists** (l.2472–2473). -/
theorem exists_isTopCauchySurfaceFor_iff_smooth [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    (∃ S, IsTopCauchySurfaceFor A C S) ↔ ∃ S, IsSmoothCauchySurfaceFor A C S := by
  refine ⟨fun ⟨S, hS⟩ => ?_, fun ⟨S, hS⟩ => ⟨S, isTopCauchySurfaceFor_of_record hS.1⟩⟩
  obtain ⟨H, h, -⟩ := exists_isSmoothCauchySurfaceFor hA hC hS.2.2.2.2.1 hS.2.2.2.2.2 isOpen_univ
    (subset_univ S)
  exact ⟨_, h⟩

/-- **So does the definition of record**, whose surfaces are `C¹`: the three notions of globally hyperbolic
spacetime are the same. -/
theorem isGloballyHyperbolicFor_iff_smooth [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    A.IsGloballyHyperbolicFor C ↔ ∃ S, IsSmoothCauchySurfaceFor A C S :=
  ⟨fun ⟨S, hS⟩ => (exists_isTopCauchySurfaceFor_iff_smooth hA hC).1 ⟨S, isTopCauchySurfaceFor_of_record hS⟩,
    fun ⟨S, hS⟩ => ⟨S, hS.1⟩⟩

theorem exists_isTopCauchySurfaceFor_iff [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    (∃ S, IsTopCauchySurfaceFor A C S) ↔ A.IsGloballyHyperbolicFor C :=
  (exists_isTopCauchySurfaceFor_iff_smooth hA hC).trans (isGloballyHyperbolicFor_iff_smooth hA hC).symm

/-- The same with no Causality given: `A.IsGloballyHyperbolic` asks for some `C`, which is unique. -/
theorem exists_isTopCauchySurfaceFor_iff_isGloballyHyperbolic [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) :
    (∃ C S, IsTopCauchySurfaceFor A C S) ↔ A.IsGloballyHyperbolic :=
  exists_congr fun _ => ⟨fun ⟨S, hS⟩ => (exists_isTopCauchySurfaceFor_iff hA hS.1).1 ⟨S, hS⟩,
    fun ⟨S, hS⟩ => (exists_isTopCauchySurfaceFor_iff hA hS.1).2 ⟨S, hS⟩⟩

/-- **The remark of l.2469–2474**, « acausal » kept and « smooth » being `C^∞` off the singular lines. `M`
Hausdorff and second countable, `A` a particle structure at κ = −1, `C` its Causality of record.
* The definition « generalized for non-smooth locally achronal closed subsets », in the printed words: `S` is
  closed and locally achronal, acausal, and meets every inextensible causal curve; and the smooth Cauchy
  surfaces are those which are smooth space-like surfaces.
* « Singular spacetimes admitting a non-smooth Cauchy surface also admits a smooth one »: one exists if and
  only if a smooth one exists, and if and only if one of record, `C¹`, exists: « the same notion of globally
  hyperbolic spacetimes ».
* More: in every open `O ⊇ S` there is a smooth one, the image of `S` by a homeomorphism of `M` that keeps the
  singular set, and `S` is in its chronological past. -/
theorem defined_cauchy_surfaces_smooth [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) :
    (∀ S : Set M, (IsTopCauchySurfaceFor A C S ↔ (IsClosed S ∧ A.IsLocallyAchronal S) ∧ A.IsAcausal S ∧
        ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible ⊤ I c → (c '' I ∩ S).Nonempty) ∧
      (IsSmoothCauchySurfaceFor A C S ↔ IsSmoothSpacelikeSurface A S ∧ IsTopCauchySurfaceFor A C S)) ∧
    ((∃ S, IsTopCauchySurfaceFor A C S) ↔ ∃ S, IsSmoothCauchySurfaceFor A C S) ∧
    ((∃ S, IsTopCauchySurfaceFor A C S) ↔ A.IsGloballyHyperbolicFor C) ∧
    ∀ S : Set M, IsTopCauchySurfaceFor A C S → ∀ O : Set M, IsOpen O → S ⊆ O → ∃ H : M ≃ₜ M,
      IsSmoothCauchySurfaceFor A C (H '' S) ∧ H '' S ⊆ O ∧ S ⊆ C.Iminus ⊤ (H '' S) ∧
        ∀ z, H z ∈ A.sing ↔ z ∈ A.sing := by
  refine ⟨fun S => ⟨isTopCauchySurfaceFor_iff_printed hA hC, fun h =>
    ⟨isSmoothSpacelikeSurface_iff.2 ⟨h.1.2.1, h.2⟩, isTopCauchySurfaceFor_of_record h.1⟩, fun h =>
    have h1 := isSmoothSpacelikeSurface_iff.1 h.1; ⟨⟨hC, h1.1, h.2.2.2⟩, h1.2⟩⟩,
    exists_isTopCauchySurfaceFor_iff_smooth hA hC, exists_isTopCauchySurfaceFor_iff hA hC,
    fun S hS O hO hSO => ?_⟩
  obtain ⟨H, h1, h2, h3, h4⟩ := exists_isSmoothCauchySurfaceFor hA hC hS.2.2.2.2.1 hS.2.2.2.2.2 hO hSO
  exact ⟨H, h1, h2, fun z hz => ⟨H z, ⟨z, hz, rfl⟩, h3 z hz⟩, h4⟩

end Main

/-! ## 7. An instance on a rough surface, not compact, through a particle -/

section Instance

open HypPlaneCone in
/-- **Instance**: `ℝ × HypPlaneCone θ`, the static spacetime of the hyperbolic plane with one cone point of
any angle `θ > 0`, with the rough surface `S` of `GX.CauchyTrap.exists_rough_instance`, the graph of
`min(d(·, b), 1)/2`, `b` off the apex. Every hypothesis of `defined_cauchy_surfaces_smooth` holds; `S` is a
Cauchy surface, smooth or not, and not one of record; it is not compact and contains a point of the
particle. In every open `O ⊇ S` there is a smooth one, other than `S`, its image by a homeomorphism. -/
theorem exists_smoothing_instance (θ : ℝ) [Fact (0 < θ)] :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    ∃ S : Set (ℝ × HypPlaneCone θ), T2Space (ℝ × HypPlaneCone θ) ∧
      SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ IsTopCauchySurfaceFor A C S ∧ ¬ A.IsCauchySurfaceFor C S ∧
      ¬ IsCompact S ∧ (S ∩ A.sing).Nonempty ∧
      ∀ O, IsOpen O → S ⊆ O → ∃ H : (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ),
        IsSmoothCauchySurfaceFor A C (H '' S) ∧ H '' S ⊆ O ∧ H '' S ≠ S ∧ S ⊆ C.Iminus ⊤ (H '' S) := by
  intro A C
  obtain ⟨S, h1, h2, hA, hC, hach, hS, hr, hc, hp, -⟩ := exists_rough_instance θ
  have ht : IsTopCauchySurfaceFor A C S := (isTopCauchySurfaceFor_iff hA hC).2 ⟨hach, hS⟩
  refine ⟨S, h1, h2, hA, hC, ht, fun h => hr h.2.1, hc, hp, fun O hO hSO => ?_⟩
  obtain ⟨H, k1, k2, k3, -⟩ := (defined_cauchy_surfaces_smooth hA hC).2.2.2 S ht O hO hSO
  exact ⟨H, k1, k2, fun h => hr (h ▸ k1.1.2.1), k3⟩

end Instance

end GX.CauchySmoothing
