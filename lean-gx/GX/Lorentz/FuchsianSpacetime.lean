import GX.Lorentz.FuchsianLevels
import GX.Lorentz.CauchyClass

/-!
# BBS § 7.1, `bbslem:spacetime_particle_corresponding_singular`: `M(S)` is a singular AdS spacetime with a particle along every cone line, of the cone angle of its point; its Causality of record is the static causality of `ℝ × S`; its levels are Cauchy surfaces of record, lying on rotation-invariant graphs at the cone lines

Target `T-bbs-s7-fuchsian-spacetime` (`roadmap/roadmap.toml`, kind `close`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N44 § 3, N45, N46; DEC-213, DEC-214, DEC-284, DEC-288 (a)–(c), DEC-289,
DEC-290). The assembly of the five strict steps `GX.Lorentz.{FuchsianStructure, FuchsianParticle,
FuchsianCausality, FuchsianLevels}` and `GX.Lorentz.CauchyClass`.

The label `bbslem:spacetime_particle_corresponding_singular` is certified in
`GX.Lorentz.FuchsianPrinted` (DEC-326): its printed clauses, without completeness. It is not marked here. For a structure of
record on a complete geodesic `S` with a compatible metric,
`GX.HypConeStructure.spacetime_particle_corresponding_singular` adds what the lemma does not print: the Causality of record,
the Cauchy surfaces and global hyperbolicity (DEC-284, § 7 in the programme's scope; DEC-288 (a)–(c), DEC-289, DEC-290).

> Let $S$ be a hyperbolic surface with one cone point $p$ of angle $\theta$. Denote by $\mu$ the
> corresponding singular hyperbolic metric on $S$. Let us consider the Lorentzian metric on
> $S\times (-\pi/2,\pi/2)$ given by $h= -{\rm d}t^2\ + \cos^2t \ \mu$ where $t$ is the real
> parameter of the interval $(-\pi/2,\pi/2)$. We denote by $M(S)$ the singular spacetime
> $(S\times(-\pi/2,\pi/2),h)$.
>
> **Lemma.** $M(S)$ is an $AdS$ spacetime with a particle corresponding to the singular line
> $\{p\}\times(-\pi/2,\pi/2)$. The corresponding cone angle is $\theta$. Level surfaces
> $S\times\{t\}$ are orthogonal to the singular locus. (`colI_v1.tex` l.2790–2808)

The readings of record (`registers/DECISIONS.md`):

> (a) S is any complete hyperbolic cone surface with any discrete set of cone points, the printed
> « one cone point » a corollary (generalisation); (b) the time s ∈ ℝ replaces t ∈ (−π/2, π/2)
> through tan t = sinh s, the metric h = −dt² + cos²t μ being cos²t(−ds² + μ), so the causality of
> M(S) is the static causality of ℝ × S (definitional, GX/Lorentz/FuchsianChart.lean); (c)
> « orthogonal to the singular locus » (the κ-layer carrying no metric, DEC-262 (b)) is read: the
> levels {s = const} are space-like surfaces and Cauchy surfaces of record, and in the static chart
> at a line point they are graphs invariant under the rotations about the line (DEC-288)
>
> « complete » is stated in Lean as [CompleteSpace S] [Causal.GeodesicSpace S] (and [ProperSpace S]
> where lean-causal's global hyperbolicity is used), the theorem of Hopf–Rinow–Cohn-Vossen (a
> complete locally compact length space is proper and geodesic) being carried as a named cited
> input relating this to the printed « complete », not built (DEC-289)
>
> the hyperbolic cone surfaces of record are time-oriented: their charts land in the upper sheet
> hypUpper = {x₀ > 0} of S_n (DEC-290)

## Main declarations

* **The printed time** (DEC-288 (b)): `GX.fuchsPrintedTime s = arctan (sinh s)`, a strictly
  monotone bijection of `ℝ` onto `(−π/2, π/2)` (`GX.fuchsPrintedTime_mem_Ioo`,
  `GX.fuchsPrintedTime_strictMono`, `GX.fuchsPrintedTime_arsinh_tan`); the normal evolution of
  record is the printed `F(x, t) = cos t · x + sin t · n` at `t = fuchsPrintedTime s`
  (`GX.normalEvolPt_eq_printed`); the printed levels `S × {t₀}` are the levels `{s = arsinh (tan t₀)}`
  of record (`GX.printedLevel_eq`), so every clause on the `s`-levels is a clause on the `t`-levels.
* **The named cited input of DEC-289**: `GX.HasApproxMidpoints` (approximate midpoints, the
  length-space condition of a complete metric space, Burago–Burago–Ivanov Thm 2.4.16) and
  `GX.HopfRinowCohnVossen` (a named `Prop`, never assumed globally: a complete locally compact metric
  space with approximate midpoints is proper and geodesic, BBI Thm 2.5.28); the hypotheses inhabited:
  `GX.hasApproxMidpoints_of_geodesicSpace`; the bridge `GX.properSpace_geodesicSpace_of_hrcv`.
* **The form for a complete `S`**: **`GX.HypConeStructure.spacetime_particle_corresponding_singular`**.
* **The Cauchy class**: `GX.HypConeStructure.fuchsK_cauchyExtensionTargets`
  (`[SecondCountableTopology S]`), `…fuchsK_cauchyExtensionTargets_of_proper` (`[ProperSpace S]`,
  with lean-causal's global hyperbolicity), `…fuchsK_cauchyExtensionTargets_of_hrcv` (from the
  printed « complete » through the cited input).
* **Instance** (the printed one cone point, every `θ > 0`):
  `GX.HypPlaneCone.spacetime_particle_corresponding_singular_self`.

## Hypothesis checklist

| the paper / the readings of record | here |
|---|---|
| `S` a hyperbolic surface with one cone point `p` of angle `θ` (l.2791) | ⚠ generalised (DEC-288 (a)): any `A : HypConeStructure S` of record, any set of cone points (closed and discrete), any angles `α > 0`; the printed case is the instance |
| `μ` the singular hyperbolic metric (l.2792–2794) | ✓ `[MetricSpace S]` with `A.IsConeMetric` (compatible metric, DEC-84 pattern) |
| « complete » (DEC-288 (a); not in the printed lemma, added by DEC-288 (a) and needed by the Cauchy clause only, the metric-free clauses holding for every `S` in `FuchsianParticle`) | ✓ `[CompleteSpace S] [Causal.GeodesicSpace S]` (DEC-289); Hopf–Rinow–Cohn-Vossen the named cited input `GX.HopfRinowCohnVossen`, a hypothesis of the `…_of_hrcv` forms only |
| time-orientation (DEC-290) | ✓ the field `upper` of `HypConeStructure`, no added hypothesis |
| `t ∈ (−π/2, π/2)`, `h = −dt² + cos² t μ` | ✓ `s ∈ ℝ`, `tan t = sinh s` (DEC-288 (b)); `GX.normalEvolPt_eq_printed`, `GX.printedLevel_eq` |
| « an AdS spacetime » | ✓ `IsSingularAdSSpacetime (ℝ × S) A.fuchsK` (`S` metric, so Hausdorff; Hausdorff is also necessary, `isSingularAdSSpacetime_fuchsK_iff`) |
| « a particle corresponding to the singular line `{p} × (−π/2, π/2)` » | ✓ `IsParticleStructure`, `sing = univ ×ˢ A.sing`, every `(s, p)` a time-like singular-line point |
| « the corresponding cone angle is `θ` » | ✓ some vertex reading has cone angle `α`, and every vertex reading is time-like of cone angle `α`; massive iff every angle `< 2π` |
| « levels orthogonal to the singular locus » (DEC-288 (c)) | ✓ every level a space-like surface and a Cauchy surface of record for every Causality of record; at a cone point, read in the static chart of the line, the graph `τ = arctan (sinh s / cosh r)` shifted by `arctan (sinh s₀)`, invariant under the rotations about the line |
| the Causality of record (DEC-288 (b)) | ✓ every Causality of record is `Causal.staticCausality S`, causal; `M(S)` globally hyperbolic (`IsGloballyHyperbolic`, no properness) |
| `[ProperSpace S]` for lean-causal's global hyperbolicity (DEC-289) | ✓ only in `…_of_proper` |

## SCOPE (disclosed)

* **The metric `h`** is not used here: the κ-layer carries no metric (DEC-262 (b)); « orthogonal » is
  DEC-288 (c)'s reading. In `GX.Lorentz.FuchsianPrinted`, `h` is the pull-back of the metric of `AdS₃` by the
  normal evolution at the points of `S_n` (`GX.adsInner_printedEvolDeriv`), and the printed clauses are proved for
  every Hausdorff `S`, without completeness (`GX.UnorientedHypConeStructure.spacetime_particle_printed`).
* **Hopf–Rinow–Cohn-Vossen** is not built (DEC-289): `GX.HopfRinowCohnVossen` is a named `Prop`,
  carried as a hypothesis by the `…_of_hrcv` forms only; the theorem of § 3 uses
  `[CompleteSpace S] [Causal.GeodesicSpace S]` and does not depend on it.
* **The level graph at a cone point** is the inclusion of the level (inside the chart's source) in
  the shifted graph (`exists_cone_level_graph`); the equality « window ∩ graph » is proved for the
  model chart (`GX.exists_fuchsLineChart_level`), as in `GX.Lorentz.FuchsianLevels`.
* **A closed cone surface** instance is not in this file: the double of a hyperbolic triangle is in
  `GX.Lorentz.HypTriangleDouble`, its cone metric in `GX.Lorentz.HypTriangleDoubleCone`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Real NNReal

universe u

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The printed time `t` and the time of record `s` (DEC-288 (b)) -/

/-- **The printed time** `t = arctan (sinh s) ∈ (−π/2, π/2)` of the time of record `s`
(`tan t = sinh s`). -/
def fuchsPrintedTime (s : ℝ) : ℝ := arctan (sinh s)

theorem fuchsPrintedTime_mem_Ioo (s : ℝ) : fuchsPrintedTime s ∈ Ioo (-(π / 2)) (π / 2) :=
  ⟨neg_pi_div_two_lt_arctan _, arctan_lt_pi_div_two _⟩

theorem fuchsPrintedTime_strictMono : StrictMono fuchsPrintedTime :=
  arctan_strictMono.comp sinh_strictMono

/-- **Every printed time is reached**: `fuchsPrintedTime (arsinh (tan t)) = t` on `(−π/2, π/2)`. -/
theorem fuchsPrintedTime_arsinh_tan {t : ℝ} (ht : t ∈ Ioo (-(π / 2)) (π / 2)) :
    fuchsPrintedTime (arsinh (tan t)) = t := by
  rw [fuchsPrintedTime, sinh_arsinh, arctan_tan ht.1 ht.2]

/-- **The normal evolution of record is the printed one** (l.2815–2817,
`F(x, t) = cos t x + sin t n`) at `t = fuchsPrintedTime s`. -/
theorem normalEvolPt_eq_printed (s : ℝ) (x : KAmb 2) :
    normalEvolPt s x = cos (fuchsPrintedTime s) • x + sin (fuchsPrintedTime s) • adsNormalVec := by
  rw [fuchsPrintedTime, cos_arctan_sinh, sin_arctan_sinh, normalEvolPt, smul_add, smul_smul,
    one_div, inv_mul_eq_div]

/-- **The printed levels are the levels of record**: for `t₀ ∈ (−π/2, π/2)`, the level
`S × {t₀}` of the printed time is the level `{s = arsinh (tan t₀)}`. -/
theorem printedLevel_eq {X : Type*} {t₀ : ℝ} (ht : t₀ ∈ Ioo (-(π / 2)) (π / 2)) :
    {p : ℝ × X | fuchsPrintedTime p.1 = t₀} = {p : ℝ × X | p.1 = arsinh (tan t₀)} := by
  ext p
  simp only [mem_setOf_eq]
  constructor
  · intro h
    rw [← h, fuchsPrintedTime, tan_arctan, arsinh_sinh]
  · intro h
    rw [h, fuchsPrintedTime_arsinh_tan ht]

/-! ## 2. The named cited input of DEC-289 -/

/-- **Approximate midpoints**: for all `x, y` and `ε > 0` some `z` is within `d(x, y)/2 + ε` of both.
For a complete metric space this is the length-space condition (Burago–Burago–Ivanov, *A course in
metric geometry*, Thm 2.4.16). -/
def HasApproxMidpoints (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ ε > 0, ∃ z : X, dist x z ≤ dist x y / 2 + ε ∧ dist z y ≤ dist x y / 2 + ε

/-- **Hopf–Rinow–Cohn-Vossen** (Burago–Burago–Ivanov Thm 2.5.28), the named cited input of
DEC-289, a `Prop` carried as a hypothesis, never an axiom: a complete locally compact metric space
with approximate midpoints (a length space) is proper and geodesic. -/
def HopfRinowCohnVossen : Prop :=
  ∀ (X : Type u) [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X],
    HasApproxMidpoints X → ProperSpace X ∧ Causal.GeodesicSpace X

/-- **A geodesic space has approximate midpoints** (the hypothesis of the cited input inhabited by
every geodesic space, e.g. `HypPlaneCone θ`). -/
theorem hasApproxMidpoints_of_geodesicSpace (X : Type*) [MetricSpace X] [Causal.GeodesicSpace X] :
    HasApproxMidpoints X := by
  intro x y ε hε
  obtain ⟨g, hg0, hg1, hg⟩ := Causal.GeodesicSpace.exists_geodesic x y
  have hm : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨g (1 / 2), ?_, ?_⟩
  · have := hg 0 h0 (1 / 2) hm
    rw [hg0] at this
    rw [this]
    norm_num [abs_of_pos]
    linarith [dist_nonneg (x := x) (y := y)]
  · have := hg (1 / 2) hm 1 h1
    rw [hg1] at this
    rw [this]
    norm_num [abs_of_neg]
    linarith [dist_nonneg (x := x) (y := y)]

/-- **The printed « complete » gives the Lean « complete » of record**, through the cited input. -/
theorem properSpace_geodesicSpace_of_hrcv (hH : HopfRinowCohnVossen.{u}) (X : Type u)
    [MetricSpace X] [CompleteSpace X] [LocallyCompactSpace X] (hL : HasApproxMidpoints X) :
    ProperSpace X ∧ Causal.GeodesicSpace X :=
  hH X hL

/-! ## 3. The form for a complete `S`, with the causal clauses -/

namespace HypConeStructure

variable {S : Type u} [MetricSpace S] (A : HypConeStructure S)

/-- **The lemma `bbslem:spacetime_particle_corresponding_singular` (l.2803–2808) for a complete `S`, with the
causal clauses** (DEC-284, DEC-288 (a)–(c), DEC-289, DEC-290); the printed clauses alone, without completeness, are in
`GX.Lorentz.FuchsianPrinted` (DEC-326). For a hyperbolic cone structure `A` of record on a
complete geodesic `S` with a compatible metric, `M(S) = (ℝ × S, A.fuchsK)`:
1. is a singular AdS spacetime;
2. is a particle structure, singular exactly along the lines `ℝ × {p}`, `p` a cone point;
3. at every point `(s, p)` of such a line, `p` of angle `α` in a cone chart, some vertex reading is
   time-like of cone angle `α`, and every vertex reading is time-like of cone angle `α`;
4. is massive iff every cone angle is `< 2π`;
5. every Causality of record is `Causal.staticCausality S`, causal, and every level `{s = c}` is
   a Cauchy surface of record for it (in particular a space-like surface of record);
6. is globally hyperbolic (`bbsdef:singular_ads_spacetime_globally`);
7. the printed levels `{t = t₀}` are the levels `{s = arsinh (tan t₀)}`;
8. at a cone point, the levels read in the static chart of the line lie on the graphs of the
   radial functions `τ = arctan (sinh s / cosh r)` shifted by `arctan (sinh s₀)` (rotation invariant,
   `GX.mem_fuchsLevelGraph_rotate`). -/
theorem spacetime_particle_corresponding_singular [CompleteSpace S] [Causal.GeodesicSpace S]
    (hM : A.IsConeMetric) :
    IsSingularAdSSpacetime (ℝ × S) A.fuchsK ∧
    A.fuchsK.IsParticleStructure ∧ A.fuchsK.sing = univ ×ˢ A.sing ∧
    (∀ p ∈ A.sing, ∀ (α : ℝ) [Fact (0 < α)] (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
      p ∈ φ.source → φ p = HypPlaneCone.apex →
        A.toSingularChartStructure.IsIso (hypConeStructure α) φ → ∀ s : ℝ,
          (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
            C.coneAngle = α ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
              A.fuchsK.IsSingLinePointVia (s, p) Δ) ∧
          ∀ (L' : Type) [TopologicalSpace L'] (C' : GammaLinkCircle L') (Δ' : C'.DevData),
            A.fuchsK.IsSingLinePointVia (s, p) Δ' →
              Causal.Flat.minkQ ((C'.pt : HS 2) : 𝕄) < 0 ∧ C'.coneAngle = α) ∧
    (A.fuchsK.IsMassiveParticleStructure ↔
      ∀ p ∈ A.sing, ∀ (α : ℝ) (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)),
        p ∈ φ.source → φ p = HypPlaneCone.apex →
          A.toSingularChartStructure.IsIso (hypConeStructure α) φ → α < 2 * π) ∧
    (∀ C : Causal.Causality (ℝ × S), C.toPrecausality = A.fuchsK.precausality →
      C = Causal.staticCausality S ∧ C.IsCausal ∧
        ∀ c : ℝ, A.fuchsK.IsCauchySurfaceFor C {x : ℝ × S | x.1 = c}) ∧
    A.fuchsK.IsGloballyHyperbolic ∧
    (∀ t₀ ∈ Ioo (-(π / 2)) (π / 2),
      {x : ℝ × S | fuchsPrintedTime x.1 = t₀} = {x : ℝ × S | x.1 = arsinh (tan t₀)}) ∧
    (∀ p ∈ A.sing, ∀ s₀ : ℝ,
      ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
        (P : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)) (ε : ℝ≥0)
        (h : Topology.IsQuotientMap (P.lineCylMap ε)) (hT : ∀ x ∈ P.lineCylDom ε, |x.1| < 1)
        (φ : OpenPartialHomeomorph S (HypPlaneCone C.coneAngle)),
        Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧ p ∈ φ.source ∧ φ p = HypPlaneCone.apex ∧
          A.toSingularChartStructure.IsIso (hypConeStructure C.coneAngle) φ ∧
          (s₀, p) ∈ (((OpenPartialHomeomorph.refl ℝ).prod φ).trans
            (P.fuchsLineChart h hT s₀)).source ∧
          A.fuchsK.IsIso (Δ.liftedSusp.kSuspStructure (-1))
            (((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)) ∧
          ∀ x ∈ (((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)).source,
            P.lineStaticChart h hT
                ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans (P.fuchsLineChart h hT s₀)) x) ∈
              fuchsLevelGraph C.coneAngle x.1 (arctan (sinh s₀)) ∧
            (P.lineStaticChart h hT
                ((((OpenPartialHomeomorph.refl ℝ).prod φ).trans
                  (P.fuchsLineChart h hT s₀)) x)).2 = fuchsSpace x.1 (φ x.2)) := by
  refine ⟨A.isSingularAdSSpacetime_fuchsK, A.fuchsK_isParticleStructure, rfl,
    fun p _ α _ φ hpφ hφp hiso s => ⟨A.exists_isSingLinePointVia hpφ hφp hiso s,
      fun _ _ _ _ h' => A.fuchsK_coneAngle hpφ hφp hiso s h'⟩,
    A.fuchsK_isMassiveParticleStructure_iff,
    fun C hC => ⟨A.eq_staticCausality hM hC, A.isCausal_of_record hM hC,
      fun c => A.isCauchySurfaceFor_level hM hC c⟩,
    A.isGloballyHyperbolic_fuchsK hM, fun _ ht => printedLevel_eq ht,
    fun _ hp s₀ => A.toUnorientedHypConeStructure.exists_cone_level_graph hp s₀⟩

/-- **`M(S)` is in the Cauchy class** (`GX/Lorentz/CauchyClass.lean`) with the static causality, for
a complete geodesic second-countable `S`. -/
theorem fuchsK_cauchyExtensionTargets [CompleteSpace S] [Causal.GeodesicSpace S]
    [SecondCountableTopology S] (hM : A.IsConeMetric) :
    SingularChartStructure.cauchyExtensionTargets (ℝ × S) A.fuchsK (Causal.staticCausality S) := by
  have hC := A.toPrecausality_staticCausality hM
  exact ⟨⟨⟨inferInstance, inferInstance, A.fuchsK_isParticleStructure⟩,
    A.isCausal_of_record hM hC⟩, _, A.isCauchySurfaceFor_level hM hC 0⟩

/-- **For a proper geodesic `S`**: `M(S)` is in the Cauchy class, and its Causality of record is
globally hyperbolic in lean-causal's sense. -/
theorem fuchsK_cauchyExtensionTargets_of_proper [ProperSpace S] [Causal.GeodesicSpace S]
    (hM : A.IsConeMetric) :
    SingularChartStructure.cauchyExtensionTargets (ℝ × S) A.fuchsK (Causal.staticCausality S) ∧
      (Causal.staticCausality S).GloballyHyperbolic := by
  exact ⟨A.fuchsK_cauchyExtensionTargets hM,
    A.globallyHyperbolic_of_record hM (A.toPrecausality_staticCausality hM)⟩

/-- **From the printed « complete »**, through the cited input `HopfRinowCohnVossen` (DEC-289): for
a complete locally compact `S` with approximate midpoints, `S` is geodesic (so the theorem of § 3 applies)
and `M(S)` is in the Cauchy class, its Causality of record globally hyperbolic. -/
theorem fuchsK_cauchyExtensionTargets_of_hrcv (hH : HopfRinowCohnVossen.{u}) [CompleteSpace S]
    [LocallyCompactSpace S] (hL : HasApproxMidpoints S) (hM : A.IsConeMetric) :
    ∃ _ : Causal.GeodesicSpace S,
      SingularChartStructure.cauchyExtensionTargets (ℝ × S) A.fuchsK (Causal.staticCausality S) ∧
        (Causal.staticCausality S).GloballyHyperbolic := by
  obtain ⟨hP, hG⟩ := properSpace_geodesicSpace_of_hrcv hH S hL
  exact ⟨hG, A.fuchsK_cauchyExtensionTargets_of_proper hM⟩

end HypConeStructure

/-! ## 4. Instance: the printed one cone point -/

namespace HypPlaneCone

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance: `M(HypPlaneCone θ)`, every `θ > 0`** (the printed surface with one cone point of
angle `θ`): the hypotheses of the theorem of § 3 hold (proper, hence complete; geodesic; the compatible metric),
it is singular exactly along the apex line, of cone angle `θ` there, and in the Cauchy class with
the static causality; the cited input's hypotheses (complete, locally compact, approximate
midpoints) hold too. -/
theorem spacetime_particle_corresponding_singular_self :
    (selfConeStructure θ).IsConeMetric ∧ CompleteSpace (HypPlaneCone θ) ∧
      LocallyCompactSpace (HypPlaneCone θ) ∧ HasApproxMidpoints (HypPlaneCone θ) ∧
      IsSingularAdSSpacetime (ℝ × HypPlaneCone θ) (selfConeStructure θ).fuchsK ∧
      (selfConeStructure θ).fuchsK.IsParticleStructure ∧
      (selfConeStructure θ).fuchsK.sing = univ ×ˢ {apex} ∧
      (∀ s : ℝ, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
        C.coneAngle = θ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 ∧
          (selfConeStructure θ).fuchsK.IsSingLinePointVia (s, apex) Δ) ∧
      (selfConeStructure θ).fuchsK.IsGloballyHyperbolic ∧
      SingularChartStructure.cauchyExtensionTargets (ℝ × HypPlaneCone θ)
        (selfConeStructure θ).fuchsK (Causal.staticCausality (HypPlaneCone θ)) := by
  have hM := isConeMetric_self θ
  obtain ⟨hS, hP, -, hcone, -, -, hGH, -, -⟩ :=
    (selfConeStructure θ).spacetime_particle_corresponding_singular hM
  refine ⟨hM, inferInstance, inferInstance, hasApproxMidpoints_of_geodesicSpace _, hS, hP, rfl,
    fun s => (hcone apex rfl θ (OpenPartialHomeomorph.refl _) (mem_univ _) rfl
      (hypConeStructure θ).isIso_refl s).1, hGH,
    (selfConeStructure θ).fuchsK_cauchyExtensionTargets_of_proper hM |>.1⟩

end HypPlaneCone

end GX
