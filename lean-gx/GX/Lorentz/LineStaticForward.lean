import GX.Lorentz.LineStaticDevRel

/-!
# BBS § 6, the static chart of a time-like line at `κ = −1`, the forward half of the comparison through the line: on every open set of the ball about the vertex of `e(𝔢(L))` whose static times differ by less than `π/2` (in particular on every window `lineWin y η`, `η ≤ π/4`), the relations of every Causality of record give those of `Causal.staticCausality H_α` in the static chart

Target `T-bbs-s6-line-static-forward` (`roadmap/roadmap.toml`; kind research, paper `bbs`, no
`\label`, so nothing is marked; route `papers/bbs/NOTES-3+1.md` N39 § 1; DEC-213, DEC-214).
Imports the strict `GX.Lorentz.LineStaticDevRel` only. **0 `sorry`**, standard axioms only.

> The forward direction (steps (iii)). Take a curve of record `γ` in `V ≤ O`, read as a model
> curve. At a regular parameter, the regular `ChartIso` on `V ∖ 𝓛` bounds `d(x(s₁), x(s₂))` by
> `t(s₂) − t(s₁)`. At a pair with one parameter on the line, the developed-value reading gives the
> same bound. Two regular parameters with a line parameter between them are split there, and the
> triangle inequality joins the pieces. So `t ∘ e ∘ γ` is non-decreasing and `x` is 1-Lipschitz in
> `t`. A pair with equal `t` is one point. The static curve is the graph over `[t_a, t_b]`, defined
> through the intermediate value theorem. For `≪`, a curve lying on the line is a 0-Lipschitz
> graph. Otherwise a small regular sub-arc is `staticLt` by the regular `ChartIso`.
> `staticLt_of_staticLt_of_staticLe` and its mirror join it to the rest. (N39 § 1)

## Main declarations

* **Model-free** (any metric space `X`): `GX.dist_le_sub_of_forall_right` (continuous induction:
  a bound `d(x(s), x(s')) ≤ t(s') − t(s)` valid to the right of every parameter holds for every
  ordered pair, by the triangle inequality); `GX.exists_staticCurve_of_path` (a path in `ℝ × X`
  along which `t` does not decrease and `x` is `L`-Lipschitz in `t` is the graph of an
  `L`-Lipschitz map over `[t_a, t_b]`, through the intermediate value theorem).
* In the model `e(𝔢(L))` of a time-like `(Γ_p, ℓ(p))`-circle, angle data `A : Δ.PushAngle`, the
  static chart `e = A.lineStaticChart h hT` on the ball `Susp.ball ε`, the line points of the ball
  on the arc `cos θ ≥ 0` (`hcos`, the third clause of `exists_lineStatic_radius'`), every
  Causality `C'` of record, and every open `V` of the ball on which the static times differ by
  less than `π/2`:
  - `…PushAngle.dist_le_of_isCurve_kle`: along a causal curve of record in `V`,
    `d(x(s₁), x(s₂)) ≤ t(s₂) − t(s₁)` for `s₁ ≤ s₂` (the regular right-neighbourhoods by
    `chartIso_lineStaticChart_reg` on `V ∖ 𝓛`, the line right-neighbourhoods by the line clause
    read in the model, `isCurve_kSuspStructure_iff` and `devRel_iff_static`);
  - `…PushAngle.staticLe_of_isCurve_kle`, `…PushAngle.staticLt_of_isCurve_klt`: one curve of
    record gives a static curve in `e(V)`, `≤` and `≪` (a regular sub-arc, or a curve on the line,
    a 0-Lipschitz graph);
  - **`…PushAngle.staticCausality_of_rel`**: `C'.le V a b → (staticCausality H_α).le (e(V)) (e a)
    (e b)` and the same for `lt`;
  - **`…PushAngle.staticCausality_of_rel_lineWin`**: the same on every open `V ≤ lineWin y η`,
    `η ≤ π/4`, about any point `y` of the ball (the window of `GX.Lorentz.LineStaticDevRel`);
  - **`…PushAngle.exists_isoNear_line_forward`**: the forward half of `E0.IsoNear` at every point
    of the ball (a line point included), on the window `lineWin y (π/4)`.
* **Instance** — `GX.GammaLinkCircle.DevData.exists_lineStaticForward_instance`.

## Hypothesis checklist

| the target / N39 § 1 | here |
|---|---|
| every Causality `C'` of record | ✓ every `C'` with `C'.toPrecausality` the precausality of record |
| every open `V ≤ O_y`, `O_y` the window about a line point | ✓ generalised: every open `V` of the ball with `|t(b) − t(a)| < π/2` on `V`; every window `lineWin y η`, `η ≤ π/4`, about any point of the ball |
| `≤` and `≪` | ✓ both |
| `hcos` (`cos θ_p(s) ≥ 0` on the line points of the ball) | ⚠ carried, as in `devRel_iff_static`; discharged by `exists_lineStatic_radius'` (instance) |

## SCOPE (disclosed)

* **(a) Not here**: the converse half (T-bbs-s6-line-static-converse) and the assembly of
  `exists_isoNear_line` (T-bbs-s6-line-time).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology NNReal Relation

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## Paths whose space part is Lipschitz in their time (model-free) -/

section Path

variable {X : Type*} [MetricSpace X]

/-- **Continuous induction for the time bound**: if `d(x(s), x(s')) ≤ t(s') − t(s)` holds for every
`s ∈ [a, b[` and every `s'` slightly to its right, it holds for every ordered pair of `[a, b]`. -/
theorem dist_le_sub_of_forall_right {x : ℝ → X} {t : ℝ → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b)) (ht : ContinuousOn t (Icc a b))
    (hloc : ∀ s ∈ Ico a b, ∃ δ > 0, ∀ s' ∈ Ioo s (s + δ), s' ≤ b →
      dist (x s) (x s') ≤ t s' - t s)
    {s₁ s₂ : ℝ} (h₁ : a ≤ s₁) (h12 : s₁ ≤ s₂) (h₂ : s₂ ≤ b) :
    dist (x s₁) (x s₂) ≤ t s₂ - t s₁ := by
  set S : Set ℝ := {s | dist (x s₁) (x s) ≤ t s - t s₁} with hSdef
  have hsub : Icc s₁ b ⊆ Icc a b := Icc_subset_Icc_left h₁
  have hcl : IsClosed (S ∩ Icc s₁ b) := by
    have hF : ContinuousOn (fun s => t s - t s₁ - dist (x s₁) (x s)) (Icc s₁ b) :=
      ((ht.mono hsub).sub continuousOn_const).sub (continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hx.mono hsub)))
    have hc := hF.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := (0 : ℝ)))
    convert hc using 1
    ext s
    simp only [hSdef, mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1⟩
  have hs₁ : s₁ ∈ S := by
    show dist (x s₁) (x s₁) ≤ t s₁ - t s₁
    rw [dist_self, sub_self]
  refine IsClosed.Icc_subset_of_forall_exists_gt hcl hs₁ (fun s hs w hw => ?_) ⟨h12, h₂⟩
  obtain ⟨hsS, hs1, hsb⟩ := hs
  obtain ⟨δ, hδ, hloc'⟩ := hloc s ⟨h₁.trans hs1, hsb⟩
  have hw' : s < w := hw
  set z := min (min w (s + δ / 2)) b with hz
  have hz1 : s < z := lt_min (lt_min hw' (by linarith)) hsb
  have hz2 : z < s + δ :=
    (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
  have hzb : z ≤ b := min_le_right _ _
  refine ⟨z, ?_, hz1, (min_le_left _ _).trans (min_le_left _ _)⟩
  have e1 := hloc' z ⟨hz1, hz2⟩ hzb
  have e2 : dist (x s₁) (x s) ≤ t s - t s₁ := hsS
  show dist (x s₁) (x z) ≤ t z - t s₁
  linarith [dist_triangle (x s₁) (x s) (x z)]

/-- **A path along which `x` is `L`-Lipschitz in `t` is a static curve**: the graph of an
`L`-Lipschitz map over `[t(a), t(b)]`, through the intermediate value theorem. -/
theorem exists_staticCurve_of_path {U : Set (ℝ × X)} {f : ℝ → ℝ × X} {a b L : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn (fun s => (f s).1) (Icc a b)) (hU : ∀ s ∈ Icc a b, f s ∈ U)
    (hlip : ∀ s₁ ∈ Icc a b, ∀ s₂ ∈ Icc a b, s₁ ≤ s₂ →
      (f s₁).1 ≤ (f s₂).1 ∧ dist (f s₁).2 (f s₂).2 ≤ L * ((f s₂).1 - (f s₁).1)) :
    ∃ g : ℝ → X, g (f a).1 = (f a).2 ∧ g (f b).1 = (f b).2 ∧
      Causal.StaticCurve L U g (f a).1 (f b).1 := by
  classical
  have hsymm : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b,
      dist (f s).2 (f s').2 ≤ L * |(f s).1 - (f s').1| := by
    intro s hs s' hs'
    rcases le_total s s' with hle | hle
    · obtain ⟨h1, h2⟩ := hlip s hs s' hs' hle
      rwa [abs_sub_comm, abs_of_nonneg (by linarith)]
    · obtain ⟨h1, h2⟩ := hlip s' hs' s hs hle
      rw [dist_comm, abs_of_nonneg (by linarith)]
      exact h2
  have hIVT : ∀ τ ∈ Icc (f a).1 (f b).1, ∃ s ∈ Icc a b, (f s).1 = τ := fun τ hτ =>
    intermediate_value_Icc hab hf hτ
  let g : ℝ → X := fun τ =>
    if hτ : τ ∈ Icc (f a).1 (f b).1 then (f (hIVT τ hτ).choose).2 else (f a).2
  have hg : ∀ τ ∈ Icc (f a).1 (f b).1, ∃ s ∈ Icc a b, (f s).1 = τ ∧ g τ = (f s).2 :=
    fun τ hτ => ⟨_, (hIVT τ hτ).choose_spec.1, (hIVT τ hτ).choose_spec.2, dif_pos hτ⟩
  have hval : ∀ s ∈ Icc a b, (f s).1 ∈ Icc (f a).1 (f b).1 → g (f s).1 = (f s).2 := by
    intro s hs hτ
    obtain ⟨s', hs', ht, hgv⟩ := hg _ hτ
    rw [hgv]
    have := hsymm _ hs' s hs
    rw [ht, sub_self, abs_zero, mul_zero] at this
    exact dist_le_zero.1 this
  have hab' : (f a).1 ≤ (f b).1 := (hlip a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab).1
  refine ⟨g, hval a ⟨le_rfl, hab⟩ ⟨le_rfl, hab'⟩, hval b ⟨hab, le_rfl⟩ ⟨hab', le_rfl⟩,
    ⟨fun τ hτ τ' hτ' => ?_, fun τ hτ => ?_⟩⟩
  · obtain ⟨s, hs, ht, hgv⟩ := hg τ hτ
    obtain ⟨s', hs', ht', hgv'⟩ := hg τ' hτ'
    rw [hgv, hgv', ← ht, ← ht']
    exact hsymm s hs s' hs'
  · obtain ⟨s, hs, ht, hgv⟩ := hg τ hτ
    rw [hgv, ← ht]
    exact hU s hs

end Path

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

variable (A : Δ.PushAngle)

section Forward

variable [Fact (0 < C.coneAngle)] {ε : ℝ≥0} (h : Topology.IsQuotientMap (A.lineCylMap ε))
  (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1)

omit [Fact (0 < C.coneAngle)] in
/-- A regular parameter of a continuous curve has a neighbourhood of regular parameters. -/
theorem exists_reg_nhds {γ : ℝ → Susp (BiSusp L)} (hγ : ContinuousOn γ (Icc 0 1)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hreg : γ s ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    ∃ δ > 0, ∀ s' ∈ Icc (0 : ℝ) 1, |s' - s| < δ →
      γ s' ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
  have hO : ((Δ.liftedSusp.kSuspStructure (-1)).regOpens : Set (Susp (BiSusp L))) ∈ 𝓝 (γ s) :=
    (Δ.liftedSusp.kSuspStructure (-1)).regOpens.isOpen.mem_nhds hreg
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hγ s hs).preimage_mem_nhdsWithin hO)
  refine ⟨δ, hδ, fun s' hs' hd => hball ⟨?_, hs'⟩⟩
  rw [Metric.mem_ball, Real.dist_eq]
  exact hd

omit [Fact (0 < C.coneAngle)] in
/-- **A regular sub-arc of a curve of record relates its ends in `V ∖ 𝓛`**. -/
theorem curveJoin_reg {R : KAmb 2 → KAmb 2 → Prop} {V : TopologicalSpace.Opens (Susp (BiSusp L))}
    {γ : ℝ → Susp (BiSusp L)} (hγ : (Δ.liftedSusp.kSuspStructure (-1)).IsCurve R γ)
    (hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1)
    (hreg : ∀ s ∈ Icc u v, γ s ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing) :
    CurveJoin ((Δ.liftedSusp.kSuspStructure (-1)).IsCurve R)
      ((V ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens : TopologicalSpace.Opens _) :
        Set (Susp (BiSusp L))) (γ u) (γ v) := by
  refine ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun r hr => ?_, by simp,
    by simp⟩
  have hm : u + (v - u) * r ∈ Icc u v :=
    ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  exact ⟨hγV _ ⟨hu.trans hm.1, hm.2.trans hv⟩, hreg _ hm⟩

/-- **Along a causal curve of record, `x` is 1-Lipschitz in `t`**: for a causal curve of record
`γ` in an open `V` of the ball on which the static times differ by less than `π/2`,
`d(x(γ s₁), x(γ s₂)) ≤ t(γ s₂) − t(γ s₁)` for `0 ≤ s₁ ≤ s₂ ≤ 1`. -/
theorem dist_le_of_isCurve_kle
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hVb : (V : Set (Susp (BiSusp L))) ⊆ Susp.ball ε)
    (hVt : ∀ a ∈ V, ∀ b ∈ V,
      |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < Real.pi / 2)
    {γ : ℝ → Susp (BiSusp L)} (hγ : (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    (hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) {s₁ s₂ : ℝ} (h₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂)
    (h₂ : s₂ ≤ 1) :
    dist (A.lineStaticChart h hT (γ s₁)).2 (A.lineStaticChart h hT (γ s₂)).2 ≤
      (A.lineStaticChart h hT (γ s₂)).1 - (A.lineStaticChart h hT (γ s₁)).1 := by
  have hcont : ContinuousOn (fun s => A.lineStaticChart h hT (γ s)) (Icc 0 1) :=
    (A.lineStaticChart h hT).continuousOn.comp hγ.1 fun s hs => hVb (hγV s hs)
  refine dist_le_sub_of_forall_right (x := fun s => (A.lineStaticChart h hT (γ s)).2)
    (t := fun s => (A.lineStaticChart h hT (γ s)).1) (continuous_snd.comp_continuousOn hcont)
    (continuous_fst.comp_continuousOn hcont) (fun s hs => ?_) h₁ h12 h₂
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  by_cases hsing : γ s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · have hΔ := (Δ.isCurve_kSuspStructure_iff (isKInvariant_kle (-1))).1 hγ
    obtain ⟨δ, hδ, hw⟩ := hΔ.2.2 s hsI hsing
    refine ⟨δ, hδ, fun s' hs' hs'b => ?_⟩
    have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs'.1, hs.1], hs'b⟩
    have hrel : Δ.DevRel (-1) (KLe (-1)) (γ s) (γ s') :=
      hw s ⟨⟨by linarith, by linarith⟩, hsI⟩ s' ⟨⟨by linarith [hs'.1], hs'.2⟩, hs'I⟩ hs'.1
        (Or.inl hsing)
    exact ((A.devRel_iff_static h hT hcos (hVb (hγV s hsI)) (hVb (hγV s' hs'I)) (Or.inl hsing)
      (hVt _ (hγV s hsI) _ (hγV s' hs'I))).1.1 hrel)
  · obtain ⟨δ, hδ, hreg⟩ := exists_reg_nhds hγ.1 hsI hsing
    refine ⟨δ, hδ, fun s' hs' hs'b => ?_⟩
    have hj := curveJoin_reg hγ hγV hs.1 hs'.1 hs'b fun r hr =>
      hreg r ⟨hs.1.trans hr.1, hr.2.trans hs'b⟩ (by
        rw [abs_lt]; constructor <;> linarith [hr.1, hr.2, hs'.2])
    have hle : C'.le (V ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens) (γ s) (γ s') := by
      show C'.toPrecausality.le _ _ _
      rw [hC']
      exact TransGen.single hj
    have hiso := A.chartIso_lineStaticChart_reg h hT hC'
      (V ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens) (fun z hz => ⟨hVb hz.1, hz.2⟩)
      (γ s) (C'.le_mem_left hle) (γ s') (C'.le_mem_right hle)
    exact Causal.staticLe.dist_le (hiso.1.1 hle)

/-- **A causal curve of record gives a static causal curve** in `e(V)`, between any two of its
parameters. -/
theorem staticLe_of_isCurve_kle
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hVb : (V : Set (Susp (BiSusp L))) ⊆ Susp.ball ε)
    (hVt : ∀ a ∈ V, ∀ b ∈ V,
      |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < Real.pi / 2)
    {γ : ℝ → Susp (BiSusp L)} (hγ : (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLe (-1)) γ)
    (hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    Causal.staticLe (Causal.chartImage (A.lineStaticChart h hT) V : Set _)
      (A.lineStaticChart h hT (γ u)) (A.lineStaticChart h hT (γ v)) := by
  have hcont : ContinuousOn (fun s => A.lineStaticChart h hT (γ s)) (Icc u v) :=
    ((A.lineStaticChart h hT).continuousOn.comp hγ.1 fun s hs => hVb (hγV s hs)).mono
      (Icc_subset_Icc hu hv)
  have hd := fun s₁ (hs₁ : s₁ ∈ Icc u v) s₂ (hs₂ : s₂ ∈ Icc u v) (h12 : s₁ ≤ s₂) =>
    A.dist_le_of_isCurve_kle h hT hcos hC' hVb hVt hγ hγV (hu.trans hs₁.1) h12 (hs₂.2.trans hv)
  obtain ⟨g, hg0, hg1, hgc⟩ := exists_staticCurve_of_path (L := 1)
    (U := (Causal.chartImage (A.lineStaticChart h hT) V : Set _))
    (f := fun s => A.lineStaticChart h hT (γ s)) huv (continuous_fst.comp_continuousOn hcont)
    (fun s hs => Causal.mem_chartImage_of_mem (hVb (hγV s ⟨hu.trans hs.1, hs.2.trans hv⟩))
      (hγV s ⟨hu.trans hs.1, hs.2.trans hv⟩))
    (fun s₁ hs₁ s₂ hs₂ h12 => by
      have := hd s₁ hs₁ s₂ hs₂ h12
      have h0 := dist_nonneg (x := (A.lineStaticChart h hT (γ s₁)).2)
        (y := (A.lineStaticChart h hT (γ s₂)).2)
      exact ⟨by linarith, by linarith⟩)
  have := hd u ⟨le_rfl, huv⟩ v ⟨huv, le_rfl⟩ huv
  have h0 := dist_nonneg (x := (A.lineStaticChart h hT (γ u)).2)
    (y := (A.lineStaticChart h hT (γ v)).2)
  exact ⟨by linarith, g, hg0, hg1, hgc⟩

/-- **A time-like curve of record gives a static chronological curve** in `e(V)`. -/
theorem staticLt_of_isCurve_klt
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hVb : (V : Set (Susp (BiSusp L))) ⊆ Susp.ball ε)
    (hVt : ∀ a ∈ V, ∀ b ∈ V,
      |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < Real.pi / 2)
    {γ : ℝ → Susp (BiSusp L)} (hγ : (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLt (-1)) γ)
    (hγV : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ V) :
    Causal.staticLt (Causal.chartImage (A.lineStaticChart h hT) V : Set _)
      (A.lineStaticChart h hT (γ 0)) (A.lineStaticChart h hT (γ 1)) := by
  have hγle : (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLe (-1)) γ :=
    hγ.mono fun _ _ => KLt.kle
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hopen := (Causal.chartImage (A.lineStaticChart h hT) V).isOpen
  by_cases hex : ∃ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing
  · -- a regular sub-arc is chronological in the static chart
    obtain ⟨s, hs, hsreg⟩ := hex
    obtain ⟨δ, hδ, hreg⟩ := exists_reg_nhds hγ.1 hs hsreg
    set u := max (s - δ / 2) 0 with hudef
    set v := min (s + δ / 2) 1 with hvdef
    have hu0 : 0 ≤ u := le_max_right _ _
    have hv1 : v ≤ 1 := min_le_right _ _
    have hus : u ≤ s := max_le (by linarith) hs.1
    have hsv : s ≤ v := le_min (by linarith) hs.2
    have huv : u < v := by
      rcases hs.2.lt_or_eq with hs1 | hs1
      · exact hus.trans_lt (lt_min (by linarith) hs1)
      · have : u < 1 := max_lt (by linarith) one_pos
        rw [hs1] at hsv
        exact this.trans_le (by rw [hvdef, hs1]; exact le_min (by linarith) le_rfl)
    have hj := curveJoin_reg hγ hγV hu0 huv hv1 fun r hr =>
      hreg r ⟨hu0.trans hr.1, hr.2.trans hv1⟩ (by
        rw [abs_lt]
        constructor
        · linarith [hr.1, le_max_left (s - δ / 2) 0]
        · linarith [hr.2, min_le_left (s + δ / 2) 1])
    have hlt : C'.lt (V ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens) (γ u) (γ v) := by
      show C'.toPrecausality.lt _ _ _
      rw [hC']
      exact TransGen.single hj
    have hiso := A.chartIso_lineStaticChart_reg h hT hC'
      (V ⊓ (Δ.liftedSusp.kSuspStructure (-1)).regOpens) (fun z hz => ⟨hVb hz.1, hz.2⟩)
      (γ u) (C'.lt_mem_left hlt) (γ v) (C'.lt_mem_right hlt)
    have hlt' : Causal.staticLt (Causal.chartImage (A.lineStaticChart h hT) V : Set _)
        (A.lineStaticChart h hT (γ u)) (A.lineStaticChart h hT (γ v)) := by
      refine Causal.staticLt.mono (hiso.2.1 hlt) ?_
      rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
      exact ⟨z, ⟨hz1.1, hz2.1⟩, rfl⟩
    exact Causal.staticLt_of_staticLe_of_staticLt hopen
      (A.staticLe_of_isCurve_kle h hT hcos hC' hVb hVt hγle hγV le_rfl hu0 (huv.le.trans hv1))
      (Causal.staticLt_of_staticLt_of_staticLe hopen hlt'
        (A.staticLe_of_isCurve_kle h hT hcos hC' hVb hVt hγle hγV (hu0.trans huv.le) hv1 le_rfl))
  · -- the curve lies on the line: a 0-Lipschitz graph
    push Not at hex
    have hapex : ∀ s ∈ Icc (0 : ℝ) 1, (A.lineStaticChart h hT (γ s)).2 = SphHemiCone.apex :=
      fun s hs => by
        rw [A.lineStaticChart_apply h hT (hVb (hγV s hs))]
        exact (A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨γ s, hVb (hγV s hs)⟩).2 (hex s hs)
    have hd := fun s₁ (hs₁ : s₁ ∈ Icc (0 : ℝ) 1) s₂ (hs₂ : s₂ ∈ Icc (0 : ℝ) 1)
      (h12 : s₁ ≤ s₂) =>
      A.dist_le_of_isCurve_kle h hT hcos hC' hVb hVt hγle hγV hs₁.1 h12 hs₂.2
    -- strictness at the start, from the line clause read in the model
    have hΔ := (Δ.isCurve_kSuspStructure_iff (isKInvariant_klt (-1))).1 hγ
    obtain ⟨δ, hδ, hw⟩ := hΔ.2.2 0 hI0 (hex 0 hI0)
    set s' := min (δ / 2) 1 with hs'def
    have hs'0 : 0 < s' := lt_min (by linarith) one_pos
    have hs'I : s' ∈ Icc (0 : ℝ) 1 := ⟨hs'0.le, min_le_right _ _⟩
    have hrel : Δ.DevRel (-1) (KLt (-1)) (γ 0) (γ s') :=
      hw 0 ⟨⟨by linarith, by linarith⟩, hI0⟩ s'
        ⟨⟨by linarith, (min_le_left _ _).trans_lt (by linarith)⟩, hs'I⟩ hs'0 (Or.inl (hex 0 hI0))
    have hst := (A.devRel_iff_static h hT hcos (hVb (hγV 0 hI0)) (hVb (hγV s' hs'I))
      (Or.inl (hex 0 hI0)) (hVt _ (hγV 0 hI0) _ (hγV s' hs'I))).2.1 hrel
    rw [hapex 0 hI0, hapex s' hs'I, dist_self] at hst
    have h1 := hd s' hs'I 1 hI1 hs'I.2
    rw [hapex s' hs'I, hapex 1 hI1, dist_self] at h1
    have hcont : ContinuousOn (fun s => A.lineStaticChart h hT (γ s)) (Icc 0 1) :=
      (A.lineStaticChart h hT).continuousOn.comp hγ.1 fun s hs => hVb (hγV s hs)
    obtain ⟨g, hg0, hg1, hgc⟩ := exists_staticCurve_of_path (L := 0)
      (U := (Causal.chartImage (A.lineStaticChart h hT) V : Set _))
      (f := fun s => A.lineStaticChart h hT (γ s)) zero_le_one
      (continuous_fst.comp_continuousOn hcont)
      (fun s hs => Causal.mem_chartImage_of_mem (hVb (hγV s hs)) (hγV s hs))
      (fun s₁ hs₁ s₂ hs₂ h12 => by
        have := hd s₁ hs₁ s₂ hs₂ h12
        show _ ≤ _ ∧ dist (A.lineStaticChart h hT (γ s₁)).2 (A.lineStaticChart h hT (γ s₂)).2 ≤ _
        rw [hapex s₁ hs₁, hapex s₂ hs₂, dist_self] at this ⊢
        exact ⟨by linarith, by rw [zero_mul]⟩)
    exact ⟨by linarith, 0, zero_lt_one, g, hg0, hg1, hgc⟩

/-- **The forward half of the comparison through the line**: on every open `V` of the ball on
which the static times differ by less than `π/2`, `C'.le V a b` gives
`(staticCausality H_α).le (e(V)) (e a) (e b)`, and `C'.lt V a b` the same for `lt`. -/
theorem staticCausality_of_rel
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))}
    (hVb : (V : Set (Susp (BiSusp L))) ⊆ Susp.ball ε)
    (hVt : ∀ a ∈ V, ∀ b ∈ V,
      |(A.lineStaticChart h hT b).1 - (A.lineStaticChart h hT a).1| < Real.pi / 2)
    {a b : Susp (BiSusp L)} :
    (C'.le V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).le
        (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
        (A.lineStaticChart h hT b)) ∧
      (C'.lt V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
        (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
        (A.lineStaticChart h hT b)) := by
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · have hab' : (Δ.liftedSusp.kSuspStructure (-1)).precausality.le V a b := hC' ▸ hab
    rw [SingularChartStructure.precausality_le_iff] at hab'
    show Causal.staticLe _ _ _
    clear hab
    induction hab' with
    | single hj =>
      obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hj
      exact A.staticLe_of_isCurve_kle h hT hcos hC' hVb hVt hγ hγV le_rfl zero_le_one le_rfl
    | tail _ hj ih =>
      obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hj
      exact ih.trans
        (A.staticLe_of_isCurve_kle h hT hcos hC' hVb hVt hγ hγV le_rfl zero_le_one le_rfl)
  · have hab' : (Δ.liftedSusp.kSuspStructure (-1)).precausality.lt V a b := hC' ▸ hab
    rw [SingularChartStructure.precausality_lt_iff] at hab'
    show Causal.staticLt _ _ _
    clear hab
    induction hab' with
    | single hj =>
      obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hj
      exact A.staticLt_of_isCurve_klt h hT hcos hC' hVb hVt hγ hγV
    | tail _ hj ih =>
      obtain ⟨γ, hγ, hγV, rfl, rfl⟩ := hj
      exact ih.trans (A.staticLt_of_isCurve_klt h hT hcos hC' hVb hVt hγ hγV)

/-- **The forward half on the common window** `lineWin y η`, `η ≤ π/4`, about any point `y` of
the ball (a line point in particular): for every open `V ≤ lineWin y η`. -/
theorem staticCausality_of_rel_lineWin
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {y : Susp (BiSusp L)} {η : ℝ} (hη : η ≤ Real.pi / 4)
    {V : TopologicalSpace.Opens (Susp (BiSusp L))} (hV : V ≤ A.lineWin h hT y η)
    {a b : Susp (BiSusp L)} :
    (C'.le V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).le
        (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
        (A.lineStaticChart h hT b)) ∧
      (C'.lt V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
        (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
        (A.lineStaticChart h hT b)) := by
  refine A.staticCausality_of_rel h hT hcos hC' (fun z hz => (hV hz).1) fun a ha b hb => ?_
  have := A.abs_sub_lt_of_mem_lineWin h hT (hV ha) (hV hb)
  linarith

/-- **The forward half of `E0.IsoNear` at every point of the ball** (a line point included): an
open neighbourhood `O` of `y` in the source of the static chart (the window `lineWin y (π/4)`) on
whose open subsets the relations of every Causality of record give the static ones. -/
theorem exists_isoNear_line_forward
    (hcos : haveI := C.nonempty
      ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
        0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s))
    {C' : Causal.Causality (Susp (BiSusp L))}
    (hC' : C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality)
    {y : Susp (BiSusp L)} (hy : y ∈ (Susp.ball ε : Set (Susp (BiSusp L)))) :
    ∃ O : TopologicalSpace.Opens (Susp (BiSusp L)), y ∈ O ∧
      O ≤ Causal.chartSource (A.lineStaticChart h hT) ∧
      ∀ V : TopologicalSpace.Opens (Susp (BiSusp L)), V ≤ O → ∀ a ∈ V, ∀ b ∈ V,
        (C'.le V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).le
            (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
            (A.lineStaticChart h hT b)) ∧
          (C'.lt V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
            (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
            (A.lineStaticChart h hT b)) := by
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  exact ⟨A.lineWin h hT y (Real.pi / 4), A.mem_lineWin_self h hT hy hη, fun z hz => hz.1,
    fun V hV _ _ _ _ => A.staticCausality_of_rel_lineWin h hT hcos hC' le_rfl hV⟩

end Forward

end PushAngle

/-! ## Instance -/

/-- **Instance**: the elliptic circle of cone angle `π` (a massive particle), its angle data, a
radius given by `exists_lineStatic_radius'` (so every line point of the ball is on the arc
`cos θ ≥ 0`), the Causality of record `adsTimelikeCausality`, and the vertex `y` (a line point of
the ball): the forward half holds on the window `lineWin y (π/4)`. -/
theorem exists_lineStaticForward_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (A : Δ.PushAngle) (_ : Fact (0 < C.coneAngle)), C.coneAngle = Real.pi ∧
      ∃ ε : ℝ≥0, 0 < ε ∧ ∃ (h : Topology.IsQuotientMap (A.lineCylMap ε))
        (hT : ∀ x ∈ A.lineCylDom ε, |x.1| < 1),
        (haveI := C.nonempty
         ∀ s : ℝ, singLine L s ∈ (Susp.ball ε : Set (Susp (BiSusp L))) →
          0 ≤ Real.cos (lineTheta (C.pt : 𝕄) s)) ∧
        ∃ C' : Causal.Causality (Susp (BiSusp L)),
          C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
        ∃ y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing,
          y ∈ A.lineWin h hT y (Real.pi / 4) ∧
          ∀ V : TopologicalSpace.Opens (Susp (BiSusp L)), V ≤ A.lineWin h hT y (Real.pi / 4) →
            ∀ a b : Susp (BiSusp L),
            (C'.le V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).le
                (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
                (A.lineStaticChart h hT b)) ∧
              (C'.lt V a b → (Causal.staticCausality (SphHemiCone C.coneAngle)).lt
                (Causal.chartImage (A.lineStaticChart h hT) V) (A.lineStaticChart h hT a)
                (A.lineStaticChart h hT b)) := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, hcos⟩ := hgood ε₀ le_rfl
  obtain ⟨δ, hδ, hdom⟩ := A.exists_mem_lineCylDom hε₀
  set y := A.pt ((0, 0, 0) : ℝ × ℝ × ℝ) with hydef
  have hyb : y ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) :=
    (hdom _ le_rfl (by simp only [abs_zero, add_zero]; exact hδ)).2
  have hys : y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing :=
    (A.pt_mem_sing_iff (-1) (x := ((0, 0, 0) : ℝ × ℝ × ℝ)) le_rfl).2 rfl
  have hη : (0 : ℝ) < Real.pi / 4 := by positivity
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, inferInstance, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hp⟩
  exact ⟨L, inferInstance, C, Δ, A, inferInstance, hθ, ε₀, hε₀, h, hT, hcos,
    (Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA, rfl, y, hys,
    A.mem_lineWin_self h hT hyb hη, fun V hV a b =>
      A.staticCausality_of_rel_lineWin h hT hcos rfl le_rfl hV⟩

end GammaLinkCircle.DevData

end GX
