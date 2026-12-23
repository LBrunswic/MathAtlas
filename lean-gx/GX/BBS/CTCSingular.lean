import GX.BBS.SingularLineCurves

/-!
# BBS § 3.6, `bbslem:CTC`, the closed causal curves of `e(Σ)` through the rays over `𝒮`, off the vertex: a closed causal curve of `e(Σ)` avoiding the vertex gives an extended closed causal curve `[σ, r]` of `Σ`, and conversely; on `Σ ∖ 𝒮` the extended notion is HSCausal's `HasCCC`

Target `T-bbs-ctc-singular` (`roadmap/roadmap.toml`; DEC-213 (widened), DEC-214, DEC-256 (b),
DEC-272 (c) amended by DEC-275 (a), DEC-274 (c)). Route `papers/bbs/NOTES-3+1.md` N18 § 1.
Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.1066–1101. Imports the strict
`GX.BBS.SingularLineCurves` only (with it `GX.BBS.CTCOnlyIf`, `GX.BBS.CTCVertex`,
`GX.BBS.InteractionClause`). 0 `sorry`, standard axioms only.

* `bbslem:CTC` — `colI_v1.tex:1066` — partial, unmarked: the « only if » half for the closed
  causal curves of `e(Σ)` avoiding the vertex, through the rays over `𝒮` included, with the
  conclusion read as an extended closed causal curve of `Σ` (DEC-272 (c), DEC-275 (a)), and the
  « if » half for these, for every lifted singular HS-surface and every `κ`
  (`GX.LiftedSingularHSStructure.hasExtCCC_iff_offVertex`); the extended notion restricted to
  `Σ ∖ 𝒮` is HSCausal's `HasCCC` (`…hasExtRegCCC_iff_hasCCC`). The curves through the vertex are
  not covered here; with the vertex clause read in `e(Σ)` no closed non-constant causal curve passes through
  it (`GX.LiftedSingularHSStructure.isClosedOwnCurve_iff`, `GX.BBS.VertexOwnFutures`, `Σ` a lifted singular
  HS-surface, every `κ`).

> Let $\Sigma$ be a singular HS-surface. Then the singular AdS-manifold $e(\Sigma)$ contains closed
> causal curves (CCC in short) if and only if the de Sitter region of $\Sigma$ contains CCC.
> (l.1067–1068)
>
> Conversely, if $e(\Sigma)$ has a CCC, it can be projected along the radial directions on a
> surface corresponding to a fixed value of $t$, keeping it causal, as can be seen from the
> explicit form of the metric on $e(\Sigma)$ above. It follows that, when $e(\Sigma)$ has a CCC,
> $\Sigma$ also has one. (l.1096–1100)

## Main declarations

* **The extended curves of `Σ`** (§ 1, DEC-272 (c)): `GX.LiftedSingularHSStructure.IsExtCausalCurve`
  (`σ : ℝ → Σ` with a continuous positive radius `r` on `[0, 1]` such that `[σ, r]` is a causal
  curve of `e(Σ)`, FutPast's `IsCurve (KLe κ)`); `…IsExtClosedCausalCurve` (the same with
  `σ 0 = σ 1`, a closed radius `r 0 = r 1` (DEC-275 (a)) and `σ` not constant on `[0, 1]`);
  `…HasExtCCC`; the radial decomposition `…isExtCausalCurve_dir` (a causal curve of `e(Σ)`
  avoiding the vertex is `[dir ∘ Γ, r ∘ Γ]`), `…continuousOn_dir_comp`, `…mk_dir_toNNReal_r`;
  the points of the rays `…mk_notMem_kSuspSing`, `…mk_mem_kSuspSing` (`kSuspStructure_sing`).
* **The regular case** (§ 2): `…hasExtRegCCC_iff_hasCCC` (an extended closed causal curve with
  values in `Σ ∖ 𝒮` exists iff `Σ` has a closed causal curve, HSCausal's `HasCCC`, DEC-256 (b));
  `…hasExtCCC_of_hasCCC`.
* **Off the vertex** (§ 3): `…isExtClosedCausalCurve_dir_of_meets_ray` (a closed causal curve of
  `e(Σ)` avoiding the vertex and meeting a ray over `𝒮` is its own witness: `dir ∘ Γ` is an
  extended closed causal curve, non-constant by `not_isClosedCurve_ray`),
  `…hasExtCCC_of_isClosedCurve` (« only if », every closed causal curve avoiding the vertex),
  `…isClosedCurve_of_isExtClosedCausalCurve` (« if »: `[σ, r]` is a closed causal curve avoiding
  the vertex), **`…hasExtCCC_iff_offVertex`** (the equivalence), `…hasExtCCC_of_isClosedCurveV`
  (the curves of record through interactions, DEC-269 (c)).
* **Instances** (§ 4): `GX.exists_isExtCausalCurve_through_sing` (`L` elliptic of cone angle `π`,
  `κ = −1`: an extended causal curve of `𝔢(L)` constant at the singular apex `p̄`, its radius
  increasing), `GX.exists_misner_hasExtCCC` (`L` Misner, every `κ`: `𝔢(L)` has an extended closed
  causal curve with values in its regular part), `GX.exists_timelike_not_hasExtRegCCC` (`L`
  time-like, every `κ`: none with values in the regular part).

## Hypothesis checklist

| BBS / N18 § 1 | here |
|---|---|
| `Σ` a singular HS-surface (l.1067) | ✓ a lifted singular HS-surface `IsLiftedSingularHSSurface S B` where a ray over `𝒮` is met (`not_isClosedCurve_ray` needs a local model at every `σ ∈ 𝒮`); the regular case for every lifted `B` |
| every `κ` | ✓ (DEC-214); the paper's `κ = −1` included |
| « `e(Σ)` contains CCC » (l.1067) | ⚠ reading: a closed causal curve of record (`IsClosedCurve (KLe κ)`) avoiding the vertex `Susp.O`; rays over `𝒮` allowed. The vertex: `GX.BBS.VertexOwnFutures` |
| « the de Sitter region of `Σ` contains CCC » (l.1068) | ⚠ reading DEC-272 (c) amended by DEC-275 (a): `HasExtCCC`, a closed non-constant `σ` with a closed continuous positive radius `r`, `[σ, r]` causal; on `Σ ∖ 𝒮` it is `HasCCC` (DEC-256 (b)), `hasExtRegCCC_iff_hasCCC` |
| « projected along the radial directions » (l.1097) | ✓ `σ = dir ∘ Γ`, `r = Γ.r`, `Γ = [σ, r]` (`isExtCausalCurve_dir`) |

## SCOPE (disclosed)

* **(a) The de Sitter region.** The paper's conclusion, that the CCC lies in the de Sitter
  region, is proved only for the curves meeting no ray over `𝒮`: there an extended closed causal
  curve reduces to a closed causal curve of the de Sitter region (`hasExtRegCCC_iff_hasCCC`,
  through CTCOnlyIf's trapping, which reads the curve in regular cone charts along the whole
  curve). When `Γ` meets a ray over `𝒮`, nothing is shown about `σ = dir ∘ Γ` lying in the de
  Sitter region, at its singular or at its regular points: `HasExtCCC` does not mention the de
  Sitter region, and no trapping through the rays over `𝒮` is stated here. For `Σ` a lifted singular
  HS-surface and every `κ`, `σ` lies in `dS²(Σ)`, singular points included:
  `GX.LiftedSingularHSStructure.IsExtClosedCausalCurve.mem_dsPart` (`GX.BBS.VertexOwnFutures`).
* **(b) The radius is closed** (DEC-275 (a)): with `r` free, a small loop `σ` in a hyperbolic disc
  and a fast increasing `r` would give an extended closed curve on every `Σ` with a regular point
  of `ℍ⁺` (N18 § 1), and the regular case would fail at a time-like line.
* **(c) Not here.** The curves through the vertex (`GX.BBS.VertexOwnFutures`); the « Moreover » (CTCVertex,
  CTCOnlyIf; through the rays over `𝒮`, `κ = −1`, `GX.BBS.CTCOwn`); an instance of an extended *closed* causal curve through `𝒮` (none is built; the
  instance through `𝒮` is a non-closed extended causal curve). The singular branch of the « only
  if » (`isExtClosedCausalCurve_dir_of_meets_ray`, and that case of `hasExtCCC_of_isClosedCurve`)
  has no witness: the library builds no closed causal curve of `e(Σ)` entering a ray over `𝒮`
  (its singular curves stay inside one ray, its closed ones lie in the regular part), so the
  branch may be vacuous. Follow-up: build such a curve, or prove that none exists off the vertex.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

namespace LiftedSingularHSStructure

variable {S : Type*} [TopologicalSpace S] (B : LiftedSingularHSStructure S)

/-! ## 1. The extended causal curves of `Σ` (DEC-272 (c), DEC-275 (a)) -/

/-- **An extended causal curve of `Σ`** (DEC-272 (c)): a map `σ : ℝ → Σ`, through singular
points or not, with a continuous positive radius `r` on `[0, 1]` such that `[σ, r]` is a causal
curve of `e(Σ)` (FutPast's `IsCurve (KLe κ)`), the paper's « projected along the radial
directions » (l.1097) read backwards. -/
def IsExtCausalCurve (κ : ℝ) (σ : ℝ → S) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < r s) ∧
    (B.kSuspStructure κ).IsCurve (KLe κ) fun s => Susp.mk (σ s, (r s).toNNReal)

/-- **An extended closed causal curve of `Σ`** (DEC-272 (c) amended by DEC-275 (a)): `σ` closed and
not constant on `[0, 1]`, with a closed continuous positive radius `r` (`r 0 = r 1`) such that
`[σ, r]` is a causal curve of `e(Σ)`; equivalently `[σ, r]` is a closed causal curve of `e(Σ)`
avoiding the vertex (`isClosedCurve_of_isExtClosedCausalCurve`). -/
def IsExtClosedCausalCurve (κ : ℝ) (σ : ℝ → S) : Prop :=
  ∃ r : ℝ → ℝ, ContinuousOn r (Icc 0 1) ∧ (∀ s ∈ Icc (0 : ℝ) 1, 0 < r s) ∧ r 0 = r 1 ∧
    (B.kSuspStructure κ).IsCurve (KLe κ) (fun s => Susp.mk (σ s, (r s).toNNReal)) ∧
      σ 0 = σ 1 ∧ ∃ s₁ ∈ Icc (0 : ℝ) 1, ∃ s₂ ∈ Icc (0 : ℝ) 1, σ s₁ ≠ σ s₂

/-- **`Σ` has an extended closed causal curve.** -/
def HasExtCCC (κ : ℝ) : Prop := ∃ σ : ℝ → S, B.IsExtClosedCausalCurve κ σ

/-- An extended closed causal curve is an extended causal curve. -/
theorem IsExtClosedCausalCurve.isExtCausalCurve {B : LiftedSingularHSStructure S} {κ : ℝ}
    {σ : ℝ → S} (h : B.IsExtClosedCausalCurve κ σ) : B.IsExtCausalCurve κ σ := by
  obtain ⟨r, hr, hpos, -, hc, -⟩ := h
  exact ⟨r, hr, hpos, hc⟩

omit [TopologicalSpace S] in
/-- `[dir z, r z] = z`, with the radius through `ℝ`. -/
theorem mk_dir_toNNReal_r (z : Susp S) : Susp.mk (z.dir, ((z.r : ℝ)).toNNReal) = z := by
  rw [Real.toNNReal_coe, Susp.mk_dir_r]

/-- The direction of a curve avoiding the vertex is continuous on `[0, 1]`. -/
theorem continuousOn_dir_comp {Γ : ℝ → Susp S} (hc : ContinuousOn Γ (Icc 0 1))
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) :
    ContinuousOn (fun s => (Γ s).dir) (Icc 0 1) :=
  fun s hs => (Susp.continuousAt_dir (Susp.notMem_O_iff.1 (hO s hs))).comp_continuousWithinAt
    (hc s hs)

/-- **The radial decomposition** (l.1096–1097): a causal curve `Γ` of `e(Σ)` avoiding the vertex
is `[dir ∘ Γ, r ∘ Γ]`, so `dir ∘ Γ` is an extended causal curve of `Σ`. -/
theorem isExtCausalCurve_dir (κ : ℝ) {Γ : ℝ → Susp S} (hΓ : (B.kSuspStructure κ).IsCurve (KLe κ) Γ)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) :
    B.IsExtCausalCurve κ fun s => (Γ s).dir := by
  refine ⟨fun s => ((Γ s).r : ℝ), (NNReal.continuous_coe.comp Susp.continuous_r).comp_continuousOn hΓ.1,
    fun s hs => Susp.notMem_O_iff.1 (hO s hs), ?_⟩
  convert hΓ using 1
  funext s
  exact mk_dir_toNNReal_r _

/-- A point `[σ, r]`, `r > 0`, `σ ∉ 𝒮`, is a regular point of `e(Σ)` (`kSuspStructure_sing`). -/
theorem mk_notMem_kSuspSing (κ : ℝ) {σ : S} {r : ℝ≥0} (hr : 0 < r) (hσ : σ ∉ B.sing) :
    Susp.mk (σ, r) ∉ (B.kSuspStructure κ).sing := by
  rw [kSuspStructure_sing]
  rintro (h | ⟨⟨x, t⟩, ⟨hx, -⟩, he⟩)
  · exact hr.ne' h
  · have e : σ = x := (Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos he.symm hr)).1
    exact hσ (e ▸ hx)

/-- A point `[σ, r]`, `σ ∈ 𝒮`, is a singular point of `e(Σ)` (`kSuspStructure_sing`). -/
theorem mk_mem_kSuspSing (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing) (r : ℝ≥0) :
    Susp.mk (σ, r) ∈ (B.kSuspStructure κ).sing := by
  rw [kSuspStructure_sing]
  exact Or.inr ⟨(σ, r), ⟨hσ, trivial⟩, rfl⟩

/-! ## 2. The regular case: `HasCCC` of `Σ ∖ 𝒮` (DEC-256 (b)) -/

/-- **The regular case** (N18 § 1, step 1): `Σ` has an extended closed causal curve with values
in `Σ ∖ 𝒮` iff `Σ` has a closed causal curve (HSCausal's `HasCCC`, DEC-256 (b)), every `κ`. -/
theorem hasExtRegCCC_iff_hasCCC (κ : ℝ) :
    (∃ σ : ℝ → S, B.IsExtClosedCausalCurve κ σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ B.sing) ↔
      B.toSingular.HasCCC := by
  constructor
  · rintro ⟨σ, ⟨r, -, hpos, hr01, hc, hσ01, s₁, hs₁, s₂, hs₂, hne⟩, hreg⟩
    refine B.bbslem_CTC_onlyIf_reg κ ⟨fun s => Susp.mk (σ s, (r s).toNNReal),
      ⟨hc, ?_, s₁, hs₁, s₂, hs₂, fun h => hne ?_⟩, fun s hs => ?_⟩
    · show Susp.mk (σ 0, (r 0).toNNReal) = Susp.mk (σ 1, (r 1).toNNReal)
      rw [hσ01, hr01]
    · exact (Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos h (Real.toNNReal_pos.2 (hpos s₁ hs₁)))).1
    · exact B.mk_notMem_kSuspSing κ (Real.toNNReal_pos.2 (hpos s hs)) (hreg s hs)
  · rintro ⟨γ, hγ⟩
    have hc := hγ.1
    have hper := hγ.2.1
    obtain ⟨-, -, t₁, ht₁, t₂, ht₂, hne⟩ := B.isClosedCurve_fEps κ hγ one_pos
    have h01 : γ 0 = γ 1 := by have := hper 0; rw [zero_add] at this; exact this.symm
    refine ⟨γ, ⟨fun s => 1 / √(B.liftQ (γ s)), ?_, fun s _ =>
      div_pos one_pos (Real.sqrt_pos.2 (liftQ_comp_pos hc s)), by simp only [h01],
      (B.isClosedCurve_fEps κ hγ one_pos).1, h01, t₁, ht₁, t₂, ht₂, fun h => hne (by
        show B.fEps 1 (γ t₁) = B.fEps 1 (γ t₂); rw [h])⟩, fun s _ hs => ?_⟩
    · exact (continuous_const.div (Real.continuous_sqrt.comp (continuous_liftQ_comp hc))
        fun s => (Real.sqrt_pos.2 (liftQ_comp_pos hc s)).ne').continuousOn
    · exact fEps_notMem_sing κ hc one_pos s (B.mk_mem_kSuspSing κ hs _)

/-- A closed causal curve of `Σ` is an extended one. -/
theorem hasExtCCC_of_hasCCC (κ : ℝ) (h : B.toSingular.HasCCC) : B.HasExtCCC κ := by
  obtain ⟨σ, hσ, -⟩ := (B.hasExtRegCCC_iff_hasCCC κ).2 h
  exact ⟨σ, hσ⟩

/-! ## 3. Off the vertex: the « only if » through the rays over `𝒮`, and the « if » -/

/-- **A closed causal curve through a ray over `𝒮` is its own witness** (N18 § 1, step 2): if a
closed causal curve `Γ` of `e(Σ)` avoids the vertex and meets a ray over `𝒮`, then `dir ∘ Γ` is
an extended closed causal curve of `Σ` (radius `r ∘ Γ`), not constant by
`not_isClosedCurve_ray`. -/
theorem isExtClosedCausalCurve_dir_of_meets_ray (hB : IsLiftedSingularHSSurface S B) (κ : ℝ)
    {Γ : ℝ → Susp S} (hΓ : (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S)))
    (hmeet : ∃ s ∈ Icc (0 : ℝ) 1, (Γ s).dir ∈ B.sing) :
    B.IsExtClosedCausalCurve κ fun s => (Γ s).dir := by
  obtain ⟨hc, h01, s₁, hs₁, s₂, hs₂, hne⟩ := hΓ
  refine ⟨fun s => ((Γ s).r : ℝ), (NNReal.continuous_coe.comp Susp.continuous_r).comp_continuousOn hc.1,
    fun s hs => Susp.notMem_O_iff.1 (hO s hs), by simp only [h01], ?_, by simp only [h01], ?_⟩
  · convert hc using 1
    funext s
    exact mk_dir_toNNReal_r _
  · by_contra hn
    push Not at hn
    obtain ⟨t, ht, hts⟩ := hmeet
    refine B.not_isClosedCurve_ray hB κ hts (γ := Γ) (fun s hs => ?_)
      ⟨hc, h01, s₁, hs₁, s₂, hs₂, hne⟩
    exact ⟨((Γ s).dir, (Γ s).r), ⟨hn s hs t ht, Susp.notMem_O_iff.1 (hO s hs)⟩, Susp.mk_dir_r _⟩

/-- **`bbslem:CTC`, « only if », off the vertex** (every lifted singular HS-surface, every `κ`):
a closed causal curve of `e(Σ)` avoiding the vertex, through rays over `𝒮` or not, gives an
extended closed causal curve of `Σ`. -/
theorem hasExtCCC_of_isClosedCurve (hB : IsLiftedSingularHSSurface S B) (κ : ℝ)
    {Γ : ℝ → Susp S} (hΓ : (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) : B.HasExtCCC κ := by
  by_cases hm : ∃ s ∈ Icc (0 : ℝ) 1, (Γ s).dir ∈ B.sing
  · exact ⟨_, B.isExtClosedCausalCurve_dir_of_meets_ray hB κ hΓ hO hm⟩
  · push Not at hm
    refine B.hasExtCCC_of_hasCCC κ (B.bbslem_CTC_onlyIf_reg κ ⟨Γ, hΓ, fun s hs => ?_⟩)
    rw [← Susp.mk_dir_r (Γ s)]
    exact B.mk_notMem_kSuspSing κ (Susp.notMem_O_iff.1 (hO s hs)) (hm s hs)

/-- **`bbslem:CTC`, « if », off the vertex**: for an extended closed causal curve `σ` with
radius `r`, `[σ, r]` is a closed causal curve of `e(Σ)` avoiding the vertex. -/
theorem isClosedCurve_of_isExtClosedCausalCurve (κ : ℝ) {σ : ℝ → S}
    (h : B.IsExtClosedCausalCurve κ σ) :
    ∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) ∧
        ∀ s ∈ Icc (0 : ℝ) 1, (Γ s).dir = σ s := by
  obtain ⟨r, -, hpos, hr01, hc, hσ01, s₁, hs₁, s₂, hs₂, hne⟩ := h
  refine ⟨fun s => Susp.mk (σ s, (r s).toNNReal), ⟨hc, ?_, s₁, hs₁, s₂, hs₂, fun h => hne ?_⟩,
    fun s hs => Susp.notMem_O_iff.2 (Real.toNNReal_pos.2 (hpos s hs)),
    fun s hs => Susp.dir_mk_of_pos (q := (σ s, (r s).toNNReal)) (Real.toNNReal_pos.2 (hpos s hs))⟩
  · show Susp.mk (σ 0, (r 0).toNNReal) = Susp.mk (σ 1, (r 1).toNNReal)
    rw [hσ01, hr01]
  · exact (Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos h (Real.toNNReal_pos.2 (hpos s₁ hs₁)))).1

/-- **`bbslem:CTC` off the vertex** (every lifted singular HS-surface, every `κ`): `e(Σ)` has a
closed causal curve avoiding the vertex iff `Σ` has an extended closed causal curve
(DEC-272 (c), DEC-275 (a)). -/
theorem hasExtCCC_iff_offVertex (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) :
    (∃ Γ : ℝ → Susp S, (B.kSuspStructure κ).IsClosedCurve (KLe κ) Γ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) ↔ B.HasExtCCC κ := by
  constructor
  · rintro ⟨Γ, hΓ, hO⟩
    exact B.hasExtCCC_of_isClosedCurve hB κ hΓ hO
  · rintro ⟨σ, hσ⟩
    obtain ⟨Γ, hΓ, hO, -⟩ := B.isClosedCurve_of_isExtClosedCausalCurve κ hσ
    exact ⟨Γ, hΓ, hO⟩

/-- **The same for the curves of record through interactions** (`IsClosedCurveV`, DEC-269 (c)). -/
theorem hasExtCCC_of_isClosedCurveV (hB : IsLiftedSingularHSSurface S B) (κ : ℝ)
    {Γ : ℝ → Susp S} (hΓ : (B.kSuspStructure κ).IsClosedCurveV (KLe κ) Γ)
    (hO : ∀ s ∈ Icc (0 : ℝ) 1, Γ s ∉ (Susp.O : Set (Susp S))) : B.HasExtCCC κ :=
  B.hasExtCCC_of_isClosedCurve hB κ hΓ.isClosedCurve hO

end LiftedSingularHSStructure

/-! ## 4. Instances -/

/-- **Instance: an extended causal curve through `𝒮`** (`L` elliptic of cone angle `π`, `κ = −1`):
`𝔢(L)` has an extended causal curve constant at the singular apex `p̄`, whose radius increases
strictly. -/
theorem exists_isExtCausalCurve_through_sing :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : ℝ → BiSusp L),
      Δ.liftedSusp.IsExtCausalCurve (-1) σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∈ Δ.liftedSusp.sing := by
  obtain ⟨L, _, C, Δ, σ, γ, -, -, hσ, -, hγ, hray, -, -⟩ := exists_timelike_ray_radial
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∉ (Susp.O : Set (Susp (BiSusp L))) := fun s hs =>
    Susp.notMem_O_iff.2 (eq_mk_r_of_mem_suspCone_singleton (hray s hs)).1
  refine ⟨L, inferInstance, C, Δ, fun s => (γ s).dir, Δ.liftedSusp.isExtCausalCurve_dir (-1) hγ hO,
    fun s hs => ?_⟩
  have h := eq_mk_r_of_mem_suspCone_singleton (hray s hs)
  show (γ s).dir ∈ _
  rw [h.2, Susp.dir_mk_of_pos (q := (σ, (γ s).r)) h.1]
  exact hσ

/-- **Instance: a Misner line** (every `κ`): `𝔢(L)`, `L` Misner, has an extended closed causal
curve with values in its regular part. -/
theorem exists_misner_hasExtCCC :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType .misner ∧ ∀ κ : ℝ, ∃ σ : ℝ → BiSusp L, Δ.liftedSusp.IsExtClosedCausalCurve κ σ ∧
        ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ Δ.liftedSusp.sing := by
  obtain ⟨L, _, C, Δ, hC, -, hreg⟩ := exists_misner_hasRegCCC
  exact ⟨L, inferInstance, C, Δ, hC, fun κ =>
    (Δ.liftedSusp.hasExtRegCCC_iff_hasCCC κ).2 (Δ.liftedSusp.bbslem_CTC_onlyIf_reg κ (hreg κ).1)⟩

/-- **Instance: a time-like line** (every `κ`): `𝔢(L)`, `L` time-like, has no extended closed
causal curve with values in its regular part. -/
theorem exists_timelike_not_hasExtRegCCC :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (a : ℝ),
      C.HasType (.timelike true a) ∧ ∀ κ : ℝ, ¬ ∃ σ : ℝ → BiSusp L,
        Δ.liftedSusp.IsExtClosedCausalCurve κ σ ∧ ∀ s ∈ Icc (0 : ℝ) 1, σ s ∉ Δ.liftedSusp.sing := by
  obtain ⟨L, _, C, Δ, a, ht, hno⟩ := exists_timelike_not_hasRegCCC
  exact ⟨L, inferInstance, C, Δ, a, ht, fun κ h =>
    hno κ ((Δ.liftedSusp.bbslem_CTC_iff_reg κ).2 ((Δ.liftedSusp.hasExtRegCCC_iff_hasCCC κ).1 h))⟩

end GX
