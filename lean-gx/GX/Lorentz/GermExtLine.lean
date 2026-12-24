import GX.Lorentz.NoCorresponding
import GX.BBS.LineGermModel
import GX.BBS.LineChronal
import GX.BBS.LineAtlas

/-!
# BBS § 6.5, toward `bbsprop:extension2`: the germ extension at a corresponding pair of line points (A3 at line points, κ = −1, particle structures), future and past; the germ field of the interface of Thm 3.13 discharged

Target `T-bbs-s6-germ-ext-line` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N37 §§ 2–3, N38 § 4; DEC-213 (widened: definitional choices), DEC-214,
DEC-279, DEC-283). No ledger label of its own: **nothing is marked**. `bbsprop:extension2`
(`colI_v1.tex` l.2686–2765) is marked in `GX.Lorentz.CauchyGloballyHyperbolic`: this file is the line case of the step « it is an open
subset, hence φ extends » of its Hausdorffness argument (l.2716–2718), in the route of record of
DEC-283 (Sbierski's Thm 3.13); the regular case is `GX.Lorentz.GermExtRegular`. Lives under
`GX/Lorentz` (DEC-33): imports the strict `GX.Lorentz.NoCorresponding`, `GX.BBS.LineGermModel`,
`GX.BBS.LineChronal`, `GX.BBS.LineAtlas` (lean-causal through them). **0 `sorry`**, standard
axioms only.

> Up to time reversal, we can assume that $x_1$ lies in $S^+_1$: it implies that all the
> $\varphi_1(y_n)$ lies in $I^-(S^+_1)$, and that, if $U_1$ is small enough, $U_1 \cap I^-(x_1)$
> is contained in $\varphi_1(M')$. It is an open subset, hence $\varphi$ extends to some AdS
> isometry $\overline{\varphi}$ between $U_1$ and $U_2$ (reducing the $U_i$ if necessary).
> (`colI_v1.tex` l.2716–2718)

## Main declarations

* § 1 `GX.eq_singLine_zero_of_mem_O` (the vertex is the line point `0`);
  `GX.SingularChartStructure.IsParticleStructure.exists_lineSeg_below` (for a vertex reading `φ`
  of `x` by a time-like line and every Causality extending the precausality: the line points
  `φ⁻¹ (singLine L (θ⁻¹ u))`, `0 < |u| < ε`, lie in the chart, before `x` for `u < 0`, after `x`
  for `u > 0`).
* § 2 `GX.SingularChartStructure.IsParticleStructure.eventuallyEq_of_isPreconnected` (the
  identity principle on a preconnected set of a particle structure, singular points allowed).
* § 3 `GX.SingularChartStructure.germExt_line_of_seg` (the transport, from any preconnected set of
  line parameters accumulating at `0` and before `p`); **`GX.SingularChartStructure.germExt_line_future`**
  (A3 future at a corresponding pair of singular points: `Φ` with `p ∈ Φ.source`,
  `A₁.IsIso A₂ Φ`, `Φ p = q`, `Φ = ψ` on `Φ.source ∩ U`); **`…germExt_line_past`** (the same for
  `C.dual`, `D.dual`, from the segment above `p`).
* § 4 **`GX.SingularChartStructure.noCorrGerm_line`** (`NoCorrGerm P past true`, both `past`, for
  every class inside DEC-279's satisfying (K)); `…NoCorrInterface.of_lineSlice` (the interface
  from (K) and the slices at line points); `…exists_isIso_of_isMax_of_lineSlice`
  (`bbsprop:extension2` for DEC-279's class from (K) and the slices at line points).
* § 5 instances: `GX.germExtLine_segment_instance` (the new hypotheses — particle structure, `C`
  extending the precausality, a vertex reading of a singular point by a time-like line — and the
  conclusion of `exists_lineSeg_below` at the local model `e(𝔢(L))` of a time-like line, `φ` the
  identity, `x` the vertex); `GX.noCorrInterface_noSingTargets_of_lineSlice` (the interface on
  `noSingTargets` through `of_lineSlice`).

## Route (N37 § 3, N38 § 4)

The vertex readings `φ₁` of `p`, `φ₂` of `q` (`IsParticleStructure`); the segment of the line
below `p` in `φ₁` (LineChronal, through `θ⁻¹`), inside the piece of `germ_exists_piece` for the
chart sources, so inside `U`; `Ψ₀ = φ₂ ∘ Ψ ∘ φ₁⁻¹` along it, tending to the vertex
(`germ_tendsto_of_corresponds`); `exists_lineGerm_model` gives `F`, `F vertex = vertex`;
`Φ = φ₂⁻¹ ∘ F ∘ φ₁` equals `Ψ` near the segment; a second piece inside `Φ.source` meets the
segment and the component of `germ_exists_open_subset_connectedComponentIn`, and the identity
principle of § 2 on that component gives `Φ = ψ` on `Φ.source ∩ U` after restriction.

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| κ = −1, particle structures | ✓ `A₁ A₂ : SingularKStructure (-1) _`, `IsParticleStructure` both |
| the setting of `germExt_regular_future` | ✓ every hypothesis carried, named as there; `M` locally connected is not assumed (a particle structure is, `locallyConnectedSpace`) |
| `C` extending the precausality | ✓ `hC : C.toPrecausality = A₁.precausality` (the segment of the line is chronal for `C`); `D` extending `A₂`'s is not used |
| `p`, `q` singular (both, by type agreement) | ✓ `hp`, `hq`; in `noCorrGerm_line` `q` singular from the field's hypothesis `p ∈ sing ↔ q ∈ sing` (type agreement is `corrPair_mem_sing_iff`/`_past`) |
| `Φ` with `p ∈ Φ.source`, `A₁.IsIso A₂ Φ`, `Φ p = q`, `EqOn Φ ψ (Φ.source ∩ U)`, future and past | ✓ `germExt_line_future`, `germExt_line_past` |
| discharges `NoCorrGerm P past true` for DEC-279's class | ⚠ under (K) only: `noCorrGerm_line` for every `P` inside DEC-279's class `NoCorrCausal P`, as `NoCorrInterface.of_line` for the regular field (the germ lemma's causal inputs GH, Tarentin, push-up, closed `J±` come from (K)) |

## SCOPE (disclosed)

* **(a) Instance.** No κ = −1 particle Causality with a singular point is proved globally
  hyperbolic and Tarentin at the pin (N36 § 6, T-bbs-s6-cbg-causal-inputs), so the whole set of
  hypotheses of `germExt_line_future` with `p`, `q` singular is not instantiated here. The new
  hypotheses (particle structure, the precausality, the singular point and its vertex reading by a
  time-like line) are instantiated at `e(𝔢(L))` with the conclusion of § 1, which is the only step
  that uses them beyond `exists_lineGerm_model` (whose own instance is `lineGerm_model_flip`).
* **(b) What the interface still carries for DEC-279's class**: (K) and the slices at line points
  (T-bbs-s6-cone-slice-line); the germ field is discharged here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.Lorentz.NoCorresponding`.
-/

noncomputable section

open Set Filter Topology Function TopologicalSpace

universe u

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The vertex and the segment of the line on either side of it -/

section Segment

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The vertex of `e(𝔢(L))` is the line point `0`.** -/
theorem eq_singLine_zero_of_mem_O [Nonempty L] {z : Susp (BiSusp L)}
    (hz : z ∈ (Susp.O : Set (Susp (BiSusp L)))) : z = singLine L 0 := by
  refine Susp.eq_of_mem_O hz ?_
  unfold singLine
  rw [if_pos le_rfl]
  show Real.toNNReal (-0) = 0
  simp

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

namespace SingularChartStructure.IsParticleStructure

/-- **The segment of the line below a vertex reading** (proper time in `]−ε, 0[`): for a vertex
reading `φ` of `x` by a time-like line, the line points `φ⁻¹ (singLine L (θ⁻¹ u))`, `−ε < u < 0`,
lie in `φ.target`'s preimage and are chronologically before `x`, for every Causality extending
`A.precausality`. -/
theorem exists_lineSeg_below (hA : A.IsParticleStructure) {D : Causal.Causality M}
    (hD : D.toPrecausality = A.precausality) {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ) (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0)
    {x : M} (hx : x ∈ φ.source) (hO : φ x ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    haveI := C.nonempty
    ∃ ε > 0, ε < Real.pi ∧ ∀ u ∈ Ioo (-ε) ε,
      singLine L (lineThetaInv (C.pt : 𝕄) u) ∈ φ.target ∧
        (u < 0 → D.lt ⊤ (φ.symm (singLine L (lineThetaInv (C.pt : 𝕄) u))) x) ∧
        (0 < u → D.lt ⊤ x (φ.symm (singLine L (lineThetaInv (C.pt : 𝕄) u)))) := by
  haveI := C.nonempty
  have hpi := Real.pi_pos
  have hx0 : φ x = singLine L 0 := eq_singLine_zero_of_mem_O hO
  have h0 : lineThetaInv (C.pt : 𝕄) 0 = 0 := by simp [lineThetaInv]
  have hIoo : Ioo (-Real.pi) Real.pi ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (by linarith) hpi
  have hγc : ContinuousAt (fun u => singLine L (lineThetaInv (C.pt : 𝕄) u)) 0 :=
    (continuous_singLine L).continuousAt.comp
      ((continuousOn_lineThetaInv (C.pt : 𝕄)).continuousAt hIoo)
  have hpre : (fun u => singLine L (lineThetaInv (C.pt : 𝕄) u)) ⁻¹' φ.target ∈ 𝓝 (0 : ℝ) :=
    hγc.preimage_mem_nhds (φ.open_target.mem_nhds (by
      show singLine L (lineThetaInv (C.pt : 𝕄) 0) ∈ φ.target
      rw [h0, ← hx0]; exact φ.map_source hx))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hpre
  have hmem : ∀ v : ℝ, |v| < ε₀ → singLine L (lineThetaInv (C.pt : 𝕄) v) ∈ φ.target :=
    fun v hv => hball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact hv)
  set ε := min ε₀ (Real.pi / 2) with hεdef
  have hε : 0 < ε := lt_min hε₀ (by linarith)
  have hεε₀ : ε ≤ ε₀ := min_le_left _ _
  have hεπ : ε ≤ Real.pi / 2 := min_le_right _ _
  have hxx : φ.symm (singLine L (lineThetaInv (C.pt : 𝕄) 0)) = x := by
    rw [h0, ← hx0, φ.left_inv hx]
  have key : ∀ a b : ℝ, a < b → -ε < a → b < ε →
      D.lt ⊤ (φ.symm (singLine L (lineThetaInv (C.pt : 𝕄) a)))
        (φ.symm (singLine L (lineThetaInv (C.pt : 𝕄) b))) := by
    intro a b hab ha hb
    have hsub : Icc a b ⊆ Ioo (-Real.pi) Real.pi := fun v hv =>
      ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have h := particle_lt_singLine hA hφ hQ hab
      ((continuousOn_lineThetaInv (C.pt : 𝕄)).mono hsub)
      (fun v hv => lineTheta_lineThetaInv hQ (hsub hv))
      (fun v hv => hmem v (abs_lt.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩))
      (W := ⊤) (fun _ _ => trivial)
    show D.toPrecausality.lt ⊤ _ _
    rw [hD]
    exact h
  refine ⟨ε, hε, by linarith, fun u hu => ⟨hmem u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩),
    fun hu0 => ?_, fun hu0 => ?_⟩⟩
  · have h := key u 0 hu0 hu.1 hε
    rwa [hxx] at h
  · have h := key 0 u hu0 (by linarith) hu.2
    rwa [hxx] at h

end SingularChartStructure.IsParticleStructure

end Segment

/-! ## 2. The identity principle along a preconnected set of a particle structure -/

namespace SingularChartStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}

/-- **The identity principle on a preconnected set, singular points allowed**: two isomorphisms
of a particle structure agreeing near one point of a preconnected set `Ω` inside both sources
agree near every point of `Ω`. -/
theorem IsParticleStructure.eventuallyEq_of_isPreconnected (hA : A.IsParticleStructure)
    {Φ₁ Φ₂ : OpenPartialHomeomorph M N} (h₁ : A.IsIso B Φ₁) (h₂ : A.IsIso B Φ₂) {Ω : Set M}
    (hΩc : IsPreconnected Ω) (hΩs : Ω ⊆ Φ₁.source ∩ Φ₂.source) {x₀ : M} (hx₀ : x₀ ∈ Ω)
    (heq : Φ₁ =ᶠ[𝓝 x₀] Φ₂) : ∀ z ∈ Ω, Φ₁ =ᶠ[𝓝 z] Φ₂ := by
  have hu : IsOpen {z | Φ₁ =ᶠ[𝓝 z] Φ₂} := isOpen_setOf_eventually_nhds
  have h := hΩc.subset_of_closure_inter_subset hu ⟨x₀, hx₀, heq⟩ fun z hz =>
    hA.eventuallyEq_of_mem_closure h₁ h₂ (hΩs hz.2).1 (hΩs hz.2).2 hz.1
  exact fun z hz => h hz

end SingularChartStructure

/-! ## 3. The germ at a pair of line points -/

namespace SingularChartStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {A₁ : SingularKStructure (-1) M} {A₂ : SingularKStructure (-1) N}

/-- **The germ at a corresponding pair of line points, from a segment of the line below `p`**
(the transport of N37 § 3 / N38 § 4): the hypotheses of `germExt_regular_future`, the vertex
readings `φ₁` of `p`, `φ₂` of `q` (`L₂` time-like), and a preconnected set `S ⊆ ℝ`, `0 ∈ closure S`,
of line parameters whose points `φ₁⁻¹ (singLine L₁ s)` are chronologically before `p`. -/
theorem germExt_line_of_seg [T2Space N] (hA₁ : A₁.IsParticleStructure)
    {C : Causal.Causality M} {D : Causal.Causality N} {U : Opens M}
    {V : Opens N} {ψ : M → N} {g : N → M} {Ψ : OpenPartialHomeomorph M N}
    (hΨ : A₁.IsIso A₂ Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C D U V ψ g) (hcvU : C.CausallyConvexIn (U : Set M) ⊤)
    (hcvV : D.CausallyConvexIn (V : Set N) ⊤) (hGD : D.GloballyHyperbolic) (hTD : D.Tarentin)
    (hSC : C.StronglyCausal) (harc : C.CausallyArcConnected) {p : M} {q : N}
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {T : Set N} (hTV : T ⊆ V) (hsep : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂] {C₁ : GammaLinkCircle L₁}
    {C₂ : GammaLinkCircle L₂} {Δ₁ : C₁.DevData} {Δ₂ : C₂.DevData}
    (hQ₂ : Causal.Flat.minkQ (C₂.pt : 𝕄) < 0)
    {φ₁ : OpenPartialHomeomorph M (Susp (BiSusp L₁))}
    (hφ₁ : A₁.IsIso (Δ₁.liftedSusp.kSuspStructure (-1)) φ₁) (hp₁ : p ∈ φ₁.source)
    (hO₁ : φ₁ p ∈ (Susp.O : Set (Susp (BiSusp L₁))))
    {φ₂ : OpenPartialHomeomorph N (Susp (BiSusp L₂))}
    (hφ₂ : A₂.IsIso (Δ₂.liftedSusp.kSuspStructure (-1)) φ₂) (hq₂ : q ∈ φ₂.source)
    (hO₂ : φ₂ q ∈ (Susp.O : Set (Susp (BiSusp L₂))))
    {S : Set ℝ} (hSc : IsPreconnected S) (hS0 : (0 : ℝ) ∈ closure S) :
    haveI := C₁.nonempty
    (∀ s ∈ S, singLine L₁ s ∈ φ₁.target ∧ C.lt ⊤ (φ₁.symm (singLine L₁ s)) p) →
    ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ A₁.IsIso A₂ Φ ∧ Φ p = q ∧
      EqOn Φ ψ (Φ.source ∩ U) := by
  haveI := C₁.nonempty; haveI := C₂.nonempty
  intro hSt
  haveI := hA₁.locallyConnectedSpace
  have hv₁ : φ₁ p = singLine L₁ 0 := eq_singLine_zero_of_mem_O hO₁
  have hv₂ : φ₂ q = singLine L₂ 0 := eq_singLine_zero_of_mem_O hO₂
  have hpcl : p ∈ closure (U : Set M) := Causal.CBG.mem_closure_of_corresponds hc
  -- the line points `x s` read in `M`
  set x : ℝ → M := fun s => φ₁.symm (singLine L₁ s) with hxdef
  have hx0 : x 0 = p := by simp only [x]; rw [← hv₁, φ₁.left_inv hp₁]
  have hxT : Tendsto x (𝓝 0) (𝓝 p) := by
    have hcont : ContinuousAt x 0 :=
      (φ₁.continuousAt_symm (by rw [← hv₁]; exact φ₁.map_source hp₁)).comp
        (continuous_singLine L₁).continuousAt
    have h := hcont.tendsto
    rwa [hx0] at h
  -- the first piece, in the chart sources
  obtain ⟨a₁, -, ha₁p, W₁, -, -, hW₁d, hW₁s⟩ := Causal.CBG.germ_exists_piece hcorr hcvU hcvV
    hGD hTD hSC harc hZp hZq hPC hPD hclC hclD hTV hsep hc (φ₁.open_source.mem_nhds hp₁)
    (φ₂.open_source.mem_nhds hq₂)
  have hev₁ : ∀ᶠ s in 𝓝 (0 : ℝ), x s ∈ C.Iplus ⊤ {a₁} :=
    hxT (C.isOpen_Iplus.mem_nhds (by simpa using ha₁p))
  obtain ⟨η, hη, hηsub⟩ := Metric.mem_nhds_iff.1 hev₁
  set S₁ := S ∩ Metric.ball (0 : ℝ) η with hS₁def
  have hS₁c : IsPreconnected S₁ := by
    rw [isPreconnected_iff_ordConnected] at hSc ⊢
    refine hSc.inter ?_
    rw [Real.ball_eq_Ioo]
    exact ordConnected_Ioo
  have hS₁0 : (0 : ℝ) ∈ closure S₁ := by
    rw [mem_closure_iff_nhds] at hS0 ⊢
    intro t ht
    obtain ⟨y, hyt, hyS⟩ := hS0 _ (inter_mem ht (Metric.ball_mem_nhds 0 hη))
    exact ⟨y, hyt.1, hyS, hyt.2⟩
  have hxlt : ∀ s ∈ S₁, x s ∈ C.Iminus ⊤ {p} := fun s hs => by
    simpa using (hSt s hs.1).2
  have hxW₁ : ∀ s ∈ S₁, x s ∈ W₁ := fun s hs => hW₁d ⟨hηsub hs.2, hxlt s hs⟩
  have hxU : ∀ s ∈ S₁, x s ∈ U := fun s hs => (hW₁s (hxW₁ s hs)).1.1.1
  have hxψ : ∀ s ∈ S₁, ψ (x s) ∈ φ₂.source := fun s hs => (hW₁s (hxW₁ s hs)).1.2
  -- the germ read in the models
  set Ψ₀ := φ₁.symm.trans (Ψ.trans φ₂) with hΨ₀def
  have hΨ₀ : (Δ₁.liftedSusp.kSuspStructure (-1)).IsIso (Δ₂.liftedSusp.kSuspStructure (-1)) Ψ₀ :=
    hφ₁.symm.trans (hΨ.trans hφ₂)
  have hΨ₀src : ∀ s ∈ S₁, singLine L₁ s ∈ Ψ₀.source := by
    intro s hs
    rw [hΨ₀def, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    refine ⟨(hSt s hs.1).1, hUΨ (hxU s hs), ?_⟩
    show Ψ (x s) ∈ φ₂.source
    rw [← hψ (hxU s hs)]
    exact hxψ s hs
  have hΨ₀val : ∀ s ∈ S₁, Ψ₀ (singLine L₁ s) = φ₂ (ψ (x s)) := by
    intro s hs
    rw [hψ (hxU s hs)]
    rfl
  have hlim : Tendsto (fun s => Ψ₀ (singLine L₁ s)) (𝓝[S₁] 0) (𝓝 (singLine L₂ 0)) := by
    have hx' : Tendsto x (𝓝[S₁] 0) (𝓝[(U : Set M) ∩ C.Iminus ⊤ {p}] p) :=
      tendsto_nhdsWithin_iff.2 ⟨hxT.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun s hs => ⟨hxU s hs, hxlt s hs⟩⟩
    have hψT := Causal.CBG.germ_tendsto_of_corresponds hcorr hcvU hcvV hGD hTD hZp hZq hPC hPD
      hclC hclD hTV hsep hc
    have h3 := (φ₂.continuousAt hq₂).tendsto.comp (hψT.comp hx')
    rw [hv₂] at h3
    exact h3.congr' (eventually_nhdsWithin_of_forall fun s hs => (hΨ₀val s hs).symm)
  -- the line germ in the model
  obtain ⟨F, hF, hF0, hFv, δ, hδ, hFS⟩ := Δ₁.exists_lineGerm_model Δ₂ hQ₂ hΨ₀ hS₁c hS₁0 hΨ₀src
    hlim
  -- carried back to `M`, `N`
  set Φ := φ₁.trans (F.trans φ₂.symm) with hΦdef
  have hΦI : A₁.IsIso A₂ Φ := hφ₁.trans (hF.trans hφ₂.symm)
  have hpΦ : p ∈ Φ.source := by
    rw [hΦdef, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source]
    refine ⟨hp₁, show φ₁ p ∈ F.source by rw [hv₁]; exact hF0, ?_⟩
    show F (φ₁ p) ∈ φ₂.target
    rw [hv₁, hFv, ← hv₂]
    exact φ₂.map_source hq₂
  have hΦp : Φ p = q := by
    show φ₂.symm (F (φ₁ p)) = q
    rw [hv₁, hFv, ← hv₂, φ₂.left_inv hq₂]
  -- `Φ = Ψ` near the line points of the segment
  have hagree : ∀ s ∈ S₁, |s| < δ → Φ =ᶠ[𝓝 (x s)] Ψ := by
    intro s hs hsδ
    obtain ⟨-, hFeq⟩ := hFS s hs hsδ
    have hxs1 : x s ∈ φ₁.source := φ₁.map_target (hSt s hs.1).1
    have hφx : φ₁ (x s) = singLine L₁ s := φ₁.right_inv (hSt s hs.1).1
    have hxΨ : x s ∈ Ψ.source := hUΨ (hxU s hs)
    have hΨx2 : Ψ (x s) ∈ φ₂.source := by rw [← hψ (hxU s hs)]; exact hxψ s hs
    have e1 : ∀ᶠ y in 𝓝 (x s), F (φ₁ y) = Ψ₀ (φ₁ y) :=
      (φ₁.continuousAt hxs1).tendsto.eventually (by rw [hφx]; exact hFeq)
    filter_upwards [e1, φ₁.open_source.mem_nhds hxs1,
      (Ψ.continuousAt hxΨ).preimage_mem_nhds (φ₂.open_source.mem_nhds hΨx2)] with y h1 h2 h4
    show φ₂.symm (F (φ₁ y)) = Ψ y
    rw [h1]
    show φ₂.symm (φ₂ (Ψ (φ₁.symm (φ₁ y)))) = Ψ y
    rw [φ₁.left_inv h2, φ₂.left_inv h4]
  -- the second piece, inside `Φ.source`
  obtain ⟨a₂, ha₂U, ha₂p, W₂, -, hW₂c, hW₂d, hW₂s⟩ := Causal.CBG.germ_exists_piece hcorr hcvU
    hcvV hGD hTD hSC harc hZp hZq hPC hPD hclC hclD hTV hsep hc (Φ.open_source.mem_nhds hpΦ)
    (univ_mem (f := 𝓝 q))
  haveI : (𝓝[S₁] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hS₁0
  have hevδ : ∀ᶠ s in 𝓝[S₁] (0 : ℝ), |s| < δ :=
    nhdsWithin_le_nhds (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hδ) fun s hs => by
      simpa [Real.dist_eq] using hs)
  have heva : ∀ᶠ s in 𝓝[S₁] (0 : ℝ), x s ∈ C.Iplus ⊤ {a₂} :=
    (hxT.mono_left nhdsWithin_le_nhds) (C.isOpen_Iplus.mem_nhds (by simpa using ha₂p))
  have hevS : ∀ᶠ s in 𝓝[S₁] (0 : ℝ), s ∈ S₁ := self_mem_nhdsWithin
  obtain ⟨s, ⟨hsS, hsδ⟩, hsa⟩ := ((hevS.and hevδ).and heva).exists
  have hxW₂ : x s ∈ W₂ := hW₂d ⟨hsa, hxlt s hsS⟩
  -- the component through the second piece
  obtain ⟨x₃, -, ha₂x₃, hx₃p, O, hOo, hpO, hO⟩ :=
    Causal.CBG.germ_exists_open_subset_connectedComponentIn hSC harc hcvU hZp hpcl ha₂U ha₂p
      Φ.open_source hpΦ
  have hx₃W₂ : x₃ ∈ W₂ := hW₂d ⟨by simpa using ha₂x₃, by simpa using hx₃p⟩
  have hW₂Ω : W₂ ⊆ connectedComponentIn (Φ.source ∩ (U : Set M)) x₃ :=
    hW₂c.subset_connectedComponentIn hx₃W₂ fun z hz => ⟨(hW₂s hz).1.1.2, (hW₂s hz).1.1.1⟩
  have hΩs : connectedComponentIn (Φ.source ∩ (U : Set M)) x₃ ⊆ Φ.source ∩ Ψ.source :=
    fun z hz => ⟨(connectedComponentIn_subset _ _ hz).1, hUΨ (connectedComponentIn_subset _ _ hz).2⟩
  have hall := hA₁.eventuallyEq_of_isPreconnected hΦI hΨ isPreconnected_connectedComponentIn hΩs
    (hW₂Ω hxW₂) (hagree s hsS hsδ)
  refine ⟨Φ.restrOpen O hOo, ⟨hpΦ, hpO⟩, hΦI.restrOpen hOo, hΦp, ?_⟩
  rintro y ⟨⟨-, hyO⟩, hyU⟩
  show Φ y = ψ y
  rw [hψ hyU]
  exact (hall y (hO y ⟨hyO, hyU⟩)).self_of_nhds

/-- **A3, future, at a corresponding pair of line points** (κ = −1, particle structures;
lean-causal's `germExt_future`; the line case of `colI_v1.tex` l.2716–2718). The hypotheses of
`germExt_regular_future`, with `p`, `q` singular instead of regular, `A₁`, `A₂` particle
structures and `C` extending `A₁`'s precausality. -/
theorem germExt_line_future [T2Space N] (hA₁ : A₁.IsParticleStructure)
    (hA₂ : A₂.IsParticleStructure) {C : Causal.Causality M} {D : Causal.Causality N}
    (hC : C.toPrecausality = A₁.precausality) {U : Opens M}
    {V : Opens N} {ψ : M → N} {g : N → M} {Ψ : OpenPartialHomeomorph M N}
    (hΨ : A₁.IsIso A₂ Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C D U V ψ g) (hcvU : C.CausallyConvexIn (U : Set M) ⊤)
    (hcvV : D.CausallyConvexIn (V : Set N) ⊤) (hGD : D.GloballyHyperbolic) (hTD : D.Tarentin)
    (hSC : C.StronglyCausal) (harc : C.CausallyArcConnected) {p : M} {q : N}
    (hZp : p ∈ C.Zminus) (hZq : q ∈ D.Zminus) (hPC : C.PushUp) (hPD : D.PushUp)
    (hclC : ∀ x, IsClosed (C.Jplus ⊤ {x})) (hclD : ∀ y, IsClosed (D.Jplus ⊤ {y}))
    {T : Set N} (hTV : T ⊆ V) (hsep : D.Jplus ⊤ T ∈ 𝓝 q)
    (hc : Causal.CBG.Corresponds (U : Set M) ψ p q) (hp : p ∈ A₁.sing) (hq : q ∈ A₂.sing) :
    ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ A₁.IsIso A₂ Φ ∧ Φ p = q ∧
      EqOn Φ ψ (Φ.source ∩ U) := by
  obtain ⟨L₁, _, C₁, Δ₁, ⟨φ₁, hp₁, hO₁, hφ₁⟩, hQ₁⟩ := hA₁ p hp
  obtain ⟨L₂, _, C₂, Δ₂, ⟨φ₂, hq₂, hO₂, hφ₂⟩, hQ₂⟩ := hA₂ q hq
  haveI := C₁.nonempty
  obtain ⟨ε, hε, hεπ, hseg⟩ := hA₁.exists_lineSeg_below hC hφ₁ hQ₁ hp₁ hO₁
  have hsub : Ioo (-ε) 0 ⊆ Ioo (-Real.pi) Real.pi := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hSc : IsPreconnected (lineThetaInv (C₁.pt : 𝕄) '' Ioo (-ε) 0) :=
    isPreconnected_Ioo.image _ ((continuousOn_lineThetaInv _).mono hsub)
  have hS0 : (0 : ℝ) ∈ closure (lineThetaInv (C₁.pt : 𝕄) '' Ioo (-ε) 0) := by
    have h0 : lineThetaInv (C₁.pt : 𝕄) 0 = 0 := by simp [lineThetaInv]
    have hc0 : ContinuousWithinAt (lineThetaInv (C₁.pt : 𝕄)) (Ioo (-ε) 0) 0 :=
      ((continuousOn_lineThetaInv _).continuousAt
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)).continuousWithinAt
    have h := hc0.mem_closure_image (by
      rw [closure_Ioo (by linarith)]
      exact right_mem_Icc.2 (by linarith))
    rwa [h0] at h
  refine germExt_line_of_seg hA₁ hΨ hUΨ hψ hcorr hcvU hcvV hGD hTD hSC harc hZp hZq hPC hPD hclC
    hclD hTV hsep hc hQ₂ hφ₁ hp₁ hO₁ hφ₂ hq₂ hO₂ hSc hS0 ?_
  rintro _ ⟨u, hu, rfl⟩
  have h := hseg u ⟨hu.1, hu.2.trans hε⟩
  exact ⟨h.1, h.2.1 hu.2⟩

/-- **A3, past, at a corresponding pair of line points**: `germExt_line_future` for `C.dual`,
`D.dual` (the segment of the line above `p`). -/
theorem germExt_line_past [T2Space N] (hA₁ : A₁.IsParticleStructure)
    (hA₂ : A₂.IsParticleStructure) {C : Causal.Causality M} {D : Causal.Causality N}
    (hC : C.toPrecausality = A₁.precausality) {U : Opens M}
    {V : Opens N} {ψ : M → N} {g : N → M} {Ψ : OpenPartialHomeomorph M N}
    (hΨ : A₁.IsIso A₂ Ψ) (hUΨ : (U : Set M) ⊆ Ψ.source) (hψ : EqOn ψ Ψ U)
    (hcorr : Causal.CBG.IsCorrPair C.dual D.dual U V ψ g)
    (hcvU : C.dual.CausallyConvexIn (U : Set M) ⊤) (hcvV : D.dual.CausallyConvexIn (V : Set N) ⊤)
    (hGD : D.dual.GloballyHyperbolic) (hTD : D.dual.Tarentin) (hSC : C.dual.StronglyCausal)
    (harc : C.dual.CausallyArcConnected) {p : M} {q : N}
    (hZp : p ∈ C.dual.Zminus) (hZq : q ∈ D.dual.Zminus) (hPC : C.dual.PushUp)
    (hPD : D.dual.PushUp) (hclC : ∀ x, IsClosed (C.dual.Jplus ⊤ {x}))
    (hclD : ∀ y, IsClosed (D.dual.Jplus ⊤ {y})) {T : Set N} (hTV : T ⊆ V)
    (hsep : D.dual.Jplus ⊤ T ∈ 𝓝 q) (hc : Causal.CBG.Corresponds (U : Set M) ψ p q)
    (hp : p ∈ A₁.sing) (hq : q ∈ A₂.sing) :
    ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ A₁.IsIso A₂ Φ ∧ Φ p = q ∧
      EqOn Φ ψ (Φ.source ∩ U) := by
  obtain ⟨L₁, _, C₁, Δ₁, ⟨φ₁, hp₁, hO₁, hφ₁⟩, hQ₁⟩ := hA₁ p hp
  obtain ⟨L₂, _, C₂, Δ₂, ⟨φ₂, hq₂, hO₂, hφ₂⟩, hQ₂⟩ := hA₂ q hq
  haveI := C₁.nonempty
  obtain ⟨ε, hε, hεπ, hseg⟩ := hA₁.exists_lineSeg_below hC hφ₁ hQ₁ hp₁ hO₁
  have hsub : Ioo 0 ε ⊆ Ioo (-Real.pi) Real.pi := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hSc : IsPreconnected (lineThetaInv (C₁.pt : 𝕄) '' Ioo 0 ε) :=
    isPreconnected_Ioo.image _ ((continuousOn_lineThetaInv _).mono hsub)
  have hS0 : (0 : ℝ) ∈ closure (lineThetaInv (C₁.pt : 𝕄) '' Ioo 0 ε) := by
    have h0 : lineThetaInv (C₁.pt : 𝕄) 0 = 0 := by simp [lineThetaInv]
    have hc0 : ContinuousWithinAt (lineThetaInv (C₁.pt : 𝕄)) (Ioo 0 ε) 0 :=
      ((continuousOn_lineThetaInv _).continuousAt
        (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)).continuousWithinAt
    have h := hc0.mem_closure_image (by
      rw [closure_Ioo (by linarith)]
      exact left_mem_Icc.2 hε.le)
    rwa [h0] at h
  refine germExt_line_of_seg hA₁ hΨ hUΨ hψ hcorr hcvU hcvV hGD hTD hSC harc hZp hZq hPC hPD hclC
    hclD hTV hsep hc hQ₂ hφ₁ hp₁ hO₁ hφ₂ hq₂ hO₂ hSc hS0 ?_
  rintro _ ⟨u, hu, rfl⟩
  have h := hseg u ⟨by linarith [hu.1], hu.2⟩
  exact ⟨h.1, h.2.2 hu.1⟩

end SingularChartStructure

/-! ## 4. The line fields of the interface -/

namespace SingularChartStructure

variable {P : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
  Causal.Causality N → Prop}

/-- **The germ field at line pairs is discharged** for every class inside DEC-279's that
satisfies (K): `NoCorrGerm P past true`, future and past. -/
theorem noCorrGerm_line
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hK : NoCorrCausal P) (past : Bool) : NoCorrGerm P past true := by
  intro N₁ _ B₁ D₁ N₂ _ B₂ D₂ h₁ h₂ hD₁ hD₂ U V ψ g Ψ hΨ hUΨ hψ hcorr hcvU hcvV T hTV p q hsep
    hc hty hline
  have hp : p ∈ B₁.sing := hline rfl
  have hq : q ∈ B₂.sing := hty.1 hp
  haveI : T2Space N₁ := (hP _ _ _ h₁).1.1
  haveI : T2Space N₂ := (hP _ _ _ h₂).1.1
  have hA₁ : B₁.IsParticleStructure := (hP _ _ _ h₁).1.2.2
  have hA₂ : B₂.IsParticleStructure := (hP _ _ _ h₂).1.2.2
  obtain ⟨GH₁, Ta₁, PU₁, -⟩ := hK N₁ B₁ D₁ h₁ hD₁
  obtain ⟨GH₂, Ta₂, PU₂, -⟩ := hK N₂ B₂ D₂ h₂ hD₂
  have hZ₁ := hA₁.mem_Zminus_inter_Zplus hD₁ p
  have hZ₂ := hA₂.mem_Zminus_inter_Zplus hD₂ q
  cases past
  · exact germExt_line_future hA₁ hA₂ hD₁ hΨ hUΨ hψ hcorr hcvU hcvV GH₂ Ta₂
      (GH₁.stronglyCausal Ta₁) (causallyArcConnected hD₁) hZ₁.1 hZ₂.1 PU₁ PU₂
      (GH₁.isClosed_Jplus_singleton Ta₁) (GH₂.isClosed_Jplus_singleton Ta₂) hTV hsep hc hp hq
  · exact germExt_line_past hA₁ hA₂ hD₁ hΨ hUΨ hψ hcorr hcvU hcvV
      (Causal.Causality.dual_globallyHyperbolic.2 GH₂) (Causal.Causality.dual_tarentin.2 Ta₂)
      (Causal.Causality.dual_stronglyCausal.2 (GH₁.stronglyCausal Ta₁))
      (Causal.Causality.dual_causallyArcConnectedOn.2 (causallyArcConnected hD₁)) hZ₁.2 hZ₂.2
      (Causal.Causality.dual_pushUp.2 PU₁) (Causal.Causality.dual_pushUp.2 PU₂)
      (GH₁.isClosed_Jminus_singleton Ta₁) (GH₂.isClosed_Jminus_singleton Ta₂) hTV hsep hc hp hq

/-- **The interface from (K) and the slices at line points** (`NoCorrInterface.of_line` with the
germ field discharged by `noCorrGerm_line`). -/
theorem NoCorrInterface.of_lineSlice
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → causalExtensionTargets N B D)
    (hK : NoCorrCausal P) (hS : ∀ past : Bool, NoCorrSlice P past true) : NoCorrInterface P :=
  NoCorrInterface.of_line hP hK (noCorrGerm_line hP hK) hS

/-- **`bbsprop:extension2` for DEC-279's class from (K) and the slices at line points**: the germ
field of the interface is no longer an input (`noCorrGerm_line`); two maximal extensions are
isometric over `M`. -/
theorem exists_isIso_of_isMax_of_lineSlice {M : Type u} [TopologicalSpace M]
    {A : SingularKStructure (-1) M} {C : Causal.Causality M} {S : Set M}
    (hK : NoCorrCausal causalExtensionTargets.{u})
    (hS : ∀ past : Bool, NoCorrSlice causalExtensionTargets.{u} past true)
    {e₁ e₂ : ExtensionFor causalExtensionTargets A C S} (h₁ : IsMax e₁) (h₂ : IsMax e₂) :
    ∃ φ : e₁.N ≃ₜ e₂.N, e₁.B.IsIso e₂.B φ.toOpenPartialHomeomorph ∧ φ ∘ e₁.i = e₂.i :=
  (NoCorrInterface.of_lineSlice (fun _ _ _ _ h => h) hK hS).exists_isIso_of_isMax h₁ h₂

end SingularChartStructure

/-! ## 5. Instances -/

/-- **Instance of the new hypotheses** (`IsParticleStructure`, `C` extending the precausality,
a vertex reading of a singular point by a time-like line) and of `exists_lineSeg_below`: at the
local model `e(𝔢(L))` of a time-like line (`exists_timelike_line_futpast`), `A` its κ-structure
(κ = −1), a particle structure, `D = adsParticleCausality`, `φ` the identity, `x` the vertex
`singLine L 0`, singular. -/
theorem germExtLine_segment_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      haveI := C.nonempty
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).toPrecausality =
        (Δ.liftedSusp.kSuspStructure (-1)).precausality ∧
      singLine L 0 ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsIso (Δ.liftedSusp.kSuspStructure (-1))
        (OpenPartialHomeomorph.refl (Susp (BiSusp L))) ∧
      singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      ∃ ε > 0, ε < Real.pi ∧ ∀ u ∈ Ioo (-ε) ε,
        (u < 0 → ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤
          (singLine L (lineThetaInv (C.pt : 𝕄) u)) (singLine L 0)) ∧
        (0 < u → ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤
          (singLine L 0) (singLine L (lineThetaInv (C.pt : 𝕄) u))) := by
  obtain ⟨L, tL, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
  haveI := C.nonempty
  have hA := Δ.isParticleStructure (-1) hQ
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    rw [← eq_singLine_zero_of_mem_O (L := L) (show Susp.mk (BiSusp.north L, 0) ∈
      (Susp.O : Set (Susp (BiSusp L))) from rfl)]
    rfl
  have hφ := SingularChartStructure.isIso_refl (Δ.liftedSusp.kSuspStructure (-1))
  obtain ⟨ε, hε, hεπ, h⟩ := hA.exists_lineSeg_below
    ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality hA) hφ hQ
    (x := singLine L 0) trivial hO
  refine ⟨L, tL, C, Δ, hA, hQ, rfl, Δ.mem_sing_of_mem_O hO, hφ, hO, ε, hε, hεπ,
    fun u hu => ⟨(h u hu).2.1, (h u hu).2.2⟩⟩

/-- **Instance of the line fields' discharge**: the interface on `noSingTargets` re-derived
through `NoCorrInterface.of_lineSlice` (the germ field at line pairs from `noCorrGerm_line`, the
slices at line points vacuous). -/
theorem noCorrInterface_noSingTargets_of_lineSlice :
    SingularChartStructure.NoCorrInterface SingularChartStructure.noSingTargets.{u} := by
  refine SingularChartStructure.NoCorrInterface.of_lineSlice (fun _ _ _ _ h => h.1)
    (fun _ _ _ _ h hD => h.2.2 hD) fun past => ?_
  intro N _ B D h _ y hline
  have hy := hline rfl
  rw [h.2.1] at hy
  exact hy.elim

end GX
