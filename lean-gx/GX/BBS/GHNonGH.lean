import GX.BBS.CauchySurface
import GX.BBS.ParticleStructure

/-!
# BBS § 6.4, `bbsrem:ghnongh`: in a singular AdS spacetime with a particle, the regular part of an achronal set (a Cauchy surface in particular) is never a Cauchy surface of the regular part `M*`; the witness, an inextensible causal curve of `M*` in `I⁻(x)` (or `I⁺(x)`) of a singular point `x`, both of whose ends converge to singular points

Target `T-bbs-s6-ghnongh` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-259 (b), DEC-260,
DEC-267 (a), DEC-269 (a)), route `papers/bbs/NOTES-3+1.md` N14 § 3. Source
`papers/bbs/legacy/labeled/colI_v1.tex`, l.2457–2461. Imports the strict `GX.BBS.CauchySurface`
(`IsCauchySurfaceFor`, lean-causal's `Causal.Cauchy`, `Causal.Inextensible` through it) and
`GX.BBS.ParticleStructure` (`IsParticleStructure`, `adsParticleCausality`). DEC-33: no `Causal.*`
import. **0 `sorry`**, standard axioms only.

* **`bbsrem:ghnongh`** — `colI_v1.tex:2457` — in its form of record, DEC-271 (delegated): the remark
  is about a spacetime with at least one particle, so it carries `A.sing.Nonempty`; for every `A : SingularKStructure (−1) M` with `hA : A.IsParticleStructure`,
  `[T2Space M]`, **if `A.sing` is non-empty**, every `S` achronal for `adsParticleCausality hA` has
  `¬ IsCauchySurfaceOn A.regOpens (S ∩ A.regOpens)`: `GX.SingularChartStructure.bbsrem_ghnongh`;
  for the Cauchy surfaces of record (DEC-269 (a)), every Causality `C`:
  `GX.SingularChartStructure.IsCauchySurfaceFor.not_isCauchySurfaceOn_regOpens`. With no singular
  point the conclusion is false, a finding: at κ = −1 by the every-κ lemma
  `…IsCauchySurfaceFor.isCauchySurfaceOn_regOpens_of_sing_eq_empty`; the concrete counter-instance
  is the κ = 0 flat sheet, `GX.sheetStructure_isCauchySurfaceOn_regOpens_slice` (its slice `t = 0`).

> The regular part of a Cauchy surface in $M$ is not a Cauchy surface in the regular part
> $M^\ast$, since causal curves can exit the regular region through a time-like singularity.
> (l.2457–2461)

## Main declarations

* § 1 (lean-causal layer, `[T2Space M]`): `GX.futureInextensible_Ioo_of_tendsto`,
  `GX.pastInextensible_Ioo_of_tendsto` (by time reversal), `GX.inextensible_Ioo_of_tendsto` — a
  causal curve of `W` over `]a, b[` converging at both ends to points off `W` is inextensible in `W`
  (the two-ended form of lean-causal's `inextensible_Iio_of_tendsto_not_mem`).
* § 2 (every κ): `…IsCurve.curveOn_Icc` (a sub-segment of FutPast's curve is a lean-causal
  `CurveOn`), `…IsCurve.exists_regular_piece` (between the last singular parameter before a
  regular one and the first after it), `…IsCurve.inextensible_regOpens` (such a piece is an
  inextensible causal curve of `M*` for every Causality extending `A.precausality`).
* § 3 (`κ = −1`): `…exists_isCurve_klt_sing_reg`, `…exists_isCurve_klt_reg_sing` — a time-like
  curve from a line point `x'` below (above) `x` to `x` (from `x`), regular at `1/2`: `x'` is
  read at the vertex by `φ' = centrePH c ∘ φ`, a regular `y ∈ φ'⁻¹(e(ℍ^±))` close to `x'` lies in
  `φ⁻¹(e(ℍ^∓))`, two radial curves concatenate at `y` (`IsCurve.concat`, `isLocTrans_klt_neg`).
  The route of N14 § 3 through `exists_line_relay` is replaced by this, the relay's statement not
  saying that its line point is singular nor its curves regular.
* § 4: **the core lemma** `…exists_inextensible_lt_of_mem_sing` (every singular `x` has an
  inextensible causal curve of `M*` in `I⁻(x)`) and `…exists_inextensible_gt_of_mem_sing` (in
  `I⁺(x)`); `bbsrem_ghnongh`; its instance `GX.exists_inextensible_lt_instance` (the model
  `e(𝔢(L))` of the elliptic circle of cone angle `π`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `M` (§ 6: « a singular AdS manifold admitting as singularities only massive particules and no interaction », l.2276–2277) | ⚠ weakened: `IsParticleStructure` (every singular point on a time-like line, any cone angle; no interaction is a theorem, DEC-267 (a)); κ = −1 |
| `M` a spacetime | ✓ carried as `[T2Space M]` (a spacetime is Hausdorff, `IsSingularKSpacetime`); used only for the uniqueness of limits at the two ends |
| « a Cauchy surface in `M` » | ⚠ weakened: only the achronality of `S` for the § 6 Causality is used (`bbsrem_ghnongh`); the definition of record (DEC-269 (a)) in the corollary |
| « a Cauchy surface in `M*` » | ✓ lean-causal's `IsCauchySurfaceOn A.regOpens`, every inextensible causal curve of the open `M* = A.singᶜ` meets `S ∩ M*` exactly once (DEC-14) |
| « time-like singularity » | ✓ every singular point of a particle structure is on a time-like line |
| `M` has a singular point | ✓ `A.sing.Nonempty`, the form of record (DEC-271), implicit in the remark (« exit … through a time-like singularity »); without it the remark is false (finding) |

## SCOPE (disclosed)

* **(a) The hypothesis `A.sing.Nonempty`** (the form of record, DEC-271). With `A.sing = ∅`, `M* = M` and every Cauchy
  surface of `M` is one of `M*` (`isCauchySurfaceOn_regOpens_of_sing_eq_empty`, every κ; instance
  the flat sheet, κ = 0, the library having no regular κ = −1 Cauchy surface). The remark presumes
  a particle; an imprecision, not a refutation, so no `not_…` name.
* **(b) Stronger than printed.** `S` need not be a Cauchy surface of `M`, nor meet the singular
  set: achronality suffices, and the singular point may be anywhere. The proof does not use the
  paper's mechanism that a curve « exits » through the particle *crossing* `S`; it uses one
  curve of `M*` ending at `x` from the past and one starting at `x` into the future.
* **(c) The ends of the witness.** Both ends of the core curve converge to singular points; the
  future end of `exists_inextensible_lt_of_mem_sing` is `x` itself or a singular point of `I⁻(x)`
  (the trimming of § 2 does not know that the radial leg into `x` is regular), so the lemma states
  only « every point in `I⁻(x)` », which is what the remark uses.
* **(d) Non-vacuity.** The core lemma is instantiated on `e(𝔢(L))`. An achronal set meeting the
  singular set of a particle structure is not exhibited: `{x}` is achronal iff `¬ x ≪ x` (no
  closed chain of time-like curves through `x`), and the library has no time function on
  `e(𝔢(L))`; a globally hyperbolic singular AdS spacetime with a particle is not built either
  (CauchySurface SCOPE). The hypotheses of `bbsrem_ghnongh` are instantiated together with
  `S = ∅` (`exists_bbsrem_ghnongh_instance`), those of the core lemma by
  `exists_inextensible_lt_instance`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology Relation NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A causal curve over `]a, b[` running out of `W` at both ends is inextensible -/

section Inextensible

variable {M : Type*} [TopologicalSpace M]

/-- **The future end** (`[T2Space M]`): a causal curve of `W` over `]a, b[` which tends, as
`τ → b⁻`, to a point `Q ∉ W` is future-inextensible in `W`. -/
theorem futureInextensible_Ioo_of_tendsto [T2Space M] {C : Causal.Causality M}
    {W : TopologicalSpace.Opens M} {a b : ℝ} (hab : a < b) {c : ℝ → M}
    (hc : C.CausalCurveIn W (Ioo a b) c) {Q : M} (hQ : Q ∉ W)
    (hlim : Tendsto c (𝓝[<] b) (𝓝 Q)) : C.FutureInextensible W (Ioo a b) c := by
  refine ⟨hc, ?_⟩
  rintro ⟨I', c', hcurve, ⟨φ, hφmono, hφmaps, hφoc, hφeq, hφend⟩, ⟨t', ht', hgrow⟩⟩
  set s₀ := (a + b) / 2 with hs₀def
  have hs₀ : s₀ ∈ Ioo a b := ⟨by rw [hs₀def]; linarith, by rw [hs₀def]; linarith⟩
  have hafter : ∀ s ∈ Ioo a b, φ s < t' := by
    intro s hs
    by_contra h
    obtain ⟨w, hw, hwt⟩ := hφend s hs t' ht' (not_lt.1 h)
    exact hgrow w hw (by rw [← hwt, hφeq w hw])
  have hne : (φ '' Ioo a b).Nonempty := ⟨_, mem_image_of_mem φ hs₀⟩
  have hbdd : BddAbove (φ '' Ioo a b) :=
    ⟨t', by rintro _ ⟨s, hs, rfl⟩; exact (hafter s hs).le⟩
  set σ := sSup (φ '' Ioo a b)
  have hle : ∀ s ∈ Ioo a b, φ s ≤ σ := fun s hs => le_csSup hbdd (mem_image_of_mem φ hs)
  have hσt : σ ≤ t' := csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (hafter s hs).le)
  have hσI : σ ∈ I' := hcurve.ordConnected.out (hφmaps hs₀) ht' ⟨hle s₀ hs₀, hσt⟩
  have hcont' : ContinuousWithinAt c' (Icc (φ s₀) σ) σ :=
    Causal.CurveOn.continuousOn C.toPrecausality.isRelFamily_le
      (hcurve.curve _ (hφmaps hs₀) _ hσI) _ ⟨hle _ hs₀, le_rfl⟩
  have hIoo : Ioo s₀ b ⊆ Ioo a b := fun τ hτ => ⟨hs₀.1.trans hτ.1, hτ.2⟩
  have hφlim : Tendsto φ (𝓝[<] b) (𝓝[Icc (φ s₀) σ] σ) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
      · obtain ⟨_, ⟨s₁, hs₁, rfl⟩, has₁⟩ := exists_lt_of_lt_csSup hne ha'
        filter_upwards [Ioo_mem_nhdsLT hs₁.2] with s hs
        exact has₁.trans (hφmono hs₁ ⟨hs₁.1.trans hs.1, hs.2⟩ hs.1)
      · filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
        exact (hle s (hIoo hs)).trans_lt ha'
    · filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs
      exact ⟨(hφmono hs₀ (hIoo hs) hs.1).le, hle s (hIoo hs)⟩
  have hlim1 : Tendsto c (𝓝[<] b) (𝓝 (c' σ)) := by
    refine (hcont'.tendsto.comp hφlim).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀.2] with s hs using hφeq s (hIoo hs)
  exact hQ (tendsto_nhds_unique hlim1 hlim ▸ hcurve.mem hσI)

/-- **The past end**, by time reversal. -/
theorem pastInextensible_Ioo_of_tendsto [T2Space M] {C : Causal.Causality M}
    {W : TopologicalSpace.Opens M} {a b : ℝ} (hab : a < b) {c : ℝ → M}
    (hc : C.CausalCurveIn W (Ioo a b) c) {P : M} (hP : P ∉ W)
    (hlim : Tendsto c (𝓝[>] a) (𝓝 P)) : C.PastInextensible W (Ioo a b) c := by
  have hc' : C.dual.CausalCurveIn W (Ioo (-b) (-a)) (fun t => c (-t)) := by
    have := hc.reverse
    rwa [neg_Ioo] at this
  have hlim' : Tendsto (fun t => c (-t)) (𝓝[<] (-a)) (𝓝 P) :=
    hlim.comp tendsto_neg_nhdsLT_neg
  have h := futureInextensible_Ioo_of_tendsto (C := C.dual) (by linarith : -b < -a) hc' hP hlim'
  rw [← neg_Ioo] at h
  exact Causal.Causality.dual_futureInextensible_iff.1 h

/-- **Both ends.** -/
theorem inextensible_Ioo_of_tendsto [T2Space M] {C : Causal.Causality M}
    {W : TopologicalSpace.Opens M} {a b : ℝ} (hab : a < b) {c : ℝ → M}
    (hc : C.CausalCurveIn W (Ioo a b) c) {P Q : M} (hP : P ∉ W) (hQ : Q ∉ W)
    (hlimP : Tendsto c (𝓝[>] a) (𝓝 P)) (hlimQ : Tendsto c (𝓝[<] b) (𝓝 Q)) :
    C.Inextensible W (Ioo a b) c :=
  Causal.Causality.inextensible_iff.2
    ⟨pastInextensible_Ioo_of_tendsto hab hc hP hlimP,
      futureInextensible_Ioo_of_tendsto hab hc hQ hlimQ⟩

end Inextensible


/-! ## 2. Curves of a singular κ-structure with both ends on the singular set -/

section Curves

variable {κ : ℝ} {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

variable {A : SingularKStructure κ M}

/-- **A sub-segment of an `R`-curve is an ETT curve**: FutPast's `R`-curve on `[0, 1]`, with
values in the open set `W` on `[a, b] ⊆ [0, 1]`, is a lean-causal `Causal.CurveOn` of `W` over
`[a, b]` for the chain relations of `R`-curves (`IsCurve.curveOn` is the case `[a, b] = [0, 1]`). -/
theorem IsCurve.curveOn_Icc {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M} (h : A.IsCurve R γ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) {W : TopologicalSpace.Opens M}
    (hW : ∀ s ∈ Icc a b, γ s ∈ W) :
    Causal.CurveOn (fun U => TransGen (CurveJoin (A.IsCurve R) U)) W γ a b where
  mem := hW
  rel t ht N _ htN := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨ha.trans ht.1, ht.2.trans hb⟩
    have hN : γ ⁻¹' N ∈ 𝓝[Icc (0 : ℝ) 1] t := h.1 t ht' (N.isOpen.mem_nhds htN)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hN
    refine ⟨t - δ, t + δ, by linarith, by linarith, fun s hs s' hs' h1 h2 h3 => ?_⟩
    refine TransGen.single ⟨fun r => γ (s + (s' - s) * r),
      h.comp_affine (ha.trans hs.1) h2 (hs'.2.trans hb), fun r hr => ?_, by simp, by simp⟩
    have hr1 : s ≤ s + (s' - s) * r := by nlinarith [hr.1]
    have hr2 : s + (s' - s) * r ≤ s' := by nlinarith [hr.2]
    refine hsub ⟨?_, ⟨(ha.trans hs.1).trans hr1, hr2.trans (hs'.2.trans hb)⟩⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- **Trimming to the regular part**: an `R`-curve of `A` on `[0, 1]` with both ends singular and
one regular point has a sub-segment `[a, b]`, `a < b`, with both ends singular and every interior
point regular (the last singular parameter before the regular one, the first after it). -/
theorem IsCurve.exists_regular_piece {R : KAmb 2 → KAmb 2 → Prop} {γ : ℝ → M}
    (hγ : A.IsCurve R γ) (h0 : γ 0 ∈ A.sing) (h1 : γ 1 ∈ A.sing) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc (0 : ℝ) 1) (hreg : γ t₀ ∉ A.sing) :
    ∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ b ≤ 1 ∧ γ a ∈ A.sing ∧ γ b ∈ A.sing ∧
      ∀ s ∈ Ioo a b, γ s ∉ A.sing := by
  set K₁ := Icc 0 t₀ ∩ γ ⁻¹' A.sing
  set K₂ := Icc t₀ 1 ∩ γ ⁻¹' A.sing
  have hK₁c : IsClosed K₁ := ContinuousOn.preimage_isClosed_of_isClosed
    (hγ.1.mono (Icc_subset_Icc le_rfl ht₀.2)) isClosed_Icc A.isClosed_sing
  have hK₂c : IsClosed K₂ := ContinuousOn.preimage_isClosed_of_isClosed
    (hγ.1.mono (Icc_subset_Icc ht₀.1 le_rfl)) isClosed_Icc A.isClosed_sing
  have hK₁n : K₁.Nonempty := ⟨0, ⟨le_rfl, ht₀.1⟩, h0⟩
  have hK₂n : K₂.Nonempty := ⟨1, ⟨ht₀.2, le_rfl⟩, h1⟩
  have hK₁b : BddAbove K₁ := ⟨t₀, fun s hs => hs.1.2⟩
  have hK₂b : BddBelow K₂ := ⟨t₀, fun s hs => hs.1.1⟩
  have ha := hK₁c.csSup_mem hK₁n hK₁b
  have hb := hK₂c.csInf_mem hK₂n hK₂b
  set a := sSup K₁
  set b := sInf K₂
  have hat : a < t₀ := lt_of_le_of_ne ha.1.2 fun h => hreg (h ▸ ha.2)
  have htb : t₀ < b := lt_of_le_of_ne hb.1.1 fun h => hreg (h ▸ hb.2)
  refine ⟨a, b, ha.1.1, hat.trans htb, hb.1.2, ha.2, hb.2, fun s hs hss => ?_⟩
  rcases le_or_gt s t₀ with hst | hst
  · have : s ≤ a := le_csSup hK₁b ⟨⟨ha.1.1.trans hs.1.le, hst⟩, hss⟩
    linarith [hs.1]
  · have : b ≤ s := csInf_le hK₂b ⟨⟨hst.le, hs.2.le.trans hb.1.2⟩, hss⟩
    linarith [hs.2]

/-- **An inextensible causal curve of the regular part** (every `κ`, `[T2Space M]`): a causal
curve of `A` on `[0, 1]` with both ends singular and every interior point regular is, over
`]0, 1[`, an inextensible causal curve of `M ∖ 𝓛` (`A.regOpens`) for every Causality `C` extending
`A.precausality`. -/
theorem IsCurve.inextensible_regOpens [T2Space M] {C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) {γ : ℝ → M} (hγ : A.IsCurve (KLe κ) γ)
    (h0 : γ 0 ∈ A.sing) (h1 : γ 1 ∈ A.sing) (hreg : ∀ s ∈ Ioo (0 : ℝ) 1, γ s ∉ A.sing) :
    C.Inextensible A.regOpens (Ioo 0 1) γ := by
  have hle : C.le = A.precausality.le := congrArg Causal.Precausality.le hC
  have hcurve : C.CausalCurveIn A.regOpens (Ioo 0 1) γ := by
    refine ⟨⟨1 / 2, by norm_num, by norm_num⟩, ordConnected_Ioo, fun a ha b hb => ?_⟩
    show Causal.CurveOn C.le A.regOpens γ a b
    rw [hle]
    rcases le_or_gt a b with hab | hab
    · exact hγ.curveOn_Icc ha.1.le hb.2.le fun s hs =>
        hreg s ⟨ha.1.trans_le hs.1, hs.2.trans_lt hb.2⟩
    · exact Causal.CurveOn.of_lt hab
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)) Ioo_subset_Icc_self
  have hI' : Icc (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1)) Ioo_subset_Icc_self
  exact inextensible_Ioo_of_tendsto (by norm_num) hcurve (P := γ 0) (Q := γ 1)
    (fun h => h h0) (fun h => h h1)
    ((hγ.1 0 ⟨le_rfl, zero_le_one⟩).mono_of_mem_nhdsWithin hI).tendsto
    ((hγ.1 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin hI').tendsto

end SingularChartStructure

end Curves


/-! ## 3. At a particle: a time-like curve from a singular point to `x` through a regular point -/

section Particle

/-- **Every neighbourhood in `BiSusp S` has a point off the poles** (`S` non-empty or not: the
point is `[σ, u]` with `0 < u < π`, near `[σ, t]`). -/
theorem BiSusp.exists_notMem_poles_of_mem_nhds {S : Type*} [TopologicalSpace S]
    {x : BiSusp S} {U : Set (BiSusp S)} (hU : U ∈ 𝓝 x) : ∃ y ∈ U, y ∉ BiSusp.poles S := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  set f : ℝ → BiSusp S := fun u => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u)
  have hf : Continuous f := BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hft : f t = BiSusp.mk σ t := by simp [f]
  have hpre : f ⁻¹' U ∈ 𝓝 (t : ℝ) := hf.continuousAt.preimage_mem_nhds (hft ▸ hU)
  have hcl : (t : ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact t.2
  obtain ⟨u, hu, hu'⟩ := mem_closure_iff_nhds.1 hcl _ hpre
  refine ⟨f u, hu, BiSusp.notMem_poles_iff.2 ?_⟩
  simp only [f, BiSusp.ht_mk, projIcc_of_mem _ (Ioo_subset_Icc_self hu')]
  exact hu'

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **A regular point of `ℍ^b(𝔢(L))`** when it is non-empty. -/
theorem GammaLinkCircle.DevData.exists_mem_hypPart_notMem_poles (Δ : C.DevData) {b : Bool}
    (hb : (Δ.hypPart b).Nonempty) : ∃ σ ∈ Δ.hypPart b, σ ∉ BiSusp.poles L := by
  obtain ⟨a, ha⟩ := hb
  exact BiSusp.exists_notMem_poles_of_mem_nhds ((Δ.isOpen_hypPart_all b).mem_nhds ha)

variable {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

variable {A : SingularKStructure (-1) M}

/-- **A time-like curve from a singular point to `x`, regular at `1/2`** (`κ = −1`, `x` singular in
a particle structure). In a vertex reading `φ` at `x`: a line point `x' = φ⁻¹(singLine c)` on the
past side, read at the vertex by `φ' = centrePH c ∘ φ`; a regular `y` in `φ'⁻¹(e(ℍ⁺))` close to
`x'` lies in `φ⁻¹(e(ℍ⁻))`; the radial curves `x' → y` (in `φ'`) and `y → x` (in `φ`) concatenate
at the regular point `y`. -/
theorem exists_isCurve_klt_sing_reg (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ γ : ℝ → M, A.IsCurve (KLt (-1)) γ ∧ γ 0 ∈ A.sing ∧ γ 1 = x ∧ γ (1 / 2) ∉ A.sing := by
  obtain ⟨L, _, C, Δ, ⟨φ, hxφ, hφO, hφ⟩, hQ⟩ := hA x hx
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε, hε, hεφ⟩ := Susp.exists_ball_subset_of_isOpen φ.open_target hφO (φ.map_source hxφ)
  -- the line point `z` on the past side, inside the ball
  obtain ⟨s₀, -, a, ha, hline⟩ := Δ.exists_apex_sign hQ false
  set ζ : ℝ := (ε : ℝ) / 2 with hζdef
  have hε' : (0 : ℝ) < ε := hε
  have hζ : 0 < ζ := by rw [hζdef]; positivity
  set z := singLine L (s₀ * ζ) with hzdef
  have hz : z = Susp.mk (a, ζ.toNNReal) := hline ζ hζ
  have hzr : z.r < ε := by
    rw [hz, Susp.r_mk]
    show ζ.toNNReal < ε
    rw [Real.toNNReal_lt_iff_lt_coe hζ.le, hζdef]
    linarith
  have hzc : z ∈ suspCone (Δ.hypPart false) := by
    rw [hz]; exact (GammaLinkCircle.DevData.mem_suspCone_mk_iff (Real.toNNReal_pos.2 hζ)).2 ha
  have hzt : z ∈ φ.target := hεφ hzr
  set x' := φ.symm z with hx'def
  have hx'src : x' ∈ φ.source := φ.map_target hzt
  have hφx' : φ x' = z := φ.right_inv hzt
  have hzs : z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self _
  have hx'sing : x' ∈ A.sing := (hφ.1 x' hx'src).1 (hφx' ▸ hzs)
  -- the vertex reading at `x'`
  obtain ⟨hzψ, hψO, hψ⟩ := Δ.centrePH_spec (-1) (s₀ * ζ)
  set φ' := φ.trans (Δ.centrePH (-1) (s₀ * ζ)) with hφ'def
  have hx'φ' : x' ∈ φ'.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx'src, by rw [mem_preimage, hφx']; exact hzψ⟩
  have hφ'x' : φ' x' ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hφx']; exact hψO
  have hφ' : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ' := hφ.trans hψ
  -- `V`: the points read in `e(ℍ⁻) ∩ {r < ε}` by `φ`, a neighbourhood of `x'`
  set V := φ.source ∩ φ ⁻¹' (suspCone (Δ.hypPart false) ∩ Susp.ball ε) with hVdef
  have hV : IsOpen V := φ.isOpen_inter_preimage
    ((isOpen_suspCone (Δ.isOpen_hypPart_all false)).inter (Susp.isOpen_ball ε))
  have hx'V : x' ∈ V := ⟨hx'src, by rw [mem_preimage, hφx']; exact ⟨hzc, hzr⟩⟩
  set V' := φ'.target ∩ φ'.symm ⁻¹' V with hV'def
  have hV' : IsOpen V' := φ'.isOpen_inter_preimage_symm hV
  have hφ'x'V' : φ' x' ∈ V' :=
    ⟨φ'.map_source hx'φ', by rw [mem_preimage, φ'.left_inv hx'φ']; exact hx'V⟩
  obtain ⟨δ, hδ, hδV'⟩ := Susp.exists_ball_subset_of_isOpen hV' hφ'x' hφ'x'V'
  -- the regular point `u` of `e(ℍ⁺)` near the vertex of `φ'`, and `y = φ'⁻¹ u`
  obtain ⟨-, -, a', ha', -⟩ := Δ.exists_apex_sign hQ true
  obtain ⟨σ, hσ, hσp⟩ := Δ.exists_mem_hypPart_notMem_poles ⟨a', ha'⟩
  have hδ2 : 0 < δ / 2 := by positivity
  set u := Susp.mk (σ, δ / 2) with hudef
  have hu : u ∈ suspCone (Δ.hypPart true) := (GammaLinkCircle.DevData.mem_suspCone_mk_iff hδ2).2 hσ
  have hur : u.r < δ := by rw [hudef, Susp.r_mk]; exact half_lt_self hδ
  have huV' : u ∈ V' := hδV' hur
  have hureg : u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rintro (h | ⟨q, ⟨hq, -⟩, he⟩)
    · exact hδ2.ne' h
    · have := Susp.eq_of_mk_eq_of_pos he.symm hδ2
      rw [← this] at hq
      exact hσp hq
  set y := φ'.symm u with hydef
  have hyφ' : y ∈ φ'.source := φ'.map_target huV'.1
  have hφ'y : φ' y = u := φ'.right_inv huV'.1
  have hyV : y ∈ V := huV'.2
  have hyreg : y ∉ A.sing := fun h => hureg (hφ'y ▸ (hφ'.1 y hyφ').2 h)
  -- leg 1, `x' → y`, radially in `φ'`
  obtain ⟨ρ₁, hρ₁, h₁0, h₁1, h₁r⟩ := Δ.suspCone_subset_radial hφ'x' true hu
  simp only [if_true] at h₁0 h₁1
  have hT₁ : ∀ s ∈ Icc (0 : ℝ) 1, ρ₁ s ∈ φ'.target := fun s hs =>
    (hδV' (lt_of_le_of_lt (h₁r s hs) hur)).1
  have hγ₁ := A.isCurve_of_model hφ' (isKInvariant_klt _) hρ₁ hT₁
  -- leg 2, `y → x`, radially in `φ`
  obtain ⟨ρ₂, hρ₂, h₂1, h₂0, h₂r⟩ := Δ.suspCone_subset_radial hφO false hyV.2.1
  simp only [Bool.false_eq_true, if_false] at h₂0 h₂1
  have hT₂ : ∀ s ∈ Icc (0 : ℝ) 1, ρ₂ s ∈ φ.target := fun s hs =>
    hεφ (lt_of_le_of_lt (h₂r s hs) hyV.2.2)
  have hγ₂ := A.isCurve_of_model hφ (isKInvariant_klt _) hρ₂ hT₂
  have hj1 : (φ'.symm ∘ ρ₁) 1 = y := by rw [Function.comp_apply, h₁1]
  have hj : (φ'.symm ∘ ρ₁) 1 = (φ.symm ∘ ρ₂) 0 := by
    rw [hj1]; simp only [Function.comp_apply, h₂0, φ.left_inv hyV.1]
  refine ⟨concatPath (φ'.symm ∘ ρ₁) (φ.symm ∘ ρ₂),
    hγ₁.concat (isKInvariant_klt _) (isLocTrans_klt_neg (by norm_num)) hγ₂ hj
      (by rw [hj1]; exact fun h => hyreg h.1), ?_, ?_, ?_⟩
  · rw [concatPath_zero]; simp only [Function.comp_apply, h₁0, φ'.left_inv hx'φ']
    exact hx'sing
  · rw [concatPath_one]; simp only [Function.comp_apply, h₂1, φ.left_inv hxφ]
  · rw [concatPath_half, hj1]; exact hyreg


/-- **The future form**: a time-like curve from `x` to a singular point, regular at `1/2` (the
same construction on the future side: `x'` a line point above `x`, `y` in `φ⁻¹(e(ℍ⁺))` and in
`φ'⁻¹(e(ℍ⁻))`). -/
theorem exists_isCurve_klt_reg_sing (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ γ : ℝ → M, A.IsCurve (KLt (-1)) γ ∧ γ 0 = x ∧ γ 1 ∈ A.sing ∧ γ (1 / 2) ∉ A.sing := by
  obtain ⟨L, _, C, Δ, ⟨φ, hxφ, hφO, hφ⟩, hQ⟩ := hA x hx
  haveI : Nonempty L := C.nonempty
  obtain ⟨ε, hε, hεφ⟩ := Susp.exists_ball_subset_of_isOpen φ.open_target hφO (φ.map_source hxφ)
  obtain ⟨s₀, -, a, ha, hline⟩ := Δ.exists_apex_sign hQ true
  set ζ : ℝ := (ε : ℝ) / 2 with hζdef
  have hε' : (0 : ℝ) < ε := hε
  have hζ : 0 < ζ := by rw [hζdef]; positivity
  set z := singLine L (s₀ * ζ) with hzdef
  have hz : z = Susp.mk (a, ζ.toNNReal) := hline ζ hζ
  have hzr : z.r < ε := by
    rw [hz, Susp.r_mk]
    show ζ.toNNReal < ε
    rw [Real.toNNReal_lt_iff_lt_coe hζ.le, hζdef]
    linarith
  have hzc : z ∈ suspCone (Δ.hypPart true) := by
    rw [hz]; exact (GammaLinkCircle.DevData.mem_suspCone_mk_iff (Real.toNNReal_pos.2 hζ)).2 ha
  have hzt : z ∈ φ.target := hεφ hzr
  set x' := φ.symm z with hx'def
  have hx'src : x' ∈ φ.source := φ.map_target hzt
  have hφx' : φ x' = z := φ.right_inv hzt
  have hzs : z ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self _
  have hx'sing : x' ∈ A.sing := (hφ.1 x' hx'src).1 (hφx' ▸ hzs)
  obtain ⟨hzψ, hψO, hψ⟩ := Δ.centrePH_spec (-1) (s₀ * ζ)
  set φ' := φ.trans (Δ.centrePH (-1) (s₀ * ζ)) with hφ'def
  have hx'φ' : x' ∈ φ'.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx'src, by rw [mem_preimage, hφx']; exact hzψ⟩
  have hφ'x' : φ' x' ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, hφx']; exact hψO
  have hφ' : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ' := hφ.trans hψ
  set V := φ.source ∩ φ ⁻¹' (suspCone (Δ.hypPart true) ∩ Susp.ball ε) with hVdef
  have hV : IsOpen V := φ.isOpen_inter_preimage
    ((isOpen_suspCone (Δ.isOpen_hypPart_all true)).inter (Susp.isOpen_ball ε))
  have hx'V : x' ∈ V := ⟨hx'src, by rw [mem_preimage, hφx']; exact ⟨hzc, hzr⟩⟩
  set V' := φ'.target ∩ φ'.symm ⁻¹' V with hV'def
  have hV' : IsOpen V' := φ'.isOpen_inter_preimage_symm hV
  have hφ'x'V' : φ' x' ∈ V' :=
    ⟨φ'.map_source hx'φ', by rw [mem_preimage, φ'.left_inv hx'φ']; exact hx'V⟩
  obtain ⟨δ, hδ, hδV'⟩ := Susp.exists_ball_subset_of_isOpen hV' hφ'x' hφ'x'V'
  obtain ⟨-, -, a', ha', -⟩ := Δ.exists_apex_sign hQ false
  obtain ⟨σ, hσ, hσp⟩ := Δ.exists_mem_hypPart_notMem_poles ⟨a', ha'⟩
  have hδ2 : 0 < δ / 2 := by positivity
  set u := Susp.mk (σ, δ / 2) with hudef
  have hu : u ∈ suspCone (Δ.hypPart false) :=
    (GammaLinkCircle.DevData.mem_suspCone_mk_iff hδ2).2 hσ
  have hur : u.r < δ := by rw [hudef, Susp.r_mk]; exact half_lt_self hδ
  have huV' : u ∈ V' := hδV' hur
  have hureg : u ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing := by
    rintro (h | ⟨q, ⟨hq, -⟩, he⟩)
    · exact hδ2.ne' h
    · have := Susp.eq_of_mk_eq_of_pos he.symm hδ2
      rw [← this] at hq
      exact hσp hq
  set y := φ'.symm u with hydef
  have hyφ' : y ∈ φ'.source := φ'.map_target huV'.1
  have hφ'y : φ' y = u := φ'.right_inv huV'.1
  have hyV : y ∈ V := huV'.2
  have hyreg : y ∉ A.sing := fun h => hureg (hφ'y ▸ (hφ'.1 y hyφ').2 h)
  -- leg 1, `x → y`, radially in `φ`
  obtain ⟨ρ₁, hρ₁, h₁0, h₁1, h₁r⟩ := Δ.suspCone_subset_radial hφO true hyV.2.1
  simp only [if_true] at h₁0 h₁1
  have hT₁ : ∀ s ∈ Icc (0 : ℝ) 1, ρ₁ s ∈ φ.target := fun s hs =>
    hεφ (lt_of_le_of_lt (h₁r s hs) hyV.2.2)
  have hγ₁ := A.isCurve_of_model hφ (isKInvariant_klt _) hρ₁ hT₁
  -- leg 2, `y → x'`, radially in `φ'`
  obtain ⟨ρ₂, hρ₂, h₂1, h₂0, h₂r⟩ := Δ.suspCone_subset_radial hφ'x' false hu
  simp only [Bool.false_eq_true, if_false] at h₂0 h₂1
  have hT₂ : ∀ s ∈ Icc (0 : ℝ) 1, ρ₂ s ∈ φ'.target := fun s hs =>
    (hδV' (lt_of_le_of_lt (h₂r s hs) hur)).1
  have hγ₂ := A.isCurve_of_model hφ' (isKInvariant_klt _) hρ₂ hT₂
  have hj1 : (φ.symm ∘ ρ₁) 1 = y := by rw [Function.comp_apply, h₁1, φ.left_inv hyV.1]
  have hj : (φ.symm ∘ ρ₁) 1 = (φ'.symm ∘ ρ₂) 0 := by
    rw [hj1, Function.comp_apply, h₂0]
  refine ⟨concatPath (φ.symm ∘ ρ₁) (φ'.symm ∘ ρ₂),
    hγ₁.concat (isKInvariant_klt _) (isLocTrans_klt_neg (by norm_num)) hγ₂ hj
      (by rw [hj1]; exact fun h => hyreg h.1), ?_, ?_, ?_⟩
  · rw [concatPath_zero]; simp only [Function.comp_apply, h₁0, φ.left_inv hxφ]
  · rw [concatPath_one]; simp only [Function.comp_apply, h₂1, φ'.left_inv hx'φ']
    exact hx'sing
  · rw [concatPath_half, hj1]; exact hyreg

end SingularChartStructure

end Particle


/-! ## 4. `bbsrem:ghnongh` -/

section Remark

variable {M : Type*} [TopologicalSpace M]

namespace SingularChartStructure

/-- **The core lemma** (`κ = −1`, a particle structure, `[T2Space M]`): for every singular point
`x` there is an inextensible causal curve of the regular part `M* = M ∖ 𝓛` (over `]0, 1[`, for
the § 6 Causality) all of whose points lie in the chronological past `I⁻(x)`. Both of its ends
converge to singular points. -/
theorem exists_inextensible_lt_of_mem_sing [T2Space M] {A : SingularKStructure (-1) M}
    (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ c : ℝ → M, (A.adsParticleCausality hA).Inextensible A.regOpens (Ioo 0 1) c ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (A.adsParticleCausality hA).lt ⊤ (c t) x := by
  obtain ⟨γ, hγ, h0, h1, hhalf⟩ := exists_isCurve_klt_sing_reg hA hx
  obtain ⟨a, b, ha, hab, hb, hat, hbt, hreg⟩ :=
    hγ.exists_regular_piece h0 (h1 ▸ hx) ⟨by norm_num, by norm_num⟩ hhalf
  set c : ℝ → M := fun t => γ (a + (b - a) * t) with hcdef
  have hc : A.IsCurve (KLt (-1)) c := hγ.comp_affine ha hab hb
  refine ⟨c, (hc.mono fun _ _ => KLt.kle).inextensible_regOpens
    (A.adsParticleCausality_toPrecausality hA) (by simpa [c] using hat) (by simpa [c] using hbt)
    fun t ht => hreg _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun t ht => ?_⟩
  have hu0 : 0 ≤ a + (b - a) * t := by nlinarith [ht.1]
  have hu1 : a + (b - a) * t < 1 := by nlinarith [ht.2]
  exact TransGen.single ⟨fun s => γ ((a + (b - a) * t) + (1 - (a + (b - a) * t)) * s),
    hγ.comp_affine hu0 hu1 le_rfl, fun _ _ => trivial, by simp [c], by simp [h1]⟩

/-- **The core lemma, future form**: an inextensible causal curve of `M*` all of whose points lie
in the chronological future `I⁺(x)`. -/
theorem exists_inextensible_gt_of_mem_sing [T2Space M] {A : SingularKStructure (-1) M}
    (hA : A.IsParticleStructure) {x : M} (hx : x ∈ A.sing) :
    ∃ c : ℝ → M, (A.adsParticleCausality hA).Inextensible A.regOpens (Ioo 0 1) c ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, (A.adsParticleCausality hA).lt ⊤ x (c t) := by
  obtain ⟨γ, hγ, h0, h1, hhalf⟩ := exists_isCurve_klt_reg_sing hA hx
  obtain ⟨a, b, ha, hab, hb, hat, hbt, hreg⟩ :=
    hγ.exists_regular_piece (h0 ▸ hx) h1 ⟨by norm_num, by norm_num⟩ hhalf
  set c : ℝ → M := fun t => γ (a + (b - a) * t) with hcdef
  have hc : A.IsCurve (KLt (-1)) c := hγ.comp_affine ha hab hb
  refine ⟨c, (hc.mono fun _ _ => KLt.kle).inextensible_regOpens
    (A.adsParticleCausality_toPrecausality hA) (by simpa [c] using hat) (by simpa [c] using hbt)
    fun t ht => hreg _ ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, fun t ht => ?_⟩
  have hu0 : 0 < a + (b - a) * t := by nlinarith [ht.1]
  have hu1 : a + (b - a) * t ≤ 1 := by nlinarith [ht.2]
  exact TransGen.single ⟨fun s => γ (0 + ((a + (b - a) * t) - 0) * s),
    hγ.comp_affine le_rfl hu0 hu1, fun _ _ => trivial, by simp [h0], by simp [c]⟩

/-- **`bbsrem:ghnongh`** (l.2457–2461, `κ = −1`, a particle structure, `[T2Space M]`): if `M` has
a singular point, then for every `S` achronal for the § 6 Causality, `S ∩ M*` is not a Cauchy
surface of the regular part `M* = M ∖ 𝓛`. At a singular point `x`, the inextensible causal curves
of `M*` of `exists_inextensible_lt_of_mem_sing` (in `I⁻(x)`) and
`exists_inextensible_gt_of_mem_sing` (in `I⁺(x)`) cannot both meet `S`: two such points would be
chronologically related through `x`. -/
theorem bbsrem_ghnongh [T2Space M] {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure)
    {S : Set M} (hS : (A.adsParticleCausality hA).IsAchronal S) (hne : A.sing.Nonempty) :
    ¬ (A.adsParticleCausality hA).IsCauchySurfaceOn A.regOpens (S ∩ A.regOpens) := by
  intro hW
  obtain ⟨x, hx⟩ := hne
  obtain ⟨c, hc, hlt⟩ := exists_inextensible_lt_of_mem_sing hA hx
  obtain ⟨c', hc', hgt⟩ := exists_inextensible_gt_of_mem_sing hA hx
  obtain ⟨_, ⟨⟨t, ht, rfl⟩, hcS, -⟩, -⟩ := hW _ _ hc
  obtain ⟨_, ⟨⟨t', ht', rfl⟩, hc'S, -⟩, -⟩ := hW _ _ hc'
  exact hS _ hcS _ hc'S (TransGen.trans (hlt t ht) (hgt t' ht'))

/-- **`bbsrem:ghnongh` for the Cauchy surfaces of record** (DEC-269 (a)): if `M` has a singular
point and `S` is a Cauchy surface of `M` for a Causality `C`, then `S ∩ M*` is not a Cauchy surface
of `M*` for `C`. -/
theorem IsCauchySurfaceFor.not_isCauchySurfaceOn_regOpens [T2Space M]
    {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure) {C : Causal.Causality M}
    {S : Set M} (hS : A.IsCauchySurfaceFor C S) (hne : A.sing.Nonempty) :
    ¬ C.IsCauchySurfaceOn A.regOpens (S ∩ A.regOpens) := by
  obtain rfl : C = A.adsParticleCausality hA := causality_eq_of_toPrecausality_eq hS.1
  exact bbsrem_ghnongh hA hS.2.2.2.2.1 hne

/-- **The remark needs a singular point** (somewhere in `M`, every `κ`): with no singular point at all,
`M* = M` and a Cauchy surface of `M` is one of `M*`. -/
theorem IsCauchySurfaceFor.isCauchySurfaceOn_regOpens_of_sing_eq_empty {κ : ℝ}
    {A : SingularKStructure κ M} {C : Causal.Causality M} {S : Set M}
    (hS : A.IsCauchySurfaceFor C S) (h : A.sing = ∅) :
    C.IsCauchySurfaceOn A.regOpens (S ∩ A.regOpens) := by
  have hW : A.regOpens = ⊤ := by
    ext y
    simp [regOpens, h]
  rw [hW, TopologicalSpace.Opens.coe_top, inter_univ]
  exact hS.2.2.2.2.2

end SingularChartStructure

/-- **Instance of the core lemma**: the local model `e(𝔢(L))` (`κ = −1`) of the elliptic circle of
cone angle `π` (`exists_isMassiveParticleStructure`) is a particle structure with a singular point
`x`, and an inextensible causal curve of its regular part lies in `I⁻(x)`. -/
theorem exists_inextensible_lt_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure) (x : Susp (BiSusp L)),
      x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing ∧ ∃ c : ℝ → Susp (BiSusp L),
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).Inextensible
          (Δ.liftedSusp.kSuspStructure (-1)).regOpens (Ioo 0 1) c ∧
        ∀ t ∈ Ioo (0 : ℝ) 1,
          ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).lt ⊤ (c t) x := by
  obtain ⟨L, _, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  obtain ⟨hA, x, hx⟩ := h (-1)
  exact ⟨L, inferInstance, C, Δ, hA.isParticleStructure, x, hx,
    SingularChartStructure.exists_inextensible_lt_of_mem_sing hA.isParticleStructure hx⟩

/-- **Instance of the hypotheses of `bbsrem_ghnongh`** (`κ = −1`): the model `e(𝔢(L))` of the
elliptic circle of cone angle `π` is a Hausdorff particle structure with a singular point, and the
empty set is achronal; so the regular part has an inextensible causal curve (the remark with
`S = ∅`). -/
theorem exists_bbsrem_ghnongh_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (_ : T2Space (Susp (BiSusp L)))
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      (Δ.liftedSusp.kSuspStructure (-1)).sing.Nonempty ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).IsAchronal ∅ ∧
        ¬ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).IsCauchySurfaceOn
          (Δ.liftedSusp.kSuspStructure (-1)).regOpens
          (∅ ∩ (Δ.liftedSusp.kSuspStructure (-1)).regOpens) := by
  obtain ⟨L, _, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  haveI : T2Space (BiSusp L) := C.t2Space_susp
  obtain ⟨hA, hne⟩ := h (-1)
  have hS : ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality
      hA.isParticleStructure).IsAchronal ∅ := fun _ h => h.elim
  exact ⟨L, inferInstance, C, Δ, inferInstance, hA.isParticleStructure, hne, hS,
    SingularChartStructure.bbsrem_ghnongh hA.isParticleStructure hS hne⟩

/-- **Without a particle the remark fails** (`κ = 0`, the regular flat sheet of DEC-267 (b)): the
slice `t = 0` is a Cauchy surface of `sheetStructure` (`sheetStructure_isCauchySurfaceFor_slice`),
and its regular part is a Cauchy surface of the regular part. -/
theorem sheetStructure_isCauchySurfaceOn_regOpens_slice :
    sheetCausality.IsCauchySurfaceOn sheetStructure.regOpens
      ({p : 𝕄 | p.1 = 0} ∩ sheetStructure.regOpens) :=
  sheetStructure_isCauchySurfaceFor_slice.isCauchySurfaceOn_regOpens_of_sing_eq_empty rfl

end Remark

end GX
