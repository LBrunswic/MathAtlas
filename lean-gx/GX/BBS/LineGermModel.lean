import GX.BBS.VertexGermSuspension
import GX.BBS.LineProperTime
import GX.BBS.LineAtlas
import GX.BBS.RegConnected
import GX.BBS.Coincide
import GX.BBS.ParticleComponents
import GX.BBS.GerochSing
import GX.Lorentz.GermExtRegular

/-!
# BBS § 6.5, the line germ in the model (κ = −1): an isomorphism of `e(𝔢(L₁))` into `e(𝔢(L₂))` defined along a segment of the singular line ending at the vertex, whose values tend to the vertex, agrees near the segment with an isomorphism defined at the vertex and fixing it

Target `T-bbs-s6-line-germ-model` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label,
so nothing is marked; route `papers/bbs/NOTES-3+1.md` N37 § 3, corrected by N38 § 4; DEC-213
(widened: definitional choices), DEC-214, DEC-283 (the Thm 3.13 route of record, whose A3 at line
points this file serves in the model)). Imports strict `GX` modules only (DEC-33: lean-causal is
reached through `GX.Lorentz.GermExtRegular`). **0 `sorry`**, standard axioms only.

> κ = −1, L₁, L₂ time-like: an isomorphism Ψ₀ of κ-structures between open sets of e(𝔢(L₁)) and
> e(𝔢(L₂)) whose source contains the line points singLine L₁ s for s in a one-sided interval
> ending at 0, with Ψ₀ (singLine L₁ s) → the vertex of e(𝔢(L₂)) as s → 0, agrees near those line
> points with an isomorphism F whose source contains the vertex, F vertex = vertex. […] (a) the
> line lemma […]: the global rescaled suspension Φ = scaleHomeo ρ ≫ suspCongr f extending a vertex
> germ ψ satisfies Φ (singLine L s) = singLine L′ (c s) and lineTheta p′ (c s) = lineTheta p s for
> every s (not only near the vertex), with ρ = |c| at the poles (the target's title)

## Main declarations

* § 1, the line lemma, combinatorial: `GX.singLine_mul_of_pos`, `GX.singLine_mul_of_neg` (the line
  point `c s` as a point `[pole, |c| |s|]`); **`GX.map_scale_singLine`** — a map
  `[σ, r] ↦ [f σ, ρ(σ) r]` that sends `singLine L s` to `singLine L′ (c s)` for `s` near `0` does
  so for **every** `s`, and `ρ = |c|` at both poles.
* § 2, the proper time: `GX.lineTheta_eq_of_eq_at` (two lines of equal `Q` with equal proper time
  at one `s₀ ≠ 0` have equal proper time everywhere).
* § 3, (a) in the model: **`GX.GammaLinkCircle.DevData.vertex_germ_eq_scaledSusp_singLine`**
  (every κ, `L′` time-like): the rescaled suspension `Φ` of `vertex_germ_eq_scaledSusp` satisfies
  `Φ (singLine L s) = singLine L′ (c s)` and `θ_{p′}(c s) = θ_p(s)` for every `s`, with
  `c² Q(p′) = Q(p)` and `ρ(north) = ρ(south) = |c|`.
* § 4, the identity principle at any point of a particle structure:
  `GX.SingularChartStructure.IsParticleStructure.eventuallyEq_of_mem_closure` (two isomorphisms
  defined at `x` that agree near points accumulating at `x` agree near `x`).
* § 5, centrings at small proper time: `GX.GammaLinkCircle.DevData.centrePH_singLine_small`,
  `…exists_centrePH_eq_singLine_small`.
* § 6, **the line germ in the model**: **`GX.GammaLinkCircle.DevData.exists_lineGerm_model`**.
* § 7, instances: `GX.lineGerm_model_flip` (the flip germ, restricted off the vertex, meets every
  hypothesis of § 6), `GX.vertex_germ_scaledSusp_singLine_changeOfLift` (the change-of-lift germ
  of a time-like line: `ρ = 1` at the poles, `ρ ≠ 1` somewhere).

## Hypothesis checklist

| target | here |
|---|---|
| κ = −1 | ✓ (§ 6); § 1–3 every κ |
| L₁, L₂ time-like | ✓ `Q(p₂) < 0` carried; `Q(p₁) < 0` is not assumed, it follows (`c² Q(p₂) = Q(p₁)` at a centred vertex germ) |
| Ψ₀ an isomorphism between open sets | ✓ `IsIso` of the κ-structures of record, any `OpenPartialHomeomorph` |
| « source contains singLine L₁ s for s in a one-sided interval ending at 0 » | ✓ generalised: any preconnected `S ⊆ ℝ` with `0 ∈ closure S` (`0 ∈ S` allowed) |
| « Ψ₀ (singLine L₁ s) → the vertex as s → 0 » | ✓ along `𝓝[S] 0`, the vertex `singLine L₂ 0` |
| « agrees near those line points with F » | ⚠ read as `|s| < δ` (SCOPE (a)): `F =ᶠ[𝓝 (singLine L₁ s)] Ψ₀` for every `s ∈ S` with `|s| < δ`, some `δ > 0` |
| « F … source contains the vertex, F vertex = vertex » | ✓ |
| (a) `Φ (singLine L s) = singLine L′ (c s)`, `θ_{p′}(c s) = θ_p(s)` for every `s`, `ρ = |c|` at the poles | ✓ `vertex_germ_eq_scaledSusp_singLine`, every κ |

## SCOPE (disclosed)

* **(a) Agreement on the part of the segment near `0`.** `F`'s source is cut out by the two
  centrings, so the agreement is claimed for `|s| < δ`. Far along the segment `F` need not be
  defined; the germ at the vertex is what A3 needs.
* **(b) Route.** As N38 § 4: centre at a line point `a = singLine L₁ s_a` near `0` and its image,
  extend the centred vertex germ by the global rescaled suspension `Φ` (§ 3), put
  `F = centrePH₂⁻¹ ∘ Φ ∘ centrePH₁`; § 5 and (a) put the segment and the vertex in `F`'s source;
  § 4 along the preconnected segment gives `F = Ψ₀` near it; `F vertex = vertex` by uniqueness of
  limits in the Hausdorff `e(𝔢(L₂))`. No line shift is computed.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.Lorentz.GermExtRegular`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The line lemma, combinatorial -/

section LineLemma

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] [Nonempty L] [Nonempty L']

/-- The line point `c s`, `s > 0`, is `[pole, |c| s]`, the pole `north` if `c > 0`, `south` if not. -/
theorem singLine_mul_of_pos {c s : ℝ} (hc : c ≠ 0) (hs : 0 < s) :
    singLine L' (c * s) =
      Susp.mk (if 0 < c then BiSusp.north L' else BiSusp.south L', Real.toNNReal (|c| * s)) := by
  unfold singLine
  rcases lt_or_gt_of_ne hc with h | h
  · rw [if_pos (by nlinarith), if_neg (by linarith), abs_of_neg h, neg_mul]
  · rw [if_neg (by nlinarith), if_pos h, abs_of_pos h]

/-- The line point `c s`, `s < 0`, is `[pole, |c| (−s)]`, the pole `south` if `c > 0`, `north` if
not. -/
theorem singLine_mul_of_neg {c s : ℝ} (hc : c ≠ 0) (hs : s < 0) :
    singLine L' (c * s) =
      Susp.mk (if 0 < c then BiSusp.south L' else BiSusp.north L', Real.toNNReal (|c| * -s)) := by
  unfold singLine
  rcases lt_or_gt_of_ne hc with h | h
  · rw [if_neg (by nlinarith), if_neg (by linarith), abs_of_neg h, neg_mul_neg]
  · rw [if_pos (by nlinarith), if_pos h, abs_of_pos h, mul_neg]

/-- **The line lemma**: a map `[σ, r] ↦ [f σ, ρ(σ) r]` sending `singLine L s` to
`singLine L′ (c s)` for `s` near `0` does so for every `s`, and `ρ = |c|` at both poles. -/
theorem map_scale_singLine {f : BiSusp L → BiSusp L'} {ρ : BiSusp L → ℝ≥0} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), Susp.map f (Susp.scale ρ (singLine L s)) = singLine L' (c * s)) :
    (ρ (BiSusp.north L) : ℝ) = |c| ∧ (ρ (BiSusp.south L) : ℝ) = |c| ∧
      ∀ s, Susp.map f (Susp.scale ρ (singLine L s)) = singLine L' (c * s) := by
  obtain ⟨ε, hε, hεh⟩ := Metric.eventually_nhds_iff.1 h
  have hca : 0 < |c| := abs_pos.2 hc
  have hpos : ∀ s, 0 < s → singLine L s = Susp.mk (BiSusp.north L, Real.toNNReal s) := fun s hs => by
    unfold singLine; rw [if_neg (by linarith)]
  have hneg : ∀ s, s < 0 → singLine L s = Susp.mk (BiSusp.south L, Real.toNNReal (-s)) :=
    fun s hs => by unfold singLine; rw [if_pos hs.le]
  -- north
  set s₁ : ℝ := ε / 2
  have hs₁ : 0 < s₁ := half_pos hε
  have hd₁ : dist s₁ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs₁]; exact half_lt_self hε
  have e₁ := hεh hd₁
  rw [hpos s₁ hs₁, singLine_mul_of_pos hc hs₁, Susp.scale_mk, Susp.map_mk] at e₁
  have p₁ := Susp.eq_of_mk_eq_of_pos e₁.symm (by
    show (0 : ℝ≥0) < Real.toNNReal (|c| * s₁)
    exact Real.toNNReal_pos.2 (mul_pos hca hs₁))
  obtain ⟨hfN, hρN⟩ := Prod.ext_iff.1 p₁
  simp only at hfN hρN
  have hρN' : (ρ (BiSusp.north L) : ℝ) = |c| := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hρN
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hs₁.le,
      Real.coe_toNNReal _ (mul_pos hca hs₁).le] at this
    exact (mul_right_cancel₀ hs₁.ne' this).symm
  -- south
  set s₂ : ℝ := -(ε / 2)
  have hs₂ : s₂ < 0 := neg_neg_of_pos (half_pos hε)
  have hd₂ : dist s₂ 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hs₂]; simp only [s₂, neg_neg]; exact half_lt_self hε
  have e₂ := hεh hd₂
  rw [hneg s₂ hs₂, singLine_mul_of_neg hc hs₂, Susp.scale_mk, Susp.map_mk] at e₂
  have hs₂' : 0 < -s₂ := by linarith
  have p₂ := Susp.eq_of_mk_eq_of_pos e₂.symm (by
    show (0 : ℝ≥0) < Real.toNNReal (|c| * -s₂)
    exact Real.toNNReal_pos.2 (mul_pos hca hs₂'))
  obtain ⟨hfS, hρS⟩ := Prod.ext_iff.1 p₂
  simp only at hfS hρS
  have hρS' : (ρ (BiSusp.south L) : ℝ) = |c| := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hρS
    simp only [NNReal.coe_mul, Real.coe_toNNReal _ hs₂'.le,
      Real.coe_toNNReal _ (mul_pos hca hs₂').le] at this
    exact (mul_right_cancel₀ hs₂'.ne' this).symm
  refine ⟨hρN', hρS', fun s => ?_⟩
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · rw [hneg s hs, singLine_mul_of_neg hc hs, Susp.scale_mk, Susp.map_mk]
    simp only
    rw [← hfS]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _
      (mul_pos hca (by linarith)).le, hρS']
  · rw [mul_zero]
    unfold singLine
    simp only [le_refl, if_true, neg_zero, Real.toNNReal_zero, Susp.scale_mk, Susp.map_mk,
      mul_zero]
    exact Susp.mk_zero_eq _ _
  · rw [hpos s hs, singLine_mul_of_pos hc hs, Susp.scale_mk, Susp.map_mk]
    simp only
    rw [← hfN]
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs.le, Real.coe_toNNReal _
      (mul_pos hca hs).le, hρN']

end LineLemma

/-! ## 2. Proper time -/

/-- **Two lines with the same `Q` and the same proper time at one `s₀ ≠ 0` have the same proper
time everywhere** (`Q < 0`): the time signs agree. -/
theorem lineTheta_eq_of_eq_at {P P' : 𝕄} (hP : Causal.Flat.minkQ P < 0)
    (hQ : Causal.Flat.minkQ P' = Causal.Flat.minkQ P) {s₀ : ℝ} (hs₀ : s₀ ≠ 0)
    (h : lineTheta P' s₀ = lineTheta P s₀) : lineTheta P' = lineTheta P := by
  unfold lineTheta at h ⊢
  rw [hQ] at h ⊢
  have hr : 0 < √(-Causal.Flat.minkQ P) := Real.sqrt_pos.2 (by linarith)
  have hA : 2 * Real.arctan (s₀ * √(-Causal.Flat.minkQ P) / 2) ≠ 0 := by
    intro h0
    have : Real.arctan (s₀ * √(-Causal.Flat.minkQ P) / 2) = Real.arctan 0 := by
      rw [Real.arctan_zero]; linarith
    have := Real.arctan_injective this
    have : s₀ * √(-Causal.Flat.minkQ P) = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · exact hs₀ h1
    · exact hr.ne' h1
  have ht := mul_right_cancel₀ hA h
  funext s
  rw [ht]

/-! ## 3. (a) The global rescaled suspension keeps the whole line -/

section Global

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **(a), the line lemma in the model** (every κ, `L′` time-like): the rescaled suspension
`Φ = scaleHomeo ρ ≫ suspCongr f` of `vertex_germ_eq_scaledSusp` extending a vertex germ `ψ` sends
`singLine L s` to `singLine L′ (c s)` with `θ_{p′}(c s) = θ_p(s)` for **every** `s`;
`c² Q(p′) = Q(p)` and `ρ = |c|` at both poles (so `ρ = 1` there iff `Q(p′) = Q(p)`). -/
theorem GammaLinkCircle.DevData.vertex_germ_eq_scaledSusp_singLine (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hQ' : Causal.Flat.minkQ (C'.pt : 𝕄) < 0) :
    haveI := C.nonempty; haveI := C'.nonempty
    ∃ (f : BiSusp L ≃ₜ BiSusp L') (ρ : BiSusp L → ℝ≥0) (hρ : Continuous ρ) (a b : ℝ≥0)
      (ha : 0 < a) (hlo : ∀ x, a ≤ ρ x) (hhi : ∀ x, ρ x ≤ b),
      Δ.liftedSusp.IsScaledLiftedIso Δ'.liftedSusp f ρ ∧
      (∀ᶠ z in 𝓝 x₀, ψ z = (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) z) ∧
      ∃ c : ℝ, c ≠ 0 ∧ c ^ 2 * Causal.Flat.minkQ (C'.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) ∧
        (ρ (BiSusp.north L) : ℝ) = |c| ∧ (ρ (BiSusp.south L) : ℝ) = |c| ∧
        ∀ s, (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) (singLine L s) =
            singLine L' (c * s) ∧
          lineTheta (C'.pt : 𝕄) (c * s) = lineTheta (C.pt : 𝕄) s := by
  haveI := C.nonempty; haveI := C'.nonempty
  obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev⟩ :=
    Δ.vertex_germ_eq_scaledSusp κ Δ' hx₀ hO hO' hψ
  obtain ⟨c, hc0, hcQ, N, hN, -, hNline⟩ := Δ.vertex_germ_singLine κ Δ' hx₀ hO hO' hψ hQ'
  have h0O : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    unfold singLine
    rw [if_pos le_rfl]
    exact Susp.mk_mem_O.2 (by simp)
  have hx₀0 : x₀ = singLine L 0 := Susp.eq_of_mem_O hO h0O
  have hsl : Tendsto (singLine L) (𝓝 0) (𝓝 x₀) := hx₀0 ▸ (continuous_singLine L).tendsto 0
  have hevs : ∀ᶠ s in 𝓝 (0 : ℝ), singLine L s ∈ N ∧
      ψ (singLine L s) = (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) (singLine L s) :=
    hsl.eventually ((eventually_mem_set.2 hN).and hev)
  have hline : ∀ᶠ s in 𝓝 (0 : ℝ),
      Susp.map f (Susp.scale ρ (singLine L s)) = singLine L' (c * s) :=
    hevs.mono fun s hs => hs.2.symm.trans (hNline s hs.1).1
  obtain ⟨hρN, hρS, hall⟩ := map_scale_singLine hc0 hline
  have hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := by
    rw [← hcQ]; exact mul_neg_of_pos_of_neg (by positivity) hQ'
  obtain ⟨s₀, hs₀, hs₀0⟩ :=
    ((hevs.filter_mono (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
  have hθ₀ := (hNline s₀ hs₀.1).2
  rw [← lineTheta_smul hQ' hc0] at hθ₀
  have hQc : Causal.Flat.minkQ (c • (C'.pt : 𝕄)) = Causal.Flat.minkQ (C.pt : 𝕄) := by
    rw [Causal.Flat.minkQ_smul, hcQ]
  have hθ := lineTheta_eq_of_eq_at hQ hQc hs₀0 hθ₀
  refine ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev, c, hc0, hcQ, hρN, hρS,
    fun s => ⟨hall s, ?_⟩⟩
  rw [← lineTheta_smul hQ' hc0, hθ]

end Global

/-! ## 4. The identity principle at any point of a particle structure -/

namespace SingularChartStructure

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [T2Space N]
  {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}

/-- **Two isomorphisms defined at `x` that agree near points accumulating at `x` agree near `x`**
(`A` a particle structure, `N` Hausdorff): identity principle on a neighbourhood of `x` with
preconnected regular part, then density of the regular part. -/
theorem IsParticleStructure.eventuallyEq_of_mem_closure (hA : A.IsParticleStructure)
    {Φ₁ Φ₂ : OpenPartialHomeomorph M N} (h₁ : A.IsIso B Φ₁) (h₂ : A.IsIso B Φ₂) {x : M}
    (hx₁ : x ∈ Φ₁.source) (hx₂ : x ∈ Φ₂.source)
    (hcl : x ∈ closure {z | Φ₁ =ᶠ[𝓝 z] Φ₂}) : Φ₁ =ᶠ[𝓝 x] Φ₂ := by
  haveI := hA.locallyConnectedSpace
  have hΩo : IsOpen (Φ₁.source ∩ Φ₂.source) := Φ₁.open_source.inter Φ₂.open_source
  obtain ⟨O, hOΩ, hOo, hxO, hOc⟩ : ∃ O ⊆ Φ₁.source ∩ Φ₂.source, IsOpen O ∧ x ∈ O ∧
      IsPreconnected (O \ A.sing) := by
    by_cases hxs : x ∈ A.sing
    · obtain ⟨V, hV, hVo, hxV, hVc⟩ :=
        hA.exists_isConnected_reg_nhds hxs (hΩo.mem_nhds ⟨hx₁, hx₂⟩)
      exact ⟨V, hV, hVo, hxV, hVc.isPreconnected⟩
    · refine ⟨connectedComponentIn ((Φ₁.source ∩ Φ₂.source) ∩ A.singᶜ) x,
        (connectedComponentIn_subset _ _).trans inter_subset_left,
        (hΩo.inter A.isOpen_compl_sing).connectedComponentIn,
        mem_connectedComponentIn ⟨⟨hx₁, hx₂⟩, hxs⟩, ?_⟩
      have hd : connectedComponentIn ((Φ₁.source ∩ Φ₂.source) ∩ A.singᶜ) x \ A.sing =
          connectedComponentIn ((Φ₁.source ∩ Φ₂.source) ∩ A.singᶜ) x :=
        sdiff_eq_left.2 (Set.disjoint_left.2 fun y hy hs =>
          (connectedComponentIn_subset _ _ hy).2 hs)
      rw [hd]
      exact isPreconnected_connectedComponentIn
  have hu : IsOpen {z | Φ₁ =ᶠ[𝓝 z] Φ₂} := isOpen_setOf_eventually_nhds
  obtain ⟨y, hyO, hyu⟩ := mem_closure_iff.1 hcl O hOo hxO
  obtain ⟨x₀, ⟨hx₀O, hx₀u⟩, hx₀s⟩ := hA.exists_notMem_sing (hOo.inter hu) ⟨hyO, hyu⟩
  have hEq : EqOn Φ₁ Φ₂ (O \ A.sing) :=
    h₁.eqOn_of_isPreconnected h₂ hOc (fun z hz => hOΩ hz.1) (fun z hz => hz.2) ⟨hx₀O, hx₀s⟩ hx₀u
  have hall : EqOn Φ₁ Φ₂ O := by
    refine hEq.of_subset_closure (Φ₁.continuousOn.mono fun z hz => (hOΩ hz).1)
      (Φ₂.continuousOn.mono fun z hz => (hOΩ hz).2) sdiff_subset ?_
    rw [sdiff_eq]
    exact hA.dense_compl_sing.open_subset_closure_inter hOo
  filter_upwards [hOo.mem_nhds hxO] with z hz using hall hz

end SingularChartStructure

/-! ## 5. Centrings at small proper time -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **Forward**: for `|θ(c)|, |θ(s)| < π/4`, the line point `s` is in the source of
`centrePH (−1) c` and goes to the line point of proper time `θ(s) − θ(c)`. -/
theorem centrePH_singLine_small (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {c s : ℝ}
    (hc : |lineTheta (C.pt : 𝕄) c| < Real.pi / 4) (hs : |lineTheta (C.pt : 𝕄) s| < Real.pi / 4) :
    haveI := C.nonempty
    singLine L s ∈ (Δ.centrePH (-1) c).source ∧ ∃ u, Δ.centrePH (-1) c (singLine L s) = singLine L u ∧
      lineTheta (C.pt : 𝕄) u = lineTheta (C.pt : 𝕄) s - lineTheta (C.pt : 𝕄) c := by
  haveI := C.nonempty
  have hpi := Real.pi_pos
  have h1 := abs_lt.1 hc
  have h2 := abs_lt.1 hs
  have hcos : (Real.cos (lineTheta (C.pt : 𝕄) c) - 1) / 2 ≤ 0 := by
    linarith [Real.cos_le_one (lineTheta (C.pt : 𝕄) c)]
  have hsrc : singLine L s ∈ (Δ.centrePH (-1) c).source := by
    rw [Δ.singLine_mem_centrePH_source_iff hQ]
    constructor
    · exact hcos.trans_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    · exact hcos.trans_lt (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
  refine ⟨hsrc, Δ.centrePH_singLine_of_lt hQ hsrc ?_⟩
  rw [abs_lt]; constructor <;> linarith

/-- **Backward**: for `|θ(c)|, |θ(u)| < π/4`, the line point `u` is the image under
`centrePH (−1) c` of a line point `w` of its source, `θ(w) = θ(u) + θ(c)`. -/
theorem exists_centrePH_eq_singLine_small (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {c u : ℝ}
    (hc : |lineTheta (C.pt : 𝕄) c| < Real.pi / 4) (hu : |lineTheta (C.pt : 𝕄) u| < Real.pi / 4) :
    haveI := C.nonempty
    ∃ w, singLine L w ∈ (Δ.centrePH (-1) c).source ∧
      Δ.centrePH (-1) c (singLine L w) = singLine L u ∧
      lineTheta (C.pt : 𝕄) w = lineTheta (C.pt : 𝕄) u + lineTheta (C.pt : 𝕄) c := by
  haveI := C.nonempty
  have hpi := Real.pi_pos
  have h1 := abs_lt.1 hc
  have h2 := abs_lt.1 hu
  set t := lineTheta (C.pt : 𝕄) u + lineTheta (C.pt : 𝕄) c
  set w := lineThetaInv (C.pt : 𝕄) t
  have hw : lineTheta (C.pt : 𝕄) w = t :=
    lineTheta_lineThetaInv hQ ⟨by simp only [t]; linarith, by simp only [t]; linarith⟩
  have hcos : (Real.cos (lineTheta (C.pt : 𝕄) c) - 1) / 2 ≤ 0 := by
    linarith [Real.cos_le_one (lineTheta (C.pt : 𝕄) c)]
  have hsrc : singLine L w ∈ (Δ.centrePH (-1) c).source := by
    rw [Δ.singLine_mem_centrePH_source_iff hQ, hw]
    constructor
    · exact hcos.trans_lt (Real.cos_pos_of_mem_Ioo ⟨by simp only [t]; linarith,
        by simp only [t]; linarith⟩)
    · exact hcos.trans_lt (Real.cos_pos_of_mem_Ioo ⟨by simp only [t]; linarith,
        by simp only [t]; linarith⟩)
  obtain ⟨s', hs', hθ⟩ := Δ.centrePH_singLine_of_lt hQ hsrc (by
    rw [hw, abs_lt]; constructor <;> simp only [t] <;> linarith)
  have : s' = u := lineTheta_injective hQ (by rw [hθ, hw]; simp only [t]; ring)
  exact ⟨w, hsrc, this ▸ hs', hw⟩

end GammaLinkCircle.DevData

/-! ## 6. The line germ in the model -/

section Model

variable {L₁ L₂ : Type} [TopologicalSpace L₁] [TopologicalSpace L₂] {C₁ : GammaLinkCircle L₁}
  {C₂ : GammaLinkCircle L₂}

/-- **The line germ in the model** (κ = −1, `L₂` time-like; `L₁` time-like follows): an
isomorphism `Ψ₀` of the κ-structures of `e(𝔢(L₁))`, `e(𝔢(L₂))` whose source contains the line
points `singLine L₁ s`, `s ∈ S` (`S` preconnected, `0 ∈ closure S`, e.g. a one-sided interval
ending at `0`), with `Ψ₀ (singLine L₁ s) → vertex` as `s → 0` in `S`, agrees near the line points
`s ∈ S`, `|s| < δ`, with an isomorphism `F` whose source contains the vertex and which fixes it. -/
theorem GammaLinkCircle.DevData.exists_lineGerm_model (Δ₁ : C₁.DevData) (Δ₂ : C₂.DevData)
    (hQ₂ : Causal.Flat.minkQ (C₂.pt : 𝕄) < 0)
    {Ψ₀ : OpenPartialHomeomorph (Susp (BiSusp L₁)) (Susp (BiSusp L₂))}
    (hΨ₀ : (Δ₁.liftedSusp.kSuspStructure (-1)).IsIso (Δ₂.liftedSusp.kSuspStructure (-1)) Ψ₀)
    {S : Set ℝ} (hSc : IsPreconnected S) (hS0 : (0 : ℝ) ∈ closure S) :
    haveI := C₁.nonempty; haveI := C₂.nonempty
    (∀ s ∈ S, singLine L₁ s ∈ Ψ₀.source) →
    Tendsto (fun s => Ψ₀ (singLine L₁ s)) (𝓝[S] 0) (𝓝 (singLine L₂ 0)) →
    ∃ F : OpenPartialHomeomorph (Susp (BiSusp L₁)) (Susp (BiSusp L₂)),
      (Δ₁.liftedSusp.kSuspStructure (-1)).IsIso (Δ₂.liftedSusp.kSuspStructure (-1)) F ∧
      singLine L₁ 0 ∈ F.source ∧ F (singLine L₁ 0) = singLine L₂ 0 ∧
      ∃ δ > 0, ∀ s ∈ S, |s| < δ → singLine L₁ s ∈ F.source ∧ F =ᶠ[𝓝 (singLine L₁ s)] Ψ₀ := by
  haveI := C₁.nonempty; haveI := C₂.nonempty
  intro hSsrc hlim
  haveI := C₂.t2Space_suspSusp
  haveI : CompactSpace L₂ := (Classical.choice C₂.isCircle).symm.compactSpace
  have hpi := Real.pi_pos
  set A₁ := Δ₁.liftedSusp.kSuspStructure (-1)
  set A₂ := Δ₂.liftedSusp.kSuspStructure (-1)
  -- the line is kept by `Ψ₀`
  have hline : ∀ s ∈ S, Ψ₀ (singLine L₁ s) = singLine L₂ (pageA (Ψ₀ (singLine L₁ s))) :=
    fun s hs => by
      have hz : singLine L₁ s ∈ A₁.sing := by
        rw [Δ₁.kSuspStructure_sing_eq (-1)]; exact mem_range_self _
      exact (Δ₂.singLine_pageA_of_mem_sing (-1) ((hΨ₀.1 _ (hSsrc s hs)).2 hz)).symm
  -- smallness near `0`
  have e1 : ∀ᶠ s in 𝓝 (0 : ℝ), |lineTheta (C₁.pt : 𝕄) s| < Real.pi / 8 :=
    ContinuousAt.eventually_lt (continuous_lineTheta _).abs.continuousAt continuousAt_const
      (by simp [Real.pi_pos])
  have hg : Continuous fun z : Susp (BiSusp L₂) => |lineTheta (C₂.pt : 𝕄) (pageA z)| :=
    ((continuous_lineTheta _).comp continuous_pageA).abs
  have hg0 : |lineTheta (C₂.pt : 𝕄) (pageA (singLine L₂ 0))| = 0 := by
    rw [pageA_singLine, lineTheta_zero, abs_zero]
  have e2 : ∀ᶠ s in 𝓝[S] (0 : ℝ),
      |lineTheta (C₂.pt : 𝕄) (pageA (Ψ₀ (singLine L₁ s)))| < Real.pi / 8 := by
    have ht := (hg.tendsto (singLine L₂ 0)).comp hlim
    rw [hg0] at ht
    exact ht.eventually (Iio_mem_nhds (by positivity))
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhdsWithin_iff.1
    ((e1.filter_mono nhdsWithin_le_nhds).and e2)
  set T := S ∩ Ioo (-δ) δ with hTdef
  have hTS : T ⊆ S := inter_subset_left
  have hTprop : ∀ s ∈ T, |lineTheta (C₁.pt : 𝕄) s| < Real.pi / 8 ∧
      |lineTheta (C₂.pt : 𝕄) (pageA (Ψ₀ (singLine L₁ s)))| < Real.pi / 8 := fun s hs =>
    hδsub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact hs.2, hs.1⟩
  have hTpre : IsPreconnected T := isPreconnected_iff_ordConnected.2
    ((isPreconnected_iff_ordConnected.1 hSc).inter ordConnected_Ioo)
  have hTS0 : 𝓝[T] (0 : ℝ) = 𝓝[S] 0 :=
    nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith) hδ))
  haveI hSne : (𝓝[S] (0 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hS0
  haveI hTne : (𝓝[T] (0 : ℝ)).NeBot := by rw [hTS0]; exact hSne
  obtain ⟨sa, hsaT⟩ := Filter.nonempty_of_mem (self_mem_nhdsWithin : T ∈ 𝓝[T] (0 : ℝ))
  -- the centrings
  set sb := pageA (Ψ₀ (singLine L₁ sa))
  have hψsa : Ψ₀ (singLine L₁ sa) = singLine L₂ sb := hline sa (hTS hsaT)
  have hsrc_a : singLine L₁ sa ∈ Ψ₀.source := hSsrc sa (hTS hsaT)
  set φ₁ := Δ₁.centrePH (-1) sa
  set φ₂ := Δ₂.centrePH (-1) sb
  obtain ⟨h₁src, h₁O, h₁iso⟩ := Δ₁.centrePH_spec (-1) sa
  obtain ⟨h₂src, h₂O, h₂iso⟩ := Δ₂.centrePH_spec (-1) sb
  set Ψ' := φ₁.symm.trans (Ψ₀.trans φ₂)
  have hΨ' : A₁.IsIso A₂ Ψ' := h₁iso.symm.trans (hΨ₀.trans h₂iso)
  set x₀ := φ₁ (singLine L₁ sa)
  have hsymm : φ₁.symm x₀ = singLine L₁ sa := φ₁.left_inv h₁src
  have hx₀ : x₀ ∈ Ψ'.source := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    refine ⟨φ₁.map_source h₁src, ?_⟩
    show φ₁.symm x₀ ∈ Ψ₀.source ∩ Ψ₀ ⁻¹' φ₂.source
    rw [hsymm]
    exact ⟨hsrc_a, by show Ψ₀ (singLine L₁ sa) ∈ φ₂.source; rw [hψsa]; exact h₂src⟩
  have hΨ'x₀ : Ψ' x₀ ∈ (Susp.O : Set (Susp (BiSusp L₂))) := by
    show φ₂ (Ψ₀ (φ₁.symm x₀)) ∈ _
    rw [hsymm, hψsa]; exact h₂O
  -- the global rescaled suspension (a)
  obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev, c, hc0, hcQ, -, -, hΦline⟩ :=
    Δ₁.vertex_germ_eq_scaledSusp_singLine (-1) Δ₂ hx₀ h₁O hΨ'x₀ hΨ' hQ₂
  set Φ := (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f)
  have hΦ : A₁.IsIso A₂ Φ.toOpenPartialHomeomorph := hiso.kSusp_isIso (-1) hρ ha hlo hhi
  have hQ₁ : Causal.Flat.minkQ (C₁.pt : 𝕄) < 0 := by
    rw [← hcQ]; exact mul_neg_of_pos_of_neg (by positivity) hQ₂
  set F := φ₁.trans (Φ.toOpenPartialHomeomorph.trans φ₂.symm)
  have hF : A₁.IsIso A₂ F := h₁iso.trans (hΦ.trans h₂iso.symm)
  have hFapp : ∀ z, F z = φ₂.symm (Φ (φ₁ z)) := fun z => rfl
  have hFsrc : ∀ z, z ∈ φ₁.source → Φ (φ₁ z) ∈ φ₂.target → z ∈ F.source := fun z h1 h2 => by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.trans_source]
    exact ⟨h1, mem_univ _, h2⟩
  -- the small part of the line is in `F`'s source
  have hθa : |lineTheta (C₁.pt : 𝕄) sa| < Real.pi / 8 := (hTprop sa hsaT).1
  have hθb : |lineTheta (C₂.pt : 𝕄) sb| < Real.pi / 8 := (hTprop sa hsaT).2
  have hFline : ∀ s, |lineTheta (C₁.pt : 𝕄) s| < Real.pi / 8 → singLine L₁ s ∈ F.source := by
    intro s hs
    obtain ⟨hs1, u, hu, hθu⟩ := Δ₁.centrePH_singLine_small hQ₁ (c := sa) (s := s)
      (by linarith) (by linarith)
    obtain ⟨hΦu, hθcu⟩ := hΦline u
    have hcu : |lineTheta (C₂.pt : 𝕄) (c * u)| < Real.pi / 4 := by
      rw [hθcu, hθu]
      calc |lineTheta (C₁.pt : 𝕄) s - lineTheta (C₁.pt : 𝕄) sa|
          ≤ |lineTheta (C₁.pt : 𝕄) s| + |lineTheta (C₁.pt : 𝕄) sa| := abs_sub _ _
        _ < Real.pi / 4 := by linarith
    obtain ⟨w, hw, hφw, -⟩ := Δ₂.exists_centrePH_eq_singLine_small hQ₂ (c := sb) (u := c * u)
      (by linarith) hcu
    refine hFsrc _ hs1 ?_
    rw [hu, hΦu, ← hφw]
    exact φ₂.map_source hw
  -- `F = Ψ₀` near the centre `sa`
  have heqa : F =ᶠ[𝓝 (singLine L₁ sa)] Ψ₀ := by
    have ha2 : ∀ᶠ z in 𝓝 (singLine L₁ sa), Ψ₀ z ∈ φ₂.source :=
      (Ψ₀.continuousAt hsrc_a).preimage_mem_nhds
        (φ₂.open_source.mem_nhds (by rw [hψsa]; exact h₂src))
    have ha3 : ∀ᶠ z in 𝓝 (singLine L₁ sa), Ψ' (φ₁ z) = Φ (φ₁ z) :=
      (φ₁.continuousAt h₁src).eventually hev
    filter_upwards [φ₁.open_source.mem_nhds h₁src, ha2, ha3] with z h1 h2 h3
    rw [hFapp, ← h3]
    show φ₂.symm (φ₂ (Ψ₀ (φ₁.symm (φ₁ z)))) = Ψ₀ z
    rw [φ₁.left_inv h1, φ₂.left_inv h2]
  -- the identity principle along the segment
  have hA : A₁.IsParticleStructure := Δ₁.isParticleStructure (-1) hQ₁
  have hΩ : IsPreconnected (singLine L₁ '' T) :=
    hTpre.image _ (continuous_singLine L₁).continuousOn
  have hsub : singLine L₁ '' T ⊆ {z | F =ᶠ[𝓝 z] Ψ₀} := by
    refine hΩ.subset_of_closure_inter_subset isOpen_setOf_eventually_nhds
      ⟨singLine L₁ sa, ⟨sa, hsaT, rfl⟩, heqa⟩ ?_
    rintro z ⟨hzc, ⟨s, hs, rfl⟩⟩
    exact hA.eventuallyEq_of_mem_closure hF hΨ₀ (hFline s (hTprop s hs).1) (hSsrc s (hTS hs))
      hzc
  -- the vertex
  have h0src : singLine L₁ 0 ∈ F.source := hFline 0 (by simp [Real.pi_pos])
  have tF : Tendsto (fun s => F (singLine L₁ s)) (𝓝[T] 0) (𝓝 (F (singLine L₁ 0))) :=
    ((F.continuousAt h0src).comp (continuous_singLine L₁).continuousAt).tendsto.mono_left
      nhdsWithin_le_nhds
  have tΨ : Tendsto (fun s => F (singLine L₁ s)) (𝓝[T] 0) (𝓝 (singLine L₂ 0)) := by
    rw [hTS0]
    refine hlim.congr' ?_
    rw [← hTS0]
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hsub ⟨s, hs, rfl⟩ : F =ᶠ[𝓝 (singLine L₁ s)] Ψ₀).self_of_nhds).symm
  refine ⟨F, hF, h0src, tendsto_nhds_unique tF tΨ, δ, hδ, fun s hs hsδ => ?_⟩
  have hsT : s ∈ T := ⟨hs, abs_lt.1 hsδ⟩
  exact ⟨hFline s (hTprop s hsT).1, hsub ⟨s, hsT, rfl⟩⟩

end Model

/-! ## 7. Instances -/

section Instances

/-- **Instance of § 6**: the flip germ `e(𝔢(L)) → e(𝔢(L⁻))` of a time-like line
(`GX.flip_lineTheta`), restricted off the vertex, meets every hypothesis of
`exists_lineGerm_model` with `S = ]−1, 0[` and the vertex **not** in its source; the theorem then
returns `F` defined at the vertex and fixing it. -/
theorem lineGerm_model_flip :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      Causal.Flat.minkQ (C.antipode.pt : 𝕄) < 0 ∧
      ∃ Ψ₀ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L)),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso (Δ.antipode.liftedSusp.kSuspStructure (-1)) Ψ₀ ∧
        singLine L 0 ∉ Ψ₀.source ∧
        (∀ s ∈ Ioo (-1 : ℝ) 0, singLine L s ∈ Ψ₀.source) ∧
        Tendsto (fun s => Ψ₀ (singLine L s)) (𝓝[Ioo (-1 : ℝ) 0] 0) (𝓝 (singLine L 0)) ∧
        ∃ F : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L)),
          (Δ.liftedSusp.kSuspStructure (-1)).IsIso (Δ.antipode.liftedSusp.kSuspStructure (-1)) F ∧
          singLine L 0 ∈ F.source ∧ F (singLine L 0) = singLine L 0 ∧
          ∃ δ > 0, ∀ s ∈ Ioo (-1 : ℝ) 0, |s| < δ →
            singLine L s ∈ F.source ∧ F =ᶠ[𝓝 (singLine L s)] Ψ₀ := by
  obtain ⟨L, tL, C, Δ, -, hQ', h⟩ := flip_lineTheta
  haveI := C.nonempty
  haveI := C.t2Space_suspSusp
  obtain ⟨hiso, -, hflip, -⟩ := h (-1)
  have ho : IsOpen ({singLine L 0}ᶜ : Set (Susp (BiSusp L))) := isOpen_compl_singleton
  set Ψ₀ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph.restrOpen _ ho
  have hΨ₀ : (Δ.liftedSusp.kSuspStructure (-1)).IsIso
      (Δ.antipode.liftedSusp.kSuspStructure (-1)) Ψ₀ := hiso.restrOpen ho
  have hsrc : ∀ s ∈ Ioo (-1 : ℝ) 0, singLine L s ∈ Ψ₀.source := fun s hs => by
    rw [OpenPartialHomeomorph.restrOpen_source]
    refine ⟨mem_univ _, fun h0 => ?_⟩
    exact hs.2.ne (singLine_injective L h0)
  have h0 : singLine L 0 ∉ Ψ₀.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]
    exact fun h => h.2 rfl
  have hlim : Tendsto (fun s => Ψ₀ (singLine L s)) (𝓝[Ioo (-1 : ℝ) 0] 0)
      (𝓝 (singLine L 0)) := by
    have e : (fun s => Ψ₀ (singLine L s)) = fun s => singLine L (-s) :=
      funext fun s => (hflip s).1
    rw [e]
    have ht : Tendsto (fun s : ℝ => singLine L (-s)) (𝓝 0) (𝓝 (singLine L (-0))) :=
      ((continuous_singLine L).comp continuous_neg).tendsto 0
    rw [neg_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  have hS0 : (0 : ℝ) ∈ closure (Ioo (-1 : ℝ) 0) := by
    rw [closure_Ioo (by norm_num)]; exact ⟨by norm_num, le_rfl⟩
  exact ⟨L, tL, C, Δ, hQ', Ψ₀, hΨ₀, h0, hsrc, hlim,
    Δ.exists_lineGerm_model Δ.antipode hQ' hΨ₀ isPreconnected_Ioo hS0 hsrc hlim⟩

/-- **Instance of (a) with `ρ ≢ 1`**, every κ: on a time-like line, the change-of-lift germ
`e(Δ) → e(Δ.scaleLift 2)` (`GX.changeOfLift`) is a vertex germ isomorphism; the rescaled
suspension of `vertex_germ_eq_scaledSusp_singLine` keeps the whole line with `|c| = 1`, so
`ρ = 1 = |c|` at both poles, while `ρ ≠ 1` somewhere. -/
theorem vertex_germ_scaledSusp_singLine_changeOfLift (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ Δ' : C.DevData)
      (ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L))) (x₀ : Susp (BiSusp L)),
      haveI := C.nonempty
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ x₀ ∈ ψ.source ∧
      x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧ ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ ∧
      ∃ (f : BiSusp L ≃ₜ BiSusp L) (ρ : BiSusp L → ℝ≥0) (c : ℝ),
        (∀ᶠ z in 𝓝 x₀, ψ z = Susp.map f (Susp.scale ρ z)) ∧
        (∀ s, Susp.map f (Susp.scale ρ (singLine L s)) = singLine L (c * s) ∧
          lineTheta (C.pt : 𝕄) (c * s) = lineTheta (C.pt : 𝕄) s) ∧
        |c| = 1 ∧ (ρ (BiSusp.north L) : ℝ) = 1 ∧ (ρ (BiSusp.south L) : ℝ) = 1 ∧
        ∃ x, ρ x ≠ 1 := by
  obtain ⟨L, tL, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
  haveI := C.nonempty
  obtain ⟨Δ', ψ, x₀, hx₀, hO, hO', -, hψ, hno⟩ := Δ.exists_vertexGerm_not_eventually_eq_map κ
  obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, -, hev, c, hc0, hcQ, hρN, hρS, hall⟩ :=
    Δ.vertex_germ_eq_scaledSusp_singLine κ Δ' hx₀ hO hO' hψ hQ
  have hc1 : |c| = 1 := by
    have h2 : c ^ 2 = 1 := by
      have := hcQ
      have hQ0 : Causal.Flat.minkQ (C.pt : 𝕄) ≠ 0 := hQ.ne
      field_simp at this
      linarith
    have : |c| ^ 2 = 1 := by rw [sq_abs]; exact h2
    nlinarith [abs_nonneg c]
  refine ⟨L, tL, C, Δ, Δ', ψ, x₀, hQ, hx₀, hO, hO', hψ, f, ρ, c, hev, hall, hc1,
    hρN.trans hc1, hρS.trans hc1, ?_⟩
  by_contra h
  push Not at h
  obtain rfl : ρ = 1 := funext h
  refine hno f ?_
  filter_upwards [hev] with z hz
  rw [hz]
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  show Susp.mk (f q.1, (1 : BiSusp L → ℝ≥0) q.1 * q.2) = Susp.mk (f q.1, q.2)
  rw [Pi.one_apply, one_mul]

end Instances

end GX
