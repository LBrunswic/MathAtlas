import GX.BBS.InteractionClause
import GX.BBS.FutPastConverseAll
import GX.BBS.SingularLinesType

/-!
# BBS § 3.6, `bbslem:CTC`, the curves inside one singular ray: in `e(Σ)` a causal curve of record with values in the ray over a singular point `s ∈ 𝒮` has its radius `r` monotone, with a direction fixed by `s`, constant when `s` is space-like; a closed one is constant

Target `T-bbs-ctc-line-curves` (`roadmap/roadmap.toml`, kind `research`, prerequisite of
T-bbs-ctc-singular; DEC-213 (widened), DEC-214, DEC-274 (c)). Route `papers/bbs/NOTES-3+1.md`
N17 § 4, weak point N16 § 4. Source of the lemma `papers/bbs/legacy/labeled/colI_v1.tex`,
l.1066–1101. Imports the strict `GX.BBS.InteractionClause` (with `GX.BBS.CTCOnlyIf`),
`GX.BBS.FutPastConverseAll` and `GX.BBS.SingularLinesType` only. Nothing is marked (a research
target, no label of its own).

* `bbslem:CTC` — `colI_v1.tex:1066` — not marked: the step « no closed causal curve inside one
  singular line » of the closed causal curves through the singular set (T-bbs-ctc-singular), for
  every lifted singular HS-structure and every `κ`
  (`GX.LiftedSingularHSStructure.eq_of_isCurve_ray_of_closed`,
  `…not_isClosedCurve_ray`, `…not_isClosedCurveV_ray`).

The paper states no lemma here; the quotes below are from the planner's notes (papers/bbs/NOTES-3+1.md N16 § 4, N17 § 4), abridged.

> σ constant at a point `s ∈ 𝒮`. `Γ` is a closed non-constant curve of record inside the singular
> line `e(s)`. It must be excluded through the line's local futures at non-vertex points. (N16 § 4)
>
> A causal curve of record inside a singular ray is monotone in `r` with a sign fixed by the
> singular point. It reads in the canonical model through `IsIso.isCurve_model_all`. (N17 § 4)

## Main declarations

* **The algebra on one ray of `X_κ`** (§ 1, every `κ`), for `w ∈ ℝ^{1,2}` and radii `r₁, r₂ > 0`
  with `KLe κ (Ξ_κ(r₁ w)) (Ξ_κ(r₂ w))`: `GX.eq_of_kle_ray_of_pos` (`Q(w) > 0`: `r₁ = r₂`, from
  CTCOnlyIf's `eq_of_kle_smul`), `GX.le_of_kle_ray_of_future` (`w` future causal: `r₁ ≤ r₂`,
  global, from `kle_future_core`), `GX.eventually_le_of_kle_ray_of_past` (`−w` future causal:
  `r₂ ≤ r₁` near the diagonal, from `eventually_kle_past`); their shared algebra
  `GX.le_of_minkQ_smul_le`; the trichotomy `GX.minkQ_pos_or_isFutureCausal_or_neg`.
* **The direction of a ray** (§ 2): `GX.GammaLinkCircle.poleDir C y = cos(ht y) • p` (`p` at the
  apex `p̄`, `−p` at `−p̄`), `GX.GammaLinkCircle.lineVal_mk_pole` (the developed line at `[y, r]`
  is `Ξ_κ(r · poleDir y)`), `GX.pageA_mk_eq`, `…minkQ_poleDir`, `…poleDir_ne_zero` (at the
  apices). The direction is future causal iff `p` is future causal at `p̄` or past causal at
  `−p̄`: this is « the type and the apex of `s` ».
* **The ray of record** (§ 3): `GX.LiftedSingularHSStructure.kle_ray_of_isCurve` (a causal curve
  of record in the ray over `σ ∈ 𝒮` reads, near every parameter, as `KLe` chords along
  `Ξ_κ(r · poleDir (φ σ))` in the canonical model `Susp.posChart φ`, `φ` any lifted local model
  at `σ`); **the monotonicity** `…r_const_of_isCurve_ray` (`Q(p) > 0`),
  `…r_monotoneOn_of_isCurve_ray` (`poleDir (φ σ)` future causal),
  `…r_antitoneOn_of_isCurve_ray` (`−poleDir (φ σ)` future causal), and
  `…r_monotoneOn_or_antitoneOn_of_isCurve_ray` (every lifted singular HS-surface);
  **closed curves** `…eq_of_isCurve_ray_of_closed`, `…not_isClosedCurve_ray`,
  `…not_isClosedCurveV_ray` (the curve of record through interactions, DEC-269 (c)); the points
  of a ray `GX.eq_mk_r_of_mem_suspCone_singleton`.
* **Instances** (§ 4): `GX.exists_timelike_ray_radial` (`L` elliptic of cone angle `π`,
  `Q(p) < 0`: `s ↦ [p̄, 1 + s]` is a non-constant, non-closed causal curve of record of `e(𝔢(L))`
  at `κ = −1` inside the ray, with `r` increasing), `GX.exists_spacelike_ray_const` (`L` Misner,
  `Q(p) > 0`: at every `κ` every causal curve of record inside the ray over `p̄` is constant, and
  the constant curves are such curves); the identity as a local model,
  `GX.isCurve_structure_of_model`.

## Hypothesis checklist

| N17 § 4 | here |
|---|---|
| `Σ` a lifted singular HS-surface | ⚠ weakened: any lifted singular HS-structure `B` with a lifted local model `φ` at `σ` (the surface hypothesis only to have one at every `σ ∈ 𝒮`: `…r_monotoneOn_or_antitoneOn_of_isCurve_ray`, `…not_isClosedCurve_ray`) |
| every `κ` | ✓ every `κ` (DEC-214) |
| « a causal curve of record with values in the ray `e(s) = {[s, r] | r > 0}` » | ✓ DEC-274 (c): `IsCurve (KLe κ)` with `γ s ∈ suspCone {σ}` on `[0, 1]`; for `IsCurveV` the same, it implies `IsCurve` |
| « `r` monotone, the sign fixed by the type and the apex of `s` » | ✓ the direction is `poleDir (φ σ)`: non-decreasing if it is future causal, non-increasing if past causal, constant if `Q(p) > 0` |
| « a closed one is constant » | ✓ `eq_of_isCurve_ray_of_closed`; no closed causal curve of record inside one ray |

## SCOPE (disclosed)

* **(a) The route holds as written.** The one change: for a past-directed ray only the near-diagonal
  form of the reflection `kle_kRefl` is available at `κ > 0` (CTCOnlyIf), so the past case is
  windowed through the continuity of `r ∘ γ`; the future case is global. The sign comes from `s`
  (through `φ σ` and `p`), never from the window, as N17 § 4 requires.
* **(b) Not here.** The assembly of T-bbs-ctc-singular (curves leaving the ray, the vertex); the
  independence of the direction from the model `φ` (two models give the same monotonicity class
  or a constant `r`; not needed).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The algebra on one ray of `X_κ` -/

section RayAlgebra

/-- **The three directions**: a vector is space-like, future causal or past causal. -/
theorem minkQ_pos_or_isFutureCausal_or_neg (w : 𝕄) :
    0 < Causal.Flat.minkQ w ∨ Causal.Flat.IsFutureCausal w ∨ Causal.Flat.IsFutureCausal (-w) := by
  rcases lt_or_ge 0 (Causal.Flat.minkQ w) with hQ | hQ
  · exact Or.inl hQ
  · rcases le_total 0 w.1 with h1 | h1
    · exact Or.inr (Or.inl ⟨h1, hQ⟩)
    · refine Or.inr (Or.inr ⟨?_, by rw [Causal.Flat.minkQ_neg]; exact hQ⟩)
      show 0 ≤ (-w).1
      simp only [Prod.fst_neg]
      linarith

/-- **A space-like ray carries no `KLe` chord between distinct radii.** -/
theorem eq_of_kle_ray_of_pos {κ : ℝ} {w : 𝕄} (hw : 0 < Causal.Flat.minkQ w) {r₁ r₂ : ℝ}
    (h₁ : 0 < r₁) (h₂ : 0 < r₂) (h : KLe κ (kStraight κ (r₁ • w)) (kStraight κ (r₂ • w))) :
    r₁ = r₂ := by
  have hu : 0 < Causal.Flat.minkQ (r₁ • w) := by
    rw [Causal.Flat.minkQ_smul]; positivity
  have hc : 0 < r₂ / r₁ := div_pos h₂ h₁
  have e : (r₂ / r₁) • (r₁ • w) = r₂ • w := by rw [smul_smul, div_mul_cancel₀ _ h₁.ne']
  rw [← e] at h
  have := eq_of_kle_smul hu hc h
  rw [div_eq_one_iff_eq h₁.ne'] at this
  exact this.symm

/-- The algebra shared by the two causal directions. -/
theorem le_of_minkQ_smul_le {w : 𝕄} (hw : Causal.Flat.minkQ w ≤ 0) (hw0 : w ≠ 0) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hQ : Causal.Flat.minkQ (b • w) ≤ Causal.Flat.minkQ (a • w))
    (heq : Causal.Flat.minkQ (b • w) = Causal.Flat.minkQ (a • w) →
      ∃ c : ℝ, 1 ≤ c ∧ b • w = c • (a • w)) : a ≤ b := by
  rcases hw.lt_or_eq with hlt | hQ0
  · rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul] at hQ
    by_contra hc
    push Not at hc
    have : b ^ 2 < a ^ 2 := by nlinarith
    nlinarith
  · obtain ⟨c, hc, e⟩ := heq (by rw [Causal.Flat.minkQ_smul, Causal.Flat.minkQ_smul, hQ0]; ring)
    rw [smul_smul, ← sub_eq_zero, ← sub_smul] at e
    rcases smul_eq_zero.1 e with h | h
    · nlinarith
    · exact absurd h hw0

/-- **Along a future causal ray `KLe` chords go outwards** (every `κ`, global). -/
theorem le_of_kle_ray_of_future {κ : ℝ} {w : 𝕄} (hw : Causal.Flat.IsFutureCausal w)
    (hw0 : w ≠ 0) {r₁ r₂ : ℝ} (h₁ : 0 < r₁) (h₂ : 0 < r₂)
    (h : KLe κ (kStraight κ (r₁ • w)) (kStraight κ (r₂ • w))) : r₁ ≤ r₂ := by
  have hu₁ : Causal.Flat.IsFutureCausal (r₁ • w) := isFutureCausal_smul_of_pos hw h₁
  have hu0 : r₁ • w ≠ 0 := smul_ne_zero h₁.ne' hw0
  have hn : κ < 0 → (Causal.Flat.IsFutureTimelike (r₁ • w) ∧
      Causal.Flat.IsFutureTimelike (r₂ • w)) ∨
      (0 < kStrX (κ * Causal.Flat.minkQ (r₁ • w)) ∧ 0 < kStrX (κ * Causal.Flat.minkQ (r₂ • w))) := by
    intro _
    rcases hw.2.lt_or_eq with hQ | hQ
    · have hw1 : 0 < w.1 := lt_of_le_of_ne hw.1 fun h0 =>
        (Causal.Flat.minkQ_nonneg_of_fst_eq_zero h0.symm).not_gt hQ
      have ht : ∀ {r : ℝ}, 0 < r → Causal.Flat.IsFutureTimelike (r • w) := fun {r} hr =>
        ⟨by simp only [Prod.smul_fst, smul_eq_mul]; positivity,
          by rw [Causal.Flat.minkQ_smul]; nlinarith [pow_pos hr 2]⟩
      exact Or.inl ⟨ht h₁, ht h₂⟩
    · right
      simp only [Causal.Flat.minkQ_smul, hQ, mul_zero, kStrX_of_nonpos le_rfl, sub_zero,
        Real.sqrt_one, zero_lt_one, and_self]
  obtain ⟨-, hQ, heq⟩ := kle_future_core hu₁ hu0 h hn
  exact le_of_minkQ_smul_le hw.2 hw0 h₁ h₂ hQ heq

/-- **Along a past causal ray `KLe` chords go inwards**, near the diagonal (every `κ`). -/
theorem eventually_le_of_kle_ray_of_past {κ : ℝ} {w : 𝕄} (hw : Causal.Flat.IsFutureCausal (-w))
    (hw0 : w ≠ 0) {r₀ : ℝ} (h₀ : 0 < r₀) :
    ∀ᶠ q in 𝓝 (r₀, r₀), 0 < q.1 → 0 < q.2 →
      KLe κ (kStraight κ (q.1 • w)) (kStraight κ (q.2 • w)) → q.2 ≤ q.1 := by
  have hv : Causal.Flat.IsFutureCausal (-(r₀ • w)) := by
    rw [← smul_neg]; exact isFutureCausal_smul_of_pos hw h₀
  have hF := eventually_kle_past (κ := κ) hv (smul_ne_zero h₀.ne' hw0)
  have hf : Tendsto (fun q : ℝ × ℝ => (q.2 • w, q.1 • w)) (𝓝 (r₀, r₀))
      (𝓝 (r₀ • w, r₀ • w)) :=
    ((continuous_snd.smul continuous_const).prodMk
      (continuous_fst.smul continuous_const)).tendsto' _ _ rfl
  have hwQ : Causal.Flat.minkQ w ≤ 0 := by
    have := hw.2; rwa [Causal.Flat.minkQ_neg] at this
  filter_upwards [hf.eventually hF] with q hq hq1 hq2 hk
  have h2 : Causal.Flat.IsFutureCausal (-(q.2 • w)) := by
    rw [← smul_neg]; exact isFutureCausal_smul_of_pos hw hq2
  obtain ⟨-, hQ, heq⟩ := hq h2 hk
  exact le_of_minkQ_smul_le hwQ hw0 hq2 hq1 hQ heq

end RayAlgebra

/-! ## 2. The direction of a ray of `e(𝔢(L))` -/

section Direction

variable {L : Type} [TopologicalSpace L]

/-- **The direction of the ray over a point `y` of `𝔢(L)`**: `cos(ht y) • p`, i.e. `p` over the
apex `p̄` (`t = 0`) and `−p` over `−p̄` (`t = π`). -/
def GammaLinkCircle.poleDir (C : GammaLinkCircle L) (y : BiSusp L) : 𝕄 :=
  Real.cos (BiSusp.ht y) • (C.pt : 𝕄)

theorem pageA_mk_eq (y : BiSusp L) (r : ℝ≥0) :
    pageA (Susp.mk (y, r)) = (r : ℝ) * Real.cos (BiSusp.ht y) := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
  rw [pageA_mk, BiSusp.ht_mk]

/-- **The developed line at `[y, r]`** is `Ξ_κ(r · poleDir y)`. -/
theorem GammaLinkCircle.lineVal_mk_pole (C : GammaLinkCircle L) (κ : ℝ) (y : BiSusp L)
    (r : ℝ≥0) : C.lineVal κ (Susp.mk (y, r)) = kStraight κ ((r : ℝ) • C.poleDir y) := by
  rw [GammaLinkCircle.lineVal, pageA_mk_eq, GammaLinkCircle.poleDir, smul_smul]

theorem GammaLinkCircle.minkQ_poleDir (C : GammaLinkCircle L) {y : BiSusp L}
    (hy : y ∈ BiSusp.poles L) : Causal.Flat.minkQ (C.poleDir y) = Causal.Flat.minkQ (C.pt : 𝕄) := by
  rw [GammaLinkCircle.poleDir, Causal.Flat.minkQ_smul]
  rcases hy with h | h <;> rw [h] <;> simp

theorem GammaLinkCircle.poleDir_ne_zero (C : GammaLinkCircle L) {y : BiSusp L}
    (hy : y ∈ BiSusp.poles L) : C.poleDir y ≠ 0 := by
  have hc : Real.cos (BiSusp.ht y) ≠ 0 := by
    rcases hy with h | h <;> rw [h] <;> simp
  have hp : (C.pt : 𝕄) ≠ 0 := fun h0 => by
    have := norm_raySphere C.pt
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  exact smul_ne_zero hc hp

end Direction

/-! ## 3. Causal curves of record inside one singular ray of `e(Σ)` -/

section Ray

variable {S : Type*} [TopologicalSpace S]

omit [TopologicalSpace S] in
/-- A point of the ray over `σ` is `[σ, r]`, `r > 0`. -/
theorem eq_mk_r_of_mem_suspCone_singleton {σ : S} {z : Susp S}
    (hz : z ∈ suspCone ({σ} : Set S)) : 0 < z.r ∧ z = Susp.mk (σ, z.r) := by
  obtain ⟨⟨x, r⟩, ⟨hx, hr⟩, rfl⟩ := hz
  rw [mem_singleton_iff] at hx
  subst hx
  exact ⟨hr, rfl⟩

namespace LiftedSingularHSStructure

variable (B : LiftedSingularHSStructure S)

/-- **The reading in the canonical model** (N17 § 4, steps 1–3): a causal curve of record of
`e(Σ)` with values in the ray over `σ ∈ 𝒮`, read in `Susp.posChart φ` (`φ` a lifted local model of
`Σ` at `σ`), relates, near every parameter, its developed line values
`Ξ_κ(r · poleDir (φ σ))` by `KLe κ`. -/
theorem kle_ray_of_isCurve (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing) {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} {φ : OpenPartialHomeomorph S (BiSusp L)}
    (hσφ : σ ∈ φ.source) (hφ : B.IsLiftedIso Δ.liftedSusp φ) {γ : ℝ → Susp S}
    (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    ∀ s ∈ Icc (0 : ℝ) 1, ∃ ε > 0, ∀ s₁ ∈ parWin s ε, ∀ s₂ ∈ parWin s ε, s₁ < s₂ →
      KLe κ (kStraight κ (((γ s₁).r : ℝ) • C.poleDir (φ σ)))
        (kStraight κ (((γ s₂).r : ℝ) • C.poleDir (φ σ))) := by
  have hψ := hφ.kSusp_isIso κ
  have hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (Susp.posChart φ).source := fun s hs => by
    obtain ⟨hr, e⟩ := eq_mk_r_of_mem_suspCone_singleton (hray s hs)
    rw [e]; exact ⟨(σ, (γ s).r), ⟨hσφ, hr⟩, rfl⟩
  have hM := hψ.isCurve_model_all (isKInvariant_kle κ) hγ hS
  have hψγ : ∀ s ∈ Icc (0 : ℝ) 1, Susp.posChart φ (γ s) = Susp.mk (φ σ, (γ s).r) := fun s hs => by
    obtain ⟨-, e⟩ := eq_mk_r_of_mem_suspCone_singleton (hray s hs)
    rw [e]; rfl
  have hsing : ∀ s ∈ Icc (0 : ℝ) 1,
      Susp.posChart φ (γ s) ∈ (Δ.liftedSusp.kSuspStructure κ).sing := fun s hs => by
    obtain ⟨hr, e⟩ := eq_mk_r_of_mem_suspCone_singleton (hray s hs)
    refine (hψ.1 _ (hS s hs)).2 ?_
    rw [e]; exact (B.mk_mem_kSuspSing_iff (q := (σ, (γ s).r)) hr).2 hσ
  intro s hs
  obtain ⟨ε, hε, hw⟩ := hM.2.2 s hs (hsing s hs)
  refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
  have h := hw s₁ hs₁ s₂ hs₂ h12 (Or.inl (hsing s₁ hs₁.2))
    (C.lineVal κ (Susp.posChart φ (γ s₁))) (C.lineVal κ (Susp.posChart φ (γ s₂)))
    (Or.inr ⟨hsing s₁ hs₁.2, rfl⟩) (Or.inr ⟨hsing s₂ hs₂.2, rfl⟩)
  rwa [hψγ s₁ hs₁.2, hψγ s₂ hs₂.2, C.lineVal_mk_pole, C.lineVal_mk_pole] at h

/-- **A space-like singular point**: `r` is constant along the curve. -/
theorem r_const_of_isCurve_ray (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph S (BiSusp L)} (hσφ : σ ∈ φ.source)
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) (hp : 0 < Causal.Flat.minkQ (C.pt : 𝕄)) {γ : ℝ → Susp S}
    (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := by
  have hpole : φ σ ∈ BiSusp.poles L := (hφ.1 σ hσφ).2 hσ
  have hQ : 0 < Causal.Flat.minkQ (C.poleDir (φ σ)) := by rwa [C.minkQ_poleDir hpole]
  have hK := B.kle_ray_of_isCurve κ hσ hσφ hφ hγ hray
  refine eq_zero_of_local_const fun s hs => ?_
  obtain ⟨ε, hε, hw⟩ := hK s hs
  refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
  obtain ⟨hr₁, e₁⟩ := eq_mk_r_of_mem_suspCone_singleton (hray s₁ hs₁.2)
  obtain ⟨hr₂, e₂⟩ := eq_mk_r_of_mem_suspCone_singleton (hray s₂ hs₂.2)
  have := eq_of_kle_ray_of_pos hQ (NNReal.coe_pos.2 hr₁) (NNReal.coe_pos.2 hr₂)
    (hw s₁ hs₁ s₂ hs₂ h12)
  rw [e₁, e₂, NNReal.coe_inj.1 this]

/-- **A future-directed ray**: `r` is non-decreasing along the curve. -/
theorem r_monotoneOn_of_isCurve_ray (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph S (BiSusp L)} (hσφ : σ ∈ φ.source)
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) (hw : Causal.Flat.IsFutureCausal (C.poleDir (φ σ)))
    {γ : ℝ → Susp S} (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    MonotoneOn (fun s => ((γ s).r : ℝ)) (Icc 0 1) := by
  have hpole : φ σ ∈ BiSusp.poles L := (hφ.1 σ hσφ).2 hσ
  have hK := B.kle_ray_of_isCurve κ hσ hσφ hφ hγ hray
  have key := antitoneOn_of_local (f := fun s => -((γ s).r : ℝ)) fun s hs => by
    obtain ⟨ε, hε, hw'⟩ := hK s hs
    refine ⟨ε, hε, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
    have := le_of_kle_ray_of_future hw (C.poleDir_ne_zero hpole)
      (NNReal.coe_pos.2 (eq_mk_r_of_mem_suspCone_singleton (hray s₁ hs₁.2)).1)
      (NNReal.coe_pos.2 (eq_mk_r_of_mem_suspCone_singleton (hray s₂ hs₂.2)).1)
      (hw' s₁ hs₁ s₂ hs₂ h12)
    show -((γ s₂).r : ℝ) ≤ -((γ s₁).r : ℝ)
    linarith
  intro a ha b hb hab
  have : -((γ b).r : ℝ) ≤ -((γ a).r : ℝ) := key a ha b hb hab
  show ((γ a).r : ℝ) ≤ (γ b).r
  linarith

/-- **A past-directed ray**: `r` is non-increasing along the curve. -/
theorem r_antitoneOn_of_isCurve_ray (κ : ℝ) {σ : S} (hσ : σ ∈ B.sing) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph S (BiSusp L)} (hσφ : σ ∈ φ.source)
    (hφ : B.IsLiftedIso Δ.liftedSusp φ) (hw : Causal.Flat.IsFutureCausal (-C.poleDir (φ σ)))
    {γ : ℝ → Susp S} (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    AntitoneOn (fun s => ((γ s).r : ℝ)) (Icc 0 1) := by
  have hpole : φ σ ∈ BiSusp.poles L := (hφ.1 σ hσφ).2 hσ
  have hw0 : C.poleDir (φ σ) ≠ 0 := C.poleDir_ne_zero hpole
  have hK := B.kle_ray_of_isCurve κ hσ hσφ hφ hγ hray
  have hcont : ContinuousOn (fun s => ((γ s).r : ℝ)) (Icc 0 1) :=
    (NNReal.continuous_coe.comp Susp.continuous_r).comp_continuousOn hγ.1
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (γ s).r := fun s hs =>
    NNReal.coe_pos.2 (eq_mk_r_of_mem_suspCone_singleton (hray s hs)).1
  have key := antitoneOn_of_local (f := fun s => ((γ s).r : ℝ)) fun s hs => by
    obtain ⟨ε, hε, hw'⟩ := hK s hs
    have hE := eventually_le_of_kle_ray_of_past (κ := κ) hw hw0 (hpos s hs)
    obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 hE
    obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhdsWithin_iff.1
      ((hcont s hs).preimage_mem_nhdsWithin (inter_mem hu hv))
    refine ⟨min ε ε₂, lt_min hε hε₂, fun s₁ hs₁ s₂ hs₂ h12 => ?_⟩
    have hW : ∀ t ∈ parWin s (min ε ε₂), t ∈ parWin s ε ∧ ((γ t).r : ℝ) ∈ u ∩ v :=
      fun t ht => by
        refine ⟨⟨⟨by linarith [ht.1.1, min_le_left ε ε₂],
          by linarith [ht.1.2, min_le_left ε ε₂]⟩, ht.2⟩, hball ⟨?_, ht.2⟩⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [ht.1.1, min_le_right ε ε₂], by linarith [ht.1.2, min_le_right ε ε₂]⟩
    have hq : (((γ s₁).r : ℝ), ((γ s₂).r : ℝ)) ∈ u ×ˢ v := ⟨(hW s₁ hs₁).2.1, (hW s₂ hs₂).2.2⟩
    have hq' : (0 : ℝ) < (γ s₁).r → (0 : ℝ) < (γ s₂).r →
        KLe κ (kStraight κ (((γ s₁).r : ℝ) • C.poleDir (φ σ)))
          (kStraight κ (((γ s₂).r : ℝ) • C.poleDir (φ σ))) → ((γ s₂).r : ℝ) ≤ (γ s₁).r :=
      huv hq
    exact hq' (hpos s₁ hs₁.2) (hpos s₂ hs₂.2) (hw' s₁ (hW s₁ hs₁).1 s₂ (hW s₂ hs₂).1 h12)
  exact fun a ha b hb hab => key a ha b hb hab

/-- **The monotonicity, with the direction fixed by `σ`** (every lifted singular HS-surface,
every `κ`): for one lifted local model `φ` at `σ` (which exists), `r` is non-decreasing along
every causal curve of record inside the ray if `poleDir (φ σ)` is future causal, non-increasing
along every one if it is past causal, and the curves are constant if `p` is space-like. -/
theorem r_monotoneOn_or_antitoneOn_of_isCurve_ray (hB : IsLiftedSingularHSSurface S B) (κ : ℝ)
    {σ : S} (hσ : σ ∈ B.sing) :
    (∀ γ : ℝ → Susp S, (B.kSuspStructure κ).IsCurve (KLe κ) γ →
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) → ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0) ∨
      (∀ γ : ℝ → Susp S, (B.kSuspStructure κ).IsCurve (KLe κ) γ →
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) →
          MonotoneOn (fun s => ((γ s).r : ℝ)) (Icc 0 1)) ∨
      (∀ γ : ℝ → Susp S, (B.kSuspStructure κ).IsCurve (KLe κ) γ →
        (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) →
          AntitoneOn (fun s => ((γ s).r : ℝ)) (Icc 0 1)) := by
  obtain ⟨L, _, C, Δ, φ, hσφ, hφ⟩ := hB.2.2 σ hσ
  have hpole : φ σ ∈ BiSusp.poles L := (hφ.1 σ hσφ).2 hσ
  rcases minkQ_pos_or_isFutureCausal_or_neg (C.poleDir (φ σ)) with h | h | h
  · rw [C.minkQ_poleDir hpole] at h
    exact Or.inl fun γ hγ hray => B.r_const_of_isCurve_ray κ hσ hσφ hφ h hγ hray
  · exact Or.inr (Or.inl fun γ hγ hray => B.r_monotoneOn_of_isCurve_ray κ hσ hσφ hφ h hγ hray)
  · exact Or.inr (Or.inr fun γ hγ hray => B.r_antitoneOn_of_isCurve_ray κ hσ hσφ hφ h hγ hray)

/-- **A closed causal curve of record inside one singular ray is constant** (N17 § 4, step 5). -/
theorem eq_of_isCurve_ray_of_closed (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {σ : S}
    (hσ : σ ∈ B.sing) {γ : ℝ → Susp S} (hγ : (B.kSuspStructure κ).IsCurve (KLe κ) γ)
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) (h01 : γ 0 = γ 1) :
    ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hr01 : ((γ 0).r : ℝ) = (γ 1).r := by rw [h01]
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, ((γ s).r : ℝ) = (γ 0).r → γ s = γ 0 := fun s hs e => by
    rw [(eq_mk_r_of_mem_suspCone_singleton (hray s hs)).2,
      (eq_mk_r_of_mem_suspCone_singleton (hray 0 h0)).2, NNReal.coe_inj.1 e]
  rcases B.r_monotoneOn_or_antitoneOn_of_isCurve_ray hB κ hσ with h | h | h
  · exact h γ hγ hray
  · intro s hs
    have a := h γ hγ hray h0 hs hs.1
    have b := h γ hγ hray hs h1 hs.2
    exact hr s hs (by simp only at a b; linarith)
  · intro s hs
    have a := h γ hγ hray h0 hs hs.1
    have b := h γ hγ hray hs h1 hs.2
    exact hr s hs (by simp only at a b; linarith)

/-- **No closed causal curve inside one singular ray** (CTCVertex's `IsClosedCurve`: closed, not
constant). -/
theorem not_isClosedCurve_ray (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {σ : S}
    (hσ : σ ∈ B.sing) {γ : ℝ → Susp S}
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    ¬ (B.kSuspStructure κ).IsClosedCurve (KLe κ) γ := by
  rintro ⟨hγ, h01, s₁, hs₁, s₂, hs₂, hne⟩
  have key := B.eq_of_isCurve_ray_of_closed hB κ hσ hγ hray h01
  exact hne ((key s₁ hs₁).trans (key s₂ hs₂).symm)

/-- **The same for the curves of record through interactions** (`IsClosedCurveV`, DEC-269 (c)). -/
theorem not_isClosedCurveV_ray (hB : IsLiftedSingularHSSurface S B) (κ : ℝ) {σ : S}
    (hσ : σ ∈ B.sing) {γ : ℝ → Susp S}
    (hray : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set S)) :
    ¬ (B.kSuspStructure κ).IsClosedCurveV (KLe κ) γ := fun h =>
  B.not_isClosedCurve_ray hB κ hσ hray h.isClosedCurve

end LiftedSingularHSStructure

end Ray

/-! ## 4. Instances -/

section Instances

/-- The curves of `e(𝔢(L))` are curves of `e(𝔢(L))` as a singular κ-structure (the identity is
a local model). -/
theorem isCurve_structure_of_model {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
    (Δ : C.DevData) {κ : ℝ} {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R)
    {γ : ℝ → Susp (BiSusp L)} (hγ : Δ.IsCurve κ R γ) :
    (Δ.liftedSusp.kSuspStructure κ).IsCurve R γ :=
  (Δ.liftedSusp.kSuspStructure κ).isCurve_of_model
    ((Δ.liftedSusp.kSuspStructure κ).isIso_refl) hR hγ (fun _ _ => trivial)

/-- **Instance (1): a time-like ray.** `L` elliptic of cone angle `π`, `p` the pole (`Q(p) < 0`),
`Σ = 𝔢(L)`: the radial curve `s ↦ [p̄, 1 + s]` is a causal curve of record of `e(𝔢(L))` at
`κ = −1`, inside the ray over the apex `p̄ ∈ 𝒮`, not constant and not closed; `poleDir p̄ = p` is
future causal, and `r` increases. -/
theorem exists_timelike_ray_radial :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : BiSusp L)
      (γ : ℝ → Susp (BiSusp L)), C.coneAngle = Real.pi ∧
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ σ ∈ Δ.liftedSusp.sing ∧
      Causal.Flat.IsFutureCausal (C.poleDir σ) ∧
      (Δ.liftedSusp.kSuspStructure (-1)).IsCurve (KLe (-1)) γ ∧
      (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set (BiSusp L))) ∧ γ 0 ≠ γ 1 ∧
      StrictMonoOn (fun s => ((γ s).r : ℝ)) (Icc 0 1) := by
  obtain ⟨L, _, C, hpt, hang⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpt ▸ minkQ_pole_neg
  have hN : BiSusp.north L ∈ Δ.liftedSusp.sing := Or.inl (by rw [BiSusp.north, BiSusp.ht_mk])
  have hdir : C.poleDir (BiSusp.north L) = (C.pt : 𝕄) := by
    rw [GammaLinkCircle.poleDir, BiSusp.north, BiSusp.ht_mk]; simp
  have hF : Causal.Flat.IsFutureCausal (C.poleDir (BiSusp.north L)) := by
    rw [hdir, hpt]
    exact ⟨by simp [HS.pole], (hpt ▸ hQ).le⟩
  set γ : ℝ → Susp (BiSusp L) := fun s => Susp.mk (BiSusp.north L, Real.toNNReal (1 + s))
  have hsing : ∀ s, γ s ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun s =>
    Or.inr ⟨(BiSusp.north L, Real.toNNReal (1 + s)), ⟨hN, trivial⟩, rfl⟩
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, ((γ s).r : ℝ) = 1 + s := fun s hs => by
    simp only [γ, Susp.r_mk]
    exact Real.coe_toNNReal _ (by linarith [hs.1])
  have hM : Δ.IsCurve (-1) (KLe (-1)) γ := by
    refine ⟨(Susp.continuous_mk.comp (continuous_const.prodMk
      (continuous_real_toNNReal.comp (continuous_const.add continuous_id)))).continuousOn,
      fun s _ hns => absurd (hsing s) hns, fun s _ _ => ?_⟩
    refine ⟨1, one_pos, fun s₁ hs₁ s₂ hs₂ h12 _ q₁ q₂ hq₁ hq₂ => ?_⟩
    have e₁ : q₁ = C.lineVal (-1) (γ s₁) := by
      rcases hq₁ with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd (hsing s₁) h
      · rfl
    have e₂ : q₂ = C.lineVal (-1) (γ s₂) := by
      rcases hq₂ with ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd (hsing s₂) h
      · rfl
    rw [e₁, e₂, C.lineVal_mk_pole, C.lineVal_mk_pole, hdir,
      Real.coe_toNNReal _ (by linarith [hs₁.2.1]), Real.coe_toNNReal _ (by linarith [hs₂.2.1])]
    exact kle_kStraight_smul (hdir ▸ hF) (by linarith)
      (by nlinarith [hs₁.2.1, hs₂.2.1])
  refine ⟨L, inferInstance, C, Δ, BiSusp.north L, γ, hang, hQ, hN, hF,
    isCurve_structure_of_model Δ (isKInvariant_kle (-1)) hM, fun s hs => ?_, fun h => ?_, ?_⟩
  · exact ⟨(BiSusp.north L, Real.toNNReal (1 + s)),
      ⟨rfl, Real.toNNReal_pos.2 (by linarith [hs.1])⟩, rfl⟩
  · have : ((γ 0).r : ℝ) = (γ 1).r := by rw [h]
    rw [hr 0 ⟨le_rfl, zero_le_one⟩, hr 1 ⟨zero_le_one, le_rfl⟩] at this
    norm_num at this
  · intro a ha b hb hab
    simp only [hr a ha, hr b hb]
    linarith

/-- **Instance (2): a space-like ray.** `L` Misner (`Q(p) > 0`), `Σ = 𝔢(L)`: at every `κ`, every
causal curve of record inside the ray over `p̄` is constant, and every constant curve of the ray
is one. -/
theorem exists_spacelike_ray_const :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (σ : BiSusp L),
      C.HasType .misner ∧ 0 < Causal.Flat.minkQ (C.pt : 𝕄) ∧ σ ∈ Δ.liftedSusp.sing ∧
      ∀ κ : ℝ, (∀ γ : ℝ → Susp (BiSusp L), (Δ.liftedSusp.kSuspStructure κ).IsCurve (KLe κ) γ →
          (∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ suspCone ({σ} : Set (BiSusp L))) →
            ∀ s ∈ Icc (0 : ℝ) 1, γ s = γ 0) ∧
        ∀ r : ℝ≥0, 0 < r →
          (Δ.liftedSusp.kSuspStructure κ).IsCurve (KLe κ) (fun _ => Susp.mk (σ, r)) := by
  obtain ⟨p, hp⟩ := HS.piece_nonempty (d := 2) (by norm_num) .deSitter
  obtain ⟨L, _, C, hCp, hC⟩ := (exists_hasType_listed.1 p hp).1
  obtain ⟨Δ⟩ := C.nonempty_devData
  haveI : Nonempty L := C.nonempty
  have hQ : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := by
    have : C.pt ∈ HS.piece 2 .deSitter := hCp ▸ hp
    exact this
  have hN : BiSusp.north L ∈ Δ.liftedSusp.sing := Or.inl (by rw [BiSusp.north, BiSusp.ht_mk])
  refine ⟨L, inferInstance, C, Δ, BiSusp.north L, hC, hQ, hN, fun κ => ⟨fun γ hγ hray =>
    Δ.liftedSusp.r_const_of_isCurve_ray κ hN (φ := OpenPartialHomeomorph.refl _) trivial
      Δ.liftedSusp.isLiftedIso_refl hQ hγ hray, fun r _ =>
    isCurve_structure_of_model Δ (isKInvariant_kle κ) (Δ.isCurve_const κ _)⟩⟩

end Instances

end GX
