import GX.BBS.LineProperTime
import GX.BBS.ParticleStructure

/-!
# BBS § 6, the chronal clause of the line development at `κ = −1`: a segment of a time-like singular line, parametrised by its proper time `θ` and read in `M` through a local model, is a chronal curve of `adsTimelikeCausality`

Target `T-bbs-s6-line-chronal` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label,
so nothing is marked; route `papers/bbs/NOTES-3+1.md` N32 § 1; DEC-213, DEC-214). On
`T-bbs-s6-line-proper-time` (`GX.BBS.LineProperTime`) and `T-bbs-s6-timelike-causality`
(`GX.BBS.TimelikeCausality`). Imports the strict `GX.BBS.LineProperTime` and
`GX.BBS.ParticleStructure` only. **0 `sorry`**, standard axioms only; no definition.

> (i) In ℝ^{1,2} at κ = −1, for e future unit time-like and 0 < b − a < π,
> KLt (−1) (cos a, sin a e) (cos b, sin b e); (ii) in the model e(𝔢(L)), Q(p) < 0, for
> s : ℝ → ℝ continuous on [a, b] with lineTheta p (s u) = u there, the curve
> u ↦ singLine L (s (a + (b − a) u)) is Δ.IsCurve (−1) (KLt (−1)); (iii) in M, for
> A : SingularKStructure (−1) M with hA : A.HasTimelikeLines and φ with
> A.IsIso (Δ.liftedSusp.kSuspStructure (−1)) φ, Q(p) < 0, and singLine L (s u) ∈ φ.target for
> u ∈ [a, b]: (A.adsTimelikeCausality hA).ChronalCurveOn ⊤ (fun u => φ.symm (singLine L (s u))) a b,
> and the same for adsParticleCausality.

## Main declarations

* **(i)** `GX.klt_cos_sin_iff`: for `e` future unit time-like (`0 < e₀`, `Q(e) = −1`; the unit
  vector `GX.lineUnit p` of `LineProperTime`), and **every** `a, b`,
  `KLt (−1) (cos a, sin a e) (cos b, sin b e) ↔ 0 < sin (b − a)`: the polar term is `cos (b − a)`,
  the tangent part `sin (b − a) · (−sin a, cos a e)`, of metric `−sin² (b − a)` and time
  `sin (b − a) e₀`. `GX.klt_cos_sin`: the target's form, `0 < b − a < π`.
* **(ii)** `GX.GammaLinkCircle.DevData.isCurve_singLine`: for `a < b` (no bound `b − a < π`: the
  clause is local), `s` continuous on `[a, b]` with `θ_p ∘ s = id` there, the curve
  `t ↦ singLine L (s (a + (b − a) t))` is a future time-like curve of `e(𝔢(L))`.
* **(iii)** `GX.SingularChartStructure.isCurve_singLine` (the model curve carried into `M` by
  `isCurve_of_model`), `GX.SingularChartStructure.chronalCurveOn_singLine` (in any open `W`
  containing the segment, `⊤` included: `…chronalCurveOn_top_singLine`), its endpoints
  `…lt_singLine` (`x ≪_W y`), and `…particle_chronalCurveOn_singLine`,
  `…particle_lt_singLine` for `adsParticleCausality`.
* **Instance.** `GX.exists_singLine_chronal`: a time-like `L` (`GX.exists_timelike_line_futpast`),
  `φ` the identity of `e(𝔢(L))`, the explicit parametrisation
  `s u = 2 tan (ε_p u / 2) / √(−Q(p))` on `[−1, 1]` (a segment through the vertex, `s 0 = 0`), a
  chronal curve of `adsTimelikeCausality` with distinct ends related by `lt ⊤`.

## Hypothesis checklist

| target | here |
|---|---|
| (i) `e` future unit time-like | ✓ `0 < e₀`, `Q(e) = −1` (`Q(e) < 0` follows) |
| (i) `0 < b − a < π` | ✓ `klt_cos_sin`; `klt_cos_sin_iff` for every `a, b`, iff `0 < sin (b − a)` |
| (ii) `Q(p) < 0`, `s` continuous on `[a, b]`, `θ_p ∘ s = id` on `[a, b]` | ✓ carried, `a < b` (a constant curve is never `KLt`) |
| (iii) `A.HasTimelikeLines`, `A.IsIso … φ`, `Q(p) < 0`, the segment in `φ.target` | ✓ carried; `hA` only types the Causality |
| (iii) `ChronalCurveOn ⊤ … a b` | ✓ for every open `W` containing the segment |
| (iii) the same for `adsParticleCausality` | ✓ |

## SCOPE (disclosed)

* **(a) No bound on `b − a`.** The hypothesis `θ_p ∘ s = id` on `[a, b]` forces
  `[a, b] ⊆ ]−π, π[` (`range_lineTheta`), so `b − a < 2π`; the window of the line clause is shrunk
  to parameter length `< π / (b − a)`, and no bound `b − a < π` is needed in (ii) and (iii).
* **(b) Not here.** The inverse `θ⁻¹` and the atlas of the line development
  (T-bbs-s6-line-atlas, `LineAtlas.lean`); this file defines nothing, and takes `s` as a
  hypothesis so that the two files share no definition.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The time-like geodesic through `p₀` in `X₋₁` -/

section Geodesic

/-- **(i) The chronal relation along the time-like geodesic `a ↦ (cos a, sin a e)`**, every
`a, b`: `KLt (−1)` holds iff `0 < sin (b − a)`. -/
theorem klt_cos_sin_iff {e : 𝕄} (he : 0 < e.1) (hq : Causal.Flat.minkQ e = -1) (a b : ℝ) :
    KLt (-1) ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos b, Real.sin b • e) ↔
      0 < Real.sin (b - a) := by
  have hB : Causal.Flat.minkB e e = -1 := by rw [← Causal.Flat.minkQ_eq_minkB]; exact hq
  obtain ⟨d, rfl⟩ : ∃ d, b = a + d := ⟨b - a, by ring⟩
  rw [add_sub_cancel_left]
  have hP : kPolar (-1) ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos (a + d), Real.sin (a + d) • e)
      = Real.cos d := by
    simp only [kPolar, Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, hB,
      Real.cos_add, Real.sin_add]
    linear_combination (Real.cos d) * (Real.sin_sq_add_cos_sq a)
  have hv : ((Real.cos (a + d), Real.sin (a + d) • e) : KAmb 2) -
      Real.cos d • ((Real.cos a, Real.sin a • e) : KAmb 2) =
      Real.sin d • ((-Real.sin a, Real.cos a • e) : KAmb 2) := by
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_sub, Prod.smul_fst, smul_eq_mul, Real.cos_add]; ring
    · simp only [Prod.snd_sub, Prod.smul_snd, smul_smul, Real.sin_add, ← sub_smul]
      congr 1; ring
  rw [KLt, hP, hv]
  have hM : kMetric (-1) (Real.sin d • ((-Real.sin a, Real.cos a • e) : KAmb 2)) =
      -Real.sin d ^ 2 := by
    simp only [kMetric, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, smul_smul,
      Causal.Flat.minkQ_smul, hq]
    linear_combination (-(Real.sin d) ^ 2) * (Real.sin_sq_add_cos_sq a)
  have hT : kTime (-1) ((Real.cos a, Real.sin a • e) : KAmb 2)
      (Real.sin d • ((-Real.sin a, Real.cos a • e) : KAmb 2)) = Real.sin d * e.1 := by
    simp only [kTime, if_pos (show (-1 : ℝ) ≤ 0 by norm_num), Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, Prod.smul_fst]
    linear_combination (Real.sin d * e.1) * (Real.sin_sq_add_cos_sq a)
  rw [hM, hT]
  constructor
  · rintro ⟨-, -, h⟩
    exact pos_of_mul_pos_left h he.le
  · intro h
    refine ⟨?_, by nlinarith, mul_pos h he⟩
    rcases (Real.neg_one_le_cos d).lt_or_eq with h1 | h1
    · exact h1
    · have := Real.sin_sq_add_cos_sq d
      rw [← h1] at this
      nlinarith

/-- **(i), the target's form**: `0 < b − a < π`. -/
theorem klt_cos_sin {e : 𝕄} (he : 0 < e.1) (hq : Causal.Flat.minkQ e = -1) {a b : ℝ}
    (hab : 0 < b - a) (hπ : b - a < Real.pi) :
    KLt (-1) ((Real.cos a, Real.sin a • e) : KAmb 2) (Real.cos b, Real.sin b • e) := by
  rw [klt_cos_sin_iff he hq]
  exact Real.sin_pos_of_pos_of_lt_pi hab hπ

end Geodesic

/-! ## 2. The segment in the model -/

section Model

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `t ↦ a + (b − a) t` maps `[0, 1]` into `[a, b]`. -/
private theorem affine_mem_Icc_of_lt {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc (0 : ℝ) 1) :
    a + (b - a) * t ∈ Icc a b :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

/-- **(ii) A segment of a time-like line of `e(𝔢(L))`, parametrised by its proper time, is a
future time-like curve of the model.** -/
theorem GammaLinkCircle.DevData.isCurve_singLine (Δ : C.DevData)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u) :
    haveI := C.nonempty
    Δ.IsCurve (-1) (KLt (-1)) (fun t => singLine L (s (a + (b - a) * t))) := by
  haveI := C.nonempty
  have hba : 0 < b - a := by linarith
  have hsing : ∀ x : ℝ, singLine L x ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun x => by
    rw [Δ.kSuspStructure_sing_eq]; exact mem_range_self x
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q, Δ.IsDevVal (-1) (singLine L (s (a + (b - a) * t))) q →
      q = (Real.cos (a + (b - a) * t), Real.sin (a + (b - a) * t) • lineUnit (C.pt : 𝕄)) := by
    intro t ht q hq
    rcases hq with ⟨hn, -⟩ | ⟨-, rfl⟩
    · exact absurd (hsing _) hn
    · rw [C.lineVal_singLine_neg_one hQ, hθ _ (affine_mem_Icc_of_lt hab ht)]
  have he := isFutureTimelike_lineUnit hQ
  refine ⟨(continuous_singLine L).comp_continuousOn (hs.comp (by fun_prop)
    fun t ht => affine_mem_Icc_of_lt hab ht), fun t _ hn => absurd (hsing _) hn,
    fun t _ _ => ⟨Real.pi / (2 * (b - a)), by positivity, fun t₁ h₁ t₂ h₂ h12 _ q₁ q₂ hq₁ hq₂ => ?_⟩⟩
  rw [hval t₁ h₁.2 q₁ hq₁, hval t₂ h₂.2 q₂ hq₂, klt_cos_sin_iff he.1.1 he.2]
  have hw : t₂ - t₁ < Real.pi / (b - a) := by
    have := h₁.1.1; have := h₂.1.2
    have : Real.pi / (2 * (b - a)) * 2 = Real.pi / (b - a) := by field_simp
    linarith
  have h1 : (b - a) * (t₂ - t₁) < Real.pi := by
    rw [lt_div_iff₀ hba] at hw; linarith
  apply Real.sin_pos_of_pos_of_lt_pi
  · nlinarith
  · linarith

end Model

/-! ## 3. The segment in a singular AdS spacetime -/

section Spacetime

variable {M : Type*} [TopologicalSpace M]
variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace SingularChartStructure

/-- **(iii), the curve**: the segment read in `M` through `φ` is a future time-like curve of `A`. -/
theorem isCurve_singLine {A : SingularKStructure (-1) M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target) :
    haveI := C.nonempty
    A.IsCurve (KLt (-1)) (fun t => φ.symm (singLine L (s (a + (b - a) * t)))) :=
  A.isCurve_of_model hφ (isKInvariant_klt _) (Δ.isCurve_singLine hQ hab hs hθ)
    fun _ ht => hT _ (affine_mem_Icc_of_lt hab ht)

/-- **(iii) The chronal clause**: the segment `u ↦ φ⁻¹ (singLine L (s u))`, `u ∈ [a, b]`, is a
chronal curve of `adsTimelikeCausality` in every open set `W` containing it. -/
theorem chronalCurveOn_singLine {A : SingularKStructure (-1) M} (hA : A.HasTimelikeLines)
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target)
    {W : TopologicalSpace.Opens M}
    (hW : haveI := C.nonempty; ∀ u ∈ Icc a b, φ.symm (singLine L (s u)) ∈ W) :
    haveI := C.nonempty
    (A.adsTimelikeCausality hA).ChronalCurveOn W (fun u => φ.symm (singLine L (s u))) a b := by
  haveI := C.nonempty
  have hba : 0 < b - a := by linarith
  have h0 := (isCurve_singLine hφ hQ hab hs hθ hT).curveOn_lt (W := W)
    fun t ht => hW _ (affine_mem_Icc_of_lt hab ht)
  have hk : 0 < 1 / (b - a) := by positivity
  have e0 : 1 / (b - a) * a + -a / (b - a) = 0 := by field_simp; ring
  have e1 : 1 / (b - a) * b + -a / (b - a) = 1 := by field_simp; ring
  have key : ∀ x y : ℝ, x = 0 → y = 1 → Causal.CurveOn (A.adsTimelikeCausality hA).lt W
      (fun t => φ.symm (singLine L (s (a + (b - a) * t)))) x y := by
    rintro x y rfl rfl; exact h0
  have h := Causal.CurveOn.comp_affine hk (key _ _ e0 e1)
  have hf : (fun t => (fun t => φ.symm (singLine L (s (a + (b - a) * t))))
      (1 / (b - a) * t + -a / (b - a))) = fun u => φ.symm (singLine L (s u)) := by
    funext u
    have hu : a + (b - a) * (1 / (b - a) * u + -a / (b - a)) = u := by field_simp; ring
    simp only [hu]
  rw [hf] at h
  exact h

/-- **(iii), the target's form** (`W = ⊤`). -/
theorem chronalCurveOn_top_singLine {A : SingularKStructure (-1) M} (hA : A.HasTimelikeLines)
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target) :
    haveI := C.nonempty
    (A.adsTimelikeCausality hA).ChronalCurveOn ⊤ (fun u => φ.symm (singLine L (s u))) a b := by
  exact chronalCurveOn_singLine hA hφ hQ hab hs hθ hT fun _ _ => trivial

/-- **The ends of the segment are chronologically related** in every open `W` containing it. -/
theorem lt_singLine {A : SingularKStructure (-1) M} (hA : A.HasTimelikeLines)
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target)
    {W : TopologicalSpace.Opens M}
    (hW : haveI := C.nonempty; ∀ u ∈ Icc a b, φ.symm (singLine L (s u)) ∈ W) :
    haveI := C.nonempty
    (A.adsTimelikeCausality hA).lt W (φ.symm (singLine L (s a))) (φ.symm (singLine L (s b))) := by
  haveI := C.nonempty
  refine Relation.TransGen.single ⟨_, isCurve_singLine hφ hQ hab hs hθ hT,
    fun _ ht => hW _ (affine_mem_Icc_of_lt hab ht), by simp, by simp⟩

/-- **(iii) for `adsParticleCausality`.** -/
theorem particle_chronalCurveOn_singLine {A : SingularKStructure (-1) M}
    (hA : A.IsParticleStructure)
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target)
    {W : TopologicalSpace.Opens M}
    (hW : haveI := C.nonempty; ∀ u ∈ Icc a b, φ.symm (singLine L (s u)) ∈ W) :
    haveI := C.nonempty
    (A.adsParticleCausality hA).ChronalCurveOn W (fun u => φ.symm (singLine L (s u))) a b := by
  exact chronalCurveOn_singLine hA.hasTimelikeLines hφ hQ hab hs hθ hT hW

/-- **The ends of the segment are chronologically related for `adsParticleCausality`.** -/
theorem particle_lt_singLine {A : SingularKStructure (-1) M} (hA : A.IsParticleStructure)
    {Δ : C.DevData} {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure (-1)) φ)
    (hQ : Causal.Flat.minkQ (C.pt : 𝕄) < 0) {s : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hs : ContinuousOn s (Icc a b)) (hθ : ∀ u ∈ Icc a b, lineTheta (C.pt : 𝕄) (s u) = u)
    (hT : haveI := C.nonempty; ∀ u ∈ Icc a b, singLine L (s u) ∈ φ.target)
    {W : TopologicalSpace.Opens M}
    (hW : haveI := C.nonempty; ∀ u ∈ Icc a b, φ.symm (singLine L (s u)) ∈ W) :
    haveI := C.nonempty
    (A.adsParticleCausality hA).lt W (φ.symm (singLine L (s a))) (φ.symm (singLine L (s b))) := by
  exact lt_singLine hA.hasTimelikeLines hφ hQ hab hs hθ hT hW

end SingularChartStructure

end Spacetime

/-! ## 4. Instance -/

/-- **Instance**: at a time-like `L`, `φ` the identity of `e(𝔢(L))` (a singular AdS spacetime
with time-like lines), the explicit parametrisation `s u = 2 tan (ε_p u / 2) / √(−Q(p))` on
`[−1, 1]` satisfies every hypothesis, passes through the vertex (`s 0 = 0`), and gives a chronal
curve of `adsTimelikeCausality` whose two distinct ends are related by `lt ⊤`. -/
theorem exists_singLine_chronal :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines) (s : ℝ → ℝ),
      Causal.Flat.minkQ (C.pt : 𝕄) < 0 ∧ ContinuousOn s (Icc (-1) 1) ∧
      (∀ u ∈ Icc (-1 : ℝ) 1, lineTheta (C.pt : 𝕄) (s u) = u) ∧ s 0 = 0 ∧
      haveI := C.nonempty
      ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA).ChronalCurveOn ⊤
        (fun u => (OpenPartialHomeomorph.refl (Susp (BiSusp L))).symm (singLine L (s u))) (-1) 1 ∧
      ((Δ.liftedSusp.kSuspStructure (-1)).adsTimelikeCausality hA).lt ⊤
        (singLine L (s (-1))) (singLine L (s 1)) ∧
      singLine L (s (-1)) ≠ singLine L (s 1) := by
  obtain ⟨L, tL, C, Δ, -, -, hQ, -⟩ := exists_timelike_line_futpast
  haveI := C.nonempty
  have hA : (Δ.liftedSusp.kSuspStructure (-1)).HasTimelikeLines := fun _ _ =>
    ⟨L, tL, C, Δ, OpenPartialHomeomorph.refl _, trivial,
      SingularChartStructure.isIso_refl _, hQ⟩
  set P : 𝕄 := (C.pt : 𝕄) with hPdef
  set r := √(-Causal.Flat.minkQ P) with hrdef
  have hr : 0 < r := Real.sqrt_pos.2 (by linarith)
  set s : ℝ → ℝ := fun u => 2 * Real.tan (timeSign P * u / 2) / r with hsdef
  have hε : ∀ u ∈ Icc (-1 : ℝ) 1, timeSign P * u / 2 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro u hu
    have h3 := Real.pi_gt_three
    rcases timeSign_eq_or P with h | h <;> rw [h] <;> constructor <;> linarith [hu.1, hu.2]
  have hs : ContinuousOn s (Icc (-1) 1) := by
    refine ContinuousOn.div_const (ContinuousOn.mul continuousOn_const ?_) _
    exact Real.continuousOn_tan_Ioo.comp (by fun_prop) hε
  have hθ : ∀ u ∈ Icc (-1 : ℝ) 1, lineTheta P (s u) = u := by
    intro u hu
    have h1 : s u * r / 2 = Real.tan (timeSign P * u / 2) := by
      simp only [hsdef]; field_simp
    rw [lineTheta, ← hrdef, h1, Real.arctan_tan (hε u hu).1 (hε u hu).2]
    linear_combination u * timeSign_mul_self P
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hφ := SingularChartStructure.isIso_refl (Δ.liftedSusp.kSuspStructure (-1))
  have hT : ∀ u ∈ Icc (-1 : ℝ) 1, singLine L (s u) ∈
      (OpenPartialHomeomorph.refl (Susp (BiSusp L))).target := fun _ _ => trivial
  refine ⟨L, tL, C, Δ, hA, s, hQ, hs, hθ, by simp [hsdef], ?_, ?_, ?_⟩
  · exact SingularChartStructure.chronalCurveOn_top_singLine hA hφ hQ hab hs hθ hT
  · have := SingularChartStructure.lt_singLine hA hφ hQ hab hs hθ hT (W := ⊤)
      (fun _ _ => trivial)
    simpa using this
  · intro h
    have := congrArg (lineTheta P) (singLine_injective L h)
    rw [hθ _ ⟨le_rfl, by norm_num⟩, hθ _ ⟨by norm_num, le_rfl⟩] at this
    norm_num at this

end GX
