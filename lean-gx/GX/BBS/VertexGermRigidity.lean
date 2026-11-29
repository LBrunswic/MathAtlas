import GX.BBS.FutPastLine
import GX.BBS.HSApexDegree
import GX.BBS.SingularLinesType

/-!
# Germ rigidity at the vertex of `e(𝔢(L))`: a vertex germ isomorphism develops as one `h ∈ G_κ`; off light-like lines `h = diag(1, B)`, radial segments go to radial segments, `B ρ B⁻¹ = ρ′^{±1}`, `B p = ±p′`

Target `T-bbs-vertex-germ-rigidity` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger label;
DEC-213 (widened: definitional choices), DEC-214 (every `κ`), DEC-252 (b) (`e(𝔢(L))` of record),
DEC-253 (b), DEC-254, DEC-261 (delegated: the readings of record (a) « vertex germ isomorphism »,
(b) « semisimple = `Q(p′) ≠ 0` or `ρ′ = 1` », (c) the covering `kPt`, `kDev`)). It supplies step (1) of the tagged `sorry` of
`GXScaffold.BBS.SingularLinesTypeOpen` (SCOPE (a)) and the germ independence `GX.BBS.FutPast`
SCOPE (b) asks for, off light-like lines. Imports the strict `GX.BBS.FutPastLine` and
`GX.BBS.HSApexDegree`. **0 `sorry`**, standard axioms only. No label is marked (there is none).

> Germ rigidity at the vertex, semisimple holonomy (time-like, space-like and regular lines),
> every κ: an isomorphism ψ of vertex germs of e(𝔢(L)), e(𝔢(L′)) (vertex to vertex) develops as
> one h ∈ G_κ, D′ ∘ ψ̃ = h ∘ D, with h ρ h⁻¹ = ρ′^{±1} and h p₀ = p₀; so h is a Lorentz element
> diag(1, B), ψ sends radial segments to radial segments and descends to the links, B p = ±p′.
> (the target's title, `roadmap/roadmap.toml`)

## Main declarations

* `GX.GammaLinkCircle.DevData.vertex_reading` — **one `h ∈ G_κ`**, every `κ`, every `L`, `L′`, no
  hypothesis on the type: a vertex germ isomorphism `ψ` lifts on `ℝ × ]0, π[ × ]0, δ[` (the
  covering `GX.GammaLinkCircle.DevData.kPt` of the punctured regular part, region `GX.vRegion`) to a
  continuous `Ψ` with `ψ ∘ π = π′ ∘ Ψ`, `D′ ∘ Ψ = h ∘ D` (`GX.GammaLinkCircle.DevData.kDev`,
  `(s, t, r) ↦ Ξ_κ(r (cos t p + sin t w(s)))`), `Ψ(s + 1, ·) = Ψ + (m, 0, 0)`, `h ρ = ρ′^m h`.
  Uniqueness of a local reading is the rigidity of `G_κ` on `X_κ`
  (`GX.kGroup_eq_of_eqOn`, through `GX.linearMap_eq_zero_of_kStraight`: `Ξ_κ` of an open set spans).
* `GX.GammaLinkCircle.DevData.vertex_reading_unit` — **`m = ±1`** (the reading of `ψ⁻¹` composed with
  that of `ψ` is a deck translation), so `h ρ h⁻¹ = ρ′^{±1}`.
* `GX.GammaLinkCircle.DevData.vertex_germ_rigidity` — **the rigidity**: if `Q(p′) ≠ 0` (`p′`
  time-like or space-like) or `ρ′ = 1`, then `h p₀ = p₀`, i.e. `h = diag(1, B)`, `B ∈ SO₀(1,2)`;
  `B ρ = ρ′^{±1} B`; `ρ = 1 ↔ ρ′ = 1`; `B • p = ±p′` in `HS²`; and radial segments go to radial
  segments (the `(s′, t′)` of `Ψ(s, t, r)` do not depend on `r`). The winding of the lifts is
  controlled by the invariants `GX.linkInv p′ = (x₀, ⟨p′, w⟩, Q(w))` of `diag(1, Γ_{p′})`
  (`GX.linkInv_eq_of_tendsto`), then by the fixed line of `ρ′^m` (`GX.eq_kBase_of_linkInv`).
* `GX.SingularChartStructure.IsSingLinePointVia.exists_conj_hol` — for the consumers: two links
  `𝔢(L)`, `𝔢(L′)` of one singular-line point, `L′` not light-like or of trivial holonomy, have
  holonomies conjugate up to inverse by a `B ∈ SO₀(1,2)` with `B p = ±p′`.
* Instances: `GX.vertex_germ_rigidity_hypotheses` (a Misner `L`, `Q(p) > 0`, the identity germ,
  every `κ`); `GX.vertex_germ_rigidity_flip`, non-identity: the flip germ `e(𝔢(L)) → e(𝔢(L⁻))`,
  `[σ, t] ↦ [σ, π − t]` (`isLiftedIso_flip`, `kSusp_isIso_congr`), at a Misner `L` (`p′ = −p`
  space-like), every `κ`: all hypotheses hold and `B` is in the case `B p = −p′`
  (`GX.GammaLinkCircle.DevData.flip_reading_axis`).

## Hypothesis checklist

| target | here |
|---|---|
| « every κ » | ✓ every `κ ∈ ℝ` (DEC-214) |
| « an isomorphism ψ of vertex germs of e(𝔢(L)), e(𝔢(L′)) (vertex to vertex) » | ✓ `ψ` an `IsIso` of the κ-suspensions of record (DEC-252 (b)) on an open set containing the vertex, the vertex to the vertex (reading DEC-261 (a), delegated); the reading needs only `x₀ ∈ O` |
| « develops as one h ∈ G_κ, D′ ∘ ψ̃ = h ∘ D » | ✓ `vertex_reading`, every type, every `L`, `L′` |
| « h ρ h⁻¹ = ρ′^{±1} » | ✓ `vertex_reading_unit`, every type |
| « semisimple holonomy (time-like, space-like and regular lines) » | ✓ `Q(p′) ≠ 0 ∨ ρ′ = 1` on the target (`ρ′ = 1` covers regular light-like lines), reading DEC-261 (b) (delegated); the source side by `ψ⁻¹` |
| « h p₀ = p₀; so h is diag(1, B) » | ✓ |
| « ψ sends radial segments to radial segments » | ✓ on the covering, near the vertex |
| « and descends to the links » | ✗ not formalized: SCOPE (a) |
| « B p = ±p′ » | ✓ in `HS²` |

## SCOPE (disclosed)

* **(a) Not here: the descended isomorphism of the links.** The descent itself is NOT proved. What
  is proved is only its input on the covering: « `(s′, t′)` of `Ψ(s, t, r)` is independent of `r` »
  and `h = diag(1, B)`. The induced map
  `L → L′` as an `IsIsoVia`/moved isomorphism of `(Γ_p, ℓ(p))`-circles (or of the apex germs of
  `𝔢(L)`, `𝔢(L′)`) is not built, nor is step (2) of `SingularLinesTypeOpen` (the type from an apex
  germ isomorphism). `SingularLinesTypeOpen` and `FutPast` are not edited
  (T-bbs-singular-lines-type-unique, T-bbs-futpast-converse).
* **(b) Light-like lines with non-trivial (parabolic) holonomy** are excluded by the hypothesis
  `Q(p′) ≠ 0 ∨ ρ′ = 1`: there `linkInv` and the fixed line only give `h p₀` on the developed null
  line (T-bbs-vertex-germ-rigidity-lightlike). The reading `vertex_reading` and `m = ±1` hold there.
* **(c) The hypothesis is put on the target `L′`**; the same statement on the source is the theorem
  applied to `ψ⁻¹` (`SingularChartStructure.IsIso.symm`). That the sign of `Q(p)` is a germ
  invariant is a consequence when `ρ ≠ 1` (`B p = ±p′`, `B` Lorentz) but is not stated.
* **(d) The planner's lead (a)** is followed with one change, written out here: the
  « good lifts » of FutPast are not needed; the projection of the lead is replaced by the invariants
  `(x₀, ⟨p′, w⟩, Q(w))`, which do not need an invariant complement and serve `κ = 0` as well.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Rigidity of `G_κ` on `X_κ` -/

section Rigidity

/-- The ratio `X(y)/M(y)` of the straightening profiles is injective. -/
theorem kStr_ratio_injective {y₁ y₂ : ℝ} (h : kStrX y₁ / kStrM y₁ = kStrX y₂ / kStrM y₂) :
    y₁ = y₂ := by
  have key : ∀ y : ℝ, (y ≤ 0 → kStrX y / kStrM y = √(1 - y)) ∧
      (0 < y → kStrX y / kStrM y = (4 - y) / 4) := fun y =>
    ⟨fun hy => by rw [kStrX_of_nonpos hy, kStrM_of_nonpos hy, div_one],
     fun hy => by
      rw [kStrX_of_pos hy, kStrM_of_pos hy]
      have : (4 + y) ≠ 0 := by positivity
      field_simp⟩
  have ge1 : ∀ y : ℝ, y ≤ 0 → 1 ≤ √(1 - y) := fun y hy => Real.one_le_sqrt.2 (by linarith)
  rcases le_or_gt y₁ 0 with h1 | h1 <;> rcases le_or_gt y₂ 0 with h2 | h2
  · rw [(key y₁).1 h1, (key y₂).1 h2] at h
    have := (Real.sqrt_inj (by linarith) (by linarith)).1 h
    linarith
  · rw [(key y₁).1 h1, (key y₂).2 h2] at h
    have := ge1 y₁ h1; linarith
  · rw [(key y₁).2 h1, (key y₂).1 h2] at h
    have := ge1 y₂ h2; linarith
  · rw [(key y₁).2 h1, (key y₂).2 h2] at h
    linarith

/-- A linear form on `ℝ^{1,2}` vanishes on a non-zero vector with no time component. -/
theorem exists_ne_zero_fst_eq_zero (lam : 𝕄 →ₗ[ℝ] ℝ) :
    ∃ z : 𝕄, z ≠ 0 ∧ z.1 = 0 ∧ lam z = 0 := by
  have hk := LinearMap.ker_ne_bot_of_finrank_lt (f := (LinearMap.fst ℝ ℝ _).prod lam) (by
    simp [Module.finrank_prod])
  obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).1 hk
  rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hz
  exact ⟨z, hz0, hz.1, hz.2⟩

/-- **A linear form vanishing on `Ξ_κ(B)`, `B` open and nonempty, is zero.** -/
theorem dual_eq_zero_of_kStraight {κ : ℝ} (ℓ : KAmb 2 →ₗ[ℝ] ℝ) {B : Set 𝕄}
    (hB : IsOpen B) (hne : B.Nonempty) (h : ∀ u ∈ B, ℓ (kStraight κ u) = 0) : ℓ = 0 := by
  set c := ℓ (1, 0)
  set lam : 𝕄 →ₗ[ℝ] ℝ := ℓ ∘ₗ LinearMap.inr ℝ ℝ 𝕄
  have hℓ : ∀ q : KAmb 2, ℓ q = c * q.1 + lam q.2 := fun q => by
    have : q = q.1 • ((1 : ℝ), (0 : 𝕄)) + ((0 : ℝ), q.2) := by ext <;> simp
    conv_lhs => rw [this]
    rw [map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hB' : ∀ u ∈ B, c * kStrX (κ * Causal.Flat.minkQ u) +
      kStrM (κ * Causal.Flat.minkQ u) * lam u = 0 := fun u hu => by
    have := h u hu
    rw [hℓ] at this
    simpa [kStraight, map_smul] using this
  have hlam : ∀ u ∈ B, lam u =
      -c * (kStrX (κ * Causal.Flat.minkQ u) / kStrM (κ * Causal.Flat.minkQ u)) :=
    fun u hu => by
      have hm := (kStrM_pos (κ * Causal.Flat.minkQ u)).ne'
      field_simp
      linarith [hB' u hu]
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hB u₀ hu₀
  by_cases hc : c = 0
  · have hlam0 : lam = 0 := by
      have hker : LinearMap.ker lam = ⊤ := by
        refine Submodule.eq_top_of_nonempty_interior' _ ⟨u₀, ?_⟩
        refine mem_interior.2 ⟨B, fun u hu => ?_, hB, hu₀⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker, hlam u hu, hc]; ring
      exact LinearMap.ker_eq_top.1 hker
    refine LinearMap.ext fun q => ?_
    have : lam q.2 = 0 := by rw [hlam0]; rfl
    rw [hℓ, hc, this]; simp
  · exfalso
    by_cases hκ : κ = 0
    · -- `lam = -c` on `B`, against homogeneity
      set τ := ε / (2 * (‖u₀‖ + 1))
      have hτ : 0 < τ := by positivity
      have hmem : (1 + τ) • u₀ ∈ B := by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos hτ]
        have h2 : τ * (2 * (‖u₀‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
        nlinarith [norm_nonneg u₀]
      have e1 := hlam u₀ hu₀
      have e2 := hlam _ hmem
      simp only [hκ, zero_mul] at e1 e2
      rw [map_smul, smul_eq_mul, e1] at e2
      have : τ * (-c * (kStrX 0 / kStrM 0)) = 0 := by linarith
      rw [kStrX_of_nonpos le_rfl, kStrM_of_nonpos le_rfl] at this
      simp at this
      exact hc (this.resolve_left hτ.ne')
    · obtain ⟨z, hz0, hz1, hzlam⟩ := exists_ne_zero_fst_eq_zero lam
      have hzpos : 0 < Causal.Flat.minkQ z := by
        have h2 : z.2 ≠ 0 := fun h2 => hz0 (Prod.ext hz1 h2)
        simp only [Causal.Flat.minkQ, hz1]
        have := norm_pos_iff.2 h2
        positivity
      set τ := ε / (2 * (‖z‖ + 1))
      have hτ : 0 < τ := by positivity
      have hmem : ∀ σ : ℝ, |σ| ≤ τ → u₀ + σ • z ∈ B := fun σ hσ => by
        refine hball ?_
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have h2 : τ * (2 * (‖z‖ + 1)) = ε := div_mul_cancel₀ ε (by positivity)
        nlinarith [norm_nonneg z, abs_nonneg σ]
      have hQ : ∀ σ : ℝ, |σ| ≤ τ → Causal.Flat.minkQ (u₀ + σ • z) = Causal.Flat.minkQ u₀ := by
        intro σ hσ
        have e1 := hlam u₀ hu₀
        have e2 := hlam _ (hmem σ hσ)
        rw [map_add, map_smul, hzlam, smul_zero, add_zero, e1] at e2
        have e3 := mul_left_cancel₀ (neg_ne_zero.2 hc) e2
        have := kStr_ratio_injective e3
        exact (mul_left_cancel₀ hκ this).symm
      have hexp : ∀ σ : ℝ, Causal.Flat.minkQ (u₀ + σ • z) = Causal.Flat.minkQ u₀ +
          2 * σ * Causal.Flat.minkB u₀ z + σ ^ 2 * Causal.Flat.minkQ z := by
        intro σ
        simp only [Causal.Flat.minkQ, Causal.Flat.minkB, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hz1, mul_zero, add_zero, neg_zero, zero_add]
        rw [norm_add_sq_real, norm_smul, inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      have h1 := hQ τ (by rw [abs_of_pos hτ])
      have h2 := hQ (-τ) (by rw [abs_neg, abs_of_pos hτ])
      rw [hexp] at h1 h2
      have : 2 * τ ^ 2 * Causal.Flat.minkQ z = 0 := by nlinarith
      have : τ ^ 2 * Causal.Flat.minkQ z > 0 := by positivity
      linarith

/-- **`Ξ_κ` of a nonempty open set spans `ℝ × ℝ^{1,2}`**: a linear map vanishing on it is
zero. -/
theorem linearMap_eq_zero_of_kStraight {κ : ℝ} (f : KAmb 2 →ₗ[ℝ] KAmb 2) {B : Set 𝕄}
    (hB : IsOpen B) (hne : B.Nonempty) (h : ∀ u ∈ B, f (kStraight κ u) = 0) : f = 0 := by
  refine LinearMap.ext fun q => ?_
  refine (Module.forall_dual_apply_eq_zero_iff ℝ (f q)).1 fun φ => ?_
  have := dual_eq_zero_of_kStraight (κ := κ) (φ ∘ₗ f) hB hne fun u hu => by
    rw [LinearMap.comp_apply, h u hu, map_zero]
  exact LinearMap.congr_fun this q


/-- **Rigidity of `G_κ` on `X_κ`**: two elements agreeing on an open set of `X_κ` meeting
`E_κ(p₀) = {x₀ > −1}` are equal. -/
theorem kGroup_eq_of_eqOn {κ : ℝ} {g g' : kGroup κ 2} {V : Set (kModel κ 2)} (hV : IsOpen V)
    {q : kModel κ 2} (hq : q ∈ V) (hqE : -1 < (q : KAmb 2).1)
    (h : ∀ q ∈ V, g • q = g' • q) : g = g' := by
  set j : 𝕄 → kModel κ 2 := fun u => ⟨kStraight κ u, (kStraight_mem_kE κ u).1⟩
  have hj : Continuous j := (continuous_kStraight κ).subtype_mk _
  have hq' : j (kStraightInv (q : KAmb 2)) = q :=
    Subtype.ext (kStraight_kStraightInv ⟨q.2, hqE⟩)
  have hf := linearMap_eq_zero_of_kStraight (κ := κ)
    (((g : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) -
      ((g' : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2))
    (hV.preimage hj) ⟨_, show j _ ∈ V by rw [hq']; exact hq⟩ fun u hu => by
      have := congrArg Subtype.val (h _ hu)
      simp only [LinearMap.sub_apply, LinearEquiv.coe_coe]
      exact sub_eq_zero.2 this
  apply Subtype.ext
  refine LinearEquiv.ext fun p => ?_
  have := LinearMap.congr_fun hf p
  simp only [LinearMap.sub_apply, LinearEquiv.coe_coe, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end Rigidity

/-! ## 2. The covering of the punctured regular part and its development -/

/-- The region `ℝ × ]0, π[ × ]0, δ[` of the covering of the punctured regular part of
`e(𝔢(L))` near its vertex. -/
def vRegion (δ : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {x | 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2 ∧ x.2.2 < δ}

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `Γ_p` acts on the arc vectors `cos t p + sin t w` through `w`. -/
theorem arcVec_gammaP (A : GammaP C.pt) (w : 𝕄) (t : ℝ) :
    arcVec C.pt (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) t =
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt w t) := by
  have hp : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt := A.2
  simp only [arcVec, map_add, map_smul, hp]

/-- `Ξ_κ(r (cos t p + sin t A w)) = diag(1, A) Ξ_κ(r (cos t p + sin t w))`, `A ∈ Γ_p`. -/
theorem kStraight_gammaP (κ : ℝ) (A : GammaP C.pt) (r : ℝ) (w : 𝕄) (t : ℝ) :
    kStraight κ (r • arcVec C.pt (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) t) =
      kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (r • arcVec C.pt w t)) := by
  rw [arcVec_gammaP, ← map_smul, kStraight_lorentz κ (A : Causal.Flat.lorentz 2).2]

/-- **A κ-cone chart of `e(𝔢(L))` on a lifted family**: near every parameter it sends
`[[E (ŝ x), τ x], ρ x]` to `diag(1, g) Ξ_κ(ρ (cos τ p + sin τ w(ŝ x)))` for one `g ∈ Γ_p`. -/
theorem eventually_kChart_lift {Δ : C.DevData} {κ : ℝ} {X : Type*} [TopologicalSpace X]
    {e : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas)
    {ŝ : X → ℝ} (hŝ : Continuous ŝ) {τ : X → Icc (0 : ℝ) Real.pi} {ρ : X → ℝ≥0} {x₀ : X}
    (h : Susp.mk (BiSusp.mk (Δ.E (ŝ x₀)) (τ x₀), ρ x₀) ∈ e.source) :
    ∃ g : GammaP C.pt, ∀ᶠ x in 𝓝 x₀, (e (Susp.mk (BiSusp.mk (Δ.E (ŝ x)) (τ x), ρ x)) : KAmb 2) =
      kLin ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (kStraight κ ((ρ x : ℝ) • arcVec C.pt (Δ.vlift (ŝ x)) (τ x))) := by
  obtain ⟨a, ⟨c, W, hW, hl, rfl⟩, rfl⟩ := he
  rw [LiftedChart.kConeChart_source] at h
  obtain ⟨q', ⟨hq1, hq2⟩, hq'⟩ := h
  have hqe := Susp.eq_of_mk_eq_of_pos hq' hq2
  rw [hqe] at hq1
  change BiSusp.mk (Δ.E (ŝ x₀)) (τ x₀) ∈ (suspChart c W hW).source at hq1
  rw [suspChart_source] at hq1
  obtain ⟨q, hq, hqx⟩ := hq1
  have hτq : (τ x₀ : ℝ) = q.2 := by
    have := congrArg BiSusp.ht hqx
    rw [BiSusp.ht_mk] at this
    exact this.symm.trans (by rfl)
  have hqe' := BiSusp.mk'_injOn_regSet ⟨trivial, hq.2⟩
    ⟨trivial, hτq ▸ hq.2.1, hτq ▸ hq.2.2⟩ hqx
  have hEx : Δ.E (ŝ x₀) ∈ c.source := by
    have := hq.1; rw [hqe'] at this; exact this
  obtain ⟨s₀, hs₀, A, hA⟩ := hl _ hEx
  obtain ⟨n, hn⟩ := Δ.periodic.fiber s₀ (ŝ x₀) hs₀
  refine ⟨A * Δ.hol ^ (-n), ?_⟩
  have ht : Tendsto (fun x => ŝ x + ((-n : ℤ) : ℝ)) (𝓝 x₀) (𝓝 s₀) := by
    have : ŝ x₀ + ((-n : ℤ) : ℝ) = s₀ := by rw [hn]; push_cast; ring
    rw [← this]
    exact ((hŝ.add continuous_const).tendsto x₀)
  filter_upwards [ht.eventually hA] with x h2
  have hW' : W (Δ.E (ŝ x)) = (((A * Δ.hol ^ (-n) : GammaP C.pt) : Causal.Flat.lorentz 2) :
      𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (ŝ x)) := by
    rw [← Δ.periodic.add_int (ŝ x) (-n), h2, Δ.vlift_add_int, gammaP_coe_mul_apply]
  rw [LiftedChart.kConeChart_mk]
  show kStraight κ ((ρ x : ℝ) • suspVec C.pt W (BiSusp.mk (Δ.E (ŝ x)) (τ x))) = _
  rw [suspVec_mk, hW', kStraight_gammaP]

/-- The point `[[E s, t], r]` of `e(𝔢(L))`. -/
def kPt (Δ : C.DevData) (x : ℝ × ℝ × ℝ) : Susp (BiSusp L) :=
  Susp.mk (BiSusp.mk (Δ.E x.1) (projIcc 0 Real.pi Real.pi_pos.le x.2.1), x.2.2.toNNReal)

/-- The development `(s, t, r) ↦ Ξ_κ(r (cos t p + sin t w(s)))`. -/
def kDev (Δ : C.DevData) (κ : ℝ) (x : ℝ × ℝ × ℝ) : KAmb 2 :=
  kStraight κ (x.2.2 • arcVec C.pt (Δ.vlift x.1) x.2.1)

/-- `(s, t, r) ↦ [[E s, t], r]` is continuous. -/
theorem continuous_kPt (Δ : C.DevData) : Continuous Δ.kPt :=
  Susp.continuous_mk.comp ((BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp continuous_fst).prodMk
      (continuous_projIcc.comp (continuous_fst.comp continuous_snd)))).prodMk
    (continuous_real_toNNReal.comp (continuous_snd.comp continuous_snd)))

/-- The radius of `[[E s, t], r]`. -/
theorem r_kPt (Δ : C.DevData) (x : ℝ × ℝ × ℝ) : (Δ.kPt x).r = x.2.2.toNNReal := rfl

/-- The deck translations `s ↦ s + n` fix the points. -/
theorem kPt_add_int (Δ : C.DevData) (n : ℤ) (x : ℝ × ℝ × ℝ) :
    Δ.kPt (x.1 + n, x.2) = Δ.kPt x := by
  simp only [kPt, Δ.periodic.add_int]

/-- The deck translations act on the development through the holonomy: `D(s + n, ·) = ρⁿ D`. -/
theorem kDev_add_int (Δ : C.DevData) (κ : ℝ) (n : ℤ) (x : ℝ × ℝ × ℝ) :
    Δ.kDev κ (x.1 + n, x.2) =
      kLin (((Δ.hol ^ n : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
  simp only [kDev]
  rw [Δ.vlift_add_int, kStraight_gammaP]

/-- The development lies in `E_κ(p₀)`. -/
theorem kDev_mem_kE (Δ : C.DevData) (κ : ℝ) (x : ℝ × ℝ × ℝ) : Δ.kDev κ x ∈ kE κ 2 :=
  kStraight_mem_kE κ _

/-- The points over `]0, π[ × ]0, ∞[` are regular. -/
theorem kPt_notMem_sing (Δ : C.DevData) (κ : ℝ) {x : ℝ × ℝ × ℝ} (ht0 : 0 < x.2.1)
    (htπ : x.2.1 < Real.pi) (hr : 0 < x.2.2) : Δ.kPt x ∉ (Δ.liftedSusp.kSuspStructure κ).sing := by
  show Δ.kPt x ∈ (Δ.liftedSusp.kSuspSing)ᶜ
  rw [LiftedSingularHSStructure.compl_kSuspSing]
  refine ⟨_, ⟨?_, ?_⟩, rfl⟩
  · show BiSusp.mk _ _ ∉ BiSusp.poles L
    rw [BiSusp.notMem_poles_iff, BiSusp.ht_mk, projIcc_of_mem _ ⟨ht0.le, htπ.le⟩]
    exact ⟨ht0, htπ⟩
  · show (0 : ℝ≥0) < x.2.2.toNNReal
    exact Real.toNNReal_pos.2 hr

/-- **The points `[[E s, t], r]` over an open set of `ℝ × ]0, π[ × ]0, ∞[` form an open set.** -/
theorem isOpen_image_kPt (Δ : C.DevData) {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U)
    (hU' : ∀ x ∈ U, 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2) : IsOpen (Δ.kPt '' U) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hx
  set I₁ := Metric.ball x.1 ε
  set I₂ := Metric.ball x.2.1 ε
  set I₃ := Metric.ball x.2.2 ε
  have hbox : ∀ a ∈ I₁, ∀ b ∈ I₂, ∀ c ∈ I₃, ((a, b, c) : ℝ × ℝ × ℝ) ∈ U := fun a ha b hb c hc => by
    refine hball ?_
    have e : Metric.ball x ε = I₁ ×ˢ (I₂ ×ˢ I₃) := by
      simp only [I₁, I₂, I₃, ball_prod_same]
    rw [e]
    exact ⟨ha, hb, hc⟩
  set T₂ : Set (Icc (0 : ℝ) Real.pi) := {t | (t : ℝ) ∈ I₂}
  set R₃ : Set ℝ≥0 := {r | (r : ℝ) ∈ I₃}
  have hT₂ : IsOpen T₂ := Metric.isOpen_ball.preimage continuous_subtype_val
  have hR₃ : IsOpen R₃ := Metric.isOpen_ball.preimage NNReal.continuous_coe
  set W : Set (Susp (BiSusp L)) :=
    Susp.mk '' ((BiSusp.mk' '' ((Δ.E '' I₁) ×ˢ T₂)) ×ˢ R₃)
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨⟨y, r⟩, ⟨⟨⟨σ, t⟩, ⟨⟨a, ha, rfl⟩, ht⟩, rfl⟩, hr⟩, rfl⟩
    refine ⟨(a, (t : ℝ), (r : ℝ)), hbox a ha _ ht _ hr, ?_⟩
    simp only [kPt, projIcc_val, Real.toNNReal_coe]
    rfl
  · refine Susp.isOpen_image_mk ((BiSusp.isOpen_image_mk'
      ((Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap
        _ Metric.isOpen_ball).prod hT₂) ?_).prod hR₃) ?_
    · rintro ⟨σ, t⟩ ⟨⟨a, ha, rfl⟩, ht⟩
      obtain ⟨h1, h2, -⟩ := hU' _ (hbox a ha _ ht x.2.2 (Metric.mem_ball_self hε))
      exact ⟨trivial, h1, h2⟩
    · rintro ⟨y, r⟩ ⟨-, hr⟩
      obtain ⟨-, -, h3⟩ :=
        hU' _ (hbox x.1 (Metric.mem_ball_self hε) x.2.1 (Metric.mem_ball_self hε) _ hr)
      exact h3
  · obtain ⟨h1, h2, h3⟩ := hU' x hx
    refine ⟨(BiSusp.mk' (Δ.E x.1, projIcc 0 Real.pi Real.pi_pos.le x.2.1), x.2.2.toNNReal),
      ⟨⟨_, ⟨⟨x.1, Metric.mem_ball_self hε, rfl⟩, ?_⟩, rfl⟩, ?_⟩, rfl⟩
    · show ((projIcc 0 Real.pi Real.pi_pos.le x.2.1 : Icc (0 : ℝ) Real.pi) : ℝ) ∈ I₂
      rw [projIcc_of_mem _ ⟨h1.le, h2.le⟩]
      exact Metric.mem_ball_self hε
    · show ((x.2.2.toNNReal : ℝ≥0) : ℝ) ∈ I₃
      rw [Real.coe_toNNReal _ h3.le]
      exact Metric.mem_ball_self hε

/-- `[[E s, t], r]` determines `E s`, `t`, `r` off the singular set. -/
theorem kPt_inj (Δ : C.DevData) {x y : ℝ × ℝ × ℝ} (hx : 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2)
    (hy : 0 < y.2.1 ∧ y.2.1 < Real.pi ∧ 0 < y.2.2) (h : Δ.kPt x = Δ.kPt y) :
    Δ.E x.1 = Δ.E y.1 ∧ x.2 = y.2 := by
  have h1 := Susp.eq_of_mk_eq_of_pos h (Real.toNNReal_pos.2 hx.2.2)
  have h2 := BiSusp.mk'_injOn_regSet
    ⟨trivial, by rw [projIcc_of_mem _ ⟨hx.1.le, hx.2.1.le⟩]; exact hx.1,
      by rw [projIcc_of_mem _ ⟨hx.1.le, hx.2.1.le⟩]; exact hx.2.1⟩
    ⟨trivial, by rw [projIcc_of_mem _ ⟨hy.1.le, hy.2.1.le⟩]; exact hy.1,
      by rw [projIcc_of_mem _ ⟨hy.1.le, hy.2.1.le⟩]; exact hy.2.1⟩ (congrArg Prod.fst h1)
  have h3 := congrArg Prod.snd h1
  have h4 := congrArg (fun t : Icc (0 : ℝ) Real.pi => (t : ℝ)) (congrArg Prod.snd h2)
  simp only [projIcc_of_mem _ ⟨hx.1.le, hx.2.1.le⟩, projIcc_of_mem _ ⟨hy.1.le, hy.2.1.le⟩] at h4
  refine ⟨congrArg Prod.fst h2, Prod.ext h4 ?_⟩
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) h3
  simpa [Real.coe_toNNReal _ hx.2.2.le, Real.coe_toNNReal _ hy.2.2.le] using this


/-- `[[E (s + 1), t], r] = [[E s, t], r]`. -/
theorem kPt_add_one (Δ : C.DevData) (x : ℝ × ℝ × ℝ) : Δ.kPt (x.1 + 1, x.2) = Δ.kPt x := by
  simp only [kPt, Δ.periodic.add_one]

/-- `D(s + 1, ·) = ρ D`. -/
theorem kDev_add_one (Δ : C.DevData) (κ : ℝ) (x : ℝ × ℝ × ℝ) :
    Δ.kDev κ (x.1 + 1, x.2) =
      kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
  simp only [kDev]
  rw [Δ.vlift_add_one, kStraight_gammaP]

/-- The chart value at `kPt x`, read through `eventually_kChart_lift`, is `kDev x`. -/
theorem kStraight_kPt_eq (Δ : C.DevData) (κ : ℝ) {x : ℝ × ℝ × ℝ} (ht0 : 0 ≤ x.2.1)
    (htπ : x.2.1 ≤ Real.pi) (hr : 0 ≤ x.2.2) :
    kStraight κ (((x.2.2.toNNReal : ℝ≥0) : ℝ) • arcVec C.pt (Δ.vlift x.1)
      ((projIcc 0 Real.pi Real.pi_pos.le x.2.1 : Icc (0 : ℝ) Real.pi) : ℝ)) = Δ.kDev κ x := by
  rw [Real.coe_toNNReal _ hr, projIcc_of_mem _ ⟨ht0, htπ⟩]
  rfl

/-- `diag(1, A⁻¹) diag(1, A) = 1`. -/
theorem kLin_gammaP_inv_apply {p : HS 2} (A : GammaP p) (q : KAmb 2) :
    kLin (((A⁻¹ : GammaP p) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) = q := by
  simp only [kLin_apply, gammaP_coe_inv_apply]

end GammaLinkCircle.DevData


/-! ## 4. Linear algebra behind `h p₀ = p₀` -/

section Fix

/-- A null vector orthogonal to a time-like vector is zero. -/
theorem eq_zero_of_minkB_eq_zero_of_timelike {p w : 𝕄} (hp : Causal.Flat.minkQ p < 0)
    (hB : Causal.Flat.minkB p w = 0) (hw : Causal.Flat.minkQ w = 0) : w = 0 := by
  simp only [Causal.Flat.minkQ, Causal.Flat.minkB] at hp hB hw
  have hcs := abs_real_inner_le_norm p.2 w.2
  have hi : inner ℝ p.2 w.2 = p.1 * w.1 := by linarith
  have h1 : (p.1 * w.1) ^ 2 ≤ ‖p.2‖ ^ 2 * ‖w.2‖ ^ 2 := by
    rw [← hi, ← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
  have hw2 : ‖w.2‖ ^ 2 = w.1 ^ 2 := by linarith
  rw [hw2] at h1
  have h0 : w.1 = 0 := by
    by_contra hne
    have : 0 < w.1 ^ 2 := by positivity
    nlinarith
  have h2 : w.2 = 0 := by
    rw [h0] at hw2
    simpa using hw2
  exact Prod.ext h0 h2

/-- The invariants `(x₀, ⟨p, w⟩, Q(w))` of `diag(1, Γ_p)`. -/
def linkInv (p : HS 2) (q : KAmb 2) : ℝ × ℝ × ℝ :=
  (q.1, Causal.Flat.minkB (p : 𝕄) q.2, Causal.Flat.minkQ q.2)

/-- The invariants are continuous. -/
theorem continuous_linkInv (p : HS 2) : Continuous (linkInv p) := by
  unfold linkInv Causal.Flat.minkB
  refine continuous_fst.prodMk
    (Continuous.prodMk ?_ (Causal.Flat.continuous_minkQ.comp continuous_snd))
  fun_prop

/-- **The invariants are `diag(1, Γ_p)`-invariant.** -/
theorem linkInv_kLin {p : HS 2} (A : GammaP p) (q : KAmb 2) :
    linkInv p (kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) = linkInv p q := by
  have hA := (A : Causal.Flat.lorentz 2).2
  have hp : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := A.2
  simp only [linkInv, kLin_apply, Causal.Flat.lorentz.minkQ_apply hA]
  congr 2
  conv_lhs => rw [← hp]
  exact Causal.Flat.minkB_map (fun v => Causal.Flat.lorentz.minkQ_apply hA v) _ _

/-- The invariants of `p₀`. -/
theorem linkInv_kBase (p : HS 2) : linkInv p (kBase 2) = (1, 0, 0) := by
  simp [linkInv, kBase, Causal.Flat.minkB]

/-- An element of `Γ_p` acting trivially through `diag(1, ·)` is `1`. -/
theorem gammaP_eq_one_of_kLin {p : HS 2} {A : GammaP p}
    (h : ∀ q : KAmb 2, kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q = q) : A = 1 := by
  refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
  exact congrArg Prod.snd (h (0, v))

/-- **The limit of the invariants**: if `diag(1, Aᵣ) Ξ_κ(uᵣ) → q` with `Aᵣ ∈ Γ_p`, `uᵣ → 0`, then
`q` has the invariants `(1, 0, 0)` of `p₀`. -/
theorem linkInv_eq_of_tendsto {κ : ℝ} {p : HS 2} {ι : Type*} {F : Filter ι} [F.NeBot]
    {A : ι → GammaP p} {u : ι → 𝕄} (hu : Tendsto u F (𝓝 0)) {q : KAmb 2}
    (hq : Tendsto (fun i => kLin ((A i : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (u i)))
      F (𝓝 q)) : linkInv p q = (1, 0, 0) := by
  have h1 := ((continuous_linkInv p).tendsto q).comp hq
  have h2 : Tendsto (fun i => linkInv p (kStraight κ (u i))) F (𝓝 (1, 0, 0)) := by
    have := (((continuous_linkInv p).comp (continuous_kStraight κ)).tendsto 0).comp hu
    simpa [Function.comp_def, linkInv_kBase] using this
  refine tendsto_nhds_unique h1 (h2.congr fun i => ?_)
  simp only [Function.comp_apply, linkInv_kLin]

/-- **`q = p₀` from its invariants**, at a time-like `p`, and at a space-like `p` for a `q`
fixed by a non-trivial element of `Γ_p`. -/
theorem eq_kBase_of_linkInv {p : HS 2} {q : KAmb 2} (hq : linkInv p q = (1, 0, 0))
    (hp : Causal.Flat.minkQ (p : 𝕄) < 0 ∨ (0 < Causal.Flat.minkQ (p : 𝕄) ∧ ∃ A : GammaP p, A ≠ 1 ∧
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q.2 = q.2)) : q = kBase 2 := by
  simp only [linkInv, Prod.mk.injEq] at hq
  obtain ⟨h1, h2, h3⟩ := hq
  have hw : q.2 = 0 := by
    rcases hp with hp | ⟨hp, A, hA1, hA⟩
    · exact eq_zero_of_minkB_eq_zero_of_timelike hp h2 h3
    · by_contra hne
      have hpd : p ∈ HS.piece 2 .deSitter := hp
      have ht : tpMk p q.2 = 0 := by
        by_contra ht
        exact hA1 (eq_one_of_apply_eq_self_of_deSitter hpd hA ht)
      obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff p).1 ht
      rw [hc, Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB] at h2
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 h2 with h | h
        · exact h
        · exact absurd h hp.ne'
      exact hne (by rw [hc, hc0, zero_smul])
  exact Prod.ext h1 hw


/-- At a non-light-like `p`, a vector fixed by an element `≠ 1` of `Γ_p` lies on `ℝ p`. -/
theorem exists_eq_smul_of_apply_eq_self {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) ≠ 0)
    {A : GammaP p} (hA : A ≠ 1) {v : 𝕄} (hv : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v) :
    ∃ c : ℝ, v = c • (p : 𝕄) := by
  refine (tpMk_eq_zero_iff p).1 ?_
  by_contra ht
  rcases hp.lt_or_gt with hneg | hpos
  · have := dirOf_gammaP p A ht
    rw [hv] at this
    exact GammaP.smul_ne_of_timelike hneg hA _ this.symm
  · exact hA (eq_one_of_apply_eq_self_of_deSitter (show p ∈ HS.piece 2 .deSitter from hpos) hv ht)

/-- `B p ∈ ℝ* p′` gives `B • p = ±p′` in `HS²`. -/
theorem smul_eq_or_eq_neg_of_apply {p p' : HS 2} {B : Causal.Flat.lorentz 2} {c : ℝ}
    (hc : (B : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = c • (p' : 𝕄)) : B • p = p' ∨ B • p = -p' := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hc
    exact raySphere_ne_zero p ((LinearEquiv.map_eq_zero_iff _).1 hc)
  have hcoe : ((B • p : HS 2) : 𝕄) = (|c|⁻¹ * c) • (p' : 𝕄) := by
    rw [coe_hs_smul, hc, norm_smul, norm_raySphere, mul_one, Real.norm_eq_abs, smul_smul]
  rcases hc0.lt_or_gt with hneg | hpos
  · right
    apply Subtype.ext
    rw [hcoe, coe_neg_sphere, abs_of_neg hneg, inv_neg, neg_mul, inv_mul_cancel₀ hc0, neg_smul,
      one_smul]
  · left
    apply Subtype.ext
    rw [hcoe, abs_of_pos hpos, inv_mul_cancel₀ hc0, one_smul]

end Fix

/-! ## 3. The reading of a vertex germ isomorphism -/

section Reading

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

/-- **The reading of a vertex germ isomorphism** (every `κ`, every `L`, `L′`). An isomorphism `ψ`
of a neighbourhood of the vertex of `e(𝔢(L))` into `e(𝔢(L′))`, vertex to vertex, lifts on the
covering `ℝ × ]0, π[ × ]0, δ[` of the punctured regular part to a continuous `Ψ` with
`ψ [[E s, t], r] = [[E′ s′, t′], r′]`, and the two developments differ by one `h ∈ G_κ`:
`D′ ∘ Ψ = h ∘ D`. The deck translation `s ↦ s + 1` goes to `s′ ↦ s′ + m`, and
`h ρ = ρ′^m h`. -/
theorem vertex_reading (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    ∃ δ > 0, ∃ (h : kGroup κ 2) (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      ContinuousOn Ψ (vRegion δ) ∧
      (∀ x ∈ vRegion δ, Δ.kPt x ∈ ψ.source ∧
        (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
        ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧
        Δ'.kDev κ (Ψ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) ∧
        Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2)) ∧
      ∀ q, (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) =
        kLin (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) := by
  -- 1. the region `ℝ × ]0, π[ × ]0, δ[`
  obtain ⟨ε, hε, hεU⟩ := Susp.exists_ball_subset_of_isOpen ψ.open_source hO hx₀
  set δ : ℝ := (ε : ℝ)
  have hδ : 0 < δ := NNReal.coe_pos.2 hε
  set R := vRegion δ with hR_def
  have hR : R = (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 Real.pi ∩
      (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 δ := by
    ext x; simp [R, vRegion, and_assoc]
  have hconv : Convex ℝ R := by
    rw [hR]; exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  set xb : ℝ × ℝ × ℝ := (0, Real.pi / 2, δ / 2)
  have hxb : xb ∈ R := by
    show 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ 0 < δ / 2 ∧ δ / 2 < δ
    exact ⟨by positivity, by linarith [Real.pi_pos], by positivity, by linarith⟩
  have hRo : IsOpen R := by
    rw [hR]
    exact (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _)).inter
      (isOpen_Ioo.preimage (LinearMap.continuous_of_finiteDimensional _))
  haveI := hconv.contractibleSpace ⟨xb, hxb⟩
  haveI : LocPathConnectedSpace R := hRo.locPathConnectedSpace
  have hsrc : ∀ x ∈ R, Δ.kPt x ∈ ψ.source := fun x hx => hεU (by
    show (Δ.kPt x).r < ε
    rw [r_kPt]
    exact (Real.toNNReal_lt_iff_lt_coe hx.2.2.1.le).2 hx.2.2.2)
  have hreg : ∀ x ∈ R, Δ.kPt x ∉ (Δ.liftedSusp.kSuspStructure κ).sing := fun x hx =>
    Δ.kPt_notMem_sing κ hx.1 hx.2.1 hx.2.2.1
  -- 2. the map `ψ ∘ π` on the region, and its lift to the covering of `e(𝔢(L′))`
  set M : R → Susp (BiSusp L) := fun x => Δ.kPt x
  have hMc : Continuous M := Δ.continuous_kPt.comp continuous_subtype_val
  set Z : R → Susp (BiSusp L') := fun x => ψ (M x)
  have hZc : Continuous Z := ψ.continuousOn.comp_continuous hMc fun x => hsrc x x.2
  have hZreg : ∀ x, Z x ∉ (Δ'.liftedSusp.kSuspStructure κ).sing := fun x h =>
    hreg x x.2 ((hψ.1 _ (hsrc x x.2)).1 h)
  have hZr : ∀ x, 0 < (Z x).r := fun x => Susp.notMem_O_iff.1 fun h => hZreg x (Or.inl h)
  set Zd : R → BiSusp L' := fun x => (Z x).dir
  have hZdc : Continuous Zd := continuous_iff_continuousAt.2 fun x =>
    (Susp.continuousAt_dir (hZr x)).comp hZc.continuousAt
  have hZd : ∀ x, Zd x ∉ BiSusp.poles L' := fun x hp =>
    hZreg x (Or.inr ⟨((Z x).dir, (Z x).r), ⟨hp, trivial⟩, Susp.mk_dir_r _⟩)
  obtain ⟨S', T', hS'c, hT'c, hT', hZe⟩ := Δ'.exists_lift_sheet hZdc hZd
  set Ψ₀ : R → ℝ × ℝ × ℝ := fun x => (S' x, (T' x : ℝ), ((Z x).r : ℝ))
  have hΨ₀c : Continuous Ψ₀ := hS'c.prodMk ((continuous_subtype_val.comp hT'c).prodMk
    (NNReal.continuous_coe.comp (Susp.continuous_r.comp hZc)))
  have hZ' : ∀ x, Z x = Susp.mk (BiSusp.mk (Δ'.E (S' x)) (T' x), (Z x).r) := fun x => by
    rw [← hZe x]; exact (Susp.mk_dir_r (Z x)).symm
  have hZΨ : ∀ x, Z x = Δ'.kPt (Ψ₀ x) := fun x => by
    rw [hZ' x]
    simp only [kPt, Ψ₀, projIcc_val, Real.toNNReal_coe]
  -- 3. the local readings
  have hdevA : ∀ x₁ : R, ∃ e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas, ∃ A : GammaP C.pt,
      M x₁ ∈ e.source ∧ ∀ᶠ x in 𝓝 x₁, M x ∈ e.source ∧
        (e (M x) : KAmb 2) = kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
    intro x₁
    obtain ⟨e, he, hxe⟩ := (Δ.liftedSusp.kSuspStructure κ).exists_chart (hreg x₁ x₁.2)
    obtain ⟨A, hA⟩ := eventually_kChart_lift (Δ := Δ) he
      (ŝ := fun x : R => (x : ℝ × ℝ × ℝ).1)
      (τ := fun x : R => projIcc 0 Real.pi Real.pi_pos.le (x : ℝ × ℝ × ℝ).2.1)
      (ρ := fun x : R => (x : ℝ × ℝ × ℝ).2.2.toNNReal) (x₀ := x₁)
      (continuous_fst.comp continuous_subtype_val) hxe
    refine ⟨e, he, A, hxe, (show ∀ᶠ x in 𝓝 x₁, M x ∈ e.source from
      hMc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)).and ?_⟩
    filter_upwards [hA] with x hx
    have hx' := x.2
    rw [← Δ.kStraight_kPt_eq κ hx'.1.le hx'.2.1.le hx'.2.2.1.le]
    exact hx
  have hloc : ∀ x₁ : R, ∃ g : kGroup κ 2, ∀ᶠ x in 𝓝 x₁,
      Δ'.kDev κ (Ψ₀ x) = (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) := by
    intro x₁
    obtain ⟨e, he, A, hxe, hA⟩ := hdevA x₁
    obtain ⟨e', he', hxe'⟩ := (Δ'.liftedSusp.kSuspStructure κ).exists_chart (hZreg x₁)
    obtain ⟨g₀, hg₀⟩ := hψ.2 (M x₁) (hsrc x₁ x₁.2) (hreg x₁ x₁.2) e he hxe e' he' hxe'
    obtain ⟨A', hA'⟩ := eventually_kChart_lift (Δ := Δ') he' (ŝ := S') (τ := T')
      (ρ := fun x => (Z x).r) (x₀ := x₁) hS'c (by rw [← hZ' x₁]; exact hxe')
    refine ⟨kLinGroup κ 2 ((A'⁻¹ : GammaP C'.pt) : Causal.Flat.lorentz 2) * g₀ *
      kLinGroup κ 2 ((A : GammaP C.pt) : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [hA, hA', hMc.continuousAt.eventually hg₀] with x h1 h2 h3
    rw [← hZ' x] at h2
    have h3' : (e' (Z x) : KAmb 2) = (g₀ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (e (M x) : KAmb 2) :=
      congrArg Subtype.val h3
    rw [h2, h1.2] at h3'
    show _ = kLin _ ((g₀ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (Δ.kDev κ x)))
    rw [← h3', kLin_gammaP_inv_apply]
    rfl
  -- 4. uniqueness of a reading
  have huniq : ∀ (x₁ : R) (g₁ g₂ : kGroup κ 2), (∀ᶠ x : R in 𝓝 x₁,
      (g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) = (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x)) →
      g₁ = g₂ := by
    intro x₁ g₁ g₂ hg
    obtain ⟨e, he, A, hxe, hA⟩ := hdevA x₁
    obtain ⟨N, hN, hNo, hx₁N⟩ := mem_nhds_iff.1 (hg.and hA)
    have hN'o : IsOpen (((↑) : R → ℝ × ℝ × ℝ) '' N) := hRo.isOpenMap_subtype_val _ hNo
    set W := Δ.kPt '' (((↑) : R → ℝ × ℝ × ℝ) '' N)
    have hWo : IsOpen W := Δ.isOpen_image_kPt hN'o (by
      rintro _ ⟨x, -, rfl⟩; exact ⟨x.2.1, x.2.2.1, x.2.2.2.1⟩)
    have hWs : W ⊆ e.source := by
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact (hN hx).2.1
    have hVo : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWo hWs
    set B := kLinGroup κ 2 ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2)
    have key : ∀ q ∈ e '' W, (g₁ * B) • q = (g₂ * B) • q := by
      rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
      obtain ⟨h1, -, h2⟩ := hN hx
      apply Subtype.ext
      show (g₁ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (e (M x) : KAmb 2)) =
        (g₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (e (M x) : KAmb 2))
      rw [h2, kLin_gammaP_inv_apply]; exact h1
    have hq : e (M x₁) ∈ e '' W := ⟨M x₁, ⟨_, ⟨x₁, hx₁N, rfl⟩, rfl⟩, rfl⟩
    have hqE : -1 < (e (M x₁) : KAmb 2).1 := by
      rw [hA.self_of_nhds.2, kLin_apply]; exact (Δ.kDev_mem_kE κ x₁).2
    exact mul_right_cancel (kGroup_eq_of_eqOn hVo hq hqE key)
  -- 5. one reading on the connected region
  obtain ⟨h, hh⟩ := hloc ⟨xb, hxb⟩
  have hglob : ∀ x : R, Δ'.kDev κ (Ψ₀ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) := by
    set U : Set R := {x | ∀ᶠ y in 𝓝 x,
      Δ'.kDev κ (Ψ₀ y) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ y)}
    have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun x hx => eventually_eventually_nhds.2 hx
    have hUc : IsClosed U := by
      refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_)
      obtain ⟨gx, hgx⟩ := hloc x
      filter_upwards [eventually_eventually_nhds.2 hgx] with y hy hyU
      apply hx
      have hyU' : ∀ᶠ z in 𝓝 y, Δ'.kDev κ (Ψ₀ z) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ z) := hyU
      have : gx = h := huniq y gx h (by filter_upwards [hy, hyU'] with z h1 h2; rw [← h1, ← h2])
      show ∀ᶠ y in 𝓝 x, _
      rw [← this]; exact hgx
    have hU : U = univ := IsClopen.eq_univ ⟨hUc, hUo⟩ ⟨⟨xb, hxb⟩, hh⟩
    intro x
    have hx : x ∈ U := hU ▸ trivial
    exact hx.self_of_nhds
  -- 6. the deck translation
  set T : R → R := fun x => ⟨((x : ℝ × ℝ × ℝ).1 + 1, (x : ℝ × ℝ × ℝ).2), x.2⟩
  have hTc : Continuous T := (((continuous_fst.comp continuous_subtype_val).add
    continuous_const).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have hZT : ∀ x, Z (T x) = Z x := fun x => by
    show ψ (Δ.kPt (_, _)) = ψ (Δ.kPt _)
    rw [Δ.kPt_add_one]
  have hST : ∀ x, Δ'.E (S' (T x)) = Δ'.E (S' x) ∧ T' (T x) = T' x := fun x => by
    have h1 : Zd (T x) = Zd x := by simp only [Zd, hZT]
    rw [hZe, hZe] at h1
    have h2 := BiSusp.mk'_injOn_regSet ⟨trivial, hT' (T x)⟩ ⟨trivial, hT' x⟩ h1
    exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩
  obtain ⟨m, hm⟩ := Δ'.periodic.fiber (S' ⟨xb, hxb⟩) (S' (T ⟨xb, hxb⟩)) (hST _).1.symm
  have heq := Δ'.periodic.isCoveringMap.eq_of_comp_eq (g₁ := fun x => S' (T x))
    (g₂ := fun x => S' x + m) (hS'c.comp hTc) (hS'c.add continuous_const)
    (funext fun x => by
      simp only [Function.comp_apply]
      rw [(hST x).1, Δ'.periodic.add_int]) ⟨xb, hxb⟩ hm
  have hΨT : ∀ x, Ψ₀ (T x) = ((Ψ₀ x).1 + m, (Ψ₀ x).2) := fun x => by
    have h1 : S' (T x) = S' x + m := congrFun heq x
    simp only [Ψ₀, hZT, (hST x).2, h1]
  -- 7. the equivariance `h ρ = ρ′^m h`
  have hequiv : h * kLinGroup κ 2 ((Δ.hol : GammaP C.pt) : Causal.Flat.lorentz 2) =
      kLinGroup κ 2 (((Δ'.hol ^ m : GammaP C'.pt)) : Causal.Flat.lorentz 2) * h := by
    refine huniq ⟨xb, hxb⟩ _ _ (Eventually.of_forall fun x => ?_)
    show (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin _ (Δ.kDev κ x)) =
      kLin _ ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x))
    rw [← Δ.kDev_add_one, ← hglob x]
    have e1 : Δ.kDev κ ((x : ℝ × ℝ × ℝ).1 + 1, (x : ℝ × ℝ × ℝ).2) = Δ.kDev κ (T x) := rfl
    rw [e1, ← hglob (T x), hΨT, Δ'.kDev_add_int]
  -- 8. assembly
  classical
  set Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => if hx : x ∈ R then Ψ₀ ⟨x, hx⟩ else 0 with hΨdef
  have hΨe : ∀ x (hx : x ∈ R), Ψ x = Ψ₀ ⟨x, hx⟩ := fun x hx => by
    show (if h : x ∈ R then Ψ₀ ⟨x, h⟩ else 0) = _
    rw [dif_pos hx]
  refine ⟨δ, hδ, h, m, Ψ, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_restrict]
    convert hΨ₀c using 1
    funext x
    rw [restrict_apply, hΨe x x.2]
  · intro x hx
    have hx1 : (x.1 + 1, x.2) ∈ R := hx
    rw [hΨe x hx, hΨe _ hx1]
    refine ⟨hsrc x hx, ⟨(hT' _).1, (hT' _).2, NNReal.coe_pos.2 (hZr _)⟩, hZΨ ⟨x, hx⟩,
      hglob ⟨x, hx⟩, ?_⟩
    exact hΨT ⟨x, hx⟩
  · intro q
    have := congrArg (fun g : kGroup κ 2 => (g : KAmb 2 ≃ₗ[ℝ] KAmb 2) q) hequiv
    exact this

/-- **The deck degree is `±1`**: in the reading of a vertex germ isomorphism, `m = ±1`, so
`h ρ h⁻¹ = ρ′^{±1}`. The reading of `ψ⁻¹` composed with that of `ψ` lifts the identity, hence is a
deck translation; comparing the shifts gives `m m₂ = 1`. -/
theorem vertex_reading_unit (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    ∃ δ > 0, ∃ (h : kGroup κ 2) (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      ContinuousOn Ψ (vRegion δ) ∧
      (∀ x ∈ vRegion δ, Δ.kPt x ∈ ψ.source ∧
        (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
        ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧
        Δ'.kDev κ (Ψ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) ∧
        Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2)) ∧
      (∀ q, (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) =
        kLin (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q)) ∧
      (m = 1 ∨ m = -1) := by
  obtain ⟨δ, hδ, h, m, Ψ, hΨc, hΨ, heq⟩ := vertex_reading κ Δ Δ' hx₀ hO hψ
  obtain ⟨δ₂, hδ₂, h₂, m₂, Ψ₂, hΨ₂c, hΨ₂, -⟩ :=
    vertex_reading κ Δ' Δ (ψ := ψ.symm) (ψ.map_source hx₀) hO' hψ.symm
  -- 1. near the vertex, `Ψ` lands in the region of `Ψ₂`
  obtain ⟨η, hη, hηU⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1
    ((ψ.continuousAt hx₀).preimage_mem_nhds ((Susp.isOpen_ball δ₂.toNNReal).mem_nhds
      (Susp.O_subset_ball (Real.toNNReal_pos.2 hδ₂) hO')))
  set δ₃ := min δ (η : ℝ)
  have hδ₃ : 0 < δ₃ := lt_min hδ (NNReal.coe_pos.2 hη)
  have hsub : ∀ x ∈ vRegion δ₃, x ∈ vRegion δ := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.trans_le (min_le_left _ _)⟩
  have hin : ∀ x ∈ vRegion δ₃, Ψ x ∈ vRegion δ₂ := fun x hx => by
    obtain ⟨-, ⟨h1, h2, h3⟩, hψe, -⟩ := hΨ x (hsub x hx)
    refine ⟨h1, h2, h3, ?_⟩
    have hb : Δ.kPt x ∈ Susp.ball η := by
      show (Δ.kPt x).r < η
      rw [r_kPt]
      exact (Real.toNNReal_lt_iff_lt_coe hx.2.2.1.le).2 (hx.2.2.2.trans_le (min_le_right _ _))
    have := hηU hb
    simp only [mem_preimage, Susp.ball, mem_setOf_eq, hψe, r_kPt] at this
    exact (Real.toNNReal_lt_toNNReal_iff hδ₂).1 this
  -- 2. `Ψ₂ ∘ Ψ` lifts the identity: a deck translation `s ↦ s + k`
  have hid : ∀ x ∈ vRegion δ₃, Δ.kPt (Ψ₂ (Ψ x)) = Δ.kPt x := fun x hx => by
    obtain ⟨hs, -, hψe, -⟩ := hΨ x (hsub x hx)
    obtain ⟨-, -, hψe₂, -⟩ := hΨ₂ _ (hin x hx)
    rw [← hψe₂, ← hψe, ψ.left_inv hs]
  set R₃ := vRegion δ₃
  have hR₃ : R₃ = (LinearMap.fst ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 Real.pi ∩
      (LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)) ⁻¹' Ioo 0 δ₃ := by
    ext x; simp [R₃, vRegion, and_assoc]
  have hconv : Convex ℝ R₃ := by
    rw [hR₃]; exact ((convex_Ioo _ _).linear_preimage _).inter ((convex_Ioo _ _).linear_preimage _)
  set xb : ℝ × ℝ × ℝ := (0, Real.pi / 2, δ₃ / 2)
  have hxb : xb ∈ R₃ := by
    show 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ 0 < δ₃ / 2 ∧ δ₃ / 2 < δ₃
    exact ⟨by positivity, by linarith [Real.pi_pos], by positivity, by linarith⟩
  haveI := hconv.contractibleSpace ⟨xb, hxb⟩
  have hcomp : ContinuousOn (fun x => (Ψ₂ (Ψ x)).1) R₃ :=
    continuous_fst.comp_continuousOn (hΨ₂c.comp (hΨc.mono hsub) hin)
  have hreg₂ : ∀ x ∈ R₃, 0 < (Ψ₂ (Ψ x)).2.1 ∧ (Ψ₂ (Ψ x)).2.1 < Real.pi ∧ 0 < (Ψ₂ (Ψ x)).2.2 :=
    fun x hx => (hΨ₂ _ (hin x hx)).2.1
  have hE : ∀ x ∈ R₃, Δ.E (Ψ₂ (Ψ x)).1 = Δ.E x.1 ∧ (Ψ₂ (Ψ x)).2 = x.2 := fun x hx =>
    Δ.kPt_inj (hreg₂ x hx) ⟨hx.1, hx.2.1, hx.2.2.1⟩ (hid x hx)
  obtain ⟨k, hk⟩ := Δ.periodic.fiber xb.1 (Ψ₂ (Ψ xb)).1 (hE xb hxb).1.symm
  have hkeq := Δ.periodic.isCoveringMap.eq_of_comp_eq (A := R₃)
    (g₁ := fun x => (Ψ₂ (Ψ x)).1) (g₂ := fun x => (x : ℝ × ℝ × ℝ).1 + k)
    (continuousOn_iff_continuous_restrict.1 hcomp)
    ((continuous_fst.comp continuous_subtype_val).add continuous_const)
    (funext fun x => by
      simp only [Function.comp_apply]
      rw [(hE x x.2).1, Δ.periodic.add_int]) ⟨xb, hxb⟩ hk
  have hdeck : ∀ x ∈ R₃, (Ψ₂ (Ψ x)).1 = x.1 + k := fun x hx => congrFun hkeq ⟨x, hx⟩
  -- 3. comparing the shifts: `m m₂ = 1`
  have hmm : m₂ * m = 1 := by
    have hx1 : ((xb.1 + 1, xb.2) : ℝ × ℝ × ℝ) ∈ R₃ := hxb
    obtain ⟨-, -, -, -, hsh⟩ := hΨ xb (hsub xb hxb)
    have e1 := hdeck _ hx1
    rw [hsh] at e1
    set y := Ψ xb
    have hy : y ∈ vRegion δ₂ := hin xb hxb
    set χ : ℝ → ℝ := fun s => (Ψ₂ (s, y.2)).1
    have hχ : ∀ s, χ (s + 1) = χ s + m₂ := fun s => by
      have := (hΨ₂ (s, y.2) ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩).2.2.2.2
      exact congrArg Prod.fst this
    have e2 := add_int_of_add_one hχ m y.1
    have e3 : χ (y.1 + m) = (Ψ₂ (y.1 + m, y.2)).1 := rfl
    have e4 : χ y.1 = xb.1 + k := hdeck xb hxb
    rw [← e3, e2, e4] at e1
    have : ((m₂ * m : ℤ) : ℝ) = 1 := by push_cast; linarith
    exact_mod_cast this
  refine ⟨δ, hδ, h, m, Ψ, hΨc, hΨ, heq, ?_⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmm with ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl h1
  · exact Or.inr h1

/-- **Radial segments go to radial segments** once the reading is `diag(1, B)`: along
`r ↦ (s, t, r)` the coordinates `(s′, t′)` of `Ψ` are constant, so `ψ` maps the radial segment over
`[E s, t]` into the radial segment over `[E′ s′, t′]`. -/
theorem radial_const_of_reading (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {δ : ℝ}
    {B : Causal.Flat.lorentz 2} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x))
    {s t : ℝ} (ht0 : 0 < t) (htπ : t < Real.pi) {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Ioo 0 δ)
    (hr₂ : r₂ ∈ Ioo 0 δ) :
    (Ψ (s, t, r₂)).1 = (Ψ (s, t, r₁)).1 ∧ (Ψ (s, t, r₂)).2.1 = (Ψ (s, t, r₁)).2.1 := by
  set X := Ioo 0 δ
  have hmem : ∀ r : X, ((s, t, (r : ℝ)) : ℝ × ℝ × ℝ) ∈ vRegion δ := fun r =>
    ⟨ht0, htπ, r.2.1, r.2.2⟩
  set γ : X → ℝ × ℝ × ℝ := fun r => Ψ (s, t, r)
  have hγc : Continuous γ := hΨc.comp_continuous
    (continuous_const.prodMk (continuous_const.prodMk continuous_subtype_val)) hmem
  set S'' : X → ℝ := fun r => (γ r).1
  have hS''c : Continuous S'' := continuous_fst.comp hγc
  have hτ : ∀ r : X, (γ r).2.1 ∈ Icc (0 : ℝ) Real.pi := fun r =>
    ⟨(hΨ _ (hmem r)).1.1.le, (hΨ _ (hmem r)).1.2.1.le⟩
  set τ : X → Icc (0 : ℝ) Real.pi := fun r => ⟨(γ r).2.1, hτ r⟩
  have hτc : Continuous τ := (continuous_fst.comp (continuous_snd.comp hγc)).subtype_mk _
  set a : 𝕄 := arcVec C.pt (Δ.vlift s) t
  -- the direction of `ψ` along the segment is constant
  have hP : ∀ r : X, arcPt C'.pt (Δ'.vlift (S'' r)) (τ r) =
      rayNormalize C'.pt ((B : 𝕄 ≃ₗ[ℝ] 𝕄) a) := fun r => by
    obtain ⟨⟨-, -, hR⟩, hd⟩ := hΨ _ (hmem r)
    have hd' := congrArg kStraightInv hd
    simp only [kDev] at hd'
    rw [← kStraight_lorentz κ B.2, kStraightInv_kStraight, kStraightInv_kStraight, map_smul] at hd'
    have ha' : arcVec C'.pt (Δ'.vlift (S'' r)) (τ r) ≠ 0 :=
      arcVec_ne_zero C'.pt (Δ'.tpMk_vlift_ne _) _
    have hBa : (B : 𝕄 ≃ₗ[ℝ] 𝕄) a ≠ 0 :=
      (LinearEquiv.map_ne_zero_iff _).2 (arcVec_ne_zero C.pt (Δ.tpMk_vlift_ne _) _)
    show rayNormalize C'.pt (arcVec C'.pt (Δ'.vlift (S'' r)) (τ r)) = _
    rw [← rayNormalize_smul_of_pos _ ha' hR, ← rayNormalize_smul_of_pos _ hBa r.2.1]
    exact congrArg (rayNormalize C'.pt) hd'
  -- so the point `[E′ s′, t′]` of `𝔢(L′)` is locally constant, hence constant
  set Y : X → BiSusp L' := fun r => BiSusp.mk (Δ'.E (S'' r)) (τ r)
  have hYc : Continuous Y := BiSusp.continuous_mk'.comp
    ((Δ'.periodic.isCoveringMap.continuous.comp hS''c).prodMk hτc)
  have hYreg : ∀ r, Y r ∉ BiSusp.poles L' := fun r =>
    BiSusp.notMem_poles_iff.2 ⟨(hΨ _ (hmem r)).1.1, (hΨ _ (hmem r)).1.2.1⟩
  have hlc : IsLocallyConstant Y := (IsLocallyConstant.iff_eventually_eq Y).2 fun r₀ => by
    obtain ⟨e, he, hxe⟩ := Δ'.suspStructure.exists_chart (hYreg r₀)
    obtain ⟨g, hg⟩ := eventually_chart_lift' (Δ := Δ') he hS''c (τ := τ) (x₀ := r₀)
      (hΨ _ (hmem r₀)).1.1 (hΨ _ (hmem r₀)).1.2.1 hxe
    filter_upwards [hg, hYc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)]
      with r h1 h2
    refine e.injOn h2 hxe ?_
    show e (Y r) = e (Y r₀)
    rw [h1, hg.self_of_nhds, hP r, hP r₀]
  haveI : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.1 isPreconnected_Ioo
  have hYeq : ∀ r, Y r = Y ⟨r₁, hr₁⟩ := fun r => hlc.apply_eq_of_preconnectedSpace _ _
  have hYinj : ∀ r, Δ'.E (S'' r) = Δ'.E (S'' ⟨r₁, hr₁⟩) ∧ τ r = τ ⟨r₁, hr₁⟩ := fun r => by
    have h := BiSusp.mk'_injOn_regSet ⟨trivial, (hΨ _ (hmem r)).1.1, (hΨ _ (hmem r)).1.2.1⟩
      ⟨trivial, (hΨ _ (hmem _)).1.1, (hΨ _ (hmem _)).1.2.1⟩ (hYeq r)
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have hS : S'' = fun _ => S'' ⟨r₁, hr₁⟩ :=
    Δ'.periodic.isCoveringMap.eq_of_comp_eq hS''c continuous_const
      (funext fun r => (hYinj r).1) ⟨r₁, hr₁⟩ rfl
  exact ⟨congrFun hS ⟨r₂, hr₂⟩, congrArg Subtype.val (hYinj ⟨r₂, hr₂⟩).2⟩

/-- **The axis goes to the axis, trivial holonomy**: when `ρ′ = 1` and the reading is
`diag(1, B)`, `B p = ±p′`. The singular point `[p̄, r₀]` goes to a point `[±p̄′, ρ]` of the
singular line of `e(𝔢(L′))` (`ψ` is injective and sends the vertex to the vertex), and the
developments along `t ↦ (0, t, r₀)`, `t → 0⁺`, converge to `Ξ_κ(r₀ B p)` and `Ξ_κ(±ρ p′)`: the
lift is bounded because `w′` is periodic. -/
theorem axis_of_reading_trivial (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hhol' : Δ'.hol = 1) {δ : ℝ} (hδ : 0 < δ) {B : Causal.Flat.lorentz 2}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧ Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x)) :
    B • C.pt = C'.pt ∨ B • C.pt = -C'.pt := by
  -- 1. a point `y = [p̄, r₀]` of the singular line and its image `[z, ρ]`, `z` a pole
  obtain ⟨η, hη, hηU⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 (ψ.open_source.mem_nhds hx₀)
  set r₀ := min δ (η : ℝ) / 2
  have hm0 : 0 < min δ (η : ℝ) := lt_min hδ (NNReal.coe_pos.2 hη)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀δ : r₀ < δ := by have := min_le_left δ (η : ℝ); simp only [r₀]; linarith
  have hr₀η : r₀ < η := by have := min_le_right δ (η : ℝ); simp only [r₀]; linarith
  set g : ℝ → ℝ × ℝ × ℝ := fun t => (0, t, r₀)
  have hgc : Continuous g := continuous_const.prodMk (continuous_id.prodMk continuous_const)
  set y := Δ.kPt (g 0)
  have hys : y ∈ ψ.source := hηU (by
    show (Δ.kPt _).r < η
    rw [r_kPt]; exact (Real.toNNReal_lt_iff_lt_coe hr₀.le).2 hr₀η)
  have hysing : y ∈ (Δ.liftedSusp.kSuspStructure κ).sing := by
    refine Or.inr ⟨(BiSusp.mk (Δ.E 0) (projIcc 0 Real.pi Real.pi_pos.le 0), r₀.toNNReal),
      ⟨Or.inl ?_, trivial⟩, rfl⟩
    rw [BiSusp.ht_mk, projIcc_left]
  have hψy := (hψ.1 y hys).2 hysing
  have hψyO : ψ y ∉ (Susp.O : Set (Susp (BiSusp L'))) := fun h => by
    have hyx := ψ.injOn hys hx₀ (Susp.eq_of_mem_O h hO')
    have hr : y.r = 0 := by rw [hyx]; exact hO
    rw [r_kPt] at hr
    exact (Real.toNNReal_pos.2 hr₀).ne' hr
  obtain ⟨⟨z, ρ⟩, ⟨hz, -⟩, hzy⟩ := hψy.resolve_left hψyO
  have hρ : 0 < ρ := by
    have := Susp.notMem_O_iff.1 hψyO
    rw [← hzy] at this; exact this
  -- 2. along `t ↦ (0, t, r₀)`, `t → 0⁺`
  have hgR : ∀ᶠ t in 𝓝[>] (0 : ℝ), g t ∈ vRegion δ := by
    filter_upwards [Ioo_mem_nhdsGT Real.pi_pos] with t ht
    exact ⟨ht.1, ht.2, hr₀, hr₀δ⟩
  have hgy : Tendsto (fun t => Δ.kPt (g t)) (𝓝[>] 0) (𝓝 y) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((Δ.continuous_kPt.comp hgc).tendsto 0)
  have hψg : Tendsto (fun t => ψ (Δ.kPt (g t))) (𝓝[>] 0) (𝓝 (ψ y)) :=
    (ψ.continuousAt hys).tendsto.comp hgy
  have hR : Tendsto (fun t => (Ψ (g t)).2.2) (𝓝[>] 0) (𝓝 (ρ : ℝ)) := by
    have h1 := ((NNReal.continuous_coe.comp Susp.continuous_r).tendsto _).comp hψg
    have e1 : (((ψ y).r : ℝ≥0) : ℝ) = ρ := by rw [← hzy]; rfl
    rw [Function.comp_apply, e1] at h1
    refine h1.congr' ?_
    filter_upwards [hgR] with t ht
    obtain ⟨⟨-, -, hpos⟩, hψe, -⟩ := hΨ _ ht
    simp only [Function.comp_apply]
    rw [hψe, r_kPt, Real.coe_toNNReal _ hpos.le]
  have hT : Tendsto (fun t => (Ψ (g t)).2.1) (𝓝[>] 0) (𝓝 (BiSusp.ht z)) := by
    have hd : ContinuousAt (fun w : Susp (BiSusp L') => BiSusp.ht w.dir) (ψ y) :=
      BiSusp.continuous_ht.continuousAt.comp (Susp.continuousAt_dir (Susp.notMem_O_iff.1 hψyO))
    have h1 := hd.tendsto.comp hψg
    have e1 : BiSusp.ht (ψ y).dir = BiSusp.ht z := by
      rw [← hzy, Susp.dir_mk_of_pos (q := (z, ρ)) hρ]
    rw [e1] at h1
    refine h1.congr' ?_
    filter_upwards [hgR] with t ht
    obtain ⟨⟨h1, h2, hpos⟩, hψe, -⟩ := hΨ _ ht
    simp only [Function.comp_apply]
    rw [hψe, kPt, Susp.dir_mk_of_pos (Real.toNNReal_pos.2 hpos), BiSusp.ht_mk,
      projIcc_of_mem _ ⟨h1.le, h2.le⟩]
  have hzpole : Real.sin (BiSusp.ht z) = 0 := by
    rcases hz with h | h <;> rw [h]
    · exact Real.sin_zero
    · exact Real.sin_pi
  -- 3. the developments
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Δ'.continuous_vlift.continuousOn (s := Icc (0 : ℝ) 1))
  set v : ℝ → 𝕄 := fun t => Δ'.vlift (Int.fract (Ψ (g t)).1)
  have hv : ∀ t, ‖v t‖ ≤ K := fun t => hK _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  set u : ℝ → 𝕄 := fun t => (Ψ (g t)).2.2 • arcVec C'.pt (v t) (Ψ (g t)).2.1
  have hF : ∀ t, Δ'.kDev κ (Ψ (g t)) = kStraight κ (u t) := fun t => by
    have := Δ'.kDev_add_int κ ⌊(Ψ (g t)).1⌋ (Int.fract (Ψ (g t)).1, (Ψ (g t)).2)
    rw [Int.fract_add_floor, hhol', one_zpow] at this
    rw [this]; rfl
  have hu : Tendsto u (𝓝[>] 0) (𝓝 (((ρ : ℝ) * Real.cos (BiSusp.ht z)) • (C'.pt : 𝕄))) := by
    have e : ∀ t, u t = ((Ψ (g t)).2.2 * Real.cos (Ψ (g t)).2.1) • (C'.pt : 𝕄) +
        ((Ψ (g t)).2.2 * Real.sin (Ψ (g t)).2.1) • v t := fun t => by
      simp only [u, arcVec, smul_add, smul_smul]
    rw [show u = fun t => ((Ψ (g t)).2.2 * Real.cos (Ψ (g t)).2.1) • (C'.pt : 𝕄) +
        ((Ψ (g t)).2.2 * Real.sin (Ψ (g t)).2.1) • v t from funext e]
    rw [show (((ρ : ℝ) * Real.cos (BiSusp.ht z)) • (C'.pt : 𝕄)) =
      (((ρ : ℝ) * Real.cos (BiSusp.ht z)) • (C'.pt : 𝕄)) + 0 by rw [add_zero]]
    refine Tendsto.add ((hR.mul (Real.continuous_cos.continuousAt.tendsto.comp hT)).smul_const _) ?_
    refine squeeze_zero_norm (a := fun t => |(Ψ (g t)).2.2 * Real.sin (Ψ (g t)).2.1| * K)
      (fun t => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hv t) (abs_nonneg _)
    · have := ((hR.mul (Real.continuous_sin.continuousAt.tendsto.comp hT)).abs).mul_const K
      rw [hzpole, mul_zero, abs_zero, zero_mul] at this
      exact this
  have hD : Tendsto (fun t => kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ (g t))) (𝓝[>] 0)
      (𝓝 (kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (r₀ • (C.pt : 𝕄))))) := by
    have hc : Continuous fun t => kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ (g t)) := by
      refine (LinearMap.continuous_of_finiteDimensional
        ((kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)).comp
        ((continuous_kStraight κ).comp (continuous_const.smul ?_))
      unfold arcVec
      exact (Real.continuous_cos.comp (continuous_fst.comp (continuous_snd.comp hgc))).smul
        continuous_const |>.add ((Real.continuous_sin.comp
          (continuous_fst.comp (continuous_snd.comp hgc))).smul
          (Δ.continuous_vlift.comp (continuous_fst.comp hgc)))
    have e0 : kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ (g 0)) =
        kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (r₀ • (C.pt : 𝕄))) := by
      simp [kDev, g, arcVec]
    rw [← e0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  have hlim := tendsto_nhds_unique hD ((((continuous_kStraight κ).tendsto _).comp hu).congr' (by
    filter_upwards [hgR] with t ht
    simp only [Function.comp_apply]
    rw [← hF, (hΨ _ ht).2.2]))
  rw [← kStraight_lorentz κ B.2] at hlim
  have h2 := congrArg kStraightInv hlim
  rw [kStraightInv_kStraight, kStraightInv_kStraight, map_smul] at h2
  have hc : (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) =
      (r₀⁻¹ * ((ρ : ℝ) * Real.cos (BiSusp.ht z))) • (C'.pt : 𝕄) := by
    rw [mul_smul, ← h2, smul_smul, inv_mul_cancel₀ hr₀.ne', one_smul]
  exact smul_eq_or_eq_neg_of_apply hc

/-- **Germ rigidity at the vertex, semisimple holonomy** (every `κ`): if moreover `p′` is not
light-like (`ρ′` trivial, elliptic or hyperbolic) or `ρ′ = 1`, the reading `h` of
`vertex_reading` fixes `p₀`: `h = diag(1, B)` with `B ∈ SO₀(1,2)`, `D′ ∘ Ψ = diag(1, B) ∘ D`, and
`B ρ = ρ′^m B`. -/
theorem vertex_germ_rigidity (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    ∃ δ > 0, ∃ (B : Causal.Flat.lorentz 2) (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      ContinuousOn Ψ (vRegion δ) ∧
      (∀ x ∈ vRegion δ, Δ.kPt x ∈ ψ.source ∧
        (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
        ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧
        Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) ∧
        Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2)) ∧
      (∀ v, (B : 𝕄 ≃ₗ[ℝ] 𝕄) (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) =
        (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((B : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ∧
      (m = 1 ∨ m = -1) ∧ (Δ.hol = 1 ↔ Δ'.hol = 1) ∧
      (B • C.pt = C'.pt ∨ B • C.pt = -C'.pt) ∧
      (∀ x ∈ vRegion δ, ∀ r ∈ Ioo 0 δ,
        (Ψ (x.1, x.2.1, r)).1 = (Ψ x).1 ∧ (Ψ (x.1, x.2.1, r)).2.1 = (Ψ x).2.1) := by
  obtain ⟨δ, hδ, h, m, Ψ, hΨc, hΨ, heq, hm⟩ := vertex_reading_unit κ Δ Δ' hx₀ hO hO' hψ
  -- `ρ = 1 ↔ ρ′ = 1`
  have hhol_iff : Δ.hol = 1 ↔ Δ'.hol = 1 := by
    constructor
    · intro hhol
      obtain ⟨-, -, h₂, m₂, -, -, -, heq₂⟩ := vertex_reading κ Δ' Δ (ψ := ψ.symm)
        (ψ.map_source hx₀) hO' hψ.symm
      refine gammaP_eq_one_of_kLin fun q => ?_
      have := heq₂ q
      rw [hhol, one_zpow] at this
      exact (h₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective this
    · intro hhol
      refine gammaP_eq_one_of_kLin fun q => ?_
      have := heq q
      rw [hhol, one_zpow] at this
      exact (h : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective this
  -- 1. the radial segment over `(0, π/2)`
  set f : ℝ → ℝ × ℝ × ℝ := fun r => (0, Real.pi / 2, r)
  have hfR : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ vRegion δ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    show 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ 0 < r ∧ r < δ
    exact ⟨by positivity, by linarith [Real.pi_pos], hr.1, hr.2⟩
  have hfc : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hlim1 : Tendsto (fun r => (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f r))) (𝓝[>] 0)
      (𝓝 ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2))) := by
    have hc : Continuous fun r : ℝ => (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f r)) :=
      (LinearMap.continuous_of_finiteDimensional
        ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)).comp
        ((continuous_kStraight κ).comp (continuous_id.smul (continuous_const (y :=
          arcVec C.pt (Δ.vlift 0) (Real.pi / 2)))))
    have e0 : (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f 0)) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) := by
      simp [kDev, f]
    rw [← e0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
  -- 2. `r′ → 0`: `ψ` sends the vertex to the vertex
  have hR'lim : Tendsto (fun r => (Ψ (f r)).2.2) (𝓝[>] 0) (𝓝 0) := by
    have hk : Tendsto (fun r => Δ.kPt (f r)) (𝓝[>] 0) (𝓝 x₀) := by
      have e0 : Δ.kPt (f 0) = x₀ := Susp.eq_of_mem_O (by
        show (Δ.kPt (f 0)).r = 0
        rw [r_kPt]; simp [f]) hO
      rw [← e0]
      exact tendsto_nhdsWithin_of_tendsto_nhds ((Δ.continuous_kPt.comp hfc).tendsto 0)
    have hψl := (ψ.continuousAt hx₀).tendsto.comp hk
    have hr := ((NNReal.continuous_coe.comp Susp.continuous_r).tendsto _).comp hψl
    have e1 : (((ψ x₀).r : ℝ≥0) : ℝ) = 0 := by
      rw [show (ψ x₀).r = 0 from hO']; rfl
    rw [Function.comp_apply, e1] at hr
    refine hr.congr' ?_
    filter_upwards [hfR] with r hr
    obtain ⟨-, ⟨-, -, hpos⟩, hψe, -⟩ := hΨ _ hr
    simp only [Function.comp_apply]
    rw [hψe, r_kPt, Real.coe_toNNReal _ hpos.le]
  -- 3. the developed values, a fundamental domain and the holonomy powers
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (Δ'.continuous_vlift.continuousOn (s := Icc (0 : ℝ) 1))
  set u : ℝ → 𝕄 := fun r => (Ψ (f r)).2.2 •
    arcVec C'.pt (Δ'.vlift (Int.fract (Ψ (f r)).1)) (Ψ (f r)).2.1
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm (a := fun r => |(Ψ (f r)).2.2| * (‖(C'.pt : 𝕄)‖ + K))
      (fun r => ?_) ?_
    · simp only [u, norm_smul, Real.norm_eq_abs]
      gcongr
      have hb := hK (Int.fract (Ψ (f r)).1) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      unfold arcVec
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)).trans hb
    · have := (hR'lim.abs).mul_const (‖(C'.pt : 𝕄)‖ + K)
      simpa using this
  set A : ℝ → GammaP C'.pt := fun r => Δ'.hol ^ ⌊(Ψ (f r)).1⌋
  have hF : ∀ r, Δ'.kDev κ (Ψ (f r)) =
      kLin ((A r : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (u r)) := fun r => by
    have := Δ'.kDev_add_int κ ⌊(Ψ (f r)).1⌋ (Int.fract (Ψ (f r)).1, (Ψ (f r)).2)
    rw [Int.fract_add_floor] at this
    exact this
  have hlim : Tendsto (fun r => kLin ((A r : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (kStraight κ (u r))) (𝓝[>] 0) (𝓝 ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2))) := by
    refine hlim1.congr' ?_
    filter_upwards [hfR] with r hr
    rw [← hF, (hΨ _ hr).2.2.2.1]
  -- 4. `h p₀ = p₀`
  have hbdd : Δ'.hol = 1 → (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := fun hhol => by
    have e : ∀ r, kLin ((A r : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ (u r)) =
        kStraight κ (u r) := fun r => by
      simp only [A, hhol, one_zpow]; rfl
    refine tendsto_nhds_unique hlim ?_
    simp_rw [e]
    have := ((continuous_kStraight κ).tendsto 0).comp hu
    rw [kStraight_zero] at this
    exact this
  have hinv := linkInv_eq_of_tendsto hu hlim
  have hfix : (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
    rcases hp' with hp' | hhol
    · rcases hp'.lt_or_gt with hneg | hpos
      · exact eq_kBase_of_linkInv hinv (Or.inl hneg)
      · by_cases hm1 : Δ'.hol ^ m = 1
        · -- then `ρ = 1`, and by the reading of `ψ⁻¹`, `ρ′ = 1`
          refine hbdd ?_
          have hhol : Δ.hol = 1 := gammaP_eq_one_of_kLin fun q => by
            have := heq q
            rw [hm1] at this
            exact (h : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective this
          obtain ⟨-, -, h₂, m₂, -, -, -, heq₂⟩ := vertex_reading κ Δ' Δ (ψ := ψ.symm)
            (ψ.map_source hx₀) hO' hψ.symm
          refine gammaP_eq_one_of_kLin fun q => ?_
          have := heq₂ q
          rw [hhol, one_zpow] at this
          exact (h₂ : KAmb 2 ≃ₗ[ℝ] KAmb 2).injective this
        · refine eq_kBase_of_linkInv hinv (Or.inr ⟨hpos, Δ'.hol ^ m, hm1, ?_⟩)
          have := heq (kBase 2)
          rw [kLin_kBase] at this
          exact (congrArg Prod.snd this).symm
    · exact hbdd hhol
  -- 5. `h = diag(1, B)`
  obtain ⟨B, hB, hhB⟩ := exists_kLin_of_mem_kStab (κ := κ) (mem_kStab_iff.2 ⟨h.2, hfix⟩)
  have hΨB : ∀ x ∈ vRegion δ, Δ.kPt x ∈ ψ.source ∧
      (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧ Δ'.kDev κ (Ψ x) = kLin B (Δ.kDev κ x) ∧
      Ψ (x.1 + 1, x.2) = ((Ψ x).1 + m, (Ψ x).2) := fun x hx => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hΨ x hx
    exact ⟨h1, h2, h3, by rw [h4, hhB], h5⟩
  have hBeq : ∀ v, B (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) =
      (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (B v) := fun v => by
    have := congrArg Prod.snd (heq (0, v))
    rw [hhB] at this
    simpa [kLin_apply] using this
  refine ⟨δ, hδ, ⟨B, hB⟩, m, Ψ, hΨc, hΨB, hBeq, hm, hhol_iff, ?_, fun x hx r hr => ?_⟩
  · by_cases hhol1 : Δ.hol = 1
    · exact axis_of_reading_trivial κ Δ Δ' hx₀ hO hO' hψ (hhol_iff.1 hhol1) hδ (B := ⟨B, hB⟩)
        fun x hx => ⟨(hΨB x hx).2.1, (hΨB x hx).2.2.1, (hΨB x hx).2.2.2.1⟩
    have hhol : Δ.hol ≠ 1 := hhol1
    -- the axis of `ρ` goes to the axis of `ρ′`
    have hm1 : Δ'.hol ^ m ≠ 1 := fun hm1 => hhol (by
      refine Subtype.ext (Subtype.ext (LinearEquiv.ext fun v => ?_))
      have := hBeq v
      rw [hm1] at this
      exact B.injective this)
    have hp'0 : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 := by
      rcases hp' with hp' | hp'
      · exact hp'
      · exact absurd (by rw [hp', one_zpow]) hm1
    have hfixp : (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (B (C.pt : 𝕄)) = B (C.pt : 𝕄) := by
      rw [← hBeq]
      exact congrArg B Δ.hol.2
    obtain ⟨c, hc⟩ := exists_eq_smul_of_apply_eq_self hp'0 hm1 hfixp
    exact smul_eq_or_eq_neg_of_apply (B := ⟨B, hB⟩) hc
  · exact radial_const_of_reading κ Δ Δ' (B := ⟨B, hB⟩) hΨc
      (fun y hy => ⟨(hΨB y hy).2.1, (hΨB y hy).2.2.2.1⟩)
      hx.1 hx.2.1 ⟨hx.2.2.1, hx.2.2.2⟩ hr


/-- **The flip germ is in the `B p = −p′` case.** For the flip `e(𝔢(L)) → e(𝔢(L⁻))`,
`[σ, t] ↦ [σ, π − t]` (`p′ = −p`), any reading `diag(1, B)` on a region `ℝ × ]0, π[ × ]0, δ[` has
`B p = p = −p′`: along `t ↦ (0, t, r)` the lift is `(n, π − t, r)` with one `n ∈ ℤ`, and the two
developments differ by `ρ′ⁿ ∈ Γ_{−p} = Γ_p`; `t = π/2` and `t = π/4` give `B w(0) = ρ′ⁿ w(0)` and
`B p = p`. -/
theorem flip_reading_axis (κ : ℝ) (Δ : C.DevData) {δ : ℝ} (hδ : 0 < δ)
    {B : Causal.Flat.lorentz 2} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      suspCongr (BiSusp.flip (S := L)) (Δ.kPt x) = Δ.antipode.kPt (Ψ x) ∧
      Δ.antipode.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x)) :
    B • C.pt = -C.antipode.pt := by
  set r := δ / 2
  have hr : 0 < r := by positivity
  have hrδ : r < δ := by simp only [r]; linarith
  set X : ℝ → ℝ × ℝ × ℝ := fun t => (0, t, r)
  have hXR : ∀ t ∈ Ioo 0 Real.pi, X t ∈ vRegion δ := fun t ht => ⟨ht.1, ht.2, hr, hrδ⟩
  have hpt : ∀ t ∈ Ioo 0 Real.pi, Δ.E (Ψ (X t)).1 = Δ.E 0 ∧ (Ψ (X t)).2 = (Real.pi - t, r) :=
    fun t ht => by
      obtain ⟨h1, h2, -⟩ := hΨ _ (hXR t ht)
      have e : suspCongr (BiSusp.flip (S := L)) (Δ.kPt (X t)) =
          Δ.antipode.kPt (0, Real.pi - t, r) := by
        show Susp.mk (BiSusp.flip (BiSusp.mk (Δ.E 0) _), _) =
          Susp.mk (BiSusp.mk (Δ.E 0) _, _)
        rw [BiSusp.flip_mk]
        congr 3
        apply Subtype.ext
        rw [coe_iccFlip, projIcc_of_mem _ ⟨ht.1.le, ht.2.le⟩,
          projIcc_of_mem _ ⟨by linarith [ht.2], by linarith [ht.1]⟩]
      rw [h2] at e
      have := Δ.antipode.kPt_inj h1 ⟨by linarith [ht.2], by linarith [ht.1], hr⟩ e
      exact this
  -- one integer `n`
  have hπ2 : Real.pi / 2 ∈ Ioo 0 Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hg := Δ.periodic.isCoveringMap.eqOn_of_comp_eqOn (s := Ioo 0 Real.pi)
    (g₁ := fun t => (Ψ (X t)).1) (g₂ := fun _ => (Ψ (X (Real.pi / 2))).1) isPreconnected_Ioo
    (continuous_fst.comp_continuousOn (hΨc.comp
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn hXR))
    continuousOn_const (fun t ht => by
      simp only [Function.comp_apply]
      rw [(hpt t ht).1, (hpt _ hπ2).1]) hπ2 rfl
  obtain ⟨n, hn⟩ := Δ.periodic.fiber 0 (Ψ (X (Real.pi / 2))).1 (hpt _ hπ2).1.symm
  rw [zero_add] at hn
  set A : 𝕄 ≃ₗ[ℝ] 𝕄 :=
    (((Δ.antipode.hol ^ n : GammaP C.antipode.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  have hAp : A (C.pt : 𝕄) = C.pt := by
    have h := ((Δ.antipode.hol ^ n : GammaP C.antipode.pt)).2
    change A (((-C.pt : HS 2)) : 𝕄) = ((-C.pt : HS 2) : 𝕄) at h
    rw [coe_neg_sphere, map_neg, neg_inj] at h
    exact h
  have key : ∀ t ∈ Ioo 0 Real.pi,
      A (arcVec C.pt (Δ.vlift 0) t) = (B : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift 0) t) := by
    intro t ht
    have hΨe : Ψ (X t) = (((0 : ℝ), Real.pi - t, r).1 + n, ((0 : ℝ), Real.pi - t, r).2) := by
      refine Prod.ext ?_ (hpt t ht).2
      have := hg ht
      simp only at this
      rw [this, hn]; simp
    have hd := (hΨ _ (hXR t ht)).2.2
    rw [hΨe, Δ.antipode.kDev_add_int] at hd
    have e2 : Δ.antipode.kDev κ (0, Real.pi - t, r) = Δ.kDev κ (X t) := by
      simp only [kDev, X]
      congr 2
      show arcVec (-C.pt) (Δ.vlift 0) (Real.pi - t) = _
      rw [arcVec, arcVec, coe_neg_sphere, Real.cos_pi_sub, Real.sin_pi_sub, neg_smul, smul_neg,
        neg_neg]
    rw [e2] at hd
    simp only [kDev, X] at hd
    rw [← kStraight_lorentz κ (((Δ.antipode.hol ^ n : GammaP C.antipode.pt)) :
      Causal.Flat.lorentz 2).2, ← kStraight_lorentz κ B.2] at hd
    have h3 := congrArg kStraightInv hd
    rw [kStraightInv_kStraight, kStraightInv_kStraight, map_smul, map_smul] at h3
    exact smul_right_injective _ hr.ne' h3
  have k1 := key _ hπ2
  have k2 := key (Real.pi / 4) ⟨by positivity, by linarith [Real.pi_pos]⟩
  simp only [arcVec, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul, one_smul,
    zero_add] at k1
  simp only [arcVec, Real.cos_pi_div_four, Real.sin_pi_div_four, map_add, map_smul, hAp,
    k1] at k2
  have hc : √2 / 2 ≠ 0 := by positivity
  have hBp : (B : 𝕄 ≃ₗ[ℝ] 𝕄) (C.pt : 𝕄) = C.pt :=
    (smul_right_injective _ hc (add_right_cancel k2)).symm
  rw [GammaLinkCircle.antipode_pt, neg_neg]
  apply Subtype.ext
  rw [coe_hs_smul, hBp, norm_raySphere, inv_one, one_smul]

/-- **A non-identity instance: the flip germ** `e(𝔢(L)) → e(𝔢(L⁻))`, `[σ, t] ↦ [σ, π − t]`, at a
Misner `L` (`p′ = −p` is still space-like), every `κ`: every hypothesis of
`vertex_germ_rigidity` holds, and its `B` is in the case `B p = −p′` (here `B p = p`). -/
theorem vertex_germ_rigidity_flip :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      0 < Causal.Flat.minkQ (C.pt : 𝕄) ∧ ∀ κ : ℝ, ∃ x₀ : Susp (BiSusp L),
        x₀ ∈ (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph.source ∧
        x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.antipode.liftedSusp.kSuspStructure κ)
          (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph ∧
        Causal.Flat.minkQ (C.antipode.pt : 𝕄) ≠ 0 ∧
        ∃ B : Causal.Flat.lorentz 2, B • C.pt = -C.antipode.pt ∧ B • C.pt ≠ C.antipode.pt ∧
          ∃ δ > 0, ∃ (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), (m = 1 ∨ m = -1) ∧
            ContinuousOn Ψ (vRegion δ) ∧ ∀ x ∈ vRegion δ,
              Δ.antipode.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
  obtain ⟨L, _, C, b, -, hb, -⟩ := exists_isMisnerOf (HS.base_mem (d := 2) (by norm_num)
    HSPiece.deSitter)
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨σ⟩ := C.nonempty
  have hQ : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hb.1
  have hQ' : Causal.Flat.minkQ (C.antipode.pt : 𝕄) ≠ 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hQ.ne'
  refine ⟨L, inferInstance, C, Δ, hQ, fun κ => ?_⟩
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩, 0)
  have hO' : suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) :=
    Susp.mk_mem_O.2 rfl
  have hF := Δ.isLiftedIso_flip.kSusp_isIso_congr κ
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, hm, -, -, -⟩ :=
    GammaLinkCircle.DevData.vertex_germ_rigidity κ Δ Δ.antipode (x₀ := x₀)
      (ψ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph) (by simp) rfl hO' hF
      (Or.inl hQ')
  have hax := GammaLinkCircle.DevData.flip_reading_axis κ Δ hδ hΨc fun x hx =>
    ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.1, (hΨ x hx).2.2.2.1⟩
  refine ⟨x₀, by simp, rfl, hO', hF, hQ', B, hax, fun h => ?_, δ, hδ, m, Ψ, hm, hΨc,
    fun x hx => (hΨ x hx).2.2.2.1⟩
  rw [hax] at h
  have h2 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
  simp only [coe_neg_sphere] at h2
  have h3 : (2 : ℝ) • (C.antipode.pt : 𝕄) = 0 := by
    rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel _
  exact raySphere_ne_zero C.antipode.pt ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

end GammaLinkCircle.DevData

end Reading

/-! ## 5. Instances -/

/-- **The hypotheses are met** (audit-demands-instance): at a Misner `L` (`p` space-like, so
`Q(p) ≠ 0`), for every `κ`, the identity germ of `e(𝔢(L))` at its vertex is an isomorphism sending
the vertex to the vertex; `vertex_germ_rigidity` applies to it. -/
theorem vertex_germ_rigidity_hypotheses :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) ≠ 0 ∧ ∀ κ : ℝ, ∃ x₀ : Susp (BiSusp L),
        x₀ ∈ (OpenPartialHomeomorph.refl (Susp (BiSusp L))).source ∧
        x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        OpenPartialHomeomorph.refl (Susp (BiSusp L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.liftedSusp.kSuspStructure κ)
          (OpenPartialHomeomorph.refl (Susp (BiSusp L))) := by
  obtain ⟨L, _, C, b, -, hb, -⟩ := exists_isMisnerOf (HS.base_mem (d := 2) (by norm_num)
    HSPiece.deSitter)
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨σ⟩ := C.nonempty
  refine ⟨L, inferInstance, C, Δ, hb.1.ne', fun κ => ⟨Susp.mk (BiSusp.mk σ ⟨0, le_rfl,
    Real.pi_pos.le⟩, 0), trivial, rfl, rfl, SingularChartStructure.isIso_refl _⟩⟩


/-! ## 6. Two links of one singular-line point -/

section Links

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- Two local models at one singular-line point give a vertex germ isomorphism
`e(𝔢(L)) → e(𝔢(L′))`, vertex to vertex. -/
theorem SingularChartStructure.IsSingLinePointVia.exists_vertex_germ {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    ∃ (ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))) (x₀ : Susp (BiSusp L)),
      x₀ ∈ ψ.source ∧ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ := by
  obtain ⟨φ, hx, hO, hφ⟩ := h
  obtain ⟨φ', hx', hO', hφ'⟩ := h'
  refine ⟨φ.symm.trans φ', φ x, ?_, hO, ?_, hφ.symm.trans hφ'⟩
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨φ.map_source hx, by rw [mem_preimage, φ.left_inv hx]; exact hx'⟩
  · rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hx]
    exact hO'

/-- **The holonomies of two links of one singular-line point are conjugate up to inverse, by a
`B ∈ SO₀(1,2)` matching the axes**, when the second link is not light-like or has trivial
holonomy: `B ρ B⁻¹ = ρ′^{±1}` and `B p = ±p′`. -/
theorem SingularChartStructure.IsSingLinePointVia.exists_conj_hol {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ')
    (hp' : Causal.Flat.minkQ (C'.pt : 𝕄) ≠ 0 ∨ Δ'.hol = 1) :
    ∃ (B : Causal.Flat.lorentz 2) (m : ℤ), (m = 1 ∨ m = -1) ∧
      (∀ v, (B : 𝕄 ≃ₗ[ℝ] 𝕄) (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) =
        (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((B : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ∧
      (B • C.pt = C'.pt ∨ B • C.pt = -C'.pt) := by
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h'
  obtain ⟨-, -, B, m, -, -, -, hB, hm, -, hax, -⟩ :=
    GammaLinkCircle.DevData.vertex_germ_rigidity κ Δ Δ' hx₀ hO hO' hψ hp'
  exact ⟨B, m, hm, hB, hax⟩

end Links

end GX
