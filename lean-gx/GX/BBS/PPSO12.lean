import GX.BBS.HSAntipodal

/-!
# BBS § 3.3, `bbsrem:p_p`: with moves in `SO(1,2)` the links of `p̄` and `−p̄` are always isomorphic, Misner included

Target `T-bbs-p-p-so12` (`roadmap/roadmap.toml`; BBS layer L2 in lean-gx), on the strict
`GX.BBS.HSAntipodal` (imported, not edited). `papers/bbs/legacy/labeled/colI_v1.tex` (`l.` below).
Rulings: DEC-228 (a) (the group of record is `SO₀(1,2)`; the space-like sentence is recorded in
its proved form, with the `SO(1,2)` form, where it holds as printed, stated beside it), DEC-229 (d).
0 `sorry`; standard axioms only.

* **`bbsrem:p_p`** — `colI_v1.tex:934` — marked in its ruled form (DEC-228 (a)):
  `GX.GammaLinkCircle.bbsrem_p_p_so12`, the assembly of every sentence as proved in
  `GX.GammaLinkCircle.bbsrem_p_p` (the group of record `SO₀(1,2)`; the space-like sentence there
  in its proved form, isomorphic through every move iff `L` is not Misner,
  `GX.GammaLinkCircle.IsLiftedDev.isIsoVia_antipode_iff`) **and** the `SO(1,2)` form beside it:
  at every `p ∈ dS²` and for **every** `(Γ_p, ℓ(p))`-circle `L`, the links `L` and `L⁻` of `p̄`
  and `−p̄` are isomorphic through some `B ∈ SO(1,2)` with `B · p = −p`
  (`GX.GammaLinkCircle.exists_so12_isIsoViaSO_antipode`); for a Misner link every such `B`
  reverses the time orientation (`GX.GammaLinkCircle.IsLiftedDev.not_mem_lorentz_of_isIsoViaSO_antipode`).
  The finding against the printed sentence under `SO₀(1,2)` stays
  (`GX.exists_misner_not_isIsoVia_antipode`, strict).

> Let $L$ be a $(\Gamma_p, \ell(p))$-circle. The suspension $\mathfrak{e}(L)$ admits two singular
> points $\bar{p}$, $-\bar{p}$, corresponding to $p$ and $-p$. Observe that when $p$ is
> space-like, $\bar{p}$ and $-\bar{p}$, as HS-singularities, are always isomorphic. (l.935–937)

## Main declarations (all proved, 0 `sorry`)

* **`SO(1,2)` and its normal subgroup `SO₀(1,2)`.** `GX.so12` (linear, `minkQ`-preserving,
  `det = 1`: `Causal.Flat.lorentz 2` with the time-orientation clause dropped); `GX.lorentz_le_so12`;
  every element keeps or reverses the time orientation (`GX.so12_orthochronous_or_timeReversing`,
  `GX.IsOrthochronous`, `GX.IsTimeReversing`); `SO₀(1,2)` is its orthochronous part
  (`GX.mem_lorentz_iff`) and is normal (`GX.conj_mem_lorentz`, `GX.lorentz_subgroupOf_so12_normal`);
  hence `B Γ_p B⁻¹ = Γ_{B·p}` (`GX.gammaMoveSO`, onto: `GX.gammaMoveSO_surjective`).
* **`SO(1,2)`-moved isomorphisms.** `GX.tpMoveL`, `GX.linkMoveL` (any linear automorphism with
  `B · p = p'`, acting on rays by `GX.linRaySmul`; `GX.linkMove` for `B ∈ SO₀(1,2)`,
  `GX.linkMoveL_lorentz`), equivariant (`GX.linkMoveL_smul`);
  `GX.GammaLinkCircle.IsIsoViaSO`, which is `GX.GammaLinkCircle.IsIsoVia` on `SO₀(1,2)`
  (`GX.GammaLinkCircle.isIsoViaSO_iff`).
* **A move `p ↦ −p` of `SO(1,2)` at `p ∈ dS²`** is an involution
  (`GX.mul_self_eq_one_of_apply_neg_so12`) and conjugates `Γ_p` by inversion
  (`GX.conj_eq_inv_of_neg_so12`); its reflection `GX.linkReflectL` of `ℓ(p)` satisfies
  `R̂ (A σ) = A⁻¹ R̂ σ` (`GX.linkReflectL_smul`), keeps `Q ∘ π_p = 0`
  (`GX.minkQ_dsProj_linkReflectL`) and lifts to `t ↦ −F t` (`GX.exists_linkReflectL_linkCover`).
* **The isomorphism.** If `R̂` fixes one developed direction, `L ≅ L⁻` through `B`
  (`GX.GammaLinkCircle.IsLiftedDev.exists_isIsoViaSO_antipode_of_fixed`, at every degree). The
  half-turn `−s_u` (`GX.negRefl`, `u ↦ u`, `−1` on `u^⊥`, in `SO(1,2)`: `GX.negRefl_mem_so12`),
  with `u = π_p σ₀` for a non-null developed direction `σ₀`, sends `p` to `−p` and fixes `σ₀`
  (`GX.GammaLinkCircle.IsLiftedDev.exists_so12_isIsoViaSO_antipode_of_ne`); every developed
  direction of a Misner link is space-like
  (`GX.GammaLinkCircle.IsLiftedDev.exists_so12_isIsoViaSO_antipode_of_misner`).
* **The instance.** `GX.exists_misner_isIsoViaSO_antipode`: at every `p ∈ dS²`, a Misner `L` with
  `L ≅ L⁻` through some `B ∈ SO(1,2) ∖ SO₀(1,2)`, through no move of `SO₀(1,2)`; at
  `p₀ = [(0, 1, 0)]` (`GX.dsPt`): `GX.exists_misner_isIsoViaSO_antipode_dsPt`; the planner's concrete
  `diag(−1, −1, 1) = −s_{e_y}` (`GX.timeRevY`) is in `SO(1,2) ∖ SO₀(1,2)`, time-reversing, with
  `B p₀ = −p₀` (`GX.timeRevY_spec`).

## Hypothesis checklist

| BBS | here |
|---|---|
| « a `(Γ_p, ℓ(p))`-circle `L` », `p` space-like (l.935–936) | ✓ every `GX.GammaLinkCircle` with `C.pt ∈ dS²`; no developing data assumed (`GX.GammaLinkCircle.exists_isLiftedDev`) |
| « isomorphic » (l.937) | ⚠ ruled reading (DEC-228 (a)): through a move `B` with `B · p = −p` of the group of record `SO₀(1,2)` (`IsIsoVia`, the proved form iff non-Misner), and beside it of `SO(1,2)` (`IsIsoViaSO`, always) |
| « as HS-singularities » (l.937) | ⚠ read through the links (DEC-228 (a)); that the link determines the singularity is DEC-228 (b)'s separate target |
| « always » (l.937) | ✓ in `SO(1,2)`, every space-like link, Misner included; ✗ in `SO₀(1,2)` for Misner links (the strict finding) |
| the other sentences (l.938–942) | ✓ as in `GX.GammaLinkCircle.bbsrem_p_p` (light-like `k ≥ 1` not used: ⚠ weakened) |

## SCOPE (disclosed)

* **(a)** The `SO(1,2)` form is existential in `B`: for a Misner link the move is the half-turn
  about the direction of a developed point; that **every** time-reversing `B` with `B · p = −p`
  works for a Misner link (the chirality argument of OQ-138 (a)) is argued, not formalized, and
  not needed. That a time-reversing `B` exchanges `i⁺` and `i⁻` (OQ-138 (a)) is not formalized
  either; for Misner links `i^± = ∅`.
* **(b)** As in HSAntipodal SCOPE (b): the passage between isomorphisms of HS-singularities and
  moved-`p` isomorphisms of links is not formalized (DEC-228 (b), a separate target).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `ca2ad78`
through `GX.BBS.IPm`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. `SO(1,2)` and its normal subgroup `SO₀(1,2)` -/

section SO12

/-- **`SO(1,2)`**: the linear automorphisms of `ℝ^{1,2}` preserving `minkQ`, of determinant `1`
(the time-orientation clause of `Causal.Flat.lorentz 2 = SO₀(1,2)` dropped). -/
def so12 : Subgroup (𝕄 ≃ₗ[ℝ] 𝕄) where
  carrier := {A | (∀ v, Causal.Flat.minkQ (A v) = Causal.Flat.minkQ v) ∧
    LinearMap.det (A : 𝕄 →ₗ[ℝ] 𝕄) = 1}
  one_mem' := ⟨fun _ => rfl, by simp⟩
  mul_mem' := by
    rintro A B ⟨hA, hA'⟩ ⟨hB, hB'⟩
    refine ⟨fun v => ?_, ?_⟩
    · show Causal.Flat.minkQ (A (B v)) = Causal.Flat.minkQ v; rw [hA, hB]
    · show LinearMap.det ((A : 𝕄 →ₗ[ℝ] 𝕄) ∘ₗ (B : 𝕄 →ₗ[ℝ] 𝕄)) = 1
      rw [LinearMap.det_comp, hA', hB', one_mul]
  inv_mem' := by
    rintro A ⟨hA, hA'⟩
    refine ⟨fun v => ?_, ?_⟩
    · show Causal.Flat.minkQ (A.symm v) = Causal.Flat.minkQ v
      rw [← hA (A.symm v), LinearEquiv.apply_symm_apply]
    · have h1 : LinearEquiv.det A = 1 := Units.ext (by rw [LinearEquiv.coe_det]; exact hA')
      rw [← LinearEquiv.coe_det, map_inv, h1, inv_one, Units.val_one]

theorem so12.minkQ_apply {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) (v : 𝕄) :
    Causal.Flat.minkQ (A v) = Causal.Flat.minkQ v := hA.1 v

theorem so12.minkB_apply {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) (v w : 𝕄) :
    Causal.Flat.minkB (A v) (A w) = Causal.Flat.minkB v w :=
  Causal.Flat.minkB_map_of_minkQ (A := (A : 𝕄 →ₗ[ℝ] 𝕄)) hA.1 v w

theorem so12.det_eq_one {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) :
    LinearMap.det (A : 𝕄 →ₗ[ℝ] 𝕄) = 1 := hA.2

/-- `SO(1,2)` preserves `vol3`. -/
theorem so12.vol3_apply {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) (u v w : 𝕄) :
    vol3 (A u) (A v) (A w) = vol3 u v w := by
  have := vol3_map (A : 𝕄 →ₗ[ℝ] 𝕄) u v w
  rw [hA.2, one_mul] at this
  exact this

/-- **`SO₀(1,2) ≤ SO(1,2)`.** -/
theorem lorentz_le_so12 : Causal.Flat.lorentz 2 ≤ so12 := fun _ hA => ⟨hA.1, hA.2.2⟩

end SO12

/-! ## 2. Time orientation: `SO(1,2) = SO₀(1,2) ⊔ (time-reversing)` -/

section TimeOrientation

/-- `A` keeps the time orientation: it maps future time-like vectors to future time-like ones. -/
def IsOrthochronous (A : 𝕄 ≃ₗ[ℝ] 𝕄) : Prop :=
  ∀ v, Causal.Flat.IsFutureTimelike v → Causal.Flat.IsFutureTimelike (A v)

/-- `A` reverses the time orientation: it maps future time-like vectors to past time-like ones. -/
def IsTimeReversing (A : 𝕄 ≃ₗ[ℝ] 𝕄) : Prop :=
  ∀ v, Causal.Flat.IsFutureTimelike v → Causal.Flat.IsFutureTimelike (-A v)

theorem ne_zero_of_isFutureTimelike {v : 𝕄} (hv : Causal.Flat.IsFutureTimelike v) : v ≠ 0 :=
  fun h => by rw [h] at hv; exact lt_irrefl _ hv.1

theorem minkB_neg_of_futureTimelike {v w : 𝕄} (hv : Causal.Flat.IsFutureTimelike v)
    (hw : Causal.Flat.IsFutureTimelike w) : Causal.Flat.minkB v w < 0 :=
  Causal.Flat.minkB_neg_of_future ⟨hv.1.le, hv.2.le⟩ (ne_zero_of_isFutureTimelike hv) hw

/-- A `minkQ`-preserving map sends two future time-like vectors to time-like vectors of the same
time orientation (`B(A v, A w) = B(v, w) < 0`). -/
theorem isFutureTimelike_apply_iff_of_so12 {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) {v w : 𝕄}
    (hv : Causal.Flat.IsFutureTimelike v) (hw : Causal.Flat.IsFutureTimelike w) :
    Causal.Flat.IsFutureTimelike (A v) ↔ Causal.Flat.IsFutureTimelike (A w) := by
  have hB : Causal.Flat.minkB (A v) (A w) < 0 := by
    rw [so12.minkB_apply hA]; exact minkB_neg_of_futureTimelike hv hw
  have hQv : Causal.Flat.minkQ (A v) < 0 := by rw [so12.minkQ_apply hA]; exact hv.2
  have hQw : Causal.Flat.minkQ (A w) < 0 := by rw [so12.minkQ_apply hA]; exact hw.2
  constructor
  · intro h
    rcases Causal.Flat.isFutureTimelike_or_neg hQw with h' | h'
    · exact h'
    · have := minkB_neg_of_futureTimelike h h'
      rw [Causal.Flat.minkB_neg_right] at this
      linarith
  · intro h
    rcases Causal.Flat.isFutureTimelike_or_neg hQv with h' | h'
    · exact h'
    · have := minkB_neg_of_futureTimelike h' h
      rw [Causal.Flat.minkB_neg_left] at this
      linarith

/-- **Every element of `SO(1,2)` keeps or reverses the time orientation.** -/
theorem so12_orthochronous_or_timeReversing {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12) :
    IsOrthochronous A ∨ IsTimeReversing A := by
  have hT := isFutureTimelike_timeUnit
  have hQ : Causal.Flat.minkQ (A (Causal.Flat.timeUnit 2)) < 0 := by
    rw [so12.minkQ_apply hA]; exact hT.2
  rcases Causal.Flat.isFutureTimelike_or_neg hQ with h | h
  · exact Or.inl fun v hv => (isFutureTimelike_apply_iff_of_so12 hA hv hT).2 h
  · refine Or.inr fun v hv => ?_
    have hQv : Causal.Flat.minkQ (A v) < 0 := by rw [so12.minkQ_apply hA]; exact hv.2
    rcases Causal.Flat.isFutureTimelike_or_neg hQv with h' | h'
    · have h2 := (isFutureTimelike_apply_iff_of_so12 hA hv hT).1 h'
      exact absurd h2.1 (by have := h.1; simp only [Prod.fst_neg] at this; linarith)
    · exact h'

theorem IsTimeReversing.not_isOrthochronous {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : IsTimeReversing A) :
    ¬ IsOrthochronous A := fun h => by
  have h1 := (h _ isFutureTimelike_timeUnit).1
  have h2 := (hA _ isFutureTimelike_timeUnit).1
  simp only [Prod.fst_neg] at h2
  linarith

/-- **`SO₀(1,2)` is the orthochronous part of `SO(1,2)`.** -/
theorem mem_lorentz_iff {A : 𝕄 ≃ₗ[ℝ] 𝕄} :
    A ∈ Causal.Flat.lorentz 2 ↔ A ∈ so12 ∧ IsOrthochronous A := by
  refine ⟨fun hA => ⟨lorentz_le_so12 hA, fun v hv => Causal.Flat.lorentz.isFutureTimelike_apply hA hv⟩,
    fun ⟨hA, ho⟩ => ⟨hA.1, fun v hv => ?_, hA.2⟩⟩
  by_cases hv0 : v = 0
  · rw [hv0, map_zero]; exact ⟨le_rfl, by simp [Causal.Flat.minkQ]⟩
  refine ⟨?_, by rw [so12.minkQ_apply hA]; exact hv.2⟩
  by_contra hneg
  have hneg' : (A v).1 < 0 := not_le.1 hneg
  have hT := isFutureTimelike_timeUnit
  have hAT := ho _ hT
  have hc : Causal.Flat.IsFutureCausal (-A v) :=
    ⟨by simp only [Prod.fst_neg]; linarith, by rw [Causal.Flat.minkQ_neg, so12.minkQ_apply hA]; exact hv.2⟩
  have h1 := Causal.Flat.minkB_neg_of_future hc
    (neg_ne_zero.2 ((LinearEquiv.map_ne_zero_iff A).2 hv0)) hAT
  have h2 := Causal.Flat.minkB_neg_of_future hv hv0 hT
  rw [Causal.Flat.minkB_neg_left, so12.minkB_apply hA] at h1
  linarith

theorem so12_inv_isOrthochronous {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) (ho : IsOrthochronous B) :
    IsOrthochronous B⁻¹ := by
  rcases so12_orthochronous_or_timeReversing (so12.inv_mem hB) with h | h
  · exact h
  · exfalso
    have h1 := ho _ (h _ isFutureTimelike_timeUnit)
    rw [map_neg, show B (B⁻¹ (Causal.Flat.timeUnit 2)) = Causal.Flat.timeUnit 2 from
      B.apply_symm_apply _] at h1
    have := h1.1
    simp [Causal.Flat.timeUnit] at this
    linarith

theorem so12_inv_isTimeReversing {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) (hr : IsTimeReversing B) :
    IsTimeReversing B⁻¹ := by
  rcases so12_orthochronous_or_timeReversing (so12.inv_mem hB) with h | h
  · exfalso
    have h1 := hr _ (h _ isFutureTimelike_timeUnit)
    rw [show B (B⁻¹ (Causal.Flat.timeUnit 2)) = Causal.Flat.timeUnit 2 from
      B.apply_symm_apply _] at h1
    have := h1.1
    simp [Causal.Flat.timeUnit] at this
    linarith
  · exact h

/-- **`B SO₀(1,2) B⁻¹ = SO₀(1,2)`** for `B ∈ SO(1,2)`. -/
theorem conj_mem_lorentz {B A : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) (hA : A ∈ Causal.Flat.lorentz 2) :
    B * A * B⁻¹ ∈ Causal.Flat.lorentz 2 := by
  refine mem_lorentz_iff.2 ⟨so12.mul_mem (so12.mul_mem hB (lorentz_le_so12 hA))
    (so12.inv_mem hB), fun v hv => ?_⟩
  have hAo := (mem_lorentz_iff.1 hA).2
  show Causal.Flat.IsFutureTimelike (B (A (B⁻¹ v)))
  rcases so12_orthochronous_or_timeReversing hB with h | h
  · exact h _ (hAo _ (so12_inv_isOrthochronous hB h _ hv))
  · have h1 := hAo _ (so12_inv_isTimeReversing hB h _ hv)
    have h2 := h _ h1
    rwa [map_neg, map_neg, neg_neg] at h2

/-- **`SO₀(1,2)` is a normal subgroup of `SO(1,2)`.** -/
instance lorentz_subgroupOf_so12_normal : ((Causal.Flat.lorentz 2).subgroupOf so12).Normal :=
  ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    exact conj_mem_lorentz g.2 hn⟩

/-- An element of `SO(1,2)` outside `SO₀(1,2)` reverses the time orientation. -/
theorem isTimeReversing_of_not_mem_lorentz {A : 𝕄 ≃ₗ[ℝ] 𝕄} (hA : A ∈ so12)
    (hn : A ∉ Causal.Flat.lorentz 2) : IsTimeReversing A :=
  (so12_orthochronous_or_timeReversing hA).resolve_left fun h => hn (mem_lorentz_iff.2 ⟨hA, h⟩)

end TimeOrientation

/-! ## 3. Moves through `SO(1,2)` and the `SO(1,2)`-moved isomorphisms -/

section MovesSO

/-- A linear automorphism `B` maps the line `ℝp` onto the line of `B · p`. -/
theorem map_span_linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) (p : HS 2) :
    (ℝ ∙ (p : 𝕄)).map (B : 𝕄 →ₗ[ℝ] 𝕄) = ℝ ∙ ((linRaySmul B p : HS 2) : 𝕄) := by
  have hB : B p ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p)
  rw [Submodule.map_span, Set.image_singleton, coe_linRaySmul,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 hB)))]
  rfl

/-- **`T_p HS² ≃ T_{p'} HS²` induced by a linear automorphism `B` with `B · p = p'`** (for
`B ∈ SO₀(1,2)` this is `GX.tpMove`, definitionally). -/
def tpMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) {p p' : HS 2} (h : linRaySmul B p = p') : TpHS p ≃ₗ[ℝ] TpHS p' :=
  Submodule.Quotient.equiv _ _ B (by rw [map_span_linRaySmul, h])

theorem tpMoveL_mk (B : 𝕄 ≃ₗ[ℝ] 𝕄) {p p' : HS 2} (h : linRaySmul B p = p') (w : 𝕄) :
    tpMoveL B h (tpMk p w) = tpMk p' (B w) := rfl

/-- **`ℓ(p) ≅ ℓ(p')` induced by `B`** (for `B ∈ SO₀(1,2)`, `GX.linkMove`, definitionally). -/
def linkMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) {p p' : HS 2} (h : linRaySmul B p = p') : Link p ≃ₜ Link p' :=
  raySphereHomeomorph (tpMoveL B h)

theorem coe_linkMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) {p p' : HS 2} (h : linRaySmul B p = p') (σ : Link p) :
    ((linkMoveL B h σ : Link p') : TpHS p') = ‖tpMoveL B h σ‖⁻¹ • tpMoveL B h σ := rfl

/-- The moves of `SO₀(1,2)` are moves of `SO(1,2)`: `linkMoveL B = linkMove B`. -/
theorem linkMoveL_lorentz (B : Causal.Flat.lorentz 2) {p p' : HS 2} (h : B • p = p') :
    linkMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) (p := p) (p' := p') h = linkMove B h := rfl

/-- **`B Γ_p B⁻¹ = Γ_{B · p}`** for `B ∈ SO(1,2)`: the conjugate of `A ∈ Γ_p` (`SO₀(1,2)` is
normal in `SO(1,2)`, `GX.conj_mem_lorentz`). -/
def gammaMoveSO {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) {p p' : HS 2} (h : linRaySmul B p = p')
    (A : GammaP p) : GammaP p' :=
  ⟨⟨B * ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * B⁻¹, conj_mem_lorentz hB (A : Causal.Flat.lorentz 2).2⟩,
    by
    show B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (B.symm p')) = p'
    rw [← h, coe_linRaySmul, map_smul, map_smul, LinearEquiv.symm_apply_apply,
      show ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) p = p from A.2, map_smul]⟩

theorem coe_gammaMoveSO {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) {p p' : HS 2}
    (h : linRaySmul B p = p') (A : GammaP p) :
    (((gammaMoveSO hB h A : GammaP p') : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) =
      B * ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * B⁻¹ := rfl

/-- `B Γ_p B⁻¹ = Γ_{B · p}` as sets: every element of `Γ_{B · p}` is a conjugate. -/
theorem gammaMoveSO_surjective {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) {p p' : HS 2}
    (h : linRaySmul B p = p') : Function.Surjective (gammaMoveSO hB h) := by
  intro A'
  have hBi : B⁻¹ ∈ so12 := so12.inv_mem hB
  have hBp : B p = ‖B p‖ • (p' : 𝕄) := by
    rw [← h, coe_linRaySmul, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2
      ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p))), one_smul]
  have hc : ‖B p‖ ≠ 0 := norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p))
  refine ⟨⟨⟨B⁻¹ * ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * B,
    by simpa using conj_mem_lorentz hBi (A' : Causal.Flat.lorentz 2).2⟩, ?_⟩, ?_⟩
  · show B.symm (((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (B p)) = p
    rw [hBp, map_smul, show ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) p' = p' from A'.2, ← hBp,
      LinearEquiv.symm_apply_apply]
  · apply Subtype.ext; apply Subtype.ext
    show B * (B⁻¹ * ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * B) * B⁻¹ = _
    group

theorem tpMoveL_tangent {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) {p p' : HS 2}
    (h : linRaySmul B p = p') (A : GammaP p) (z : TpHS p) :
    tpMoveL B h (GammaP.tangent A z) = GammaP.tangent (gammaMoveSO hB h A) (tpMoveL B h z) := by
  induction z using Submodule.Quotient.induction_on with
  | H w =>
    show tpMk p' (B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w)) =
      tpMk p' (B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (B.symm (B w))))
    rw [LinearEquiv.symm_apply_apply]

/-- `ℓ(p) ≅ ℓ(p')` intertwines `Γ_p` and `Γ_{p'}`, through `B ∈ SO(1,2)`. -/
theorem linkMoveL_smul {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) {p p' : HS 2}
    (h : linRaySmul B p = p') (A : GammaP p) (σ : Link p) :
    linkMoveL B h (A • σ) = gammaMoveSO hB h A • linkMoveL B h σ := by
  apply Subtype.ext
  rw [coe_linkMoveL, gammaP_smul_def, gammaP_smul_def, coe_linRaySmul, coe_linRaySmul,
    coe_linkMoveL, map_smul, map_smul, tpMoveL_tangent hB,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero p A σ))),
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
      (raySphere_ne_zero σ))))]

variable {L L' : Type*} [TopologicalSpace L] [TopologicalSpace L']

/-- **A moved-`p` isomorphism through `SO(1,2)`**: `φ : L ≃ₜ L'` is an isomorphism of the
`(Γ_p, ℓ(p))`-circle `C` onto the `(Γ_{p'}, ℓ(p'))`-circle `C'` through `B ∈ SO(1,2)` with
`B · p = p'`: in the charts, near every point, `φ` reads as `B` (acting on directions,
`GX.linkMoveL`) followed by an element of `Γ_{p'}`. The time-reversing component is allowed; for
`B ∈ SO₀(1,2)` it is `GX.GammaLinkCircle.IsIsoVia` (`GX.GammaLinkCircle.isIsoViaSO_iff`). -/
def GammaLinkCircle.IsIsoViaSO (C : GammaLinkCircle L) (C' : GammaLinkCircle L') (B : so12)
    (h : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C'.pt) (φ : L ≃ₜ L') : Prop :=
  ∀ x, ∃ A : GammaP C'.pt, ∀ᶠ y in 𝓝 x,
    @chartAt (Link C'.pt) _ L' _ C'.atlas (φ x) (φ y) =
      A • linkMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) h (@chartAt (Link C.pt) _ L _ C.atlas x y)

/-- **An `SO₀(1,2)`-moved isomorphism is an `SO(1,2)`-moved isomorphism, and conversely** for a
move of `SO₀(1,2)`. -/
theorem GammaLinkCircle.isIsoViaSO_iff (C : GammaLinkCircle L) (C' : GammaLinkCircle L')
    (B : Causal.Flat.lorentz 2) (h : B • C.pt = C'.pt) (φ : L ≃ₜ L') :
    C.IsIsoViaSO C' ⟨B, lorentz_le_so12 B.2⟩ h φ ↔ C.IsIsoVia C' B h φ := Iff.rfl

end MovesSO

/-! ## 4. A move `p ↦ −p` of `SO(1,2)` is an involution and conjugates `Γ_p` by inversion -/

section Involution

variable {p : HS 2}

theorem linRaySmul_eq_neg_of_apply_neg {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hBp : B p = -(p : 𝕄)) :
    linRaySmul B p = -p := by
  apply Subtype.ext
  rw [coe_linRaySmul, hBp, coe_neg_hs, norm_neg, norm_raySphere, inv_one, one_smul]

/-- A move `B ∈ SO(1,2)` sending the ray of `p ∈ dS²` to the ray of `−p` sends the vector `p` to
`−p` (`Q(B p) = Q(p) ≠ 0`). -/
theorem apply_eq_neg_of_linRaySmul_eq_neg (hp : p ∈ HS.piece 2 .deSitter) {B : 𝕄 ≃ₗ[ℝ] 𝕄}
    (hB : B ∈ so12) (h : linRaySmul B p = -p) : B p = -(p : 𝕄) := by
  have h1 : ((linRaySmul B p : HS 2) : 𝕄) = ((-p : HS 2) : 𝕄) := congrArg Subtype.val h
  rw [coe_linRaySmul, coe_neg_hs] at h1
  have hne : B p ≠ 0 := (LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero p)
  have hc : 0 < ‖B p‖ := norm_pos_iff.2 hne
  have hBp : B p = ‖B p‖ • (-(p : 𝕄)) := by
    conv_rhs => rw [← h1]
    rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  have hQ := so12.minkQ_apply hB (p : 𝕄)
  rw [hBp, Causal.Flat.minkQ_smul, Causal.Flat.minkQ_neg] at hQ
  have hQp : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have hc2 : ‖B p‖ ^ 2 = 1 := mul_right_cancel₀ hQp.ne' (hQ.trans (one_mul _).symm)
  have h3 : (‖B p‖ - 1) * (‖B p‖ + 1) = 0 := by linear_combination hc2
  have hc1 : ‖B p‖ = 1 := by
    rcases mul_eq_zero.1 h3 with h4 | h4
    · linarith
    · linarith
  rw [hBp, hc1, one_smul]

/-- The map `R = T_{−p}^{-1} ∘ [B]` of `T_p HS²` induced by a move `B` with `B · p = −p`. -/
def tpReflectL (B : 𝕄 ≃ₗ[ℝ] 𝕄) (h : linRaySmul B p = -p) : TpHS p ≃ₗ[ℝ] TpHS p :=
  (tpMoveL B h).trans (tpNeg p).symm

theorem tpReflectL_mk (B : 𝕄 ≃ₗ[ℝ] 𝕄) (h : linRaySmul B p = -p) (w : 𝕄) :
    tpReflectL B h (tpMk p w) = tpMk p (B w) := rfl

/-- **`R` reverses the area** (`det B = 1` and `B p = −p`). -/
theorem linkArea_tpReflectL {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) (h : linRaySmul B p = -p)
    (hBp : B p = -(p : 𝕄)) (x y : TpHS p) :
    linkArea p (tpReflectL B h x) (tpReflectL B h y) = -linkArea p x y := by
  obtain ⟨K, hK, hvol⟩ := exists_vol3_eq_linkArea p
  induction x using Submodule.Quotient.induction_on with
  | H w₁ =>
  induction y using Submodule.Quotient.induction_on with
  | H w₂ =>
  have e1 := hvol (B w₁) (B w₂)
  have e2 := hvol w₁ w₂
  have e3 : vol3 p (B w₁) (B w₂) = -vol3 p w₁ w₂ := by
    have := so12.vol3_apply hB p w₁ w₂
    rw [hBp, vol3_neg_left] at this
    linarith
  change linkArea p (tpMk p (B w₁)) (tpMk p (B w₂)) = -linkArea p (tpMk p w₁) (tpMk p w₂)
  have : (linkArea p (tpMk p (B w₁)) (tpMk p (B w₂)) + linkArea p (tpMk p w₁) (tpMk p w₂)) * K =
      0 := by
    rw [add_mul, ← e1, ← e2, e3]; ring
  have := (mul_eq_zero.1 this).resolve_right hK
  linarith

/-- `π_p ∘ R = B ∘ π_p`. -/
theorem dsProj_tpReflectL {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12) (h : linRaySmul B p = -p)
    (hBp : B p = -(p : 𝕄)) (x : TpHS p) : dsProj p (tpReflectL B h x) = B (dsProj p x) := by
  induction x using Submodule.Quotient.induction_on with
  | H w =>
  have hBw : Causal.Flat.minkB (p : 𝕄) (B w) = -Causal.Flat.minkB (p : 𝕄) w := by
    have := so12.minkB_apply hB p w
    rw [hBp, Causal.Flat.minkB_neg_left] at this
    linarith
  show perpLin p (B w) = B (perpLin p w)
  rw [perpLin_apply, perpLin_apply, map_sub, map_smul, map_smul, hBw, hBp, neg_smul, smul_neg,
    sub_neg_eq_add]

/-- **A move of `SO(1,2)` sending `p ∈ dS²` to `−p` is an involution** (as `GX.mul_self_eq_one_of_apply_neg`
for `SO₀(1,2)`; the time orientation is not used): `R = [N]` reverses the area of `T_p HS²` and
preserves `Q ∘ π_p`, so `R² = 1`; and a `minkQ`-preserving map fixing `p` and acting trivially on
`T_p HS²` is the identity. -/
theorem mul_self_eq_one_of_apply_neg_so12 (hp : p ∈ HS.piece 2 .deSitter) {N : 𝕄 ≃ₗ[ℝ] 𝕄}
    (hN : N ∈ so12) (hNp : N p = -(p : 𝕄)) : N * N = 1 := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have h : linRaySmul N p = -p := linRaySmul_eq_neg_of_apply_neg hNp
  set R := tpReflectL N h
  have hω : ∀ x y, linkArea p (R x) (R y) = -linkArea p x y := linkArea_tpReflectL hN h hNp
  have hD : ∀ x, dsProj p (R x) = N (dsProj p x) := dsProj_tpReflectL hN h hNp
  obtain ⟨n₁, n₂, h₁, h₂, h12⟩ := exists_two_null hp
  set u : TpHS p := (n₁ : TpHS p)
  set v : TpHS p := (n₂ : TpHS p)
  have hu0 : dsProj p u ≠ 0 := dsProj_ne_zero p hQ.ne' n₁
  have hωuv : linkArea p u v ≠ 0 := fun h0 => by
    obtain ⟨r, hr⟩ := eq_smul_of_linkArea_eq_zero p (raySphere_ne_zero n₁) h0
    exact h12 r hr
  have hbuv : Causal.Flat.minkB (dsProj p u) (dsProj p v) ≠ 0 := fun h0 => by
    obtain ⟨c, hc⟩ := Causal.Flat.eq_smul_of_null_orth h₁ hu0 h₂ h0
    exact h12 c (dsProj_injective p hQ.ne' (by rw [hc, map_smul]))
  have hcr : ∀ z, ∃ a c : ℝ, z = a • u + c • v := fun z =>
    ⟨_, _, eq_add_of_linkArea_ne_zero p hωuv z⟩
  obtain ⟨a₁, c₁, e₁⟩ := hcr (R u)
  obtain ⟨a₂, c₂, e₂⟩ := hcr (R v)
  have hdcomb : ∀ a c : ℝ, dsProj p (a • u + c • v) = a • dsProj p u + c • dsProj p v := fun a c => by
    rw [map_add, map_smul, map_smul]
  have hnull : ∀ {z : TpHS p} {a c : ℝ}, Causal.Flat.minkQ (dsProj p z) = 0 → R z = a • u + c • v →
      a * c = 0 := fun {z a c} hz hRz => by
    have e := so12.minkQ_apply hN (dsProj p z)
    rw [← hD, hRz, hdcomb, Causal.Flat.minkQ_eq_minkB, minkB_comb_of_null h₁ h₂, hz] at e
    have : a * c * (2 * Causal.Flat.minkB (dsProj p u) (dsProj p v)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (mul_ne_zero two_ne_zero hbuv)
  have h1 : a₁ * c₁ = 0 := hnull h₁ e₁
  have h2 : a₂ * c₂ = 0 := hnull h₂ e₂
  have h3 : a₁ * c₂ - c₁ * a₂ = -1 := by
    have e := hω u v
    rw [e₁, e₂, linkArea_comb] at e
    have : (a₁ * c₂ - c₁ * a₂ + 1) * linkArea p u v = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hωuv
    linarith
  have h4 : a₁ * c₂ + c₁ * a₂ = 1 := by
    have e := so12.minkB_apply hN (dsProj p u) (dsProj p v)
    rw [← hD, ← hD, e₁, e₂, hdcomb, hdcomb, minkB_comb_of_null h₁ h₂] at e
    have : (a₁ * c₂ + c₁ * a₂ - 1) * Causal.Flat.minkB (dsProj p u) (dsProj p v) = 0 := by linarith
    have := (mul_eq_zero.1 this).resolve_right hbuv
    linarith
  have ha₁ : a₁ = 0 := by linear_combination (-a₁ / 2) * (h4 - h3) + a₂ * h1
  have hc₂ : c₂ = 0 := by linear_combination (-c₂ / 2) * (h4 - h3) + c₁ * h2
  have hca : c₁ * a₂ = 1 := by rw [ha₁, zero_mul, zero_sub] at h3; linarith
  have hRu : R u = c₁ • v := by rw [e₁, ha₁, zero_smul, zero_add]
  have hRv : R v = a₂ • u := by rw [e₂, hc₂, zero_smul, add_zero]
  have hRR : ∀ z, R (R z) = z := fun z => by
    obtain ⟨α, β, hz⟩ := hcr z
    have hRRu : R (R u) = u := by rw [hRu, map_smul, hRv, smul_smul, hca, one_smul]
    have hRRv : R (R v) = v := by rw [hRv, map_smul, hRu, smul_smul, mul_comm, hca, one_smul]
    rw [hz, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hRRu, hRRv]
  -- `N²` fixes `p`, preserves `minkB` and acts trivially on `T_p HS²`
  refine LinearEquiv.ext fun w => ?_
  show N (N w) = w
  obtain ⟨c, hc⟩ := (tpMk_eq_tpMk_iff p).1 (hRR (tpMk p w))
  have hc' : N (N w) = w + c • (p : 𝕄) := hc
  have hpp : N (N p) = p := by rw [hNp, map_neg, hNp, neg_neg]
  have e := so12.minkB_apply hN (N w) (N p)
  have e2 := so12.minkB_apply hN w p
  rw [e2, hpp, hc', Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
    ← Causal.Flat.minkQ_eq_minkB] at e
  have hc0 : c = 0 := by
    have : c * Causal.Flat.minkQ (p : 𝕄) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hQ.ne'
  rw [hc', hc0, zero_smul, add_zero]

/-- **`B Γ_p B⁻¹ = Γ_p` by inversion** at `p ∈ dS²`, for `B ∈ SO(1,2)` with `B p = −p`. -/
theorem conj_eq_inv_of_neg_so12 (hp : p ∈ HS.piece 2 .deSitter) {B : 𝕄 ≃ₗ[ℝ] 𝕄} (hB : B ∈ so12)
    (hBp : B p = -(p : 𝕄)) (ρ : GammaP p) :
    B * ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) * B⁻¹ = ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)⁻¹ := by
  set r : 𝕄 ≃ₗ[ℝ] 𝕄 := ((ρ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  have hB2 := mul_self_eq_one_of_apply_neg_so12 hp hB hBp
  have hBρ := mul_self_eq_one_of_apply_neg_so12 hp (N := B * r)
    (so12.mul_mem hB (lorentz_le_so12 (ρ : Causal.Flat.lorentz 2).2)) (by
      show B (r p) = -(p : 𝕄)
      rw [show r p = p from ρ.2, hBp])
  have hBi : B⁻¹ = B := (eq_inv_of_mul_eq_one_left hB2).symm
  rw [hBi]
  calc B * r * B = B * r * B * r * r⁻¹ := by group
    _ = r⁻¹ := by rw [show B * r * B * r = (B * r) * (B * r) by group, hBρ, one_mul]

end Involution

/-! ## 5. The reflection `R̂ = ℓ(−p)^{-1} ∘ B` of `ℓ(p)`, for `B ∈ SO(1,2)` -/

section ReflectL

variable {p : HS 2} {B : 𝕄 ≃ₗ[ℝ] 𝕄}

/-- **The reflection `R̂ = ℓ(−p)^{-1} ∘ B` of `ℓ(p)`** induced by `B` with `B · p = −p`. -/
def linkReflectL (B : 𝕄 ≃ₗ[ℝ] 𝕄) (h : linRaySmul B p = -p) : Link p ≃ₜ Link p :=
  (linkMoveL B h).trans (linkNeg p).symm

theorem linkReflectL_apply (h : linRaySmul B p = -p) (σ : Link p) :
    linkReflectL B h σ = (linkNeg p).symm (linkMoveL B h σ) := rfl

/-- `R̂` is the normalised action of `R = T_{−p}^{-1} ∘ [B]`. -/
theorem linkReflectL_eq (h : linRaySmul B p = -p) (σ : Link p) :
    linkReflectL B h σ = linRaySmul (tpReflectL B h) σ := by
  apply Subtype.ext
  have hn : ‖tpReflectL B h σ‖ = ‖tpMoveL B h σ‖ := by
    have := norm_tpNeg p (tpReflectL B h σ)
    rw [show tpNeg p (tpReflectL B h σ) = tpMoveL B h σ from
      LinearEquiv.apply_symm_apply _ _] at this
    exact this.symm
  rw [linkReflectL_apply, coe_linkNeg_symm, coe_linkMoveL, map_smul, coe_linRaySmul, hn]
  rfl

/-- `R ∘ A = A⁻¹ ∘ R` on `T_p HS²`, for `A ∈ Γ_p`. -/
theorem tpReflectL_mul_tangent (hp : p ∈ HS.piece 2 .deSitter) (hB : B ∈ so12)
    (h : linRaySmul B p = -p) (A : GammaP p) :
    tpReflectL B h * GammaP.tangent A = GammaP.tangent A⁻¹ * tpReflectL B h := by
  have hBp := apply_eq_neg_of_linRaySmul_eq_neg hp hB h
  have hc := conj_eq_inv_of_neg_so12 hp hB hBp A
  refine LinearEquiv.ext fun z => ?_
  induction z using Submodule.Quotient.induction_on with
  | H w =>
  show tpMk p (B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w)) =
    tpMk p ((((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄))⁻¹ (B w))
  rw [← hc]
  show tpMk p (B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w)) =
    tpMk p (B (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (B.symm (B w))))
  rw [LinearEquiv.symm_apply_apply]

/-- **`R̂` conjugates `Γ_p` by inversion**: `R̂ (A σ) = A⁻¹ R̂ σ`. -/
theorem linkReflectL_smul (hp : p ∈ HS.piece 2 .deSitter) (hB : B ∈ so12)
    (h : linRaySmul B p = -p) (A : GammaP p) (σ : Link p) :
    linkReflectL B h (A • σ) = A⁻¹ • linkReflectL B h σ := by
  rw [linkReflectL_eq, linkReflectL_eq, gammaP_smul_def, gammaP_smul_def, ← linRaySmul_mul,
    ← linRaySmul_mul, tpReflectL_mul_tangent hp hB h]

theorem dsProj_linkReflectL (hB : B ∈ so12) (h : linRaySmul B p = -p) (hBp : B p = -(p : 𝕄))
    (σ : Link p) :
    dsProj p (linkReflectL B h σ) = ‖tpReflectL B h σ‖⁻¹ • B (dsProj p σ) := by
  rw [linkReflectL_eq, coe_linRaySmul, map_smul, dsProj_tpReflectL hB h hBp]

/-- `R̂` keeps the light-like directions, and the sign of `Q ∘ π_p`. -/
theorem minkQ_dsProj_linkReflectL (hB : B ∈ so12) (h : linRaySmul B p = -p)
    (hBp : B p = -(p : 𝕄)) (σ : Link p) :
    Causal.Flat.minkQ (dsProj p (linkReflectL B h σ)) =
      (‖tpReflectL B h σ‖⁻¹) ^ 2 * Causal.Flat.minkQ (dsProj p σ) := by
  rw [dsProj_linkReflectL hB h hBp, Causal.Flat.minkQ_smul, so12.minkQ_apply hB]

/-- The identification `θ_B = θ⁻ ∘ [B]` of `T_p HS²` (`θ⁻ = tangentNeg θ` at `−p`). -/
def tangentMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) (h : linRaySmul B p = -p) (θ : TpHS p ≃ₗ[ℝ] ℂ) :
    TpHS p ≃ₗ[ℝ] ℂ :=
  (tpMoveL B h).trans (tangentNeg p θ)

/-- `θ_B` is oriented when `θ` is (`det B = 1`, `B p = −p`; the time orientation is not used). -/
theorem isOrientedTangent_tangentMoveL (hB : B ∈ so12) (h : linRaySmul B p = -p)
    (hBp : B p = -(p : 𝕄)) {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ) :
    IsOrientedTangent p (tangentMoveL B h θ) := by
  intro w₁ w₂ h₁ h₂
  have h₁' : tpMk (-p) (B w₁) = (tangentNeg p θ).symm 1 := by
    rw [← tpMoveL_mk B h, show tpMk p w₁ = _ from h₁, tangentMoveL, LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply]
  have h₂' : tpMk (-p) (B w₂) = (tangentNeg p θ).symm Complex.I := by
    rw [← tpMoveL_mk B h, show tpMk p w₂ = _ from h₂, tangentMoveL, LinearEquiv.symm_trans_apply,
      LinearEquiv.apply_symm_apply]
  have := isOrientedTangent_tangentNeg p hθ _ _ h₁' h₂'
  rwa [coe_neg_hs, ← hBp, so12.vol3_apply hB] at this

/-- `B` reads `linkCover` through `θ_B` at `p` as `linkCover` through `θ⁻` at `−p`. -/
theorem linkMoveL_linkCover (h : linRaySmul B p = -p) (θ : TpHS p ≃ₗ[ℝ] ℂ) (t : ℝ) :
    linkMoveL B h (linkCover p (tangentMoveL B h θ) t) = linkCover (-p) (tangentNeg p θ) t := by
  apply Subtype.ext
  have hne : (tangentNeg p θ).symm (Circle.exp (Real.pi * t)) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 (Circle.coe_ne_zero _)
  have hne' : (tpMoveL B h).symm ((tangentNeg p θ).symm (Circle.exp (Real.pi * t))) ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 hne
  rw [coe_linkMoveL, coe_linkCover, coe_linkCover, tangentMoveL, LinearEquiv.symm_trans_apply,
    map_smul, LinearEquiv.apply_symm_apply,
    normalize_smul_pos (inv_pos.2 (norm_pos_iff.2 hne'))]

/-- **`R̂` read on `ℝP̃¹`**: `R̂ (linkCover θ t) = linkCover θ (−F t)` for some `F ∈ G̃`. -/
theorem exists_linkReflectL_linkCover (hB : B ∈ so12) (h : linRaySmul B p = -p)
    (hBp : B p = -(p : 𝕄)) {θ : TpHS p ≃ₗ[ℝ] ℂ} (hθ : IsOrientedTangent p θ) :
    ∃ F : GTilde, ∀ t, linkReflectL B h (linkCover p θ t) = linkCover p θ (-F t) := by
  obtain ⟨g₀, hg₀⟩ := linkToRP1_eq_smul p hθ (isOrientedTangent_tangentMoveL hB h hBp hθ)
  obtain ⟨F, hF⟩ := exists_rayLift p hg₀ 1
  refine ⟨F, fun t => ?_⟩
  rw [← one_smul (GammaP p) (linkCover p θ t), ← hF, linkReflectL_apply, linkMoveL_linkCover,
    linkCover_tangentNeg, Homeomorph.symm_apply_apply]

end ReflectL

/-! ## 6. The time-reversing half-turn `−s_u` about a non-null vector `u` -/

section NegRefl

/-- `v ↦ (2 B(v, u)/Q(u)) u − v`: minus the reflection `s_u` in `u^⊥`. -/
def negReflLin (u : 𝕄) : 𝕄 →ₗ[ℝ] 𝕄 where
  toFun v := (2 * Causal.Flat.minkB v u / Causal.Flat.minkQ u) • u - v
  map_add' v w := by
    rw [Causal.Flat.minkB_add_left, mul_add, add_div, add_smul]; abel
  map_smul' c v := by
    rw [Causal.Flat.minkB_smul_left, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem negReflLin_apply (u v : 𝕄) :
    negReflLin u v = (2 * Causal.Flat.minkB v u / Causal.Flat.minkQ u) • u - v := rfl

theorem minkB_negReflLin {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) (v : 𝕄) :
    Causal.Flat.minkB (negReflLin u v) u = Causal.Flat.minkB v u := by
  rw [negReflLin_apply, Causal.Flat.minkB_sub_left, Causal.Flat.minkB_smul_left,
    ← Causal.Flat.minkQ_eq_minkB]
  field_simp
  ring

theorem negReflLin_involutive {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) :
    Function.Involutive (negReflLin u) := fun v => by
  rw [negReflLin_apply (u := u) (v := negReflLin u v), minkB_negReflLin hu, negReflLin_apply]
  abel

/-- **`−s_u`**, for `Q(u) ≠ 0`: `u ↦ u` and `−1` on `u^⊥`. -/
def negRefl (u : 𝕄) (hu : Causal.Flat.minkQ u ≠ 0) : 𝕄 ≃ₗ[ℝ] 𝕄 :=
  LinearEquiv.ofInvolutive (negReflLin u) (negReflLin_involutive hu)

theorem negRefl_apply {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) (v : 𝕄) :
    negRefl u hu v = (2 * Causal.Flat.minkB v u / Causal.Flat.minkQ u) • u - v := rfl

theorem negRefl_apply_self {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) : negRefl u hu u = u := by
  rw [negRefl_apply, ← Causal.Flat.minkQ_eq_minkB, mul_div_assoc, div_self hu, mul_one, two_smul,
    add_sub_cancel_right]

theorem negRefl_apply_of_orth {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) {v : 𝕄}
    (hv : Causal.Flat.minkB v u = 0) : negRefl u hu v = -v := by
  rw [negRefl_apply, hv, mul_zero, zero_div, zero_smul, zero_sub]

theorem minkQ_negRefl {u : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) (v : 𝕄) :
    Causal.Flat.minkQ (negRefl u hu v) = Causal.Flat.minkQ v := by
  rw [negRefl_apply, Causal.Flat.minkQ_eq_minkB, Causal.Flat.minkQ_eq_minkB v,
    Causal.Flat.minkB_sub_left, Causal.Flat.minkB_sub_right, Causal.Flat.minkB_sub_right,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_right, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB u, Causal.Flat.minkB_comm u v]
  field_simp
  ring

theorem vol3_swap12 (u v w : 𝕄) : vol3 u v w = -vol3 v u w := by
  rw [vol3_eq, vol3_eq]; ring

theorem vol3_self23 (u v : 𝕄) : vol3 u v v = 0 := by
  rw [vol3_eq]; ring

theorem vol3_neg_neg23 (u v w : 𝕄) : vol3 u (-v) (-w) = vol3 u v w := by
  rw [vol3_neg_right]
  have : vol3 u (-v) w = -vol3 u v w := by
    have := vol3_smul_mid u v w (-1)
    rwa [neg_one_smul, neg_one_mul] at this
  rw [this, neg_neg]

/-- **`−s_u ∈ SO(1,2)`** when `u^⊥` contains a non-null `q`. -/
theorem negRefl_mem_so12 {u q : 𝕄} (hu : Causal.Flat.minkQ u ≠ 0) (hq : Causal.Flat.minkQ q ≠ 0)
    (hqu : Causal.Flat.minkB q u = 0) : negRefl u hu ∈ so12 := by
  refine ⟨minkQ_negRefl hu, ?_⟩
  set n := lcross q u
  have hnu : Causal.Flat.minkB n u = 0 := by rw [minkB_lcross, vol3_self23]
  have hQn : Causal.Flat.minkQ n = -(Causal.Flat.minkQ q * Causal.Flat.minkQ u) := by
    rw [minkQ_lcross, hqu]; ring
  have hv : vol3 u q n = Causal.Flat.minkQ q * Causal.Flat.minkQ u := by
    rw [vol3_swap12, ← minkB_lcross, ← Causal.Flat.minkQ_eq_minkB, hQn, neg_neg]
  have := vol3_map (negRefl u hu : 𝕄 →ₗ[ℝ] 𝕄) u q n
  have e : vol3 ((negRefl u hu : 𝕄 →ₗ[ℝ] 𝕄) u) ((negRefl u hu : 𝕄 →ₗ[ℝ] 𝕄) q)
      ((negRefl u hu : 𝕄 →ₗ[ℝ] 𝕄) n) = vol3 u q n := by
    show vol3 (negRefl u hu u) (negRefl u hu q) (negRefl u hu n) = _
    rw [negRefl_apply_self, negRefl_apply_of_orth hu hqu, negRefl_apply_of_orth hu hnu,
      vol3_neg_neg23]
  rw [e, hv] at this
  have h0 : Causal.Flat.minkQ q * Causal.Flat.minkQ u ≠ 0 := mul_ne_zero hq hu
  have := mul_right_cancel₀ h0 ((one_mul _).trans this)
  exact this.symm

end NegRefl

/-! ## 7. The antipodal link through a move of `SO(1,2)` fixing a developed direction -/

section IsoSO

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **The antipodal link through a move of `SO(1,2)` whose reflection fixes one developed
direction**: at `p ∈ dS²`, if `B ∈ SO(1,2)` with `B · p = −p` is such that `R̂ = ℓ(−p)^{-1} ∘ B`
fixes `linkCover θ (D s₀)` for some `s₀`, then some homeomorphism `φ : L → L` is an isomorphism
of `L` onto its antipodal circle `L⁻` (the link of `−p̄`) through `B`. Every type of space-like
link is covered (Misner included). The proof is the one of
`GX.GammaLinkCircle.IsLiftedDev.exists_isIsoVia_antipode`, with the time orientation replaced by
the fixed direction: `R̂` lifts to `t ↦ −F t`, which conjugates `f` to `f⁻¹`; at degree `0` the
developed interval `]x₀, x₁[` is the one between consecutive light-like lifts through `D s₀`,
and `−F − 2i` maps it onto itself since `−F (D s₀) = D s₀ + 2i`. -/
theorem GammaLinkCircle.IsLiftedDev.exists_isIsoViaSO_antipode_of_fixed
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (s₀ : ℝ)
    (hfix : linkReflectL (B : 𝕄 ≃ₗ[ℝ] 𝕄) hB (linkCover C.pt θ (D s₀)) = linkCover C.pt θ (D s₀)) :
    ∃ φ : L ≃ₜ L, C.IsIsoViaSO C.antipode B hB φ := by
  have hB' : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = -C.pt := hB
  have hBs : (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∈ so12 := B.2
  have hBp := apply_eq_neg_of_linRaySmul_eq_neg hp hBs hB'
  obtain ⟨hE, hDc, hDm, hd, hDf⟩ := h
  obtain ⟨F, hRF⟩ := exists_linkReflectL_linkCover hBs hB' hBp hθ
  obtain ⟨ρ, hρ⟩ := GammaLinkCircle.IsLiftedDev.exists_linkCover_apply ⟨hE, hDc, hDm, hd, hDf⟩
  have hρi : ∀ t, linkCover C.pt θ (f⁻¹ t) = ρ⁻¹ • linkCover C.pt θ t := fun t => by
    rw [eq_inv_smul_iff, ← hρ, GTilde.apply_inv_apply]
  have hFc : Continuous fun t => -F t := (GTilde.continuous F).neg
  -- `R̂` keeps `Q ∘ π_p = 0`
  have hPK : ∀ t, Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ (-F t))) = 0 ↔
      Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) = 0 := fun t => by
    rw [← hRF, minkQ_dsProj_linkReflectL hBs hB' hBp]
    have hc : (‖tpReflectL (B : 𝕄 ≃ₗ[ℝ] 𝕄) hB' (linkCover C.pt θ t)‖⁻¹) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (inv_ne_zero (norm_ne_zero_iff.2 ((LinearEquiv.map_ne_zero_iff _).2
        (raySphere_ne_zero _))))
    exact ⟨fun h0 => (mul_eq_zero.1 h0).resolve_left hc, fun h0 => by rw [h0, mul_zero]⟩
  -- 1. `−F (f t) = f⁻¹ (−F t) + 2n`
  obtain ⟨n, hn⟩ := linkCover_lift_eq C.pt (θ := θ) (g₁ := fun t => -F (f t))
    (g₂ := fun t => f⁻¹ (-F t)) (hFc.comp (GTilde.continuous f))
    ((GTilde.continuous f⁻¹).comp hFc) (fun t => by
      rw [← hRF (f t), hρ t, linkReflectL_smul hp hBs hB', hRF t, hρi])
  -- 2. `f` moves every light-like lift by the same `2m`
  obtain ⟨n₁, -, hn₁, -, -⟩ := exists_two_null hp
  obtain ⟨t₀, ht₀⟩ := linkCover_surjective C.pt θ n₁
  have hnull0 : Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t₀)) = 0 := ht₀ ▸ hn₁
  obtain ⟨m, hm⟩ := (linkCover_eq_linkCover_iff C.pt θ).1
    (show linkCover C.pt θ t₀ = linkCover C.pt θ (f t₀) by rw [hρ, smul_eq_of_deSitter hp hnull0])
  have hfnull : ∀ t, Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) = 0 →
      f t = t + 2 * m := fun t ht => by
    set g : GTilde := GTilde.delta ^ (-(2 * m)) * f with hg_def
    have hgt : ∀ x, g x = f x - 2 * m := fun x => by
      rw [hg_def, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; ring
    have hgl : ∀ x, linkCover C.pt θ (g x) = ρ • linkCover C.pt θ x := fun x => by
      rw [hgt, ← hρ, show f x - 2 * (m : ℝ) = f x + 2 * ((-m : ℤ) : ℝ) by push_cast; ring,
        linkCover_add_two_mul]
    have hg0 : g t₀ = t₀ := by rw [hgt, hm]; ring
    have hgfix : g t = t := by
      by_cases hρ1 : ρ = 1
      · obtain ⟨k, hk⟩ := linkCover_lift_eq C.pt (θ := θ) (g₁ := fun x => g x) (g₂ := id)
          (GTilde.continuous g) continuous_id (fun x => by
            simp only [id]; rw [hgl, hρ1, one_smul])
        have hk0 : (k : ℝ) = 0 := by have := hk t₀; simp only [id] at this; linarith
        have := hk t
        simp only [id] at this
        rw [this, hk0, mul_zero, add_zero]
      · exact (fixed_iff_null hp hρ1 hgl ⟨t₀, hg0⟩ t).2 ht
    rw [hgt] at hgfix
    linarith
  -- 3. hence `−F ∘ f = f⁻¹ ∘ −F`
  have hK0 : Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ (-F t₀))) = 0 := (hPK t₀).2 hnull0
  have hn0 : (n : ℝ) = 0 := by
    have e := hn t₀
    have e1 : F (f t₀) = F t₀ + 2 * m := by
      rw [hm]; have := GTilde.map_add_int F t₀ (2 * m); push_cast at this; exact this
    have e2 : f⁻¹ (-F t₀) = -F t₀ - 2 * m := by
      have h1 := hfnull _ hK0
      have h2 : f (-F t₀ - 2 * m) = -F t₀ := by
        have := GTilde.map_add_int f (-F t₀) (-(2 * m))
        push_cast at this
        rw [sub_eq_add_neg, this, h1]; ring
      conv_lhs => rw [← h2]
      exact GTilde.inv_apply_apply _ _
    rw [e1, e2] at e
    linarith
  have hstar : ∀ t, -F (f t) = f⁻¹ (-F t) := fun t => by rw [hn t, hn0, mul_zero, add_zero]
  -- 4. `−F − 2j` maps the developed interval `range D` onto itself
  have hFi : ∀ y, -F (F⁻¹ (-y)) = y := fun y => by rw [GTilde.apply_inv_apply, neg_neg]
  have hFa : StrictAnti fun t => -F t := fun a b hab => neg_lt_neg (GTilde.strictMono F hab)
  obtain ⟨j, hj⟩ : ∃ j : ℤ, (fun t => -F t - 2 * j) '' range D = range D := by
    letI := C.rp1ChartedSpace θ
    haveI := C.rp1_hasGroupoid θ
    have hsurj : (fun t => -F t - 2 * ((0 : ℤ) : ℝ)) '' univ = univ := by
      refine eq_univ_of_forall fun y => ⟨F⁻¹ (-y), mem_univ _, ?_⟩
      simp only [Int.cast_zero, mul_zero, sub_zero]
      exact hFi y
    rcases (GammaLinkCircle.IsLiftedDev.isLiftedDevPair ⟨hE, hDc, hDm, hd, hDf⟩).exhaust with
      ⟨-, hD⟩ | ⟨-, -, -, -, -, -, hD⟩ | ⟨hpf, x₀, x₁, -, hx₀, hx₁, hD, -, -⟩
    · exact ⟨0, by rw [hD]; exact hsurj⟩
    · exact ⟨0, by rw [hD]; exact hsurj⟩
    -- degree `0`: the developed image is `]x₀, x₁[`
    have hne1 : GTilde.toPSL f ≠ 1 := by
      rcases hpf with hpar | hh
      · exact hpar.2
      · exact hh.toPSL_ne_one
    have hρ1 : ρ ≠ 1 := by
      rintro rfl
      exact hne1 (by rw [toPSL_eq_of_linkCover hρ, map_one]; rfl)
    have hfn := fixed_iff_null hp hρ1 hρ ⟨x₀, hx₀⟩
    let P : ℝ → Prop := fun t => Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) = 0
    have hP2 : ∀ (t : ℝ) (i : ℤ), P (t - 2 * i) ↔ P t := fun t i => by
      show Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ (t - 2 * i))) = 0 ↔
        Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ t)) = 0
      rw [show t - 2 * (i : ℝ) = t + 2 * ((-i : ℤ) : ℝ) by push_cast; ring, linkCover_add_two_mul]
    -- no light-like lift inside the developed interval (`f` has no fixed point there)
    have hnotP : ∀ t ∈ Ioo x₀ x₁, ¬ P t := fun t ht hPt => by
      rw [← hD] at ht
      obtain ⟨s, rfl⟩ := ht
      have h1 := (hfn (D s)).2 hPt
      rw [← hDf] at h1
      exact (hDm (lt_add_one s)).ne' h1
    have hP₀ : P x₀ := (hfn x₀).1 hx₀
    have hP₁ : P x₁ := (hfn x₁).1 hx₁
    -- `−F (D s₀) = D s₀ + 2i`
    have hDs₀ : D s₀ ∈ Ioo x₀ x₁ := hD ▸ mem_range_self s₀
    have hlc : linkCover C.pt θ (D s₀) = linkCover C.pt θ (-F (D s₀)) := by
      rw [← hRF, hfix]
    obtain ⟨i, hi⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 hlc
    refine ⟨i, ?_⟩
    have himg : (fun t => -F t - 2 * i) '' Ioo x₀ x₁ = Ioo (-F x₁ - 2 * i) (-F x₀ - 2 * i) := by
      ext y
      constructor
      · rintro ⟨t, ht, rfl⟩
        exact ⟨by linarith [hFa ht.2], by linarith [hFa ht.1]⟩
      · intro hy
        refine ⟨F⁻¹ (-(y + 2 * i)), ⟨?_, ?_⟩, ?_⟩
        · by_contra hc
          have := hFa.antitone (not_lt.1 hc)
          rw [hFi] at this
          linarith [hy.2]
        · by_contra hc
          have := hFa.antitone (not_lt.1 hc)
          rw [hFi] at this
          linarith [hy.1]
        · simp only
          rw [hFi]; ring
    rw [hD, himg]
    refine Ioo_eq_of_ends (P := P) ((hP2 _ _).2 ((hPK _).2 hP₁)) ((hP2 _ _).2 ((hPK _).2 hP₀))
      hP₀ hP₁ (fun t ht hPt => ?_) hnotP (t := D s₀) ?_ hDs₀
    · rw [← himg] at ht
      obtain ⟨u, hu, rfl⟩ := ht
      exact hnotP u hu ((hPK u).1 ((hP2 _ _).1 hPt))
    · rw [← himg]
      exact ⟨D s₀, hDs₀, by simp only; rw [hi]; ring⟩
  -- 5. `Φ = D⁻¹ ∘ K ∘ D`, `K = −F − 2j`, decreasing, `Φ (s + 1) = Φ s − 1`
  set K : ℝ → ℝ := fun t => -F t - 2 * j with hK_def
  have hKa : StrictAnti K := fun a b hab => by
    simp only [K]; linarith [GTilde.strictMono F hab]
  have hKlc : ∀ t, linkCover C.pt θ (K t) =
      linkReflectL (B : 𝕄 ≃ₗ[ℝ] 𝕄) hB' (linkCover C.pt θ t) := fun t => by
    rw [hRF]
    simp only [K]
    rw [show -F t - 2 * (j : ℝ) = -F t + 2 * ((-j : ℤ) : ℝ) by push_cast; ring,
      linkCover_add_two_mul]
  have hKf : ∀ t, K (f t) = f⁻¹ (K t) := fun t => by
    simp only [K]
    rw [hstar, show -F t - 2 * (j : ℝ) = -F t + ((-(2 * j) : ℤ) : ℝ) by push_cast; ring,
      GTilde.map_add_int]
    push_cast; ring
  have hKfi : ∀ t, K (f⁻¹ t) = f (K t) := fun t => by
    have := hKf (f⁻¹ t)
    rw [GTilde.apply_inv_apply] at this
    rw [this, GTilde.apply_inv_apply]
  have hDi : ∀ s, D (s - 1) = f⁻¹ (D s) := fun s => by
    have := hDf (s - 1)
    rw [sub_add_cancel] at this
    rw [this, GTilde.inv_apply_apply]
  have hex : ∀ s, ∃ s', D s' = K (D s) := fun s => by
    have : K (D s) ∈ range D := hj ▸ mem_image_of_mem K (mem_range_self s)
    obtain ⟨s', hs'⟩ := this
    exact ⟨s', hs'⟩
  have hex' : ∀ t, ∃ s, K (D s) = D t := fun t => by
    have : D t ∈ K '' range D := hj.symm ▸ mem_range_self t
    obtain ⟨_, ⟨s, rfl⟩, hs⟩ := this
    exact ⟨s, hs⟩
  choose Φ hΦ using hex
  choose Ψ hΨ using hex'
  have hΦΨ : ∀ t, Φ (Ψ t) = t := fun t => hDm.injective (by rw [hΦ, hΨ])
  have hΨΦ : ∀ s, Ψ (Φ s) = s := fun s => hDm.injective (hKa.injective (by rw [hΨ, hΦ]))
  have hΦa : StrictAnti Φ := fun a b hab => by
    rw [← hDm.lt_iff_lt, hΦ, hΦ]; exact hKa (hDm hab)
  have hΨa : StrictAnti Ψ := fun a b hab => by
    rw [← hKa.lt_iff_gt.trans hDm.lt_iff_lt, hΨ, hΨ]; exact hDm hab
  have hΦc : Continuous Φ := by
    have hm : Monotone fun s => -Φ s := fun a b hab => neg_le_neg (hΦa.antitone hab)
    have := hm.continuous_of_surjective fun y => ⟨Ψ (-y), by simp only [hΦΨ, neg_neg]⟩
    simpa using this.neg
  have hΨc : Continuous Ψ := by
    have hm : Monotone fun t => -Ψ t := fun a b hab => neg_le_neg (hΨa.antitone hab)
    have := hm.continuous_of_surjective fun y => ⟨Φ (-y), by simp only [hΨΦ, neg_neg]⟩
    simpa using this.neg
  have hΦ1 : ∀ s, -Φ (s + 1) = -Φ s + 1 := fun s => by
    have : Φ (s + 1) = Φ s - 1 := hDm.injective (by rw [hΦ, hDf, hKf, ← hΦ, hDi])
    rw [this]; ring
  have hΨ1 : ∀ t, -Ψ (t + 1) = -Ψ t + 1 := fun t => by
    have : Ψ (t + 1) = Ψ t - 1 := hDm.injective (hKa.injective (by
      rw [hΨ, hDi, hKfi, hΨ, hDf]))
    rw [this]; ring
  have hΦn : ∀ s (m : ℤ), Φ (s + m) = Φ s + ((-m : ℤ) : ℝ) := fun s m => by
    have := map_add_int_of_add_one (Φ := fun s => -Φ s) hΦ1 s m
    push_cast; linarith
  have hΨn : ∀ t (m : ℤ), Ψ (t + m) = Ψ t + ((-m : ℤ) : ℝ) := fun t m => by
    have := map_add_int_of_add_one (Φ := fun t => -Ψ t) hΨ1 t m
    push_cast; linarith
  -- 6. descend `Φ` and `Ψ` to `L`
  let φ₀ : L → L := fun x => E (Φ (Classical.choose (hE.surjective x)))
  let ψ₀ : L → L := fun y => E (Ψ (Classical.choose (hE.surjective y)))
  have hφ₀ : ∀ s, φ₀ (E s) = E (Φ s) := fun s => by
    have hs := Classical.choose_spec (hE.surjective (E s))
    show E (Φ (Classical.choose (hE.surjective (E s)))) = E (Φ s)
    generalize Classical.choose (hE.surjective (E s)) = s₁ at hs ⊢
    obtain ⟨m, hm⟩ := hE.fiber _ s hs
    rw [hm, hΦn, hE.add_int]
  have hψ₀ : ∀ t, ψ₀ (E t) = E (Ψ t) := fun t => by
    have ht := Classical.choose_spec (hE.surjective (E t))
    show E (Ψ (Classical.choose (hE.surjective (E t)))) = E (Ψ t)
    generalize Classical.choose (hE.surjective (E t)) = t₁ at ht ⊢
    obtain ⟨m, hm⟩ := hE.fiber _ t ht
    rw [hm, hΨn, hE.add_int]
  have hqE := hE.isCoveringMap.isQuotientMap hE.surjective
  have hφc : Continuous φ₀ := hqE.continuous_iff.2 (by
    have : φ₀ ∘ E = E ∘ Φ := funext hφ₀
    rw [this]; exact hE.isCoveringMap.continuous.comp hΦc)
  have hψc : Continuous ψ₀ := hqE.continuous_iff.2 (by
    have : ψ₀ ∘ E = E ∘ Ψ := funext hψ₀
    rw [this]; exact hE.isCoveringMap.continuous.comp hΨc)
  let φ : L ≃ₜ L :=
    { toFun := φ₀
      invFun := ψ₀
      left_inv := fun x => by
        obtain ⟨s, rfl⟩ := hE.surjective x
        rw [hφ₀, hψ₀, hΨΦ]
      right_inv := fun y => by
        obtain ⟨t, rfl⟩ := hE.surjective y
        rw [hψ₀, hφ₀, hΦΨ]
      continuous_toFun := hφc
      continuous_invFun := hψc }
  -- 7. in the charts, `φ` reads as `B` followed by an element of `Γ_{−p}`
  refine ⟨φ, fun x => ?_⟩
  obtain ⟨s, rfl⟩ := hE.surjective x
  obtain ⟨A₁, hA₁⟩ := hd s
  obtain ⟨A₂, hA₂⟩ := hd (Φ s)
  let A : GammaP C.antipode.pt := gammaNeg C.pt (A₂⁻¹ * A₁⁻¹)
  have hev : ∀ᶠ s' in 𝓝 s,
      @chartAt (Link C.antipode.pt) _ L _ C.antipode.atlas (φ (E s)) (φ (E s')) =
        A • linkMoveL (B : 𝕄 ≃ₗ[ℝ] 𝕄) hB (@chartAt (Link C.pt) _ L _ C.atlas (E s) (E s')) := by
    filter_upwards [hA₁, hΦc.continuousAt.eventually hA₂] with s' h1 h2
    simp only [Function.comp_apply] at h1 h2
    rw [C.antipode_chartAt]
    show linkNeg C.pt (@chartAt (Link C.pt) _ L _ C.atlas (φ₀ (E s)) (φ₀ (E s'))) = _
    rw [hφ₀, hφ₀, eq_inv_smul_iff.2 h2.symm, hΦ, hKlc, h1, linkReflectL_smul hp hBs hB',
      smul_smul, linkNeg_smul, linkReflectL_apply, Homeomorph.apply_symm_apply]
    rfl
  exact ⟨A, Filter.mem_of_superset
    (hE.isCoveringMap.isOpenMap.image_mem_nhds hev) (by rintro _ ⟨s', hs', rfl⟩; exact hs')⟩

end IsoSO

/-! ## 8. The space-like sentence in the `SO(1,2)` form: every space-like link, Misner included -/

section SpacelikeSO

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **Through `−s_u`, `u` the direction of a non-null developed point**: at `p ∈ dS²`, if the
developed direction `σ₀ = linkCover θ (D s₀)` is not light-like, `u = π_p σ₀ ⊥ p`, the half-turn
`B = −s_u ∈ SO(1,2)` sends `p` to `−p`, and its reflection `R̂` fixes `σ₀`
(`π_p (R σ₀) = B u = u`); hence `L` is isomorphic to `L⁻` through `B`. -/
theorem GammaLinkCircle.IsLiftedDev.exists_so12_isIsoViaSO_antipode_of_ne
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (s₀ : ℝ) (hs₀ : Causal.Flat.minkQ (dsProj C.pt (linkCover C.pt θ (D s₀))) ≠ 0) :
    ∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
      C.IsIsoViaSO C.antipode B hB φ := by
  set σ₀ := linkCover C.pt θ (D s₀)
  set u := dsProj C.pt σ₀
  have hQp : 0 < Causal.Flat.minkQ (C.pt : 𝕄) := hp
  have hpu : Causal.Flat.minkB (C.pt : 𝕄) u = 0 := minkB_dsProj C.pt σ₀
  have hBs : negRefl u hs₀ ∈ so12 := negRefl_mem_so12 hs₀ hQp.ne' hpu
  have hBp : negRefl u hs₀ (C.pt : 𝕄) = -(C.pt : 𝕄) := negRefl_apply_of_orth hs₀ hpu
  have hB : linRaySmul (negRefl u hs₀) C.pt = -C.pt := linRaySmul_eq_neg_of_apply_neg hBp
  refine ⟨⟨negRefl u hs₀, hBs⟩, hB, h.exists_isIsoViaSO_antipode_of_fixed hθ hp ⟨_, hBs⟩ hB s₀ ?_⟩
  -- `R̂` fixes `σ₀`
  show linkReflectL (negRefl u hs₀) hB σ₀ = σ₀
  have hR : tpReflectL (negRefl u hs₀) hB σ₀ = σ₀ := dsProj_injective C.pt hQp.ne' (by
    rw [dsProj_tpReflectL hBs hB hBp, negRefl_apply_self])
  rw [linkReflectL_eq]
  exact linRaySmul_eq_iff.2 ⟨1, one_pos, by rw [one_smul]; exact hR⟩

/-- **Misner links, through `SO(1,2)`**: at `p ∈ dS²`, a Misner link (developed image
space-like, l.876–878) is isomorphic to its antipodal link through some `B ∈ SO(1,2)` with
`B · p = −p`. -/
theorem GammaLinkCircle.IsLiftedDev.exists_so12_isIsoViaSO_antipode_of_misner
    (hθ : IsOrientedTangent C.pt θ) (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hS : linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}) :
    ∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
      C.IsIsoViaSO C.antipode B hB φ :=
  h.exists_so12_isIsoViaSO_antipode_of_ne hθ hp 0 (hS ⟨D 0, mem_range_self 0, rfl⟩).ne'

/-- **For a Misner link every such `B` reverses the time orientation**: an `SO(1,2)`-moved
isomorphism of a Misner link onto its antipodal link is through `B ∉ SO₀(1,2)`
(`GX.GammaLinkCircle.IsLiftedDev.not_isIsoVia_antipode`). -/
theorem GammaLinkCircle.IsLiftedDev.not_mem_lorentz_of_isIsoViaSO_antipode
    (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .deSitter)
    (hS : linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)})
    (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L)
    (hφ : C.IsIsoViaSO C.antipode B hB φ) :
    (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∉ Causal.Flat.lorentz 2 ∧ IsTimeReversing (B : 𝕄 ≃ₗ[ℝ] 𝕄) := by
  have hn : (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∉ Causal.Flat.lorentz 2 := fun hmem =>
    h.not_isIsoVia_antipode hp hS ⟨_, hmem⟩ hB φ hφ
  exact ⟨hn, isTimeReversing_of_not_mem_lorentz B.2 hn⟩

/-- **`bbsrem:p_p`, the space-like sentence in the `SO(1,2)` form** (l.936–937, with moves in
`SO(1,2)`, DEC-228 (a)): at every `p ∈ dS²`, **every** `(Γ_p, ℓ(p))`-circle `L` is isomorphic to its
antipodal circle `L⁻` (the link of `−p̄`) through some `B ∈ SO(1,2)` with `B · p = −p`. For a
non-Misner `L` a move of `SO₀(1,2)` does it (`GX.GammaLinkCircle.IsLiftedDev.exists_isIsoVia_antipode`);
for a Misner `L`, the time-reversing half-turn of `GX.GammaLinkCircle.IsLiftedDev.exists_so12_isIsoViaSO_antipode_of_ne`. -/
theorem GammaLinkCircle.exists_so12_isIsoViaSO_antipode (C : GammaLinkCircle L)
    (hp : C.pt ∈ HS.piece 2 .deSitter) :
    ∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
      C.IsIsoViaSO C.antipode B hB φ := by
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨E, D, f, h⟩ := C.exists_isLiftedDev θ
  by_cases hS : linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}
  · exact h.exists_so12_isIsoViaSO_antipode_of_misner hθ hp hS
  · obtain ⟨B₀, hB₀⟩ := exists_smul_eq_neg hp
    obtain ⟨φ, hφ⟩ := h.exists_isIsoVia_antipode hθ hp hS B₀ hB₀
    exact ⟨⟨_, lorentz_le_so12 B₀.2⟩, hB₀, φ, (C.isIsoViaSO_iff C.antipode B₀ hB₀ φ).2 hφ⟩

end SpacelikeSO

/-! ## 9. The instance, a concrete time-reversing move, and the assembly -/

section Instance

/-- **The instance** (the target's): at every `p ∈ dS²` there is a Misner `(Γ_p, ℓ(p))`-circle `L`
whose antipodal link `L⁻` is isomorphic to `L` through some `B ∈ SO(1,2)` with `B · p = −p`;
every such `B` lies outside `SO₀(1,2)` and reverses the time orientation; and no move of
`SO₀(1,2)` makes them isomorphic (`GX.exists_misner_not_isIsoVia_antipode`). -/
theorem exists_misner_isIsoViaSO_antipode {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D f ∧ GTilde.IsHyperbolic f ∧
        (∃ x, f x = x) ∧
        linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}) ∧
      (∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        C.IsIsoViaSO C.antipode B hB φ) ∧
      (∀ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        C.IsIsoViaSO C.antipode B hB φ →
          (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∉ Causal.Flat.lorentz 2 ∧ IsTimeReversing (B : 𝕄 ≃ₗ[ℝ] 𝕄)) ∧
      ∀ (B : Causal.Flat.lorentz 2) (hB : B • C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        ¬ C.IsIsoVia C.antipode B hB φ := by
  obtain ⟨L, _, C, hCp, θ, E, D, f, hθ, h, hh, hfix, hS⟩ := exists_misner hp
  have hp' : C.pt ∈ HS.piece 2 .deSitter := hCp ▸ hp
  exact ⟨L, inferInstance, C, hCp, ⟨θ, E, D, f, hθ, h, hh, hfix, hS⟩,
    h.exists_so12_isIsoViaSO_antipode_of_misner hθ hp' hS,
    fun B hB φ hφ => h.not_mem_lorentz_of_isIsoViaSO_antipode hp' hS B hB φ hφ,
    fun B hB φ => h.not_isIsoVia_antipode hp' hS B hB φ⟩

/-- The point `p₀ = [(0, 1, 0)]` of `dS²`. -/
def dsPt : HS 2 :=
  ⟨mink3 0 1 0, mem_sphere_zero_iff_norm.2 (by
    simp [mink3, Prod.norm_def, EuclideanSpace.norm_eq, Fin.sum_univ_two])⟩

theorem dsPt_mem : dsPt ∈ HS.piece 2 .deSitter := by
  show 0 < Causal.Flat.minkQ (mink3 0 1 0)
  rw [minkQ_two]; simp

theorem minkQ_ey : Causal.Flat.minkQ (mink3 0 0 1) ≠ 0 := by
  rw [minkQ_two]; simp

/-- **The concrete time-reversing move** `diag(−1, −1, 1)` in the coordinates `(t, x, y)`:
`−s_{e_y}`. -/
def timeRevY : 𝕄 ≃ₗ[ℝ] 𝕄 := negRefl (mink3 0 0 1) minkQ_ey

theorem timeRevY_apply (t x y : ℝ) : timeRevY (mink3 t x y) = mink3 (-t) (-x) y := by
  rw [timeRevY, negRefl_apply, minkB_two, minkQ_two]
  refine mink3_ext ?_ ?_ ?_ <;> simp; ring

/-- `diag(−1, −1, 1) ∈ SO(1,2) ∖ SO₀(1,2)`, sends `p₀` to `−p₀`, and reverses the time
orientation. -/
theorem timeRevY_spec :
    timeRevY ∈ so12 ∧ timeRevY ∉ Causal.Flat.lorentz 2 ∧ IsTimeReversing timeRevY ∧
      linRaySmul timeRevY dsPt = -dsPt := by
  have hmem : timeRevY ∈ so12 := negRefl_mem_so12 minkQ_ey (q := mink3 0 1 0)
    (by rw [minkQ_two]; simp) (by rw [minkB_two]; simp)
  have hr : IsTimeReversing timeRevY := by
    rcases so12_orthochronous_or_timeReversing hmem with h | h
    · exfalso
      have := (h _ isFutureTimelike_timeUnit).1
      rw [timeUnit_eq, timeRevY_apply] at this
      simp at this
      linarith
    · exact h
  refine ⟨hmem, fun h => hr.not_isOrthochronous (mem_lorentz_iff.1 h).2, hr,
    linRaySmul_eq_neg_of_apply_neg ?_⟩
  show timeRevY (mink3 0 1 0) = -mink3 0 1 0
  rw [timeRevY_apply]
  refine mink3_ext ?_ ?_ ?_ <;> simp

/-- The instance at `p₀ = [(0, 1, 0)]`. -/
theorem exists_misner_isIsoViaSO_antipode_dsPt :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = dsPt ∧
      (∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D f ∧ GTilde.IsHyperbolic f ∧
        (∃ x, f x = x) ∧
        linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}) ∧
      (∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        C.IsIsoViaSO C.antipode B hB φ) ∧
      (∀ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        C.IsIsoViaSO C.antipode B hB φ →
          (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∉ Causal.Flat.lorentz 2 ∧ IsTimeReversing (B : 𝕄 ≃ₗ[ℝ] 𝕄)) ∧
      ∀ (B : Causal.Flat.lorentz 2) (hB : B • C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        ¬ C.IsIsoVia C.antipode B hB φ :=
  exists_misner_isIsoViaSO_antipode dsPt_mem

end Instance

section Assembly

/-- **`bbsrem:p_p` (`colI_v1.tex:934–942`) in its ruled form** (DEC-228 (a)): every sentence of
`GX.GammaLinkCircle.bbsrem_p_p` (the group of record `SO₀(1,2)`: the space-like sentence in the
proved form « isomorphic through every move iff `L` is not Misner »), and **beside it the `SO(1,2)`
form, where the sentence holds as printed**: at `p ∈ dS²`, the links of `p̄` and `−p̄` are always
isomorphic through some `B ∈ SO(1,2)` with `B · p = −p`, and for a Misner link every such `B`
reverses the time orientation. -/
theorem GammaLinkCircle.bbsrem_p_p_so12 {L : Type*} [TopologicalSpace L] (C : GammaLinkCircle L) :
    (GammaP C.antipode.pt = GammaP C.pt ∧
    (∀ Δ : C.DevData,
      Δ.suspStructure.IsIso Δ.antipode.suspStructure (BiSusp.flip (S := L)).toOpenPartialHomeomorph) ∧
    (haveI := C.nonempty
     BiSusp.flip (BiSusp.south L) = BiSusp.north L ∧ BiSusp.flip (BiSusp.north L) = BiSusp.south L) ∧
    ((C.pt ∈ HS.piece 2 .hypPlus → C.antipode.pt ∈ HS.piece 2 .hypMinus) ∧
      (C.pt ∈ HS.piece 2 .hypMinus → C.antipode.pt ∈ HS.piece 2 .hypPlus)) ∧
    ((C.pt ∈ HS.piece 2 .bdPlus → C.antipode.pt ∈ HS.piece 2 .bdMinus) ∧
      (C.pt ∈ HS.piece 2 .bdMinus → C.antipode.pt ∈ HS.piece 2 .bdPlus) ∧
      (C.pt ∈ HS.piece 2 .deSitter → C.antipode.pt ∈ HS.piece 2 .deSitter)) ∧
    (∀ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde) (k : ℤ) (g : GTilde),
      IsOrientedTangent C.pt θ → C.IsLiftedDev θ E D f → (∃ x, g x = x) →
      f = GTilde.delta ^ k * g →
      ∃ (θ' : TpHS C.antipode.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L) (D' : ℝ → ℝ) (f' g' : GTilde),
        IsOrientedTangent C.antipode.pt θ' ∧ C.antipode.IsLiftedDev θ' E' D' f' ∧
        (∃ x, g' x = x) ∧ f' = GTilde.delta ^ k * g' ∧
        (GTilde.IsParabolic g' ↔ GTilde.IsParabolic g) ∧
        (GTilde.IsHyperbolic g' ↔ GTilde.IsHyperbolic g) ∧
        ∀ (θ'' : TpHS C.antipode.pt ≃ₗ[ℝ] ℂ) (E'' : ℝ → L) (D'' : ℝ → ℝ) (f'' : GTilde) (k'' : ℤ)
          (g'' : GTilde), IsOrientedTangent C.antipode.pt θ'' →
          C.antipode.IsLiftedDev θ'' E'' D'' f'' → (∃ x, g'' x = x) →
          f'' = GTilde.delta ^ k'' * g'' → k'' = k) ∧
    (∀ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
      IsOrientedTangent C.pt θ → C.IsLiftedDev θ E D f → C.pt ∈ HS.piece 2 .bdPlus →
      GTilde.IsParabolic f → (∃ x, f x = x) → linkCover C.pt θ '' range D = iPlus C.pt →
      ∃ (θ' : TpHS C.antipode.pt ≃ₗ[ℝ] ℂ) (E' : ℝ → L) (D' : ℝ → ℝ) (f' : GTilde),
        IsOrientedTangent C.antipode.pt θ' ∧ C.antipode.IsLiftedDev θ' E' D' f' ∧
        GTilde.IsParabolic f' ∧ (∃ x, f' x = x) ∧
        linkCover C.antipode.pt θ' '' range D' = iPlus C.antipode.pt \ tangentDirs C.antipode.pt ∧
        C.antipode.iPlusL = univ ∧ C.antipode.iMinusL = ∅) ∧
    (C.IsSpacelikePositive → C.antipode.IsSpacelikePositive) ∧
    (C.IsSpacelikeNegative → C.antipode.IsSpacelikeNegative) ∧
    (C.pt ∈ HS.piece 2 .deSitter →
      (∃ B : Causal.Flat.lorentz 2, B • C.pt = C.antipode.pt) ∧
      ∀ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent C.pt θ → C.IsLiftedDev θ E D f →
        ∀ (B : Causal.Flat.lorentz 2) (hB : B • C.pt = C.antipode.pt),
          (∃ φ : L ≃ₜ L, C.IsIsoVia C.antipode B hB φ) ↔
            ¬ linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)})) ∧
    (C.pt ∈ HS.piece 2 .deSitter →
      (∃ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
        C.IsIsoViaSO C.antipode B hB φ) ∧
      ∀ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde), C.IsLiftedDev θ E D f →
        linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)} →
        ∀ (B : so12) (hB : linRaySmul (B : 𝕄 ≃ₗ[ℝ] 𝕄) C.pt = C.antipode.pt) (φ : L ≃ₜ L),
          C.IsIsoViaSO C.antipode B hB φ →
            (B : 𝕄 ≃ₗ[ℝ] 𝕄) ∉ Causal.Flat.lorentz 2 ∧ IsTimeReversing (B : 𝕄 ≃ₗ[ℝ] 𝕄)) :=
  ⟨C.bbsrem_p_p, fun hp => ⟨C.exists_so12_isIsoViaSO_antipode hp,
    fun _ _ _ _ h hS B hB φ hφ => h.not_mem_lorentz_of_isIsoViaSO_antipode hp hS B hB φ hφ⟩⟩

end Assembly

end GX
