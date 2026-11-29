import GX.BBS.VertexGermRigidity
import GX.BBS.LinkDeterminesDescent
import GX.BBS.LinkDeterminesTimelike
import GX.BBS.SingularLinesTypeSemisimple

/-!
# Germ rigidity at the vertex of `e(𝔢(L))` for every pair of links, every κ: if `ρ′ ≠ 1` the reading `h` fixes `p₀`, so `h = diag(1, B)`, `B ρ B⁻¹ = ρ′^{±1}`, `B p = ±p′`, light-like parabolic lines included

Target `T-bbs-vertex-germ-rigidity-all` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger
label; route `papers/bbs/NOTES-3+1.md` N12 § 3). DEC-213 (widened), DEC-214 (every `κ`), DEC-252 (b),
DEC-261 (a), (c) (the vertex germ isomorphism and the covering `kPt`, `kDev` of record). It removes
the hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1` of `GX.GammaLinkCircle.DevData.vertex_germ_rigidity`
(`GX.BBS.VertexGermRigidity`, SCOPE (b)), which becomes a corollary. Imports the strict
`GX.BBS.VertexGermRigidity`, `GX.BBS.LinkDeterminesDescent`, `GX.BBS.LinkDeterminesTimelike`,
`GX.BBS.SingularLinesTypeSemisimple`. **0 `sorry`**, standard axioms only. No label is marked
(there is none).

> Germ rigidity at the vertex for every pair of links, every κ: if ρ′ ≠ 1 (light-like parabolic
> lines included), the developing element h of a vertex germ isomorphism e(𝔢(L)) → e(𝔢(L′))
> fixes p₀, so vertex_germ_rigidity holds with no hypothesis on p′ (vertex_germ_rigidity_all):
> h = diag(1, B), B ρ B⁻¹ = ρ′^{±1}, B p = ±p′, radial segments to radial segments
> (the target's title, `roadmap/roadmap.toml`)

## Main declarations

* `GX.GammaP.eq_smul_of_apply_eq_self` — an element `A ≠ 1` of `Γ_p` fixes exactly `ℝ p`, **every
  `p`**; the light-like case is `GX.GammaP.eq_one_of_apply_eq_self_of_null` (a fixed `v ∉ ℝ p` has a
  tangent direction, so `B(p, v) = 0`, `Q(v) ≠ 0`, and the isometry forces the tangent action to
  be the identity).
* `GX.GammaLinkCircle.DevData.snd_eq_smul_of_fixed` — **Step 1** (N12): a `ρ`-fixed vector goes
  by `h` into `span(e₀, (0, p′))` when `ρ′ ≠ 1`.
* `GX.GammaLinkCircle.DevData.radial_plane_const_of_reading` — **Step 2**: along each radial
  half-plane `{s} × ]0, π[ × ]0, δ[` the coordinate `s′` of the reading is constant.
* `GX.GammaLinkCircle.DevData.vertex_fix_of_hol_ne_one` — **Step 3**: `h p₀ = p₀` when `ρ′ ≠ 1`.
* `GX.GammaLinkCircle.DevData.vertex_germ_rigidity_of_hol_ne_one`,
  **`GX.GammaLinkCircle.DevData.vertex_germ_rigidity_all`** — the conclusion of
  `vertex_germ_rigidity` (`h = diag(1, B)`, `B ρ = ρ′^{±1} B`, `ρ = 1 ↔ ρ′ = 1`, `B • p = ±p′`,
  radial segments to radial segments) under `ρ′ ≠ 1`, resp. with no hypothesis.
* Consumers: `…isIsoMoved_or_antipode_of_vertex_all`, `…linkType_eq_or_antipode_of_vertex_all`,
  `GX.SingularChartStructure.IsSingLinePointVia.exists_conj_hol_all`,
  `GX.SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode_all` (the hypothesis-free
  forms of `isIsoMoved_or_antipode_of_vertex`, `exists_conj_hol`,
  `linkType_eq_or_antipode_of_semisimple`).
* Instance: `GX.vertex_germ_rigidity_all_flip` — a light-like `L` with `ρ ≠ 1` for all developing
  data (the degree-2 cuspidal circle of `GX.exists_lightlike_round_trip`) and the flip germ
  `e(𝔢(L)) → e(𝔢(L⁻))`, every `κ`: `Q(p′) = 0`, `ρ′ ≠ 1`, so only the new theorem applies; its `B`
  has `B p = −p′`.

## Hypothesis checklist

| target | here |
|---|---|
| « every pair of links, every κ » | ✓ every `κ ∈ ℝ`, every `L`, `L′`, no hypothesis on the type |
| « if ρ′ ≠ 1 (light-like parabolic lines included) … h fixes p₀ » | ✓ `vertex_fix_of_hol_ne_one`, `vertex_germ_rigidity_of_hol_ne_one` |
| « vertex_germ_rigidity holds with no hypothesis on p′ » | ✓ `vertex_germ_rigidity_all` (the case `ρ′ = 1` is `vertex_germ_rigidity`) |
| « h = diag(1, B), B ρ B⁻¹ = ρ′^{±1}, B p = ±p′ » | ✓ |
| « radial segments to radial segments » | ✓ on the covering, near the vertex; moreover radial half-planes to radial half-planes (`radial_plane_const_of_reading`) |

## SCOPE (disclosed)

* **(a) The route of N12 § 3, with two simplifications.** Step 1 is used only through the
  inclusion `h(span(e₀, (0, p))) ⊆ span(e₀, (0, p′))`; the equality and `w′_s ∉ ℝ p′` are not
  needed (the latter follows from `[w′(s′)] ≠ 0`). In Step 2 the `𝕄`-part of
  `Ξ_κ(u) = (X, M u)`, `M > 0` everywhere, is read directly, so `kStraightInv` and the region
  `E_κ(p₀)` (N12 § 6, the « weak point ») are not used, and the sign is `+`: `[w′(s′)] = c [w′_s]`
  with `c > 0`. Step 3 takes the limit `r → 0` along `(0, π/2, r)`, using `r′ → 0` (vertex to
  vertex) and the constancy of `s′` along the segment; the limit `t → 0⁺` on the singular line is
  not needed.
* **(b) Not here: graduating the corollaries.** `FutPastConverse` (T-bbs-futpast-converse) and
  `LinkDeterminesOpen`'s HS question are not touched; N12 § 4 explains why the latter is not settled
  (the HS apex germ has no radial coordinate).
* **(c) Reading to record (DEC-213, generalisation; for the master).** The germ rigidity of record
  can be the hypothesis-free `vertex_germ_rigidity_all`, `vertex_germ_rigidity` its corollary; the
  hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1` (DEC-261 (b)) was the trace of a proof method.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The fixed vectors of a non-trivial element of `Γ_p` -/

/-- At a light-like `p`, an element of `Γ_p` fixing a vector off `ℝ p` is the identity. -/
theorem GammaP.eq_one_of_apply_eq_self_of_null {p : HS 2} (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    {A : GammaP p} {v : 𝕄} (hv : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v)
    (hv0 : tpMk p v ≠ 0) : A = 1 := by
  by_contra hA
  -- the direction of `v` is fixed, hence tangent: `B(p, v) = 0`
  have hσ : A • dirOf p v = dirOf p v := by
    rw [← dirOf_gammaP p A hv0, hv]
  have ht := (GammaP.smul_eq_iff_of_null hp hA _).1 hσ
  have ht' : nullPairing p (dirOf p v : TpHS p) = 0 := ht
  rw [coe_dirOf p hv0, map_smul, nullPairing_mk p hp] at ht'
  have hB : Causal.Flat.minkB (p : 𝕄) v = 0 :=
    (smul_eq_zero.1 ht').resolve_left (inv_ne_zero (norm_ne_zero_iff.2 hv0))
  -- `v` is not null
  have hQv : Causal.Flat.minkQ v ≠ 0 := fun hQ => by
    obtain ⟨c, hc⟩ := Causal.Flat.eq_smul_of_null_orth hp (raySphere_ne_zero p) hQ hB
    exact hv0 ((tpMk_eq_zero_iff p).2 ⟨c, hc⟩)
  -- the tangent action is the identity
  apply hA
  apply gammaP_eq_one_of_tangent p
  intro z
  induction z using Submodule.Quotient.induction_on with
  | H y =>
  have hσ0 : nullPairing p (tpMk p v) = 0 := by rw [nullPairing_mk p hp]; exact hB
  obtain ⟨c, hc⟩ := GammaP.eq_smul_of_nullPairing_eq_zero hp hv0 hσ0
    (z := GammaP.tangent A (tpMk p y) - tpMk p y) (by rw [map_sub, nullPairing_tangent, sub_self])
  set A' : 𝕄 ≃ₗ[ℝ] 𝕄 := ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
  have hT : tpMk p (A' y - y - c • v) = 0 := by
    show Submodule.Quotient.mk (A' y - y - c • v) = (0 : TpHS p)
    rw [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul]
    rw [← tpMk_gammaP] at hc
    exact sub_eq_zero.2 hc
  obtain ⟨d, hd⟩ := (tpMk_eq_zero_iff p).1 hT
  have hAy : A' y = y + c • v + d • (p : 𝕄) := by rw [← hd]; abel
  have hiso : Causal.Flat.minkB (A' y) (A' v) = Causal.Flat.minkB y v :=
    Causal.Flat.minkB_map (fun w => Causal.Flat.lorentz.minkQ_apply (A : Causal.Flat.lorentz 2).2 w)
      y v
  rw [hv, hAy, Causal.Flat.minkB_add_left, Causal.Flat.minkB_add_left,
    Causal.Flat.minkB_smul_left, Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB,
    Causal.Flat.minkB_comm (p : 𝕄) v] at hiso
  rw [Causal.Flat.minkB_comm] at hB
  have hc0 : c = 0 := by
    have : c * Causal.Flat.minkQ v = 0 := by rw [hB] at hiso; linarith
    exact (mul_eq_zero.1 this).resolve_right hQv
  rw [hc0, zero_smul, sub_eq_zero] at hc
  exact hc

/-- **A non-trivial element of `Γ_p` fixes exactly the line `ℝ p`**, for every `p`. -/
theorem GammaP.eq_smul_of_apply_eq_self {p : HS 2} {A : GammaP p} (hA : A ≠ 1) {v : 𝕄}
    (hv : ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v = v) : ∃ c : ℝ, v = c • (p : 𝕄) := by
  by_cases hp : Causal.Flat.minkQ (p : 𝕄) = 0
  · refine (tpMk_eq_zero_iff p).1 ?_
    by_contra hv0
    exact hA (GammaP.eq_one_of_apply_eq_self_of_null hp hv hv0)
  · exact exists_eq_smul_of_apply_eq_self hp hA hv

/-! ## 2. The reading fixes `p₀` when `ρ′ ≠ 1` -/

section Reading

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

namespace GammaLinkCircle.DevData

/-- **Step 1: a vector fixed by `ρ` is sent by `h` into `span(e₀, (0, p′))`**, when `ρ′ ≠ 1` and
`h ρ = ρ′^{±1} h`: its image is fixed by `ρ′^{±1} = diag(1, A′^{±1})`, `A′^{±1} ≠ 1`, whose fixed
vectors of `ℝ^{1,2}` are `ℝ p′` (`GX.GammaP.eq_smul_of_apply_eq_self`). -/
theorem snd_eq_smul_of_fixed {κ : ℝ} (Δ : C.DevData) (Δ' : C'.DevData) {h : kGroup κ 2} {m : ℤ}
    (heq : ∀ q, (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) =
      kLin (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q))
    (hm : m = 1 ∨ m = -1) (hhol' : Δ'.hol ≠ 1) {q : KAmb 2}
    (hq : kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q = q) :
    ∃ c : ℝ, ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2 = c • (C'.pt : 𝕄) := by
  have hm1 : Δ'.hol ^ m ≠ 1 := by
    rcases hm with rfl | rfl
    · rwa [zpow_one]
    · rw [zpow_neg, zpow_one, Ne, inv_eq_one]; exact hhol'
  have h1 := congrArg Prod.snd (heq q)
  rw [hq, kLin_apply] at h1
  exact GammaP.eq_smul_of_apply_eq_self hm1 h1.symm

/-- **Step 2: along a radial half-plane `{s} × ]0, π[ × ]0, δ[`, the coordinate `s′` of the
reading is constant**, as soon as `h` sends `e₀` and `(0, p)` into `span(e₀, (0, p′))`. The
`𝕄`-part of `D′(Ψ x) = h D(x)` gives `[w′(s′)] = c [w′_s]` in `T_{p′} HS²`, `c > 0`, where
`w′_s` is the `𝕄`-part of `h (0, w(s))`; so `d′(s′)` does not depend on `(t, r)`, and `d′` is a
local homeomorphism. -/
theorem radial_plane_const_of_reading (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData) {δ : ℝ}
    {h : kGroup κ 2} {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      Δ'.kDev κ (Ψ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x))
    (h0 : ∃ c : ℝ, ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2)).2 = c • (C'.pt : 𝕄))
    (hp : ∃ c : ℝ, ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), (C.pt : 𝕄))).2 = c • (C'.pt : 𝕄))
    {x y : ℝ × ℝ × ℝ} (hx : x ∈ vRegion δ) (hy : y ∈ vRegion δ) (hxy : x.1 = y.1) :
    (Ψ x).1 = (Ψ y).1 := by
  obtain ⟨a₀, ha₀⟩ := h0
  obtain ⟨a₁, ha₁⟩ := hp
  set Φ : KAmb 2 →ₗ[ℝ] TpHS C'.pt := (ℝ ∙ (C'.pt : 𝕄)).mkQ ∘ₗ LinearMap.snd ℝ ℝ 𝕄 ∘ₗ
    ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2) with hΦdef
  have hΦ : ∀ q, Φ q = tpMk C'.pt ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q).2 := fun q => rfl
  have htp : tpMk C'.pt (C'.pt : 𝕄) = 0 := (tpMk_eq_zero_iff _).2 ⟨1, (one_smul _ _).symm⟩
  have hΦ0 : Φ (kBase 2) = 0 := by rw [hΦ, ha₀, tpMk_smul_vec, htp, smul_zero]
  have hΦp : Φ ((0 : ℝ), (C.pt : 𝕄)) = 0 := by rw [hΦ, ha₁, tpMk_smul_vec, htp, smul_zero]
  -- the developed direction `d′(s′)` only depends on `s`
  have hd : ∀ z ∈ vRegion δ, Δ'.d (Ψ z).1 =
      dirOf C'.pt ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), Δ.vlift z.1)).2 := by
    intro z hz
    obtain ⟨⟨ht1, ht2, hr'⟩, hD⟩ := hΨ z hz
    set M := kStrM (κ * Causal.Flat.minkQ (z.2.2 • arcVec C.pt (Δ.vlift z.1) z.2.1))
    set M' := kStrM (κ * Causal.Flat.minkQ
      ((Ψ z).2.2 • arcVec C'.pt (Δ'.vlift (Ψ z).1) (Ψ z).2.1))
    have hdec : Δ.kDev κ z =
        kStrX (κ * Causal.Flat.minkQ (z.2.2 • arcVec C.pt (Δ.vlift z.1) z.2.1)) • kBase 2 +
        (M * z.2.2 * Real.cos z.2.1) • ((0 : ℝ), (C.pt : 𝕄)) +
        (M * z.2.2 * Real.sin z.2.1) • ((0 : ℝ), Δ.vlift z.1) := by
      refine Prod.ext ?_ ?_
      · simp [kDev, kStraight, kBase]
      · simp only [kDev, kStraight, kBase, arcVec, Prod.snd_add, Prod.smul_snd, smul_zero,
          zero_add, M]
        module
    have e1 : Φ (Δ.kDev κ z) = (M * z.2.2 * Real.sin z.2.1) • Φ ((0 : ℝ), Δ.vlift z.1) := by
      rw [hdec, map_add, map_add, map_smul, map_smul, map_smul, hΦ0, hΦp, smul_zero, smul_zero,
        zero_add, zero_add]
    have e2 : Φ (Δ.kDev κ z) =
        (M' * (Ψ z).2.2 * Real.sin (Ψ z).2.1) • tpMk C'.pt (Δ'.vlift (Ψ z).1) := by
      rw [hΦ, ← hD]
      simp only [kDev, kStraight_snd, arcVec]
      rw [tpMk_smul_vec, tpMk_smul_vec, tpMk_add_vec, tpMk_smul_vec, tpMk_smul_vec, htp, smul_zero,
        zero_add, smul_smul, smul_smul]
      rfl
    have ha : 0 < M' * (Ψ z).2.2 * Real.sin (Ψ z).2.1 :=
      mul_pos (mul_pos (kStrM_pos _) hr') (Real.sin_pos_of_pos_of_lt_pi ht1 ht2)
    have hb : 0 < M * z.2.2 * Real.sin z.2.1 :=
      mul_pos (mul_pos (kStrM_pos _) hz.2.2.1) (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2.1)
    have hT : tpMk C'.pt (Δ'.vlift (Ψ z).1) =
        ((M * z.2.2 * Real.sin z.2.1) / (M' * (Ψ z).2.2 * Real.sin (Ψ z).2.1)) •
          Φ ((0 : ℝ), Δ.vlift z.1) := by
      have := e2.symm.trans e1
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
    rw [hΦ, ← tpMk_smul_vec] at hT
    have hS : tpMk C'.pt ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) ((0 : ℝ), Δ.vlift z.1)).2 ≠ 0 := by
      intro h0
      apply Δ'.tpMk_vlift_ne (Ψ z).1
      rw [hT, tpMk_smul_vec, h0, smul_zero]
    rw [← Δ'.dirOf_vlift, dirOf_congr C'.pt hT, dirOf_smul_of_pos C'.pt hS (div_pos hb ha)]
  -- `s′` is locally constant on the connected slice, hence constant
  set X : Set (ℝ × ℝ) := Ioo 0 Real.pi ×ˢ Ioo 0 δ
  have hmem : ∀ q : X, ((x.1, (q : ℝ × ℝ)) : ℝ × ℝ × ℝ) ∈ vRegion δ := fun q =>
    ⟨q.2.1.1, q.2.1.2, q.2.2.1, q.2.2.2⟩
  set g : X → ℝ := fun q => (Ψ (x.1, (q : ℝ × ℝ))).1
  have hgc : Continuous g := continuous_fst.comp
    (hΨc.comp_continuous (continuous_const.prodMk continuous_subtype_val) hmem)
  have hlc : IsLocallyConstant g := by
    refine (IsLocallyConstant.iff_eventually_eq g).2 fun q₀ => ?_
    obtain ⟨e, hxe, hde⟩ := Δ'.isLocalHomeomorph_d (g q₀)
    filter_upwards [hgc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)] with q hq
    apply e.injOn hq hxe
    rw [← hde]
    show Δ'.d (g q) = Δ'.d (g q₀)
    rw [hd _ (hmem q), hd _ (hmem q₀)]
  haveI : PreconnectedSpace X :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_Ioo.prod isPreconnected_Ioo)
  have hx' : x.2 ∈ X := ⟨⟨hx.1, hx.2.1⟩, hx.2.2.1, hx.2.2.2⟩
  have hy' : y.2 ∈ X := ⟨⟨hy.1, hy.2.1⟩, hy.2.2.1, hy.2.2.2⟩
  have key := hlc.apply_eq_of_preconnectedSpace ⟨x.2, hx'⟩ ⟨y.2, hy'⟩
  have ey : y = (x.1, y.2) := Prod.ext hxy.symm rfl
  rw [ey]
  exact key

/-- **Step 3: the reading fixes `p₀` when `ρ′ ≠ 1`**, every `κ`, every type of `p′`: along the
radial segment `r ↦ (0, π/2, r)` the coordinate `s′` is constant (Step 2), so the developed
values `D′(Ψ(0, π/2, r)) = Ξ_κ(r′ (cos t′ p′ + sin t′ w′(s′₀)))` tend to `p₀` as `r → 0`
(`r′ → 0`: `ψ` sends the vertex to the vertex), while `h D(0, π/2, r) → h p₀`. -/
theorem vertex_fix_of_hol_ne_one (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hhol' : Δ'.hol ≠ 1) {δ : ℝ} (hδ : 0 < δ) {h : kGroup κ 2} {m : ℤ}
    {Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨc : ContinuousOn Ψ (vRegion δ))
    (hΨ : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧ Δ'.kDev κ (Ψ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x))
    (heq : ∀ q, (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kLin ((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) q) =
      kLin (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) q))
    (hm : m = 1 ∨ m = -1) :
    (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 := by
  -- Step 1: `h e₀` and `h (0, p)` lie in `span(e₀, (0, p′))`
  have hfix0 := snd_eq_smul_of_fixed Δ Δ' heq hm hhol' (q := kBase 2) (kLin_kBase _)
  have hfixp := snd_eq_smul_of_fixed Δ Δ' heq hm hhol' (q := ((0 : ℝ), (C.pt : 𝕄))) (by
    simp only [kLin_apply]; exact Prod.ext rfl Δ.hol.2)
  have hΨ' : ∀ x ∈ vRegion δ, (0 < (Ψ x).2.1 ∧ (Ψ x).2.1 < Real.pi ∧ 0 < (Ψ x).2.2) ∧
      Δ'.kDev κ (Ψ x) = (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ x) := fun x hx =>
    ⟨(hΨ x hx).1, (hΨ x hx).2.2⟩
  -- Step 2: along the radial segment over `(0, π/2)`, `s′` is constant
  set f : ℝ → ℝ × ℝ × ℝ := fun r => (0, Real.pi / 2, r)
  have hfR' : ∀ r ∈ Ioo 0 δ, f r ∈ vRegion δ := fun r hr => by
    show 0 < Real.pi / 2 ∧ Real.pi / 2 < Real.pi ∧ 0 < r ∧ r < δ
    exact ⟨by positivity, by linarith [Real.pi_pos], hr.1, hr.2⟩
  have hfR : ∀ᶠ r in 𝓝[>] (0 : ℝ), f r ∈ vRegion δ := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr using hfR' r hr
  have hδ2 : δ / 2 ∈ Ioo 0 δ := ⟨by positivity, by linarith⟩
  set s₀ := (Ψ (f (δ / 2))).1
  have hconst : ∀ r ∈ Ioo 0 δ, (Ψ (f r)).1 = s₀ := fun r hr =>
    radial_plane_const_of_reading κ Δ Δ' hΨc hΨ' hfix0 hfixp (hfR' r hr) (hfR' _ hδ2) rfl
  -- Step 3: the limit `r → 0`
  have hfc : Continuous f := continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hlim1 : Tendsto (fun r => (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f r))) (𝓝[>] 0)
      (𝓝 ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2))) := by
    have hc : Continuous fun r : ℝ => (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f r)) :=
      (LinearMap.continuous_of_finiteDimensional
        ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) : KAmb 2 →ₗ[ℝ] KAmb 2)).comp
        ((continuous_kStraight κ).comp (continuous_id.smul (continuous_const (y :=
          arcVec C.pt (Δ.vlift 0) (Real.pi / 2)))))
    have e0 : (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (Δ.kDev κ (f 0)) =
        (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) := by
      simp [kDev, f]
    rw [← e0]
    exact tendsto_nhdsWithin_of_tendsto_nhds (hc.tendsto 0)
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
    obtain ⟨⟨-, -, hpos⟩, hψe, -⟩ := hΨ _ hr
    simp only [Function.comp_apply]
    rw [hψe, r_kPt, Real.coe_toNNReal _ hpos.le]
  set u : ℝ → 𝕄 := fun r => (Ψ (f r)).2.2 • arcVec C'.pt (Δ'.vlift s₀) (Ψ (f r)).2.1
  have hu : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm
      (a := fun r => |(Ψ (f r)).2.2| * (‖(C'.pt : 𝕄)‖ + ‖Δ'.vlift s₀‖)) (fun r => ?_) ?_
    · simp only [u, norm_smul, Real.norm_eq_abs]
      gcongr
      unfold arcVec
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
    · have := (hR'lim.abs).mul_const (‖(C'.pt : 𝕄)‖ + ‖Δ'.vlift s₀‖)
      simpa using this
  have hlim : Tendsto (fun r => kStraight κ (u r)) (𝓝[>] 0)
      (𝓝 ((h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2))) := by
    refine hlim1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with r hr
    rw [← (hΨ _ (hfR' r hr)).2.2]
    simp only [kDev, u]
    rw [hconst r hr]
  refine tendsto_nhds_unique hlim ?_
  have := ((continuous_kStraight κ).tendsto 0).comp hu
  rw [kStraight_zero] at this
  exact this

/-- **Germ rigidity at the vertex, non-trivial holonomy** (every `κ`, every type of `p′`, light-like
parabolic lines included): the conclusion of `vertex_germ_rigidity` under `ρ′ ≠ 1` alone. -/
theorem vertex_germ_rigidity_of_hol_ne_one (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    (hhol' : Δ'.hol ≠ 1) :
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
  -- `h p₀ = p₀`
  have hfix : (h : KAmb 2 ≃ₗ[ℝ] KAmb 2) (kBase 2) = kBase 2 :=
    vertex_fix_of_hol_ne_one κ Δ Δ' hx₀ hO hO' hhol' hδ hΨc
      (fun x hx => ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.1, (hΨ x hx).2.2.2.1⟩) heq hm
  -- `h = diag(1, B)`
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
  · -- the axis of `ρ` goes to the axis of `ρ′`, every type of `p′`
    have hm1 : Δ'.hol ^ m ≠ 1 := by
      rcases hm with rfl | rfl
      · rwa [zpow_one]
      · rw [zpow_neg, zpow_one, Ne, inv_eq_one]; exact hhol'
    have hfixp : (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        (B (C.pt : 𝕄)) = B (C.pt : 𝕄) := by
      rw [← hBeq]
      exact congrArg B Δ.hol.2
    obtain ⟨c, hc⟩ := GammaP.eq_smul_of_apply_eq_self hm1 hfixp
    exact smul_eq_or_eq_neg_of_apply (B := ⟨B, hB⟩) hc
  · exact radial_const_of_reading κ Δ Δ' (B := ⟨B, hB⟩) hΨc
      (fun y hy => ⟨(hΨB y hy).2.1, (hΨB y hy).2.2.2.1⟩)
      hx.1 hx.2.1 ⟨hx.2.2.1, hx.2.2.2⟩ hr

/-- **Germ rigidity at the vertex for every pair of links** (every `κ`, no hypothesis on `p′`):
a vertex germ isomorphism `ψ : e(𝔢(L)) → e(𝔢(L′))` develops as `h = diag(1, B)`,
`B ∈ SO₀(1,2)`, `D′ ∘ Ψ = diag(1, B) ∘ D`, `B ρ = ρ′^{±1} B`, `ρ = 1 ↔ ρ′ = 1`, `B • p = ±p′`, and
radial segments go to radial segments. `vertex_germ_rigidity` (hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1`)
is its corollary. -/
theorem vertex_germ_rigidity_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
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
  by_cases hhol' : Δ'.hol = 1
  · exact vertex_germ_rigidity κ Δ Δ' hx₀ hO hO' hψ (Or.inr hhol')
  · exact vertex_germ_rigidity_of_hol_ne_one κ Δ Δ' hx₀ hO hO' hψ hhol'

/-- **A vertex germ isomorphism gives `L ≅ L′` or `L ≅ L′⁻` through a move**, for every pair of
links (`isIsoMoved_or_antipode_of_vertex` without its hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1`; the proof
is the same, from `vertex_germ_rigidity_all`). -/
theorem isIsoMoved_or_antipode_of_vertex_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    C.IsIsoMoved C' ∨ C.IsIsoMoved C'.antipode := by
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, -, -, hax, -⟩ :=
    vertex_germ_rigidity_all κ Δ Δ' hx₀ hO hO' hψ
  have hreg : ∀ x ∈ vRegion δ, 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2 := fun x hx =>
    ⟨hx.1, hx.2.1, hx.2.2.1⟩
  have hinj : ∀ x ∈ vRegion δ, ∀ y ∈ vRegion δ, Δ'.E (Ψ x).1 = Δ'.E (Ψ y).1 →
      (Ψ x).2 = (Ψ y).2 → Δ.E x.1 = Δ.E y.1 := by
    intro x hx y hy h1 h2
    have hk : Δ'.kPt (Ψ x) = Δ'.kPt (Ψ y) := by
      simp only [kPt]; rw [h1, h2]
    have hψe : ψ (Δ.kPt x) = ψ (Δ.kPt y) := by
      rw [(hΨ x hx).2.2.1, (hΨ y hy).2.2.1, hk]
    exact (Δ.kPt_inj (hreg x hx) (hreg y hy) (ψ.injOn (hΨ x hx).1 (hΨ y hy).1 hψe)).1
  rcases hax with hB | hB
  · exact Or.inl (isIsoMoved_of_vertex_reading κ Δ Δ' hδ hB hΨc
      (fun x hx => ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.2.1, (hΨ x hx).2.2.2.2⟩) hinj)
  · -- `B p = −p′ = p′⁻`: read `Ψ` through the flip `t′ ↦ π − t′`
    set Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun x => ((Ψ x).1, Real.pi - (Ψ x).2.1, (Ψ x).2.2)
    have hΦc : ContinuousOn Φ (vRegion δ) :=
      (continuous_fst.comp_continuousOn hΨc).prodMk
        (((continuous_const.sub continuous_fst).comp_continuousOn
          (continuous_snd.comp_continuousOn hΨc)).prodMk
          (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hΨc)))
    refine Or.inr (isIsoMoved_of_vertex_reading κ Δ Δ'.antipode hδ (B := B) (m := m) hB hΦc
      (fun x hx => ⟨⟨?_, ?_, (hΨ x hx).2.1.2.2⟩, ?_, ?_⟩) ?_)
    · linarith [(hΨ x hx).2.1.2.1]
    · linarith [(hΨ x hx).2.1.1]
    · show Δ'.antipode.kDev κ ((Ψ x).1, Real.pi - (Ψ x).2.1, (Ψ x).2.2) = _
      rw [kDev_antipode_flip]; exact (hΨ x hx).2.2.2.1
    · show ((Ψ (x.1 + 1, x.2)).1, Real.pi - (Ψ (x.1 + 1, x.2)).2.1, (Ψ (x.1 + 1, x.2)).2.2) = _
      rw [(hΨ x hx).2.2.2.2]
    · intro x hx y hy h1 h2
      refine hinj x hx y hy h1 (Prod.ext ?_ (congrArg (fun q => q.2) h2))
      have := congrArg (fun q => q.1) h2
      simp only [Φ] at this
      linarith

/-- **The type up to the antipode, from a vertex germ isomorphism**, every pair of links. -/
theorem linkType_eq_or_antipode_of_vertex_all (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode := by
  rcases isIsoMoved_or_antipode_of_vertex_all κ Δ Δ' hx₀ hO hO' hψ with h | h
  · exact Or.inl h.linkType_eq
  · right
    have e := h.linkType_eq
    rw [C'.linkType_antipode] at e
    rw [← e, LinkType.antipode_antipode]

end GammaLinkCircle.DevData

end Reading

/-! ## 3. Two links of one singular-line point -/

section Links

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}
  {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- **The holonomies of two links of one singular-line point are conjugate up to inverse, by a
`B ∈ SO₀(1,2)` matching the axes**, for every pair of links: `B ρ B⁻¹ = ρ′^{±1}` and
`B p = ±p′` (`exists_conj_hol` without its hypothesis on `L′`). -/
theorem SingularChartStructure.IsSingLinePointVia.exists_conj_hol_all {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    ∃ (B : Causal.Flat.lorentz 2) (m : ℤ), (m = 1 ∨ m = -1) ∧
      (∀ v, (B : 𝕄 ≃ₗ[ℝ] 𝕄) (((Δ.hol : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) v) =
        (((Δ'.hol ^ m : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((B : 𝕄 ≃ₗ[ℝ] 𝕄) v)) ∧
      (B • C.pt = C'.pt ∨ B • C.pt = -C'.pt) := by
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h'
  obtain ⟨-, -, B, m, -, -, -, hB, hm, -, hax, -⟩ :=
    GammaLinkCircle.DevData.vertex_germ_rigidity_all κ Δ Δ' hx₀ hO hO' hψ
  exact ⟨B, m, hm, hB, hax⟩

/-- **l.983–984 for every pair of links: two links of one singular-line point have
`type(L′) ∈ {type(L), type(L)⁻}`** (`linkType_eq_or_antipode_of_semisimple` without its
hypothesis on `L′`). -/
theorem SingularChartStructure.IsSingLinePointVia.linkType_eq_or_antipode_all {Δ : C.DevData}
    {Δ' : C'.DevData} (h : A.IsSingLinePointVia x Δ) (h' : A.IsSingLinePointVia x Δ') :
    C'.linkType = C.linkType ∨ C'.linkType = C.linkType.antipode := by
  obtain ⟨ψ, x₀, hx₀, hO, hO', hψ⟩ := h.exists_vertex_germ h'
  exact GammaLinkCircle.DevData.linkType_eq_or_antipode_of_vertex_all κ Δ Δ' hx₀ hO hO' hψ

end Links

/-! ## 4. Instance: a light-like line with parabolic holonomy -/

/-- **The new case is inhabited** (audit-demands-instance): a light-like `L` (`Q(p) = 0`) whose
holonomy is not trivial for every choice of developing data (the degree-2 cuspidal circle of
`GX.exists_lightlike_round_trip`), and the flip germ `e(𝔢(L)) → e(𝔢(L⁻))`,
`[σ, t] ↦ [σ, π − t]`, every `κ`: `p′ = −p` is light-like and `ρ′ ≠ 1`, so
`vertex_germ_rigidity` does not apply while `vertex_germ_rigidity_all` does, and its `B` is in
the case `B p = −p′` (`flip_reading_axis`). -/
theorem vertex_germ_rigidity_all_flip :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      Causal.Flat.minkQ (C.pt : 𝕄) = 0 ∧ Δ.hol ≠ 1 ∧
      Causal.Flat.minkQ (C.antipode.pt : 𝕄) = 0 ∧ Δ.antipode.hol ≠ 1 ∧
      ∀ κ : ℝ, ∃ x₀ : Susp (BiSusp L),
        x₀ ∈ (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph.source ∧
        x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.antipode.liftedSusp.kSuspStructure κ)
          (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph ∧
        ∃ B : Causal.Flat.lorentz 2, B • C.pt = -C.antipode.pt ∧ B • C.pt ≠ C.antipode.pt ∧
          ∃ δ > 0, ∃ (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ), (m = 1 ∨ m = -1) ∧
            ContinuousOn Ψ (vRegion δ) ∧ ∀ x ∈ vRegion δ,
              Δ.antipode.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) := by
  obtain ⟨L, _, C, -, -, hall⟩ :=
    exists_lightlike_round_trip (HS.base_mem (d := 2) (by norm_num) HSPiece.bdPlus).1 1
  haveI := C.nonempty
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ₁⟩ := (C.moveBy 1).nonempty_devData
  obtain ⟨-, hQ, -, -, hhol, -⟩ := hall Δ Δ₁
  obtain ⟨σ⟩ := C.nonempty
  have hQ' : Causal.Flat.minkQ (C.antipode.pt : 𝕄) = 0 := by
    rw [GammaLinkCircle.antipode_pt, coe_neg_sphere, Causal.Flat.minkQ_neg]; exact hQ
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩, 0)
  have hO' : suspCongr (BiSusp.flip (S := L)) x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) :=
    Susp.mk_mem_O.2 rfl
  have hhol' : Δ.antipode.hol ≠ 1 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, hiff, -⟩ :=
      GammaLinkCircle.DevData.vertex_germ_rigidity_all 0 Δ Δ.antipode (x₀ := x₀)
        (ψ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph) (by simp) rfl hO'
        (Δ.isLiftedIso_flip.kSusp_isIso_congr 0)
    exact fun h1 => hhol (hiff.2 h1)
  refine ⟨L, inferInstance, C, Δ, hQ, hhol, hQ', hhol', fun κ => ?_⟩
  have hF := Δ.isLiftedIso_flip.kSusp_isIso_congr κ
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, hm, -, -, -⟩ :=
    GammaLinkCircle.DevData.vertex_germ_rigidity_all κ Δ Δ.antipode (x₀ := x₀)
      (ψ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph) (by simp) rfl hO' hF
  have hax := GammaLinkCircle.DevData.flip_reading_axis κ Δ hδ hΨc fun x hx =>
    ⟨(hΨ x hx).2.1, (hΨ x hx).2.2.1, (hΨ x hx).2.2.2.1⟩
  refine ⟨x₀, by simp, rfl, hO', hF, B, hax, fun h => ?_, δ, hδ, m, Ψ, hm, hΨc,
    fun x hx => (hΨ x hx).2.2.2.1⟩
  rw [hax] at h
  have h2 := congrArg (fun σ : HS 2 => (σ : 𝕄)) h
  simp only [coe_neg_sphere] at h2
  have h3 : (2 : ℝ) • (C.antipode.pt : 𝕄) = 0 := by
    rw [two_smul]; nth_rw 1 [← h2]; exact neg_add_cancel _
  exact raySphere_ne_zero C.antipode.pt ((smul_eq_zero.1 h3).resolve_left two_ne_zero)

end GX
