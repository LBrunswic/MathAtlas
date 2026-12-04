import GX.BBS.VertexGermRigidityAll
import GX.BBS.SuspIndependence

/-!
# A vertex germ isomorphism of `e(𝔢(L))` is, near the vertex, the *rescaled* suspension `[σ, r] ↦ [f σ, ρ(σ) r]` of a global HS-isomorphism; it is `suspCongr f` exactly when it preserves the radius, which it need not

Target `T-bbs-vertex-germ-suspension` (`roadmap/roadmap.toml`; research, paper `bbs`, no ledger
label; route `papers/bbs/NOTES-3+1.md` N37 § 3). DEC-213 (widened: definitional choices),
DEC-214 (every `κ`), DEC-252 (b) (`e(𝔢(L))` of record), DEC-261 (a), (c) (the vertex germ
isomorphism and the covering `kPt`, `kDev` of record). Imports the strict
`GX.BBS.VertexGermRigidityAll` and `GX.BBS.SuspIndependence` only. **0 `sorry`**, standard axioms
only. No label is marked (there is none).

> the converse form of germ rigidity at the vertex: a vertex germ isomorphism ψ of e(𝔢(L)),
> e(𝔢(L′)) (vertex to vertex, IsIso of the kSuspStructures) coincides on a neighbourhood of the
> vertex with suspCongr f, f : BiSusp L ≃ₜ BiSusp L′ a global lifted HS-isomorphism (IsLiftedIso,
> so that IsLiftedIso.kSusp_isIso_congr makes suspCongr f an isomorphism, vertex included), or with
> suspCongr f composed with the flip in the antipodal case. […] the radius preserved because kLin
> acts on the 𝕄 part only (the target's title, `roadmap/roadmap.toml`)

## Outcome

* **The statement as the note gives it does not hold** (`GX.not_vertexGerm_eq_suspMap`, every
  `κ`). The radius `r` of `[σ, r] ∈ e(𝔢(L))` is read through the lifts `cos t p + sin t w(s)` of
  the developing data, and the lift `w` of `DevData` is any continuous equivariant lift: rescaling
  it (`GX.GammaLinkCircle.DevData.scaleLift`) changes `𝔢(L)`'s lifted charts but not its
  HS-structure. For every circle and every `Δ`, the change of lift `Δ → Δ.scaleLift 2`
  (`GX.changeOfLift`: `[x, r] ↦ [F x, ρ(x) r]`, `F` a fibrewise reparametrisation,
  `ρ(·, π/2) = 1/2`) is a global isomorphism of the κ-suspensions, vertex to vertex
  (`…isIso_changeOfLift`), which agrees near the vertex with `Susp.map f` for **no** map `f`
  (`GX.changeOfLift_not_eventually_eq_map`), so with no `suspCongr f`, lifted or not, flipped or
  not. N37 § 3's « kLin acts on the 𝕄 part only » gives `r′ (cos t′ p′ + sin t′ w′) = r B (cos t p +
  sin t w)`, which fixes `r′/r` as a ratio of two lifts, not as `1`.
* **The strongest true form, proved** (`…vertex_germ_eq_scaledSusp`, every `κ`, every pair of
  links, either axis case): `ψ` coincides near the vertex with the **rescaled suspension**
  `[σ, r] ↦ [f σ, ρ(σ) r]` of a global **scaled lifted HS-isomorphism** `(f, ρ)`
  (`GX.LiftedSingularHSStructure.IsScaledLiftedIso`: `ρ(y) b(f y) = g a(y)` on the lifts),
  `f : BiSusp L ≃ₜ BiSusp L′`, `ρ` continuous with values in `[a, b]`, `a > 0`. That map is an
  isomorphism of κ-suspensions on all of `e(𝔢(L))`, vertex included, and `f` is an HS-isomorphism
  `𝔢(L) → 𝔢(L′)` (`…exists_global_iso_of_vertex_germ`).
* **Where the printed form holds** (`…exists_lifted_suspCongr_iff`): `ψ` coincides near the vertex
  with `suspCongr f` for a global *lifted* `f` **iff** `ψ` preserves the radius near the vertex.

## Main declarations

* `GX.Susp.scaleHomeo` (§ 1) — `[σ, r] ↦ [σ, ρ(σ) r]` as a homeomorphism (`ρ` bounded in `[a, b]`,
  `a > 0`), on `GX.Susp.scale` (`GX.Suspension.Celestial`).
* `GX.GammaLinkCircle.DevData.scaleLift` (§ 2) — developing data with the lift `c w`, `c > 0`;
  `GX.arcVec_smul_suspAngle`, the vector identity of the rescaled lift.
* § 3, the counterexample: `GX.changeOfLift`, `GX.GammaLinkCircle.DevData.isIso_changeOfLift`,
  `GX.changeOfLift_not_eventually_eq_map`,
  `GX.GammaLinkCircle.DevData.exists_vertexGerm_not_eventually_eq_map` (every circle, every `Δ`),
  **`GX.not_vertexGerm_eq_suspMap`** (the refutation, every `κ`).
* § 4: `GX.GammaLinkCircle.DevData.vertex_germ_conical` — in the reading `Ψ` of
  `vertex_germ_rigidity_all`, `Ψ(s, t, r) = (s′, t′, c(s, t) r)`: conical, with a radial factor.
* § 5: `GX.LiftedSingularHSStructure.IsScaledLiftedIso`, `…isScaledLiftedIso_one_iff` (with `ρ ≡ 1`
  it is `IsLiftedIso`), `IsScaledLiftedIso.isIso` (an HS-isomorphism), `IsScaledLiftedIso.kSusp_isIso`
  (its rescaled suspension is an isomorphism of κ-suspensions, vertex included).
* § 6: `GX.BiSusp.dense_compl_poles`; `GX.GammaLinkCircle.DevData.exists_conical` (`ψ [x, r] =
  [F x, c(x) r]` on a ball, singular rays included, by density);
  `…isScaledLiftedIso_of_conical` (`c(y) b(F y) = A′ ρ′ⁿ B A⁻¹ a(y)`);
  **`…vertex_germ_eq_scaledSusp`** (`F` is a homeomorphism: its inverse is read off `ψ⁻¹`),
  **`…exists_global_iso_of_vertex_germ`**, **`…exists_lifted_suspCongr_iff`**.
* § 7, instances: `GX.vertex_germ_eq_scaledSusp_changeOfLift` (the corrected form with `ρ ≢ 1`, on the
  circle of `GX.exists_lightlike_round_trip`, every `κ`);
  `GX.GammaLinkCircle.DevData.exists_lifted_suspCongr_flip` (the flip germ of
  `vertex_germ_rigidity_all_flip` preserves the radius, so the printed form holds for it).

## Hypothesis checklist

| target | here |
|---|---|
| « a vertex germ isomorphism ψ of e(𝔢(L)), e(𝔢(L′)) (vertex to vertex, IsIso of the kSuspStructures) » | ✓ the hypotheses of `vertex_germ_rigidity_all`, verbatim, every `κ`, every `L`, `L′` |
| « coincides on a neighbourhood of the vertex with suspCongr f » | ✗ refuted (`not_vertexGerm_eq_suspMap`); ✓ with `suspCongr f ∘ scale ρ` (`vertex_germ_eq_scaledSusp`); ✓ as printed iff `ψ` preserves the radius (`exists_lifted_suspCongr_iff`) |
| « f : BiSusp L ≃ₜ BiSusp L′ global » | ✓ |
| « a lifted HS-isomorphism (IsLiftedIso) » | ⚠ a *scaled* lifted HS-isomorphism (`IsScaledLiftedIso`, DEC-213 definitional choice); `IsLiftedIso` exactly when `ρ ≡ 1` (`isScaledLiftedIso_one_iff`); in all cases an HS-isomorphism (`IsScaledLiftedIso.isIso`) |
| « so that … suspCongr f an isomorphism, vertex included » | ✓ for the rescaled suspension (`IsScaledLiftedIso.kSusp_isIso`, `exists_global_iso_of_vertex_germ`) |
| « or with suspCongr f composed with the flip in the antipodal case » | ✓ subsumed: `f` is any homeomorphism, the flip composed in when `B p = −p′` |
| « the radius preserved because kLin acts on the 𝕄 part only » | ✗ refuted: `changeOfLift` halves the radius on the equator |

## SCOPE (disclosed)

* **(a) The refutation is of the note's claim (N37 § 3, [r]), not of a printed statement of the
  paper**: there is no ledger label. Its cause is a definitional freedom of record: `DevData.vlift`
  is any equivariant lift, and the κ-suspension `e(𝔢(L))` of record (DEC-252 (b)) uses it as the
  radial trivialisation. Whether some normalisation of the lifts would restore the printed form
  is not examined: the corrected form does not need it, and `exists_lifted_suspCongr_iff` says
  exactly when the printed form holds.
* **(b) Route.** N37 § 3's route (`exists_isIsoVia_of_reading`, `isIso_mapHomeo_move`,
  SuspIndependence, `eq_of_eventually_eq_smul_chart`) is not used. Instead: the reading `Ψ` of
  `vertex_germ_rigidity_all` is conical (`vertex_germ_conical`, `Ξ_κ` injective); `F`, `c` are read
  off `ψ` at one radius `r₀`; the conical identity extends from the regular points to the singular
  rays by density and continuity (T2); `F` is inverted by the same reading of `ψ⁻¹`; the lift
  identity is read through `IsLiftOf` and the deck translations. The descent of `F` to a moved
  isomorphism `L ≃ₜ L′` (`IsIsoVia`) is not stated here.
* **(c) For the consumer (T-bbs-s6-line-germ-model).** The global isomorphism extending the vertex
  germ is `exists_global_iso_of_vertex_germ`'s `Φ`, not `suspCongr f`; it fixes the vertex, maps
  `O` to `O`, and maps rays to rays (`dir (Φ z) = f (dir z)`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
`GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. Radial rescalings of a suspension -/

namespace Susp

variable {S : Type*} [TopologicalSpace S]

/-- **A radial rescaling `[σ, r] ↦ [σ, ρ(σ) r]` by a continuous `ρ` bounded above and away from
`0` is a homeomorphism of `susp(Σ)`**, fixing the vertex. -/
def scaleHomeo {ρ : S → ℝ≥0} (hρ : Continuous ρ) {a b : ℝ≥0} (ha : 0 < a)
    (hlo : ∀ s, a ≤ ρ s) (hhi : ∀ s, ρ s ≤ b) : Susp S ≃ₜ Susp S where
  toFun := scale ρ
  invFun := scale fun s => (ρ s)⁻¹
  left_inv := scale_scale fun s => inv_mul_cancel₀ (ha.trans_le (hlo s)).ne'
  right_inv := scale_scale fun s => mul_inv_cancel₀ (ha.trans_le (hlo s)).ne'
  continuous_toFun := continuous_scale hρ hhi
  continuous_invFun := continuous_scale (hρ.inv₀ fun s => (ha.trans_le (hlo s)).ne') (B := a⁻¹)
    fun s => inv_anti₀ ha (hlo s)

theorem scaleHomeo_mk {ρ : S → ℝ≥0} (hρ : Continuous ρ) {a b : ℝ≥0} (ha : 0 < a)
    (hlo : ∀ s, a ≤ ρ s) (hhi : ∀ s, ρ s ≤ b) (q : S × ℝ≥0) :
    scaleHomeo hρ ha hlo hhi (mk q) = mk (q.1, ρ q.1 * q.2) := rfl

end Susp

/-! ## 2. Rescaling the lift of developing data -/

section Rescale

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **Developing data with the lift rescaled by a constant `c > 0`**: same covering, developing
map and holonomy, lift `c w`. -/
def GammaLinkCircle.DevData.scaleLift (Δ : C.DevData) {c : ℝ} (hc : 0 < c) : C.DevData where
  E := Δ.E
  periodic := Δ.periodic
  d := Δ.d
  dev := Δ.dev
  hol := Δ.hol
  d_add_one := Δ.d_add_one
  vlift s := c • Δ.vlift s
  continuous_vlift := continuous_const.smul Δ.continuous_vlift
  tpMk_vlift_ne s := by
    rw [tpMk_smul_vec]
    exact smul_ne_zero hc.ne' (Δ.tpMk_vlift_ne s)
  dirOf_vlift s := by
    rw [dirOf_smul_of_pos C.pt (Δ.tpMk_vlift_ne s) hc]
    exact Δ.dirOf_vlift s
  vlift_add_one s := by
    show c • Δ.vlift (s + 1) = _
    rw [Δ.vlift_add_one, map_smul]

/-- `Γ_p` commutes with `arcVec`. -/
theorem arcVec_gammaP_pt (p : HS 2) (A : GammaP p) (w : 𝕄) (t : ℝ) :
    arcVec p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) w) t =
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec p w t) := by
  simp only [arcVec, map_add, map_smul]
  rw [show ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p from A.2]

/-- The radial factor of the reparametrisation `t ↦ suspAngle c⁻¹ 0 t`. -/
def scaleRad (c t : ℝ) : ℝ := √((Real.cos t + 0 * Real.sin t) ^ 2 + (c⁻¹ * Real.sin t) ^ 2)

theorem scaleRad_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : 0 < scaleRad c t :=
  Real.sqrt_pos.2 (suspAngle_sq_pos (inv_ne_zero hc.ne') 0 t)

/-- **The vector identity of the rescaled lift**: on the segment through `c w`, the angle
`suspAngle c⁻¹ 0 t` carries the vector `(scaleRad c t)⁻¹ (cos t p + sin t w)`. -/
theorem arcVec_smul_suspAngle (p : HS 2) (w : 𝕄) {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Icc 0 Real.pi) :
    arcVec p (c • w) (suspAngle c⁻¹ 0 t) = (scaleRad c t)⁻¹ • arcVec p w t := by
  have hpos := suspAngle_sq_pos (inv_ne_zero hc.ne') 0 t
  have hr := Real.sqrt_pos.2 hpos
  have hY : 0 ≤ c⁻¹ * Real.sin t :=
    mul_nonneg (inv_nonneg.2 hc.le) (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)
  rw [arcVec, arcVec, suspAngle, cos_upAngle hpos, sin_upAngle hpos hY, scaleRad]
  set r := √((Real.cos t + 0 * Real.sin t) ^ 2 + (c⁻¹ * Real.sin t) ^ 2)
  match_scalars
  · field_simp
    ring
  · field_simp

end Rescale

/-! ## 3. The change of lift is an isomorphism of κ-suspensions that does not preserve the radius -/

section Counterexample

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The fibrewise reparametrisation `[σ, t] ↦ [σ, suspAngle 2⁻¹ 0 t]` of `𝔢(L)`. -/
def halfReparam (L : Type) [TopologicalSpace L] : BiSusp L ≃ₜ BiSusp L :=
  BiSusp.reparamHomeo (a := fun _ : L => (2 : ℝ)⁻¹) (b := fun _ => 0) continuous_const
    continuous_const fun _ => by norm_num

/-- The radial factor `√(cos² t + (sin t / 2)²)` read on `𝔢(L)`. -/
def halfRad (L : Type) [TopologicalSpace L] (x : BiSusp L) : ℝ≥0 :=
  ⟨scaleRad 2 (BiSusp.ht x), Real.sqrt_nonneg _⟩

theorem continuous_halfRad : Continuous (halfRad L) := by
  refine Continuous.subtype_mk ?_ _
  unfold scaleRad
  have := BiSusp.continuous_ht (S := L)
  fun_prop

theorem half_le_halfRad (x : BiSusp L) : (2⁻¹ : ℝ≥0) ≤ halfRad L x := by
  show ((2⁻¹ : ℝ≥0) : ℝ) ≤ scaleRad 2 (BiSusp.ht x)
  rw [scaleRad, NNReal.coe_inv, NNReal.coe_ofNat]
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [Real.sin_sq_add_cos_sq (BiSusp.ht x), sq_nonneg (Real.cos (BiSusp.ht x))]

theorem halfRad_le_one (x : BiSusp L) : halfRad L x ≤ 1 := by
  show scaleRad 2 (BiSusp.ht x) ≤ ((1 : ℝ≥0) : ℝ)
  rw [scaleRad, NNReal.coe_one]
  refine Real.sqrt_le_one.mpr ?_
  nlinarith [Real.sin_sq_add_cos_sq (BiSusp.ht x), sq_nonneg (Real.sin (BiSusp.ht x))]

/-- **The change-of-lift map** `[x, r] ↦ [halfReparam x, halfRad x · r]` of `e(𝔢(L))`. -/
def changeOfLift (L : Type) [TopologicalSpace L] : Susp (BiSusp L) ≃ₜ Susp (BiSusp L) :=
  (Susp.scaleHomeo continuous_halfRad (by norm_num : (0 : ℝ≥0) < 2⁻¹) half_le_halfRad
    halfRad_le_one).trans (suspCongr (halfReparam L))

theorem changeOfLift_mk (q : BiSusp L × ℝ≥0) :
    changeOfLift L (Susp.mk q) = Susp.mk (halfReparam L q.1, halfRad L q.1 * q.2) := rfl

theorem r_changeOfLift (q : BiSusp L × ℝ≥0) :
    (changeOfLift L (Susp.mk q)).r = halfRad L q.1 * q.2 := rfl

theorem halfReparam_mk (σ : L) (t : Icc (0 : ℝ) Real.pi) :
    halfReparam L (BiSusp.mk σ t) =
      BiSusp.mk σ ⟨suspAngle 2⁻¹ 0 t, suspAngle_mem _ _ _⟩ :=
  BiSusp.reparam_mk (fun _ : L => (2 : ℝ)⁻¹) (fun _ => 0) σ t

theorem halfReparam_mem_poles_iff (x : BiSusp L) :
    halfReparam L x ∈ BiSusp.poles L ↔ x ∈ BiSusp.poles L := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  rw [halfReparam_mk]
  simp only [BiSusp.poles, mem_setOf_eq, BiSusp.ht_mk]
  rw [suspAngle_eq_zero_iff (by norm_num) _ t.2, suspAngle_eq_pi_iff (by norm_num) _ t.2]

/-- **The change of lift is an isomorphism of κ-suspensions** `e(Δ) → e(Δ.scaleLift 2)`, every
`κ`, defined on all of `e(𝔢(L))` and fixing the vertex: in cone charts it reads as the element
`diag(1, g)` of `G_κ` that relates the two lifts (`g ∈ Γ_p`). -/
theorem GammaLinkCircle.DevData.isIso_changeOfLift (κ : ℝ) (Δ : C.DevData) :
    (Δ.liftedSusp.kSuspStructure κ).IsIso
      ((Δ.scaleLift (two_pos : (0 : ℝ) < 2)).liftedSusp.kSuspStructure κ)
      (changeOfLift L).toOpenPartialHomeomorph := by
  set Δ₂ := Δ.scaleLift (two_pos : (0 : ℝ) < 2)
  have hρpos : ∀ x, 0 < halfRad L x := fun x =>
    lt_of_lt_of_le (by norm_num) (half_le_halfRad x)
  refine ⟨fun z _ => ?_, fun z _ hzs e he hze e' he' hze' => ?_⟩
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show changeOfLift L (Susp.mk q) ∈ Δ₂.liftedSusp.kSuspSing ↔ Susp.mk q ∈ Δ.liftedSusp.kSuspSing
    rw [changeOfLift_mk]
    rcases eq_zero_or_pos q.2 with h0 | hq2
    · have e1 : Susp.mk (halfReparam L q.1, halfRad L q.1 * q.2) ∈
          (Susp.O : Set (Susp (BiSusp L))) := Susp.mk_mem_O.2 (by simp [h0])
      have e2 : Susp.mk q ∈ (Susp.O : Set (Susp (BiSusp L))) := Susp.mk_mem_O.2 h0
      exact ⟨fun _ => Or.inl e2, fun _ => Or.inl e1⟩
    · rw [Δ₂.liftedSusp.mk_mem_kSuspSing_iff (q := (halfReparam L q.1, halfRad L q.1 * q.2))
        (mul_pos (hρpos _) hq2), Δ.liftedSusp.mk_mem_kSuspSing_iff hq2]
      exact halfReparam_mem_poles_iff q.1
  · obtain ⟨a, ⟨c, W, hW, hl, rfl⟩, rfl⟩ := he
    obtain ⟨b, ⟨c', W', hW', hl', rfl⟩, rfl⟩ := he'
    rw [LiftedChart.kConeChart_source] at hze hze'
    obtain ⟨Q, ⟨hQ1, hQ2⟩, rfl⟩ := hze
    obtain ⟨q, hq, hqQ⟩ := hQ1
    -- the point `F x` lies in the source of `c'`
    have hFQ : changeOfLift L (Susp.mk Q) =
        Susp.mk (halfReparam L Q.1, halfRad L Q.1 * Q.2) := changeOfLift_mk Q
    obtain ⟨Q', hQ', hQQ'⟩ := hze'
    have hQ'e : Q' = (halfReparam L Q.1, halfRad L Q.1 * Q.2) :=
      Susp.eq_of_mk_eq_of_pos (hQQ'.trans hFQ) hQ'.2
    have hQ'1 := hQ'.1
    rw [hQ'e] at hQ'1
    obtain ⟨q', hq', hqq'⟩ := hQ'1
    set t' : Icc (0 : ℝ) Real.pi := ⟨suspAngle 2⁻¹ 0 q.2, suspAngle_mem _ _ _⟩
    have hreg : (q.1, t') ∈ BiSusp.regSet (univ : Set L) := by
      refine ⟨trivial, lt_of_le_of_ne t'.2.1 fun h => ?_, lt_of_le_of_ne t'.2.2 fun h => ?_⟩
      · exact hq.2.1.ne' ((suspAngle_eq_zero_iff (by norm_num) _ q.2.2).1 h.symm)
      · exact hq.2.2.ne ((suspAngle_eq_pi_iff (by norm_num) _ q.2.2).1 h)
    have hFq : halfReparam L Q.1 = BiSusp.mk' (q.1, t') := by
      rw [← hqQ]; exact halfReparam_mk q.1 q.2
    have hq'e : q' = (q.1, t') :=
      BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg (hqq'.trans hFq)
    have hσ' : q.1 ∈ c'.source := by
      have := hq'.1
      rwa [hq'e] at this
    -- the two lifts: `W′ = 2 g W` near `σ`, `g = A′ ρⁿ A⁻¹ ∈ Γ_p`
    obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
    obtain ⟨s', hs', A', hA'⟩ := hl' q.1 hσ'
    have hs'' : Δ.E s' = q.1 := hs'
    obtain ⟨n, hn⟩ := Δ.periodic.fiber s s' (hs.trans hs''.symm)
    set g₀ : GammaP C.pt := A' * Δ.hol ^ n * A⁻¹
    have hev : ∀ᶠ s'' in 𝓝 s, W' (Δ.E s'') =
        (2 : ℝ) • ((g₀ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W (Δ.E s'')) := by
      have ht : Tendsto (fun s'' => s'' + (n : ℝ)) (𝓝 s) (𝓝 s') := by
        rw [hn]
        exact (continuous_add_const _).tendsto s
      filter_upwards [hA, ht.eventually hA'] with s'' h1 h2
      have h2' : W' (Δ.E (s'' + n)) = ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          ((2 : ℝ) • Δ.vlift (s'' + n)) := h2
      rw [show W' (Δ.E s'') = W' (Δ.E (s'' + n)) by rw [Δ.periodic.add_int], h2',
        Δ.vlift_add_int, h1]
      simp only [g₀, map_smul, gammaP_coe_mul_apply, gammaP_coe_inv_apply]
    have hevσ : ∀ᶠ σ'' in 𝓝 q.1, W' σ'' =
        (2 : ℝ) • ((g₀ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (W σ'') := by
      rw [← hs]
      exact Δ.eventually_of_eventually_E hev
    refine ⟨kLinGroup κ 2 (g₀ : Causal.Flat.lorentz 2), ?_⟩
    -- the identity, near `[x, r]`
    have H : ∀ᶠ X in 𝓝 Q.1, ∀ r : ℝ≥0,
        (liftedConeChart c' W' hW').kConeChart κ (changeOfLift L (Susp.mk (X, r))) =
          kLinGroup κ 2 (g₀ : Causal.Flat.lorentz 2) •
            (liftedConeChart c W hW).kConeChart κ (Susp.mk (X, r)) := by
      rw [← hqQ, BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
      filter_upwards [continuous_fst.continuousAt.eventually hevσ] with q'' h2 r
      apply Subtype.ext
      rw [changeOfLift_mk]
      show kStraight κ (((halfRad L (BiSusp.mk' q'') * r : ℝ≥0) : ℝ) •
          suspVec C.pt W' (halfReparam L (BiSusp.mk q''.1 q''.2))) =
        kLin ((g₀ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (kStraight κ ((r : ℝ) • suspVec C.pt W (BiSusp.mk' q'')))
      rw [halfReparam_mk, suspVec_mk, suspVec_mk', h2, arcVec_smul_suspAngle _ _ two_pos q''.2.2,
        arcVec_gammaP_pt, ← kStraight_lorentz κ (g₀ : Causal.Flat.lorentz 2).2, map_smul]
      congr 1
      have hR := scaleRad_pos (two_pos : (0 : ℝ) < 2) q''.2
      have hρ : ((halfRad L (BiSusp.mk' q'') : ℝ≥0) : ℝ) = scaleRad 2 q''.2 := rfl
      rw [NNReal.coe_mul, hρ, smul_smul, mul_comm (scaleRad 2 q''.2) r, mul_assoc,
        mul_inv_cancel₀ hR.ne', mul_one]
    rw [Susp.nhds_mk_of_pos hQ2, eventually_map]
    filter_upwards [(continuous_fst.tendsto Q).eventually H] with P hP using hP P.2

/-- **The change of lift preserves the radius on no neighbourhood of the vertex**: it agrees
there with the radial extension `Susp.map f` of no map `f` (in particular with no `suspCongr f`,
lifted or not, flip or not). -/
theorem changeOfLift_not_eventually_eq_map [Nonempty L] (f : BiSusp L → BiSusp L)
    {x₀ : Susp (BiSusp L)} (hx₀ : x₀ ∈ (Susp.O : Set (Susp (BiSusp L)))) :
    ¬ ∀ᶠ z in 𝓝 x₀, changeOfLift L z = Susp.map f z := by
  intro h
  obtain ⟨ε, hε, hsub⟩ := (Susp.hasBasis_nhds_O hx₀).mem_iff.1 h
  set σ : L := Classical.arbitrary L
  have hpi : Real.pi / 2 ∈ Icc (0 : ℝ) Real.pi := ⟨by positivity, by linarith [Real.pi_pos]⟩
  set x : BiSusp L := BiSusp.mk σ ⟨Real.pi / 2, hpi⟩
  have hz : Susp.mk (x, ε / 2) ∈ (Susp.ball ε : Set (Susp (BiSusp L))) :=
    show ε / 2 < ε from half_lt_self hε.ne'
  have e := congrArg Susp.r (hsub hz)
  rw [r_changeOfLift, Susp.r_map] at e
  have hx : halfRad L x = 2⁻¹ := by
    apply NNReal.eq
    show scaleRad 2 (BiSusp.ht x) = ((2⁻¹ : ℝ≥0) : ℝ)
    rw [BiSusp.ht_mk, scaleRad, NNReal.coe_inv, NNReal.coe_ofNat]
    simp only [Real.cos_pi_div_two, Real.sin_pi_div_two, add_zero, mul_one]
    rw [show (0 : ℝ) ^ 2 + (2⁻¹ : ℝ) ^ 2 = (2⁻¹) ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  rw [hx] at e
  have e' : ((2⁻¹ : ℝ≥0) : ℝ) * ((ε : ℝ) / 2) = (ε : ℝ) / 2 := by
    have := congrArg (fun u : ℝ≥0 => (u : ℝ)) e
    simpa using this
  have hε' : (0 : ℝ) < ε := hε
  rw [NNReal.coe_inv, NNReal.coe_ofNat] at e'
  linarith

/-- **For every circle `L` and every developing data `Δ`, there are developing data `Δ′` of the
same circle and a vertex germ isomorphism `ψ : e(Δ) → e(Δ′)` (global, every `κ`) which agrees on
no neighbourhood of the vertex with the radial extension of any map `BiSusp L → BiSusp L`.**
`Δ′ = Δ.scaleLift 2`, `ψ = changeOfLift L`. -/
theorem GammaLinkCircle.DevData.exists_vertexGerm_not_eventually_eq_map (κ : ℝ)
    (Δ : C.DevData) :
    ∃ (Δ' : C.DevData) (ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L)))
      (x₀ : Susp (BiSusp L)), x₀ ∈ ψ.source ∧ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧ ψ.source = univ ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ ∧
      ∀ f : BiSusp L → BiSusp L, ¬ ∀ᶠ z in 𝓝 x₀, ψ z = Susp.map f z := by
  haveI := C.nonempty
  set x₀ : Susp (BiSusp L) := Susp.mk (BiSusp.north L, 0)
  have hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) := Susp.mk_mem_O.2 rfl
  refine ⟨Δ.scaleLift two_pos, (changeOfLift L).toOpenPartialHomeomorph, x₀, trivial, hO,
    Susp.mk_mem_O.2 (by simp), rfl, Δ.isIso_changeOfLift κ, fun f =>
    changeOfLift_not_eventually_eq_map f hO⟩

/-- **The converse form of vertex germ rigidity, as the note states it, does not hold** (N37 § 3,
« a vertex germ isomorphism ψ coincides near the vertex with suspCongr f […] the radius preserved
because kLin acts on the 𝕄 part only »), every `κ`: even for one circle `L = L′` and two
developing data of it, a vertex germ isomorphism of the κ-suspensions need not agree near the
vertex with the radial extension `Susp.map f` of any map `f` — a fortiori with no `suspCongr f`,
lifted or not, composed with the flip or not (`suspCongr (f.trans flip) = Susp.map (flip ∘ f)`). -/
theorem not_vertexGerm_eq_suspMap (κ : ℝ) :
    ¬ ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ Δ' : C.DevData)
      (ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L))) (x₀ : Susp (BiSusp L)),
      x₀ ∈ ψ.source → x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) →
      ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) →
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ →
      ∃ f : BiSusp L → BiSusp L, ∀ᶠ z in 𝓝 x₀, ψ z = Susp.map f z := by
  intro hall
  obtain ⟨L, _, C, -, -, -⟩ :=
    exists_lightlike_round_trip (HS.base_mem (d := 2) (by norm_num) HSPiece.bdPlus).1 1
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ', ψ, x₀, hx₀, hO, hO', -, hψ, hno⟩ :=
    Δ.exists_vertexGerm_not_eventually_eq_map κ
  obtain ⟨f, hf⟩ := hall L _ C Δ Δ' ψ x₀ hx₀ hO hO' hψ
  exact hno f hf

end Counterexample

/-! ## 4. What does hold: a vertex germ isomorphism is conical near the vertex, with a radial factor -/

section Conical

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

theorem kStraight_injective (κ : ℝ) : Function.Injective (kStraight κ : 𝕄 → KAmb 2) :=
  fun u v h => by
    rw [← kStraightInv_kStraight κ u, ← kStraightInv_kStraight κ v, h]

/-- **The development identity on the vectors**: `r′ (cos t′ p′ + sin t′ w′(s′)) =
r B (cos t p + sin t w(s))` (`Ξ_κ` is injective and `Lorentz`-equivariant). -/
theorem GammaLinkCircle.DevData.smul_arcVec_eq_of_kDev (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData) {B : Causal.Flat.lorentz 2} {x y : ℝ × ℝ × ℝ}
    (h : Δ'.kDev κ y = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x)) :
    y.2.2 • arcVec C'.pt (Δ'.vlift y.1) y.2.1 =
      x.2.2 • (B : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift x.1) x.2.1) := by
  unfold kDev at h
  rw [← kStraight_lorentz κ B.2, map_smul] at h
  exact kStraight_injective κ h

/-- **A vertex germ isomorphism is conical near the vertex**, every `κ`, every pair of links: in
the reading `Ψ` of `vertex_germ_rigidity_all`, `Ψ(s, t, r) = (s′, t′, c(s, t) r)` for `r < δ`,
with `(s′, t′)` and the **radial factor** `c(s, t) = r′/r` independent of `r`. The factor need not
be `1` (`GX.changeOfLift_not_eventually_eq_map`), so the radius is not preserved. -/
theorem GammaLinkCircle.DevData.vertex_germ_conical (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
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
      (m = 1 ∨ m = -1) ∧ (B • C.pt = C'.pt ∨ B • C.pt = -C'.pt) ∧
      ∀ x ∈ vRegion δ, ∀ r ∈ Ioo 0 δ,
        Ψ (x.1, x.2.1, r) = ((Ψ x).1, (Ψ x).2.1, (Ψ x).2.2 / x.2.2 * r) := by
  obtain ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, -, hm, -, hax, hrad⟩ :=
    vertex_germ_rigidity_all κ Δ Δ' hx₀ hO hO' hψ
  refine ⟨δ, hδ, B, m, Ψ, hΨc, hΨ, hm, hax, fun x hx r hr => ?_⟩
  have hy : ((x.1, x.2.1, r) : ℝ × ℝ × ℝ) ∈ vRegion δ := ⟨hx.1, hx.2.1, hr.1, hr.2⟩
  obtain ⟨h1, h2⟩ := hrad x hx r hr
  have kx := Δ.smul_arcVec_eq_of_kDev κ Δ' (hΨ x hx).2.2.2.1
  have ky := Δ.smul_arcVec_eq_of_kDev κ Δ' (hΨ _ hy).2.2.2.1
  rw [h1, h2] at ky
  simp only at ky
  have hx2 : x.2.2 ≠ 0 := hx.2.2.1.ne'
  have hV : arcVec C'.pt (Δ'.vlift (Ψ x).1) (Ψ x).2.1 ≠ 0 :=
    arcVec_ne_zero C'.pt (Δ'.tpMk_vlift_ne _) _
  have e : (Ψ (x.1, x.2.1, r)).2.2 • arcVec C'.pt (Δ'.vlift (Ψ x).1) (Ψ x).2.1 =
      ((Ψ x).2.2 / x.2.2 * r) • arcVec C'.pt (Δ'.vlift (Ψ x).1) (Ψ x).2.1 := by
    rw [ky, mul_comm, ← smul_smul, div_eq_mul_inv, mul_comm, ← smul_smul, kx, smul_smul,
      smul_smul, mul_assoc, inv_mul_cancel₀ hx2, mul_one]
  exact Prod.ext h1 (Prod.ext h2 (smul_left_injective ℝ hV e))

end Conical

/-! ## 5. Scaled lifted HS-isomorphisms and their rescaled suspensions -/

section Scaled

variable {S S' : Type*} [TopologicalSpace S] [TopologicalSpace S']

namespace LiftedSingularHSStructure

/-- **A scaled lifted HS-isomorphism** `(f, ρ)`: a homeomorphism `f` matching the singular sets
which reads, near every regular point and in any lifted charts, as an element of `SO₀(1,2)` on
the lifts **up to the positive factor `ρ`**: `ρ(y) b(f y) = g a(y)`. With `ρ ≡ 1` it is a lifted
HS-isomorphism (`isScaledLiftedIso_one_iff`). -/
def IsScaledLiftedIso (B : LiftedSingularHSStructure S) (B' : LiftedSingularHSStructure S')
    (f : S ≃ₜ S') (ρ : S → ℝ≥0) : Prop :=
  (∀ x, f x ∈ B'.sing ↔ x ∈ B.sing) ∧
    ∀ x, x ∉ B.sing → ∀ a ∈ B.atlas, x ∈ a.chart.source → ∀ b ∈ B'.atlas,
      f x ∈ b.chart.source →
      ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x,
        ((ρ y : ℝ≥0) : ℝ) • b.lift (f y) = (g : 𝕄 ≃ₗ[ℝ] 𝕄) (a.lift y)

/-- With the factor `1`, a scaled lifted HS-isomorphism is a lifted HS-isomorphism. -/
theorem isScaledLiftedIso_one_iff {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {f : S ≃ₜ S'} :
    B.IsScaledLiftedIso B' f 1 ↔ B.IsLiftedIso B' f.toOpenPartialHomeomorph := by
  simp only [IsScaledLiftedIso, IsLiftedIso, Pi.one_apply, NNReal.coe_one, one_smul,
    Homeomorph.toOpenPartialHomeomorph_apply, Homeomorph.toOpenPartialHomeomorph_source,
    mem_univ, forall_const]

/-- **A scaled lifted HS-isomorphism is an HS-isomorphism** (the factor is invisible in `HS²`). -/
theorem IsScaledLiftedIso.isIso {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {f : S ≃ₜ S'} {ρ : S → ℝ≥0}
    (h : B.IsScaledLiftedIso B' f ρ) (hρ : ∀ x, 0 < ρ x) :
    B.toSingular.IsIso B'.toSingular f.toOpenPartialHomeomorph := by
  refine ⟨fun x _ => h.1 x, ?_⟩
  rintro x - hxs _ ⟨a, ha, rfl⟩ hxa _ ⟨b, hb, rfl⟩ hxb
  obtain ⟨g, hg⟩ := h.2 x hxs a ha hxa b hb hxb
  refine ⟨g, ?_⟩
  have hφ : ∀ᶠ y in 𝓝 x, f y ∈ b.chart.source :=
    f.continuous.continuousAt.preimage_mem_nhds (b.chart.open_source.mem_nhds hxb)
  filter_upwards [hg, a.chart.open_source.mem_nhds hxa, hφ] with y hy hya hyb
  show b.chart (f y) = g • a.chart y
  rw [a.chart_eq_rayNormalize hya (HS.pole 2), b.chart_eq_rayNormalize hyb (HS.pole 2),
    lorentz_smul_rayNormalize g (a.lift_ne y hya), ← hy,
    rayNormalize_smul_of_pos _ (b.lift_ne _ hyb) (NNReal.coe_pos.2 (hρ y))]

/-- **The rescaled suspension `[σ, r] ↦ [f σ, ρ(σ) r]` of a scaled lifted HS-isomorphism is an
isomorphism of κ-suspensions**, vertex included, every `κ`. -/
theorem IsScaledLiftedIso.kSusp_isIso (κ : ℝ) {B : LiftedSingularHSStructure S}
    {B' : LiftedSingularHSStructure S'} {f : S ≃ₜ S'} {ρ : S → ℝ≥0}
    (h : B.IsScaledLiftedIso B' f ρ) (hρ : Continuous ρ) {a b : ℝ≥0} (ha : 0 < a)
    (hlo : ∀ x, a ≤ ρ x) (hhi : ∀ x, ρ x ≤ b) :
    (B.kSuspStructure κ).IsIso (B'.kSuspStructure κ)
      ((Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f)).toOpenPartialHomeomorph := by
  have hρpos : ∀ x, 0 < ρ x := fun x => ha.trans_le (hlo x)
  have hΦ : ∀ q : S × ℝ≥0, (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) (Susp.mk q) =
      Susp.mk (f q.1, ρ q.1 * q.2) := fun q => rfl
  refine ⟨fun z _ => ?_, fun z _ hzs e he hze e' he' hze' => ?_⟩
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show _ ∈ B'.kSuspSing ↔ Susp.mk q ∈ B.kSuspSing
    rw [Homeomorph.toOpenPartialHomeomorph_apply, hΦ]
    rcases eq_zero_or_pos q.2 with h0 | hq2
    · have e1 : Susp.mk (f q.1, ρ q.1 * q.2) ∈ (Susp.O : Set (Susp S')) :=
        Susp.mk_mem_O.2 (by simp [h0])
      have e2 : Susp.mk q ∈ (Susp.O : Set (Susp S)) := Susp.mk_mem_O.2 h0
      exact ⟨fun _ => Or.inl e2, fun _ => Or.inl e1⟩
    · rw [B'.mk_mem_kSuspSing_iff (q := (f q.1, ρ q.1 * q.2)) (mul_pos (hρpos _) hq2),
        B.mk_mem_kSuspSing_iff hq2]
      exact h.1 q.1
  · obtain ⟨a, ha', rfl⟩ := he
    obtain ⟨b', hb', rfl⟩ := he'
    rw [LiftedChart.kConeChart_source] at hze hze'
    obtain ⟨q, ⟨hq1, hq2⟩, rfl⟩ := hze
    rw [Homeomorph.toOpenPartialHomeomorph_apply, hΦ] at hze'
    obtain ⟨q', ⟨hq'1, hq'2⟩, hqq'⟩ := hze'
    have hq'e := Susp.eq_of_mk_eq_of_pos hqq' hq'2
    rw [hq'e] at hq'1
    have hq1s : q.1 ∉ B.sing := fun hs => hzs (Or.inr ⟨q, ⟨hs, trivial⟩, rfl⟩)
    obtain ⟨g, hg⟩ := h.2 q.1 hq1s a ha' hq1 b' hb' hq'1
    refine ⟨kLinGroup κ 2 g, ?_⟩
    rw [Susp.nhds_mk_of_pos hq2, eventually_map]
    filter_upwards [(continuous_fst.tendsto q).eventually hg] with Q hQ
    apply Subtype.ext
    rw [Homeomorph.toOpenPartialHomeomorph_apply, hΦ]
    show kStraight κ (((ρ Q.1 * Q.2 : ℝ≥0) : ℝ) • b'.lift (f Q.1)) =
      kLin (g : 𝕄 ≃ₗ[ℝ] 𝕄) (kStraight κ ((Q.2 : ℝ) • a.lift Q.1))
    rw [NNReal.coe_mul, mul_comm, ← smul_smul, hQ, ← map_smul, kStraight_lorentz κ g.2]

end LiftedSingularHSStructure

end Scaled

/-! ## 6. The corrected converse: a vertex germ isomorphism is, near the vertex, the rescaled suspension of a scaled lifted HS-isomorphism -/

section Converse

variable {L L' : Type} [TopologicalSpace L] [TopologicalSpace L'] {C : GammaLinkCircle L}
  {C' : GammaLinkCircle L'}

/-- The regular points of `BiSusp S` are dense: every `[σ, t]` is the limit of `[σ, t′]`,
`t′ ∈ ]0, π[`. -/
theorem BiSusp.dense_compl_poles {S : Type*} [TopologicalSpace S] :
    Dense (BiSusp.poles S)ᶜ := by
  intro x
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  set γ : ℝ → BiSusp S := fun u => BiSusp.mk σ (projIcc 0 Real.pi Real.pi_pos.le u)
  have hγ : Continuous γ :=
    BiSusp.continuous_mk'.comp (continuous_const.prodMk continuous_projIcc)
  have hγt : γ t = BiSusp.mk σ t := by simp [γ, projIcc_val]
  have hcl : (t : ℝ) ∈ closure (Ioo 0 Real.pi) := by
    rw [closure_Ioo Real.pi_pos.ne]; exact t.2
  haveI := mem_closure_iff_nhdsWithin_neBot.1 hcl
  rw [← hγt]
  refine mem_closure_of_tendsto (f := γ) (b := 𝓝[Ioo 0 Real.pi] (t : ℝ))
    ((hγ.tendsto _).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun u hu => ?_)
  show γ u ∉ BiSusp.poles S
  rw [BiSusp.notMem_poles_iff]
  simp only [γ, BiSusp.ht_mk, projIcc_of_mem _ (Ioo_subset_Icc_self hu)]
  exact hu

/-- **A vertex germ isomorphism is conical on a ball around the vertex**: some `ε > 0`, a
continuous `F : BiSusp L → BiSusp L′` and a continuous positive `c` with
`ψ [x, r] = [F x, c(x) r]` for `r < ε`, every `x`, singular rays included (by density). -/
theorem GammaLinkCircle.DevData.exists_conical (κ : ℝ) (Δ : C.DevData) (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    ∃ ε : ℝ≥0, 0 < ε ∧ (Susp.ball ε : Set (Susp (BiSusp L))) ⊆ ψ.source ∧
      ∃ (F : BiSusp L → BiSusp L') (c : BiSusp L → ℝ≥0), Continuous F ∧ Continuous c ∧
        (∀ x, 0 < c x) ∧ ∀ x, ∀ r < ε, ψ (Susp.mk (x, r)) = Susp.mk (F x, c x * r) := by
  haveI : T2Space (BiSusp L') := C'.t2Space_susp
  obtain ⟨δ, hδ, B, m, Ψ, -, hΨ, -, -, hlin⟩ := Δ.vertex_germ_conical κ Δ' hx₀ hO hO' hψ
  obtain ⟨ε₀, hε₀, hball⟩ := Susp.exists_ball_subset_of_isOpen ψ.open_source hO hx₀
  set ε : ℝ≥0 := min ε₀ δ.toNNReal
  have hε : 0 < ε := lt_min hε₀ (Real.toNNReal_pos.2 hδ)
  have hεδ : (ε : ℝ) ≤ δ := by
    have := min_le_right ε₀ δ.toNNReal
    have h2 : ((δ.toNNReal : ℝ≥0) : ℝ) = δ := Real.coe_toNNReal _ hδ.le
    exact (NNReal.coe_le_coe.2 this).trans h2.le
  have hsub : (Susp.ball ε : Set (Susp (BiSusp L))) ⊆ ψ.source :=
    (Susp.ball_mono (min_le_left _ _)).trans hball
  set r₀ : ℝ≥0 := ε / 2
  have hr₀ : 0 < r₀ := half_pos hε
  have hr₀ε : r₀ < ε := half_lt_self hε.ne'
  have hsrc : ∀ x, ∀ r < ε, Susp.mk (x, r) ∈ ψ.source := fun x r hr => hsub hr
  have hnotO : ∀ z ∈ ψ.source, z ∉ (Susp.O : Set (Susp (BiSusp L))) →
      ψ z ∉ (Susp.O : Set (Susp (BiSusp L'))) := fun z hz hzO h =>
    hzO (ψ.injOn hz hx₀ (Susp.eq_of_mem_O h hO') ▸ hO)
  have hpos : ∀ x, 0 < (ψ (Susp.mk (x, r₀))).r := fun x =>
    Susp.notMem_O_iff.1 (hnotO _ (hsrc x r₀ hr₀ε) (Susp.notMem_O_iff.2 hr₀))
  have hcont : ∀ r < ε, Continuous fun x => ψ (Susp.mk (x, r)) := fun r hr =>
    ψ.continuousOn.comp_continuous (Susp.continuous_mk_left r) fun x => hsrc x r hr
  set F : BiSusp L → BiSusp L' := fun x => Susp.dir (ψ (Susp.mk (x, r₀)))
  set c : BiSusp L → ℝ≥0 := fun x => (ψ (Susp.mk (x, r₀))).r / r₀
  have hF : Continuous F := continuous_iff_continuousAt.2 fun x =>
    (Susp.continuousAt_dir (hpos x)).comp (f := fun x => ψ (Susp.mk (x, r₀)))
      (hcont r₀ hr₀ε).continuousAt
  have hc : Continuous c := (Susp.continuous_r.comp (hcont r₀ hr₀ε)).div_const r₀
  have hcpos : ∀ x, 0 < c x := fun x => div_pos (hpos x) hr₀
  refine ⟨ε, hε, hsub, F, c, hF, hc, hcpos, fun x r hr => ?_⟩
  rcases eq_zero_or_pos r with h0 | hr0
  · subst h0
    have e1 : Susp.mk (x, (0 : ℝ≥0)) = x₀ := Susp.eq_of_mem_O (Susp.mk_mem_O.2 rfl) hO
    rw [e1]
    exact Susp.eq_of_mem_O hO' (Susp.mk_mem_O.2 (mul_zero _))
  -- the regular points, through the reading `Ψ`
  have hreg : ∀ x ∉ BiSusp.poles L, ψ (Susp.mk (x, r)) = Susp.mk (F x, c x * r) := by
    intro x hx
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
    have ht := BiSusp.notMem_poles_iff.1 hx
    rw [BiSusp.ht_mk] at ht
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    have hk : ∀ u : ℝ≥0, Δ.kPt (s, (t : ℝ), (u : ℝ)) = Susp.mk (BiSusp.mk (Δ.E s) t, u) := by
      intro u
      simp only [kPt, projIcc_val, Real.toNNReal_coe]
    have hy₀ : ((s, (t : ℝ), (r₀ : ℝ)) : ℝ × ℝ × ℝ) ∈ vRegion δ :=
      ⟨ht.1, ht.2, hr₀, lt_of_lt_of_le (NNReal.coe_lt_coe.2 hr₀ε) hεδ⟩
    have hrδ : (r : ℝ) ∈ Ioo 0 δ := ⟨hr0, lt_of_lt_of_le (NNReal.coe_lt_coe.2 hr) hεδ⟩
    have hy : ((s, (t : ℝ), (r : ℝ)) : ℝ × ℝ × ℝ) ∈ vRegion δ := ⟨ht.1, ht.2, hrδ.1, hrδ.2⟩
    set y₀ : ℝ × ℝ × ℝ := (s, (t : ℝ), (r₀ : ℝ))
    have e0 := (hΨ y₀ hy₀).2.2.1
    rw [hk] at e0
    have e1 := (hΨ _ hy).2.2.1
    rw [hk, show ((s, (t : ℝ), (r : ℝ)) : ℝ × ℝ × ℝ) = (y₀.1, y₀.2.1, (r : ℝ)) from rfl,
      hlin y₀ hy₀ r hrδ] at e1
    have hΨpos := (hΨ y₀ hy₀).2.1.2.2
    have hFx : F (BiSusp.mk (Δ.E s) t) = BiSusp.mk (Δ'.E (Ψ y₀).1)
        (projIcc 0 Real.pi Real.pi_pos.le (Ψ y₀).2.1) := by
      show Susp.dir (ψ (Susp.mk (BiSusp.mk (Δ.E s) t, r₀))) = _
      rw [e0]
      exact Susp.dir_mk_of_pos (Real.toNNReal_pos.2 hΨpos)
    have hcx : ((c (BiSusp.mk (Δ.E s) t) : ℝ≥0) : ℝ) = (Ψ y₀).2.2 / r₀ := by
      show (((ψ (Susp.mk (BiSusp.mk (Δ.E s) t, r₀))).r / r₀ : ℝ≥0) : ℝ) = _
      rw [e0, r_kPt, NNReal.coe_div, Real.coe_toNNReal _ hΨpos.le]
    rw [e1, hFx]
    show Susp.mk (_, _) = Susp.mk (_, _)
    congr 2
    apply NNReal.eq
    rw [NNReal.coe_mul, hcx, Real.coe_toNNReal _ (by positivity)]
  have hc1 := hcont r hr
  have hc2 : Continuous fun x => Susp.mk (F x, c x * r) :=
    Susp.continuous_mk.comp (hF.prodMk (hc.mul continuous_const))
  exact congrFun (hc1.ext_on BiSusp.dense_compl_poles hc2 fun x hx => hreg x hx) x

/-- **The reading of a conical vertex germ isomorphism is a scaled lifted HS-isomorphism**: if
`ψ [x, r] = [F x, c(x) r]` for `r < ε`, then `(F, c)` reads, in lifted charts and near every
regular point, as `c(y) b(F y) = A′ ρ′ⁿ B A⁻¹ a(y)`, from the development
`D′ ∘ Ψ = diag(1, B) ∘ D` of `vertex_germ_rigidity_all`. -/
theorem GammaLinkCircle.DevData.isScaledLiftedIso_of_conical (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ)
    {ε : ℝ≥0} (hε : 0 < ε) (hsub : (Susp.ball ε : Set (Susp (BiSusp L))) ⊆ ψ.source)
    (f : BiSusp L ≃ₜ BiSusp L') {c : BiSusp L → ℝ≥0} (hcpos : ∀ x, 0 < c x)
    (hcon : ∀ x, ∀ r < ε, ψ (Susp.mk (x, r)) = Susp.mk (f x, c x * r)) :
    Δ.liftedSusp.IsScaledLiftedIso Δ'.liftedSusp f c := by
  have hε2 : ε / 2 < ε := half_lt_self hε.ne'
  have hε2p : 0 < ε / 2 := half_pos hε
  refine ⟨fun x => ?_, fun x hxs a ha hxa b hb hFxb => ?_⟩
  · -- the singular sets, read on the ray `[x, ε/2]`
    have hz := hψ.1 (Susp.mk (x, ε / 2)) (hsub (show ε / 2 < ε from hε2))
    rw [hcon x _ hε2] at hz
    exact (Δ'.liftedSusp.mk_mem_kSuspSing_iff (q := (f x, c x * (ε / 2)))
      (mul_pos (hcpos x) hε2p)).symm.trans (hz.trans (Δ.liftedSusp.mk_mem_kSuspSing_iff hε2p))
  obtain ⟨c₁, W, hW, hl, rfl⟩ := ha
  obtain ⟨c₂, W', hW', hl', rfl⟩ := hb
  obtain ⟨q, hq, rfl⟩ := hxa
  obtain ⟨q', hq', hq'e⟩ := hFxb
  obtain ⟨s, hs, A, hA⟩ := hl q.1 hq.1
  -- the reading
  obtain ⟨δ, hδ, B, _m, Ψ, hΨc, hΨ, -, -, -⟩ := Δ.vertex_germ_conical κ Δ' hx₀ hO hO' hψ
  set r₀ : ℝ≥0 := min (ε / 2) (δ / 2).toNNReal
  have hr₀ : 0 < r₀ := lt_min hε2p (Real.toNNReal_pos.2 (half_pos hδ))
  have hr₀ε : r₀ < ε := (min_le_left _ _).trans_lt hε2
  have hr₀δ : (r₀ : ℝ) < δ := by
    have h1 : (r₀ : ℝ) ≤ ((δ / 2).toNNReal : ℝ) := NNReal.coe_le_coe.2 (min_le_right _ _)
    rw [Real.coe_toNNReal _ (half_pos hδ).le] at h1
    linarith
  have hvR : IsOpen (vRegion δ) := by
    unfold vRegion
    have h1 : Continuous fun x : ℝ × ℝ × ℝ => x.2.1 := continuous_fst.comp continuous_snd
    have h2 : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := continuous_snd.comp continuous_snd
    exact (isOpen_lt continuous_const h1).inter ((isOpen_lt h1 continuous_const).inter
      ((isOpen_lt continuous_const h2).inter (isOpen_lt h2 continuous_const)))
  have hmem : ∀ (s'' : ℝ) (t'' : ℝ), 0 < t'' → t'' < Real.pi →
      ((s'', t'', (r₀ : ℝ)) : ℝ × ℝ × ℝ) ∈ vRegion δ := fun s'' t'' h1 h2 =>
    ⟨h1, h2, hr₀, hr₀δ⟩
  -- the description of `(f, c)` on the covering
  have hdesc : ∀ (s'' : ℝ) (t'' : Icc (0 : ℝ) Real.pi) (h1 : 0 < (t'' : ℝ))
      (h2 : (t'' : ℝ) < Real.pi),
      f (BiSusp.mk (Δ.E s'') t'') = BiSusp.mk (Δ'.E (Ψ (s'', (t'' : ℝ), (r₀ : ℝ))).1)
        (projIcc 0 Real.pi Real.pi_pos.le (Ψ (s'', (t'' : ℝ), (r₀ : ℝ))).2.1) ∧
      ((c (BiSusp.mk (Δ.E s'') t'') : ℝ≥0) : ℝ) * r₀ = (Ψ (s'', (t'' : ℝ), (r₀ : ℝ))).2.2 := by
    intro s'' t'' h1 h2
    have hy := hmem s'' t'' h1 h2
    have e0 := (hΨ _ hy).2.2.1
    have hk : Δ.kPt (s'', (t'' : ℝ), (r₀ : ℝ)) = Susp.mk (BiSusp.mk (Δ.E s'') t'', r₀) := by
      simp only [kPt, projIcc_val, Real.toNNReal_coe]
    rw [hk, hcon _ _ hr₀ε] at e0
    have e1 := Susp.eq_of_mk_eq_of_pos e0 (mul_pos (hcpos _) hr₀)
    refine ⟨(Prod.ext_iff.1 e1).1, ?_⟩
    have e2 := congrArg (fun u : ℝ≥0 => (u : ℝ)) (Prod.ext_iff.1 e1).2
    simp only [NNReal.coe_mul] at e2
    rw [e2]
    exact Real.coe_toNNReal _ (hΨ _ hy).2.1.2.2.le
  -- the point `f x` and the lift of `b` there
  have hqs : q = (Δ.E s, q.2) := Prod.ext hs.symm rfl
  set Ψ₀ := Ψ (s, (q.2 : ℝ), (r₀ : ℝ))
  have hΨ₀ := (hΨ _ (hmem s q.2 hq.2.1 hq.2.2)).2.1
  obtain ⟨hf₀, -⟩ := hdesc s q.2 hq.2.1 hq.2.2
  have hΨ₀I : Ψ₀.2.1 ∈ Icc 0 Real.pi := ⟨hΨ₀.1.le, hΨ₀.2.1.le⟩
  have hreg₀ : ((Δ'.E Ψ₀.1, projIcc 0 Real.pi Real.pi_pos.le Ψ₀.2.1) :
      L' × Icc (0 : ℝ) Real.pi) ∈ BiSusp.regSet (univ : Set L') := by
    refine ⟨trivial, ?_, ?_⟩ <;> rw [projIcc_of_mem _ hΨ₀I]
    · exact hΨ₀.1
    · exact hΨ₀.2.1
  have hfx : f (BiSusp.mk' q) = BiSusp.mk' (Δ'.E Ψ₀.1, projIcc 0 Real.pi Real.pi_pos.le Ψ₀.2.1) := by
    rw [hqs]; exact hf₀
  have hq'eq := BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ hreg₀ (hq'e.trans hfx)
  have hσ' : Δ'.E Ψ₀.1 ∈ c₂.source := by
    have := hq'.1; rw [hq'eq] at this; exact this
  obtain ⟨s', hs', A', hA'⟩ := hl' _ hσ'
  obtain ⟨n, hn⟩ := Δ'.periodic.fiber Ψ₀.1 s' hs'.symm
  refine ⟨(A' : Causal.Flat.lorentz 2) * ((Δ'.hol ^ n : GammaP C'.pt) : Causal.Flat.lorentz 2) *
    B * ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2), ?_⟩
  -- the neighbourhood, through the covering `(s, t) ↦ [E s, t]`
  rw [BiSusp.nhds_mk ⟨trivial, hq.2⟩, eventually_map]
  have hopen : IsOpenMap (Prod.map Δ.E (id : Icc (0 : ℝ) Real.pi → Icc (0 : ℝ) Real.pi)) :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id
  have hΨt : Tendsto (fun p : ℝ × Icc (0 : ℝ) Real.pi => (Ψ (p.1, (p.2 : ℝ), (r₀ : ℝ))).1 + n)
      (𝓝 (s, q.2)) (𝓝 s') := by
    have hca : ContinuousAt Ψ (s, (q.2 : ℝ), (r₀ : ℝ)) :=
      hΨc.continuousAt (hvR.mem_nhds (hmem s q.2 hq.2.1 hq.2.2))
    have hg : Continuous fun p : ℝ × Icc (0 : ℝ) Real.pi => ((p.1, (p.2 : ℝ), (r₀ : ℝ)) :
        ℝ × ℝ × ℝ) := by fun_prop
    have hca' : ContinuousAt (fun p : ℝ × Icc (0 : ℝ) Real.pi => Ψ (p.1, (p.2 : ℝ), (r₀ : ℝ)))
        (s, q.2) := ContinuousAt.comp (g := Ψ) hca (hg.continuousAt (x := (s, q.2)))
    have := ((continuous_fst.continuousAt.comp hca').add
      (continuousAt_const (y := ((n : ℤ) : ℝ)))).tendsto
    rw [hn]; exact this
  have hIoo : ∀ᶠ p : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, q.2),
      0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < Real.pi :=
    ((continuous_subtype_val.comp continuous_snd).continuousAt (x := (s, q.2))).eventually
      (isOpen_Ioo.mem_nhds ⟨hq.2.1, hq.2.2⟩)
  have hev : ∀ᶠ p : ℝ × Icc (0 : ℝ) Real.pi in 𝓝 (s, q.2),
      ((c (BiSusp.mk' (Prod.map Δ.E id p)) : ℝ≥0) : ℝ) •
          suspVec C'.pt W' (f (BiSusp.mk' (Prod.map Δ.E id p))) =
        (((A' : Causal.Flat.lorentz 2) * ((Δ'.hol ^ n : GammaP C'.pt) : Causal.Flat.lorentz 2) *
          B * ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : Causal.Flat.lorentz 2) :
            𝕄 ≃ₗ[ℝ] 𝕄) (suspVec C.pt W (BiSusp.mk' (Prod.map Δ.E id p))) := by
    filter_upwards [(continuous_fst.tendsto (s, q.2)).eventually hA, hΨt.eventually hA', hIoo]
      with p h1 h3 ht
    obtain ⟨hf'', hc''⟩ := hdesc p.1 p.2 ht.1 ht.2
    set Ψ'' := Ψ (p.1, (p.2 : ℝ), (r₀ : ℝ))
    have hy := hmem p.1 p.2 ht.1 ht.2
    have hΨ'' := (hΨ _ hy).2.1
    have hkd := Δ.smul_arcVec_eq_of_kDev κ Δ' (hΨ _ hy).2.2.2.1
    have hW'' : W' (Δ'.E Ψ''.1) = ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((((Δ'.hol ^ n : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (Δ'.vlift Ψ''.1)) := by
      rw [← Δ'.periodic.add_int Ψ''.1 n, h3, Δ'.vlift_add_int]
    show ((c (BiSusp.mk (Δ.E p.1) p.2) : ℝ≥0) : ℝ) •
        suspVec C'.pt W' (f (BiSusp.mk (Δ.E p.1) p.2)) =
      (((A' : Causal.Flat.lorentz 2) * ((Δ'.hol ^ n : GammaP C'.pt) : Causal.Flat.lorentz 2) *
        B * ((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : Causal.Flat.lorentz 2) :
          𝕄 ≃ₗ[ℝ] 𝕄) (suspVec C.pt W (BiSusp.mk (Δ.E p.1) p.2))
    rw [hf'', suspVec_mk, suspVec_mk, projIcc_of_mem _ ⟨hΨ''.1.le, hΨ''.2.1.le⟩, hW'', h1,
      arcVec_gammaP_pt, arcVec_gammaP_pt, arcVec_gammaP_pt, ← map_smul, ← map_smul]
    have hcr : ((c (BiSusp.mk (Δ.E p.1) p.2) : ℝ≥0) : ℝ) = Ψ''.2.2 / r₀ := by
      rw [← hc'', mul_div_cancel_right₀ _ (NNReal.coe_pos.2 hr₀).ne']
    rw [hcr, div_eq_mul_inv, mul_comm, ← smul_smul, hkd, smul_smul,
      inv_mul_cancel₀ (NNReal.coe_pos.2 hr₀).ne', one_smul]
    show _ = ((A' : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      ((((Δ'.hol ^ n : GammaP C'.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
        ((B : 𝕄 ≃ₗ[ℝ] 𝕄) ((((A⁻¹ : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
          (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (arcVec C.pt (Δ.vlift p.1) p.2)))))
    rw [gammaP_coe_inv_apply]
  have himg := hopen.image_mem_nhds hev
  rw [show Prod.map Δ.E id (s, q.2) = q from hqs.symm] at himg
  filter_upwards [himg] with q'' hq''
  obtain ⟨p, hp, rfl⟩ := hq''
  exact hp

/-- **The converse form of vertex germ rigidity, corrected** (every `κ`, every pair of links):
a vertex germ isomorphism `ψ : e(𝔢(L)) → e(𝔢(L′))` coincides on a neighbourhood of the vertex
with the rescaled suspension `[σ, r] ↦ [f σ, ρ(σ) r]` of a global scaled lifted HS-isomorphism
`(f, ρ)`, `f : BiSusp L ≃ₜ BiSusp L′`, `ρ` continuous with values in `[a, b]`, `a > 0`. -/
theorem GammaLinkCircle.DevData.vertex_germ_eq_scaledSusp (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    ∃ (f : BiSusp L ≃ₜ BiSusp L') (ρ : BiSusp L → ℝ≥0) (hρ : Continuous ρ) (a b : ℝ≥0)
      (ha : 0 < a) (hlo : ∀ x, a ≤ ρ x) (hhi : ∀ x, ρ x ≤ b),
      Δ.liftedSusp.IsScaledLiftedIso Δ'.liftedSusp f ρ ∧
      ∀ᶠ z in 𝓝 x₀, ψ z = (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f) z := by
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  haveI : Nonempty L := C.nonempty
  haveI : Nonempty (BiSusp L) := ⟨BiSusp.north L⟩
  obtain ⟨ε, hε, hsub, F, c, hF, hc, hcpos, hcon⟩ := Δ.exists_conical κ Δ' hx₀ hO hO' hψ
  have hx₀' : ψ x₀ ∈ ψ.symm.source := ψ.map_source hx₀
  have hO'' : ψ.symm (ψ x₀) ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    rw [ψ.left_inv hx₀]; exact hO
  obtain ⟨ε', hε', hsub', F', c', hF', -, hc'pos, hcon'⟩ :=
    Δ'.exists_conical κ Δ hx₀' hO' hO'' hψ.symm
  -- small radii
  have hsmall : ∀ (k : ℝ≥0) {e e' : ℝ≥0}, 0 < e → 0 < e' →
      ∃ r : ℝ≥0, 0 < r ∧ r < e ∧ k * r < e' := by
    intro k e e' he he'
    have ht : Tendsto (fun r : ℝ≥0 => (r, k * r)) (𝓝[>] 0) (𝓝 (0, 0)) := by
      have : Tendsto (fun r : ℝ≥0 => (r, k * r)) (𝓝 0) (𝓝 (0, k * 0)) :=
        (continuous_id.prodMk (continuous_const.mul continuous_id)).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨r, hr, hr0⟩ := ((ht.eventually ((isOpen_Iio.prod isOpen_Iio).mem_nhds
      (show ((0 : ℝ≥0), (0 : ℝ≥0)) ∈ Iio e ×ˢ Iio e' from ⟨he, he'⟩))).and
        self_mem_nhdsWithin).exists
    exact ⟨r, hr0, hr.1, hr.2⟩
  have hleft : ∀ x, F' (F x) = x := by
    intro x
    obtain ⟨r, hr0, hr, hcr⟩ := hsmall (c x) hε hε'
    have e1 := hcon x r hr
    have e2 := hcon' (F x) (c x * r) hcr
    have e3 := ψ.left_inv (hsub (a := Susp.mk (x, r)) (show r < ε from hr))
    rw [e1, e2] at e3
    exact (Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos e3.symm hr0)).1.symm
  have hright : ∀ y, F (F' y) = y := by
    intro y
    obtain ⟨r, hr0, hr, hcr⟩ := hsmall (c' y) hε' hε
    have e1 := hcon' y r hr
    have e2 := hcon (F' y) (c' y * r) hcr
    have e3 := ψ.right_inv (hsub' (a := Susp.mk (y, r)) (show r < ε' from hr))
    rw [e1, e2] at e3
    exact (Prod.ext_iff.1 (Susp.eq_of_mk_eq_of_pos e3.symm hr0)).1.symm
  set f : BiSusp L ≃ₜ BiSusp L' :=
    { toFun := F, invFun := F', left_inv := hleft, right_inv := hright,
      continuous_toFun := hF, continuous_invFun := hF' }
  -- the bounds of `c`
  obtain ⟨xm, -, hxm⟩ := isCompact_univ.exists_isMinOn univ_nonempty hc.continuousOn
  obtain ⟨xM, -, hxM⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  have hlo : ∀ x, c xm ≤ c x := fun x => hxm (mem_univ x)
  have hhi : ∀ x, c x ≤ c xM := fun x => hxM (mem_univ x)
  refine ⟨f, c, hc, c xm, c xM, hcpos xm, hlo, hhi,
    Δ.isScaledLiftedIso_of_conical κ Δ' hx₀ hO hO' hψ hε hsub f hcpos hcon, ?_⟩
  filter_upwards [(Susp.isOpen_ball ε).mem_nhds (Susp.O_subset_ball hε hO)] with z hz
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  exact hcon q.1 q.2 hz

/-- **The corrected converse, assembled**: the global rescaled suspension `Φ` extending the germ
is an isomorphism of κ-suspensions on all of `e(𝔢(L))`, and `f` is an HS-isomorphism
`𝔢(L) → 𝔢(L′)`. -/
theorem GammaLinkCircle.DevData.exists_global_iso_of_vertex_germ (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    ∃ (f : BiSusp L ≃ₜ BiSusp L') (Φ : Susp (BiSusp L) ≃ₜ Susp (BiSusp L')),
      Δ.suspStructure.IsIso Δ'.suspStructure f.toOpenPartialHomeomorph ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ)
        Φ.toOpenPartialHomeomorph ∧
      (∀ z, Φ z ∈ (Susp.O : Set (Susp (BiSusp L'))) ↔ z ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      (∀ z, Susp.dir (Φ z) = f (Susp.dir z) ∨ z ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      ∀ᶠ z in 𝓝 x₀, ψ z = Φ z := by
  obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev⟩ :=
    Δ.vertex_germ_eq_scaledSusp κ Δ' hx₀ hO hO' hψ
  have hρpos : ∀ x, 0 < ρ x := fun x => ha.trans_le (hlo x)
  refine ⟨f, (Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f), ?_,
    hiso.kSusp_isIso κ hρ ha hlo hhi, fun z => ?_, fun z => ?_, hev⟩
  · have := hiso.isIso hρpos
    rwa [Δ.toSingular_liftedSusp, Δ'.toSingular_liftedSusp] at this
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show Susp.mk (f q.1, ρ q.1 * q.2) ∈ (Susp.O : Set (Susp (BiSusp L'))) ↔ q.2 = 0
    rw [Susp.mk_mem_O]
    exact ⟨fun h => (mul_eq_zero.1 h).resolve_left (hρpos _).ne', fun h => by simp [h]⟩
  · obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    rcases eq_zero_or_pos q.2 with h0 | hq2
    · exact Or.inr (Susp.mk_mem_O.2 h0)
    · left
      show Susp.dir (Susp.mk (f q.1, ρ q.1 * q.2)) = f (Susp.dir (Susp.mk q))
      rw [Susp.dir_mk_of_pos (mul_pos (hρpos _) hq2), Susp.dir_mk_of_pos hq2]

/-- **When the printed form holds: exactly when `ψ` preserves the radius near the vertex.** A
vertex germ isomorphism coincides near the vertex with `suspCongr f` for a global lifted
HS-isomorphism `f` (the target's form; `f` is composed with the flip in the antipodal case, as
any homeomorphism may be) **iff** `(ψ z).r = z.r` near the vertex. -/
theorem GammaLinkCircle.DevData.exists_lifted_suspCongr_iff (κ : ℝ) (Δ : C.DevData)
    (Δ' : C'.DevData)
    {ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L'))} {x₀ : Susp (BiSusp L)}
    (hx₀ : x₀ ∈ ψ.source) (hO : x₀ ∈ (Susp.O : Set (Susp (BiSusp L))))
    (hO' : ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L'))))
    (hψ : (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ) :
    (∃ f : BiSusp L ≃ₜ BiSusp L',
      Δ.liftedSusp.IsLiftedIso Δ'.liftedSusp f.toOpenPartialHomeomorph ∧
      ∀ᶠ z in 𝓝 x₀, ψ z = suspCongr f z) ↔ ∀ᶠ z in 𝓝 x₀, (ψ z).r = z.r := by
  constructor
  · rintro ⟨f, -, hf⟩
    filter_upwards [hf] with z hz
    rw [hz]
    exact Susp.r_map f z
  · intro hr
    obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev⟩ :=
      Δ.vertex_germ_eq_scaledSusp κ Δ' hx₀ hO hO' hψ
    obtain ⟨ε, hε, hsub⟩ := (Susp.hasBasis_nhds_O hO).mem_iff.1 (hr.and hev)
    have hρ1 : ∀ x, ρ x = 1 := by
      intro x
      have hz : Susp.mk (x, ε / 2) ∈ (Susp.ball ε : Set (Susp (BiSusp L))) :=
        show ε / 2 < ε from half_lt_self hε.ne'
      obtain ⟨h1, h2⟩ := hsub hz
      rw [h2] at h1
      have e : ρ x * (ε / 2) = ε / 2 := h1
      have hε2 : (ε / 2 : ℝ≥0) ≠ 0 := (half_pos hε).ne'
      calc ρ x = ρ x * (ε / 2) / (ε / 2) := by rw [mul_div_cancel_right₀ _ hε2]
        _ = 1 := by rw [e, div_self hε2]
    obtain rfl : ρ = 1 := funext hρ1
    refine ⟨f, LiftedSingularHSStructure.isScaledLiftedIso_one_iff.1 hiso, ?_⟩
    filter_upwards [hev] with z hz
    rw [hz]
    obtain ⟨q, rfl⟩ := Susp.mk_surjective z
    show Susp.mk (f q.1, (1 : BiSusp L → ℝ≥0) q.1 * q.2) = Susp.mk (f q.1, q.2)
    rw [Pi.one_apply, one_mul]

end Converse

/-! ## 7. Instances -/

section Instances

/-- **Instance of the corrected converse with a factor `≠ 1`**, every `κ`: on the circle of
`GX.exists_lightlike_round_trip`, the change-of-lift germ `e(Δ) → e(Δ.scaleLift 2)` meets every
hypothesis of `vertex_germ_eq_scaledSusp`, and every pair `(f, ρ)` it can return has `ρ ≠ 1`
somewhere (`ρ ≡ 1` would make it `Susp.map f` near the vertex). -/
theorem vertex_germ_eq_scaledSusp_changeOfLift (κ : ℝ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ Δ' : C.DevData)
      (ψ : OpenPartialHomeomorph (Susp (BiSusp L)) (Susp (BiSusp L))) (x₀ : Susp (BiSusp L)),
      x₀ ∈ ψ.source ∧ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      ψ x₀ ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ'.liftedSusp.kSuspStructure κ) ψ ∧
      (∃ (f : BiSusp L ≃ₜ BiSusp L) (ρ : BiSusp L → ℝ≥0),
        Δ.liftedSusp.IsScaledLiftedIso Δ'.liftedSusp f ρ ∧
        ∀ᶠ z in 𝓝 x₀, ψ z = Susp.map f (Susp.scale ρ z)) ∧
      ∀ (f : BiSusp L ≃ₜ BiSusp L) (ρ : BiSusp L → ℝ≥0),
        (∀ᶠ z in 𝓝 x₀, ψ z = Susp.map f (Susp.scale ρ z)) → ∃ x, ρ x ≠ 1 := by
  obtain ⟨L, _, C, -, -, -⟩ :=
    exists_lightlike_round_trip (HS.base_mem (d := 2) (by norm_num) HSPiece.bdPlus).1 1
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨Δ', ψ, x₀, hx₀, hO, hO', -, hψ, hno⟩ :=
    Δ.exists_vertexGerm_not_eventually_eq_map κ
  obtain ⟨f, ρ, hρ, a, b, ha, hlo, hhi, hiso, hev⟩ :=
    Δ.vertex_germ_eq_scaledSusp κ Δ' hx₀ hO hO' hψ
  refine ⟨L, inferInstance, C, Δ, Δ', ψ, x₀, hx₀, hO, hO', hψ, ⟨f, ρ, hiso, hev⟩,
    fun f' ρ' hev' => ?_⟩
  by_contra h
  push Not at h
  obtain rfl : ρ' = 1 := funext h
  refine hno f' ?_
  filter_upwards [hev'] with z hz
  rw [hz]
  obtain ⟨q, rfl⟩ := Susp.mk_surjective z
  show Susp.mk (f' q.1, (1 : BiSusp L → ℝ≥0) q.1 * q.2) = Susp.mk (f' q.1, q.2)
  rw [Pi.one_apply, one_mul]

/-- **Instance of the printed form**: the flip germ `e(𝔢(L)) → e(𝔢(L⁻))` of
`vertex_germ_rigidity_all_flip` preserves the radius, so `exists_lifted_suspCongr_iff` returns a
global lifted HS-isomorphism `f` with `ψ = suspCongr f` near the vertex, every `κ`, every `Δ`. -/
theorem GammaLinkCircle.DevData.exists_lifted_suspCongr_flip {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (κ : ℝ) (Δ : C.DevData) [Nonempty L] :
    ∃ f : BiSusp L ≃ₜ BiSusp L,
      Δ.liftedSusp.IsLiftedIso Δ.antipode.liftedSusp f.toOpenPartialHomeomorph ∧
      ∀ᶠ z in 𝓝 (Susp.mk (BiSusp.north L, 0)),
        suspCongr (BiSusp.flip (S := L)) z = suspCongr f z := by
  have hO : Susp.mk (BiSusp.north L, (0 : ℝ≥0)) ∈ (Susp.O : Set (Susp (BiSusp L))) :=
    Susp.mk_mem_O.2 rfl
  refine (Δ.exists_lifted_suspCongr_iff κ Δ.antipode
    (ψ := (suspCongr (BiSusp.flip (S := L))).toOpenPartialHomeomorph) (by simp) hO
    (Susp.mk_mem_O.2 rfl) (Δ.isLiftedIso_flip.kSusp_isIso_congr κ)).2 ?_
  exact Eventually.of_forall fun z => Susp.r_map _ z

end Instances

end GX
