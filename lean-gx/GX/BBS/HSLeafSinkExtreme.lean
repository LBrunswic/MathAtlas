import GX.BBS.HSLeafEndsRegular
import GX.BBS.HSBTZSpiral
import GX.BBS.HSLeafSink

/-!
# The half-leaves near an extreme BTZ-like point end at it

Research target `T-bbs-leaf-sink-extreme` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N64 § 1,
third line of the table): the local part, at an extreme BTZ-like point, of `bbscor:Lclosed`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2046–2053). **No label is marked** (SCOPE (a)). 0 `sorry`,
standard axioms only.

> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

The type, at `p ∈ ∂ℍ²₊`, the holonomy being parabolic and the degree `0` (l.880–882):

> \item If $I=i^-(\ell(p))$, then $L=i^-(L)$ and $i^+(L)=\emptyset$.
> The singularity is then called a \textit{extreme BTZ-like future singularity}. (l.887–888)

The past ones are the « similar » case `p ∈ ∂ℍ²₋` (l.889–891).

## Main declarations

`A` is the HS-structure on `M`, `ε = ±1` the foliation, `x` a point with a link `C` at `p̄`
(`A.IsApexLink x C`) of type `.extremeBTZ b`, `p = C.pt` (light-like, future for `b = true`, past for
`b = false`). `FutureEnd`, `PastEnd` are those of `GX.LeafEndsRegular`.

* **The sinks**, `M` Hausdorff. `futureEnd_near` (`b = true`): for every `V ∈ 𝓝 x`, every regular de
  Sitter point `q` near `x` has a future `ε`-half-leaf contained in `V`, which converges to `x`.
  `pastEnd_near` (`b = false`): the same for the past half-leaves. `futureSink`, `pastSink`: the same in
  the form of N64 § 1 (« it converges to a point `z ∈ V` outside `A.regDeSitter` »), and every such `z`
  is `x`.
* **The half-leaves that accumulate at `x`**, `M` Hausdorff, by the general part of `GX.BBS.HSLeafSink`:
  `futureEnd_of_mem_closure_extremeBTZ` (`b = true`: a future half-leaf with `x` in its closure converges
  to `x`), `notMem_closure_past_extremeBTZ` (`x` is not in the closure of a past half-leaf); for
  `b = false`, `pastEnd_of_mem_closure_extremeBTZ` and `notMem_closure_future_extremeBTZ`.
* **The gauge.** `lightGauge p y = B(ŷ, p)`, `ŷ = dsHat y`; `lightGauge_smul`: invariant by `Γ_p`;
  `lightGauge_isoCurve`: affine along the leaves; `lightSlope_neg`: on the leaf of a point where it is not
  `0`, it decreases strictly toward the future if `p` is future, toward the past if `p` is past;
  `lightGauge_arcPt`: for `y = [cos t p + sin t w] ∈ dS²`, `0 < t < π`, `w` not on the line of `p`,
  `β(y)² (2 cos t B(p, w) + sin t Q(w)) = sin t B(p, w)²`. On `𝔢(L)`: `photonGauge Δ`, read in any chart
  (`photonGauge_eq_of_mem`). `photonGauge_apex`: at an extreme BTZ-like `p̄` it is positive on
  `regDeSitter`, every point `≠ p̄` near `p̄` is in `regDeSitter`, and the gauge is small exactly when
  the height is; `tendsto_photonGauge_iff`: along de Sitter points the gauge tends to `0` iff the height
  does. `photonGauge_isoFutArc`: where it is not `0` it is strictly monotone along the non-constant future
  arcs, decreasing for `p ∈ ∂ℍ²₊`, increasing for `p ∈ ∂ℍ²₋`.
* **Tools.** `range_d`, `d_injective_of_extremeBTZ`: the developed directions are exactly the half-circle
  `{B(p, ·) > 0}`, each developed once; `exists_lift_of_half` lifts a path of such directions;
  `exists_cone_lift`: the leaf toward `p̄` in the coordinates `(s, t)`. `isLeafRay_of_read`: a
  continuous path, injective on `[0, ∞[` and read there along one leaf of `dS²` with a strictly increasing
  parameter, is a future `LeafSink.IsLeafRay`; that such a ray, if it converges outside `A.regDeSitter`, is
  the future half-leaf of its origin is `LeafSink.IsLeafRay.futureEnd`.
* **Instances.** `futureSink_instance`, `pastSink_instance`: the suspension of an extreme circle of each sign
  (`GX.exists_cuspExtreme_hsSphere`), `x = p̄`, `ε = 1` and `ε = −1`: every hypothesis holds, and in every
  neighbourhood of `p̄` there is a regular de Sitter point with the conclusion.

## Hypothesis checklist

| roadmap (T-bbs-leaf-sink-extreme) / l.2048–2052 | here |
|---|---|
| `A : SingularHSStructure M`, `M` Hausdorff | ✓ carried (`[T2Space M]`); `A` is not asked to be a singular HS-surface, nor `M` compact |
| `x` with a link of type `.extremeBTZ true` | ✓ carried (`A.IsApexLink x C`, `C.HasType (.extremeBTZ true)`); `.extremeBTZ false` for the past |
| `ε² = 1`, both foliations | ✓ carried |
| `q ∈ A.regDeSitter`, near `x` | ✓ carried in the sinks |
| (not in the block) the half-leaves that accumulate at `x` | `x` in the closure of the half-leaf of `p` is the hypothesis of `futureEnd_of_mem_closure_extremeBTZ` and `pastEnd_of_mem_closure_extremeBTZ`; the two `notMem_closure_…` hold for every `p : M` |
| « `T` contains no CCC » (l.2044), positive, causal (l.1862) | ⚠ weakened: not assumed |

## SCOPE (disclosed)

* **(a) This is a local statement, not `bbscor:Lclosed`.** It says how the half-leaves that come near, or
  accumulate at, an extreme BTZ-like point end, and which do not accumulate there. That a half-leaf with an empty limit set comes near such a point or near a
  photon, and the other kinds of ends, are not here.
* **(b) Half-leaves.** The statements are on the future (past) half-leaf of each point `q`, not on a
  parametrisation of the whole leaf by `ℝ` (l.2041).
* **(c) The type** is that of `GX.LinkType.extremeBTZ`: the developed directions are `i^∓(ℓ(p))` without the
  two directions tangent to `∂ℍ²±` (OQ-116 (b)), where l.887–888 has `i^-(ℓ(p))`.
* **(d) The gauge** is defined in `dS²` and on `𝔢(L)`, not on `M`. Its value `0` off `dS²` and at the two
  apices is a convention.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLeafEndsRegular` and `GX.BBS.HSBTZSpiral`, and on `GX.BBS.HSLeafSink`; lean-causal only
through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped GX.LeafEndsRegular GX.PhotonSides

namespace GX

namespace LeafSinkExtreme

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The light-like gauge in `dS²` -/

section Model

variable {p : HS 2} {ε κ : ℝ} {σ y : HS 2}

/-- **The gauge at a light-like `p`**: `β_p(y) = B(ŷ, p)`, `ŷ = dsHat y` (`0` off `dS²`). -/
def lightGauge (p y : HS 2) : ℝ := Causal.Flat.minkB (dsHat y) (p : 𝕄)

theorem lightGauge_eq (p y : HS 2) : lightGauge p y =
    (Real.sqrt (Causal.Flat.minkQ (y : 𝕄)))⁻¹ * Causal.Flat.minkB (y : 𝕄) (p : 𝕄) := by
  rw [lightGauge, dsHat, Causal.Flat.minkB_smul_left]

theorem lightGauge_pos_iff (hy : y ∈ HS.piece 2 .deSitter) :
    0 < lightGauge p y ↔ 0 < Causal.Flat.minkB (y : 𝕄) (p : 𝕄) := by
  rw [lightGauge_eq]
  exact mul_pos_iff_of_pos_left (inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hy)))

/-- **`β_p` is invariant by `Γ_p`.** -/
theorem lightGauge_smul (g : GammaP p) (y : HS 2) :
    lightGauge p ((g : Causal.Flat.lorentz 2) • y) = lightGauge p y := by
  by_cases hy : y ∈ HS.piece 2 .deSitter
  · unfold lightGauge
    rw [dsHat_smul _ hy, Causal.Flat.minkB_comm, minkB_gammaP, Causal.Flat.minkB_comm]
  · have hy' : (g : Causal.Flat.lorentz 2) • y ∉ HS.piece 2 .deSitter := fun h =>
      hy ((HS.smul_mem_piece_iff _).1 h)
    unfold lightGauge
    rw [dsHat_eq_zero hy, dsHat_eq_zero hy']

/-- The slope of the gauge along the `ε`-leaf of `σ`: `B(n, p)/√Q(σ)`, `n = isoDir ε σ`. -/
def lightSlope (p : HS 2) (ε : ℝ) (σ : HS 2) : ℝ :=
  (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (p : 𝕄)

/-- **Along an isotropic leaf the gauge is affine.** -/
theorem lightGauge_isoCurve (hε : ε ^ 2 = 1) (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    lightGauge p (isoCurve ε σ s) = lightGauge p σ + s * lightSlope p ε σ := by
  rw [lightGauge, dsHat_isoCurve hε hσ, lightGauge_eq, lightSlope, Causal.Flat.minkB_smul_left,
    Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left]
  ring

/-- **The gauge decreases strictly along the leaves toward the side `κ` of `p`** (`κ = 1`: `p` future
light-like; `κ = −1`: past): `n` is not on the line of `p`, since `B(n, σ) = 0 ≠ B(p, σ)`. -/
theorem lightSlope_neg (hε : ε ^ 2 = 1) (hp : Causal.Flat.minkQ (p : 𝕄) = 0)
    (hκ : Causal.Flat.IsFutureCausal (κ • (p : 𝕄))) (hκ0 : κ ≠ 0) (hσ : σ ∈ HS.piece 2 .deSitter)
    (h : lightGauge p σ ≠ 0) : κ * lightSlope p ε σ < 0 := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hn := isIsoNull_isoDir hε hq
  have h1 := Causal.Flat.minkB_nonpos_of_future hn.1 hκ
  rw [Causal.Flat.minkB_smul_right] at h1
  have h2 : Causal.Flat.minkB (isoDir ε (σ : 𝕄)) (p : 𝕄) ≠ 0 := by
    intro h0
    rw [Causal.Flat.minkB_comm] at h0
    have h3 : tpMk p (isoDir ε (σ : 𝕄)) = 0 := by
      by_contra hne
      exact (minkQ_pos_of_minkB_eq_zero hp h0 hne).ne' hn.2.1
    obtain ⟨c, hc⟩ := (tpMk_eq_zero_iff _).1 h3
    have h4 := hn.2.2.2
    rw [hc, Causal.Flat.minkB_smul_right] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact hn.2.2.1 (by rw [hc, h5, zero_smul])
    · exact h (by rw [lightGauge_eq, h5, mul_zero])
  have hk : 0 < (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 hq)
  rw [lightSlope, mul_left_comm]
  exact mul_neg_of_pos_of_neg hk (lt_of_le_of_ne h1 (mul_ne_zero hκ0 h2))

/-- **The parameter at which the leaf reaches the gauge `0`**, the leaf being read as
`v ↦ isoCurve ε σ (κ v)`: `v* = β(σ)/(−κ k)`, `k` the slope. -/
def lightEnd (p : HS 2) (κ ε : ℝ) (σ : HS 2) : ℝ := lightGauge p σ / -(κ * lightSlope p ε σ)

/-- A direction on the side `B(p, ·) > 0`: `y` is not on the line of `p`, and its direction at `p`
is in the open half-circle. -/
theorem nullPairing_dirOf_pos (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄}
    (h : 0 < Causal.Flat.minkB (p : 𝕄) w) : tpMk p w ≠ 0 ∧ 0 < nullPairing p (dirOf p w) := by
  have hne : tpMk p w ≠ 0 := by
    intro h0
    obtain ⟨c, rfl⟩ := (tpMk_eq_zero_iff _).1 h0
    rw [Causal.Flat.minkB_smul_right, ← Causal.Flat.minkQ_eq_minkB, hp, mul_zero] at h
    exact lt_irrefl _ h
  refine ⟨hne, ?_⟩
  rw [nullPairing_dirOf p hp hne]
  exact mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) h

/-- **The gauge at `y = [cos t p + sin t w] ∈ dS²`**, `0 < t < π`: with
`F = 2 cos t B(p, w) + sin t Q(w)`, `w` not on the line of `p`: `F > 0`, `β² F = sin t B(p, w)²`, and
`β > 0` if `B(p, w) > 0`. -/
theorem lightGauge_arcPt (hp : Causal.Flat.minkQ (p : 𝕄) = 0) {w : 𝕄} (hw : tpMk p w ≠ 0) {t : ℝ}
    (ht0 : 0 < t) (htπ : t < Real.pi) (hd : arcPt p w t ∈ HS.piece 2 .deSitter) :
    0 < 2 * Real.cos t * Causal.Flat.minkB (p : 𝕄) w + Real.sin t * Causal.Flat.minkQ w ∧
      lightGauge p (arcPt p w t) ^ 2 *
          (2 * Real.cos t * Causal.Flat.minkB (p : 𝕄) w + Real.sin t * Causal.Flat.minkQ w) =
        Real.sin t * Causal.Flat.minkB (p : 𝕄) w ^ 2 ∧
      (0 < Causal.Flat.minkB (p : 𝕄) w → 0 < lightGauge p (arcPt p w t)) := by
  set V := arcVec p w t with hV
  set F := 2 * Real.cos t * Causal.Flat.minkB (p : 𝕄) w + Real.sin t * Causal.Flat.minkQ w with hF
  have hV0 : V ≠ 0 := arcVec_ne_zero p hw t
  have hn : 0 < ‖V‖⁻¹ := inv_pos.2 (norm_pos_iff.2 hV0)
  have hc : ((arcPt p w t : HS 2) : 𝕄) = ‖V‖⁻¹ • V := coe_rayNormalize p hV0
  have hs : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hQ : Causal.Flat.minkQ V = Real.sin t * F := minkQ_arcVec_of_null hp w t
  have hQV : 0 < Causal.Flat.minkQ V := by
    have h1 : 0 < Causal.Flat.minkQ ((arcPt p w t : HS 2) : 𝕄) := hd
    rw [hc, Causal.Flat.minkQ_smul] at h1
    exact pos_of_mul_pos_right h1 (sq_nonneg _)
  have hB : Causal.Flat.minkB V (p : 𝕄) = Real.sin t * Causal.Flat.minkB (p : 𝕄) w := by
    rw [hV, arcVec, Causal.Flat.minkB_add_left, Causal.Flat.minkB_smul_left,
      Causal.Flat.minkB_smul_left, ← Causal.Flat.minkQ_eq_minkB, hp, mul_zero, zero_add,
      Causal.Flat.minkB_comm w]
  have hg : lightGauge p (arcPt p w t) =
      (Real.sqrt (Causal.Flat.minkQ V))⁻¹ * (Real.sin t * Causal.Flat.minkB (p : 𝕄) w) := by
    rw [lightGauge, dsHat_of_coe_eq hn hc, Causal.Flat.minkB_smul_left, hB]
  have hF0 : 0 < F := by rw [hQ] at hQV; exact pos_of_mul_pos_right hQV hs.le
  refine ⟨hF0, ?_, fun h => ?_⟩
  · rw [hg, mul_pow, inv_pow, Real.sq_sqrt hQV.le, hQ]
    field_simp
  · rw [hg]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 hQV)) (mul_pos hs h)

end Model

/-! ## 2. The developed directions of an extreme BTZ-like circle, inverted -/

section Lift

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- **The developing map is injective as soon as no developed direction has its opposite
developed**: otherwise its lift to `ℝ` sweeps a full turn. -/
theorem d_injective (Δ : C.DevData) (hneg : ∀ s s', Δ.d s' ≠ -Δ.d s) :
    Function.Injective Δ.d := by
  obtain ⟨θ, -⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, -⟩ := Δ.exists_lift θ
  have hdl : IsLocalHomeomorph (linkCover C.pt θ ∘ D) := by
    have : linkCover C.pt θ ∘ D = Δ.d := funext hD
    rw [this]; exact Δ.isLocalHomeomorph_d
  have hDl : IsLocalHomeomorph D :=
    IsLocalHomeomorph.of_comp hdl (isCoveringMap_linkCover C.pt θ).isLocalHomeomorph hDc
  have hinj := injective_of_isOpenMap_real hDc hDl.isOpenMap
  have hall : ∀ a, a ∈ range D → a + 2 ∈ range D → ∀ σ : Link C.pt, σ ∈ range Δ.d := by
    intro a ha ha2 σ
    obtain ⟨t₀, rfl⟩ := linkCover_surjective C.pt θ σ
    set n := ⌊(t₀ - a) / 2⌋ with hn
    have h1 := Int.floor_le ((t₀ - a) / 2)
    have h2 := Int.lt_floor_add_one ((t₀ - a) / 2)
    have ht : t₀ - 2 * n ∈ Icc a (a + 2) := ⟨by linarith, by linarith⟩
    obtain ⟨s, hs⟩ := (isPreconnected_range hDc).Icc_subset ha ha2 ht
    refine ⟨s, ?_⟩
    rw [← hD, hs]
    exact (linkCover_eq_linkCover_iff C.pt θ).2 ⟨n, by ring⟩
  intro s s' hss
  rw [← hD, ← hD] at hss
  obtain ⟨n, hn⟩ := (linkCover_eq_linkCover_iff C.pt θ).1 hss
  by_cases hn0 : n = 0
  · apply hinj
    rw [hn, hn0]; simp
  exfalso
  have key : ∃ a, a ∈ range D ∧ a + 2 ∈ range D := by
    rcases lt_or_gt_of_ne hn0 with hlt | hgt
    · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      refine ⟨D s', mem_range_self _, (isPreconnected_range hDc).Icc_subset (mem_range_self s')
        (mem_range_self s) ⟨by linarith, by linarith⟩⟩
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hgt
      refine ⟨D s, mem_range_self _, (isPreconnected_range hDc).Icc_subset (mem_range_self s)
        (mem_range_self s') ⟨by linarith, by linarith⟩⟩
  obtain ⟨a, ha, ha2⟩ := key
  obtain ⟨s'', hs''⟩ := hall a ha ha2 (-Δ.d s)
  exact hneg s s'' hs''

/-- **The developed directions at an extreme BTZ-like point** are exactly the open half-circle
`{B(p, ·) > 0}`, for every developing data. -/
theorem range_d (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    range Δ.d = {σ : Link C.pt | 0 < nullPairing C.pt σ} := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  obtain ⟨θ, hθ⟩ := exists_isOrientedTangent C.pt
  obtain ⟨D, f, hDc, hD, hf⟩ := Δ.exists_lift θ
  have key : ∀ (D' : ℝ → ℝ) (f' : GTilde) (E' : ℝ → L), C.IsLiftedDev θ E' D' f' →
      linkCover C.pt θ '' range D' = {σ : Link C.pt | 0 < nullPairing C.pt σ} := by
    intro D' f' E' h
    have hP := hC.pairType hθ h
    cases b
    · rw [hP.2.2.2, iPlus_of_bdMinus (HS.mem_piece_iff_region.2 hP.1), lightDomain_deSitter_eq hp,
        nullNonneg_sdiff]
    · rw [hP.2.2.2, iMinus_of_bdPlus (HS.mem_piece_iff_region.2 hP.1), lightDomain_deSitter_eq hp,
        nullNonneg_sdiff]
  have himg : linkCover C.pt θ '' range D = {σ : Link C.pt | 0 < nullPairing C.pt σ} := by
    rcases Δ.isLiftedDev_or hDc hD hf with h | h
    · exact key D f _ h
    · have := key (D ∘ Neg.neg) f⁻¹ _ h
      rwa [neg_surjective.range_comp] at this
  rw [← himg, ← range_comp]
  exact congrArg range (funext fun s => (hD s).symm)

/-- **The developing map at an extreme BTZ-like point is injective.** -/
theorem d_injective_of_extremeBTZ (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    Function.Injective Δ.d := by
  refine d_injective Δ fun s s' he => ?_
  have h1 : 0 < nullPairing C.pt (Δ.d s) := by
    have := range_d Δ hC ▸ mem_range_self (f := Δ.d) s; exact this
  have h2 : 0 < nullPairing C.pt (Δ.d s') := by
    have := range_d Δ hC ▸ mem_range_self (f := Δ.d) s'; exact this
  rw [he, coe_neg_sphere, map_neg] at h2
  linarith

/-- **A continuous family of directions of the half-circle lifts to `ℝ`.** -/
theorem exists_lift_of_half (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b))
    {X : Type*} [TopologicalSpace X] {δ : X → Link C.pt} (hδ : Continuous δ)
    (hδp : ∀ x, 0 < nullPairing C.pt (δ x)) :
    ∃ S : X → ℝ, Continuous S ∧ ∀ x, Δ.d (S x) = δ x := by
  have hemb := Δ.isLocalHomeomorph_d.isOpenEmbedding_of_injective (d_injective_of_extremeBTZ Δ hC)
  have hsurj : ∀ x, δ x ∈ range Δ.d := fun x => by rw [range_d Δ hC]; exact hδp x
  choose S hS using hsurj
  refine ⟨S, ?_, hS⟩
  rw [hemb.isEmbedding.isInducing.continuous_iff]
  have : Δ.d ∘ S = δ := funext hS
  rw [this]; exact hδ

end Lift

/-! ## 3. The gauge and the height -/

section Height

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem photonB_add_one (Δ : C.DevData) (s : ℝ) : Δ.photonB (s + 1) = Δ.photonB s := by
  exact_mod_cast Δ.photonB_add_int s 1

theorem photonQ_add_one (Δ : C.DevData) (s : ℝ) : Δ.photonQ (s + 1) = Δ.photonQ s := by
  exact_mod_cast Δ.photonQ_add_int s 1

/-- **Small gauge, small height**: for `B(p, w(·)) > 0`, uniformly in `s`, for the points
`[cos t p + sin t w(s)]` of `dS²`, at every height `t ∈ ]0, π[`. -/
theorem ht_lt_of_gauge (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hB : ∀ s, 0 < Δ.photonB s) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ s t, 0 < t → t < Real.pi → arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter →
      lightGauge C.pt (arcPt C.pt (Δ.vlift s) t) < η → t < δ := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic Δ.continuous_photonB (photonB_add_one Δ)
  obtain ⟨N, hN⟩ := exists_bound_of_periodic Δ.continuous_photonQ (photonQ_add_one Δ)
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_of_periodic Δ.continuous_photonB (photonB_add_one Δ) hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  set Λ := N / (2 * m) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set s₀ := min (1 / (2 * (Λ + 1))) (2 / Real.pi * δ) with hs₀
  have hs₀0 : 0 < s₀ := lt_min (by positivity) (by positivity)
  set K := 2 * M + N + 1 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min 1 (m ^ 2 * s₀ / K), lt_min one_pos (by positivity), fun s t ht0 htπ hd hlt => ?_⟩
  obtain ⟨hF, hβ, hpos⟩ := lightGauge_arcPt hp (Δ.tpMk_vlift_ne s) ht0 htπ hd
  change 0 < 2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s at hF
  change _ ^ 2 * (2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s) =
    Real.sin t * Δ.photonB s ^ 2 at hβ
  have hβ0 := hpos (hB s)
  set β := lightGauge C.pt (arcPt C.pt (Δ.vlift s) t) with hβdef
  set F := 2 * Real.cos t * Δ.photonB s + Real.sin t * Δ.photonQ s with hFdef
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hs1 := Real.sin_le_one t
  have hc1 := Real.cos_le_one t
  have hBs := hB s
  have hBM : Δ.photonB s ≤ M := (le_abs_self _).trans (hM s)
  have hQN : Δ.photonQ s ≤ N := (le_abs_self _).trans (hN s)
  have hFK : F ≤ K := by
    have h1 : Real.cos t * Δ.photonB s ≤ Δ.photonB s := by nlinarith
    have h2 : Real.sin t * Δ.photonQ s ≤ N :=
      (mul_le_mul_of_nonneg_left hQN hs.le).trans (by nlinarith)
    rw [hFdef]; nlinarith
  have hβ1 : β < 1 := hlt.trans_le (min_le_left _ _)
  have hβ2 : β * K < m ^ 2 * s₀ := (lt_div_iff₀ hK0).1 (hlt.trans_le (min_le_right _ _))
  have hsm : Real.sin t * m ^ 2 < s₀ * m ^ 2 := by
    have h1 : Real.sin t * m ^ 2 ≤ Real.sin t * Δ.photonB s ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm0.le (hm s) 2) hs.le
    have h2 : β ^ 2 * F ≤ β ^ 2 * K := mul_le_mul_of_nonneg_left hFK (sq_nonneg _)
    have h3 : β ^ 2 * K ≤ β * K := mul_le_mul_of_nonneg_right (by nlinarith) hK0.le
    linarith
  have hst : Real.sin t < s₀ := lt_of_mul_lt_mul_right hsm (by positivity)
  refine lt_of_sin_lt_real (l := Δ.photonQ s / (2 * Δ.photonB s)) ht0 htπ (Λ := Λ) ?_ ?_
    (hst.trans_le (min_le_left _ _)) (hst.trans_le (min_le_right _ _))
  · rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Δ.photonB s), hΛ]
    exact div_le_div₀ hN0 (hN s) (by positivity) (by linarith [hm s])
  · have h1 : Real.cos t + Δ.photonQ s / (2 * Δ.photonB s) * Real.sin t =
        F / (2 * Δ.photonB s) := by
      rw [hFdef]; field_simp
    rw [h1]; positivity

/-- **Small height, small gauge**: for `B(p, w(·)) > 0`, uniformly in `s`, the points of small height
are in `dS²`, with a small positive gauge. -/
theorem gauge_lt_of_ht (Δ : C.DevData) (hp : Causal.Flat.minkQ (C.pt : 𝕄) = 0)
    (hB : ∀ s, 0 < Δ.photonB s) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ s t, 0 < t → t < δ →
      arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter ∧
        0 < lightGauge C.pt (arcPt C.pt (Δ.vlift s) t) ∧
          lightGauge C.pt (arcPt C.pt (Δ.vlift s) t) < η := by
  obtain ⟨M, hM⟩ := exists_bound_of_periodic Δ.continuous_photonB (photonB_add_one Δ)
  obtain ⟨N, hN⟩ := exists_bound_of_periodic Δ.continuous_photonQ (photonQ_add_one Δ)
  obtain ⟨m, hm0, hm⟩ := exists_pos_le_of_periodic Δ.continuous_photonB (photonB_add_one Δ) hB
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hN0 : 0 ≤ N := (abs_nonneg _).trans (hN 0)
  refine ⟨min (1 / 2) (min (m / (2 * (N + 1))) (η ^ 2 / (M + 1))),
    lt_min (by norm_num) (lt_min (by positivity) (by positivity)), min_le_left _ _,
    fun s t ht0 ht => ?_⟩
  have h1 : t < 1 / 2 := ht.trans_le (min_le_left _ _)
  have h2 : t * (2 * (N + 1)) < m := (lt_div_iff₀ (by positivity)).1
    (ht.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
  have h3 : t * (M + 1) < η ^ 2 := (lt_div_iff₀ (by positivity)).1
    (ht.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
  have htπ : t < Real.pi := by linarith [Real.pi_gt_three]
  have hs := Real.sin_pos_of_pos_of_lt_pi ht0 htπ
  have hst : Real.sin t ≤ t := Real.sin_le ht0.le
  have hcos : 3 / 4 ≤ Real.cos t := by nlinarith [Real.one_sub_sq_div_two_le_cos (x := t)]
  have hBs := hB s
  have hBM : Δ.photonB s ≤ M := (le_abs_self _).trans (hM s)
  have hQN : -N ≤ Δ.photonQ s := (neg_le_neg (hN s)).trans (neg_abs_le _)
  have hFB : Δ.photonB s ≤ lightF Δ.photonB Δ.photonQ s t := by
    have e1 : 3 / 4 * Δ.photonB s ≤ Real.cos t * Δ.photonB s :=
      mul_le_mul_of_nonneg_right hcos hBs.le
    have e2 : Real.sin t * (-N) ≤ Real.sin t * Δ.photonQ s := mul_le_mul_of_nonneg_left hQN hs.le
    have e3 : Real.sin t * N ≤ t * N := mul_le_mul_of_nonneg_right hst hN0
    have e4 := hm s
    unfold lightF
    nlinarith
  have hd : arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter := by
    obtain ⟨c, hc, he⟩ := LightChart.minkQ_arcPt_eq Δ hp s ht0 htπ
    show 0 < Causal.Flat.minkQ ((arcPt C.pt (Δ.vlift s) t : HS 2) : 𝕄)
    rw [he]; exact mul_pos hc (hBs.trans_le hFB)
  obtain ⟨-, hβ, hpos⟩ := lightGauge_arcPt hp (Δ.tpMk_vlift_ne s) ht0 htπ hd
  change _ ^ 2 * lightF Δ.photonB Δ.photonQ s t = Real.sin t * Δ.photonB s ^ 2 at hβ
  refine ⟨hd, hpos hBs, ?_⟩
  set β := lightGauge C.pt (arcPt C.pt (Δ.vlift s) t)
  have e1 : β ^ 2 * Δ.photonB s ≤ (Real.sin t * Δ.photonB s) * Δ.photonB s := by
    have := mul_le_mul_of_nonneg_left hFB (sq_nonneg β)
    nlinarith
  have e2 : β ^ 2 ≤ Real.sin t * Δ.photonB s := le_of_mul_le_mul_right e1 hBs
  have e3 : Real.sin t * Δ.photonB s ≤ t * M := mul_le_mul hst hBM hBs.le ht0.le
  exact lt_of_pow_lt_pow_left₀ 2 hη.le (by nlinarith)

end Height

/-! ## 4. The gauge on `𝔢(L)` -/

section Susp

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

open Classical in
/-- **The gauge of `𝔢(L)` at a light-like `p̄`**: `β_p` read in a chart at a regular point, `0` at the
two apices. -/
def photonGauge (Δ : C.DevData) (x : BiSusp L) : ℝ :=
  if h : x ∈ Δ.suspStructure.regOpens then
    lightGauge C.pt (Δ.suspStructure.chartFor ⟨x, h⟩ x) else 0

/-- **Chart independence**: in every chart `e` of `𝔢(L)` at `x`, the gauge is `β_p (e x)`. -/
theorem photonGauge_eq_of_mem (Δ : C.DevData) {e : OpenPartialHomeomorph (BiSusp L) (HS 2)}
    (he : e ∈ Δ.suspStructure.atlas) {x : BiSusp L} (hx : x ∈ e.source) :
    photonGauge Δ x = lightGauge C.pt (e x) := by
  have hreg : x ∈ Δ.suspStructure.regOpens := by
    show x ∈ Δ.suspStructure.singᶜ
    rw [← Δ.suspStructure.support_eq]
    exact mem_support.2 ⟨e, he, hx⟩
  rw [photonGauge, dif_pos hreg]
  obtain ⟨g, hg⟩ := Δ.suspAtlas_eventually_eq_smul (Δ.suspStructure.chartFor_mem ⟨x, hreg⟩) he
    ⟨Δ.suspStructure.mem_chartFor_source ⟨x, hreg⟩, hx⟩
  rw [hg.self_of_nhds, lightGauge_smul]

/-- **The gauge at `[E s, t]`** is `β_p [cos t p + sin t w(s)]`. -/
theorem photonGauge_mk (Δ : C.DevData) (s : ℝ) {t : Icc (0 : ℝ) Real.pi} (ht0 : 0 < (t : ℝ))
    (htπ : (t : ℝ) < Real.pi) :
    photonGauge Δ (BiSusp.mk (Δ.E s) t) = lightGauge C.pt (arcPt C.pt (Δ.vlift s) t) := by
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s ht0 htπ)
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
  rw [photonGauge_eq_of_mem Δ he hx, hg, lightGauge_smul]

/-- `[E s, t]` is a de Sitter point iff `[cos t p + sin t w(s)] ∈ dS²`. -/
theorem mk_mem_regDeSitter_iff (Δ : C.DevData) (s : ℝ) {t : Icc (0 : ℝ) Real.pi}
    (ht0 : 0 < (t : ℝ)) (htπ : (t : ℝ) < Real.pi) :
    BiSusp.mk (Δ.E s) t ∈ Δ.suspStructure.regDeSitter ↔
      arcPt C.pt (Δ.vlift s) t ∈ HS.piece 2 .deSitter := by
  obtain ⟨e, he, hx⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing s ht0 htπ)
  obtain ⟨g, hg⟩ := Δ.exists_eq_smul_arcPt he ht0 htπ hx
  rw [← HS.smul_mem_piece_iff (g : Causal.Flat.lorentz 2), ← hg]
  exact ⟨fun h => (Δ.suspStructure.mem_regDeSitter_iff.1 h).2 e he hx, fun h => ⟨e, he, hx, h⟩⟩

/-- A de Sitter point of `𝔢(L)` is `[E s, t]`, `0 < t < π`. -/
theorem exists_rep (Δ : C.DevData) {x : BiSusp L} (hx : x ∈ Δ.suspStructure.regDeSitter) :
    ∃ (s : ℝ) (t : Icc (0 : ℝ) Real.pi), 0 < (t : ℝ) ∧ (t : ℝ) < Real.pi ∧
      (t : ℝ) = BiSusp.ht x ∧ x = BiSusp.mk (Δ.E s) t := by
  have h := BiSusp.notMem_poles_iff.1
    (show x ∉ BiSusp.poles L from (Δ.suspStructure.mem_regDeSitter_iff.1 hx).1)
  obtain ⟨s, t, hts, rfl⟩ := Δ.exists_eq_mk x
  exact ⟨s, t, h.1, h.2, rfl, rfl⟩

/-- **The gauge at an extreme BTZ-like apex `p̄`.** It is positive on every de Sitter point; every point
near `p̄` other than `p̄` is a de Sitter point; and the gauge and the height are small together. -/
theorem photonGauge_apex (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    (∀ x ∈ Δ.suspStructure.regDeSitter, 0 < photonGauge Δ x) ∧
      (∃ t₀ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < t₀ → x ∈ Δ.suspStructure.regDeSitter) ∧
      (∀ δ > 0, ∃ η > 0, ∀ x ∈ Δ.suspStructure.regDeSitter, photonGauge Δ x < η →
        BiSusp.ht x < δ) ∧
      ∀ η > 0, ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ → photonGauge Δ x < η := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  have hB := photonB_pos_of_extremeBTZ Δ hC
  have key : ∀ η > 0, ∃ δ > 0, ∀ x, 0 < BiSusp.ht x → BiSusp.ht x < δ →
      x ∈ Δ.suspStructure.regDeSitter ∧ photonGauge Δ x < η := by
    intro η hη
    obtain ⟨δ, hδ, hδ2, h⟩ := gauge_lt_of_ht Δ hp hB hη
    refine ⟨δ, hδ, fun x h0 h1 => ?_⟩
    obtain ⟨s, t, hts, rfl⟩ := Δ.exists_eq_mk x
    have ht0 : 0 < (t : ℝ) := h0
    have ht1 : (t : ℝ) < δ := h1
    have htπ : (t : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    obtain ⟨h2, -, h3⟩ := h s t ht0 ht1
    exact ⟨(mk_mem_regDeSitter_iff Δ s ht0 htπ).2 h2, by rwa [photonGauge_mk Δ s ht0 htπ]⟩
  refine ⟨fun x hx => ?_, ?_, fun δ hδ => ?_, fun η hη => ?_⟩
  · obtain ⟨s, t, ht0, htπ, -, rfl⟩ := exists_rep Δ hx
    rw [photonGauge_mk Δ s ht0 htπ]
    exact (lightGauge_arcPt hp (Δ.tpMk_vlift_ne s) ht0 htπ
      ((mk_mem_regDeSitter_iff Δ s ht0 htπ).1 hx)).2.2 (hB s)
  · obtain ⟨δ, hδ, h⟩ := key 1 one_pos
    exact ⟨δ, hδ, fun x h0 h1 => (h x h0 h1).1⟩
  · obtain ⟨η, hη, h⟩ := ht_lt_of_gauge Δ hp hB hδ
    refine ⟨η, hη, fun x hx hlt => ?_⟩
    obtain ⟨s, t, ht0, htπ, hts, rfl⟩ := exists_rep Δ hx
    rw [photonGauge_mk Δ s ht0 htπ] at hlt
    exact h s t ht0 htπ ((mk_mem_regDeSitter_iff Δ s ht0 htπ).1 hx) hlt
  · obtain ⟨δ, hδ, h⟩ := key η hη
    exact ⟨δ, hδ, fun x h0 h1 => (h x h0 h1).2⟩

/-- **At an extreme BTZ-like apex the gauge tends to `0` exactly when the height does**, along any family
of de Sitter points. -/
theorem tendsto_photonGauge_iff (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b))
    {α : Type*} {l : Filter α} {c : α → BiSusp L}
    (hc : ∀ᶠ a in l, c a ∈ Δ.suspStructure.regDeSitter) :
    Tendsto (fun a => photonGauge Δ (c a)) l (𝓝 0) ↔
      Tendsto (fun a => BiSusp.ht (c a)) l (𝓝 0) := by
  obtain ⟨h1, -, h3, h4⟩ := photonGauge_apex Δ hC
  have hht : ∀ᶠ a in l, 0 < BiSusp.ht (c a) := hc.mono fun a ha => by
    obtain ⟨s, t, ht0, -, hts, -⟩ := exists_rep Δ ha
    rwa [← hts]
  rw [tendsto_order, tendsto_order]
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun a ha => hht.mono fun _ h0 => ha.trans h0, fun δ hδ => ?_⟩
    obtain ⟨η, hη, hlt⟩ := h3 δ hδ
    filter_upwards [hc, h η hη] with a ha h' using hlt _ ha h'
  · rintro ⟨-, h⟩
    refine ⟨fun a ha => hc.mono fun x hx => ha.trans (h1 _ hx), fun η hη => ?_⟩
    obtain ⟨δ, hδ, hlt⟩ := h4 η hη
    filter_upwards [hht, h δ hδ] with a ha h' using hlt _ ha h'

/-- **The gauge is strictly monotone along the leaves of `𝔢(L)`**, at a light-like apex: at a point
where it is not `0`, it decreases strictly along every non-constant future arc if `p ∈ ∂ℍ²₊`, and
increases strictly if `p ∈ ∂ℍ²₋`. -/
theorem photonGauge_isoFutArc (Δ : C.DevData) {ε : ℝ} (hε : ε ^ 2 = 1) {x y : BiSusp L}
    (hx : photonGauge Δ x ≠ 0) (h : Δ.suspStructure.IsoFutArc ε x y) (hne : x ≠ y) :
    (C.pt ∈ HS.piece 2 .bdPlus → photonGauge Δ y < photonGauge Δ x) ∧
      (C.pt ∈ HS.piece 2 .bdMinus → photonGauge Δ x < photonGauge Δ y) := by
  obtain ⟨e, σ, L', ⟨he, hσ, hL, ht⟩, rfl, rfl⟩ := h.exists_isoStdArc hε
  have hL0 : 0 < L' := lt_of_le_of_ne hL fun h0 => hne (by rw [← h0])
  have hr : ∀ s ∈ Icc 0 L', photonGauge Δ (e.symm (isoCurve ε σ s)) =
      lightGauge C.pt σ + s * lightSlope C.pt ε σ := fun s hs => by
    rw [photonGauge_eq_of_mem Δ he (e.map_target (ht s hs)), e.right_inv (ht s hs),
      lightGauge_isoCurve hε hσ]
  rw [hr 0 ⟨le_rfl, hL⟩] at hx ⊢
  rw [hr L' ⟨hL, le_rfl⟩]
  rw [zero_mul, add_zero] at hx ⊢
  refine ⟨fun hp => ?_, fun hp => ?_⟩
  · have := lightSlope_neg (κ := 1) hε hp.1 ⟨by simpa using hp.2.le, by simpa using hp.1.le⟩
      one_ne_zero hσ hx
    nlinarith
  · have hp' := neg_mem_bdPlus_iff'.2 hp
    have := lightSlope_neg (κ := -1) hε hp.1 ⟨by simpa using hp.2.le, by
      rw [neg_one_smul, Causal.Flat.minkQ_neg]; exact hp.1.le⟩ (by norm_num) hσ hx
    nlinarith

end Susp

/-! ## 5. A path read along one leaf is a leaf ray -/

section Rays

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {c : ℝ → M}

/-- A continuous path `c`, injective on `[0, ∞[`, read near each `s ≥ 0`, by one chart, as
`g · isoCurve ε σ (v t)`, with one `σ ∈ dS²` and one `v` strictly increasing on `[0, ∞[`, is a future leaf
ray (`LeafSink.IsLeafRay` with `κ = −1`). -/
theorem isLeafRay_of_read (hε : ε ^ 2 = 1) (hc : Continuous c) (hi : InjOn c (Ici 0)) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) {v : ℝ → ℝ} (hv : StrictMonoOn v (Ici 0))
    (h : ∀ s, 0 ≤ s → ∃ δ > 0, ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∀ t, 0 ≤ t →
      |t - s| < δ → c t ∈ e.source ∧ e (c t) = g • isoCurve ε σ (v t)) :
    LeafSink.IsLeafRay A (-1) ε c := by
  refine ⟨hc.continuousOn, hi, fun s hs => ?_⟩
  obtain ⟨δ, hδ, e, he, g, hr⟩ := h s hs
  have h0 := hr s hs (by simpa using hδ)
  refine ⟨e, he, h0.1, by rw [h0.2]; exact (HS.smul_mem_piece_iff g).2 (isoCurve_mem_deSitter hε hσ _),
    δ, hδ, fun t ht hts =>
      ⟨(hr t ht hts).1, ?_, fun t' htt hts' => ⟨fun _ => ?_, fun h => by norm_num at h⟩⟩⟩
  · rw [(hr t ht hts).2, h0.2, ← smul_isoLeaf hε g (isoCurve_mem_deSitter hε hσ _),
      isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ _)]
    exact ⟨_, isoCurve_mem_isoLeaf ε σ _, rfl⟩
  · rw [(hr t ht hts).2, (hr t' (ht.trans htt) hts').2, dsLe_smul_iff, dsLe_isoCurve_iff hε hσ]
    exact hv.monotoneOn ht (ht.trans htt) htt

end Rays

/-! ## 6. The leaf ray of `𝔢(L)` toward an extreme BTZ-like apex -/

section Ray

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The side of the apex: `κ = 1` for `p ∈ ∂ℍ²₊` (type `.extremeBTZ true`), `κ = −1` for `p ∈ ∂ℍ²₋`
(type `.extremeBTZ false`). -/
def side (b : Bool) : ℝ := if b then 1 else -1

theorem side_ne_zero (b : Bool) : side b ≠ 0 := by cases b <;> norm_num [side]

theorem isFutureCausal_side {b : Bool} (hC : C.HasType (.extremeBTZ b)) :
    Causal.Flat.IsFutureCausal (side b • (C.pt : 𝕄)) := by
  obtain ⟨θ, -, E, D, f, -, hT⟩ := hC
  cases b
  · have h := HS.mem_piece_iff_region.2 hT.1
    have h2 := neg_mem_bdPlus_iff'.2 h
    refine ⟨by simpa [side] using h2.2.le, ?_⟩
    rw [Causal.Flat.minkQ_smul, h.1, mul_zero]
  · have h := HS.mem_piece_iff_region.2 hT.1
    refine ⟨by simpa [side] using h.2.le, ?_⟩
    rw [Causal.Flat.minkQ_smul, h.1, mul_zero]

/-- **The leaf of `σ₀ = [cos t₁ p + sin t₁ w(s₀)] ∈ dS²` toward an extreme BTZ-like `p̄`, in cone
coordinates**: continuous `S, T`, `S 0 = s₀`, `T 0 = t₁`, `0 < T < π`, with
`[cos T p + sin T w(S)] = isoCurve ε σ₀ (κ v)`, `v` strictly increasing on `[0, ∞[`; along it the gauge is
at most that of `σ₀`, injective on `[0, ∞[`, and tends to `0`. -/
theorem exists_cone_lift (Δ : C.DevData) {b : Bool} (hC : C.HasType (.extremeBTZ b)) {ε : ℝ}
    (hε : ε ^ 2 = 1) {s₀ t₁ : ℝ} (ht0 : 0 < t₁) (htπ : t₁ < Real.pi)
    (hσ : arcPt C.pt (Δ.vlift s₀) t₁ ∈ HS.piece 2 .deSitter) :
    ∃ S T v : ℝ → ℝ, Continuous S ∧ Continuous T ∧ (∀ r, 0 < T r ∧ T r < Real.pi) ∧ S 0 = s₀ ∧
      T 0 = t₁ ∧ StrictMonoOn v (Ici 0) ∧
      (∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) =
        isoCurve ε (arcPt C.pt (Δ.vlift s₀) t₁) (side b * v r)) ∧
      (∀ r, lightGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r)) ≤
        lightGauge C.pt (arcPt C.pt (Δ.vlift s₀) t₁)) ∧
      InjOn (fun r => lightGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r))) (Ici 0) ∧
      Tendsto (fun r => lightGauge C.pt (arcPt C.pt (Δ.vlift (S r)) (T r))) atTop (𝓝 0) := by
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t₁ with hσ₀
  have hβ0 : 0 < lightGauge C.pt σ₀ := (lightGauge_arcPt hp (Δ.tpMk_vlift_ne s₀) ht0 htπ hσ).2.2
    (photonB_pos_of_extremeBTZ Δ hC s₀)
  have hk := lightSlope_neg hε hp (isFutureCausal_side hC) (side_ne_zero b) hσ hβ0.ne'
  set K := -(side b * lightSlope C.pt ε σ₀) with hK
  have hK0 : 0 < K := by linarith
  set V := lightEnd C.pt (side b) ε σ₀ with hV
  have hVK : V * K = lightGauge C.pt σ₀ := div_mul_cancel₀ _ hK0.ne'
  have hV0 : 0 < V := div_pos hβ0 hK0
  set v : ℝ → ℝ := fun r => spiralParam V (max r 0) with hv
  have hvc : Continuous v := (continuous_spiralParam V).comp (continuous_id.max continuous_const)
  have hv0 : ∀ r, 0 ≤ v r := fun r => by
    rw [← spiralParam_zero V]
    exact (spiralParam_strictMono hV0).monotone (le_max_right _ _)
  set γ : ℝ → HS 2 := fun r => isoCurve ε σ₀ (side b * v r) with hγ
  have hγc : Continuous γ := (continuous_isoCurve hε hσ).comp (continuous_const.mul hvc)
  have hγd : ∀ r, γ r ∈ HS.piece 2 .deSitter := fun r => isoCurve_mem_deSitter hε hσ _
  have hg : ∀ r, lightGauge C.pt (γ r) = lightGauge C.pt σ₀ - v r * K := fun r => by
    rw [hγ]; simp only []; rw [lightGauge_isoCurve hε hσ, hK]; ring
  have hgpos : ∀ r, 0 < lightGauge C.pt (γ r) := fun r => by
    rw [hg, ← hVK]
    have : v r < V := spiralParam_lt hV0 _
    nlinarith
  have hdir := fun r => nullPairing_dirOf_pos hp (w := (γ r : 𝕄)) (by
    rw [Causal.Flat.minkB_comm]; exact (lightGauge_pos_iff (hγd r)).1 (hgpos r))
  set δ : ℝ → Link C.pt := fun r => dirOf C.pt (γ r : 𝕄) with hδ
  have hδc : Continuous δ :=
    (continuousOn_dirOf C.pt).comp_continuous (continuous_subtype_val.comp hγc)
      (fun r => (hdir r).1)
  obtain ⟨S, hSc, hS⟩ := exists_lift_of_half Δ hC hδc (fun r => (hdir r).2)
  set T : ℝ → ℝ := fun r => arcAngle C.pt (γ r : 𝕄) (Δ.vlift (S r)) with hT
  have hTc : Continuous T := by
    refine continuous_iff_continuousAt.2 fun r => ?_
    exact (continuousAt_arcAngle C.pt (hdir r).1 (Δ.tpMk_vlift_ne (S r))).comp
      (f := fun r => ((γ r : 𝕄), Δ.vlift (S r)))
      ((continuous_subtype_val.comp hγc).prodMk (Δ.continuous_vlift.comp hSc)).continuousAt
  have hdeq : ∀ r, dirOf C.pt (γ r : 𝕄) = dirOf C.pt (Δ.vlift (S r)) := fun r => by
    rw [Δ.dirOf_vlift, hS]
  have hγ0 : γ 0 = σ₀ := by
    simp only [hγ, hv, max_self, spiralParam_zero, mul_zero, isoCurve_zero]
  have hS0 : S 0 = s₀ := by
    apply d_injective_of_extremeBTZ Δ hC
    rw [hS 0]
    show dirOf C.pt (γ 0 : 𝕄) = _
    rw [hγ0, hσ₀, dirOf_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht0 htπ, Δ.dirOf_vlift]
  have harc : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) = γ r := fun r =>
    arcPt_arcAngle C.pt (hdir r).1 (Δ.tpMk_vlift_ne (S r)) (hdeq r)
  have hvm : StrictMonoOn v (Ici 0) := fun r hr r' hr' hrr => by
    simp only [hv, max_eq_left (mem_Ici.1 hr), max_eq_left (mem_Ici.1 hr')]
    exact spiralParam_strictMono hV0 hrr
  refine ⟨S, T, v, hSc, hTc, fun r => arcAngle_mem C.pt (hdir r).1 (Δ.tpMk_vlift_ne (S r)), hS0,
    ?_, hvm, harc, fun r => ?_, fun r hr r' hr' he => hvm.injOn hr hr' ?_, ?_⟩
  · show arcAngle C.pt (γ 0 : 𝕄) (Δ.vlift (S 0)) = t₁
    rw [hγ0, hS0, hσ₀]
    exact arcAngle_arcPt C.pt (Δ.tpMk_vlift_ne s₀) ht0 htπ
  · rw [harc, hg]
    nlinarith [hv0 r]
  · simp only [harc, hg] at he
    exact mul_right_cancel₀ hK0.ne' (by linarith)
  · simp only [harc, hg]
    have h1 : Tendsto v atTop (𝓝 V) := (tendsto_spiralParam V).comp
      (tendsto_atTop_mono (fun r => le_max_left r 0) tendsto_id)
    have h2 := (tendsto_const_nhds (x := lightGauge C.pt σ₀)).sub (h1.mul_const K)
    rwa [hVK, sub_self] at h2

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M}

/-- **The local statement, for the two signs at once**, before the leaf relation is read: near a point `x`
with a link of type `.extremeBTZ b`, every regular de Sitter point `q` is the origin of a path `c` in `V`,
continuous, injective on `[0, ∞[`, that converges to `x`, and read near each parameter `≥ 0`, in a chart of
`A`, along one leaf of `dS²` with its orientation (`b = true`) or against it (`b = false`). -/
theorem exists_ray (h : A.IsApexLink x C) {b : Bool} (hC : C.HasType (.extremeBTZ b)) {ε : ℝ}
    (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∃ c : ℝ → M, Continuous c ∧ InjOn c (Ici 0) ∧ c 0 = q ∧
      (∀ r, c r ∈ V) ∧ Tendsto c atTop (𝓝 x) ∧ ∃ σ ∈ HS.piece 2 .deSitter, ∃ v : ℝ → ℝ, StrictMonoOn v (Ici 0) ∧
        ∀ s, 0 ≤ s → ∃ δ > 0, ∃ e ∈ A.atlas, ∃ g : Causal.Flat.lorentz 2, ∀ t, 0 ≤ t →
          |t - s| < δ → c t ∈ e.source ∧ e (c t) = g • isoCurve ε σ (side b * v t) := by
  haveI := C.nonempty
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨b, Or.inr rfl⟩ hC).1
  obtain ⟨Δ, φ, hxφ, hφ, h0⟩ := h
  have hB := photonB_pos_of_extremeBTZ Δ hC
  have hφx : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ, hδ, hδπ, hsub⟩ := exists_ht_subset C (U := φ '' (V ∩ φ.source)) (by
    rw [← hφx]
    exact φ.image_mem_nhds hxφ (inter_mem hV (φ.open_source.mem_nhds hxφ)))
  obtain ⟨η, hη, hηδ⟩ := ht_lt_of_gauge Δ hp hB hδ
  obtain ⟨δ', hδ', hδ'2, hgl⟩ := gauge_lt_of_ht Δ hp hB hη
  have hN : φ.source ∩ φ ⁻¹' {y | BiSusp.ht y < δ'} ∈ 𝓝 x :=
    (φ.isOpen_inter_preimage (isOpen_lt BiSusp.continuous_ht continuous_const)).mem_nhds
      ⟨hxφ, by show BiSusp.ht (φ x) < δ'; rw [h0]; exact hδ'⟩
  filter_upwards [hN] with q hq hqd
  obtain ⟨hqs, hqh⟩ := hq
  change BiSusp.ht (φ q) < δ' at hqh
  have hqp : φ q ∉ BiSusp.poles L := fun hs => (A.mem_regDeSitter_iff.1 hqd).1 ((hφ.1 q hqs).1 hs)
  have hq0 := (BiSusp.notMem_poles_iff.1 hqp).1
  obtain ⟨s₀, t₁, hts, hmk⟩ := Δ.exists_eq_mk (φ q)
  rw [← hts] at hqh hq0
  have ht1π : (t₁ : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
  obtain ⟨hσ, -, hση⟩ := hgl s₀ t₁ hq0 hqh
  obtain ⟨S, T, v, hSc, hTc, hT, hS0, hT0, hv, harc, hle, hinj, hlim⟩ :=
    exists_cone_lift Δ hC hε hq0 ht1π hσ
  set σ₀ := arcPt C.pt (Δ.vlift s₀) t₁ with hσ₀
  have hd : ∀ r, arcPt C.pt (Δ.vlift (S r)) (T r) ∈ HS.piece 2 .deSitter := fun r => by
    rw [harc]; exact isoCurve_mem_deSitter hε hσ _
  -- the ray of `𝔢(L)`: its height is `< δ`, and tends to `0`
  set k : ℝ → BiSusp L := fun r => BiSusp.mk (Δ.E (S r)) ⟨T r, (hT r).1.le, (hT r).2.le⟩ with hk
  have hkc : Continuous k := BiSusp.continuous_mk'.comp
    ((Δ.periodic.isCoveringMap.continuous.comp hSc).prodMk (hTc.subtype_mk _))
  have hTδ : ∀ r, T r < δ := fun r =>
    hηδ (S r) (T r) (hT r).1 (hT r).2 (hd r) ((hle r).trans_lt hση)
  have hTlim : Tendsto T atTop (𝓝 0) := by
    rw [tendsto_order]
    refine ⟨fun a ha => Eventually.of_forall fun r => ha.trans (hT r).1, fun a ha => ?_⟩
    obtain ⟨η', hη', hlt⟩ := ht_lt_of_gauge Δ hp hB ha
    filter_upwards [hlim.eventually (gt_mem_nhds hη')] with r hr
    exact hlt (S r) (T r) (hT r).1 (hT r).2 (hd r) hr
  have hkV : ∀ r, ∃ y ∈ V ∩ φ.source, φ y = k r := fun r => hsub (hTδ r)
  have hkt : ∀ r, k r ∈ φ.target := fun r => by
    obtain ⟨y, hy, he⟩ := hkV r; rw [← he]; exact φ.map_source hy.2
  set c : ℝ → M := fun r => φ.symm (k r) with hcdef
  have hcc : Continuous c := φ.symm.continuousOn.comp_continuous hkc hkt
  have hφc : ∀ r, φ (c r) = k r := fun r => φ.right_inv (hkt r)
  have hcs : ∀ r, c r ∈ φ.source := fun r => φ.map_target (hkt r)
  refine ⟨c, hcc, fun r hr r' hr' he => hinj hr hr' ?_, ?_, fun r => ?_, ?_, σ₀, hσ, v, hv,
    fun s hs => ?_⟩
  · have h1 : photonGauge Δ (k r) = photonGauge Δ (k r') := by rw [← hφc, ← hφc, he]
    rwa [photonGauge_mk Δ (S r) (hT r).1 (hT r).2, photonGauge_mk Δ (S r') (hT r').1 (hT r').2] at h1
  · refine φ.injOn (hcs 0) hqs ?_
    rw [hφc, hmk, hk]
    simp only [hS0]
    congr 1
    exact Subtype.ext hT0
  · obtain ⟨y, hy, he⟩ := hkV r
    have : c r = y := φ.injOn (hcs r) hy.2 (by rw [hφc, he])
    rw [this]; exact hy.1
  · have h1 : Tendsto k atTop (𝓝 (φ x)) := by
      rw [BiSusp.eq_north_of_ht h0, ← BiSusp.eq_north_of_ht (x := C.apexNorth) rfl]
      exact C.tendsto_apexNorth_of_ht hTlim
    have h2 := (φ.symm.continuousAt (φ.map_source hxφ)).tendsto.comp h1
    rwa [φ.left_inv hxφ] at h2
  · have hcp : c s ∉ A.sing := fun hh =>
      Δ.mk_notMem_sing (S s) (t := ⟨T s, (hT s).1.le, (hT s).2.le⟩) (hT s).1 (hT s).2 (by
        have := (hφ.1 (c s) (hcs s)).2 hh
        rwa [hφc] at this)
    obtain ⟨e, he, hse⟩ := A.exists_chart hcp
    obtain ⟨e', he', g, ρ, hρ, hrd⟩ := Δ.exists_chart_ray hSc hTc hT s
    have hse' : φ (c s) ∈ e'.source := by
      rw [hφc]; exact (hrd s (by simpa using hρ)).1
    obtain ⟨g₀, hg₀⟩ := hφ.2 (c s) (hcs s) hcp e he hse e' he' hse'
    obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.eventually_nhds_iff.1
      ((hcc.continuousAt.eventually hg₀).and
        (hcc.continuousAt.eventually (e.open_source.mem_nhds hse)))
    refine ⟨min ρ δ₁, lt_min hρ hδ₁, e, he, g₀⁻¹ * (g : Causal.Flat.lorentz 2), fun t _ hts' => ?_⟩
    obtain ⟨h1, h2⟩ := hnear (show dist t s < δ₁ by
      rw [Real.dist_eq]; exact hts'.trans_le (min_le_right _ _))
    refine ⟨h2, ?_⟩
    have h3 := (hrd t (hts'.trans_le (min_le_left _ _))).2
    change e' (φ (c t)) = g₀ • e (c t) at h1
    rw [hφc, hk, h3, harc] at h1
    rw [mul_smul, h1, inv_smul_smul]

end Ray

/-! ## 7. The sinks -/

section Sink

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}
  {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {ε : ℝ}

theorem notMem_regDeSitter (h : A.IsApexLink x C) : x ∉ A.regDeSitter := fun hx =>
  (A.mem_regDeSitter_iff.1 hx).1 h.mem_sing

/-- **The future half-leaves near an extreme BTZ-like future point `x` end at `x`.** `M` Hausdorff, `x`
with a link of type `.extremeBTZ true`, `ε = ±1`: for every neighbourhood `V` of `x`, every regular de
Sitter point `q` near `x` has a future `ε`-half-leaf contained in `V`, which converges to `x`. -/
theorem futureEnd_near [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType (.extremeBTZ true))
    (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      FutureEnd A ε q x ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V := by
  filter_upwards [exists_ray h hC hε hV] with q hq hqd
  obtain ⟨c, hc, hi, rfl, hcV, hlim, σ, hσ, v, hv, hrd⟩ := hq hqd
  have hray := isLeafRay_of_read hε hc hi hσ hv fun s hs => by simpa [side] using hrd s hs
  refine ⟨hray.futureEnd hε hlim (notMem_regDeSitter h), fun w hw => ?_⟩
  obtain ⟨r, -, rfl⟩ := hray.mem_image_of_rel hε hlim (notMem_regDeSitter h) le_rfl hw
  exact hcV r

/-- **The past half-leaves near an extreme BTZ-like past point `x` end at `x`**: the same for a link of
type `.extremeBTZ false` and the past half-leaves. -/
theorem pastEnd_near [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType (.extremeBTZ false))
    (hε : ε ^ 2 = 1) {V : Set M} (hV : V ∈ 𝓝 x) :
    ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      PastEnd A ε q x ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  filter_upwards [exists_ray h hC hε hV] with q hq hqd
  obtain ⟨c, hc, hi, rfl, hcV, hlim, σ, hσ, v, hv, hrd⟩ := hq hqd
  have hray : LeafSink.IsLeafRay (antipodal A) (-1) (-ε) c := by
    refine isLeafRay_of_read hε' hc hi (neg_mem_deSitter_iff'.2 hσ) hv fun s hs => ?_
    obtain ⟨δ, hδ, e, he, g, hr⟩ := hrd s hs
    refine ⟨δ, hδ, _, mem_image_of_mem _ he, g, fun t ht hts => ⟨by simpa using (hr t ht hts).1, ?_⟩⟩
    show -(e (c t)) = _
    rw [(hr t ht hts).2, ← hs_smul_neg, neg_isoCurve hε hσ]
    simp [side]
  have hx : x ∉ (antipodal A).regDeSitter := by
    rw [regDeSitter_antipodal]; exact notMem_regDeSitter h
  refine ⟨by rw [LeafSink.pastEnd_eq hε]; exact hray.futureEnd hε' hlim hx, fun w hw => ?_⟩
  obtain ⟨r, -, rfl⟩ := hray.mem_image_of_rel hε' hlim hx le_rfl
    (by rw [isoFutLeafRel_antipodal hε]; exact hw)
  exact hcV r

/-- **An extreme BTZ-like future point is a sink of the future half-leaves**, in the form common to the
kinds of ends (N64 § 1): for every neighbourhood `V` of `x`, every regular de Sitter point near `x` has a
future `ε`-half-leaf contained in `V`, which converges to a point `z ∈ V` outside the regular de Sitter
points. Every such `z` is `x`: the second clause. -/
theorem futureSink [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType (.extremeBTZ true))
    (hε : ε ^ 2 = 1) :
    (∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ FutureEnd A ε q z ∧ {w | A.IsoFutLeafRel ε q w} ⊆ V) ∧
      ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∀ z, FutureEnd A ε q z → z = x := by
  refine ⟨fun V hV => ?_, ?_⟩
  · filter_upwards [futureEnd_near h hC hε hV] with q hq hqd
    exact ⟨x, mem_of_mem_nhds hV, notMem_regDeSitter h, hq hqd⟩
  · filter_upwards [futureEnd_near h hC hε univ_mem] with q hq hqd z hz
    exact (hq hqd).1.unique hz

/-- **An extreme BTZ-like past point is a sink of the past half-leaves**: the same for a link of type
`.extremeBTZ false` and the past half-leaves. -/
theorem pastSink [T2Space M] (h : A.IsApexLink x C) (hC : C.HasType (.extremeBTZ false))
    (hε : ε ^ 2 = 1) :
    (∀ V ∈ 𝓝 x, ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter →
      ∃ z ∈ V, z ∉ A.regDeSitter ∧ PastEnd A ε q z ∧ {w | A.IsoFutLeafRel ε w q} ⊆ V) ∧
      ∀ᶠ q in 𝓝 x, q ∈ A.regDeSitter → ∀ z, PastEnd A ε q z → z = x := by
  refine ⟨fun V hV => ?_, ?_⟩
  · filter_upwards [pastEnd_near h hC hε hV] with q hq hqd
    exact ⟨x, mem_of_mem_nhds hV, notMem_regDeSitter h, hq hqd⟩
  · filter_upwards [pastEnd_near h hC hε univ_mem] with q hq hqd z hz
    exact (hq hqd).1.unique hz

/-- **A future half-leaf that accumulates at an extreme BTZ-like future point `x` converges to `x`.** `M`
Hausdorff, `ε = ±1`, `p` any point with `x` in the closure of its future `ε`-half-leaf. -/
theorem futureEnd_of_mem_closure_extremeBTZ [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType (.extremeBTZ true)) (hε : ε ^ 2 = 1) {p : M}
    (hp : x ∈ closure {w | A.IsoFutLeafRel ε p w}) : FutureEnd A ε p x :=
  LeafSink.futureEnd_of_sink hε (futureSink h hC hε).1 hp

/-- **A past half-leaf does not accumulate at an extreme BTZ-like future point `x`.** `M` Hausdorff,
`ε = ±1`: for every `p`, `x` is not in the closure of the past `ε`-half-leaf of `p`. -/
theorem notMem_closure_past_extremeBTZ [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType (.extremeBTZ true)) (hε : ε ^ 2 = 1) (p : M) :
    x ∉ closure {w | A.IsoFutLeafRel ε w p} :=
  LeafSink.notMem_closure_past_of_sink hε (futureSink h hC hε).1

/-- **A past half-leaf that accumulates at an extreme BTZ-like past point `x` converges to `x`.** `M` Hausdorff,
`ε = ±1`, `p` any point with `x` in the closure of its past `ε`-half-leaf. -/
theorem pastEnd_of_mem_closure_extremeBTZ [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType (.extremeBTZ false)) (hε : ε ^ 2 = 1) {p : M}
    (hp : x ∈ closure {w | A.IsoFutLeafRel ε w p}) : PastEnd A ε p x :=
  LeafSink.pastEnd_of_sink hε (pastSink h hC hε).1 hp

/-- **A future half-leaf does not accumulate at an extreme BTZ-like past point `x`.** `M` Hausdorff,
`ε = ±1`: for every `p`, `x` is not in the closure of the future `ε`-half-leaf of `p`. -/
theorem notMem_closure_future_extremeBTZ [T2Space M] (h : A.IsApexLink x C)
    (hC : C.HasType (.extremeBTZ false)) (hε : ε ^ 2 = 1) (p : M) :
    x ∉ closure {w | A.IsoFutLeafRel ε p w} :=
  LeafSink.notMem_closure_future_of_sink hε (pastSink h hC hε).1

end Sink

/-! ## 8. Instances -/

section Instances

/-- The regular de Sitter points accumulate at an extreme BTZ-like point `x` that is isolated in `A.sing`:
the statements at such an `x` are not void. -/
theorem mem_closure_regDeSitter {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {M : Type*}
    [TopologicalSpace M] {A : SingularHSStructure M} {x : M} (h : A.IsApexLink x C) {b : Bool}
    (hC : C.HasType (.extremeBTZ b)) (hsing : ∃ U ∈ 𝓝 x, U ∩ A.sing ⊆ {x}) :
    x ∈ closure A.regDeSitter := by
  obtain ⟨hx, -, hg, -⟩ := extremeBTZ_germ h hC
  obtain ⟨U, hU, hUs⟩ := hsing
  refine mem_closure_iff_nhds.2 fun V hV => ?_
  obtain ⟨y, ⟨hyV, hyU⟩, hy⟩ := mem_closure_iff_nhds.1 hg.mem_closure _ (inter_mem hV hU)
  refine ⟨y, hyV, hy.resolve_right fun hs => ?_⟩
  have : y = x := hUs ⟨hyU, A.singPiece_subset_sing _ hs⟩
  exact notMem_dsPart_of_photon hx (this ▸ hy)

/-- The common part of the two instances: for each sign, the suspension of an extreme circle, its apex
`p̄`, and the de Sitter points near it. -/
theorem exists_extreme (b : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ b) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      @BiSusp.north L C.nonempty ∈ closure Δ.suspStructure.regDeSitter := by
  obtain ⟨p, -, hall⟩ := exists_cuspExtreme_hsSphere b
  obtain ⟨L, _, C, Δ, -, hC, hA, -, -, -, -, hs⟩ := hall _ (Or.inr rfl)
  haveI := C.nonempty
  haveI := hA.1.t2Space
  refine ⟨L, inferInstance, C, Δ, hC, hA, inferInstance, Δ.isApexLink_north,
    mem_closure_regDeSitter Δ.isApexLink_north hC ⟨{BiSusp.south L}ᶜ,
      isOpen_compl_singleton.mem_nhds ?_, ?_⟩⟩
  · intro h
    have h' := congrArg BiSusp.ht (mem_singleton_iff.1 h)
    exact Real.pi_pos.ne h'
  · rintro y ⟨hy, hy'⟩
    rw [hs] at hy'
    exact hy'.resolve_right hy

/-- **Instance of `futureEnd_near` and `futureSink`**: the suspension of an extreme BTZ-like future circle, a singular
HS-surface, at its apex `p̄`, for `ε = 1` and `ε = −1`. Every hypothesis holds, and in every neighbourhood
`V` of `p̄` there is a regular de Sitter point whose future `ε`-half-leaf is contained in `V` and
converges to `p̄`. -/
theorem futureSink_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ true) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      ∀ ε ∈ ({1, -1} : Set ℝ), ∀ V ∈ 𝓝 (@BiSusp.north L C.nonempty),
        ∃ q ∈ Δ.suspStructure.regDeSitter ∩ V,
          FutureEnd Δ.suspStructure ε q (@BiSusp.north L C.nonempty) ∧
            {w | Δ.suspStructure.IsoFutLeafRel ε q w} ⊆ V := by
  obtain ⟨L, _, C, Δ, hC, hA, hT, hN, hcl⟩ := exists_extreme true
  refine ⟨L, inferInstance, C, Δ, hC, hA, hT, hN, fun ε hε V hV => ?_⟩
  have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨q, ⟨hq, hqV⟩, hqd⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (futureEnd_near hN hC hε' hV) hV)
  exact ⟨q, ⟨hqd, hqV⟩, hq hqd⟩

/-- **Instance of `pastEnd_near` and `pastSink`**: the same for an extreme BTZ-like past circle and the past half-leaves. -/
theorem pastSink_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.HasType (.extremeBTZ false) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
      T2Space (BiSusp L) ∧ Δ.suspStructure.IsApexLink (@BiSusp.north L C.nonempty) C ∧
      ∀ ε ∈ ({1, -1} : Set ℝ), ∀ V ∈ 𝓝 (@BiSusp.north L C.nonempty),
        ∃ q ∈ Δ.suspStructure.regDeSitter ∩ V,
          PastEnd Δ.suspStructure ε q (@BiSusp.north L C.nonempty) ∧
            {w | Δ.suspStructure.IsoFutLeafRel ε w q} ⊆ V := by
  obtain ⟨L, _, C, Δ, hC, hA, hT, hN, hcl⟩ := exists_extreme false
  refine ⟨L, inferInstance, C, Δ, hC, hA, hT, hN, fun ε hε V hV => ?_⟩
  have hε' : ε ^ 2 = 1 := by rcases hε with rfl | rfl <;> norm_num
  obtain ⟨q, ⟨hq, hqV⟩, hqd⟩ := mem_closure_iff_nhds.1 hcl _
    (inter_mem (pastEnd_near hN hC hε' hV) hV)
  exact ⟨q, ⟨hqd, hqV⟩, hq hqd⟩

end Instances

end LeafSinkExtreme

end GX
