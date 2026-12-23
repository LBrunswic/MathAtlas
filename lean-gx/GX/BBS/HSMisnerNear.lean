import GX.BBS.HSTachyonCycle
import GX.BBS.CTCVertex
import GX.BBS.HSThierryAssembly

/-!
# Every neighbourhood of a Misner point contains a closed time-like curve; the singular points of a causal de Sitter region

Research target `T-bbs-misner-near` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 5), a step towards `bbscor:Lclosed` and
`bbscor:de_sitter_region_homeomorphic` (`papers/bbs/legacy/labeled/colI_v1.tex`). **No label is marked** (SCOPE (a)). 0 `sorry`, standard axioms only.

> Points in Misner singularities have no future, and no past. Besides, any neighborhood of such a point
> contains closed time-like curves (CTC in short). Indeed, in that case, $\mathfrak{e}(L)$ is obtained by glueing the
> two space-like sides of a bigon entirely contained in the de Sitter region $\dS^2$ by some isometry $g$, and for every point $x$
> in the past side of this bigon, the image $gx$ lies in the future of $x$: any time-like curve joining $x$ to $gx$ induces a CTC in $\mathfrak{e}(L)$.
> (l.1059–1062)
>
> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC. (l.1116)
>
> In other words, a singular HS-surface is causal if the following singularity types are excluded:
> space-like or light-like singularities of degree $\geq 4$, Misner singularities. (l.1120–1125)
>
> Since we assume that $\Sigma$ is causal, space-like singularities
> have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations.
> (l.2027–2028)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

## Main declarations

`A` is a singular HS-structure on `M`, `𝒮 = A.sing`, `S₂ = sTwo A` the points with a link (at `p̄`) based at a point of `dS²`, of degree `2`. A closed time-like
curve is `IsClosedTimelikeCurve` (`GX.BBS.CTCVertex`), a closed causal curve `IsClosedCausalCurve` (`GX.BBS.HSCausal`).

* **The curve** `nCurve Δ η κ`, in the suspension of a circle `C` over `p ∈ dS²` with a developing data `Δ` whose `u(s)` are all space-like: `s ↦ [E(κ s), t]`, `t = nHt Δ η (κ s)` the height at which the segment of `E(κ s)` meets the direction
  `p + η û(κ s)`, `û = Δ.uHat`. `dsLt_nPt`: for every `η > 0`, two of its directions are chronologically related in `dS²` as soon as their numbers `Δ.aC` are ordered; `nHt_add_one`: `t` is periodic, as the holonomy fixes `p`; `exists_nHt_lt`: `t < δ` for some `η > 0`, uniformly in `s`;
  `exists_isClosedTimelikeCurve`: for one `κ = ±1` and every `η > 0` it is a closed time-like curve.
* **Misner points.** `exists_ctc_near`: `M` any topological space, `x` a point with a link of type `.misner`, `U` a neighbourhood of `x`: some closed time-like curve of `A` is contained in `U`. `exists_ccc_near`: the same with a closed causal curve.
  `hasCCC_of_isApexLink`: so `A.HasCCC`. `exists_ctc_near_north`: at `p̄` in the suspension of a Misner circle.
* **Transport** `isClosedTimelikeCurve_comp`: an HS-isomorphism of open sets carries the closed time-like curves contained in its source to closed time-like curves.
* **The types over `dS²`** `linkType_deSitter`: a circle based at a point of `dS²` is of type `.btzPast`, `.btzFuture`, `.misner`, `.spacelike c k` or `.trivialHolonomy k`, `k ≥ 2` even.
  `sing_dsPart`: a singular point of `dS²(Σ)` is BTZ-like, or in `S₂`, or has a link of type `.misner`, or has degree `≥ 4`.
* **The singular points of a de Sitter region.** `sing_of_region`: `A` a singular HS-surface, `T ∈ A.dsRegions` contains no closed causal curve, no point of `T ∩ 𝒮` has degree `≥ 4`. Then every point of `T ∩ 𝒮` is BTZ-like or in `S₂`.
  `sing_of_region_loc`: the same for a singular HS-structure on a locally connected `M`. `sing_of_isCausal`: if `A.IsCausal`, every `x ∈ 𝒮` in `dS²(Σ)` is BTZ-like or in `S₂`.
  `linkType_of_isCausal`: if `A.IsCausal`, no link of a point is of type `.misner`, or of degree `≥ 4`.
* **For the consumers.** The conclusion of `sing_of_region` is, word for word, the hypothesis on `T ∩ 𝒮` of `GX.LeafEndsGeneral.leaf_ends`, `GX.ExtLeafProduct.extRegionOver`, `GX.TachyonCycle.leaf_ends_of_positive` and `extRegionOver_of_positive`;
  that of `sing_of_isCausal` the one of `GX.TachyonCycle.hyps_of_positive`. `leaf_ends_of_region` is `GX.LeafEndsGeneral.leaf_ends` with « no point of `T ∩ 𝒮` has degree `≥ 4` » in place of it.
  For a compact causal singular HS-surface and `ε = ±1`: `leaf_ends_of_isCausal`, `limitSets_of_isCausal` (`T` a de Sitter region, every point of `T ∩ S₂` positive of record with a link of non-trivial holonomy, the point of `T` regular or in `S₂`);
  `hyps_of_isCausal` (every point of `S₂` positive of record with a link of non-trivial holonomy); `hypotheses_of_isCausal` (`T` as before, `Z` a component of the non-isolated photons with a point of sign `b` in `closure T`).
  `limitSets_of_isCausal` gives the limit sets with the boundary component of l.2050–2052 (`LimitCase`).
* **Instances.** `misner_instance`: at every `p ∈ dS²`, the suspension of a Misner circle; its two apices are the singular points, both have a link of type `.misner`, and « no closed causal curve » cannot be dropped. `degree_needed`: neither can the hypothesis on the degrees.
  `kite_instance`: the double of the kite, with a past and a future BTZ-like point and a tachyon. `susp_instance`: beside circles of photons.

## Proof

Let `p ∈ dS²`, `Q(p) > 0`, and `û(s) ∈ p^⊥` the unit vector of the developed direction, which runs on one branch of the hyperbola `Q = 1` of `p^⊥` when the circle is Misner. Then `Q(p + η û(s)) = Q(p) + η²`, so on the hyperboloid `Q = 1` the difference of two points of the curve is
`η (Q(p) + η²)^{-1/2} (û(s₂) − û(s₁))`: a positive multiple of the difference for the points of `p^⊥` used by `GX.GammaLinkCircle.DevData.hasCTC_of_misner`, whose sign `κ` serves for every `η`. The coordinate of `p + η û(s)` along the lift `w(s)` is `η Q(p) / √Q(u(s))`, positive, and the other one
is `1 − η B(p, w(s)) / √Q(u(s))`; so the height is the argument of a complex number which tends to `1` when `η → 0`, uniformly on `[0, 1]`, hence on `ℝ` by periodicity. At `−p̄` the link is the antipodal circle, of type `.misner` too. A de Sitter region is open when `M` is locally connected, so it contains such a curve if it contains a
Misner point.

## Hypothesis checklist

| roadmap (T-bbs-misner-near) / BBS | here |
|---|---|
| `A` a singular HS-structure on `M`, `x` a point with a link of type `.misner` (l.1059) | ✓ `exists_ctc_near`; nothing is asked of `M`; both apices of `𝔢(L)`: `misner_instance` |
| every neighbourhood of `x` contains the image of a closed causal curve (l.1059–1060) | ✓ `exists_ccc_near`; ⚠ strengthened: a closed time-like curve |
| so `A.HasCCC` | ✓ `hasCCC_of_isApexLink` |
| `T ∈ A.dsRegions` with no closed causal curve contained in `T` | ✓ carried; not droppable: `misner_instance` |
| no point of `T` of degree `≥ 4` | ✓ carried, for the points of `T ∩ 𝒮`; not droppable: `degree_needed` |
| `A` a singular HS-surface | ✓ carried; ⚠ weakened in `sing_of_region_loc` to `M` locally connected; not used in `sing_of_isCausal` |
| every `x ∈ T ∩ 𝒮` BTZ-like or in `S₂` | ✓ `sing_of_region` |
| for `A.IsCausal`, every `x ∈ 𝒮 ∩ dS²(Σ)` | ✓ `sing_of_isCausal` |
| the parity of `k`, trivial holonomy included | ✓ `linkType_deSitter` |
| the instances: Misner at both apices, the double of the kite | ✓ `misner_instance`, `kite_instance` |
| not in the roadmap | added: the corollaries for a causal surface, `linkType_of_isCausal`, `degree_needed`, `susp_instance` |

## SCOPE (disclosed)

* **(a) Not `bbscor:Lclosed`.** `limitSets_of_isCausal` is its statement with the following readings and hypotheses. Every point of `T ∩ S₂` has a link of non-trivial holonomy (DEC-323 (b)) and is positive in the convention of record; which convention l.906–915 mean is OQ-179, not decided here. For points of `T ∩ S₂` of any sign and holonomy, `leaf_ends_of_region` gives the ends under one more hypothesis, that `T` contains no closed extended `ε`-leaf.
  A leaf is given by the two extended half-leaves of each of its points, for the relation `GX.LeafExtended.ExtRel` (DEC-323 (c)), not by a parametrisation by `ℝ`; the limit set is `GX.LeafEndsRegular.limitSet`, taken in `Σ` along the order of the half-leaf, where l.2042–2043 use sequences and points of `T`. That a component of the
  non-isolated photons is a circle rests on `CompactOneManifoldInput` (DEC-295), a hypothesis inside `LimitCase`, proved in `GX.CompactOneManifold.compactOneManifoldInput`.
* **(b) Not `bbscor:de_sitter_region_homeomorphic`.** Nothing is proved here on the shape of `T`; what is given is the hypothesis on `T ∩ 𝒮` of the theorems on it.
* **(c) Trivial holonomy.** `S₂` contains the regular points declared singular, of type `.trivialHolonomy 2`, and « degree `≥ 4` » the points of type `.trivialHolonomy k`, `k ≥ 4`; the list l.855–922 does not have these types.
* **(d) Closed curves.** A closed causal or time-like curve lies in the regular de Sitter part (OQ-139 (a), as taken by DEC-231). It is not asked to be simple, and nothing is said of its length.
* **(e) « In other words » (l.1120–1125).** `linkType_of_isCausal` is one direction, for every singular HS-structure: causal implies that these types are excluded. The converse fails for singular HS-surfaces (`GX.exists_isSingularHSSurface_sing_empty_hasCCC`; DEC-231 (e)), HS-spheres included (`GX.TorusPillow.not_forall_sphere_isCausal_of_not_isExcluded`).
* **(f) The space-times.** The same fact in `e(Σ)` at the points of a Misner line is `GX.SingularChartStructure.IsSingLinePointVia.exists_closedCurve_of_misner`; it is not used here. « No future, and no past » is `GX.BBS.HSFutPast`, not here.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSTachyonCycle`, `GX.BBS.CTCVertex` and `GX.BBS.HSThierryAssembly`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.CycleReturn GX.TachyonCycle

namespace GX

namespace MisnerNear

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2
/-- The Lorentzian product. -/
local notation "B" => Causal.Flat.minkB
/-- The quadratic form. -/
local notation "Q" => Causal.Flat.minkQ

/-! ## 1. The curve near the apex -/

section Curve

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- `1 / √Q(u(s))`: `û(s) = kN s • u(s)`. -/
def kN (s : ℝ) : ℝ := (Real.sqrt (Q (Δ.uVec s)))⁻¹

/-- `p + η û(s)`. -/
def nVec (η s : ℝ) : 𝕄 := (C.pt : 𝕄) + η • Δ.uHat s

/-- The direction `[p + η û(s)]`, a point of `HS²` near `p` for small `η`. -/
def nPt (η s : ℝ) : HS 2 := rayNormalize C.pt (nVec Δ η s)

/-- The complex number whose argument is the angle of `[p + η û(s)]` on the segment of the lift `w(s)`. -/
def nCx (η s : ℝ) : ℂ :=
  ((1 - η * (kN Δ s * B (C.pt : 𝕄) (Δ.vlift s)) : ℝ) : ℂ) +
    ((η * (kN Δ s * Q (C.pt : 𝕄)) : ℝ) : ℂ) * Complex.I

/-- **The height of `[p + η û(s)]`** in `𝔢(L)`. -/
def nHt (η s : ℝ) : ℝ := Complex.arg (nCx Δ η s)

/-- **The curve near the apex** `p̄` of `𝔢(L)`: `s ↦ [E(κ s), nHt η (κ s)]`, which develops onto the directions `p + η û(κ s)`; `κ = ±1` chooses the time orientation. -/
def nCurve (η κ s : ℝ) : BiSusp L :=
  BiSusp.mk (Δ.E (κ * s)) (projIcc 0 Real.pi Real.pi_pos.le (nHt Δ η (κ * s)))

theorem kN_add_one (s : ℝ) : kN Δ (s + 1) = kN Δ s := by
  rw [kN, kN, GammaLinkCircle.DevData.uVec_add_one,
    Causal.Flat.lorentz.minkQ_apply (Δ.hol : Causal.Flat.lorentz 2).2]

/-- **The height is periodic**: the holonomy fixes `p`. -/
theorem nHt_add_one (η s : ℝ) : nHt Δ η (s + 1) = nHt Δ η s := by
  rw [nHt, nHt, nCx, nCx, kN_add_one, Δ.vlift_add_one, minkB_gammaP]

theorem nVec_eq (η s : ℝ) : nVec Δ η s =
    (1 - η * (kN Δ s * B (C.pt : 𝕄) (Δ.vlift s))) • (C.pt : 𝕄) +
      (η * (kN Δ s * Q (C.pt : 𝕄))) • Δ.vlift s := by
  have h : Δ.uHat s = kN Δ s • (Q (C.pt : 𝕄) • Δ.vlift s - B (C.pt : 𝕄) (Δ.vlift s) • (C.pt : 𝕄)) := rfl
  rw [nVec, h]
  module

variable (hp : C.pt ∈ HS.piece 2 .deSitter) (hQu : ∀ s, 0 < Q (Δ.uVec s))
include hQu

theorem kN_pos (s : ℝ) : 0 < kN Δ s := inv_pos.2 (Real.sqrt_pos.2 (hQu s))

theorem continuous_kN : Continuous (kN Δ) :=
  (Real.continuous_sqrt.comp (Causal.Flat.continuous_minkQ.comp Δ.continuous_uVec)).inv₀
    fun s => (Real.sqrt_pos.2 (hQu s)).ne'

theorem continuous_nCx : Continuous fun q : ℝ × ℝ => nCx Δ q.1 q.2 := by
  have h1 := (continuous_kN Δ hQu).comp (continuous_snd (X := ℝ) (Y := ℝ))
  have h2 : Continuous fun q : ℝ × ℝ => B (C.pt : 𝕄) (Δ.vlift q.2) :=
    (show Continuous fun w : 𝕄 => B (C.pt : 𝕄) w by unfold Causal.Flat.minkB; fun_prop).comp
      (Δ.continuous_vlift.comp continuous_snd)
  exact (Complex.continuous_ofReal.comp (continuous_const.sub (continuous_fst.mul (h1.mul h2)))).add
    ((Complex.continuous_ofReal.comp (continuous_fst.mul (h1.mul continuous_const))).mul continuous_const)

/-- **The height tends to `0` uniformly** when `η → 0`. -/
theorem exists_nHt_lt {δ : ℝ} (hδ : 0 < δ) : ∃ η > 0, ∀ s, nHt Δ η s < δ := by
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᶠ z : ℝ × ℝ in 𝓝 (0, s), nHt Δ z.1 z.2 < δ := fun s _ => by
    have e : nCx Δ 0 s = 1 := by simp [nCx]
    have h1 : ContinuousAt (fun z : ℝ × ℝ => nHt Δ z.1 z.2) (0, s) :=
      ContinuousAt.comp (f := fun z : ℝ × ℝ => nCx Δ z.1 z.2) (g := Complex.arg)
        (Complex.continuousAt_arg (by show nCx Δ 0 s ∈ _; rw [e]; exact Complex.one_mem_slitPlane))
        (continuous_nCx Δ hQu).continuousAt
    refine h1.eventually (gt_mem_nhds ?_)
    show Complex.arg (nCx Δ 0 s) < δ
    rw [e, Complex.arg_one]; exact hδ
  have h := IsCompact.eventually_forall_of_forall_eventually (P := fun η s => nHt Δ η s < δ) isCompact_Icc h0
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r / 2, by linarith, fun s => ?_⟩
  have hper : Function.Periodic (nHt Δ (r / 2)) 1 := nHt_add_one Δ _
  have := hper.sub_int_mul_eq ⌊s⌋ (x := s)
  rw [← this, mul_one]
  refine hb (by rw [Real.dist_eq, sub_zero, abs_of_pos] <;> linarith) _ ⟨?_, ?_⟩
  · linarith [Int.floor_le s]
  · linarith [Int.lt_floor_add_one s]

include hp

/-- `[p + η û(s)]` is on the segment of `w(s)`, at the height `nHt η s ∈ ]0, π[`. -/
theorem nHt_spec {η : ℝ} (hη : 0 < η) (s : ℝ) :
    (0 < nHt Δ η s ∧ nHt Δ η s < Real.pi) ∧ arcPt C.pt (Δ.vlift s) (nHt Δ η s) = nPt Δ η s := by
  have h := LeafEndsGeneral.arcPt_arg (Δ.tpMk_vlift_ne s)
    (a := 1 - η * (kN Δ s * B (C.pt : 𝕄) (Δ.vlift s))) (mul_pos hη (mul_pos (kN_pos Δ hQu s) hp))
  rw [← nVec_eq] at h
  exact h

theorem continuous_nHt {η : ℝ} (hη : 0 < η) : Continuous (nHt Δ η) := by
  refine continuous_iff_continuousAt.2 fun s => ?_
  have h1 : ContinuousAt (nCx Δ η) s :=
    ((continuous_nCx Δ hQu).comp (continuous_const.prodMk continuous_id)).continuousAt
  refine (Complex.continuousAt_arg (Or.inr ?_)).comp h1
  have : (nCx Δ η s).im = η * (kN Δ s * Q (C.pt : 𝕄)) := by simp [nCx]
  rw [this]
  exact (mul_pos hη (mul_pos (kN_pos Δ hQu s) hp)).ne'

theorem minkQ_nVec (η s : ℝ) : Q (nVec Δ η s) = Q (C.pt : 𝕄) + η ^ 2 := by
  have h : B (C.pt : 𝕄) (Δ.uHat s) = 0 := by
    rw [GammaLinkCircle.DevData.uHat, Causal.Flat.minkB_smul_right, GammaLinkCircle.DevData.uVec, minkB_perpLin, mul_zero]
  rw [nVec, Causal.Flat.minkQ_add, Causal.Flat.minkQ_smul, Causal.Flat.minkB_smul_right, h,
    GammaLinkCircle.DevData.minkQ_uHat hp hQu]
  ring

theorem nVec_ne (η s : ℝ) : nVec Δ η s ≠ 0 := fun h => by
  have := minkQ_nVec Δ hp hQu η s
  rw [h] at this
  have h0 : Q (0 : 𝕄) = 0 := by simp [Causal.Flat.minkQ]
  have hp' : 0 < Q (C.pt : 𝕄) := hp
  nlinarith [sq_nonneg η]

theorem nPt_mem (η s : ℝ) : nPt Δ η s ∈ HS.piece 2 .deSitter := by
  show 0 < Q (nPt Δ η s : 𝕄)
  rw [nPt, coe_rayNormalize _ (nVec_ne Δ hp hQu η s), Causal.Flat.minkQ_smul, minkQ_nVec Δ hp hQu]
  have hp' : 0 < Q (C.pt : 𝕄) := hp
  exact mul_pos (pow_pos (inv_pos.2 (norm_pos_iff.2 (nVec_ne Δ hp hQu η s))) 2) (by positivity)

/-- On the hyperboloid the point is `(Q(p) + η²)^{-1/2} (p + η û(s))`. -/
theorem dsHat_nPt (η s : ℝ) : dsHat (nPt Δ η s) = (Real.sqrt (Q (C.pt : 𝕄) + η ^ 2))⁻¹ • nVec Δ η s := by
  rw [dsHat_of_coe_eq (σ := nPt Δ η s) (inv_pos.2 (norm_pos_iff.2 (nVec_ne Δ hp hQu η s)))
    (coe_rayNormalize _ (nVec_ne Δ hp hQu η s)), minkQ_nVec Δ hp hQu]

/-- **The curve is time-like**: the difference of two of its points on the hyperboloid is a positive multiple of `û(s₂) − û(s₁)`. -/
theorem dsLt_nPt {η : ℝ} (hη : 0 < η) {s₁ s₂ : ℝ} (h : Δ.aC s₁ < Δ.aC s₂) :
    DSLt (nPt Δ η s₁) (nPt Δ η s₂) := by
  refine ⟨nPt_mem Δ hp hQu η s₁, nPt_mem Δ hp hQu η s₂, ?_⟩
  have h1 := (GammaLinkCircle.DevData.dsLt_yPt hp hQu h).2.2
  rw [GammaLinkCircle.DevData.dsHat_yPt hp hQu, GammaLinkCircle.DevData.dsHat_yPt hp hQu] at h1
  have e : dsHat (nPt Δ η s₂) - dsHat (nPt Δ η s₁) =
      ((Real.sqrt (Q (C.pt : 𝕄) + η ^ 2))⁻¹ * η) • (Δ.uHat s₂ - Δ.uHat s₁) := by
    rw [dsHat_nPt Δ hp hQu, dsHat_nPt Δ hp hQu, nVec, nVec]; module
  rw [e]
  have hp' : 0 < Q (C.pt : 𝕄) := hp
  exact isFutureTimelike_smul (mul_pos (inv_pos.2 (Real.sqrt_pos.2 (by positivity))) hη) h1

theorem ht_nCurve {η : ℝ} (hη : 0 < η) (κ s : ℝ) :
    ((projIcc 0 Real.pi Real.pi_pos.le (nHt Δ η (κ * s)) : Icc (0 : ℝ) Real.pi) : ℝ) = nHt Δ η (κ * s) :=
  coe_projIcc_of_mem ⟨(nHt_spec Δ hp hQu hη _).1.1.le, (nHt_spec Δ hp hQu hη _).1.2.le⟩

theorem continuous_nCurve {η : ℝ} (hη : 0 < η) (κ : ℝ) : Continuous (nCurve Δ η κ) :=
  BiSusp.continuous_mk'.comp ((Δ.periodic.isCoveringMap.continuous.comp (continuous_const_mul κ)).prodMk
    (continuous_projIcc.comp ((continuous_nHt Δ hp hQu hη).comp (continuous_const_mul κ))))

/-- **For one `κ = ±1` and every `η > 0` the curve is a closed time-like curve of `𝔢(L)`.** -/
theorem exists_isClosedTimelikeCurve : ∃ κ : ℝ, (κ = 1 ∨ κ = -1) ∧ ∀ η > 0, Δ.suspStructure.IsClosedTimelikeCurve (nCurve Δ η κ) := by
  obtain ⟨κ, hκ, hmono⟩ := exists_sign_strictMonoOn (GammaLinkCircle.DevData.continuous_aC hp hQu)
    (GammaLinkCircle.DevData.aC_locally_injOn hp hQu)
  refine ⟨κ, hκ, fun η hη => ?_⟩
  have hloc : ∀ s, ∃ e ∈ Δ.suspStructure.atlas, ∃ ε > 0, ∀ s₁ ∈ Ioo (s - ε) (s + ε), nCurve Δ η κ s₁ ∈ e.source ∧
      e (nCurve Δ η κ s₁) ∈ HS.piece 2 .deSitter ∧
        ∀ s₂ ∈ Ioo (s - ε) (s + ε), s₁ < s₂ → DSLt (e (nCurve Δ η κ s₁)) (e (nCurve Δ η κ s₂)) := by
    intro s
    have hh := (nHt_spec Δ hp hQu hη (κ * s)).1
    rw [← ht_nCurve Δ hp hQu hη] at hh
    obtain ⟨e, he, hxe⟩ := Δ.suspStructure.exists_chart (Δ.mk_notMem_sing (κ * s) hh.1 hh.2)
    obtain ⟨g, hg⟩ := GammaLinkCircle.DevData.eventually_chart_lift' (Δ := Δ) he (ŝ := fun s => κ * s)
      (continuous_const_mul κ) (τ := fun s => projIcc 0 Real.pi Real.pi_pos.le (nHt Δ η (κ * s)))
      (x₀ := s) hh.1 hh.2 hxe
    have hsrc := (continuous_nCurve Δ hp hQu hη κ).continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hxe)
    obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 (hg.and hsrc)
    obtain ⟨ε₁, hε₁, hm⟩ := hmono s
    have hrd : ∀ s' ∈ Ioo (s - min ε₀ ε₁) (s + min ε₀ ε₁), s' ∈ Ioo (s - ε₁) (s + ε₁) ∧
        nCurve Δ η κ s' ∈ e.source ∧ e (nCurve Δ η κ s') = (g : Causal.Flat.lorentz 2) • nPt Δ η (κ * s') := by
      intro s' hs'
      have hb : s' ∈ Metric.ball s ε₀ := by
        rw [Real.ball_eq_Ioo]
        exact ⟨by linarith [hs'.1, min_le_left ε₀ ε₁], by linarith [hs'.2, min_le_left ε₀ ε₁]⟩
      obtain ⟨h1, h2⟩ := hball hb
      refine ⟨⟨by linarith [hs'.1, min_le_right ε₀ ε₁], by linarith [hs'.2, min_le_right ε₀ ε₁]⟩, h2, ?_⟩
      rw [← (nHt_spec Δ hp hQu hη (κ * s')).2, ← ht_nCurve Δ hp hQu hη]
      exact h1
    refine ⟨e, he, min ε₀ ε₁, lt_min hε₀ hε₁, fun s₁ h₁ => ⟨(hrd s₁ h₁).2.1, ?_, fun s₂ h₂ h12 => ?_⟩⟩
    · rw [(hrd s₁ h₁).2.2, HS.smul_mem_piece_iff]; exact nPt_mem Δ hp hQu _ _
    · rw [(hrd s₁ h₁).2.2, (hrd s₂ h₂).2.2, dsLt_smul_iff]
      exact dsLt_nPt Δ hp hQu hη (hm (hrd s₁ h₁).1 (hrd s₂ h₂).1 h12)
  refine ⟨⟨continuous_nCurve Δ hp hQu hη κ, hloc⟩, fun s => ?_, ?_⟩
  · have hht : nHt Δ η (κ * s + κ) = nHt Δ η (κ * s) := by
      rcases hκ with rfl | rfl
      · exact nHt_add_one Δ η _
      · rw [← nHt_add_one Δ η (-1 * s + -1)]; ring_nf
    rw [nCurve, nCurve, mul_add, mul_one, GammaLinkCircle.DevData.E_add_sign hκ, hht]
  · obtain ⟨e, -, ε, hε, h⟩ := hloc 0
    refine ⟨0, ε / 2, fun heq => ?_⟩
    have := ((h 0 ⟨by linarith, by linarith⟩).2.2 (ε / 2) ⟨by linarith, by linarith⟩ (by linarith)).2.2.1
    rw [heq, sub_self] at this
    exact lt_irrefl _ this

end Curve

/-! ## 2. Every neighbourhood of a Misner point contains a closed time-like curve -/

section Near

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- A Misner circle is based at a point of `dS²`. -/
theorem mem_deSitter_of_misner (h : C.HasType .misner) : C.pt ∈ HS.piece 2 .deSitter := by
  obtain ⟨θ, -, E', D', f, -, hr, -⟩ := h
  exact HS.mem_piece_iff_region.2 hr

/-- **In the suspension of a Misner circle, every neighbourhood of the apex `p̄` contains a closed time-like curve.** -/
theorem exists_ctc_near_north (Δ : C.DevData) (h : C.HasType .misner) {U : Set (BiSusp L)}
    (hU : U ∈ 𝓝 (@BiSusp.north L C.nonempty)) :
    ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedTimelikeCurve γ ∧ range γ ⊆ U := by
  haveI := C.nonempty
  haveI : CompactSpace L := by obtain ⟨e⟩ := C.isCircle; exact e.symm.compactSpace
  have hp := mem_deSitter_of_misner h
  have hQu := Δ.minkQ_uVec_pos_of_misner h
  obtain ⟨δ, hδ, -, hδU⟩ := BiSusp.exists_ht_lt_subset isOpen_interior (mem_interior_iff_mem_nhds.2 hU)
  obtain ⟨κ, -, hκ⟩ := exists_isClosedTimelikeCurve Δ hp hQu
  obtain ⟨η, hη, hlt⟩ := exists_nHt_lt Δ hQu hδ
  refine ⟨_, hκ η hη, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact interior_subset (hδU _ _ (by rw [ht_nCurve Δ hp hQu hη]; exact hlt _))

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **An HS-isomorphism of open sets carries a closed time-like curve contained in its source to a closed time-like curve.** -/
theorem isClosedTimelikeCurve_comp {A : SingularHSStructure M} {A' : SingularHSStructure N}
    {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso A' φ) {γ : ℝ → M} (hγ : A.IsClosedTimelikeCurve γ)
    (hs : ∀ s, γ s ∈ φ.source) : A'.IsClosedTimelikeCurve (φ ∘ γ) := by
  obtain ⟨⟨hc, hw⟩, hper, s₁, s₂, hne⟩ := hγ
  have hc' : Continuous (φ ∘ γ) := φ.continuousOn.comp_continuous hc hs
  refine ⟨⟨hc', fun s => ?_⟩, fun s => by simp only [Function.comp_apply, hper s], s₁, s₂,
    fun h => hne (φ.injOn (hs _) (hs _) h)⟩
  obtain ⟨e, he, ε, hε, h⟩ := hw s
  have h0 := (h s ⟨by linarith, by linarith⟩).1
  have hsA : γ s ∉ A.sing := by
    rw [← mem_compl_iff, ← A.support_eq]; exact mem_support.2 ⟨e, he, h0⟩
  obtain ⟨e', he', hx'⟩ := A'.exists_chart (x := φ (γ s)) (by rwa [hφ.1 _ (hs s)])
  obtain ⟨g, hg⟩ := hφ.2 _ (hs s) hsA e he h0 e' he' hx'
  have hev := (hc.continuousAt.eventually hg).and (hc'.continuousAt.preimage_mem_nhds (e'.open_source.mem_nhds hx'))
  obtain ⟨ε₀, hε₀, hball⟩ := Metric.mem_nhds_iff.1 hev
  have hrd : ∀ a ∈ Ioo (s - min ε ε₀) (s + min ε ε₀), a ∈ Ioo (s - ε) (s + ε) ∧
      e' (φ (γ a)) = g • e (γ a) ∧ φ (γ a) ∈ e'.source := fun a ha => by
    have hb : a ∈ Metric.ball s ε₀ := by
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith [ha.1, min_le_right ε ε₀], by linarith [ha.2, min_le_right ε ε₀]⟩
    exact ⟨⟨by linarith [ha.1, min_le_left ε ε₀], by linarith [ha.2, min_le_left ε ε₀]⟩, hball hb⟩
  refine ⟨e', he', min ε ε₀, lt_min hε hε₀, fun a ha => ⟨(hrd a ha).2.2, ?_, fun b hb hab => ?_⟩⟩
  · rw [Function.comp_apply, (hrd a ha).2.1, HS.smul_mem_piece_iff]; exact (h a (hrd a ha).1).2.1
  · rw [Function.comp_apply, Function.comp_apply, (hrd a ha).2.1, (hrd b hb).2.1, dsLt_smul_iff]
    exact (h a (hrd a ha).1).2.2 b (hrd b hb).1 hab

/-- **A Misner point has closed time-like curves in every neighbourhood** (l.1059–1060, for the point of `Σ`): `A` any singular
HS-structure on a topological space `M`, `x` a point with a link of type `.misner`, `U` a neighbourhood of `x`. -/
theorem exists_ctc_near {A : SingularHSStructure M} {x : M} (hx : A.IsApexLink x C) (h : C.HasType .misner)
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ γ : ℝ → M, A.IsClosedTimelikeCurve γ ∧ range γ ⊆ U := by
  haveI := C.nonempty
  obtain ⟨Δ, φ, hxs, hφ, h0⟩ := hx
  have hn : φ x = BiSusp.north L := BiSusp.eq_north_of_ht h0
  have hV : φ.target ∩ φ.symm ⁻¹' interior U ∈ 𝓝 (BiSusp.north L) := by
    refine (φ.isOpen_inter_preimage_symm isOpen_interior).mem_nhds ⟨hn ▸ φ.map_source hxs, ?_⟩
    rw [mem_preimage, ← hn, φ.left_inv hxs]
    exact mem_interior_iff_mem_nhds.2 hU
  obtain ⟨γ, hγ, hr⟩ := exists_ctc_near_north Δ h hV
  refine ⟨φ.symm ∘ γ, isClosedTimelikeCurve_comp hφ.symm hγ fun s => (hr ⟨s, rfl⟩).1, ?_⟩
  rintro _ ⟨s, rfl⟩
  exact interior_subset (hr ⟨s, rfl⟩).2

/-- **The same with a closed causal curve.** -/
theorem exists_ccc_near {A : SingularHSStructure M} {x : M} (hx : A.IsApexLink x C) (h : C.HasType .misner)
    {U : Set M} (hU : U ∈ 𝓝 x) : ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ U :=
  (exists_ctc_near hx h hU).imp fun _ h => ⟨h.1.isClosedCausalCurve, h.2⟩

/-- **A singular HS-structure with a Misner point has a closed causal curve.** -/
theorem hasCCC_of_isApexLink {A : SingularHSStructure M} {x : M} (hx : A.IsApexLink x C) (h : C.HasType .misner) :
    A.HasCCC := (exists_ccc_near hx h univ_mem).imp fun _ h => h.1

end Near

/-! ## 3. The types over `dS²` -/

section Types

/-- **The types over `dS²`**: the type of a circle based at a point of `dS²` is `.btzPast`, `.btzFuture`, `.misner`, `.spacelike c k` or
`.trivialHolonomy k`, with `k ≥ 2` even. -/
theorem linkType_deSitter {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hp : C.pt ∈ HS.piece 2 .deSitter) :
    C.linkType = .btzPast ∨ C.linkType = .btzFuture ∨ C.linkType = .misner ∨
      ∃ k : ℤ, Even k ∧ 2 ≤ k ∧ ((∃ c, C.linkType = .spacelike c k) ∨ C.linkType = .trivialHolonomy k) := by
  have hr := HS.region_eq_of_mem hp
  have hT := C.hasType_linkType
  generalize C.linkType = t at hT ⊢
  rcases t with ⟨b, a⟩ | _ | _ | _ | b | b | ⟨c, k⟩ | ⟨b, s, k⟩ | k
  · obtain ⟨θ, -, E, D, f, -, h1⟩ := hT
    have h2 : HS.region C.pt = hypPiece b := h1.1
    rw [hr] at h2
    cases b <;> exact absurd h2 (by decide)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · obtain ⟨θ, -, E, D, f, -, h1⟩ := hT
    cases b <;> exact absurd (hr.symm.trans h1.1) (by decide)
  · obtain ⟨θ, -, E, D, f, -, h1⟩ := hT
    cases b <;> exact absurd (hr.symm.trans h1.1) (by decide)
  · have := GammaLinkCircle.HasType.degree_even (c := c) (Or.inl hT)
    exact Or.inr (Or.inr (Or.inr ⟨k, this.1, this.2, Or.inl ⟨c, rfl⟩⟩))
  · obtain ⟨θ, -, E, D, f, -, h1⟩ := hT
    cases b <;> cases s <;> exact absurd (hr.symm.trans h1.1) (by decide)
  · have := hT.trivialHolonomy_two_le
    exact Or.inr (Or.inr (Or.inr ⟨k, this.1, this.2, Or.inr rfl⟩))

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {T : Set M}

/-- **The singular points of `dS²(Σ)`**: BTZ-like, in `S₂`, Misner, or of degree `≥ 4`. -/
theorem sing_dsPart (hx : x ∈ A.sing) (hd : x ∈ A.dsPart) : A.IsBTZLikeAt x ∨ x ∈ sTwo A ∨
    (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.HasType .misner) ∨
      A.HasHighDegreeAt x := by
  rcases hd with hd | ⟨L, _, C, hC, hp⟩
  · exact absurd hx (A.mem_regDeSitter_iff.1 hd).1
  · rcases linkType_deSitter hp with h | h | h | ⟨k, ⟨m, rfl⟩, hk, h⟩
    · exact Or.inl ⟨L, inferInstance, C, hC, Or.inl (GammaLinkCircle.hasType_iff.2 h)⟩
    · exact Or.inl ⟨L, inferInstance, C, hC, Or.inr (GammaLinkCircle.hasType_iff.2 h)⟩
    · exact Or.inr (Or.inr (Or.inl ⟨L, inferInstance, C, hC, GammaLinkCircle.hasType_iff.2 h⟩))
    · have hdeg : C.linkType.degree = m + m := by
        rcases h with ⟨c, h⟩ | h <;> rw [h] <;> rfl
      rcases (show m + m = 2 ∨ 4 ≤ m + m by omega) with h2 | h4
      · exact Or.inr (Or.inl ⟨L, inferInstance, C, hC, hp, hdeg.trans h2⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨L, inferInstance, C, hC, (LinkType.isHighDegree_iff _).2 (hdeg ▸ h4)⟩))

/-- **The singular points of a de Sitter region without closed causal curve**, for a singular HS-structure on a locally connected `M`:
if no point of `T ∩ 𝒮` has degree `≥ 4` and `T` contains no closed causal curve, every point of `T ∩ 𝒮` is BTZ-like or in `S₂`. -/
theorem sing_of_region_loc [LocallyConnectedSpace M] (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hd : ∀ x ∈ T ∩ A.sing, ¬ A.HasHighDegreeAt x) :
    ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun x hx => by
  rcases sing_dsPart hx.2 (PhotonSides.dsRegions_subset hT hx.1) with h | h | ⟨L, _, C, hC, h⟩ | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (exists_ccc_near hC h ((isOpen_of_mem_dsRegions hT).mem_nhds hx.1)) hc
  · exact absurd h (hd x hx)

/-- **The same on a singular HS-surface**: the conclusion is the hypothesis on `T ∩ 𝒮` of `GX.LeafEndsGeneral.leaf_ends` and
`GX.ExtLeafProduct.extRegionOver`. -/
theorem sing_of_region (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hd : ∀ x ∈ T ∩ A.sing, ¬ A.HasHighDegreeAt x) :
    ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A := by
  haveI := hA.1.locallyConnectedSpace
  exact sing_of_region_loc hT hc hd

/-- **A causal singular HS-structure has none of the types excluded at l.1122–1125**: no link at `p̄` of a point is of type `.misner`, nor of degree `≥ 4`. -/
theorem linkType_of_isCausal (h : A.IsCausal) {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hx : A.IsApexLink x C) :
    C.linkType ≠ .misner ∧ ¬ C.linkType.IsHighDegree :=
  ⟨fun hm => h.2 (hasCCC_of_isApexLink hx (GammaLinkCircle.hasType_iff.2 hm)),
    fun hd => h.1 x hx.mem_sing ⟨L, inferInstance, C, hx, hd⟩⟩

/-- **In a causal singular HS-structure every singular point of `dS²(Σ)` is BTZ-like or in `S₂`**: the hypothesis on `𝒮` of
`GX.TachyonCycle.hyps_of_positive`. -/
theorem sing_of_isCausal (h : A.IsCausal) : ∀ x ∈ A.sing, x ∈ A.dsPart → A.IsBTZLikeAt x ∨ x ∈ sTwo A := fun x hx hd => by
  rcases sing_dsPart hx hd with h' | h' | ⟨L, _, C, hC, h'⟩ | h'
  · exact Or.inl h'
  · exact Or.inr h'
  · exact absurd (hasCCC_of_isApexLink hC h') h.2
  · exact absurd h' (h.1 x hx)

end Types

/-! ## 4. The consumers without the hypothesis on the singular points -/

section Consumers

universe u

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p : M} {T Z : Set M}

/-- **`GX.LeafEndsGeneral.leaf_ends` with the degrees in place of its hypothesis on `T ∩ 𝒮`.** `Σ` a compact singular HS-surface, `ε = ±1`, `T` a de
Sitter region that contains no closed causal curve and no closed extended `ε`-leaf through a point of `S₂`, no point of `T ∩ 𝒮` of degree `≥ 4`,
`p ∈ T` regular or in `S₂`. -/
theorem leaf_ends_of_region [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hx : ¬ HasClosedExtLeafIn A ε T)
    (hd : ∀ x ∈ T ∩ A.sing, ¬ A.HasHighDegreeAt x) (hpT : p ∈ T) (hp : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ z, LeafEndsNoTachyon.IsEnd A T true z ∧ LeafEndsGeneral.ExtFutureEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtFutureEnd A ε p z' → z' = z) ∧
      ∃ z, LeafEndsNoTachyon.IsEnd A T false z ∧ LeafEndsGeneral.ExtPastEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtPastEnd A ε p z' → z' = z :=
  LeafEndsGeneral.leaf_ends hA hε hT hc hx (sing_of_region hA hT hc hd) hpT hp

/-- **The ends of the leaves of a causal surface, for tachyons positive of record**: `Σ` a compact causal singular HS-surface, `ε = ±1`, `T` a de
Sitter region, every point of `T ∩ S₂` positive of record with a link of non-trivial holonomy, `p ∈ T` regular or in `S₂`. -/
theorem leaf_ends_of_isCausal [CompactSpace M] (hA : IsSingularHSSurface M A) (h : A.IsCausal) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) (hpT : p ∈ T)
    (hpr : p ∈ A.regDeSitter ∪ sTwo A) :
    (∃ z, LeafEndsNoTachyon.IsEnd A T true z ∧ LeafEndsGeneral.ExtFutureEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtFutureEnd A ε p z' → z' = z) ∧
      ∃ z, LeafEndsNoTachyon.IsEnd A T false z ∧ LeafEndsGeneral.ExtPastEnd A ε p z ∧
        ∀ z', LeafEndsGeneral.ExtPastEnd A ε p z' → z' = z :=
  leaf_ends_of_positive hA hε hT (fun ⟨γ, hγ, _⟩ => h.2 ⟨γ, hγ⟩)
    (fun x hx => sing_of_isCausal h x hx.2 (PhotonSides.dsRegions_subset hT hx.1)) hp hpT hpr

/-- **The two cases for the limit set `S` of a half-leaf of sign `b`** (`true`: future), after l.2048–2052: either `S = {z}` with `z ∈ T` of type
`.btzFuture`, resp. `.btzPast`; or `S = {z}` with `z ∈ frontier T` a photon of `∂ℍ²₊(Σ)`, resp. `∂ℍ²₋(Σ)`, so `S` has no point in `T`, and the component `K` of the photons
through `z` is contained in `frontier T`, its photons are of the sign of `z`, and either `K = {z}` and `z` has a link of type `.extremeBTZ b`, or `K` is a component of the non-isolated photons, a circle
by the cited `CompactOneManifoldInput`. -/
def LimitCase {M : Type u} [TopologicalSpace M] (A : SingularHSStructure M) (T : Set M) (b : Bool) (S : Set M) : Prop :=
  ∃ z, S = {z} ∧ ((z ∈ T ∧ ExtLeafProduct.IsBTZOfSign A b z) ∨
    (S ∩ T = ∅ ∧ z ∈ frontier T ∩ PhotonSides.bdPart A b ∧
      connectedComponentIn A.photonPart z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
      ((connectedComponentIn A.photonPart z = {z} ∧
          ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink z C ∧ C.HasType (.extremeBTZ b)) ∨
        connectedComponentIn A.photonPart z ∈ nonisolatedComponents A.photonPart ∧
          (CompactOneManifoldInput.{u} → Nonempty (connectedComponentIn A.photonPart z ≃ₜ Circle)))))

/-- **The limit sets of the leaves of a causal surface, for tachyons positive of record.** `Σ` a compact causal singular HS-surface, `ε = ±1`, `T` a de Sitter
region, every point of `T ∩ S₂` positive of record with a link of non-trivial holonomy, `p ∈ T` regular or in `S₂`: the limit set of the future extended `ε`-half-leaf of `p` is as in `LimitCase` for `b = true`,
and that of the past one for `b = false`. -/
theorem limitSets_of_isCausal {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p : M} {T : Set M}
    [CompactSpace M] (hA : IsSingularHSSurface M A) (h : A.IsCausal) (hε : ε ^ 2 = 1)
    (hT : T ∈ A.dsRegions) (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) (hpT : p ∈ T)
    (hpr : p ∈ A.regDeSitter ∪ sTwo A) :
    LimitCase A T true (LeafEndsRegular.limitSet (ExtRel A ε) p) ∧
      LimitCase A T false (LeafEndsRegular.limitSet (fun x y => ExtRel A ε y x) p) := by
  have hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T := fun ⟨γ, hγ, _⟩ => h.2 ⟨γ, hγ⟩
  have key : ∀ {b : Bool} {S : Set M}, (∃ z, LeafEndsNoTachyon.IsEnd A T b z ∧ S = {z}) → LimitCase A T b S := by
    rintro b S ⟨z, h1 | ⟨h1, h2⟩, rfl⟩
    · exact ⟨z, rfl, Or.inl h1⟩
    · obtain ⟨-, h3, h4⟩ := LeafEndsNoTachyon.boundary_component hA (fun x hx _ => h.1 x hx) hT h1 h2
      refine ⟨z, rfl, Or.inr ⟨?_, ⟨h1, h2⟩, h3, h4⟩⟩
      rw [singleton_inter_eq_empty]
      exact fun hz => h1.2 (by rwa [(hA.isOpen_of_mem_dsRegions hT).interior_eq])
  obtain ⟨h1, h2⟩ := LeafEndsGeneral.limitSets hA hε hT hc (noClosedExtLeafIn_surface hA hε hT hc hp)
    (fun x hx => sing_of_isCausal h x hx.2 (PhotonSides.dsRegions_subset hT hx.1)) hpT hpr
  exact ⟨key h1, key h2⟩

/-- **`GX.LeafEndsGeneral.Hyps` for a causal surface**: `Σ` a compact causal singular HS-surface, every point of `S₂` positive of record with a link of
non-trivial holonomy. -/
theorem hyps_of_isCausal [CompactSpace M] (hA : IsSingularHSSurface M A) (h : A.IsCausal)
    (hp : ∀ x ∈ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) : LeafEndsGeneral.Hyps A :=
  hyps_of_positive hA h.2 (sing_of_isCausal h) hp

/-- **`GX.ExtLeafProduct.Hypotheses` for a causal surface**: `Σ` a compact causal singular HS-surface, `T` a de Sitter region, every point of `T ∩ S₂`
positive of record with a link of non-trivial holonomy, `Z` a component of the non-isolated photons with a point of sign `b` in `closure T`. With
`GX.ExtLeafProduct.Hypotheses.over`: `ExtRegionOver A T Z b ε`, for `ε = ±1`. -/
theorem hypotheses_of_isCausal [CompactSpace M] (hA : IsSingularHSSurface M A) (h : A.IsCausal) (hT : T ∈ A.dsRegions)
    (hp : ∀ x ∈ T ∩ sTwo A, A.IsPositiveGlueAt x ∧ HasHolonomyAt A x) (hZ : Z ∈ nonisolatedComponents A.photonPart)
    {b : Bool} (hz : (Z ∩ closure T ∩ PhotonSides.bdPart A b).Nonempty) : ExtLeafProduct.Hypotheses A T Z b :=
  hypotheses_of_positive hA (fun x hx _ => h.1 x hx) hT (fun ⟨γ, hγ, _⟩ => h.2 ⟨γ, hγ⟩)
    (fun x hx => sing_of_isCausal h x hx.2 (PhotonSides.dsRegions_subset hT hx.1)) hp hZ hz

end Consumers

/-! ## 5. Instances -/

section Instances

/-- **Misner points exist**: at every `p ∈ dS²`, a circle of type `.misner`; for every developing data its suspension is a compact singular
HS-surface whose singular points are the two apices, both with a link of type `.misner`, and every neighbourhood of either contains a closed time-like curve. No singular point has degree `≥ 4`, and none is BTZ-like
or in `S₂`: so « no closed causal curve » cannot be dropped from `sing_of_region`, nor « `¬ A.HasCCC` » from `sing_of_isCausal`. -/
theorem misner_instance {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧ C.HasType .misner ∧
      Nonempty C.DevData ∧ ∀ Δ : C.DevData, CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧
        Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
        ∀ x ∈ Δ.suspStructure.sing,
          (∃ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'), Δ.suspStructure.IsApexLink x C' ∧
            C'.HasType .misner) ∧
          (∀ U ∈ 𝓝 x, ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedTimelikeCurve γ ∧ range γ ⊆ U) ∧
          x ∈ Δ.suspStructure.dsPart ∧ ¬ Δ.suspStructure.HasHighDegreeAt x ∧
          ¬ Δ.suspStructure.IsBTZLikeAt x ∧ x ∉ sTwo Δ.suspStructure := by
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 p hp).1
  refine ⟨L, inferInstance, C, hpt, hC, C.nonempty_devData, fun Δ => ?_⟩
  obtain ⟨h1, -, h3, h4⟩ := LeafEndsNoTachyon.susp_basic Δ
  haveI := C.nonempty
  haveI := h3.1.t2Space
  refine ⟨h1, h3, h4, fun x hx => ?_⟩
  obtain ⟨L', _, C', hC', hm⟩ : ∃ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
      Δ.suspStructure.IsApexLink x C' ∧ C'.HasType .misner := by
    rw [h4] at hx
    rcases hx with rfl | rfl
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, hC⟩
    · exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, hC.antipode⟩
  have hm' := GammaLinkCircle.hasType_iff.1 hm
  refine ⟨⟨L', inferInstance, C', hC', hm⟩, fun U hU => exists_ctc_near hC' hm hU,
    Or.inr ⟨L', inferInstance, C', hC', mem_deSitter_of_misner hm⟩, fun h => ?_, ?_, ?_⟩
  · have := h.forall hC'
    rw [hm'] at this; exact this
  · rintro ⟨L₁, _, C₁, h₁, h | h⟩ <;>
    · have := hC'.linkType_eq h₁
      rw [hm', GammaLinkCircle.hasType_iff.1 h] at this
      cases this
  · rintro ⟨L₁, _, C₁, h₁, -, hd⟩
    rw [hC'.linkType_eq h₁, hm'] at hd
    exact absurd hd (by decide)

/-- **The double of the kite satisfies every hypothesis of `sing_of_region`, `sing_of_isCausal`, `leaf_ends_of_region`, `leaf_ends_of_isCausal` and `hyps_of_isCausal`
at once**: a compact causal singular HS-surface with one de Sitter region, the whole surface, no point of degree `≥ 4`, a future and a past BTZ-like point and a point with a link of type
`.spacelike false 2`, every point of `S₂` positive of record with a link of non-trivial holonomy, and no closed extended leaf. -/
theorem kite_instance :
    CompactSpace dsKite.DSDouble ∧ IsSingularHSSurface dsKite.DSDouble dsKiteDouble ∧ dsKiteDouble.IsCausal ∧
      dsKiteDouble.dsRegions = {univ} ∧ (¬ ∃ γ : ℝ → dsKite.DSDouble, dsKiteDouble.IsClosedCausalCurve γ ∧ range γ ⊆ univ) ∧
      (∀ x ∈ univ ∩ dsKiteDouble.sing, ¬ dsKiteDouble.HasHighDegreeAt x) ∧
      (∃ x, dsKiteDouble.IsFutureBTZLikeAt x) ∧ (∃ x, dsKiteDouble.IsPastBTZLikeAt x) ∧
      (∃ x ∈ sTwo dsKiteDouble, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
        dsKiteDouble.IsApexLink x C ∧ C.HasType (.spacelike false 2)) ∧
      (∀ x ∈ sTwo dsKiteDouble, dsKiteDouble.IsPositiveGlueAt x ∧ HasHolonomyAt dsKiteDouble x) ∧
      (∀ ε : ℝ, ε ^ 2 = 1 → ¬ HasClosedExtLeafIn dsKiteDouble ε univ) ∧
      ∀ x ∈ univ ∩ dsKiteDouble.sing, dsKiteDouble.IsBTZLikeAt x ∨ x ∈ sTwo dsKiteDouble := by
  obtain ⟨hA, -, hc, -, -, -, -, -, -, -, -, -, hds, hF, hP, ⟨L, _, C, hC, ht, -⟩, -⟩ := dsKiteDouble_thierryWhiteBlack
  obtain ⟨h1, -, -, -, -, -, h7, h8⟩ := dsDouble_instance dsKite
  have hT : univ ∈ dsKiteDouble.dsRegions := by rw [hds]; exact mem_singleton _
  have hcc : ¬ ∃ γ : ℝ → dsKite.DSDouble, dsKiteDouble.IsClosedCausalCurve γ ∧ range γ ⊆ univ :=
    fun ⟨γ, hγ, _⟩ => hc.2 ⟨γ, hγ⟩
  have hd : ∀ x ∈ univ ∩ dsKiteDouble.sing, ¬ dsKiteDouble.HasHighDegreeAt x := fun x hx => hc.1 x hx.2
  exact ⟨h1, hA, hc, hds, hcc, hd, ⟨_, hF⟩, ⟨_, hP⟩,
    ⟨_, ⟨L, inferInstance, C, hC, degree_two_types.2 (Or.inr (Or.inl ht))⟩, L, inferInstance, C, hC, ht⟩,
    h7, h8, sing_of_region hA hT hcc hd⟩

/-- **Beside circles of photons**: the suspension of a circle of type `.spacelike false 2` is a compact causal singular HS-surface; one de Sitter region `T`
contains both apices, every point of `T ∩ S₂` is positive of record with a link of non-trivial holonomy, and for each sign `b` some `Z` satisfies the
other hypotheses of `hypotheses_of_isCausal`. -/
theorem susp_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.spacelike false 2) ∧
      CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ Δ.suspStructure.IsCausal ∧
      ∃ T ∈ Δ.suspStructure.dsRegions, {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ⊆ T ∩ sTwo Δ.suspStructure ∧
        (∀ x ∈ T ∩ sTwo Δ.suspStructure, Δ.suspStructure.IsPositiveGlueAt x ∧ HasHolonomyAt Δ.suspStructure x) ∧
        ∀ b, ∃ Z ∈ nonisolatedComponents Δ.suspStructure.photonPart,
          (Z ∩ closure T ∩ PhotonSides.bdPart Δ.suspStructure b).Nonempty := by
  obtain ⟨L, _, C, Δ, hC, T, h1, h2, h3⟩ := TachyonCycle.susp_instance
  obtain ⟨Z₀, h⟩ := h3 true
  have ht := GammaLinkCircle.hasType_iff.1 hC
  refine ⟨L, inferInstance, C, Δ, hC, h.compact, h.surface,
    GammaLinkCircle.isCausalLine_iff.2 ⟨by rw [ht]; decide, by rw [ht]; exact (by decide : ¬ (4 : ℤ) ≤ 2)⟩ Δ, T, h.region, h1, h2, fun b => ?_⟩
  obtain ⟨Z, h⟩ := h3 b
  exact ⟨Z, h.component, h.meets⟩

/-- **The hypothesis on the degrees cannot be dropped**, from `sing_of_region` nor from `sing_of_isCausal`: the suspension of a circle of type `.spacelike c 4`, for either `c`, is a compact singular HS-surface without closed causal curve, and
both apices are singular points of `dS²(Σ)`, neither BTZ-like nor in `S₂`. -/
theorem degree_needed (c : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData), C.HasType (.spacelike c 4) ∧
      CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ ¬ Δ.suspStructure.HasCCC ∧
      ∀ x ∈ ({@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} : Set (BiSusp L)), x ∈ Δ.suspStructure.sing ∧
        x ∈ Δ.suspStructure.dsPart ∧ ¬ Δ.suspStructure.IsBTZLikeAt x ∧ x ∉ sTwo Δ.suspStructure := by
  obtain ⟨L, _, C, hpt, hC⟩ := (exists_hasType_listed.1 _ isoBasePt_mem).2 c 2 (by norm_num)
  replace hC : C.HasType (.spacelike c 4) := by simpa using hC
  obtain ⟨Δ⟩ := C.nonempty_devData
  obtain ⟨h1, -, h3, h4⟩ := LeafEndsNoTachyon.susp_basic Δ
  haveI := C.nonempty
  haveI := h3.1.t2Space
  have ht := GammaLinkCircle.hasType_iff.1 hC
  have hp : C.pt ∈ HS.piece 2 .deSitter := hpt ▸ isoBasePt_mem
  refine ⟨L, inferInstance, C, Δ, hC, h1, h3, Δ.not_hasCCC_of_deSitter_of_ne_misner hp (by rw [ht]; exact fun h => by cases h),
    fun x hx => ?_⟩
  obtain ⟨L', _, C', hC', hp', hd⟩ : ∃ (L' : Type) (_ : TopologicalSpace L') (C' : GammaLinkCircle L'),
      Δ.suspStructure.IsApexLink x C' ∧ C'.pt ∈ HS.piece 2 .deSitter ∧ C'.linkType.degree = 4 := by
    rcases hx with rfl | rfl
    · exact ⟨L, inferInstance, C, Δ.isApexLink_north, hp, by rw [ht]; rfl⟩
    · exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, by
        rw [GammaLinkCircle.antipode_pt]; exact neg_mem_deSitter_iff'.2 hp, by
        rw [GammaLinkCircle.linkType_antipode, LinkType.degree_antipode, ht]; rfl⟩
  refine ⟨h4 ▸ hx, Or.inr ⟨L', inferInstance, C', hC', hp'⟩, ?_, ?_⟩
  · rintro ⟨L₁, _, C₁, h₁, h | h⟩ <;>
    · rw [← hC'.linkType_eq h₁, GammaLinkCircle.hasType_iff.1 h] at hd
      exact absurd hd (by decide)
  · rintro ⟨L₁, _, C₁, h₁, -, h⟩
    rw [← hC'.linkType_eq h₁, h] at hd
    exact absurd hd (by decide)

end Instances

end MisnerNear

end GX
