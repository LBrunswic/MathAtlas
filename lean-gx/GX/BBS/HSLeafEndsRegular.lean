import GX.BBS.HSLeafNotTrapped
import GX.BBS.HSPhotonSides
import GX.BBS.HSPositiveMass
import GX.Lorentz.HSTorusPillowApex

/-!
# The ends of the isotropic leaves of a de Sitter region without singular point

Research target `T-bbs-leaf-ends-regular` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N63 § 4):
the case « no singular point in the closure of `T` » of `bbscor:Lclosed`
(`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053). **No label is marked**: the corollary is about
every de Sitter region (SCOPE (a)). 0 `sorry`, standard axioms only.

> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> Moreover, if the $\alpha$-limit set (resp. $\omega$-limit set) is empty, the leaf accumulates in the past (resp. future)
> direction to a past (resp. future) boundary component of $T$ that is a point in a circle of photons,
> or a extreme BTZ-like singularity. (l.2048–2052)

## Main declarations

`A` is the HS-structure, `ε = ±1` the foliation, `x →⁺ y` is `A.IsoFutLeafRel ε x y`.

* **Convergence.** `ConvergesTo R p z`: the set `{w | R p w}` has a parametrisation `c : [0, ∞[ → M`,
  continuous, `c 0 = p`, onto, with `R (c s) (c s′) ↔ s ≤ s′` (so `c` is injective), and `c s → z`.
  `FutureEnd A ε p z` is this for `→⁺`, `PastEnd A ε p z` for the reversed relation. Consequences, `M`
  Hausdorff: the closure of the half-leaf is the half-leaf and `z` (`ConvergesTo.closure_eq`); its limit
  set along the order (`limitSet`) is `{z}` (`ConvergesTo.limitSet_eq`); `z` is unique; every
  neighbourhood of `z` contains the whole half-leaf after some point (`ConvergesTo.eventually`).
* **The theorem** `leaf_ends`: `M` compact, `A` a singular HS-surface, `T ∈ A.dsRegions`,
  `closure T ∩ A.sing = ∅`, no closed causal curve contained in `T`. For every `p ∈ T` the future
  half-leaf converges to exactly one point, which is in `frontier T ∩ A.regPiece .bdPlus`, and the past
  one to exactly one point, which is in `frontier T ∩ A.regPiece .bdMinus`. `limitSets`: the same with
  the limit sets, which do not meet `T`. For one half-leaf, with no singular point in the closure of
  that half-leaf only: `futureEnd_of_leaf`, `pastEnd_of_leaf`.
* **(I3) at `T`**: `frontier_meets_both` (`frontier T` meets `bdPart A false` and `bdPart A true`) and
  `dsEndsAt`, for the clause `DSEndsAt A T` of the predicate `DSEnds` of T-bbs-thierry-assembly.
* **The local statements**, with no compactness and no causality. `exists_ray_near`: at a regular photon
  `y` of `∂ℍ²₊(Σ)`, for every neighbourhood `V` of `y`, every de Sitter point near `y` is the origin of a
  future `ε`-ray that stays in `V` and converges to a photon of `∂ℍ²₊(Σ)` in `V`. For `M` Hausdorff, hence
  `futureEnd_of_mem_closure` (a future half-leaf that accumulates at such a `y` converges to `y`) and
  `notMem_closure_past` (a past half-leaf does not accumulate at `y`). For `∂ℍ²₋(Σ)`, through the
  antipodal structure: `pastEnd_of_mem_closure`, `notMem_closure_future`.
* **Tools.** In `dS²`: `eventually_isoCurve_mem` (near `y ∈ ∂ℍ²₊` the future arc `[σ + s n]`, a convex
  combination of `σ` and `n` up to a factor, and its end `[n]` stay near `y`), `tendsto_isoCurve_atTop`.
  On `A`: `RightOpen.stable` (continuation), `IsRay.mem_image_of_rel` (the future half-leaf of the
  origin of a convergent ray is the ray), `IsRay.injOn`, `IsRay.exists_of_rel` (a ray extends backwards).
* **Instances.** `leaf_ends_hs2`, `leaf_ends_hs2_instance`: `HS²`, `T = dS²`, both `ε`.
  `leaf_ends_elliptic`: for every `θ > 0`, the suspension of an elliptic circle of cone angle `θ`, whose
  two singular points are in `ℍ²(Σ)`; every de Sitter region, both `ε`. `no_ccc_needed_torus`: on the
  regular HS-torus the region `D_I` satisfies every hypothesis but the one on closed causal curves, and
  the conclusion fails, future and past.

## Hypothesis checklist

| roadmap (T-bbs-leaf-ends-regular) / l.2041–2052 | here |
|---|---|
| `A` a compact singular HS-surface | ✓ carried (`CompactSpace M`, `IsSingularHSSurface M A`; the latter gives Hausdorff and locally connected) |
| `¬ A.HasCCC`; « `T` contains no CCC » (l.2044) | ⚠ weakened: no closed causal curve contained in `T`, as in l.2044; not droppable (`no_ccc_needed_torus`) |
| `T ∈ A.dsRegions` | ✓ carried |
| `closure T ∩ A.sing = ∅` | ✓ carried in `leaf_ends`; ⚠ weakened in `futureEnd_of_leaf`, `pastEnd_of_leaf` to the closure of the half-leaf, with `p ∈ A.regDeSitter`. Not in the paper: SCOPE (a) |
| both foliations | ✓ `ε ^ 2 = 1` |
| connected, positive, causal (l.1862) | ⚠ weakened: connectedness, positivity and the clause of `bbsdef:Hcausal` on degrees are not used |

## SCOPE (disclosed)

* **(a) What is left of `bbscor:Lclosed`.** The half-leaves with no singular point in their closure are
  done here (`futureEnd_of_leaf`, `pastEnd_of_leaf`). For a half-leaf with a singular point `x` in its
  closure, the local statement (it converges to `x`, or its direction is excluded) is proved in later files
  at the BTZ-like points (the first alternative of l.2048–2049; `GX.BBS.HSLeafSink`), at the extreme
  BTZ-like points (l.2052; `GX.BBS.HSLeafSinkExtreme`), and at the light-like points of degree `≥ 2` and the
  points over `∂ℍ²±` whose link has trivial holonomy, which `A.sing` allows (`GX.BBS.HSLeafSinkLight`); the
  passage to a half-leaf is `GX.LeafSink.futureEnd_of_sink`, `notMem_closure_past_of_sink` and their
  duals, applied in the first two files and, to the third, in `GX.BBS.HSLeafEndsNoTachyon`. A cuspidal
  point has no de Sitter point near it. Left, for `Σ` positive and causal (l.1862): the space-like
  points of degree `2`, those with trivial holonomy included, through which the paper continues the leaf
  (l.2027–2028) while `A.IsoFutLeafRel` stops (the local statement there is
  `GX.ApexFlowBox.apex_flowBox`; a step for the continued leaves is
  `GX.LeafExtended.closure_extHalfLeaf_meets`; the assembly for a region with such points, the others being
  BTZ-like, is `GX.LeafEndsGeneral.leaf_ends`, if the region contains no closed causal curve and no closed
  continued leaf), and that such a region contains no closed continued leaf. For a
  region all of whose singular points are BTZ-like the assembly, that is, that each half-leaf does end at
  one of the points above, is `GX.LeafEndsNoTachyon.leaf_ends`. The circle of (d) is
  `GX.LeafEndsNoTachyon.boundary_component`, under its hypotheses. Every neighbourhood of a Misner point contains a closed causal
  curve (`GX.MisnerNear.exists_ccc_near`), so a de Sitter region of a singular HS-surface, which is open, has no Misner point if it contains no closed causal curve.
* **(b) Half-leaves.** The statements are about the two half-leaves of each point `p`, not about a
  parametrisation of the whole leaf by `ℝ`.
* **(c) Limit sets.** `limitSet` is taken in `Σ` along the order of the half-leaf; l.2042–2043 use
  sequences and points of `T`. With `c` as in `ConvergesTo`, `c (tₙ) → z` for every `tₙ → ∞`.
* **(d) « A point in a circle of photons »**: proved here is that the limit is a regular photon, of the
  sign of l.2051, in `frontier T`. That the component of `𝒫(Σ)` through it is a circle is not stated
  here; for that see `GX.IsSingularHSSurface.photonPart_global` and its hypotheses.
* **(e)** `DSEndsAt` is the clause for one region of `GX.ThierryAssembly.DSEnds`
  (`GX.BBS.HSThierryAssembly`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLeafNotTrapped`, `GX.BBS.HSPhotonSides`, `GX.BBS.HSPositiveMass` and
`GX.Lorentz.HSTorusPillowApex`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX GX.LeafNotTrapped

namespace GX

namespace LeafEndsRegular

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The isotropic arcs of `dS²` near a point of `∂ℍ²₊` -/

section Model

variable {ε : ℝ}

/-- `isoField ε σ → y` as `σ → y ∈ ∂ℍ²₊` in `dS²`. -/
theorem eventually_isoField_mem (hε : ε ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.piece 2 .bdPlus)
    {V : Set (HS 2)} (hV : V ∈ 𝓝 y) :
    ∀ᶠ σ in 𝓝 y, σ ∈ HS.piece 2 .deSitter → isoField ε σ ∈ V := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  have hyc : y ∈ HS.closedDS := HS.mem_closedDS_iff.2 (Or.inr (Or.inl hy))
  have hc : Continuous fun σ : HS.closedDS => (iota (-ε) hε' σ : HS 2) :=
    continuous_subtype_val.comp (continuous_iota hε')
  have h1 : (fun σ : HS.closedDS => (iota (-ε) hε' σ : HS 2)) ⁻¹' V ∈ 𝓝 (⟨y, hyc⟩ : HS.closedDS) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [iota_of_mem_bdPlus hε' (σ := ⟨y, hyc⟩) hy]
    exact hV
  obtain ⟨U, hU, hUV⟩ := (mem_nhds_subtype _ _ _).1 h1
  filter_upwards [hU] with σ hσ hd
  have h2 : (⟨σ, mem_closedDS_of_mem_deSitter hd⟩ : HS.closedDS) ∈
      (fun σ : HS.closedDS => (iota (-ε) hε' σ : HS 2)) ⁻¹' V := hUV hσ
  rw [show σ = ((⟨σ, mem_closedDS_of_mem_deSitter hd⟩ : HS.closedDS) : HS 2) from rfl,
    coe_isoField_eq_iota hε]
  exact h2

/-- `[σ + s n]`, `s ≥ 0`, is the ray of the convex combination
`(1 + s)⁻¹ σ + s (1 + s)⁻¹ n`, `n = isoField ε σ`. -/
theorem isoCurve_eq_convex (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {s : ℝ}
    (hs : 0 ≤ s) (σ₀ : HS 2) :
    (1 + s)⁻¹ • (σ : 𝕄) + (s * (1 + s)⁻¹) • ((isoField ε σ : HS 2) : 𝕄) ≠ 0 ∧
      isoCurve ε σ s = rayNormalize σ₀
        ((1 + s)⁻¹ • (σ : 𝕄) + (s * (1 + s)⁻¹) • ((isoField ε σ : HS 2) : 𝕄)) := by
  have h0 := add_smul_isoDir_ne_zero hε hσ s
  have hc : (0 : ℝ) < (1 + s)⁻¹ := inv_pos.2 (by linarith)
  have he : (1 + s)⁻¹ • (σ : 𝕄) + (s * (1 + s)⁻¹) • ((isoField ε σ : HS 2) : 𝕄) =
      (1 + s)⁻¹ • ((σ : 𝕄) + s • isoDir ε (σ : 𝕄)) := by
    rw [coe_isoField' hε (mem_closedDS_of_mem_deSitter hσ), smul_add, smul_smul, mul_comm s]
  rw [he]
  refine ⟨smul_ne_zero hc.ne' h0, ?_⟩
  rw [rayNormalize_smul_of_pos _ h0 hc, rayNormalize_eq_of_ne σ₀ σ h0]
  rfl

/-- **The future `ε`-arc of `σ ∈ dS²` ends at the point `isoField ε σ` of `∂ℍ²₊`.** -/
theorem tendsto_isoCurve_atTop (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) :
    Tendsto (isoCurve ε σ) atTop (𝓝 (isoField ε σ)) := by
  have h1 : Tendsto (fun s : ℝ => (1 + s)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_left _ 1 tendsto_id)
  have h2 : Tendsto (fun s : ℝ => s * (1 + s)⁻¹) atTop (𝓝 1) := by
    have : Tendsto (fun s : ℝ => 1 - (1 + s)⁻¹) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1
    rw [sub_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    have : 1 + s ≠ 0 := by linarith
    field_simp; ring
  have h3 : Tendsto (fun s : ℝ => (1 + s)⁻¹ • (σ : 𝕄) +
      (s * (1 + s)⁻¹) • ((isoField ε σ : HS 2) : 𝕄)) atTop
        (𝓝 ((isoField ε σ : HS 2) : 𝕄)) := by
    have := (h1.smul_const (σ : 𝕄)).add (h2.smul_const ((isoField ε σ : HS 2) : 𝕄))
    rwa [zero_smul, one_smul, zero_add] at this
  have h4 := ((continuousAt_rayNormalize σ (raySphere_ne_zero (isoField ε σ))).tendsto.comp h3)
  rw [rayNormalize_raySphere] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with s hs
  exact (isoCurve_eq_convex hε hσ hs σ).2.symm

/-- **The local statement in the model.** Near `y ∈ ∂ℍ²₊` the whole future `ε`-arc of a point of
`dS²`, and its end on `∂ℍ²₊`, stay near `y`. -/
theorem eventually_isoCurve_mem (hε : ε ^ 2 = 1) {y : HS 2} (hy : y ∈ HS.piece 2 .bdPlus)
    {V : Set (HS 2)} (hV : V ∈ 𝓝 y) :
    ∀ᶠ σ in 𝓝 y, σ ∈ HS.piece 2 .deSitter →
      (∀ s, 0 ≤ s → isoCurve ε σ s ∈ V) ∧ isoField ε σ ∈ V := by
  have hc : rayNormalize y ⁻¹' V ∈ 𝓝 (y : 𝕄) := by
    refine (continuousAt_rayNormalize y (raySphere_ne_zero y)).preimage_mem_nhds ?_
    rwa [rayNormalize_raySphere]
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hc
  have hB : ((↑) : HS 2 → 𝕄) ⁻¹' Metric.ball (y : 𝕄) r ∈ 𝓝 y :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
  filter_upwards [hB, eventually_isoField_mem hε hy (inter_mem hB hV)] with σ h1 h2 hd
  obtain ⟨h2, h3⟩ := h2 hd
  refine ⟨fun s hs => ?_, h3⟩
  rw [(isoCurve_eq_convex hε hd hs y).2]
  refine hball (convex_ball (y : 𝕄) r h1 h2 (inv_nonneg.2 (by linarith))
    (mul_nonneg hs (inv_nonneg.2 (by linarith))) ?_)
  have : 1 + s ≠ 0 := by linarith
  field_simp

/-- Moving the origin along a leaf changes the parameter by a positive affine map. -/
theorem exists_isoCurve_add (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (a : ℝ) :
    ∃ k : ℝ, 0 < k ∧ ∀ t, isoCurve ε σ (a + t) = isoCurve ε (isoCurve ε σ a) (k * t) := by
  set σ' := isoCurve ε σ a with hσ'
  have hd : σ' ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσ a
  have hq := Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hσ)
  have hq' := Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hd)
  refine ⟨Real.sqrt (Causal.Flat.minkQ (σ' : 𝕄)) * (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹,
    mul_pos hq' (inv_pos.2 hq), fun t => ?_⟩
  have hl : isoCurve ε σ (a + t) ∈ isoLeaf ε σ' := by
    rw [isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ a)]
    exact isoCurve_mem_isoLeaf ε σ _
  have h0 : isoParam σ' (isoCurve ε σ a) = 0 := by
    have := isoParam_isoCurve hε hd 0
    rwa [isoCurve_zero] at this
  rw [← isoCurve_isoParam hε hd hl]
  congr 1
  have hf : ∀ r, (dsHat (isoCurve ε σ r)).1 =
      (Real.sqrt (Causal.Flat.minkQ (σ : 𝕄)))⁻¹ * ((σ : 𝕄).1 + r) := fun r => by
    rw [dsHat_isoCurve hε hσ, Prod.smul_fst, Prod.fst_add, Prod.smul_fst, isoDir_fst, smul_eq_mul,
      smul_eq_mul, mul_one]
  unfold isoParam at h0 ⊢
  rw [hf] at h0 ⊢
  linear_combination h0

end Model

/-! ## 2. Rays along a leaf -/

section Rays

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {c : ℝ → M}
  {p q x y z u : M}

/-- **A future ray of the `ε`-foliation**: `c` on `[0, ∞[`, continuous, monotone for the oriented
leaf relation, and near each `s`, to the right, a leaf arc `isoCurve ε σ (a + t)` read in a chart. -/
structure IsRay (A : SingularHSStructure M) (ε : ℝ) (c : ℝ → M) : Prop where
  cont : ContinuousOn c (Ici 0)
  mono : ∀ s, 0 ≤ s → ∀ s', s ≤ s' → A.IsoFutLeafRel ε (c s) (c s')
  arc : ∀ s, 0 ≤ s → ∃ δ > 0, ∃ e ∈ A.atlas, ∃ σ ∈ HS.piece 2 .deSitter, ∃ a : ℝ,
    ∀ t ∈ Icc s (s + δ), isoCurve ε σ (a + t) ∈ e.target ∧ c t = e.symm (isoCurve ε σ (a + t))

theorem IsRay.mem (hε : ε ^ 2 = 1) (hc : IsRay A ε c) {s : ℝ} (hs : 0 ≤ s) :
    c s ∈ A.regDeSitter :=
  (SingularHSStructure.isoLeafRel_regDeSitter hε (hc.mono s hs s le_rfl).isoLeafRel).1

/-- A set `K` is **right-open along the `ε`-leaves**: from each of its points a leaf arc of positive
length stays in `K`. -/
def RightOpen (A : SingularHSStructure M) (ε : ℝ) (K : Set M) : Prop :=
  ∀ u ∈ K, ∃ e σ L, 0 < L ∧ A.IsoStdArc ε e σ L ∧ e.symm (isoCurve ε σ 0) = u ∧
    ∀ s ∈ Icc 0 L, e.symm (isoCurve ε σ s) ∈ K

/-- **Continuation**: a right-open set, closed at the regular de Sitter points, is stable under the
future `ε`-leaves. -/
theorem RightOpen.stable (hε : ε ^ 2 = 1) {K : Set M} (hK : RightOpen A ε K)
    (hcl : closure K ∩ A.regDeSitter ⊆ K) (hx : x ∈ K) (h : A.IsoFutLeafRel ε x y) : y ∈ K := by
  have step : ∀ {x y}, x ∈ K → A.IsoFutArc ε x y → y ∈ K := by
    intro x y hx h
    obtain ⟨e₁, σ₁, L₁, h₁, rfl, rfl⟩ := h.exists_isoStdArc hε
    set γ : ℝ → M := fun s => e₁.symm (isoCurve ε σ₁ s) with hγ
    have hcont : ContinuousOn γ (Icc 0 L₁) :=
      e₁.continuousOn_symm.comp (continuous_isoCurve hε h₁.2.1).continuousOn h₁.2.2.2
    have hreg : ∀ s ∈ Icc 0 L₁, γ s ∈ A.regDeSitter := fun s hs =>
      ⟨e₁, h₁.1, e₁.map_target (h₁.2.2.2 s hs), by
        rw [e₁.right_inv (h₁.2.2.2 s hs)]; exact isoCurve_mem_deSitter hε h₁.2.1 s⟩
    have hclosed : IsClosed (γ ⁻¹' closure K ∩ Icc 0 L₁) := by
      rw [inter_comm]
      exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_closure
    have hsub : Icc 0 L₁ ⊆ γ ⁻¹' closure K := by
      refine hclosed.Icc_subset_of_forall_mem_nhdsWithin (subset_closure hx) fun s hs => ?_
      have hsI : s ∈ Icc 0 L₁ := Ico_subset_Icc_self hs.2
      have hsK : γ s ∈ K := hcl ⟨hs.1, hreg s hsI⟩
      obtain ⟨e₂, σ₂, L₂, hL₂, h₂, h0, hin⟩ := hK _ hsK
      obtain ⟨r, hrc, hrs, hrm, hev⟩ := h₁.exists_local_compare hε h₂ hsI ⟨le_rfl, hL₂.le⟩ h0.symm
      have hlt : ∀ᶠ s' in 𝓝 s, r s' < L₂ := hrc.eventually (gt_mem_nhds (by rw [hrs]; exact hL₂))
      filter_upwards [nhdsWithin_le_nhds hev, nhdsWithin_le_nhds hlt, self_mem_nhdsWithin]
        with s' h3 h4 h5
      have h6 := hrm (le_of_lt h5)
      rw [hrs] at h6
      refine subset_closure ?_
      show e₁.symm (isoCurve ε σ₁ s') ∈ K
      rw [h3]
      exact hin _ ⟨h6, h4.le⟩
    exact hcl ⟨hsub ⟨h₁.2.2.1, le_rfl⟩, hreg _ ⟨h₁.2.2.1, le_rfl⟩⟩
  induction h with
  | single h => exact step hx h
  | tail _ h ih => exact step ih h

/-- A ray contains, from each of its points, a standard arc of positive length. -/
theorem IsRay.exists_isoStdArc (hε : ε ^ 2 = 1) (hc : IsRay A ε c) {s : ℝ} (hs : 0 ≤ s) {η : ℝ}
    (hη : 0 < η) : ∃ e σ L, 0 < L ∧ A.IsoStdArc ε e σ L ∧ e.symm (isoCurve ε σ 0) = c s ∧
      ∀ r ∈ Icc 0 L, e.symm (isoCurve ε σ r) ∈ c '' Icc s (s + η) := by
  obtain ⟨δ, hδ, e, he, σ, hσ, a, h⟩ := hc.arc s hs
  obtain ⟨k, hk, hka⟩ := exists_isoCurve_add hε hσ (a + s)
  set m := min δ η with hm
  have hm0 : 0 < m := lt_min hδ hη
  have key : ∀ r ∈ Icc 0 (k * m), s + r / k ∈ Icc s (s + m) ∧
      isoCurve ε (isoCurve ε σ (a + s)) r = isoCurve ε σ (a + (s + r / k)) := fun r hr => by
    refine ⟨⟨by linarith [div_nonneg hr.1 hk.le], ?_⟩, ?_⟩
    · have : r / k ≤ m := (div_le_iff₀ hk).2 (by linarith [hr.2])
      linarith
    · rw [← add_assoc, hka, mul_div_cancel₀ _ hk.ne']
  have hsub : Icc s (s + m) ⊆ Icc s (s + δ) :=
    Icc_subset_Icc le_rfl (by linarith [min_le_left δ η])
  have hsub' : Icc s (s + m) ⊆ Icc s (s + η) :=
    Icc_subset_Icc le_rfl (by linarith [min_le_right δ η])
  refine ⟨e, isoCurve ε σ (a + s), k * m, mul_pos hk hm0,
    ⟨he, isoCurve_mem_deSitter hε hσ _, (mul_pos hk hm0).le, fun r hr => ?_⟩, ?_, fun r hr => ?_⟩
  · rw [(key r hr).2]; exact (h _ (hsub (key r hr).1)).1
  · rw [isoCurve_zero]; exact (h s ⟨le_rfl, by linarith⟩).2.symm
  · rw [(key r hr).2, ← (h _ (hsub (key r hr).1)).2]
    exact mem_image_of_mem _ (hsub' (key r hr).1)

/-- The closure of a tail of a curve that converges to `z` adds at most `z`. -/
theorem closure_image_Ici_subset [T2Space M] (hc : ContinuousOn c (Ici 0))
    (hz : Tendsto c atTop (𝓝 z)) {s : ℝ} (hs : 0 ≤ s) :
    closure (c '' Ici s) ⊆ insert z (c '' Ici s) := by
  intro u hu
  by_cases huz : u = z
  · exact Or.inl huz
  right
  obtain ⟨U, V, hU, hV, huU, hzV, hUV⟩ := t2_separation huz
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually (hV.mem_nhds hzV))
  have hcomp : IsCompact (c '' Icc s (max s N)) :=
    isCompact_Icc.image_of_continuousOn (hc.mono fun t ht => hs.trans ht.1)
  have h1 : u ∈ closure (c '' Icc s (max s N)) := by
    refine mem_closure_iff_nhds.2 fun W hW => ?_
    obtain ⟨_, ⟨hw, hwU⟩, t, ht, rfl⟩ := mem_closure_iff_nhds.1 hu _ (inter_mem hW (hU.mem_nhds huU))
    refine ⟨c t, hw, t, ⟨ht, ?_⟩, rfl⟩
    by_contra hlt
    exact Set.disjoint_left.1 hUV hwU (hN t ((le_max_right _ _).trans (not_le.1 hlt).le))
  rw [hcomp.isClosed.closure_eq] at h1
  exact image_mono (Icc_subset_Ici_self) h1

/-- **The future half-leaf of a point of a ray that converges to a non de Sitter point is the rest
of the ray.** -/
theorem IsRay.mem_image_of_rel [T2Space M] (hε : ε ^ 2 = 1) (hc : IsRay A ε c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) {s : ℝ} (hs : 0 ≤ s)
    (h : A.IsoFutLeafRel ε (c s) x) : x ∈ c '' Ici s := by
  refine RightOpen.stable hε (K := c '' Ici s) ?_ ?_ (mem_image_of_mem _ self_mem_Ici) h
  · rintro _ ⟨t, ht, rfl⟩
    obtain ⟨e, σ, L, hL, hstd, h0, hin⟩ := hc.exists_isoStdArc hε (hs.trans ht) one_pos
    exact ⟨e, σ, L, hL, hstd, h0, fun r hr =>
      image_mono (fun v hv => le_trans ht hv.1) (hin r hr)⟩
  · rintro u ⟨hu, hud⟩
    rcases closure_image_Ici_subset hc.cont hz hs hu with rfl | h
    · exact absurd hud hzd
    · exact h

/-- **Such a ray is injective.** (If `c s = c s′`, `s < s′`, the compact arc `c [s, s′]` is stable, so
the limit is in it.) No causality is used. -/
theorem IsRay.injOn [T2Space M] (hε : ε ^ 2 = 1) (hc : IsRay A ε c)
    (hz : Tendsto c atTop (𝓝 z)) (hzd : z ∉ A.regDeSitter) : InjOn c (Ici 0) := by
  have key : ∀ s s', 0 ≤ s → s < s' → c s ≠ c s' := by
    intro s s' hs hss he
    have hcl : IsClosed (c '' Icc s s') :=
      (isCompact_Icc.image_of_continuousOn (hc.cont.mono fun t ht => hs.trans ht.1)).isClosed
    have hRO : RightOpen A ε (c '' Icc s s') := by
      have hlt : ∀ t, s ≤ t → t < s' → ∃ e σ L, 0 < L ∧ A.IsoStdArc ε e σ L ∧
          e.symm (isoCurve ε σ 0) = c t ∧
            ∀ r ∈ Icc 0 L, e.symm (isoCurve ε σ r) ∈ c '' Icc s s' := fun t h1 h2 => by
        obtain ⟨e, σ, L, hL, hstd, h0, hin⟩ :=
          hc.exists_isoStdArc hε (hs.trans h1) (sub_pos.2 h2)
        refine ⟨e, σ, L, hL, hstd, h0, fun r hr => image_mono (fun v hv => ?_) (hin r hr)⟩
        exact ⟨h1.trans hv.1, by linarith [hv.2]⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h | rfl
      · exact hlt t ht.1 h
      · rw [← he]; exact hlt s le_rfl hss
    have hin : ∀ t, s ≤ t → c t ∈ c '' Icc s s' := fun t ht =>
      hRO.stable hε (by rw [hcl.closure_eq]; exact inter_subset_left)
        ⟨s, ⟨le_rfl, hss.le⟩, rfl⟩ (hc.mono s hs t ht)
    obtain ⟨t, ht, rfl⟩ := hcl.mem_of_tendsto hz (eventually_atTop.2 ⟨s, hin⟩)
    exact hzd (hc.mem hε (hs.trans ht.1))
  intro s hs s' hs' he
  rcases lt_trichotomy s s' with h | h | h
  · exact absurd he (key s s' hs h)
  · exact h
  · exact absurd he.symm (key s' s hs' h)

/-- **A ray can be started earlier on its leaf.** -/
theorem IsRay.exists_of_isoFutArc (hε : ε ^ 2 = 1) (hc : IsRay A ε c)
    (h : A.IsoFutArc ε x (c 0)) :
    ∃ c', IsRay A ε c' ∧ c' 0 = x ∧ ∃ L, ∀ t, L < t → c' t = c (t - L) := by
  obtain ⟨e, σ, L, hstd, hx, hL⟩ := h.exists_isoStdArc hε
  have hL0 := hstd.2.2.1
  set γ : ℝ → M := fun s => e.symm (isoCurve ε σ s) with hγ
  set c' : ℝ → M := fun t => if t ≤ L then γ t else c (t - L) with hc'
  have h1 : ∀ t, t ≤ L → c' t = γ t := fun t ht => if_pos ht
  have h2 : ∀ t, L ≤ t → c' t = c (t - L) := fun t ht => by
    rcases ht.lt_or_eq with h | rfl
    · exact if_neg (not_le.2 h)
    · rw [h1 _ le_rfl, sub_self]; exact hL
  have hrel : ∀ s ∈ Icc 0 L, ∀ s' ∈ Icc 0 L, s ≤ s' → A.IsoFutLeafRel ε (c' s) (c' s') :=
    fun s hs s' hs' hss => by
      rw [h1 s hs.2, h1 s' hs'.2]
      exact Relation.TransGen.single (hstd.isoFutArc hε hs hs' hss)
  refine ⟨c', ⟨?_, ?_, ?_⟩, by rw [h1 0 hL0]; exact hx, L, fun t ht => h2 t ht.le⟩
  · rw [← Icc_union_Ici_eq_Ici hL0]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Ici
    · exact (e.continuousOn_symm.comp (continuous_isoCurve hε hstd.2.1).continuousOn
        hstd.2.2.2).congr fun t ht => h1 t ht.2
    · refine ContinuousOn.congr (f := fun t => c (t - L)) ?_ fun t ht => h2 t ht
      exact hc.cont.comp (continuous_id.sub continuous_const).continuousOn
        fun t ht => mem_Ici.2 (sub_nonneg.2 (mem_Ici.1 ht))
  · intro s hs s' hss
    rcases le_total s' L with h | h
    · exact hrel s ⟨hs, hss.trans h⟩ s' ⟨hs.trans hss, h⟩ hss
    · rcases le_total s L with h' | h'
      · refine SingularHSStructure.isoFutLeafRel_trans (hrel s ⟨hs, h'⟩ L ⟨hL0, le_rfl⟩ h') ?_
        rw [h2 L le_rfl, h2 s' h, sub_self]
        exact hc.mono 0 le_rfl _ (sub_nonneg.2 h)
      · rw [h2 s h', h2 s' h]
        exact hc.mono _ (sub_nonneg.2 h') _ (by linarith)
  · intro s hs
    rcases lt_or_ge s L with h | h
    · refine ⟨L - s, sub_pos.2 h, e, hstd.1, σ, hstd.2.1, 0, fun t ht => ?_⟩
      rw [zero_add]
      have htL : t ≤ L := by linarith [ht.2]
      exact ⟨hstd.2.2.2 t ⟨hs.trans ht.1, htL⟩, h1 t htL⟩
    · obtain ⟨δ, hδ, e', he', σ', hσ', a, h'⟩ := hc.arc (s - L) (sub_nonneg.2 h)
      refine ⟨δ, hδ, e', he', σ', hσ', a - L, fun t ht => ?_⟩
      have := h' (t - L) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [show a - L + t = a + (t - L) by ring, h2 t (h.trans ht.1)]
      exact this

/-- The same along a chain of arcs, with the limit. -/
theorem IsRay.exists_of_rel (hε : ε ^ 2 = 1) (hc : IsRay A ε c) (hz : Tendsto c atTop (𝓝 z))
    (h : A.IsoFutLeafRel ε x (c 0)) : ∃ c', IsRay A ε c' ∧ c' 0 = x ∧ Tendsto c' atTop (𝓝 z) := by
  have step : ∀ {x} {c : ℝ → M}, IsRay A ε c → Tendsto c atTop (𝓝 z) → A.IsoFutArc ε x (c 0) →
      ∃ c', IsRay A ε c' ∧ c' 0 = x ∧ Tendsto c' atTop (𝓝 z) := by
    intro x c hc hz h
    obtain ⟨c', h1, h2, L, h3⟩ := hc.exists_of_isoFutArc hε h
    refine ⟨c', h1, h2, (hz.comp (tendsto_atTop_add_const_right _ (-L) tendsto_id)).congr' ?_⟩
    filter_upwards [eventually_gt_atTop L] with t ht
    exact (h3 t ht).symm
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact step hc hz h
  | head h _ ih =>
    obtain ⟨c', h1, h2, h3⟩ := ih
    exact step h1 h3 (h2 ▸ h)

/-- **The local statement at a regular photon `y` of `∂ℍ²₊`**: for every neighbourhood `V` of `y`,
every de Sitter point `q` near `y` is the origin of a future `ε`-ray that stays in `V` and converges to
a photon of `∂ℍ²₊` in `V` (`ε = ±1`; take for `V` the source of a chart). -/
theorem exists_ray_near (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) {V : Set M} (hV : V ∈ 𝓝 y) :
    ∀ᶠ q in 𝓝 y, q ∈ A.regDeSitter → ∃ c, IsRay A ε c ∧ c 0 = q ∧ (∀ s, 0 ≤ s → c s ∈ V) ∧
      ∃ z ∈ V, z ∈ A.regPiece .bdPlus ∧ Tendsto c atTop (𝓝 z) := by
  obtain ⟨e, he, hye, hyb⟩ := hy
  have hV' : e.target ∩ e.symm ⁻¹' V ∈ 𝓝 (e y) := by
    refine inter_mem (e.open_target.mem_nhds (e.map_source hye))
      ((e.continuousAt_symm (e.map_source hye)).preimage_mem_nhds ?_)
    rwa [e.left_inv hye]
  filter_upwards [e.open_source.mem_nhds hye,
    (e.continuousAt hye).eventually (eventually_isoCurve_mem hε hyb hV')] with q hqe hq hqd
  have hd : e q ∈ HS.piece 2 .deSitter := (A.mem_regDeSitter_iff.1 hqd).2 e he hqe
  obtain ⟨h1, h2⟩ := hq hd
  refine ⟨fun s => e.symm (isoCurve ε (e q) s), ⟨?_, ?_, ?_⟩, ?_, fun s hs => (h1 s hs).2,
    e.symm (isoField ε (e q)), h2.2, ⟨e, he, e.map_target h2.1, ?_⟩, ?_⟩
  · exact e.continuousOn_symm.comp (continuous_isoCurve hε hd).continuousOn fun s hs => (h1 s hs).1
  · intro s hs s' hss
    exact Relation.TransGen.single
      (isoFutArc_of_isoCurve hε he hd hss fun t ht => (h1 t (hs.trans ht.1)).1)
  · intro s hs
    refine ⟨1, one_pos, e, he, e q, hd, 0, fun t ht => ?_⟩
    rw [zero_add]
    exact ⟨(h1 t (hs.trans ht.1)).1, rfl⟩
  · simp only [isoCurve_zero]; exact e.left_inv hqe
  · rw [e.right_inv h2.1]; exact isoField_mem_bdPlus hε hd
  · exact (e.continuousAt_symm h2.1).tendsto.comp (tendsto_isoCurve_atTop hε hd)

end Rays

/-! ## 3. The end of a half-leaf -/

section Ends

variable {M : Type*} [TopologicalSpace M] {R : M → M → Prop} {p z z' : M}

/-- **`{w | R p w}` is a half-line that converges to `z`.** For `R` the oriented leaf relation: a
parametrisation `c : [0, ∞[ → M` of the half-leaf of `p`, continuous, `c 0 = p`, onto the half-leaf, for
which the order of the leaf is the order of the parameter, and `c s → z` as `s → ∞`. -/
def ConvergesTo (R : M → M → Prop) (p z : M) : Prop :=
  ∃ c : ℝ → M, ContinuousOn c (Ici 0) ∧ c 0 = p ∧
    (∀ s, 0 ≤ s → ∀ s', 0 ≤ s' → (R (c s) (c s') ↔ s ≤ s')) ∧
      c '' Ici 0 = {w | R p w} ∧ Tendsto c atTop (𝓝 z)

/-- **The limit set** of the half-leaf `{w | R p w}` along its order: the points `u` each of whose
neighbourhoods contains points of the half-leaf after any given one. -/
def limitSet (R : M → M → Prop) (p : M) : Set M :=
  {u | ∀ V ∈ 𝓝 u, ∀ q, R p q → ∃ w ∈ V, R q w}

/-- Convergence along the order of the half-leaf. -/
theorem ConvergesTo.eventually (h : ConvergesTo R p z) (htr : ∀ {x y z}, R x y → R y z → R x z)
    {V : Set M} (hV : V ∈ 𝓝 z) : ∃ q, R p q ∧ ∀ w, R q w → w ∈ V := by
  obtain ⟨c, -, -, hle, him, hz⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually hV)
  have hq : c (max 0 N) ∈ {w | R p w} := by
    rw [← him]; exact mem_image_of_mem c (le_max_left 0 N)
  refine ⟨_, hq, fun w hw => ?_⟩
  have hpw : w ∈ c '' Ici 0 := him ▸ htr hq hw
  obtain ⟨t, ht, rfl⟩ := hpw
  exact hN t ((le_max_right _ _).trans ((hle _ (le_max_left _ _) t ht).1 hw))

/-- **The limit set is one point.** -/
theorem ConvergesTo.limitSet_eq [T2Space M] (h : ConvergesTo R p z)
    (htr : ∀ {x y z}, R x y → R y z → R x z) : limitSet R p = {z} := by
  ext u
  constructor
  · intro hu
    by_contra hne
    obtain ⟨U, V, hU, hV, huU, hzV, hUV⟩ := t2_separation hne
    obtain ⟨q, hq, hqV⟩ := h.eventually htr (hV.mem_nhds hzV)
    obtain ⟨w, hwU, hw⟩ := hu U (hU.mem_nhds huU) q hq
    exact Set.disjoint_left.1 hUV hwU (hqV w hw)
  · rintro rfl V hV q hq
    obtain ⟨c, -, -, hle, him, hz⟩ := h
    have hq' : q ∈ c '' Ici 0 := him ▸ hq
    obtain ⟨t, ht, rfl⟩ := hq'
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hz.eventually hV)
    exact ⟨c (max t N), hN _ (le_max_right _ _),
      (hle t ht _ (le_trans ht (le_max_left _ _))).2 (le_max_left _ _)⟩

/-- **One limit only.** -/
theorem ConvergesTo.unique [T2Space M] (h : ConvergesTo R p z) (h' : ConvergesTo R p z')
    (htr : ∀ {x y z}, R x y → R y z → R x z) : z' = z := by
  have := (h'.limitSet_eq htr).symm.trans (h.limitSet_eq htr)
  exact singleton_injective this

/-- A half-leaf that converges is not on a cycle. -/
theorem ConvergesTo.eq_of_cycle (h : ConvergesTo R p z) {q : M} (h₁ : R p q) (h₂ : R q p) :
    q = p := by
  obtain ⟨c, -, h0, hle, him, -⟩ := h
  have hq : q ∈ c '' Ici 0 := him ▸ h₁
  obtain ⟨t, ht, rfl⟩ := hq
  rw [← h0] at h₂ ⊢
  rw [le_antisymm ((hle t ht 0 le_rfl).1 h₂) ht]

/-- **The closure of the half-leaf is the half-leaf and its limit.** -/
theorem ConvergesTo.closure_eq [T2Space M] (h : ConvergesTo R p z) :
    closure {w | R p w} = insert z {w | R p w} := by
  obtain ⟨c, hc, -, -, him, hz⟩ := h
  rw [← him]
  refine Subset.antisymm (closure_image_Ici_subset hc hz le_rfl)
    (insert_subset ?_ subset_closure)
  exact mem_closure_of_tendsto hz
    (eventually_atTop.2 ⟨0, fun t ht => mem_image_of_mem c ht⟩)

end Ends

/-! ## 4. The half-leaves of a singular HS-surface -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {p y z : M}

/-- **The future `ε`-half-leaf of `p` converges to `z`.** -/
def FutureEnd (A : SingularHSStructure M) (ε : ℝ) (p z : M) : Prop :=
  ConvergesTo (A.IsoFutLeafRel ε) p z

/-- **The past `ε`-half-leaf of `p` converges to `z`**: the same for the reversed order. -/
def PastEnd (A : SingularHSStructure M) (ε : ℝ) (p z : M) : Prop :=
  ConvergesTo (fun x y => A.IsoFutLeafRel ε y x) p z

theorem isoFutLeafRel_antipodal (hε : ε ^ 2 = 1) :
    (antipodal A).IsoFutLeafRel (-ε) = fun x y => A.IsoFutLeafRel ε y x := by
  ext x y; exact isoFutLeafRel_antipodal_iff hε

theorem regPiece_bdPlus_antipodal : (antipodal A).regPiece .bdPlus = A.regPiece .bdMinus := by
  ext x
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx, hd⟩
    exact ⟨e, he, by simpa using hx, neg_mem_bdPlus_iff'.1 hd⟩
  · rintro ⟨e, he, hx, hd⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa using hx, neg_mem_bdPlus_iff'.2 hd⟩

theorem notMem_regDeSitter_of_bdPlus (hy : y ∈ A.regPiece .bdPlus) : y ∉ A.regDeSitter := fun h =>
  Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (A := A)
    (show HSPiece.bdPlus ≠ .deSitter by decide)) hy h

theorem notMem_regDeSitter_of_bdMinus (hy : y ∈ A.regPiece .bdMinus) : y ∉ A.regDeSitter := fun h =>
  Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (A := A)
    (show HSPiece.bdMinus ≠ .deSitter by decide)) hy h

/-- **A future half-leaf that accumulates at a regular photon of `∂ℍ²₊` converges to it.** `M`
Hausdorff; no compactness, no causality. -/
theorem futureEnd_of_mem_closure [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus)
    (h : y ∈ closure {w | A.IsoFutLeafRel ε p w}) : FutureEnd A ε p y := by
  obtain ⟨q, hq, hpq⟩ := mem_closure_iff_nhds.1 h _ (exists_ray_near hε hy univ_mem)
  obtain ⟨c, hc, rfl, -, z, -, hzb, hz⟩ :=
    hq (SingularHSStructure.isoLeafRel_regDeSitter hε hpq.isoLeafRel).2
  obtain ⟨c', hc', rfl, hz'⟩ := hc.exists_of_rel hε hz hpq
  have hzd := notMem_regDeSitter_of_bdPlus hzb
  have hconv : FutureEnd A ε (c' 0) z := by
    refine ⟨c', hc'.cont, rfl, fun s hs s' hs' => ⟨fun hr => ?_, hc'.mono s hs s'⟩, ?_, hz'⟩
    · obtain ⟨t, ht, he⟩ := hc'.mem_image_of_rel hε hz' hzd hs hr
      rw [← hc'.injOn hε hz' hzd (hs.trans ht) hs' he]
      exact ht
    · refine Subset.antisymm ?_ fun w hw => hc'.mem_image_of_rel hε hz' hzd le_rfl hw
      rintro _ ⟨t, ht, rfl⟩
      exact hc'.mono 0 le_rfl t ht
  have hyz : y = z := by
    have := hconv.closure_eq ▸ h
    refine this.resolve_right fun hr => notMem_regDeSitter_of_bdPlus hy ?_
    exact (SingularHSStructure.isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε (c' 0) y from hr).isoLeafRel).2
  exact hyz ▸ hconv

/-- **A past half-leaf does not accumulate at a regular photon of `∂ℍ²₊`.** If points `q` of it came
as near `y` as wished, the future half-leaf of `q`, which contains `p`, would stay in a given
neighbourhood of `y`: so `p = y`. `M` Hausdorff; no compactness, no causality. -/
theorem notMem_closure_past [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdPlus) :
    y ∉ closure {w | A.IsoFutLeafRel ε w p} := by
  intro h
  have hp : p ≠ y := by
    obtain ⟨q, -, hq⟩ := mem_closure_iff_nhds.1 h _ univ_mem
    rintro rfl
    exact notMem_regDeSitter_of_bdPlus hy
      (SingularHSStructure.isoLeafRel_regDeSitter hε
        (show A.IsoFutLeafRel ε q p from hq).isoLeafRel).2
  obtain ⟨q, hq, hqp⟩ := mem_closure_iff_nhds.1 h _
    (exists_ray_near hε hy (isOpen_compl_singleton.mem_nhds (show y ∈ ({p}ᶜ : Set M) from hp.symm)))
  replace hqp : A.IsoFutLeafRel ε q p := hqp
  obtain ⟨c, hc, rfl, hV, z, -, hzb, hz⟩ :=
    hq (SingularHSStructure.isoLeafRel_regDeSitter hε hqp.isoLeafRel).1
  obtain ⟨t, ht, he⟩ := hc.mem_image_of_rel hε hz (notMem_regDeSitter_of_bdPlus hzb) le_rfl hqp
  exact hV t ht he

/-- **A past half-leaf that accumulates at a regular photon of `∂ℍ²₋` converges to it.** -/
theorem pastEnd_of_mem_closure [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdMinus)
    (h : y ∈ closure {w | A.IsoFutLeafRel ε w p}) : PastEnd A ε p y := by
  have := futureEnd_of_mem_closure (A := antipodal A) (ε := -ε) (p := p) (y := y)
    (neg_sq_eq_one hε) (by rw [regPiece_bdPlus_antipodal]; exact hy)
    (by rw [isoFutLeafRel_antipodal hε]; exact h)
  rwa [FutureEnd, isoFutLeafRel_antipodal hε] at this

/-- **A future half-leaf does not accumulate at a regular photon of `∂ℍ²₋`.** -/
theorem notMem_closure_future [T2Space M] (hε : ε ^ 2 = 1) (hy : y ∈ A.regPiece .bdMinus) :
    y ∉ closure {w | A.IsoFutLeafRel ε p w} := by
  have := notMem_closure_past (A := antipodal A) (ε := -ε) (p := p) (y := y)
    (neg_sq_eq_one hε) (by rw [regPiece_bdPlus_antipodal]; exact hy)
  rwa [isoFutLeafRel_antipodal hε] at this

/-- The future half-leaf of a regular point of a de Sitter region stays in it. -/
theorem future_subset (hε : ε ^ 2 = 1) {T : Set M} (hT : T ∈ A.dsRegions) (hp : p ∈ T) :
    {w | A.IsoFutLeafRel ε p w} ⊆ T := by
  intro w hw
  obtain ⟨t, -, rfl⟩ := hT
  rw [connectedComponentIn_eq hp, connectedComponentIn_eq_of_isoFutLeafRel hε hw]
  exact mem_connectedComponentIn
    (Or.inl (SingularHSStructure.isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε p w from hw).isoLeafRel).2)

theorem past_subset (hε : ε ^ 2 = 1) {T : Set M} (hT : T ∈ A.dsRegions) (hp : p ∈ T) :
    {w | A.IsoFutLeafRel ε w p} ⊆ T := by
  intro w hw
  obtain ⟨t, -, rfl⟩ := hT
  rw [connectedComponentIn_eq hp, ← connectedComponentIn_eq_of_isoFutLeafRel hε hw]
  exact mem_connectedComponentIn
    (Or.inl (SingularHSStructure.isoLeafRel_regDeSitter hε
      (show A.IsoFutLeafRel ε w p from hw).isoLeafRel).1)

/-- A photon in the closure of a de Sitter region is in its frontier. -/
theorem mem_frontier {T : Set M} (hT : T ∈ A.dsRegions) (hy : y ∈ closure T)
    (hph : y ∈ A.photonPart) : y ∈ frontier T :=
  ⟨hy, fun hi => hph (Or.inr (PhotonSides.dsRegions_subset hT (interior_subset hi)))⟩

/-- **One future half-leaf.** `Σ` compact, `T` a de Sitter region that contains no closed causal
curve, `p ∈ T` a regular point whose future `ε`-half-leaf has no singular point in its closure: this
half-leaf converges to a photon of `∂ℍ²₊(Σ)` in the frontier of `T`. -/
theorem futureEnd_of_leaf [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    {T : Set M} (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hpT : p ∈ T)
    (hp : p ∈ A.regDeSitter) (hs : closure {w | A.IsoFutLeafRel ε p w} ∩ A.sing = ∅) :
    ∃ z ∈ frontier T ∩ A.regPiece .bdPlus, FutureEnd A ε p z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  obtain ⟨y, hy, hyp⟩ := (closure_halfLeaf_meets_of_region hε hT hc hpT hp).1
  have hys : y ∉ A.sing := fun h => (hs ▸ (⟨hy, h⟩ : y ∈ _ ∩ A.sing) : y ∈ (∅ : Set M))
  have hph := hyp.resolve_right hys
  have hyT := closure_mono (future_subset hε hT hpT) hy
  obtain ⟨e, he, hye⟩ := A.exists_chart hys
  rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hys).1 hph e he hye with h | h
  · exact ⟨y, ⟨mem_frontier hT hyT hph, e, he, hye, h⟩,
      futureEnd_of_mem_closure hε ⟨e, he, hye, h⟩ hy⟩
  · exact absurd hy (notMem_closure_future hε ⟨e, he, hye, h⟩)

/-- **One past half-leaf**: under the same hypotheses it converges to a photon of `∂ℍ²₋(Σ)` in the
frontier of `T`. -/
theorem pastEnd_of_leaf [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    {T : Set M} (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hpT : p ∈ T)
    (hp : p ∈ A.regDeSitter) (hs : closure {w | A.IsoFutLeafRel ε w p} ∩ A.sing = ∅) :
    ∃ z ∈ frontier T ∩ A.regPiece .bdMinus, PastEnd A ε p z := by
  haveI := hA.1.t2Space
  haveI := hA.1.locallyConnectedSpace
  obtain ⟨y, hy, hyp⟩ := (closure_halfLeaf_meets_of_region hε hT hc hpT hp).2
  have hys : y ∉ A.sing := fun h => (hs ▸ (⟨hy, h⟩ : y ∈ _ ∩ A.sing) : y ∈ (∅ : Set M))
  have hph := hyp.resolve_right hys
  have hyT := closure_mono (past_subset hε hT hpT) hy
  obtain ⟨e, he, hye⟩ := A.exists_chart hys
  rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hys).1 hph e he hye with h | h
  · exact absurd hy (notMem_closure_past hε ⟨e, he, hye, h⟩)
  · exact ⟨y, ⟨mem_frontier hT hyT hph, e, he, hye, h⟩,
      pastEnd_of_mem_closure hε ⟨e, he, hye, h⟩ hy⟩

theorem FutureEnd.unique [T2Space M] {z' : M} (h : FutureEnd A ε p z) (h' : FutureEnd A ε p z') :
    z' = z :=
  ConvergesTo.unique h h' SingularHSStructure.isoFutLeafRel_trans

theorem PastEnd.unique [T2Space M] {z' : M} (h : PastEnd A ε p z) (h' : PastEnd A ε p z') :
    z' = z :=
  ConvergesTo.unique h h' fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁

/-- A de Sitter region without singular point in its closure is regular. -/
theorem mem_regDeSitter_of_region {T : Set M} (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hp : p ∈ T) : p ∈ A.regDeSitter :=
  (PhotonSides.dsRegions_subset hT hp).resolve_right fun h =>
    (hTs ▸ (⟨subset_closure hp, A.singPiece_subset_sing _ h⟩ : p ∈ _ ∩ A.sing) : p ∈ (∅ : Set M))

/-- **The ends of the leaves of a de Sitter region without singular point** (l.2048–2052 for such a
region). `Σ` a compact singular HS-surface, `T` a de Sitter region with no singular point in its closure
and which contains no closed causal curve (l.2044), `ε = ±1`. For every `p ∈ T` the future `ε`-half-leaf
converges to exactly one point, a regular photon of `∂ℍ²₊(Σ)` in the frontier of `T`, and the past one
to exactly one point, a regular photon of `∂ℍ²₋(Σ)` in the frontier of `T`. -/
theorem leaf_ends [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    {T : Set M} (hT : T ∈ A.dsRegions) (hTs : closure T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hpT : p ∈ T) :
    (∃ z ∈ frontier T ∩ A.regPiece .bdPlus, FutureEnd A ε p z ∧ ∀ z', FutureEnd A ε p z' → z' = z) ∧
      ∃ z ∈ frontier T ∩ A.regPiece .bdMinus, PastEnd A ε p z ∧ ∀ z', PastEnd A ε p z' → z' = z := by
  haveI := hA.1.t2Space
  have hp := mem_regDeSitter_of_region hT hTs hpT
  have hsub : ∀ {S : Set M}, S ⊆ T → closure S ∩ A.sing = ∅ := fun h =>
    subset_empty_iff.1 (hTs ▸ inter_subset_inter_left _ (closure_mono h))
  obtain ⟨z, hz, h⟩ := futureEnd_of_leaf hA hε hT hc hpT hp (hsub (future_subset hε hT hpT))
  obtain ⟨z', hz', h'⟩ := pastEnd_of_leaf hA hε hT hc hpT hp (hsub (past_subset hε hT hpT))
  exact ⟨⟨z, hz, h, fun _ => h.unique⟩, z', hz', h', fun _ => h'.unique⟩

/-- **The limit sets, as in l.2048–2052.** Under the hypotheses of `leaf_ends`, the limit set in `Σ`
of the future half-leaf is one photon, outside `T`: so no point of `T` is a limit point (« the
`ω`-limit set is empty »); the same for the past half-leaf. The closure of each half-leaf adds exactly
this photon to it. -/
theorem limitSets [CompactSpace M] (hA : IsSingularHSSurface M A) (hε : ε ^ 2 = 1)
    {T : Set M} (hT : T ∈ A.dsRegions) (hTs : closure T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hpT : p ∈ T) :
    (limitSet (A.IsoFutLeafRel ε) p ∩ T = ∅ ∧
        ∃ z ∈ frontier T ∩ A.regPiece .bdPlus, limitSet (A.IsoFutLeafRel ε) p = {z} ∧
          closure {w | A.IsoFutLeafRel ε p w} = insert z {w | A.IsoFutLeafRel ε p w}) ∧
      limitSet (fun x y => A.IsoFutLeafRel ε y x) p ∩ T = ∅ ∧
        ∃ z ∈ frontier T ∩ A.regPiece .bdMinus,
          limitSet (fun x y => A.IsoFutLeafRel ε y x) p = {z} ∧
            closure {w | A.IsoFutLeafRel ε w p} = insert z {w | A.IsoFutLeafRel ε w p} := by
  haveI := hA.1.t2Space
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hout : ∀ {z}, z ∈ frontier T → ({z} : Set M) ∩ T = ∅ := fun {z} hz => by
    refine singleton_inter_eq_empty.2 fun h => hz.2 ?_
    rwa [hTo.interior_eq]
  obtain ⟨⟨z, hz, h, -⟩, z', hz', h', -⟩ := leaf_ends hA hε hT hTs hc hpT
  have h1 := ConvergesTo.limitSet_eq h SingularHSStructure.isoFutLeafRel_trans
  have h2 := ConvergesTo.limitSet_eq h' fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁
  refine ⟨⟨?_, z, hz, h1, ConvergesTo.closure_eq h⟩, ?_, z', hz', h2, ConvergesTo.closure_eq h'⟩
  · rw [h1]; exact hout hz.1
  · rw [h2]; exact hout hz'.1

/-- **(I3) at one de Sitter region `T`**, the clause of `DSEnds` (T-bbs-thierry-assembly) for `T`: `T`
has a point with a link at `p̄` of type `.btzPast` or a frontier photon in `∂ℍ²₋(Σ)`, and one with a
link of type `.btzFuture` or a frontier photon in `∂ℍ²₊(Σ)`. -/
def DSEndsAt (A : SingularHSStructure M) (T : Set M) : Prop :=
  ((∃ x ∈ T, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C ∧ C.HasType .btzPast) ∨ (frontier T ∩ PhotonSides.bdPart A false).Nonempty) ∧
    ((∃ x ∈ T, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L),
      A.IsApexLink x C ∧ C.HasType .btzFuture) ∨ (frontier T ∩ PhotonSides.bdPart A true).Nonempty)

/-- **The frontier of `T` meets both boundary signs**, at regular photons. -/
theorem frontier_meets_both [CompactSpace M] (hA : IsSingularHSSurface M A)
    {T : Set M} (hT : T ∈ A.dsRegions) (hTs : closure T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) :
    (frontier T ∩ PhotonSides.bdPart A false).Nonempty ∧
      (frontier T ∩ PhotonSides.bdPart A true).Nonempty := by
  obtain ⟨p, hp⟩ := (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := leaf_ends hA (one_pow 2) hT hTs hc hp
  exact ⟨⟨z', hz'.1, Or.inl hz'.2⟩, ⟨z, hz.1, Or.inl hz.2⟩⟩

/-- **(I3) for such a region.** -/
theorem dsEndsAt [CompactSpace M] (hA : IsSingularHSSurface M A)
    {T : Set M} (hT : T ∈ A.dsRegions) (hTs : closure T ∩ A.sing = ∅)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) : DSEndsAt A T :=
  ⟨Or.inr (frontier_meets_both hA hT hTs hc).1, Or.inr (frontier_meets_both hA hT hTs hc).2⟩

end Main

/-! ## 5. Instances -/

section Instances

open SingularHSStructure

/-- **`HS²`, `T = dS²`, both `ε`**: every hypothesis of `leaf_ends` holds, and at every point of `dS²`
the conclusion. -/
theorem leaf_ends_hs2 {ε : ℝ} (hε : ε ^ 2 = 1) :
    (IsSingularHSSurface (HS 2) (ofHSSurface (HS 2)) ∧
      HS.piece 2 .deSitter ∈ (ofHSSurface (HS 2)).dsRegions ∧
      closure (HS.piece 2 .deSitter) ∩ (ofHSSurface (HS 2)).sing = ∅ ∧
      ¬ ∃ γ : ℝ → HS 2, (ofHSSurface (HS 2)).IsClosedCausalCurve γ ∧
        range γ ⊆ HS.piece 2 .deSitter) ∧
    (∀ σ ∈ HS.piece 2 .deSitter,
      (∃ z ∈ frontier (HS.piece 2 .deSitter) ∩ HS.piece 2 .bdPlus,
        FutureEnd (ofHSSurface (HS 2)) ε σ z) ∧
      ∃ z ∈ frontier (HS.piece 2 .deSitter) ∩ HS.piece 2 .bdMinus,
        PastEnd (ofHSSurface (HS 2)) ε σ z) ∧
    DSEndsAt (ofHSSurface (HS 2)) (HS.piece 2 .deSitter) := by
  have hA : IsSingularHSSurface (HS 2) (ofHSSurface (HS 2)) :=
    isSingularHSSurface_ofHSSurface (HS 2)
  have hT : HS.piece 2 .deSitter ∈ (ofHSSurface (HS 2)).dsRegions := by
    rw [dsRegions_ofHSSurface_hs2]; rfl
  have hs : closure (HS.piece 2 .deSitter) ∩ (ofHSSurface (HS 2)).sing = ∅ := by
    rw [show (ofHSSurface (HS 2)).sing = ∅ from rfl, inter_empty]
  have hc : ¬ ∃ γ : ℝ → HS 2, (ofHSSurface (HS 2)).IsClosedCausalCurve γ ∧
      range γ ⊆ HS.piece 2 .deSitter := fun ⟨γ, h, _⟩ => not_hasCCC_ofHSSurface_hs2 ⟨γ, h⟩
  refine ⟨⟨hA, hT, hs, hc⟩, fun σ hσ => ?_, dsEndsAt hA hT hs hc⟩
  obtain ⟨⟨z, hz, h, -⟩, z', hz', h', -⟩ := leaf_ends hA hε hT hs hc hσ
  rw [regPiece_ofHSSurface_hs2] at hz hz'
  exact ⟨⟨z, hz, h⟩, z', hz', h'⟩

/-- `leaf_ends_hs2` at `ε = 1` and at `ε = −1`, at the point `[(0, 1, 0)]`. -/
theorem leaf_ends_hs2_instance : ∀ ε ∈ ({1, -1} : Set ℝ),
    (∃ z ∈ HS.piece 2 .bdPlus, FutureEnd (ofHSSurface (HS 2)) ε isoBasePt z) ∧
      ∃ z ∈ HS.piece 2 .bdMinus, PastEnd (ofHSSurface (HS 2)) ε isoBasePt z := by
  have key : ∀ ε : ℝ, ε ^ 2 = 1 →
      (∃ z ∈ HS.piece 2 .bdPlus, FutureEnd (ofHSSurface (HS 2)) ε isoBasePt z) ∧
        ∃ z ∈ HS.piece 2 .bdMinus, PastEnd (ofHSSurface (HS 2)) ε isoBasePt z := fun ε hε => by
    obtain ⟨⟨z, hz, h⟩, z', hz', h'⟩ := (leaf_ends_hs2 hε).2.1 _ isoBasePt_mem
    exact ⟨⟨z, hz.2, h⟩, z', hz'.2, h'⟩
  rintro ε (rfl | rfl)
  · exact key 1 (one_pow 2)
  · exact key (-1) neg_one_sq

section Timelike

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- If every singular point is in `ℍ²(Σ)`, no de Sitter region has a singular point in its closure. -/
theorem closure_inter_sing_of_hyp (hs : A.sing ⊆ A.hypPart true ∪ A.hypPart false) {T : Set M}
    (hT : T ∈ A.dsRegions) : closure T ∩ A.sing = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  have h : ∀ b, x ∉ A.hypPart b := fun b =>
    Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart b).symm.mono_left
      (PhotonSides.dsRegions_subset hT)).closure_left (A.isOpen_hypPart b)) hx.1
  exact (hs hx.2).elim (h true) (h false)

/-- A connected surface with points in `ℍ²₊(Σ)` and in `ℍ²₋(Σ)`, all singular points being in
`ℍ²(Σ)`, has a de Sitter region. -/
theorem dsRegions_nonempty_of_hyp [ConnectedSpace M]
    (hs : A.sing ⊆ A.hypPart true ∪ A.hypPart false)
    (h1 : (A.hypPart true).Nonempty) (h2 : (A.hypPart false).Nonempty) : A.dsRegions.Nonempty := by
  suffices h : A.dsPart.Nonempty by
    obtain ⟨x, hx⟩ := h
    exact ⟨_, x, hx, rfl⟩
  have hne : A.hypPart true ∪ A.hypPart false ≠ univ := fun h => by
    obtain ⟨x, -, hx⟩ := isPreconnected_univ _ _ (A.isOpen_hypPart true) (A.isOpen_hypPart false)
      h.ge (by simpa using h1) (by simpa using h2)
    exact Set.disjoint_left.1 A.disjoint_hypPart hx.1 hx.2
  obtain ⟨x, hx⟩ := (ne_univ_iff_exists_notMem _).1 hne
  obtain ⟨e, he, hxe⟩ := A.exists_chart fun h => hx (hs h)
  have hcl : e x ∈ closure (HS.piece 2 .deSitter) :=
    HS.mem_closure_deSitter_of_notMem_hyp (fun h => hx (Or.inl (Or.inl ⟨e, he, hxe, h⟩)))
      fun h => hx (Or.inr (Or.inl ⟨e, he, hxe, h⟩))
  obtain ⟨σ, hσ, hσd⟩ := mem_closure_iff_nhds.1 hcl _ (e.open_target.mem_nhds (e.map_source hxe))
  exact ⟨e.symm σ, Or.inl ⟨e, he, e.map_target hσ, by rwa [e.right_inv hσ]⟩⟩

end Timelike

/-- **A surface with singular points, both `ε`**: for every cone angle `θ > 0`, the suspension of an
elliptic circle of cone angle `θ` at a point of `ℍ²₊`, a compact singular HS-surface whose singular
points are the two apices, one in `ℍ²₊(Σ)` and one in `ℍ²₋(Σ)`. It has a de Sitter region; every one
satisfies the hypotheses of `leaf_ends`, and the conclusion holds at each of its points. -/
theorem leaf_ends_elliptic {θ : ℝ} (hθ : 0 < θ) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      C.pt ∈ HS.piece 2 .hypPlus ∧ C.coneAngle = θ ∧
      IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ CompactSpace (BiSusp L) ∧
      Δ.suspStructure.sing = {@BiSusp.north L C.nonempty, @BiSusp.south L C.nonempty} ∧
      Δ.suspStructure.dsRegions.Nonempty ∧
      ∀ T ∈ Δ.suspStructure.dsRegions, closure T ∩ Δ.suspStructure.sing = ∅ ∧
        (¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
        DSEndsAt Δ.suspStructure T ∧ ∀ ε : ℝ, ε ^ 2 = 1 → ∀ p ∈ T,
          (∃ z ∈ frontier T ∩ Δ.suspStructure.regPiece .bdPlus,
            FutureEnd Δ.suspStructure ε p z) ∧
          ∃ z ∈ frontier T ∩ Δ.suspStructure.regPiece .bdMinus,
            PastEnd Δ.suspStructure ε p z := by
  obtain ⟨L, _, C, Δ, hpt, hang, hA, hN, hS⟩ := exists_susp_elliptic_hypPart hθ
  haveI := C.nonempty
  have φ := Classical.choice C.isCircle
  haveI := HyphypNonPositive.compactSpace_biSusp φ
  haveI := HyphypNonPositive.connectedSpace_biSusp φ
  have hsing : Δ.suspStructure.sing = {BiSusp.north L, BiSusp.south L} := BiSusp.poles_eq
  have hs : Δ.suspStructure.sing ⊆
      Δ.suspStructure.hypPart true ∪ Δ.suspStructure.hypPart false := by
    rw [hsing]
    rintro x (rfl | rfl)
    · exact Or.inl hN
    · exact Or.inr hS
  have hccc : ¬ Δ.suspStructure.HasCCC :=
    Δ.not_hasCCC_of_timelike (minkQ_lt_zero_of_mem_hypPiece (b := true) hpt)
  refine ⟨L, inferInstance, C, Δ, hpt, hang, hA, inferInstance, hsing,
    dsRegions_nonempty_of_hyp hs ⟨_, hN⟩ ⟨_, hS⟩, fun T hT => ?_⟩
  have h1 := closure_inter_sing_of_hyp hs hT
  have h2 : ¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T :=
    fun ⟨γ, h, _⟩ => hccc ⟨γ, h⟩
  refine ⟨h1, h2, dsEndsAt hA hT h1 h2, fun ε hε p hp => ?_⟩
  obtain ⟨⟨z, hz, h, -⟩, z', hz', h', -⟩ := leaf_ends hA hε hT h1 h2 hp
  exact ⟨⟨z, hz, h⟩, z', hz', h'⟩

/-- A future arc of the torus' cover along the leaf of `e₁`, from `[(s, 1, s)]` to `[(t, 1, t)]`,
`0 < s ≤ t`. -/
theorem hsTorus_isoFutArc {ζ s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    (hsTorusStructure ζ).IsoFutArc 1 (hsTorusLeafPt ζ hs.ne')
      (hsTorusLeafPt ζ (hs.trans_le hst).ne') := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have hb := isoBasePt_mem
  have hleaf : isoLeaf 1 (dsMisnerLeaf s) = isoLeaf 1 isoBasePt :=
    isoLeaf_eq_of_mem hε hb (isoCurve_mem_isoLeaf 1 _ s)
  refine ⟨hsTorusChart ζ (hsTorusLeafPt ζ hs.ne'), hsTorusChart_mem ζ _,
    dsMisnerLeaf_mem_deSitter s,
    fun u => hsTorusLeafPt ζ (lt_max_of_lt_left hs : 0 < max s u).ne', s, t, hst, ?_, ?_, ?_,
    fun u _ => ⟨by rw [hsTorusChart_source]; trivial, ?_⟩, fun u _ u' _ h => ?_⟩
  · exact (Continuous.subtype_mk ((continuous_isoCurve hε hb).comp
      (continuous_const.max continuous_id)) _).continuousOn
  · exact HSTorus.ext (by
      rw [hsTorusLeafPt_val, hsTorusLeafPt_val, max_self])
  · exact HSTorus.ext (by
      rw [hsTorusLeafPt_val, hsTorusLeafPt_val, max_eq_right hst])
  · rw [hsTorusChart_apply, hsTorusChart_apply, hsTorusLeafPt_val, hsTorusLeafPt_val, hleaf]
    exact isoCurve_mem_isoLeaf 1 _ _
  · rw [hsTorusChart_apply, hsTorusChart_apply, hsTorusLeafPt_val, hsTorusLeafPt_val, dsMisnerLeaf,
      dsMisnerLeaf, dsLe_isoCurve_iff hε hb]
    exact max_le_max le_rfl h

/-- On the regular HS-torus two distinct points of `D_I` precede each other along a `1`-leaf. -/
theorem hsTorus_cycle {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ x ∈ orbitMk (Multiplicative ℤ) '' hsTorusWI ζ, ∃ y, x ≠ y ∧
      (hsTorusQuotient hζ).IsoFutLeafRel 1 x y ∧ (hsTorusQuotient hζ).IsoFutLeafRel 1 y x := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have h := isQuotientAction_hsTorus hζ
  have h1 : (1 : ℝ) ≤ Real.exp (ζ / 2) := Real.one_le_exp (by linarith)
  have h2 : Real.exp (ζ / 2) ≤ Real.exp ζ := Real.exp_le_exp.2 (by linarith)
  refine ⟨orbitMk _ (hsTorusLeafPt ζ one_ne_zero), ⟨_, hsTorusLeafPt_mem_WI one_pos, rfl⟩,
    orbitMk _ (hsTorusLeafPt ζ (Real.exp_pos (ζ / 2)).ne'), fun he => ?_,
    IsoFutLeafRel.quotient h hε (Relation.TransGen.single (hsTorus_isoFutArc one_pos h1)), ?_⟩
  · obtain ⟨n, hn⟩ := (orbitMk_hsTorusLeafPt_eq_iff _ _).1 he
    rw [mul_one, Real.exp_eq_exp] at hn
    have h2 : (2 * (n : ℝ) - 1) * ζ = 0 := by linarith
    have h3 : 2 * (n : ℝ) - 1 = 0 := (mul_eq_zero.1 h2).resolve_right hζ.ne'
    have h4 : 2 * n - 1 = 0 := by exact_mod_cast h3
    omega
  · have := IsoFutLeafRel.quotient h hε
      (Relation.TransGen.single (hsTorus_isoFutArc (ζ := ζ) (Real.exp_pos (ζ / 2)) h2))
    have he : orbitMk (Multiplicative ℤ) (hsTorusLeafPt ζ (Real.exp_pos ζ).ne') =
        orbitMk _ (hsTorusLeafPt ζ one_ne_zero) :=
      (orbitMk_hsTorusLeafPt_eq_iff _ _).2 ⟨-1, by rw [← Real.exp_add]; simp⟩
    exact he ▸ this

/-- **The clause « no closed causal curve in `T` » cannot be dropped from `leaf_ends`.** The regular
HS-torus is a compact singular HS-surface with `𝒮 = ∅`, and `T = D_I` one of its de Sitter regions: every
other hypothesis holds; `T` contains a closed causal curve; and at some `p ∈ T` neither the future nor
the past `1`-half-leaf converges to a point. -/
theorem no_ccc_needed_torus {ζ : ℝ} (hζ : 0 < ζ) :
    CompactSpace (Orbits (Multiplicative ℤ) (HSTorus ζ)) ∧
    IsSingularHSSurface (Orbits (Multiplicative ℤ) (HSTorus ζ)) (hsTorusQuotient hζ) ∧
    ∃ T ∈ (hsTorusQuotient hζ).dsRegions, closure T ∩ (hsTorusQuotient hζ).sing = ∅ ∧
      (∃ γ, (hsTorusQuotient hζ).IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧
      ∃ p ∈ T, (∀ z, ¬ FutureEnd (hsTorusQuotient hζ) 1 p z) ∧
        ∀ z, ¬ PastEnd (hsTorusQuotient hζ) 1 p z := by
  obtain ⟨x, hx, y, hne, hxy, hyx⟩ := hsTorus_cycle hζ
  refine ⟨compactSpace_hsTorusOrbits hζ, TorusPillow.isSingularHSSurface_hsTorusQuotient hζ, _,
    by rw [(hsTorusQuotient_dsRegions hζ).1]; exact Or.inl rfl,
    by rw [hsTorusQuotient_sing, inter_empty],
    ⟨_, isClosedCausalCurve_hsTorusLoopI hζ, range_subset_iff.2 hsTorusLoopI_mem⟩, x, hx,
    fun z h => hne (h.eq_of_cycle hxy hyx).symm, fun z h => hne (h.eq_of_cycle hyx hxy).symm⟩

end Instances

end LeafEndsRegular

end GX
