import GX.BBS.HSLabelPair
import GX.BBS.HSRegionFrontier
import GX.BBS.HSPosposClosedLeaves

/-!
# A half-leaf of an isotropic foliation is not trapped in the regular de Sitter part of a causal HS-surface

Research target `T-bbs-leaf-not-trapped` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N63 § 4),
one step of the proof of `bbscor:Lclosed` (`papers/bbs/legacy/labeled/colI_v1.tex` l.2041–2053).
**No label is marked**: `bbscor:Lclosed` claims much more (SCOPE (a)). 0 `sorry`, standard axioms only.

> By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: (l.2044)
>
> For every leaf $L$ of $\cF_{1}$ or  $\cF_{2}$, oriented by its time orientation, the $\alpha$-limit set
> (resp. $\omega$-limit set) of $L$ is either empty or a past (resp. future) BTZ-like singularity.
> (l.2048–2049)

The paper's argument is Poincaré–Bendixson. The one here is another: the leaves of the other isotropic
foliation are transversals on which the time orientation is a causal order, so a return of a half-leaf
to a transversal closes up into a closed causal curve. It uses no planarity, no index and no Jordan
curve.

## Main declarations

* **The theorem**, `ε² = 1`, `A` a singular HS-structure on any topological space:
  `hasCCC_of_isCompact_stable_future` (a non-empty compact `K ⊆ A.regDeSitter` with `x ∈ K`,
  `A.IsoFutLeafRel ε x y ⇒ y ∈ K` gives `A.HasCCC`) and `hasCCC_of_isCompact_stable_past` (the same
  with `A.IsoFutLeafRel ε y x`).
* **The corollary** `closure_halfLeaf_meets`: `M` compact, `¬ A.HasCCC`, `x ∈ A.regDeSitter`: the
  closure of `{y | A.IsoFutLeafRel ε x y}` meets `A.photonPart ∪ A.sing`, and so does that of
  `{y | A.IsoFutLeafRel ε y x}`. With the compactness of the closure of the half-leaf only:
  `closure_future_meets_of_isCompact`, `closure_past_meets_of_isCompact`.
* **Where the CCC is.** `exists_ccc_subset_of_stable_future`, `exists_ccc_subset_of_stable_past`: in any
  open `U ⊇ K` there is one. Hence `closure_halfLeaf_meets_of_region`, the corollary with l.2044's
  hypothesis: no CCC contained in the de Sitter region `T` of `x`.
* **Tools.** `exists_recurrent` (Zorn: a recurrent point in a compact stable set, for any transitive
  relation, reflexive on `K`, whose stable sets have stable closures), `exists_loop` (recurrence through a flow box gives
  a loop); in `dS²`, `continuous_isoCurve_uncurry` (the leaf curve is continuous in the origin and
  the parameter) and `exists_meet` (the `ε`-leaf of `σ` meets the `(−ε)`-leaf of `σ′` at parameters
  continuous in `σ`, by the label homeomorphism of `GX.BBS.HSLabelPair`); on `A`, `flow_near` (leaf
  arcs vary continuously with their origin), `mem_closure_of_isoFutLeafRel` and `…_past` (the closure
  of a stable set is stable), `exists_flowBox`.
* **The antipodal structure** `antipodal A` (the charts of `A` followed by `σ ↦ −σ`): it exchanges
  `ε` and `−ε` and reverses the orientation of the leaves (`isoFutLeafRel_antipodal_iff`); used only
  for the instance at `ε = −1`.
* **Instances.** Theorem, future and past: `compact_stable_one_instance` (`ε = 1`: a compact `1`-leaf of
  the surgered surface at `ζ = 1`, `λ = 1`), `compact_stable_neg_one_instance` (`ε = −1`: a compact
  `1`-leaf of that surface, for its antipodal structure), `hasCCC_one_instance`. Corollary, both `ε`:
  `closure_halfLeaf_meets_hs2`, `closure_halfLeaf_meets_hs2_instance` (`HS²`); with a region,
  `closure_halfLeaf_meets_of_region_hs2_instance`.
  `hypotheses_needed_hs2`: `HS²` has no CCC; `K = HS²` satisfies every hypothesis of the two theorems
  but `K ⊆ A.regDeSitter`, and `K = dS²` every one but compactness.

## Hypothesis checklist

| roadmap (T-bbs-leaf-not-trapped) / l.2044 | here |
|---|---|
| `M` Hausdorff | ⚠ weakened: not assumed, in the theorem nor in the corollary (the minimal set is taken among the subsets closed in `K`) |
| `ε² = 1` | ✓ carried |
| `K` compact, non-empty, `K ⊆ A.regDeSitter` | ✓ carried |
| `K` stable under `A.IsoFutLeafRel ε`; the same for the past | ✓ carried, two theorems |
| corollary: `M` compact | ✓ carried in `closure_halfLeaf_meets`; ⚠ weakened to the compactness of the closure of the half-leaf in the two theorems before it |
| corollary: `¬ A.HasCCC` | ✓ carried |
| « By assumption, $T$ contains no CCC » (l.2044) | ✓ carried for a region `T` in `closure_halfLeaf_meets_of_region`, on a compact locally connected `M` (a closed surface is locally connected) |
| corollary: `x ∈ A.regDeSitter` | ✓ carried |

## SCOPE (disclosed)

* **(a) Not `bbscor:Lclosed`.** The corollary gives one point of the closure in `𝒫(Σ) ∪ 𝒮`, and says
  nothing else about where the half-leaf goes. Not here: that this point is the only limit point; its
  type (a BTZ-like singularity, a photon on a circle or an extreme BTZ-like singularity, l.2049–2052);
  its sign (past for the `α`-limit set, future for the `ω`-limit set). The closure is taken in `Σ`; the
  limit sets of l.2042–2043, sets of points of `T`, are not defined here.
* **(b) Leaves of the regular part.** `A.IsoFutLeafRel ε` relates regular de Sitter points. The paper
  extends the foliations to the space-like singularities, of degree `2` (l.2027–2028). A leaf through
  such a point is not treated: the singular point that the corollary finds may be a space-like one of
  degree `2`, through which the paper continues the leaf (which half-leaves end there:
  `GX.ApexFlowBox.apex_flowBox`; the theorem for the continued leaves:
  `GX.LeafExtended.hasCCC_or_closedExtLeaf`).
* **(c) The CCC.** It is a CCC of `A` (`GX.SingularHSStructure.HasCCC`), hence lies in `A.regDeSitter`
  (`mem_regDeSitter_of_isClosedCausalCurve`). It may use arcs of both foliations; it is not claimed to
  be a leaf, nor to lie in `K`, only in a given neighbourhood of `K`.
* **(d)** Positivity and `GX.IsSingularHSSurface` are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict
`GX.BBS.HSLabelPair`, `GX.BBS.HSRegionFrontier` and `GX.BBS.HSPosposClosedLeaves`; lean-causal only
through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX

namespace LeafNotTrapped

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. A recurrent point in a compact stable set -/

section Recurrence

variable {X : Type*} [TopologicalSpace X] {R P : X → X → Prop} {K : Set X}

/-- **A recurrent point.** `R` is a transitive relation, reflexive on a non-empty compact set `K`
stable under `R` (`x ∈ K`, `R x y` give `y ∈ K`), and the closure of a stable set is stable at the
points of `K`. Then some `z ∈ K` is in the closure of `{w | R y w}` for every `y` with `R z y`.
Proof: Zorn on the non-empty stable subsets of `K` that are closed in `K`. No separation of `X`. -/
theorem exists_recurrent (hK : IsCompact K) (hne : K.Nonempty) (hrefl : ∀ x ∈ K, R x x)
    (htr : ∀ {x y z}, R x y → R y z → R x z) (hst : ∀ x ∈ K, ∀ y, R x y → y ∈ K)
    (hcl : ∀ S : Set X, (∀ x ∈ S, ∀ y, R x y → y ∈ S) →
      ∀ x ∈ K, x ∈ closure S → ∀ y, R x y → y ∈ closure S) :
    ∃ z ∈ K, ∀ y, R z y → z ∈ closure {w | R y w} := by
  set 𝒮 : Set (Set X) := {V | V ⊆ K ∧ V.Nonempty ∧ K ∩ closure V ⊆ V ∧
    ∀ x ∈ V, ∀ y, R x y → y ∈ V} with h𝒮
  have hK𝒮 : K ∈ 𝒮 := ⟨Subset.rfl, hne, inter_subset_left, hst⟩
  obtain ⟨V, hV⟩ : ∃ V, Minimal (· ∈ 𝒮) V := by
    refine zorn_superset 𝒮 fun c hc hchain => ?_
    rcases c.eq_empty_or_nonempty with rfl | ⟨V₀, hV₀⟩
    · exact ⟨K, hK𝒮, fun s hs => absurd hs (notMem_empty s)⟩
    haveI : Nonempty c := ⟨⟨V₀, hV₀⟩⟩
    have hdir : Directed (· ⊇ ·) fun V : c => (V : Set X) := fun V W => by
      rcases hchain.total V.2 W.2 with h | h
      · exact ⟨V, Subset.rfl, h⟩
      · exact ⟨W, h, Subset.rfl⟩
    obtain ⟨x, hxK, hx⟩ := hK.inter_iInter_nonempty (fun V : c => closure (V : Set X))
      (fun _ => isClosed_closure) fun u => by
        obtain ⟨V, hV⟩ := hdir.finset_le u
        obtain ⟨x, hx⟩ := (hc V.2).2.1
        exact ⟨x, (hc V.2).1 hx, mem_iInter₂.2 fun i hi => subset_closure (hV i hi hx)⟩
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hV₀).trans (hc hV₀).1, ⟨x, fun V hV => ?_⟩, ?_, ?_⟩,
      fun s hs => sInter_subset_of_mem hs⟩
    · exact (hc hV).2.2.1 ⟨hxK, mem_iInter.1 hx ⟨V, hV⟩⟩
    · exact fun y hy V hV =>
        (hc hV).2.2.1 ⟨hy.1, closure_mono (sInter_subset_of_mem hV) hy.2⟩
    · exact fun y hy t hyt V hV => (hc hV).2.2.2 y (hy V hV) t hyt
  obtain ⟨hVK, ⟨z, hz⟩, hVcl, hVst⟩ := hV.prop
  refine ⟨z, hVK hz, fun y hzy => ?_⟩
  have hy : y ∈ V := hVst z hz y hzy
  have hsub : {w | R y w} ⊆ V := fun w hw => hVst y hy w hw
  have hmem : K ∩ closure {w | R y w} ∈ 𝒮 := by
    refine ⟨inter_subset_left, ⟨y, hVK hy, subset_closure (hrefl y (hVK hy))⟩, ?_, ?_⟩
    · exact fun x hx => ⟨hx.1, closure_minimal inter_subset_right isClosed_closure hx.2⟩
    · exact fun x hx t hxt => ⟨hst x hx.1 t hxt,
        hcl _ (fun a ha b hab => htr ha hab) x hx.1 hx.2 t hxt⟩
  exact (hV.le_of_le hmem (fun x hx => hVcl ⟨hx.1, closure_mono hsub hx.2⟩) hz).2

/-- **Recurrence through a flow box gives a loop.** `z` is a recurrent point for `R ≤ P`, `N` a
neighbourhood of `z`, `y ↦ w y` goes along `R` from the points of `N` to a transversal ordered by `P`,
with parameter `q`. Then `P a b` and `P b a` for some `a ≠ b`. -/
theorem exists_loop (hRP : ∀ {x y}, R x y → P x y) (htr : ∀ {x y z}, R x y → R y z → R x z)
    {z : X}
    (hz : ∀ y, R z y → z ∈ closure {w | R y w}) {N : Set X} (hN : N ∈ 𝓝 z) {w : X → X} {q : X → ℝ}
    (hq : ContinuousAt q z) (hne : ∀ y ∈ N, y ≠ w z) (hw : ∀ y ∈ N, R y (w y))
    (hτ : ∀ y₁ ∈ N, ∀ y₂ ∈ N, q y₁ ≤ q y₂ → P (w y₁) (w y₂))
    (hinj : ∀ y₁ ∈ N, ∀ y₂ ∈ N, w y₁ = w y₂ ↔ q y₁ = q y₂) :
    ∃ a b, a ≠ b ∧ P a b ∧ P b a := by
  have hzN : z ∈ N := mem_of_mem_nhds hN
  obtain ⟨y, hyN, hy⟩ := mem_closure_iff_nhds.1 (hz (w z) (hw z hzN)) N hN
  have hyw : R (w z) (w y) := htr hy (hw y hyN)
  rcases lt_trichotomy (q y) (q z) with h | h | h
  · -- the return is before `z'` on the transversal
    exact ⟨w z, w y, fun he => h.ne' ((hinj z hzN y hyN).1 he), hRP hyw, hτ y hyN z hzN h.le⟩
  · -- the return is `z'` itself
    have he : w y = w z := (hinj y hyN z hzN).2 h
    exact ⟨w z, y, (hne y hyN).symm, hRP hy, he ▸ hRP (hw y hyN)⟩
  · -- the return is after `z'`: return once more, closer to `z'`
    have hlt : {t | q t < q y} ∈ 𝓝 z := hq.eventually (gt_mem_nhds h)
    obtain ⟨t, ⟨htN, htq⟩, ht⟩ := mem_closure_iff_nhds.1
      (hz (w y) (htr (hw z hzN) hyw)) _ (inter_mem hN hlt)
    exact ⟨w y, w t, fun he => (ne_of_lt htq) ((hinj y hyN t htN).1 he).symm,
      hRP (htr ht (hw t htN)), hτ t htN y hyN (le_of_lt htq)⟩

end Recurrence

/-! ## 2. The flow box in `dS²` -/

section Model

variable {ε : ℝ}

theorem add_smul_isoDir_ne_zero (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    (σ : 𝕄) + s • isoDir ε (σ : 𝕄) ≠ 0 := by
  have hq := minkQ_pos_of_mem_deSitter hσ
  have hw := minkQ_add_smul_of_isIsoNull (isIsoNull_isoDir hε hq) s
  intro h
  rw [h, Causal.Flat.minkQ_zero] at hw
  linarith

theorem continuous_isoDir_deSitter (hε : ε ^ 2 = 1) :
    Continuous fun σ : HS.piece 2 .deSitter => isoDir ε ((σ : HS 2) : 𝕄) := by
  have h := continuous_subtype_val.comp (continuousOn_iff_continuous_restrict.1
    (continuousOn_isoField hε))
  refine h.congr fun σ => ?_
  exact coe_isoField' hε (mem_closedDS_of_mem_deSitter σ.2)

/-- **`(σ, s) ↦ isoCurve ε σ s` is continuous on `dS² × ℝ`.** -/
theorem continuous_isoCurve_uncurry (hε : ε ^ 2 = 1) :
    Continuous fun p : HS.piece 2 .deSitter × ℝ => isoCurve ε (p.1 : HS 2) p.2 := by
  rw [continuous_induced_rng]
  have hv : Continuous fun p : HS.piece 2 .deSitter × ℝ =>
      ((p.1 : HS 2) : 𝕄) + p.2 • isoDir ε ((p.1 : HS 2) : 𝕄) :=
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).add
      (continuous_snd.smul ((continuous_isoDir_deSitter hε).comp continuous_fst))
  have h := (hv.norm.inv₀ fun p => norm_ne_zero_iff.2
    (add_smul_isoDir_ne_zero hε p.1.2 p.2)).smul hv
  refine h.congr fun p => ?_
  exact (coe_rayNormalize _ (add_smul_isoDir_ne_zero hε p.1.2 p.2)).symm

/-- `(σ, τ) ↦ isoParam σ τ` is continuous on `dS² × dS²`. -/
theorem continuous_isoParam_uncurry : Continuous fun p : HS.piece 2 .deSitter × HS.piece 2 .deSitter =>
    isoParam (p.1 : HS 2) (p.2 : HS 2) := by
  have h1 : Continuous fun p : HS.piece 2 .deSitter × HS.piece 2 .deSitter => ((p.1 : HS 2) : 𝕄) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun τ : HS.piece 2 .deSitter => dsHat (τ : HS 2) :=
    continuous_iff_continuousAt.2 fun τ =>
      (continuousAt_dsHat τ.2).comp continuous_subtype_val.continuousAt
  exact ((Real.continuous_sqrt.comp (Causal.Flat.continuous_minkQ.comp h1)).mul
    (continuous_fst.comp (h2.comp continuous_snd))).sub (continuous_fst.comp h1)

/-- **The flow box of `dS²`.** Let `σ′` be the point of parameter `δ` on the `ε`-leaf of `σ₀`. Near
`σ₀`, the `ε`-leaf of `σ` meets the `(−ε)`-leaf of `σ′` at a point of parameter `p σ` on the first and
`q σ` on the second, with `p`, `q` continuous at `σ₀`, `p σ₀ = δ`, `q σ₀ = 0`. -/
theorem exists_meet (hε : ε ^ 2 = 1) (σ₀ : HS.piece 2 .deSitter) (δ : ℝ) :
    ∃ p q : HS.piece 2 .deSitter → ℝ, ContinuousAt p σ₀ ∧ p σ₀ = δ ∧ ContinuousAt q σ₀ ∧ q σ₀ = 0 ∧
      ∀ᶠ σ : HS.piece 2 .deSitter in 𝓝 σ₀,
        isoCurve ε (σ : HS 2) (p σ) = isoCurve (-ε) (isoCurve ε (σ₀ : HS 2) δ) (q σ) := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  set σ' : HS.piece 2 .deSitter := isoCurvePt hε σ₀ δ with hσ'
  set g : ℝ → HS.piece 2 .bdPlus := fun s => dsLabel (-ε) hε' (isoCurvePt hε' σ' s) with hg
  have hgo : IsOpenEmbedding g :=
    (isOpen_compl_singleton.isOpenEmbedding_subtypeVal).comp (otherLabelHomeo hε' σ').isOpenEmbedding
  set h := hgo.toOpenPartialHomeomorph g with hh
  set ℓ : HS.piece 2 .deSitter → HS.piece 2 .bdPlus := dsLabel (-ε) hε' with hℓ
  have hz : isoCurvePt hε' σ' 0 = σ' := Subtype.ext (isoCurve_zero (-ε) (σ' : HS 2))
  have h0 : ℓ σ₀ = g 0 := by
    show _ = dsLabel (-ε) hε' (isoCurvePt hε' σ' 0)
    rw [hz]
    exact (dsLabel_neg_isoCurvePt hε σ₀ δ).symm
  have hℓc : ContinuousAt ℓ σ₀ := (continuous_dsLabel hε').continuousAt
  have hsymm : ∀ s, h.symm (g s) = s := fun s => h.left_inv (mem_univ s)
  have htgt : ℓ σ₀ ∈ h.target := by rw [h0]; exact h.map_source (mem_univ 0)
  set q : HS.piece 2 .deSitter → ℝ := fun σ => h.symm (ℓ σ) with hq
  have hqc : ContinuousAt q σ₀ := ContinuousAt.comp (h.continuousAt_symm htgt) hℓc
  have hq0 : q σ₀ = 0 := by show h.symm (ℓ σ₀) = 0; rw [h0, hsymm]
  have hwc : ContinuousAt (fun σ => isoCurvePt hε' σ' (q σ)) σ₀ :=
    ContinuousAt.comp (g := fun s => isoCurvePt hε' σ' s)
      ((continuous_isoCurve hε' σ'.2).subtype_mk _).continuousAt hqc
  refine ⟨fun σ => isoParam (σ : HS 2) (isoCurvePt hε' σ' (q σ) : HS 2), q, ?_, ?_, hqc, hq0, ?_⟩
  · exact ContinuousAt.comp (f := fun σ => (σ, isoCurvePt hε' σ' (q σ)))
      continuous_isoParam_uncurry.continuousAt (continuousAt_id.prodMk hwc)
  · simp only
    rw [hq0, hz]
    exact isoParam_isoCurve hε σ₀.2 δ
  · filter_upwards [hℓc.preimage_mem_nhds (h.open_target.mem_nhds htgt)] with σ hσ
    have h1 : g (q σ) = ℓ σ := h.right_inv hσ
    exact isoCurve_isoParam hε σ.2 ((mem_isoLeaf_iff_dsLabel hε σ (isoCurvePt hε' σ' (q σ))).2 h1)

end Model

/-! ## 3. Leaf arcs of a singular HS-surface depend continuously on their origin -/

section Arcs

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y z : M}
  {e : OpenPartialHomeomorph M (HS 2)}

/-- A segment of a leaf inside the target of a chart is a future arc. -/
theorem isoFutArc_of_isoCurve (hε : ε ^ 2 = 1) (he : e ∈ A.atlas) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) {a b : ℝ} (hab : a ≤ b)
    (ht : ∀ s ∈ Icc a b, isoCurve ε σ s ∈ e.target) :
    A.IsoFutArc ε (e.symm (isoCurve ε σ a)) (e.symm (isoCurve ε σ b)) := by
  have hea : e (e.symm (isoCurve ε σ a)) = isoCurve ε σ a := e.right_inv (ht a ⟨le_rfl, hab⟩)
  refine ⟨e, he, ?_, fun t => e.symm (isoCurve ε σ t), a, b, hab, ?_, rfl, rfl,
    fun t htI => ⟨e.map_target (ht t htI), ?_⟩, fun t htI t' ht'I htt => ?_⟩
  · rw [hea]; exact isoCurve_mem_deSitter hε hσ a
  · exact e.continuousOn_symm.comp (continuous_isoCurve hε hσ).continuousOn ht
  · rw [e.right_inv (ht t htI), hea, isoLeaf_eq_of_mem hε hσ (isoCurve_mem_isoLeaf ε σ a)]
    exact isoCurve_mem_isoLeaf ε σ t
  · simp only
    rw [e.right_inv (ht t htI), e.right_inv (ht t' ht'I)]
    exact (dsLe_isoCurve_iff hε hσ).2 htt

/-- The reading of `e` with values in `dS²`, near a point read in `dS²`. -/
theorem exists_reading (hxe : x ∈ e.source) (hxd : e x ∈ HS.piece 2 .deSitter) :
    ∃ d : M → HS.piece 2 .deSitter, ContinuousAt d x ∧ (d x : HS 2) = e x ∧
      ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ (d y : HS 2) = e y := by
  classical
  have hev : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ e y ∈ HS.piece 2 .deSitter :=
    (show ∀ᶠ y in 𝓝 x, y ∈ e.source from e.open_source.mem_nhds hxe).and
      ((e.continuousAt hxe).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hxd))
  set d : M → HS.piece 2 .deSitter := fun y =>
    if h : e y ∈ HS.piece 2 .deSitter then ⟨e y, h⟩ else ⟨e x, hxd⟩ with hd
  have hdy : ∀ y, e y ∈ HS.piece 2 .deSitter → (d y : HS 2) = e y := fun y h => by
    simp only [hd, dif_pos h]
  refine ⟨d, ?_, hdy x hxd, hev.mono fun y hy => ⟨hy.1, hdy y hy.2⟩⟩
  rw [IsInducing.subtypeVal.continuousAt_iff]
  exact (e.continuousAt hxe).congr (hev.mono fun y hy => (hdy y hy.2).symm)

/-- **Leaf arcs vary continuously.** If the segment of the `ε`-leaf of `e x` of parameters between
`0` and `p x` lies in the target of `e`, then the point of parameter `p y` on the leaf of `e y`, read
back in `M`, is continuous in `y` at `x`, and for `y` near `x` a future arc joins `y` to it if
`0 ≤ p y`, and joins it to `y` if `p y ≤ 0`. -/
theorem flow_near (hε : ε ^ 2 = 1) (he : e ∈ A.atlas) (hxe : x ∈ e.source)
    (hxd : e x ∈ HS.piece 2 .deSitter) {p : M → ℝ} (hp : ContinuousAt p x)
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e x) (t * p x) ∈ e.target) :
    ContinuousAt (fun y => e.symm (isoCurve ε (e y) (p y))) x ∧
      ∀ᶠ y in 𝓝 x, (0 ≤ p y → A.IsoFutArc ε y (e.symm (isoCurve ε (e y) (p y)))) ∧
        (p y ≤ 0 → A.IsoFutArc ε (e.symm (isoCurve ε (e y) (p y))) y) := by
  obtain ⟨d, hdc, hdx, hd⟩ := exists_reading hxe hxd
  have hjoint : ∀ t : ℝ, ContinuousAt
      (fun u : M × ℝ => isoCurve ε (d u.1 : HS 2) (u.2 * p u.1)) (x, t) := fun t => by
    have h1 : ContinuousAt (fun u : M × ℝ => d u.1) (x, t) :=
      ContinuousAt.comp (f := Prod.fst) (x := (x, t)) hdc continuousAt_fst
    have h2 : ContinuousAt (fun u : M × ℝ => p u.1) (x, t) :=
      ContinuousAt.comp (f := Prod.fst) (x := (x, t)) hp continuousAt_fst
    exact ContinuousAt.comp (g := fun v : HS.piece 2 .deSitter × ℝ => isoCurve ε (v.1 : HS 2) v.2)
      (f := fun u : M × ℝ => (d u.1, u.2 * p u.1))
      (continuous_isoCurve_uncurry hε).continuousAt (h1.prodMk (continuousAt_snd.mul h2))
  have htube : ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (d y : HS 2) (t * p y) ∈ e.target := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
    refine (hjoint t).preimage_mem_nhds (e.open_target.mem_nhds ?_)
    show isoCurve ε (d x : HS 2) (t * p x) ∈ e.target
    rw [hdx]; exact hseg t ht
  constructor
  · have h1 : ContinuousAt (fun y => isoCurve ε (d y : HS 2) (p y)) x := by
      have := ContinuousAt.comp (f := fun y : M => (y, (1 : ℝ))) (x := x) (hjoint 1)
        (continuousAt_id.prodMk continuousAt_const)
      simpa [Function.comp_def] using this
    have h2 : isoCurve ε (d x : HS 2) (p x) ∈ e.target := by
      have := hseg 1 ⟨zero_le_one, le_rfl⟩
      rwa [one_mul, ← hdx] at this
    refine (ContinuousAt.comp (g := e.symm) (f := fun y => isoCurve ε (d y : HS 2) (p y)) (x := x)
      (e.continuousAt_symm h2) h1).congr ?_
    filter_upwards [hd] with y hy
    simp only [Function.comp_apply, hy.2]
  · filter_upwards [hd, htube] with y hy ht
    have hyd : e y ∈ HS.piece 2 .deSitter := hy.2 ▸ (d y).2
    rw [hy.2] at ht
    have hy0 : e.symm (isoCurve ε (e y) 0) = y := by rw [isoCurve_zero, e.left_inv hy.1]
    have hT : ∀ s, s ∈ uIcc 0 (p y) → isoCurve ε (e y) s ∈ e.target := fun s hs => by
      rcases eq_or_ne (p y) 0 with h0 | h0
      · rw [h0, uIcc_self, mem_singleton_iff] at hs
        have := ht 0 ⟨le_rfl, zero_le_one⟩
        rwa [zero_mul, ← hs] at this
      · have := ht (s / p y) ?_
        · rwa [div_mul_cancel₀ _ h0] at this
        · rcases lt_or_gt_of_ne h0 with h | h
          · rw [uIcc_of_ge h.le] at hs
            exact ⟨div_nonneg_of_nonpos hs.2 h.le, (div_le_one_of_neg h).2 hs.1⟩
          · rw [uIcc_of_le h.le] at hs
            exact ⟨div_nonneg hs.1 h.le, (div_le_one h).2 hs.2⟩
    constructor
    · intro h
      have := isoFutArc_of_isoCurve hε he hyd h fun s hs => hT s (by rwa [uIcc_of_le h])
      rwa [hy0] at this
    · intro h
      have := isoFutArc_of_isoCurve hε he hyd h fun s hs => hT s (by rwa [uIcc_of_ge h])
      rwa [hy0] at this

/-- A future arc, read from its origin. -/
theorem read_from_start (hε : ε ^ 2 = 1) (h : A.IsoFutArc ε x y) :
    ∃ e ∈ A.atlas, x ∈ e.source ∧ e x ∈ HS.piece 2 .deSitter ∧ ∃ L : ℝ, 0 ≤ L ∧
      (∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e x) (t * L) ∈ e.target) ∧
        e.symm (isoCurve ε (e x) L) = y := by
  obtain ⟨e, σ, L, ⟨he, hσ, hL, ht⟩, hx, hy⟩ := h.exists_isoStdArc hε
  rw [isoCurve_zero] at hx
  have hσt : σ ∈ e.target := by
    have := ht 0 ⟨le_rfl, hL⟩
    rwa [isoCurve_zero] at this
  have hex : e x = σ := by rw [← hx, e.right_inv hσt]
  refine ⟨e, he, hx ▸ e.map_target hσt, hex ▸ hσ, L, hL, fun t h => ?_, hex ▸ hy⟩
  rw [hex]
  exact ht _ ⟨mul_nonneg h.1 hL, by nlinarith [h.2]⟩

/-- A future arc, read from its end. -/
theorem read_from_end (hε : ε ^ 2 = 1) (h : A.IsoFutArc ε y x) :
    ∃ e ∈ A.atlas, x ∈ e.source ∧ e x ∈ HS.piece 2 .deSitter ∧ ∃ L : ℝ, L ≤ 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e x) (t * L) ∈ e.target) ∧
        e.symm (isoCurve ε (e x) L) = y := by
  obtain ⟨e, σ, L, ⟨he, hσ, hL, ht⟩, hy, hx⟩ := h.exists_isoStdArc hε
  rw [isoCurve_zero] at hy
  set τ := isoCurve ε σ L with hτ
  have hτt : τ ∈ e.target := ht L ⟨hL, le_rfl⟩
  have hex : e x = τ := by rw [← hx, e.right_inv hτt]
  have hτd : τ ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hσ L
  have hτl : τ ∈ isoLeaf ε σ := isoCurve_mem_isoLeaf ε σ L
  have hleaf : isoLeaf ε τ = isoLeaf ε σ := isoLeaf_eq_of_mem hε hσ hτl
  have hστ : σ ∈ isoLeaf ε τ := hleaf ▸ mem_isoLeaf_self ε σ
  set K := isoParam τ σ with hK
  have hKσ : isoCurve ε τ K = σ := isoCurve_isoParam hε hτd hστ
  have hle : DSLe σ τ := by
    have := (dsLe_isoCurve_iff hε hσ).2 hL
    rwa [isoCurve_zero] at this
  have hK0 : K ≤ 0 := by
    rw [← dsLe_isoCurve_iff hε hτd, hKσ, isoCurve_zero]; exact hle
  refine ⟨e, he, hx ▸ e.map_target hτt, hex ▸ hτd, K, hK0, fun t h => ?_, ?_⟩
  · rw [hex]
    have h1 : DSLe σ (isoCurve ε τ (t * K)) := by
      have := (dsLe_isoCurve_iff hε hτd).2 (show K ≤ t * K by nlinarith [h.2])
      rwa [hKσ] at this
    have h2 : DSLe (isoCurve ε τ (t * K)) τ := by
      have := (dsLe_isoCurve_iff hε hτd).2 (show t * K ≤ 0 by nlinarith [h.1])
      rwa [isoCurve_zero] at this
    have hρ : isoCurve ε τ (t * K) ∈ isoLeaf ε σ := hleaf ▸ isoCurve_mem_isoLeaf ε τ _
    rw [← isoCurve_isoParam hε hσ hρ] at h1 h2 ⊢
    refine ht _ ⟨?_, (dsLe_isoCurve_iff hε hσ).1 h2⟩
    rw [← dsLe_isoCurve_iff hε hσ, isoCurve_zero]
    exact h1
  · rw [hex, hKσ, hy]

/-- **The closure of a set stable under the future `ε`-leaves is stable.** -/
theorem mem_closure_of_isoFutLeafRel (hε : ε ^ 2 = 1) {S : Set M}
    (hS : ∀ x ∈ S, ∀ y, A.IsoFutLeafRel ε x y → y ∈ S) (hx : x ∈ closure S)
    (h : A.IsoFutLeafRel ε x y) : y ∈ closure S := by
  have step : ∀ {x y}, x ∈ closure S → A.IsoFutArc ε x y → y ∈ closure S := by
    intro x y hx h
    obtain ⟨e, he, hxe, hxd, L, hL, hseg, rfl⟩ := read_from_start hε h
    obtain ⟨hc, hev⟩ := flow_near hε he hxe hxd (p := fun _ => L) continuousAt_const hseg
    refine mem_closure_iff_frequently.2 (hc.tendsto.frequently ?_)
    refine (mem_closure_iff_frequently.1 hx).mp (hev.mono fun u hu huS => ?_)
    exact hS u huS _ (Relation.TransGen.single (hu.1 hL))
  induction h with
  | single h => exact step hx h
  | tail _ h ih => exact step ih h

/-- **The closure of a set stable under the past `ε`-leaves is stable.** -/
theorem mem_closure_of_isoFutLeafRel_past (hε : ε ^ 2 = 1) {S : Set M}
    (hS : ∀ x ∈ S, ∀ y, A.IsoFutLeafRel ε y x → y ∈ S) (hx : x ∈ closure S)
    (h : A.IsoFutLeafRel ε y x) : y ∈ closure S := by
  have step : ∀ {x y}, x ∈ closure S → A.IsoFutArc ε y x → y ∈ closure S := by
    intro x y hx h
    obtain ⟨e, he, hxe, hxd, L, hL, hseg, rfl⟩ := read_from_end hε h
    obtain ⟨hc, hev⟩ := flow_near hε he hxe hxd (p := fun _ => L) continuousAt_const hseg
    refine mem_closure_iff_frequently.2 (hc.tendsto.frequently ?_)
    refine (mem_closure_iff_frequently.1 hx).mp (hev.mono fun u hu huS => ?_)
    exact hS u huS _ (Relation.TransGen.single (hu.2 hL))
  induction h using Relation.TransGen.head_induction_on with
  | single h => exact step hx h
  | head h _ ih => exact step ih h

/-- **The flow box at a regular de Sitter point `z`**, for each small `δ ≠ 0`: a neighbourhood `N` of
`z`, with `w z ∉ N`, a map `w`, and a function `q` continuous at `z`. For `y ∈ N`, a future `ε`-arc joins
`y` to `w y` if `δ > 0`, and `w y` to `y` if `δ < 0`. For `y₁, y₂ ∈ N` with `q y₁ ≤ q y₂`, a future
`(−ε)`-arc joins `w y₁` to `w y₂`; and `w y₁ = w y₂` iff `q y₁ = q y₂`. (`w y` is the point of
parameter `q y` on the `(−ε)`-leaf, in a chart, of the point of parameter `δ` on the `ε`-leaf of
`z`.) -/
theorem exists_flowBox (hε : ε ^ 2 = 1) (hz : z ∈ A.regDeSitter) :
    ∀ᶠ δ in 𝓝 (0 : ℝ), δ ≠ 0 → ∃ (w : M → M) (q : M → ℝ), ContinuousAt q z ∧ ∃ N ∈ 𝓝 z,
      (∀ y ∈ N, y ≠ w z) ∧
      (∀ y ∈ N, (0 < δ → A.IsoFutArc ε y (w y)) ∧ (δ < 0 → A.IsoFutArc ε (w y) y)) ∧
      (∀ y₁ ∈ N, ∀ y₂ ∈ N, q y₁ ≤ q y₂ → A.IsoFutArc (-ε) (w y₁) (w y₂)) ∧
      ∀ y₁ ∈ N, ∀ y₂ ∈ N, w y₁ = w y₂ ↔ q y₁ = q y₂ := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  obtain ⟨e, he, hze, hzd⟩ := hz
  have hseg : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve ε (e z) s ∈ e.target := by
    refine (continuous_isoCurve hε hzd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact e.map_source hze
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hseg
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with δ hδ hδ0
  have hδ' : |δ| < r := by simpa [Real.dist_eq] using hδ
  have hseg' : ∀ t ∈ Icc (0 : ℝ) 1, isoCurve ε (e z) (t * δ) ∈ e.target := fun t ht => by
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
    nlinarith [abs_nonneg δ, ht.2]
  obtain ⟨d, hdc, hdz, hd⟩ := exists_reading hze hzd
  obtain ⟨p, q, hp, hp0, hq, hq0, hpq⟩ := exists_meet hε (d z) δ
  rw [hdz] at hpq
  set σ' := isoCurve ε (e z) δ with hσ'
  have hσ'd : σ' ∈ HS.piece 2 .deSitter := isoCurve_mem_deSitter hε hzd δ
  have hσ't : σ' ∈ e.target := by
    have := hseg' 1 ⟨zero_le_one, le_rfl⟩
    rwa [one_mul] at this
  have hτ : ∀ᶠ s in 𝓝 (0 : ℝ), isoCurve (-ε) σ' s ∈ e.target := by
    refine (continuous_isoCurve hε' hσ'd).continuousAt.preimage_mem_nhds (e.open_target.mem_nhds ?_)
    rw [isoCurve_zero]; exact hσ't
  obtain ⟨r', hr', hball'⟩ := Metric.eventually_nhds_iff.1 hτ
  have hqd : ContinuousAt (fun y => q (d y)) z := ContinuousAt.comp hq hdc
  have hpd : ContinuousAt (fun y => p (d y)) z := ContinuousAt.comp hp hdc
  have hqr : ∀ᶠ y in 𝓝 z, |q (d y)| < r' := by
    have : ∀ᶠ y in 𝓝 z, q (d y) ∈ Metric.ball (0 : ℝ) r' :=
      hqd.eventually (by simp only [hq0]; exact Metric.ball_mem_nhds 0 hr')
    simpa [Real.dist_eq] using this
  have hneσ : ∀ᶠ y in 𝓝 z, e y ≠ σ' := by
    refine (e.continuousAt hze).eventually (isOpen_ne.mem_nhds fun h => hδ0 ?_)
    exact (isoCurve_injective hε hzd ((isoCurve_zero ε (e z)).trans h)).symm
  have hsgn : ∀ᶠ y in 𝓝 z, (0 < δ → 0 < p (d y)) ∧ (δ < 0 → p (d y) < 0) := by
    rcases lt_or_gt_of_ne hδ0 with h | h
    · filter_upwards [hpd.eventually (gt_mem_nhds (show p (d z) < 0 by rw [hp0]; exact h))] with y hy
      exact ⟨fun h' => absurd h' h.not_gt, fun _ => hy⟩
    · filter_upwards [hpd.eventually (lt_mem_nhds (show 0 < p (d z) by rw [hp0]; exact h))] with y hy
      exact ⟨fun _ => hy, fun h' => absurd h' h.not_gt⟩
  have hflow := (flow_near hε he hze hzd hpd (by simp only [hp0]; exact hseg')).2
  have hwT : ∀ {s : ℝ}, |s| < r' → isoCurve (-ε) σ' s ∈ e.target := fun hs =>
    hball' (by rwa [Real.dist_eq, sub_zero])
  have hwz : e.symm (isoCurve (-ε) σ' (q (d z))) = e.symm σ' := by rw [hq0, isoCurve_zero]
  refine ⟨fun y => e.symm (isoCurve (-ε) σ' (q (d y))), fun y => q (d y), hqd, _,
    hd.and (hqr.and (hneσ.and (hsgn.and (hflow.and (hdc.eventually hpq))))), ?_, ?_, ?_, ?_⟩
  · rintro y ⟨⟨hys, -⟩, -, hy, -⟩ h
    exact hy (by rw [h.trans hwz, e.right_inv hσ't])
  · rintro y ⟨⟨hys, hdy⟩, -, -, hs, hf, hm⟩
    rw [hdy] at hm
    rw [hm] at hf
    exact ⟨fun h => hf.1 (hs.1 h).le, fun h => hf.2 (hs.2 h).le⟩
  · rintro y₁ ⟨-, h₁, -⟩ y₂ ⟨-, h₂, -⟩ h
    refine isoFutArc_of_isoCurve hε' he hσ'd h fun s hs => hwT ?_
    exact abs_lt.2 ⟨(abs_lt.1 h₁).1.trans_le hs.1, hs.2.trans_lt (abs_lt.1 h₂).2⟩
  · rintro y₁ ⟨-, h₁, -⟩ y₂ ⟨-, h₂, -⟩
    refine ⟨fun h => ?_, fun h => by simp only [h]⟩
    exact isoCurve_injective hε' hσ'd (e.symm.injOn (hwT h₁) (hwT h₂) h)

end Arcs

/-! ## 4. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {K : Set M} {x : M}

/-- **A compact set of regular de Sitter points stable under the future `ε`-leaves forces a CCC**
(`ε = ±1`). `M` is any topological space: no Hausdorff separation, no compactness.

At a recurrent point `z` of `K` (`exists_recurrent`), let `z'` be a point a little later on the
`ε`-leaf of `z`. The future half-leaf of `z'` comes back near `z`, hence (flow box) meets the
`(−ε)`-arc through `z'` at a point `w`, after a point `y ≠ z'`. If `w = z'`, the loop is
`z' → y → z'` along the `ε`-leaf. If `w` is before `z'` on that arc, it is `z' → w` along the
`ε`-leaf, then `w → z'` along the `(−ε)`-arc. If `w` is after `z'`, the future half-leaf of `w` meets
the arc again at `w₂` closer to `z'`, hence before `w`: the loop is `w → w₂ → w`. -/
theorem hasCCC_of_isCompact_stable_future (hε : ε ^ 2 = 1) (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : K ⊆ A.regDeSitter) (hst : ∀ x ∈ K, ∀ y, A.IsoFutLeafRel ε x y → y ∈ K) : A.HasCCC := by
  obtain ⟨z, hzK, hz⟩ := exists_recurrent (R := A.IsoFutLeafRel ε) hK hne
    (fun x hx => SingularHSStructure.isoFutLeafRel_refl (hKd hx))
    SingularHSStructure.isoFutLeafRel_trans hst
    fun S hS x _ hx y h => mem_closure_of_isoFutLeafRel hε hS hx h
  obtain ⟨δ, hbox, hδ⟩ := (((exists_flowBox hε (hKd hzK)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  obtain ⟨w, q, hq, N, hN, hne', hw, hτ, hinj⟩ := hbox (ne_of_gt hδ)
  obtain ⟨a, b, hab, h1, h2⟩ := exists_loop (R := A.IsoFutLeafRel ε) (P := A.FutPathRel)
    SingularHSStructure.IsoFutLeafRel.futPathRel SingularHSStructure.isoFutLeafRel_trans hz hN hq hne'
    (fun y hy => Relation.TransGen.single ((hw y hy).1 hδ))
    (fun y₁ h₁ y₂ h₂ h => (hτ y₁ h₁ y₂ h₂ h).futPathRel) hinj
  exact SingularHSStructure.hasCCC_of_futPathRel h1 h2 hab

/-- **A compact set of regular de Sitter points stable under the past `ε`-leaves forces a CCC**
(`ε = ±1`): the same argument with the past half-leaves, the order of the transversal reversed. -/
theorem hasCCC_of_isCompact_stable_past (hε : ε ^ 2 = 1) (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : K ⊆ A.regDeSitter) (hst : ∀ x ∈ K, ∀ y, A.IsoFutLeafRel ε y x → y ∈ K) : A.HasCCC := by
  obtain ⟨z, hzK, hz⟩ := exists_recurrent (R := fun x y => A.IsoFutLeafRel ε y x) hK hne
    (fun x hx => SingularHSStructure.isoFutLeafRel_refl (hKd hx))
    (fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁) hst
    fun S hS x _ hx y h => mem_closure_of_isoFutLeafRel_past hε hS hx h
  obtain ⟨δ, hbox, hδ⟩ := (((exists_flowBox hε (hKd hzK)).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  obtain ⟨w, q, hq, N, hN, hne', hw, hτ, hinj⟩ := hbox (ne_of_lt hδ)
  obtain ⟨a, b, hab, h1, h2⟩ := exists_loop (R := fun x y => A.IsoFutLeafRel ε y x)
    (P := fun x y => A.FutPathRel y x) (q := fun y => -q y)
    SingularHSStructure.IsoFutLeafRel.futPathRel
    (fun h₁ h₂ => SingularHSStructure.isoFutLeafRel_trans h₂ h₁) hz hN hq.neg hne'
    (fun y hy => Relation.TransGen.single ((hw y hy).2 hδ))
    (fun y₁ h₁ y₂ h₂ h => (hτ y₂ h₂ y₁ h₁ (neg_le_neg_iff.1 h)).futPathRel)
    fun y₁ h₁ y₂ h₂ => (hinj y₁ h₁ y₂ h₂).trans neg_inj.symm
  exact SingularHSStructure.hasCCC_of_futPathRel h2 h1 hab

/-- A closed causal curve stays in the regular de Sitter part (by the definition of
`GX.SingularHSStructure.IsFutureCausalCurve`). -/
theorem mem_regDeSitter_of_isClosedCausalCurve {γ : ℝ → M} (h : A.IsClosedCausalCurve γ) (s : ℝ) :
    γ s ∈ A.regDeSitter := by
  obtain ⟨e, he, η, hη, h'⟩ := h.1.2 s
  have hs : s ∈ Ioo (s - η) (s + η) := ⟨by linarith, by linarith⟩
  exact ⟨e, he, (h' s hs).1, ((h' s hs).2 s hs le_rfl).1⟩

/-- A point sent to a regular de Sitter point by an HS-isomorphism is one. -/
theorem mem_regDeSitter_of_isIso {N : Type*} [TopologicalSpace N] {B : SingularHSStructure N}
    {φ : OpenPartialHomeomorph N M} (hφ : B.IsIso A φ) {u : N} (hu : u ∈ φ.source)
    (h : φ u ∈ A.regDeSitter) : u ∈ B.regDeSitter := by
  obtain ⟨hns, hd⟩ := (A.mem_regDeSitter_iff).1 h
  have hus : u ∉ B.sing := fun hs => hns ((hφ.1 u hu).2 hs)
  obtain ⟨e, he, hue⟩ := B.exists_chart hus
  obtain ⟨e', he', hue'⟩ := A.exists_chart hns
  obtain ⟨g, hg⟩ := hφ.2 u hu hus e he hue e' he' hue'
  refine ⟨e, he, hue, (HS.smul_mem_piece_iff g).1 ?_⟩
  rw [← hg.self_of_nhds]
  exact hd e' he' hue'

/-- **The CCC of the theorem can be taken in any open set `U ⊇ K`**, for `K` stable under the future
`ε`-leaves (the theorem applied to the restriction of `A` to `U`). -/
theorem exists_ccc_subset_of_stable_future (hε : ε ^ 2 = 1) (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : K ⊆ A.regDeSitter) (hst : ∀ x ∈ K, ∀ y, A.IsoFutLeafRel ε x y → y ∈ K)
    {U : Set M} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hne
  set V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hV : Nonempty V := ⟨⟨x₀, hKU hx₀⟩⟩
  have hiso := A.isIso_restrictTo V hV
  obtain ⟨γ, hγ⟩ := hasCCC_of_isCompact_stable_future (A := A.restrictTo V)
    (K := ((↑) : V → M) ⁻¹' K) hε
    (IsInducing.subtypeVal.isCompact_preimage' hK
      (by rw [Subtype.range_coe]; exact hKU)) ⟨⟨x₀, hKU hx₀⟩, hx₀⟩
    (fun u hu => mem_regDeSitter_of_isIso hiso (mem_univ u) (hKd hu))
    fun u hu y h => hst u hu y (hiso.isoFutLeafRel_map hε rfl h)
  exact ⟨_, PosposSurvival.isClosedCausalCurve_comp_of_isIso hiso rfl hγ,
    range_subset_iff.2 fun s => (γ s).2⟩

/-- **The CCC of the theorem can be taken in any open set `U ⊇ K`**, for `K` stable under the past
`ε`-leaves. -/
theorem exists_ccc_subset_of_stable_past (hε : ε ^ 2 = 1) (hK : IsCompact K) (hne : K.Nonempty)
    (hKd : K ⊆ A.regDeSitter) (hst : ∀ x ∈ K, ∀ y, A.IsoFutLeafRel ε y x → y ∈ K)
    {U : Set M} (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ U := by
  obtain ⟨x₀, hx₀⟩ := hne
  set V : TopologicalSpace.Opens M := ⟨U, hU⟩
  have hV : Nonempty V := ⟨⟨x₀, hKU hx₀⟩⟩
  have hiso := A.isIso_restrictTo V hV
  obtain ⟨γ, hγ⟩ := hasCCC_of_isCompact_stable_past (A := A.restrictTo V)
    (K := ((↑) : V → M) ⁻¹' K) hε
    (IsInducing.subtypeVal.isCompact_preimage' hK
      (by rw [Subtype.range_coe]; exact hKU)) ⟨⟨x₀, hKU hx₀⟩, hx₀⟩
    (fun u hu => mem_regDeSitter_of_isIso hiso (mem_univ u) (hKd hu))
    fun u hu y h => hst u hu y (hiso.isoFutLeafRel_map hε rfl h)
  exact ⟨_, PosposSurvival.isClosedCausalCurve_comp_of_isIso hiso rfl hγ,
    range_subset_iff.2 fun s => (γ s).2⟩

/-- A set whose closure has no photon and no singular point has its closure in the regular
de Sitter part, if it lies in it. -/
theorem closure_subset_regDeSitter {S : Set M} (hS : S ⊆ A.regDeSitter)
    (h : ¬ (closure S ∩ (A.photonPart ∪ A.sing)).Nonempty) : closure S ⊆ A.regDeSitter := by
  intro x hx
  have hhyp : ∀ b, x ∉ A.hypPart b := fun b =>
    Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart b).symm.mono_left
      (hS.trans subset_union_left)).closure_left (A.isOpen_hypPart b)) hx
  rcases A.mem_parts x with hp | hp | hp | hp
  · exact absurd hp (hhyp true)
  · exact absurd hp (hhyp false)
  · exact hp.resolve_right fun hs => h ⟨x, hx, Or.inr (A.singPiece_subset_sing _ hs)⟩
  · exact absurd ⟨x, hx, Or.inl hp⟩ h

/-- **A future half-leaf with compact closure does not stay away from the photons and the singular
points**, on a surface without CCC. -/
theorem closure_future_meets_of_isCompact (hε : ε ^ 2 = 1) (hA : ¬ A.HasCCC)
    (hx : x ∈ A.regDeSitter) (hK : IsCompact (closure {y | A.IsoFutLeafRel ε x y})) :
    (closure {y | A.IsoFutLeafRel ε x y} ∩ (A.photonPart ∪ A.sing)).Nonempty := by
  by_contra h
  refine hA (hasCCC_of_isCompact_stable_future hε hK
    ⟨x, subset_closure (SingularHSStructure.isoFutLeafRel_refl hx)⟩
    (closure_subset_regDeSitter (fun y hy =>
      (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).2) h) fun u hu y huy => ?_)
  exact mem_closure_of_isoFutLeafRel hε
    (fun a ha b hab => SingularHSStructure.isoFutLeafRel_trans ha hab) hu huy

/-- **The same for a past half-leaf.** -/
theorem closure_past_meets_of_isCompact (hε : ε ^ 2 = 1) (hA : ¬ A.HasCCC)
    (hx : x ∈ A.regDeSitter) (hK : IsCompact (closure {y | A.IsoFutLeafRel ε y x})) :
    (closure {y | A.IsoFutLeafRel ε y x} ∩ (A.photonPart ∪ A.sing)).Nonempty := by
  by_contra h
  refine hA (hasCCC_of_isCompact_stable_past hε hK
    ⟨x, subset_closure (SingularHSStructure.isoFutLeafRel_refl hx)⟩
    (closure_subset_regDeSitter (fun y hy =>
      (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).1) h) fun u hu y huy => ?_)
  exact mem_closure_of_isoFutLeafRel_past hε
    (fun a ha b hab => SingularHSStructure.isoFutLeafRel_trans hab ha) hu huy

/-- **The corollary.** On a compact singular HS-surface without CCC, for every regular de Sitter
point `x`, the closure of the future `ε`-half-leaf of `x` contains a photon or a singular point, and
so does the closure of its past `ε`-half-leaf. -/
theorem closure_halfLeaf_meets [CompactSpace M] (hε : ε ^ 2 = 1) (hA : ¬ A.HasCCC)
    (hx : x ∈ A.regDeSitter) :
    (closure {y | A.IsoFutLeafRel ε x y} ∩ (A.photonPart ∪ A.sing)).Nonempty ∧
      (closure {y | A.IsoFutLeafRel ε y x} ∩ (A.photonPart ∪ A.sing)).Nonempty :=
  ⟨closure_future_meets_of_isCompact hε hA hx isClosed_closure.isCompact,
    closure_past_meets_of_isCompact hε hA hx isClosed_closure.isCompact⟩

/-- Two points joined by a chain of future arcs lie in one component of `dS²(Σ)`. -/
theorem connectedComponentIn_eq_of_isoFutLeafRel (hε : ε ^ 2 = 1) {y : M}
    (h : A.IsoFutLeafRel ε x y) :
    connectedComponentIn A.dsPart x = connectedComponentIn A.dsPart y := by
  have step : ∀ {x y}, A.IsoFutArc ε x y →
      connectedComponentIn A.dsPart x = connectedComponentIn A.dsPart y := by
    rintro x y ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, hl, -⟩
    have hsub : c '' Icc a b ⊆ A.dsPart := by
      rintro _ ⟨t, ht, rfl⟩
      exact Or.inl ⟨e, he, (hl t ht).1, isoLeaf_subset_deSitter hε hd (hl t ht).2⟩
    exact connectedComponentIn_eq ((isPreconnected_Icc.image c hc).subset_connectedComponentIn
      ⟨a, ⟨le_rfl, hab⟩, rfl⟩ hsub ⟨b, ⟨hab, le_rfl⟩, rfl⟩)
  induction h with
  | single h => exact step h
  | tail _ h ih => exact ih.trans (step h)

/-- A set in a de Sitter region whose closure is in the regular de Sitter part has its closure in
the region. -/
theorem closure_subset_dsRegion [LocallyConnectedSpace M] {T S : Set M} (hT : T ∈ A.dsRegions)
    (hS : S ⊆ T) (h : closure S ⊆ A.regDeSitter) : closure S ⊆ T := by
  obtain ⟨t, -, rfl⟩ := hT
  intro u hu
  have hud : u ∈ A.dsPart := Or.inl (h hu)
  obtain ⟨v, hv, hvS⟩ := mem_closure_iff.1 hu _ (A.isOpen_dsPart.connectedComponentIn (x := u))
    (mem_connectedComponentIn hud)
  rw [connectedComponentIn_eq (hS hvS), ← connectedComponentIn_eq hv]
  exact mem_connectedComponentIn hud

/-- **The corollary for one de Sitter region `T`, as in l.2044**: `M` compact and locally connected
(a closed surface is), no closed causal curve contained in `T`, `x ∈ T` a regular point. The
closures of the future and of the past `ε`-half-leaf of `x` contain a photon or a singular point. -/
theorem closure_halfLeaf_meets_of_region [CompactSpace M] [LocallyConnectedSpace M] (hε : ε ^ 2 = 1)
    {T : Set M} (hT : T ∈ A.dsRegions)
    (hTc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hxT : x ∈ T)
    (hx : x ∈ A.regDeSitter) :
    (closure {y | A.IsoFutLeafRel ε x y} ∩ (A.photonPart ∪ A.sing)).Nonempty ∧
      (closure {y | A.IsoFutLeafRel ε y x} ∩ (A.photonPart ∪ A.sing)).Nonempty := by
  have hTx : T = connectedComponentIn A.dsPart x := by
    obtain ⟨t, -, rfl⟩ := hT
    exact connectedComponentIn_eq hxT
  have hTo := SingularHSStructure.isOpen_of_mem_dsRegions hT
  constructor
  · by_contra h
    have hd := closure_subset_regDeSitter (fun y (hy : A.IsoFutLeafRel ε x y) =>
      (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).2) h
    refine hTc (exists_ccc_subset_of_stable_future (K := closure {y | A.IsoFutLeafRel ε x y}) hε isClosed_closure.isCompact
      ⟨x, subset_closure (SingularHSStructure.isoFutLeafRel_refl hx)⟩ hd (fun u hu y huy => ?_) hTo
      (closure_subset_dsRegion hT (fun y (hy : A.IsoFutLeafRel ε x y) => ?_) hd))
    · exact mem_closure_of_isoFutLeafRel hε
        (fun a ha b hab => SingularHSStructure.isoFutLeafRel_trans ha hab) hu huy
    · rw [hTx, connectedComponentIn_eq_of_isoFutLeafRel hε hy]
      exact mem_connectedComponentIn
        (Or.inl (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).2)
  · by_contra h
    have hd := closure_subset_regDeSitter (fun y (hy : A.IsoFutLeafRel ε y x) =>
      (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).1) h
    refine hTc (exists_ccc_subset_of_stable_past (K := closure {y | A.IsoFutLeafRel ε y x}) hε isClosed_closure.isCompact
      ⟨x, subset_closure (SingularHSStructure.isoFutLeafRel_refl hx)⟩ hd (fun u hu y huy => ?_) hTo
      (closure_subset_dsRegion (S := {y | A.IsoFutLeafRel ε y x}) hT
        (fun y (hy : A.IsoFutLeafRel ε y x) => ?_) hd))
    · exact mem_closure_of_isoFutLeafRel_past hε
        (fun a ha b hab => SingularHSStructure.isoFutLeafRel_trans hab ha) hu huy
    · rw [hTx, ← connectedComponentIn_eq_of_isoFutLeafRel hε hy]
      exact mem_connectedComponentIn
        (Or.inl (SingularHSStructure.isoLeafRel_regDeSitter hε hy.isoLeafRel).1)

end Main

/-! ## 5. The antipodal structure: the same surface with `ε` and the time exchanged -/

section Antipode

variable {M : Type*} [TopologicalSpace M] {ε : ℝ} {x y : M}

/-- **The antipodal structure** `A⁻`: the charts of `A` followed by `σ ↦ −σ`. -/
def antipodal (A : SingularHSStructure M) : SingularHSStructure M where
  sing := A.sing
  atlas := (fun e => e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph) '' A.atlas
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he')
      (by simpa using hx.1) (by simpa using hx.2)
    refine ⟨g, hg.mono fun y hy => ?_⟩
    show -(e' y) = g • (-(e y))
    rw [hy, hs_smul_neg]
  support_eq := by
    rw [← A.support_eq]
    ext x
    simp only [mem_support, mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨e, he, hx⟩; exact ⟨e, he, by simpa using hx⟩
    · rintro ⟨e, he, hx⟩; exact ⟨e, he, by simpa using hx⟩

/-- `−[σ + s n_ε] = [−σ − s n_ε]`, and `n_ε(σ) = n_{−ε}(−σ)`. -/
theorem neg_isoCurve (hε : ε ^ 2 = 1) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (s : ℝ) :
    -(isoCurve ε σ s) = isoCurve (-ε) (-σ) (-s) := by
  have hv := add_smul_isoDir_ne_zero hε hσ s
  have hdir : isoDir (-ε) (((-σ : HS 2) : 𝕄)) = isoDir ε (σ : 𝕄) := by
    unfold isoDir
    rw [coe_neg_sphere, Prod.snd_neg, norm_neg, smul_neg, neg_neg]
    have := nullDir_neg (-ε) (‖(σ : 𝕄).2‖⁻¹ • (σ : 𝕄))
    rwa [neg_neg] at this
  have hw : ((-σ : HS 2) : 𝕄) + (-s) • isoDir (-ε) (((-σ : HS 2) : 𝕄)) =
      -((σ : 𝕄) + s • isoDir ε (σ : 𝕄)) := by
    rw [hdir, coe_neg_sphere, neg_smul, neg_add]
  refine Subtype.ext ?_
  rw [coe_neg_sphere]
  unfold isoCurve
  rw [hw, coe_rayNormalize _ hv, coe_rayNormalize _ (neg_ne_zero.2 hv), norm_neg, smul_neg]

/-- **The antipodal structure exchanges the two foliations and reverses their orientation.** -/
theorem isoFutArc_antipodal_iff {A : SingularHSStructure M} (hε : ε ^ 2 = 1) :
    (antipodal A).IsoFutArc (-ε) y x ↔ A.IsoFutArc ε x y := by
  have hε' : (-ε) ^ 2 = 1 := neg_sq_eq_one hε
  constructor
  · intro h
    obtain ⟨_, σ, L, ⟨⟨e, he, rfl⟩, hσ, hL, ht⟩, rfl, rfl⟩ := h.exists_isoStdArc hε'
    have key : ∀ s, -(isoCurve (-ε) σ s) = isoCurve ε (-σ) (-s) := fun s => by
      have := neg_isoCurve hε' hσ s
      rwa [neg_neg] at this
    have hsy : ∀ s, (e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph).symm
        (isoCurve (-ε) σ s) = e.symm (isoCurve ε (-σ) (-s)) := fun s => by
      show e.symm (-(isoCurve (-ε) σ s)) = _
      rw [key]
    rw [hsy, hsy]
    refine isoFutArc_of_isoCurve hε he (neg_mem_deSitter_iff'.2 hσ) (by linarith) fun s hs => ?_
    have := ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : -(isoCurve (-ε) σ (-s)) ∈ e.target := by simpa using this
    rwa [key, neg_neg] at h2
  · intro h
    obtain ⟨e, σ, L, ⟨he, hσ, hL, ht⟩, rfl, rfl⟩ := h.exists_isoStdArc hε
    have hsy : ∀ s, e.symm (isoCurve ε σ s) =
        (e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph).symm
          (isoCurve (-ε) (-σ) (-s)) := fun s => by
      show _ = e.symm (-(isoCurve (-ε) (-σ) (-s)))
      rw [← neg_isoCurve hε hσ, neg_neg]
    rw [hsy, hsy]
    refine isoFutArc_of_isoCurve hε' (A := antipodal A) (mem_image_of_mem _ he)
      (neg_mem_deSitter_iff'.2 hσ) (by linarith) fun s hs => ?_
    have := ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have h2 : -(isoCurve (-ε) (-σ) s) ∈ e.target := by
      have h3 := neg_isoCurve hε hσ (-s)
      rw [neg_neg] at h3
      rwa [← h3, neg_neg]
    simpa using h2

theorem isoFutLeafRel_antipodal_iff {A : SingularHSStructure M} (hε : ε ^ 2 = 1) :
    (antipodal A).IsoFutLeafRel (-ε) y x ↔ A.IsoFutLeafRel ε x y := by
  have h : (antipodal A).IsoFutArc (-ε) = Function.swap (A.IsoFutArc ε) := by
    ext a b; exact isoFutArc_antipodal_iff hε
  unfold SingularHSStructure.IsoFutLeafRel
  rw [h]
  exact Relation.transGen_swap

theorem regDeSitter_antipodal (A : SingularHSStructure M) :
    (antipodal A).regDeSitter = A.regDeSitter := by
  ext x
  constructor
  · rintro ⟨_, ⟨e, he, rfl⟩, hx, hd⟩
    exact ⟨e, he, by simpa using hx, neg_mem_deSitter_iff'.1 hd⟩
  · rintro ⟨e, he, hx, hd⟩
    exact ⟨_, ⟨e, he, rfl⟩, by simpa using hx, neg_mem_deSitter_iff'.2 hd⟩

end Antipode

/-! ## 6. Instances -/

section Instances

open GX.PosposGlue GX.PosposCausal GX.PosposLeaf GX.PosposLeafCover GX.PosposLeafEvery
  GX.PosposClosedLeaves

/-- A whole `ε`-leaf of a regular de Sitter point is stable to the future and to the past. -/
theorem isoFolLeaf_stable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ}
    (hε : ε ^ 2 = 1) (x : M) :
    (∀ u ∈ A.isoFolLeaf ε x, ∀ y, A.IsoFutLeafRel ε u y → y ∈ A.isoFolLeaf ε x) ∧
      ∀ u ∈ A.isoFolLeaf ε x, ∀ y, A.IsoFutLeafRel ε y u → y ∈ A.isoFolLeaf ε x :=
  ⟨fun _ hu _ h => SingularHSStructure.isoLeafRel_trans hu h.isoLeafRel,
    fun _ hu _ h => SingularHSStructure.isoLeafRel_trans hu
      (SingularHSStructure.isoLeafRel_symm hε h.isoLeafRel)⟩

/-- **The hypotheses of the theorem hold, `ε = 1`, future and past**: a compact `1`-leaf of the
surgered surface at `ζ = 1`, `λ = 1` (`GX.PosposClosedLeaves.isoFolLeaf_one_instance`). -/
theorem compact_stable_one_instance :
    ∃ K : Set (Sp one_pos 1), IsCompact K ∧ K.Nonempty ∧ K ⊆ (Surf one_pos 1).regDeSitter ∧
      (∀ x ∈ K, ∀ y, (Surf one_pos 1).IsoFutLeafRel 1 x y → y ∈ K) ∧
      (∀ x ∈ K, ∀ y, (Surf one_pos 1).IsoFutLeafRel 1 y x → y ∈ K) ∧
      ∃ x, (Surf one_pos 1).isoFolLeaf 1 x = K := by
  obtain ⟨v, hv, hfix, hex, h⟩ := isoFolLeaf_one_instance
  obtain ⟨-, hK, -⟩ := isoFolLeaf_of_returnFixed one_pos hsTorusX_baseU (parab_smul_baseU 1) hv
    hfix hex
  have hx : cutPt one_pos 1 v hv ∈ (Surf one_pos 1).regDeSitter :=
    (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2)
      (PosposLeafEnds.cutLeaf_rel_refl one_pos hsTorusX_baseU (parab_smul_baseU 1) hv).isoLeafRel).1
  exact ⟨_, h ▸ hK, ⟨_, SingularHSStructure.mem_isoFolLeaf_self hx⟩,
    SingularHSStructure.isoFolLeaf_subset_regDeSitter (one_pow 2),
    (isoFolLeaf_stable (one_pow 2) _).1, (isoFolLeaf_stable (one_pow 2) _).2, _, rfl⟩

/-- **The hypotheses of the theorem hold, `ε = −1`, future and past**: a compact `1`-leaf of the
surgered surface at `ζ = 1`, `λ = 1`, for the antipodal structure of that surface. -/
theorem compact_stable_neg_one_instance :
    ∃ K : Set (Sp one_pos 1), IsCompact K ∧ K.Nonempty ∧
      K ⊆ (antipodal (Surf one_pos 1)).regDeSitter ∧
      (∀ x ∈ K, ∀ y, (antipodal (Surf one_pos 1)).IsoFutLeafRel (-1) x y → y ∈ K) ∧
      (∀ x ∈ K, ∀ y, (antipodal (Surf one_pos 1)).IsoFutLeafRel (-1) y x → y ∈ K) ∧
      ∃ x, (Surf one_pos 1).isoFolLeaf 1 x = K := by
  obtain ⟨K, hK, hne, hd, hf, hp, hx₀⟩ := compact_stable_one_instance
  exact ⟨K, hK, hne, by rw [regDeSitter_antipodal]; exact hd,
    fun x hx y h => hp x hx y ((isoFutLeafRel_antipodal_iff (one_pow 2)).1 h),
    fun x hx y h => hf x hx y ((isoFutLeafRel_antipodal_iff (one_pow 2)).1 h), hx₀⟩

/-- **The theorem applied to these instances**: the future form with `ε = 1`, the past form with
`ε = −1`. -/
theorem hasCCC_one_instance :
    (Surf one_pos 1).HasCCC ∧ (antipodal (Surf one_pos 1)).HasCCC := by
  obtain ⟨K, hK, hne, hd, hf, -⟩ := compact_stable_one_instance
  obtain ⟨K', hK', hne', hd', -, hp', -⟩ := compact_stable_neg_one_instance
  exact ⟨hasCCC_of_isCompact_stable_future (one_pow 2) hK hne hd hf,
    hasCCC_of_isCompact_stable_past neg_one_sq hK' hne' hd' hp'⟩

/-- **The corollary on `HS²`** (compact, no CCC, no singular point), for both `ε`: the closure of
each half-leaf of each point of `dS²` contains a photon. -/
theorem closure_halfLeaf_meets_hs2 {ε : ℝ} (hε : ε ^ 2 = 1) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 .deSitter) :
    (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε σ τ} ∩
        (SingularHSStructure.ofHSSurface (HS 2)).photonPart).Nonempty ∧
      (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε τ σ} ∩
        (SingularHSStructure.ofHSSurface (HS 2)).photonPart).Nonempty := by
  have h := closure_halfLeaf_meets hε SingularHSStructure.not_hasCCC_ofHSSurface_hs2
    (show σ ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter by
      rw [SingularHSStructure.regDeSitter_ofHSSurface_hs2]; exact hσ)
  rwa [show (SingularHSStructure.ofHSSurface (HS 2)).sing = ∅ from rfl, union_empty] at h

/-- The corollary on `HS²` at the point `[(0, 1, 0)]`, for `ε = 1` and `ε = −1`. -/
theorem closure_halfLeaf_meets_hs2_instance : ∀ ε ∈ ({1, -1} : Set ℝ),
    (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε
        SingularHSStructure.isoBasePt τ} ∩
        (SingularHSStructure.ofHSSurface (HS 2)).photonPart).Nonempty ∧
      (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε τ
        SingularHSStructure.isoBasePt} ∩
        (SingularHSStructure.ofHSSurface (HS 2)).photonPart).Nonempty := by
  rintro ε (rfl | rfl)
  · exact closure_halfLeaf_meets_hs2 (one_pow 2) SingularHSStructure.isoBasePt_mem
  · exact closure_halfLeaf_meets_hs2 neg_one_sq SingularHSStructure.isoBasePt_mem

/-- **The hypotheses of `closure_halfLeaf_meets_of_region` hold on `HS²`**: `HS²` is compact and
locally connected, the de Sitter region of `[(0, 1, 0)]` contains no closed causal curve, and this
point is regular; the conclusion, for both `ε`. -/
theorem closure_halfLeaf_meets_of_region_hs2_instance {ε : ℝ} (hε : ε ^ 2 = 1) :
    ∃ T ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsRegions, SingularHSStructure.isoBasePt ∈ T ∧
      (¬ ∃ γ : ℝ → HS 2, (SingularHSStructure.ofHSSurface (HS 2)).IsClosedCausalCurve γ ∧
        range γ ⊆ T) ∧
      (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε
        SingularHSStructure.isoBasePt τ} ∩ ((SingularHSStructure.ofHSSurface (HS 2)).photonPart ∪
          (SingularHSStructure.ofHSSurface (HS 2)).sing)).Nonempty ∧
      (closure {τ | (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε τ
        SingularHSStructure.isoBasePt} ∩ ((SingularHSStructure.ofHSSurface (HS 2)).photonPart ∪
          (SingularHSStructure.ofHSSurface (HS 2)).sing)).Nonempty := by
  haveI : LocallyConnectedSpace (HS 2) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (HS 2)
  have hx : SingularHSStructure.isoBasePt ∈
      (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter := by
    rw [SingularHSStructure.regDeSitter_ofHSSurface_hs2]; exact SingularHSStructure.isoBasePt_mem
  have hT : connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).dsPart
      SingularHSStructure.isoBasePt ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsRegions :=
    ⟨_, Or.inl hx, rfl⟩
  have hxT := mem_connectedComponentIn
    (show SingularHSStructure.isoBasePt ∈ (SingularHSStructure.ofHSSurface (HS 2)).dsPart
      from Or.inl hx)
  have hc : ¬ ∃ γ : ℝ → HS 2, (SingularHSStructure.ofHSSurface (HS 2)).IsClosedCausalCurve γ ∧
      range γ ⊆ connectedComponentIn (SingularHSStructure.ofHSSurface (HS 2)).dsPart
        SingularHSStructure.isoBasePt := fun ⟨γ, hγ, _⟩ =>
    SingularHSStructure.not_hasCCC_ofHSSurface_hs2 ⟨γ, hγ⟩
  exact ⟨_, hT, hxT, hc, closure_halfLeaf_meets_of_region hε hT hc hxT hx⟩

/-- **Neither `K ⊆ A.regDeSitter` nor the compactness of `K` can be dropped**, in the future and in the
past form. `HS²` has no CCC. `K = HS²` is compact and non-empty, trivially stable, and not contained in
the regular de Sitter part. `K = ` the regular de Sitter part is non-empty, stable under the future and
the past `ε`-leaves, and not compact. -/
theorem hypotheses_needed_hs2 {ε : ℝ} (hε : ε ^ 2 = 1) :
    ¬ (SingularHSStructure.ofHSSurface (HS 2)).HasCCC ∧
      (IsCompact (univ : Set (HS 2)) ∧ (univ : Set (HS 2)).Nonempty ∧
        ¬ (univ : Set (HS 2)) ⊆ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter) ∧
      ((SingularHSStructure.ofHSSurface (HS 2)).regDeSitter).Nonempty ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter, ∀ y,
        (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε x y →
          y ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter) ∧
      (∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter, ∀ y,
        (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε y x →
          y ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter) ∧
      ¬ IsCompact (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter := by
  have hA := SingularHSStructure.not_hasCCC_ofHSSurface_hs2
  have hne := SingularHSStructure.regDeSitter_ofHSSurface_hs2_nonempty
  have hst : ∀ x ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter, ∀ y,
      (SingularHSStructure.ofHSSurface (HS 2)).IsoFutLeafRel ε x y →
        y ∈ (SingularHSStructure.ofHSSurface (HS 2)).regDeSitter := fun _ _ _ h =>
    (SingularHSStructure.isoLeafRel_regDeSitter hε h.isoLeafRel).2
  exact ⟨hA, ⟨isCompact_univ, hne.mono (subset_univ _), fun h =>
      hA (hasCCC_of_isCompact_stable_future hε isCompact_univ (hne.mono (subset_univ _)) h
        fun _ _ _ _ => mem_univ _)⟩, hne, hst,
    fun _ _ _ h => (SingularHSStructure.isoLeafRel_regDeSitter hε h.isoLeafRel).1,
    fun h => hA (hasCCC_of_isCompact_stable_future hε h hne Subset.rfl hst)⟩

end Instances

end LeafNotTrapped

end GX
