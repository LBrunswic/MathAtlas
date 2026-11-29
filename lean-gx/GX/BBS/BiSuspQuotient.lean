import GX.BBS.KappaSuspension
import GX.BBS.SuspIndependence

/-!
# BBS § 3.3 (l.779, DEC-225 (d)): the coordinate model `GX.BiSusp L` of `𝔢(L)` is the paper's quotient `⊔ 𝔢(U_i) / ∼`

Target `T-bbs-bisusp-quotient` (`roadmap/roadmap.toml`; DEC-225 (d), OQ-126 (d)).
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`; imports the strict `GX.BBS.KappaSuspension`
(the gluing `GX.GXGlue`, instantiated here, DEC-213) and `GX.BBS.SuspIndependence`.

* **`bbsdef:singular_hs_surface_oriented_surface`** (marked under DEC-225 and DEC-251) —
  `colI_v1.tex:948` — anchored on `GX.IsSingularHSSurface`, `GX.GammaLinkCircle.suspHomeomorph`,
  `GX.GammaLinkCircle.DevData.exists_isIso`, `GX.isSingularHSSurface_iff_forall_devData`,
  `GX.LinkAtlas.homeomorph`, `GX.LinkAtlas.homeomorphOfRelCompact` and
  `GX.LinkAtlas.exists_isRelCompact`. This module closes OQ-126 (d) (HSSuspension SCOPE (a)):
  DEC-251 reads « the atlas `(U_i)` » of l.649–653 and l.779 as a pole-bounded atlas (relatively
  compact atlases included), SCOPE (a). The other readings are ruled (DEC-216, DEC-225 (a)–(c)).

> for every element $v$ in the link of $p$, define $\mathfrak{e}(v)$ as the closed segment
> $[-p, p]$ contained in the projective ray defined by $v$, where $-p$ is the antipodal point of
> $p$ in $\HS^2$, and then operate as we did for defining the AdS space $e(\Sigma)$ associated to
> a HS-surface. The resulting space $\mathfrak{e}(L)$ is topologically a sphere (l.776–780)
>
> Define $e(\Sigma)$ as the disjoint union of the $e(U_i)$, quotiented by the relation
> identifying $q$ in $e(U_{ij})$ with $g_{ij}(q)$ in $e(U_{ji})$. This quotient space contains a
> special point $\bar{p}$, represented in every $e(U_i)$ by $p$ (l.649–653)

## Main declarations (all proved, 0 `sorry`)

* **Canonical lifts.** For developing data `Δ` and any chart `c` of the maximal atlas of `L`
  (`GX.GammaLinkCircle.maxAtlas`): `…DevData.canLift Δ c`, `g · w(s)` at `E s` where `c ∘ E = g • d`
  near `s` (`…IsDevChartAt`; unique by rigidity, `…IsDevChartAt.unique`; independent of `s`,
  `…canLift_eq`). It is a cone lift and a `Δ`-lift (`…isConeLift_canLift`, `…isLiftOf_canLift`),
  transforms by the chart changes (`…canLift_smul`), and gives the cone chart
  **`…DevData.cone Δ c`**, a chart of `suspAtlas Δ` (`…cone_mem_suspAtlas`), with
  `…cone_symm_smul`, `…cone_smul`, `…cone_symm_pt` (`p ↦ p̄`), `…cone_symm_neg_pt` (`−p ↦ −p̄`).
* **The gluing, instantiated** (DEC-213): `GX.HSReg p = HS² ∖ {±p}` with its `Γ_p`-action,
  `GX.dirProj p : HS² ∖ {±p} → ℓ(p)` an `GX.EquivProj` with `Y_U = 𝔢(U) ∖ {±p}`
  (`GX.mem_piece_dirProj_iff`), and `GX.GammaLinkCircle.Glue C = GX.GXGlue Γ_p (dirProj p) L`.
* **The paper's quotient.** `GX.ePiece p U = ⋃_{v ∈ U} 𝔢(v)` (l.633, l.777); a
  `(Γ_p, ℓ(p))`-atlas `GX.LinkAtlas C ι` (charts of the maximal atlas covering `L`);
  **`GX.LinkAtlas.Quot A`**, `⊔_i 𝔢(φ_i(U_i))` quotiented by the relation read through
  `GX.GXGlue` (`GX.LinkAtlas.toGlue`: `q ∈ 𝔢(U_ij)` with `g_ij q ∈ 𝔢(U_ji)`, and `p`, `−p`
  identified across all pieces), with the quotient topology.
* **The theorem.** For pole-bounded charts (`…DevData.IsPoleBounded`) and every `Δ`:
  **`GX.LinkAtlas.homeomorph A Δ : A.Quot ≃ₜ BiSusp L`**, given on `𝔢(U_i)` by the inverse cone
  chart over `φ_i` (`GX.LinkAtlas.homeomorph_qmk`), reading the piece coordinate `q` as the
  `suspAtlas` chart `cone φ_i` (`GX.LinkAtlas.cone_homeomorph_qmk`: identity in charts, so an
  HS-isomorphism off the vertices), `p ↦ p̄`, `−p ↦ −p̄` (`…homeomorph_qmk_pt`,
  `…homeomorph_qmk_neg_pt`). Δ-free form: **`GX.LinkAtlas.homeomorphOfRelCompact`** for a
  relatively compact atlas (`GX.LinkAtlas.IsRelCompact`; sufficient:
  `…DevData.isPoleBounded_of_isCompact`). The vertices: `GX.BiSusp.exists_tube`,
  `GX.eventually_arcAngle_lt`, `GX.eventually_lt_arcAngle`, `…continuous_cone_symm_ePiece`.
* **Off the vertices, over the maximal atlas:** **`…DevData.glueHomeomorph Δ : C.Glue ≃ₜ
  (BiSusp.poles L)ᶜ`**, whose charts are the cone charts (`…cone_glueHomeomorph`).
* **Instances.** Every `L` has a relatively compact atlas (`GX.LinkAtlas.exists_isRelCompact`);
  for `L = ℓ(p)` with its tautological one-chart atlas (`GX.LinkAtlas.regular`,
  `GX.LinkAtlas.regular_isRelCompact`) the quotient is `HS²` (`GX.LinkAtlas.regularQuotHomeomorph`)
  and, for every `Δ`, `BiSusp ℓ(p) ≃ₜ HS²` through it (`GX.LinkAtlas.regularSuspHomeomorph`).

## Hypothesis checklist

| BBS | here |
|---|---|
| a `(Γ_p, ℓ(p))`-circle `L` (l.775) | ✓ `GX.GammaLinkCircle` (as HSSuspension) |
| the atlas `(U_i, φ_i)`, chart changes `g_ij ∈ Γ_p` (l.640–644, read for `L`) | ⚠ strengthened: pole-bounded atlas (DEC-251), relatively compact atlases included; charts of the maximal atlas, chart changes germ-wise (DEC-213); SCOPE (a)–(b) |
| `𝔢(v) = [p, −p]`, `𝔢(U) = ⋃ 𝔢(v)` (l.776–779, l.633) | ✓ `GX.suspSeg`, `GX.ePiece` |
| « identifying `q` in `e(U_ij)` with `g_ij(q)` in `e(U_ji)` » (l.649–651) | ✓ through `GX.GXGlue.mk_eq_mk_iff`; the vertices `p`, `−p` identified across the pieces (l.651–652) |
| the quotient topology | ✓ `Quotient` of the disjoint union of the subspaces `𝔢(U_i) ⊆ HS²` |
| (DEC-225 (d)) `≅ BiSusp L`, HS-isomorphic through `suspAtlas Δ`, every `Δ` | ✓ `≅ BiSusp L` (`homeomorph`, `Δ` arbitrary); « HS-isomorphic » as what is proved: on each piece the cone chart over `φ_i` (a chart of `suspAtlas Δ`) reads the homeomorphism as the identity (`cone_homeomorph_qmk`); `A.Quot` itself carries no HS-structure |
| « topologically a sphere » (l.780) | ✓ composed with `GX.GammaLinkCircle.suspHomeomorph` |

## SCOPE (disclosed)

* **(a) Which atlases.** The theorem holds for every atlas of pole-bounded charts: the canonical
  lift `W` of each chart satisfies `‖[W]‖ ≥ m > 0`, `‖W‖ ≤ M` on its source. Every relatively
  compact atlas is one, for every `Δ` (`isPoleBounded_of_isCompact`), and every `L` has one.
  Off the vertices no condition is needed: `glueHomeomorph` is over the maximal atlas.
* **(b) On the hub's maximal-atlas reading** (argued, not formalized). The hub reads atlases
  through the maximal atlas (DEC-16), which contains charts the paper does not use: l.640 calls
  the `U_i` « open domains ». Under the maximal-atlas reading a pole bound is needed. At a
  space-like `p`, a chart of the maximal atlas of `ℓ(p)` whose source is infinitely many arcs
  `K_k` accumulating at a light-like direction, equal on `K_k` to boosts `B_k ∈ Γ_p` of rapidity
  `ζ_k → ∞`, makes the quotient non-Hausdorff at `p̄`: points `[p + e^{−ζ_k} j_k]` of its piece
  tend to `p` while the points glued to them tend to a regular point of the identity piece.
  Likewise at a light-like `p`; at a time-like `p`, `Γ_p` is compact and every chart is
  pole-bounded. DEC-251 excludes such charts, as the paper's « open domains » do. The vertex of
  `e(Σ)` (l.651–656) meets the same point under the maximal-atlas reading
  (`T-bbs-kappa-suspension-vertex`).
* **(c) Germ-wise relation** (DEC-213, as `GX.GXGlue`): one `g_ij` near each point of `U_ij`,
  not one per overlap (KappaSuspension SCOPE (a)).
* **(d) HS-isomorphism** at the vertices is the apex correspondence `p ↦ p̄`, `−p ↦ −p̄`; off
  them, the identity in matching charts (DEC-225 (b), `SingularHSStructure.IsIso`'s chart reading).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The canonical lift over a chart of the maximal atlas -/

section Lift

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- The maximal atlas of the `(Γ_p, ℓ(p))`-structure of `L`. -/
def GammaLinkCircle.maxAtlas (C : GammaLinkCircle L) : Set (OpenPartialHomeomorph L (Link C.pt)) :=
  letI := C.atlas
  (gxGroupoid (GammaP C.pt) (Link C.pt)).maximalAtlas L

namespace GammaLinkCircle.DevData

/-- `c ∘ E = g • d` near `s`: the chart `c`, read along the covering, is the developing map moved
by `g ∈ Γ_p`. -/
def IsDevChartAt (Δ : C.DevData) (c : OpenPartialHomeomorph L (Link C.pt)) (s : ℝ)
    (g : GammaP C.pt) : Prop :=
  ∀ᶠ s' in 𝓝 s, c (Δ.E s') = g • Δ.d s'

theorem exists_isDevChartAt (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) {s : ℝ} (hs : Δ.E s ∈ c.source) : ∃ g, Δ.IsDevChartAt c s g := by
  letI := C.atlas
  haveI := C.hasGroupoid
  obtain ⟨B, hB⟩ := Δ.dev s
  have hch := (gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas (Δ.E s)
  obtain ⟨h, hh⟩ := eventually_smul_eq_of_mem_maximalAtlas hch hc (mem_chart_source _ (Δ.E s)) hs
  refine ⟨h * B⁻¹, ?_⟩
  have hE := Δ.periodic.isCoveringMap.continuous.continuousAt (x := s)
  filter_upwards [hE.eventually hh, hB] with s' h1 h2
  rw [h1, h2, mul_smul, inv_smul_smul]

theorem eventually_E_mem (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)} {s : ℝ}
    (hs : Δ.E s ∈ c.source) : ∀ᶠ s' in 𝓝 s, Δ.E s' ∈ c.source :=
  Δ.periodic.isCoveringMap.continuous.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds hs)

/-- **Rigidity**: the element `g` with `c ∘ E = g • d` near `s` is unique. -/
theorem IsDevChartAt.unique {Δ : C.DevData} {c : OpenPartialHomeomorph L (Link C.pt)} {s : ℝ}
    (hs : Δ.E s ∈ c.source) {g g' : GammaP C.pt} (h : Δ.IsDevChartAt c s g)
    (h' : Δ.IsDevChartAt c s g') : g = g' := by
  obtain ⟨O, hO, hOs⟩ := (h.and (h'.and (Δ.eventually_E_mem hs))).exists_mem
  have hO' : IsOpen (interior O) := isOpen_interior
  have hsO' : s ∈ interior O := mem_interior_iff_mem_nhds.2 hO
  have hEO : IsOpen (Δ.E '' interior O) :=
    Δ.periodic.isCoveringMap.isLocalHomeomorph.isOpenMap _ hO'
  have hsub : Δ.E '' interior O ⊆ c.source := by
    rintro _ ⟨s', hs', rfl⟩
    exact (hOs s' (interior_subset hs')).2.2
  have hV := c.isOpen_image_of_subset_source hEO hsub
  have key : EqOn (fun v : Link C.pt => g⁻¹ • v) (fun v => g'⁻¹ • v) (c '' (Δ.E '' interior O)) := by
    rintro _ ⟨_, ⟨s', hs', rfl⟩, rfl⟩
    obtain ⟨h1, h2, -⟩ := hOs s' (interior_subset hs')
    show g⁻¹ • c (Δ.E s') = g'⁻¹ • c (Δ.E s')
    conv_lhs => rw [h1]
    conv_rhs => rw [h2]
    rw [inv_smul_smul, inv_smul_smul]
  exact inv_inj.1 (eq_of_eqOn (G := GammaP C.pt) hV ⟨_, _, ⟨s, hsO', rfl⟩, rfl⟩ key)

/-- Along the deck translations: `c ∘ E = g • d` near `s + n` gives `c ∘ E = (g ρⁿ) • d` near `s`. -/
theorem IsDevChartAt.of_add_int {Δ : C.DevData} {c : OpenPartialHomeomorph L (Link C.pt)} {s : ℝ}
    {g : GammaP C.pt} (n : ℤ) (h : Δ.IsDevChartAt c (s + n) g) :
    Δ.IsDevChartAt c s (g * Δ.hol ^ n) := by
  have ht : Tendsto (fun s' => s' + (n : ℝ)) (𝓝 s) (𝓝 (s + n)) :=
    (continuous_add_const _).tendsto s
  filter_upwards [ht.eventually h] with s' hs'
  rw [show Δ.E s' = Δ.E (s' + n) from (Δ.periodic.add_int s' n).symm, hs', Δ.d_add_int,
    mul_smul]

open Classical in
/-- **The canonical lift over a chart `c` of `L`**: at `σ = E s` in the source, `g · w(s)`, where
`c ∘ E = g • d` near `s` and `w` is the equivariant lift of `Δ`. It does not depend on `s`
(`canLift_eq`). -/
def canLift (Δ : C.DevData) (c : OpenPartialHomeomorph L (Link C.pt)) (σ : L) : 𝕄 :=
  if h : ∃ s g, Δ.E s = σ ∧ Δ.IsDevChartAt c s g then
    (((h.choose_spec.choose : GammaP C.pt) : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄)
      (Δ.vlift h.choose)
  else 0

theorem canLift_eq (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)} {σ : L}
    (hσ : σ ∈ c.source) {s : ℝ} {g : GammaP C.pt} (hs : Δ.E s = σ) (hg : Δ.IsDevChartAt c s g) :
    Δ.canLift c σ = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s) := by
  have hex : ∃ s g, Δ.E s = σ ∧ Δ.IsDevChartAt c s g := ⟨s, g, hs, hg⟩
  unfold canLift
  rw [dif_pos hex]
  obtain ⟨hs0, hg0⟩ := hex.choose_spec.choose_spec
  obtain ⟨n, hn⟩ := Δ.periodic.fiber _ s (hs0.trans hs.symm)
  rw [hn] at hg
  have h1 := IsDevChartAt.unique (by rw [hs0]; exact hσ) hg0 (IsDevChartAt.of_add_int n hg)
  rw [h1, hn, Δ.vlift_add_int n, gammaP_coe_mul_apply]

theorem canLift_eventually (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)} {s : ℝ}
    (hs : Δ.E s ∈ c.source) {g : GammaP C.pt} (hg : Δ.IsDevChartAt c s g) :
    ∀ᶠ s' in 𝓝 s, Δ.canLift c (Δ.E s') = ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift s') := by
  filter_upwards [Δ.eventually_E_mem hs, Filter.Eventually.eventually_nhds hg] with s' h1 h2
  exact Δ.canLift_eq h1 rfl h2

theorem continuousOn_canLift (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) : ContinuousOn (Δ.canLift c) c.source := by
  intro σ hσ
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨g, hg⟩ := Δ.exists_isDevChartAt hc hσ
  obtain ⟨eE, hsE, hEe⟩ := Δ.periodic.isCoveringMap.isLocalHomeomorph s
  have hev := Δ.canLift_eventually hσ hg
  have hEs : Δ.E s = eE s := by rw [hEe]
  have htarget : eE s ∈ eE.target := eE.map_source hsE
  have htend : Tendsto eE.symm (𝓝 (Δ.E s)) (𝓝 s) := by
    have := eE.continuousAt_symm htarget
    rw [hEs]
    have h2 : eE.symm (eE s) = s := eE.left_inv hsE
    rw [ContinuousAt, h2] at this
    exact this
  have h1 : ∀ᶠ σ' in 𝓝 (Δ.E s), σ' ∈ eE.target := by
    rw [hEs]; exact eE.open_target.mem_nhds htarget
  have heq : (fun σ' => ((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (eE.symm σ'))) =ᶠ[𝓝 (Δ.E s)]
      Δ.canLift c := by
    filter_upwards [htend.eventually hev, h1] with σ' h2 h3
    have h4 : Δ.E (eE.symm σ') = σ' := by rw [hEe]; exact eE.right_inv h3
    rw [← h2, h4]
  refine ContinuousAt.continuousWithinAt (ContinuousAt.congr ?_ heq)
  have hlin := LinearMap.continuous_of_finiteDimensional
    (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) : 𝕄 →ₗ[ℝ] 𝕄)
  have h2 : eE.symm (Δ.E s) = s := by rw [hEs]; exact eE.left_inv hsE
  show Tendsto _ _ (𝓝 (((g : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.vlift (eE.symm (Δ.E s)))))
  rw [h2]
  exact ((hlin.comp Δ.continuous_vlift).tendsto s).comp htend

theorem isConeLift_canLift (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) : IsConeLift c (Δ.canLift c) where
  continuousOn := Δ.continuousOn_canLift hc
  tpMk_ne σ hσ := by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    obtain ⟨g, hg⟩ := Δ.exists_isDevChartAt hc hσ
    rw [Δ.canLift_eq hσ rfl hg]
    exact tpMk_gammaP_ne_zero _ (Δ.tpMk_vlift_ne s)
  dirOf_eq σ hσ := by
    obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
    obtain ⟨g, hg⟩ := Δ.exists_isDevChartAt hc hσ
    rw [Δ.canLift_eq hσ rfl hg, dirOf_gammaP _ _ (Δ.tpMk_vlift_ne s), Δ.dirOf_vlift,
      hg.self_of_nhds]

theorem isLiftOf_canLift (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) : Δ.IsLiftOf c (Δ.canLift c) := by
  intro σ hσ
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨g, hg⟩ := Δ.exists_isDevChartAt hc hσ
  exact ⟨s, rfl, g, Δ.canLift_eventually hσ hg⟩

/-- **The canonical lifts transform by the chart changes**: if `c' = h • c` near `σ`, then
`W_{c'}(σ) = h · W_c(σ)`. -/
theorem canLift_smul (Δ : C.DevData) {c c' : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) {σ : L} (hσ : σ ∈ c.source) (hσ' : σ ∈ c'.source)
    {h : GammaP C.pt} (hh : ∀ᶠ z in 𝓝 σ, c' z = h • c z) :
    Δ.canLift c' σ = ((h : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.canLift c σ) := by
  obtain ⟨s, rfl⟩ := Δ.periodic.surjective σ
  obtain ⟨g, hg⟩ := Δ.exists_isDevChartAt hc hσ
  have hg' : Δ.IsDevChartAt c' s (h * g) := by
    have hE := Δ.periodic.isCoveringMap.continuous.continuousAt (x := s)
    filter_upwards [hE.eventually hh, hg] with s' h1 h2
    rw [h1, h2, mul_smul]
  rw [Δ.canLift_eq hσ' rfl hg', Δ.canLift_eq hσ rfl hg, gammaP_coe_mul_apply]

/-- **The cone chart of `𝔢(L)` over a chart `c` of the maximal atlas of `L`**, with its canonical
lift: a chart of `suspAtlas Δ` (`cone_mem_suspAtlas`). -/
def cone (Δ : C.DevData) (c : OpenPartialHomeomorph L (Link C.pt)) (hc : c ∈ C.maxAtlas) :
    OpenPartialHomeomorph (BiSusp L) (HS 2) :=
  suspChart c (Δ.canLift c) (Δ.isConeLift_canLift hc)

theorem cone_mem_suspAtlas (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) : Δ.cone c hc ∈ Δ.suspAtlas :=
  ⟨c, _, Δ.isConeLift_canLift hc, Δ.isLiftOf_canLift hc, rfl⟩

theorem cone_symm_apply (Δ : C.DevData) {c : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) (y : HS 2) :
    (Δ.cone c hc).symm y = BiSusp.mk (c.symm (dirOf C.pt (y : 𝕄)))
      (projIcc 0 Real.pi Real.pi_pos.le
        (arcAngle C.pt y (Δ.canLift c (c.symm (dirOf C.pt (y : 𝕄)))))) := rfl

/-- **Chart changes of the cone charts**: if `c' = h • c` near the base point, the cone chart of
`c'` reads `h • y` where the cone chart of `c` reads `y`. -/
theorem cone_symm_smul (Δ : C.DevData) {c c' : OpenPartialHomeomorph L (Link C.pt)}
    (hc : c ∈ C.maxAtlas) (hc' : c' ∈ C.maxAtlas) {y : HS 2} (hy : y ∈ (Δ.cone c hc).target)
    {h : GammaP C.pt} (hx' : c.symm (dirOf C.pt (y : 𝕄)) ∈ c'.source)
    (hh : ∀ᶠ z in 𝓝 (c.symm (dirOf C.pt (y : 𝕄))), c' z = h • c z) :
    (Δ.cone c' hc').symm ((h : Causal.Flat.lorentz 2) • y) = (Δ.cone c hc).symm y := by
  have hz := (Δ.cone c hc).map_target hy
  obtain ⟨q, hq, hqz⟩ := hz
  have hW := Δ.isConeLift_canLift hc
  have hyq : arcPt C.pt (Δ.canLift c q.1) q.2 = y := by
    have := (Δ.cone c hc).right_inv hy
    rw [← hqz] at this
    exact this
  have hx : c.symm (dirOf C.pt (y : 𝕄)) = q.1 := by
    rw [← hyq, dirOf_arcPt _ (hW.tpMk_ne _ hq.1) hq.2.1 hq.2.2, hW.dirOf_eq _ hq.1,
      c.left_inv hq.1]
  rw [hx] at hx' hh
  have hsrc' : (Δ.cone c hc).symm y ∈ (Δ.cone c' hc').source := by
    rw [← hqz]
    exact ⟨q, ⟨hx', hq.2⟩, rfl⟩
  have hval : Δ.cone c' hc' ((Δ.cone c hc).symm y) = (h : Causal.Flat.lorentz 2) • y := by
    rw [← hqz]
    show arcPt C.pt (Δ.canLift c' q.1) q.2 = _
    rw [Δ.canLift_smul hc hq.1 hx' hh, ← smul_arcPt _ h (hW.tpMk_ne _ hq.1), hyq]
  rw [← hval, (Δ.cone c' hc').left_inv hsrc']

end GammaLinkCircle.DevData

end Lift

/-! ## 2. Near the apices -/

section Apex

variable (p : HS 2)

theorem arcRatio_of_tpMk_eq_zero {y : 𝕄} (hy : tpMk p y = 0) (w : 𝕄) : arcRatio p y w = 0 := by
  rw [arcRatio, hy, norm_zero, zero_div]

theorem arcAngle_of_tpMk_eq_zero {y : 𝕄} (hy : tpMk p y = 0) (w : 𝕄) :
    arcAngle p y w = Complex.arg (hsDual p y : ℂ) := by
  rw [arcAngle, arcRatio_of_tpMk_eq_zero p hy]
  simp

theorem tpMk_neg_self : tpMk p (-(p : 𝕄)) = 0 :=
  (tpMk_eq_zero_iff p).2 ⟨-1, by rw [neg_one_smul]⟩

/-- The angle of `p` is `0`, whatever the segment. -/
theorem arcAngle_self (w : 𝕄) : arcAngle p (p : 𝕄) w = 0 := by
  rw [arcAngle_of_tpMk_eq_zero p (tpMk_self p), hsDual_self]
  simp

/-- The angle of `−p` is `π`, whatever the segment. -/
theorem arcAngle_neg_self (w : 𝕄) : arcAngle p (-(p : 𝕄)) w = Real.pi := by
  rw [arcAngle_of_tpMk_eq_zero p (tpMk_neg_self p), map_neg, hsDual_self]
  simp

/-- The bound `|z − 1|` (resp. `|z + 1|`) on the complex number behind `arcAngle`. -/
theorem norm_arcAngle_sub_le {y w : 𝕄} {m M : ℝ} (hm : 0 < m)
    (hw : tpMk p y ≠ 0 → m ≤ ‖tpMk p w‖ ∧ ‖w‖ ≤ M) (e : ℝ) :
    ‖(((hsDual p y - arcRatio p y w * hsDual p w : ℝ) : ℂ) +
        ((arcRatio p y w : ℝ) : ℂ) * Complex.I) - (e : ℂ)‖ ≤
      |hsDual p y - e| + ‖tpMk p y‖ / m * (‖hsDual p‖ * M + 1) := by
  set r := arcRatio p y w
  have h1 : ‖(((hsDual p y - r * hsDual p w : ℝ) : ℂ) + ((r : ℝ) : ℂ) * Complex.I) - (e : ℂ)‖ ≤
      |hsDual p y - e| + r * (|hsDual p w| + 1) := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    have hr : 0 ≤ r := div_nonneg (norm_nonneg _) (norm_nonneg _)
    simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_im, Complex.I_im, mul_zero, sub_zero, Complex.sub_im, Complex.add_im,
      Complex.mul_im, mul_one, zero_add, add_zero]
    rw [abs_of_nonneg hr]
    have : |hsDual p y - r * hsDual p w - e| ≤ |hsDual p y - e| + r * |hsDual p w| := by
      rw [show hsDual p y - r * hsDual p w - e = (hsDual p y - e) - r * hsDual p w by ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hr]
    linarith
  refine h1.trans ?_
  by_cases hy : tpMk p y = 0
  · rw [show r = 0 from arcRatio_of_tpMk_eq_zero p hy w, hy, norm_zero, zero_div, zero_mul,
      zero_mul]
  · obtain ⟨hwm, hwM⟩ := hw hy
    have hr : r ≤ ‖tpMk p y‖ / m := div_le_div_of_nonneg_left (norm_nonneg _) hm hwm
    have hd0 : |hsDual p w| ≤ ‖hsDual p‖ * ‖w‖ := by
      simpa only [Real.norm_eq_abs] using (hsDual p).le_opNorm w
    have hd : |hsDual p w| ≤ ‖hsDual p‖ * M :=
      hd0.trans (mul_le_mul_of_nonneg_left hwM (norm_nonneg _))
    have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) (norm_nonneg _)
    have : r * (|hsDual p w| + 1) ≤ ‖tpMk p y‖ / m * (‖hsDual p‖ * M + 1) :=
      mul_le_mul hr (by linarith) (by positivity : (0 : ℝ) ≤ |hsDual p w| + 1)
        (div_nonneg (norm_nonneg _) hm.le)
    linarith

theorem tendsto_apexBound (e : ℝ) (he : hsDual p ((e : ℝ) • (p : 𝕄)) = e)
    (q : HS 2) (hq : (q : 𝕄) = e • (p : 𝕄)) (m K : ℝ) :
    Tendsto (fun y : HS 2 => |hsDual p (y : 𝕄) - e| + ‖tpMk p (y : 𝕄)‖ / m * K) (𝓝 q) (𝓝 0) := by
  have hc : Continuous (fun y : HS 2 => |hsDual p (y : 𝕄) - e| + ‖tpMk p (y : 𝕄)‖ / m * K) := by
    exact (((hsDual p).continuous.comp continuous_subtype_val).sub continuous_const).abs.add
      ((((continuous_tpMk p).comp continuous_subtype_val).norm.div_const m).mul continuous_const)
  have h0 : |hsDual p (q : 𝕄) - e| + ‖tpMk p (q : 𝕄)‖ / m * K = 0 := by
    rw [hq, he, sub_self, abs_zero, show tpMk p (e • (p : 𝕄)) = 0 from
      (tpMk_eq_zero_iff p).2 ⟨e, rfl⟩, norm_zero, zero_div, zero_mul, add_zero]
  simpa only [h0] using hc.tendsto q

/-- **Near `p`, the angle is small, uniformly over the lifts `w` with `‖[w]‖ ≥ m`, `‖w‖ ≤ M`.** -/
theorem eventually_arcAngle_lt {m M ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ y : HS 2 in 𝓝 p, ∀ w : 𝕄, (tpMk p (y : 𝕄) ≠ 0 → m ≤ ‖tpMk p w‖ ∧ ‖w‖ ≤ M) →
      arcAngle p y w < ε := by
  have harg : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 harg ε hε
  have hT := tendsto_apexBound p 1 (by rw [one_smul, hsDual_self]) p (one_smul ℝ _).symm m
    (‖hsDual p‖ * M + 1)
  filter_upwards [hT.eventually (gt_mem_nhds hδ)] with y hy w hw
  have hb := norm_arcAngle_sub_le p hm hw 1
  have hd : dist (((hsDual p y - arcRatio p y w * hsDual p w : ℝ) : ℂ) +
      ((arcRatio p y w : ℝ) : ℂ) * Complex.I) 1 < δ := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (by simpa using hb) hy
  have := hδε hd
  rw [Complex.arg_one, Real.dist_eq, sub_zero] at this
  exact lt_of_le_of_lt (le_abs_self _) this

/-- **Near `−p`, the angle is close to `π`**, uniformly over the same lifts. -/
theorem eventually_lt_arcAngle {m M ε : ℝ} (hm : 0 < m) (hε : 0 < ε) :
    ∀ᶠ y : HS 2 in 𝓝 (-p), ∀ w : 𝕄, (tpMk p (y : 𝕄) ≠ 0 → m ≤ ‖tpMk p w‖ ∧ ‖w‖ ≤ M) →
      Real.pi - ε < arcAngle p y w := by
  have harg : ContinuousAt Complex.arg 1 := Complex.continuousAt_arg Complex.one_mem_slitPlane
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1 harg ε hε
  have hT := tendsto_apexBound p (-1) (by rw [neg_one_smul, map_neg, hsDual_self]) (-p)
    (by rw [coe_neg_sphere, neg_one_smul]) m (‖hsDual p‖ * M + 1)
  filter_upwards [hT.eventually (gt_mem_nhds (lt_min hδ one_pos))] with y hy w hw
  have hb := norm_arcAngle_sub_le p hm hw (-1)
  set z : ℂ := ((hsDual p y - arcRatio p y w * hsDual p w : ℝ) : ℂ) +
    ((arcRatio p y w : ℝ) : ℂ) * Complex.I with hz
  have hzn : ‖z + 1‖ < min δ 1 := by
    have : z - ((-1 : ℝ) : ℂ) = z + 1 := by push_cast; ring
    rw [← this]
    exact lt_of_le_of_lt hb hy
  have hzim : z.im = arcRatio p y w := by simp [z]
  have hr0 : 0 ≤ arcRatio p y w := div_nonneg (norm_nonneg _) (norm_nonneg _)
  unfold arcAngle
  rw [← hz]
  rcases hr0.lt_or_eq with hr | hr
  · have h1 := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := z) (hzim ▸ hr)
    have hd : dist (-z) 1 < δ := by
      rw [dist_eq_norm, show -z - 1 = -(z + 1) by ring, norm_neg]
      exact lt_of_lt_of_le hzn (min_le_left _ _)
    have := hδε hd
    rw [Complex.arg_one, Real.dist_eq, sub_zero, h1] at this
    have := neg_abs_le (Complex.arg z - Real.pi)
    linarith
  · have hzr : z = ((z.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [hzim, ← hr]
    have hre : z.re < 0 := by
      have := (Complex.abs_re_le_norm (z + 1)).trans_lt (lt_of_lt_of_le hzn (min_le_right _ _))
      rw [Complex.add_re, Complex.one_re] at this
      linarith [(abs_lt.1 this).2]
    rw [hzr, Complex.arg_ofReal_of_neg hre]
    linarith

end Apex

/-! ### Neighbourhoods of the apices of `BiSusp S` contain tubes -/

namespace BiSusp

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]

theorem exists_tube {N : Set (BiSusp S)} {t₀ : Icc (0 : ℝ) Real.pi} {σ₀ : S}
    (ht₀ : (t₀ : ℝ) = 0 ∨ (t₀ : ℝ) = Real.pi) (hN : N ∈ 𝓝 (mk σ₀ t₀)) :
    ∃ ε > 0, ∀ (σ : S) (t : Icc (0 : ℝ) Real.pi), |(t : ℝ) - t₀| < ε → mk σ t ∈ N := by
  have hO : IsOpen (mk' ⁻¹' interior N : Set (S × Icc (0 : ℝ) Real.pi)) :=
    isOpen_interior.preimage continuous_mk'
  have hsub : (univ : Set S) ×ˢ ({t₀} : Set (Icc (0 : ℝ) Real.pi)) ⊆ mk' ⁻¹' interior N := by
    rintro ⟨σ, t⟩ ⟨-, ht⟩
    rw [mem_singleton_iff] at ht
    show mk σ t ∈ interior N
    rw [show t = t₀ from ht]
    have : mk σ t₀ = mk σ₀ t₀ := by
      rw [mk_eq_mk]
      rcases ht₀ with h | h
      · exact Or.inr (Or.inl ⟨h, h⟩)
      · exact Or.inr (Or.inr ⟨h, h⟩)
    rw [this]
    exact mem_interior_iff_mem_nhds.2 hN
  obtain ⟨u, v, -, hv, hu, htv, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hO hsub
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hv t₀ (htv rfl)
  refine ⟨ε, hε, fun σ t ht => interior_subset (huv ⟨hu trivial, hball ?_⟩ : (σ, t) ∈ _)⟩
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
  exact ht

end BiSusp

/-! ## 3. The gluing `GX.GXGlue` at `X = ℓ(p)`, `G = Γ_p`, `Y = HS² ∖ {±p}` -/

section Glue

/-- **`HS² ∖ {±p}`**, the union of the open segments `𝔢(v) ∖ {±p}` (`GX.tpMk_ne_zero_iff`). -/
abbrev HSReg (p : HS 2) : Type := {y : HS 2 // tpMk p (y : 𝕄) ≠ 0}

theorem tpMk_gammaP_smul_ne_zero {p : HS 2} (A : GammaP p) {y : HS 2}
    (hy : tpMk p (y : 𝕄) ≠ 0) : tpMk p (((A : Causal.Flat.lorentz 2) • y : HS 2) : 𝕄) ≠ 0 := by
  rw [coe_hs_smul]
  rw [show tpMk p (‖((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄)‖⁻¹ •
      ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄)) =
      ‖((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄)‖⁻¹ •
        tpMk p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄)) from
      Submodule.Quotient.mk_smul _ _ _]
  exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero y)))) (tpMk_gammaP_ne_zero A hy)

/-- `Γ_p` acts on `HS² ∖ {±p}` (it fixes `p`, hence `−p`). -/
instance (p : HS 2) : MulAction (GammaP p) (HSReg p) where
  smul A y := ⟨(A : Causal.Flat.lorentz 2) • y.1, tpMk_gammaP_smul_ne_zero A y.2⟩
  one_smul y := Subtype.ext (one_smul (Causal.Flat.lorentz 2) y.1)
  mul_smul A B y := Subtype.ext (mul_smul (A : Causal.Flat.lorentz 2) (B : Causal.Flat.lorentz 2) y.1)

theorem coe_gammaP_smul_hsReg {p : HS 2} (A : GammaP p) (y : HSReg p) :
    ((A • y : HSReg p) : HS 2) = (A : Causal.Flat.lorentz 2) • (y : HS 2) := rfl

instance (p : HS 2) : ContinuousConstSMul (GammaP p) (HSReg p) :=
  ⟨fun A => ((continuous_const_smul (A : Causal.Flat.lorentz 2)).comp
    continuous_subtype_val).subtype_mk _⟩

/-- The direction of a point of `HS² ∖ {±p}` is `Γ_p`-equivariant. -/
theorem dirOf_gammaP_smul {p : HS 2} (A : GammaP p) {y : HS 2} (hy : tpMk p (y : 𝕄) ≠ 0) :
    dirOf p (((A : Causal.Flat.lorentz 2) • y : HS 2) : 𝕄) = A • dirOf p (y : 𝕄) := by
  have hAy : tpMk p (((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (y : 𝕄)) ≠ 0 :=
    tpMk_gammaP_ne_zero A hy
  rw [coe_hs_smul, dirOf_smul_of_pos p hAy (inv_pos.2 (norm_pos_iff.2
    ((LinearEquiv.map_ne_zero_iff _).2 (raySphere_ne_zero y)))), dirOf_gammaP _ _ hy]

/-- **The projection `HS² ∖ {±p} → ℓ(p)`**, `y ↦ [y]`: the equivariant projection of the gluing,
with `Y_U = 𝔢(U) ∖ {±p}` (`GX.mem_piece_dirProj_iff`). -/
def dirProj (p : HS 2) : EquivProj (GammaP p) (HSReg p) (Link p) where
  toFun y := dirOf p ((y : HS 2) : 𝕄)
  continuous_toFun := (continuousOn_dirOf p).comp_continuous
    (continuous_subtype_val.comp continuous_subtype_val) fun y => y.2
  map_smul' A y := dirOf_gammaP_smul A y.2

theorem dirProj_apply (p : HS 2) (y : HSReg p) : dirProj p y = dirOf p ((y : HS 2) : 𝕄) := rfl

/-- `Y_U` is `𝔢(U) ∖ {±p}`, the union of the open segments over `U`. -/
theorem mem_piece_dirProj_iff (p : HS 2) (U : Set (Link p)) (y : HSReg p) :
    y ∈ (dirProj p).piece U ↔ (y : HS 2) ∈ (⋃ v ∈ U, suspSeg p v) \ {p, -p} := by
  have hy := (tpMk_ne_zero_iff p).1 y.2
  simp only [EquivProj.piece, mem_preimage, dirProj_apply, Set.mem_sdiff, mem_iUnion, mem_insert_iff,
    mem_singleton_iff, not_or]
  constructor
  · intro h
    exact ⟨⟨_, h, (mem_suspSeg_iff p).2 (Or.inr (Or.inr ⟨y.2, rfl⟩))⟩, hy⟩
  · rintro ⟨⟨v, hv, hyv⟩, -⟩
    rcases (mem_suspSeg_iff p).1 hyv with h | h | ⟨-, hd⟩
    · exact absurd h hy.1
    · exact absurd h hy.2
    · exact hd ▸ hv

variable {L : Type*} [TopologicalSpace L]

/-- **The gluing of the `𝔢(U) ∖ {±p}` over the maximal atlas of a `(Γ_p, ℓ(p))`-circle `L`**:
the strict `GX.GXGlue` at `G = Γ_p`, `X = ℓ(p)`, `Y = HS² ∖ {±p}`, `π = GX.dirProj` (DEC-213:
the one gluing construction of `T-bbs-kappa-suspension`). -/
abbrev GammaLinkCircle.Glue (C : GammaLinkCircle L) : Type _ :=
  letI := C.atlas
  GXGlue (GammaP C.pt) (dirProj C.pt) L

end Glue

/-! ## 4. The paper's quotient `⊔ 𝔢(U_i) / ∼` over a `(Γ_p, ℓ(p))`-atlas of `L` -/

section Quot

/-- **`𝔢(U)`** for `U ⊆ ℓ(p)`: the union of the closed segments `𝔢(v) = [p, −p]`, `v ∈ U`
(`colI_v1.tex:633`, l.777–779). -/
def ePiece (p : HS 2) (U : Set (Link p)) : Set (HS 2) := ⋃ v ∈ U, suspSeg p v

theorem mem_ePiece_iff_of_ne {p : HS 2} {U : Set (Link p)} {y : HS 2}
    (hy : tpMk p (y : 𝕄) ≠ 0) : y ∈ ePiece p U ↔ dirOf p (y : 𝕄) ∈ U := by
  have hy' := (tpMk_ne_zero_iff p).1 hy
  simp only [ePiece, mem_iUnion]
  constructor
  · rintro ⟨v, hv, hyv⟩
    rcases (mem_suspSeg_iff p).1 hyv with h | h | ⟨-, hd⟩
    · exact absurd h hy'.1
    · exact absurd h hy'.2
    · exact hd ▸ hv
  · intro h
    exact ⟨_, h, (mem_suspSeg_iff p).2 (Or.inr (Or.inr ⟨hy, rfl⟩))⟩

theorem eq_or_eq_neg_of_tpMk_eq_zero {p : HS 2} {y : HS 2} (hy : ¬ tpMk p (y : 𝕄) ≠ 0) :
    y = p ∨ y = -p := by
  by_cases h1 : y = p
  · exact Or.inl h1
  by_cases h2 : y = -p
  · exact Or.inr h2
  exact absurd ((tpMk_ne_zero_iff p).2 ⟨h1, h2⟩) hy

variable {L : Type*} [TopologicalSpace L]

variable (C : GammaLinkCircle L) in
/-- **A `(Γ_p, ℓ(p))`-atlas of `L`** (`colI_v1.tex:640–644`, read for the link): charts
`φ_i : U_i → ℓ(p)` of the maximal atlas of `L`'s structure, covering `L`. The chart changes `g_ij`
are those of `GX.gxGroupoid`, an element of `Γ_p` near every point of `U_i ∩ U_j`. -/
structure LinkAtlas (ι : Type*) where
  /-- the charts `φ_i` -/
  chart : ι → OpenPartialHomeomorph L (Link C.pt)
  mem : ∀ i, chart i ∈ C.maxAtlas
  covers : ∀ σ, ∃ i, σ ∈ (chart i).source

namespace LinkAtlas

variable {C : GammaLinkCircle L} {ι : Type*} (A : LinkAtlas C ι)

/-- A representative: a point of one `𝔢(U_i) = 𝔢(φ_i(U_i))`. The disjoint union carries the
topology of the `𝔢(U_i) ⊆ HS²`. -/
abbrev Rep : Type _ := Σ i : ι, ePiece C.pt (A.chart i).target

theorem dirOf_mem_target {a : A.Rep} (h : tpMk C.pt (((a.2 : HS 2)) : 𝕄) ≠ 0) :
    dirOf C.pt ((a.2 : HS 2) : 𝕄) ∈ (A.chart a.1).target :=
  (mem_ePiece_iff_of_ne h).1 a.2.2

open Classical in
/-- **The gluing relation, read through `GX.GXGlue`**: a regular point `q ∈ 𝔢(U_i) ∖ {±p}` goes to
its class `[φ_i, φ_i⁻¹[q], q]` in the gluing of `T-bbs-kappa-suspension` (two such points are
identified iff `q' = g_ij q`, `GX.GXGlue.mk_eq_mk_iff`), and `p`, `−p` go to the two vertices. -/
def toGlue (a : A.Rep) : C.Glue ⊕ Bool :=
  if h : tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0 then
    Sum.inl (letI := C.atlas
      GXGlue.mk (π := dirProj C.pt) (A.chart a.1) (A.mem a.1)
        ((A.chart a.1).symm (dirOf C.pt ((a.2 : HS 2) : 𝕄))) ⟨a.2, h⟩
        ((A.chart a.1).map_target (A.dirOf_mem_target h))
        ((A.chart a.1).right_inv (A.dirOf_mem_target h)).symm)
  else Sum.inr (decide ((a.2 : HS 2) = C.pt))

theorem toGlue_of_ne {a : A.Rep} (h : tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0) :
    A.toGlue a = Sum.inl (letI := C.atlas
      GXGlue.mk (π := dirProj C.pt) (A.chart a.1) (A.mem a.1)
        ((A.chart a.1).symm (dirOf C.pt ((a.2 : HS 2) : 𝕄))) ⟨a.2, h⟩
        ((A.chart a.1).map_target (A.dirOf_mem_target h))
        ((A.chart a.1).right_inv (A.dirOf_mem_target h)).symm) := by
  rw [toGlue]
  exact dif_pos h

theorem toGlue_of_eq_pt {a : A.Rep} (h : (a.2 : HS 2) = C.pt) : A.toGlue a = Sum.inr true := by
  have h' : ¬ tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0 := by
    rw [h, not_not]; exact tpMk_self C.pt
  rw [toGlue, dif_neg h']
  simp [h]

theorem toGlue_of_eq_neg_pt {a : A.Rep} (h : (a.2 : HS 2) = -C.pt) :
    A.toGlue a = Sum.inr false := by
  have h' : ¬ tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0 := by
    rw [h, not_not, coe_neg_sphere]; exact tpMk_neg_self C.pt
  rw [toGlue, dif_neg h']
  simp [h, neg_ne_self_hs]

/-- **The paper's quotient** `⊔ 𝔢(U_i) / ∼` (`colI_v1.tex:649–651`, l.779): `q ∈ 𝔢(U_ij)`
identified with `g_ij(q) ∈ 𝔢(U_ji)`, and the vertices `p` (`p̄`) and `−p` (`−p̄`), represented in
every `𝔢(U_i)`, identified across the charts. Quotient topology. -/
def Quot : Type _ := Quotient (Setoid.ker A.toGlue)

instance : TopologicalSpace A.Quot := inferInstanceAs (TopologicalSpace (Quotient _))

/-- The class of a representative. -/
def qmk (a : A.Rep) : A.Quot := Quotient.mk _ a

theorem qmk_eq_qmk {a b : A.Rep} : A.qmk a = A.qmk b ↔ A.toGlue a = A.toGlue b :=
  Quotient.eq

theorem continuous_qmk : Continuous A.qmk := continuous_quotient_mk'

theorem qmk_surjective : Function.Surjective A.qmk := Quotient.mk_surjective

end LinkAtlas

end Quot

/-! ## 5. The quotient is `GX.BiSusp L`, through the cone charts of `suspAtlas Δ` -/

section Model

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- The cone charts send `p` to the apex `p̄`. -/
theorem cone_symm_pt {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas) :
    haveI := C.nonempty
    (Δ.cone c hc).symm C.pt = BiSusp.north L := by
  haveI := C.nonempty
  rw [cone_symm_apply, arcAngle_self, BiSusp.north, BiSusp.mk_eq_mk]
  exact Or.inr (Or.inl ⟨coe_projIcc_of_mem ⟨le_rfl, Real.pi_pos.le⟩, rfl⟩)

/-- The cone charts send `−p` to the apex `−p̄`. -/
theorem cone_symm_neg_pt {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas) :
    haveI := C.nonempty
    (Δ.cone c hc).symm (-C.pt) = BiSusp.south L := by
  haveI := C.nonempty
  rw [cone_symm_apply, coe_neg_sphere, arcAngle_neg_self, BiSusp.south, BiSusp.mk_eq_mk]
  exact Or.inr (Or.inr ⟨coe_projIcc_of_mem ⟨Real.pi_pos.le, le_rfl⟩, rfl⟩)

/-- **The gluing `C.Glue` (regular part, maximal atlas) maps to `𝔢(L) ∖ {p̄, −p̄}`**:
`[c, x, q] ↦ (cone chart of c)⁻¹(q)`; well defined by `cone_symm_smul`. -/
def glueToSusp : C.Glue → BiSusp L :=
  letI := C.atlas
  Quotient.lift (fun r : GXGlue.Rep (GammaP C.pt) (dirProj C.pt) L =>
      (Δ.cone r.1.1 r.1.2).symm (r.2.1.2 : HS 2)) (by
    rintro ⟨⟨c, hc⟩, ⟨⟨x, y⟩, hx, hy⟩⟩ ⟨⟨c', hc'⟩, ⟨⟨x', y'⟩, hx', hy'⟩⟩ ⟨hxx, g, hg, hyy⟩
    simp only at hxx hg hyy hx hy hx' hy' ⊢
    have hxy : c.symm (dirOf C.pt ((y : HS 2) : 𝕄)) = x := by
      rw [← dirProj_apply, hy, c.left_inv hx]
    have htgt : (y : HS 2) ∈ (Δ.cone c hc).target :=
      ⟨y.2, by rw [← dirProj_apply, hy]; exact c.map_source hx⟩
    subst hyy
    show _ = (Δ.cone c' hc').symm ((g : Causal.Flat.lorentz 2) • (y : HS 2))
    refine (Δ.cone_symm_smul hc hc' htgt ?_ ?_).symm
    · rw [hxy, hxx]; exact hx'
    · rw [hxy]; exact hg)

theorem glueToSusp_mk {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas) (x : L)
    (y : HSReg C.pt) (hx : x ∈ c.source) (hy : dirProj C.pt y = c x) :
    Δ.glueToSusp (letI := C.atlas; GXGlue.mk (π := dirProj C.pt) c hc x y hx hy) =
      (Δ.cone c hc).symm (y : HS 2) := rfl

/-- The map on the two-vertex completion `C.Glue ⊕ {p̄, −p̄}`. -/
def toSusp₀ : C.Glue ⊕ Bool → BiSusp L
  | Sum.inl z => Δ.glueToSusp z
  | Sum.inr b => haveI := C.nonempty; if b then BiSusp.north L else BiSusp.south L

end GammaLinkCircle.DevData

namespace LinkAtlas

variable {ι : Type*} (A : LinkAtlas C ι) (Δ : C.DevData)

/-- **The comparison map** `⊔ 𝔢(U_i) / ∼ → 𝔢(L) = BiSusp L`: on `𝔢(U_i)` the inverse of the cone
chart over `φ_i` (`toSusp_qmk`). -/
def toSusp : A.Quot → BiSusp L :=
  Quotient.lift (fun a => Δ.toSusp₀ (A.toGlue a)) fun _ _ h => congrArg Δ.toSusp₀ h

/-- **On `𝔢(U_i)`, the comparison map is the inverse of the cone chart over `φ_i`**, a chart of
`suspAtlas Δ` (`GX.GammaLinkCircle.DevData.cone_mem_suspAtlas`), the vertices included. -/
theorem toSusp_qmk (a : A.Rep) :
    A.toSusp Δ (A.qmk a) = (Δ.cone (A.chart a.1) (A.mem a.1)).symm (a.2 : HS 2) := by
  show Δ.toSusp₀ (A.toGlue a) = _
  by_cases h : tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0
  · rw [A.toGlue_of_ne h]
    rfl
  · rcases eq_or_eq_neg_of_tpMk_eq_zero h with h' | h'
    · rw [A.toGlue_of_eq_pt h', h', Δ.cone_symm_pt]
      rfl
    · rw [A.toGlue_of_eq_neg_pt h', h', Δ.cone_symm_neg_pt]
      rfl

theorem arcPt_mem_ePiece (i : ι) {σ : L} (hσ : σ ∈ (A.chart i).source) (t : Icc (0 : ℝ) Real.pi) :
    arcPt C.pt (Δ.canLift (A.chart i) σ) t ∈ ePiece C.pt (A.chart i).target := by
  have hW := Δ.isConeLift_canLift (A.mem i)
  have h1 : arcPt C.pt (Δ.canLift (A.chart i) σ) t ∈ suspSeg C.pt (A.chart i σ) := by
    rw [← hW.dirOf_eq σ hσ, ← image_arcPt_eq_suspSeg _ (hW.tpMk_ne σ hσ)]
    exact ⟨t, t.2, rfl⟩
  exact mem_iUnion₂.2 ⟨_, (A.chart i).map_source hσ, h1⟩

/-- The point `[φ_i, cos t p + sin t W_i(σ)]` of the quotient, `σ ∈ U_i`. -/
def elt (i : ι) {σ : L} (hσ : σ ∈ (A.chart i).source) (t : Icc (0 : ℝ) Real.pi) : A.Quot :=
  A.qmk ⟨i, ⟨_, A.arcPt_mem_ePiece Δ i hσ t⟩⟩

theorem qmk_eq_of_pt {a b : A.Rep} (ha : (a.2 : HS 2) = C.pt) (hb : (b.2 : HS 2) = C.pt) :
    A.qmk a = A.qmk b :=
  A.qmk_eq_qmk.2 ((A.toGlue_of_eq_pt ha).trans (A.toGlue_of_eq_pt hb).symm)

theorem qmk_eq_of_neg_pt {a b : A.Rep} (ha : (a.2 : HS 2) = -C.pt) (hb : (b.2 : HS 2) = -C.pt) :
    A.qmk a = A.qmk b :=
  A.qmk_eq_qmk.2 ((A.toGlue_of_eq_neg_pt ha).trans (A.toGlue_of_eq_neg_pt hb).symm)

/-- **The point `[σ, t]` does not depend on the chart**: `W_j(σ) = g_ji W_i(σ)` and
`g_ji [cos t p + sin t W_i(σ)] = [cos t p + sin t W_j(σ)]`. -/
theorem elt_eq (i j : ι) {σ : L} (hi : σ ∈ (A.chart i).source) (hj : σ ∈ (A.chart j).source)
    (t : Icc (0 : ℝ) Real.pi) : A.elt Δ i hi t = A.elt Δ j hj t := by
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · exact A.qmk_eq_of_pt (by simp only; rw [← h0, arcPt_zero]) (by simp only; rw [← h0, arcPt_zero])
  rcases eq_or_lt_of_le t.2.2 with hπ | hπ
  · exact A.qmk_eq_of_neg_pt (by simp only; rw [hπ, arcPt_pi]) (by simp only; rw [hπ, arcPt_pi])
  have hWi := Δ.isConeLift_canLift (A.mem i)
  have hWj := Δ.isConeLift_canLift (A.mem j)
  set yi := arcPt C.pt (Δ.canLift (A.chart i) σ) t with hyi
  set yj := arcPt C.pt (Δ.canLift (A.chart j) σ) t with hyj
  have hri : tpMk C.pt (yi : 𝕄) ≠ 0 := tpMk_arcPt_ne_zero _ (hWi.tpMk_ne σ hi) h0 hπ
  have hrj : tpMk C.pt (yj : 𝕄) ≠ 0 := tpMk_arcPt_ne_zero _ (hWj.tpMk_ne σ hj) h0 hπ
  have hdi : (A.chart i).symm (dirOf C.pt (yi : 𝕄)) = σ := by
    rw [hyi, dirOf_arcPt _ (hWi.tpMk_ne σ hi) h0 hπ, hWi.dirOf_eq σ hi, (A.chart i).left_inv hi]
  have hdj : (A.chart j).symm (dirOf C.pt (yj : 𝕄)) = σ := by
    rw [hyj, dirOf_arcPt _ (hWj.tpMk_ne σ hj) h0 hπ, hWj.dirOf_eq σ hj, (A.chart j).left_inv hj]
  letI := C.atlas
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_maximalAtlas (A.mem i) (A.mem j) hi hj
  have hyy : yj = (g : Causal.Flat.lorentz 2) • yi := by
    rw [hyj, hyi, Δ.canLift_smul (A.mem i) hi hj hg, smul_arcPt _ g (hWi.tpMk_ne σ hi)]
  refine A.qmk_eq_qmk.2 ?_
  rw [A.toGlue_of_ne hri, A.toGlue_of_ne hrj]
  refine congrArg Sum.inl (GXGlue.mk_eq_mk_iff.2 ⟨hdi.trans hdj.symm, g, ?_, Subtype.ext hyy⟩)
  simp only
  rw [hdi]
  exact hg

/-- The comparison map in the other direction, on `L × [0, π]`: `(σ, t)` goes to
`[φ_i, cos t p + sin t W_i(σ)]` for a chart `φ_i` at `σ`. -/
def ofSuspFun (q : L × Icc (0 : ℝ) Real.pi) : A.Quot :=
  A.elt Δ (A.covers q.1).choose (A.covers q.1).choose_spec q.2

theorem ofSuspFun_eq (i : ι) {q : L × Icc (0 : ℝ) Real.pi} (hq : q.1 ∈ (A.chart i).source) :
    A.ofSuspFun Δ q = A.elt Δ i hq q.2 :=
  A.elt_eq Δ _ _ _ _ _

theorem continuous_ofSuspFun : Continuous (A.ofSuspFun Δ) := by
  refine continuous_iff_continuousAt.2 fun q₀ => ?_
  obtain ⟨i, hi⟩ := A.covers q₀.1
  set S : Set (L × Icc (0 : ℝ) Real.pi) := {q | q.1 ∈ (A.chart i).source}
  have hS : IsOpen S := (A.chart i).open_source.preimage continuous_fst
  have hW := Δ.isConeLift_canLift (A.mem i)
  have harc : Continuous fun q : S => arcPt C.pt (Δ.canLift (A.chart i) q.1.1) q.1.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hσ : q.1.1 ∈ (A.chart i).source := q.2
    have hWc : ContinuousAt (Δ.canLift (A.chart i)) q.1.1 :=
      hW.continuousOn.continuousAt ((A.chart i).open_source.mem_nhds hσ)
    have hf : ContinuousAt (fun q : S => (Δ.canLift (A.chart i) q.1.1, ((q.1.2 : ℝ)))) q :=
      (ContinuousAt.comp (g := Δ.canLift (A.chart i)) (f := fun q : S => q.1.1) hWc
        (continuous_fst.comp continuous_subtype_val).continuousAt).prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt
    exact (continuousAt_arcPt C.pt (hW.tpMk_ne _ hσ) _).comp (f := fun q : S =>
      (Δ.canLift (A.chart i) q.1.1, ((q.1.2 : ℝ)))) hf
  have hon : ContinuousOn (A.ofSuspFun Δ) S := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : S.restrict (A.ofSuspFun Δ) = fun q : S => A.elt Δ i q.2 q.1.2 :=
      funext fun q => A.ofSuspFun_eq Δ i q.2
    rw [heq]
    exact A.continuous_qmk.comp (continuous_sigmaMk.comp (harc.subtype_mk _))
  exact hon.continuousAt (hS.mem_nhds hi)

/-- **The comparison map** `BiSusp L → ⊔ 𝔢(U_i) / ∼`, `[σ, t] ↦ [φ_i, cos t p + sin t W_i(σ)]`. -/
def ofSusp : BiSusp L → A.Quot :=
  Quotient.lift (A.ofSuspFun Δ) (by
    rintro ⟨σ, t⟩ ⟨σ', t'⟩ h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h]
    · exact A.qmk_eq_of_pt (by simp only; rw [h1, arcPt_zero]) (by simp only; rw [h2, arcPt_zero])
    · exact A.qmk_eq_of_neg_pt (by simp only; rw [h1, arcPt_pi]) (by simp only; rw [h2, arcPt_pi]))

theorem continuous_ofSusp : Continuous (A.ofSusp Δ) :=
  (A.continuous_ofSuspFun Δ).quotient_lift _

theorem ofSusp_mk (i : ι) {σ : L} (hσ : σ ∈ (A.chart i).source) (t : Icc (0 : ℝ) Real.pi) :
    A.ofSusp Δ (BiSusp.mk σ t) = A.elt Δ i hσ t :=
  A.ofSuspFun_eq Δ i (q := (σ, t)) hσ

theorem toSusp_ofSusp (x : BiSusp L) : A.toSusp Δ (A.ofSusp Δ x) = x := by
  obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective x
  obtain ⟨i, hi⟩ := A.covers σ
  rw [A.ofSusp_mk Δ i hi, elt, A.toSusp_qmk]
  show (Δ.cone (A.chart i) (A.mem i)).symm (arcPt C.pt (Δ.canLift (A.chart i) σ) t) =
    BiSusp.mk σ t
  rcases eq_or_lt_of_le t.2.1 with h0 | h0
  · haveI := C.nonempty
    rw [← h0, arcPt_zero, Δ.cone_symm_pt, BiSusp.north, BiSusp.mk_eq_mk]
    exact Or.inr (Or.inl ⟨rfl, h0.symm⟩)
  rcases eq_or_lt_of_le t.2.2 with hπ | hπ
  · haveI := C.nonempty
    rw [hπ, arcPt_pi, Δ.cone_symm_neg_pt, BiSusp.south, BiSusp.mk_eq_mk]
    exact Or.inr (Or.inr ⟨rfl, hπ⟩)
  exact (Δ.cone (A.chart i) (A.mem i)).left_inv ⟨(σ, t), ⟨hi, h0, hπ⟩, rfl⟩

theorem ofSusp_toSusp (z : A.Quot) : A.ofSusp Δ (A.toSusp Δ z) = z := by
  obtain ⟨⟨i, y, hy⟩, rfl⟩ := A.qmk_surjective z
  rw [A.toSusp_qmk]
  simp only
  by_cases h : tpMk C.pt (y : 𝕄) ≠ 0
  · have htgt : y ∈ (Δ.cone (A.chart i) (A.mem i)).target :=
      ⟨h, (mem_ePiece_iff_of_ne h).1 hy⟩
    obtain ⟨q, hq, hqz⟩ := (Δ.cone (A.chart i) (A.mem i)).map_target htgt
    rw [← hqz, BiSusp.mk'_eq_mk, A.ofSusp_mk Δ i hq.1, elt]
    congr 2
    apply Subtype.ext
    have := (Δ.cone (A.chart i) (A.mem i)).right_inv htgt
    rw [← hqz] at this
    exact this
  · obtain ⟨σ, hσ⟩ : ∃ σ, σ ∈ (A.chart i).source := by
      rcases eq_or_eq_neg_of_tpMk_eq_zero h with h' | h' <;>
      · have hy' := hy
        simp only [ePiece, mem_iUnion] at hy'
        obtain ⟨v, hv, -⟩ := hy'
        exact ⟨_, (A.chart i).map_target hv⟩
    rcases eq_or_eq_neg_of_tpMk_eq_zero h with h' | h'
    · subst h'
      haveI := C.nonempty
      rw [Δ.cone_symm_pt, show BiSusp.north L = BiSusp.mk σ ⟨0, le_rfl, Real.pi_pos.le⟩ from
        BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨rfl, rfl⟩)), A.ofSusp_mk Δ i hσ]
      exact A.qmk_eq_of_pt (by simp only; rw [arcPt_zero]) rfl
    · subst h'
      haveI := C.nonempty
      rw [Δ.cone_symm_neg_pt, show BiSusp.south L = BiSusp.mk σ ⟨Real.pi, Real.pi_pos.le, le_rfl⟩
        from BiSusp.mk_eq_mk.2 (Or.inr (Or.inr ⟨rfl, rfl⟩)), A.ofSusp_mk Δ i hσ]
      exact A.qmk_eq_of_neg_pt (by simp only; rw [arcPt_pi]) rfl

end LinkAtlas

end Model

/-! ## 6. The topology at the vertices, and the homeomorphism -/

section Homeo

theorem arcAngle_mem_Icc (p : HS 2) (y w : 𝕄) : arcAngle p y w ∈ Icc 0 Real.pi := by
  refine ⟨Complex.arg_nonneg_iff.2 ?_, Complex.arg_le_pi _⟩
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
    mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

theorem GammaLinkCircle.compactSpace (C : GammaLinkCircle L) : CompactSpace L :=
  (Classical.choice C.isCircle).symm.compactSpace

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **A chart is pole-bounded** for `Δ` when its canonical lift stays in a compact subset of
`{w : [w] ≠ 0}`: `‖[W(σ)]‖ ≥ m > 0` and `‖W(σ)‖ ≤ M` on its source. This is what makes the
quotient topology of `𝔢(U)` at `p` and `−p` the cone topology. -/
def IsPoleBounded (c : OpenPartialHomeomorph L (Link C.pt)) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ ∀ σ ∈ c.source, m ≤ ‖tpMk C.pt (Δ.canLift c σ)‖ ∧ ‖Δ.canLift c σ‖ ≤ M

/-- **Relatively compact sub-charts are pole-bounded** (for every `Δ`): if `c` agrees with a chart
`c'` of the maximal atlas on its source, and `c.source ⊆ K ⊆ c'.source` with `K` compact. -/
theorem isPoleBounded_of_isCompact {c c' : OpenPartialHomeomorph L (Link C.pt)}
    (hc' : c' ∈ C.maxAtlas) {K : Set L} (hK : IsCompact K) (hcK : c.source ⊆ K)
    (hKc' : K ⊆ c'.source) (heq : EqOn c c' c.source) : Δ.IsPoleBounded c := by
  have hW : ∀ σ ∈ c.source, Δ.canLift c σ = Δ.canLift c' σ := fun σ hσ => by
    have hh : ∀ᶠ z in 𝓝 σ, c z = (1 : GammaP C.pt) • c' z := by
      filter_upwards [c.open_source.mem_nhds hσ] with z hz
      rw [one_smul]; exact heq hz
    rw [Δ.canLift_smul hc' (hKc' (hcK hσ)) hσ hh]
    rfl
  have hc'W := (Δ.isConeLift_canLift hc').continuousOn.mono hKc'
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · refine ⟨1, 0, one_pos, fun σ hσ => ?_⟩
    have := hcK hσ
    rw [hKe] at this
    exact absurd this (notMem_empty σ)
  obtain ⟨σ₁, hσ₁, hmin⟩ := hK.exists_isMinOn hKne
    ((continuous_tpMk C.pt).norm.comp_continuousOn hc'W)
  obtain ⟨σ₂, -, hmax⟩ := hK.exists_isMaxOn hKne (continuous_norm.comp_continuousOn hc'W)
  refine ⟨‖tpMk C.pt (Δ.canLift c' σ₁)‖, ‖Δ.canLift c' σ₂‖,
    norm_pos_iff.2 ((Δ.isConeLift_canLift hc').tpMk_ne _ (hKc' hσ₁)), fun σ hσ => ?_⟩
  rw [hW σ hσ]
  exact ⟨hmin (hcK hσ), hmax (hcK hσ)⟩

/-- **On `𝔢(U)`, the inverse cone chart is continuous**, at `p` and `−p` included, for a
pole-bounded chart. -/
theorem continuous_cone_symm_ePiece {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    (hb : Δ.IsPoleBounded c) :
    Continuous fun y : ePiece C.pt c.target => (Δ.cone c hc).symm (y : HS 2) := by
  haveI := C.compactSpace
  haveI := C.nonempty
  obtain ⟨m, M, hm, hbd⟩ := hb
  have hbound : ∀ y : HS 2, y ∈ ePiece C.pt c.target → tpMk C.pt (y : 𝕄) ≠ 0 →
      m ≤ ‖tpMk C.pt (Δ.canLift c (c.symm (dirOf C.pt (y : 𝕄))))‖ ∧
        ‖Δ.canLift c (c.symm (dirOf C.pt (y : 𝕄)))‖ ≤ M := fun y hy h =>
    hbd _ (c.map_target ((mem_ePiece_iff_of_ne h).1 hy))
  have hval : ∀ y : HS 2, ((Δ.cone c hc).symm y : BiSusp L) = BiSusp.mk
      (c.symm (dirOf C.pt (y : 𝕄))) ⟨arcAngle C.pt y (Δ.canLift c (c.symm (dirOf C.pt (y : 𝕄)))),
        arcAngle_mem_Icc _ _ _⟩ := fun y => by
    rw [cone_symm_apply]
    congr 1
    exact Subtype.ext (coe_projIcc_of_mem (arcAngle_mem_Icc _ _ _))
  refine continuous_iff_continuousAt.2 fun ⟨y, hy⟩ => ?_
  by_cases h : tpMk C.pt (y : 𝕄) ≠ 0
  · have htgt : y ∈ (Δ.cone c hc).target := ⟨h, (mem_ePiece_iff_of_ne h).1 hy⟩
    exact ((Δ.cone c hc).continuousAt_symm htgt).comp continuous_subtype_val.continuousAt
  rcases eq_or_eq_neg_of_tpMk_eq_zero h with rfl | rfl
  · intro N hN
    simp only at hN
    rw [Δ.cone_symm_pt hc, BiSusp.north] at hN
    obtain ⟨ε, hε, hεN⟩ := BiSusp.exists_tube (Or.inl rfl) hN
    have hev := (continuous_subtype_val.continuousAt (x := (⟨C.pt, hy⟩ :
      ePiece C.pt c.target))).eventually (eventually_arcAngle_lt C.pt (M := M) hm hε)
    refine Filter.mem_map.2 ?_
    filter_upwards [hev] with y' hy'
    show (Δ.cone c hc).symm (y' : HS 2) ∈ N
    rw [hval]
    refine hεN _ _ ?_
    have h1 := hy' _ (hbound _ y'.2)
    have h2 := (arcAngle_mem_Icc C.pt ((y' : HS 2) : 𝕄)
      (Δ.canLift c (c.symm (dirOf C.pt ((y' : HS 2) : 𝕄))))).1
    simp only [sub_zero]
    rw [abs_of_nonneg h2]
    exact h1
  · intro N hN
    simp only at hN
    rw [Δ.cone_symm_neg_pt hc, BiSusp.south] at hN
    obtain ⟨ε, hε, hεN⟩ := BiSusp.exists_tube (Or.inr rfl) hN
    have hev := (continuous_subtype_val.continuousAt (x := (⟨-C.pt, hy⟩ :
      ePiece C.pt c.target))).eventually (eventually_lt_arcAngle C.pt (M := M) hm hε)
    refine Filter.mem_map.2 ?_
    filter_upwards [hev] with y' hy'
    show (Δ.cone c hc).symm (y' : HS 2) ∈ N
    rw [hval]
    refine hεN _ _ ?_
    have h1 := hy' _ (hbound _ y'.2)
    have h2 := (arcAngle_mem_Icc C.pt ((y' : HS 2) : 𝕄)
      (Δ.canLift c (c.symm (dirOf C.pt ((y' : HS 2) : 𝕄))))).2
    simp only
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    linarith

end GammaLinkCircle.DevData

namespace LinkAtlas

variable {ι : Type*} (A : LinkAtlas C ι) (Δ : C.DevData)

theorem continuous_toSusp (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) : Continuous (A.toSusp Δ) := by
  refine Continuous.quotient_lift ?_ _
  have heq : (fun a => Δ.toSusp₀ (A.toGlue a)) =
      fun a : A.Rep => (Δ.cone (A.chart a.1) (A.mem a.1)).symm (a.2 : HS 2) :=
    funext fun a => A.toSusp_qmk Δ a
  rw [heq]
  exact continuous_sigma fun i => Δ.continuous_cone_symm_ePiece (A.mem i) (hb i)

/-- **The paper's quotient is `GX.BiSusp L`** (DEC-225 (d)), for an atlas of pole-bounded charts
and any developing data `Δ`. -/
def homeomorph (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) : A.Quot ≃ₜ BiSusp L where
  toFun := A.toSusp Δ
  invFun := A.ofSusp Δ
  left_inv := A.ofSusp_toSusp Δ
  right_inv := A.toSusp_ofSusp Δ
  continuous_toFun := A.continuous_toSusp Δ hb
  continuous_invFun := A.continuous_ofSusp Δ

/-- **A relatively compact atlas**: each `φ_i` is the restriction of a chart `φ'_i` of the maximal
atlas to its source, `U_i ⊆ K_i ⊆ U'_i` with `K_i` compact (the atlases the paper's « open
domains `U_i` » suggest; every `L` has one, `GX.LinkAtlas.exists_isRelCompact`). It does not
involve `Δ`. -/
def IsRelCompact : Prop :=
  ∀ i, ∃ c' ∈ C.maxAtlas, ∃ K : Set L, IsCompact K ∧ (A.chart i).source ⊆ K ∧ K ⊆ c'.source ∧
    EqOn (A.chart i) c' (A.chart i).source

theorem IsRelCompact.isPoleBounded {A : LinkAtlas C ι} (hA : A.IsRelCompact) (i : ι) :
    Δ.IsPoleBounded (A.chart i) := by
  obtain ⟨c', hc', K, hK, h1, h2, h3⟩ := hA i
  exact Δ.isPoleBounded_of_isCompact hc' hK h1 h2 h3

/-- **The theorem (DEC-225 (d))**: for a relatively compact `(Γ_p, ℓ(p))`-atlas of `L` and every
developing data `Δ`, the quotient `⊔ 𝔢(U_i) / ∼` is homeomorphic to `𝔢(L) = GX.BiSusp L`; the
homeomorphism is, on each `𝔢(U_i)`, the inverse of the cone chart over `φ_i`, a chart of
`suspAtlas Δ` (`homeomorph_qmk`, `cone_homeomorph_qmk`), and it sends `p`, `−p` to the apices
`p̄`, `−p̄` (`homeomorph_qmk_pt`, `homeomorph_qmk_neg_pt`). -/
def homeomorphOfRelCompact {A : LinkAtlas C ι} (hA : A.IsRelCompact) : A.Quot ≃ₜ BiSusp L :=
  A.homeomorph Δ fun i => IsRelCompact.isPoleBounded Δ hA i

theorem homeomorph_qmk (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) (a : A.Rep) :
    A.homeomorph Δ hb (A.qmk a) = (Δ.cone (A.chart a.1) (A.mem a.1)).symm (a.2 : HS 2) :=
  A.toSusp_qmk Δ a

/-- **HS-compatibility**: on `𝔢(U_i) ∖ {±p}`, the cone chart over `φ_i` (a chart of `suspAtlas Δ`)
reads the homeomorphism as the identity, `q ↦ q`; hence every chart of `suspAtlas Δ` reads it as
an element of `Γ_p` near every point (`GX.GammaLinkCircle.DevData.suspAtlas_eventually_eq_smul`). -/
theorem cone_homeomorph_qmk (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) (a : A.Rep)
    (ha : tpMk C.pt ((a.2 : HS 2) : 𝕄) ≠ 0) :
    Δ.cone (A.chart a.1) (A.mem a.1) (A.homeomorph Δ hb (A.qmk a)) = a.2 := by
  rw [A.homeomorph_qmk]
  exact (Δ.cone (A.chart a.1) (A.mem a.1)).right_inv ⟨ha, (mem_ePiece_iff_of_ne ha).1 a.2.2⟩

theorem homeomorph_qmk_pt (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) (a : A.Rep)
    (ha : (a.2 : HS 2) = C.pt) :
    haveI := C.nonempty
    A.homeomorph Δ hb (A.qmk a) = BiSusp.north L := by
  rw [A.homeomorph_qmk, ha, Δ.cone_symm_pt]

theorem homeomorph_qmk_neg_pt (hb : ∀ i, Δ.IsPoleBounded (A.chart i)) (a : A.Rep)
    (ha : (a.2 : HS 2) = -C.pt) :
    haveI := C.nonempty
    A.homeomorph Δ hb (A.qmk a) = BiSusp.south L := by
  rw [A.homeomorph_qmk, ha, Δ.cone_symm_neg_pt]

end LinkAtlas

end Homeo

/-! ## 7. Instances -/

section Instances

variable {L : Type*} [TopologicalSpace L]

namespace LinkAtlas

/-- **Every `(Γ_p, ℓ(p))`-circle has a relatively compact atlas** (indexed by `L`: at `σ`, the
chart of the structure at `σ` restricted to the interior of a compact neighbourhood), so
`GX.LinkAtlas.homeomorphOfRelCompact` is never vacuous. -/
theorem exists_isRelCompact (C : GammaLinkCircle L) : ∃ A : LinkAtlas C L, A.IsRelCompact := by
  haveI := C.compactSpace
  haveI : T2Space L := (Classical.choice C.isCircle).isEmbedding.t2Space
  letI := C.atlas
  haveI := C.hasGroupoid
  have hK : ∀ σ : L, ∃ K ∈ 𝓝 σ, K ⊆ (chartAt (Link C.pt) σ).source ∧ IsCompact K := fun σ =>
    local_compact_nhds ((chartAt _ σ).open_source.mem_nhds (mem_chart_source _ σ))
  choose K hKn hKs hKc using hK
  refine ⟨⟨fun σ => (chartAt (Link C.pt) σ).restr (interior (K σ)),
    fun σ => restr_mem_maximalAtlas _
      ((gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas σ) isOpen_interior,
    fun σ => ⟨σ, ?_⟩⟩, fun σ => ⟨chartAt _ σ,
      (gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas σ, K σ, hKc σ, ?_, hKs σ, ?_⟩⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior]
    exact ⟨mem_chart_source _ σ, mem_interior_iff_mem_nhds.2 (hKn σ)⟩
  · rw [OpenPartialHomeomorph.restr_source' _ _ isOpen_interior]
    exact fun x hx => interior_subset hx.2
  · intro x _
    rfl

/-- **The tautological one-chart atlas** of the regular link `ℓ(p)`: the identity chart. -/
def regular (p : HS 2) : LinkAtlas (GammaLinkCircle.regular p) Unit where
  chart _ := OpenPartialHomeomorph.refl (Link p)
  mem _ := by
    letI := (GammaLinkCircle.regular p).atlas
    haveI := (GammaLinkCircle.regular p).hasGroupoid
    exact (gxGroupoid (GammaP p) (Link p)).chart_mem_maximalAtlas (Classical.arbitrary (Link p))
  covers _ := ⟨(), mem_univ _⟩

theorem regular_isRelCompact (p : HS 2) : (regular p).IsRelCompact := by
  haveI := (GammaLinkCircle.regular p).compactSpace
  exact fun _ => ⟨_, (regular p).mem (), univ, isCompact_univ, subset_univ _, subset_univ _,
    fun _ _ => rfl⟩

theorem mem_ePiece_univ (p : HS 2) (y : HS 2) : y ∈ ePiece p (univ : Set (Link p)) := by
  have hy : y ∈ ⋃ v : Link p, suspSeg p v := by rw [iUnion_suspSeg]; exact mem_univ y
  obtain ⟨v, hv⟩ := mem_iUnion.1 hy
  exact mem_iUnion₂.2 ⟨v, mem_univ v, hv⟩

theorem regular_toGlue_eq {p : HS 2} {a b : (regular p).Rep}
    (h : (regular p).toGlue a = (regular p).toGlue b) : (a.2 : HS 2) = b.2 := by
  by_cases ha : tpMk p ((a.2 : HS 2) : 𝕄) ≠ 0
  · by_cases hb : tpMk p ((b.2 : HS 2) : 𝕄) ≠ 0
    · rw [(regular p).toGlue_of_ne ha, (regular p).toGlue_of_ne hb] at h
      letI := (GammaLinkCircle.regular p).atlas
      obtain ⟨-, g, hg, hgy⟩ := GXGlue.mk_eq_mk_iff.1 (Sum.inl_injective h)
      have hg1 : g = 1 := GXGlue.eq_of_eventually_smul_eq (mem_univ _) hg
        (Eventually.of_forall fun _ => (one_smul _ _).symm)
      have := congrArg Subtype.val hgy
      rw [hg1, one_smul] at this
      exact this.symm
    · rw [(regular p).toGlue_of_ne ha] at h
      rcases eq_or_eq_neg_of_tpMk_eq_zero hb with hb' | hb'
      · rw [(regular p).toGlue_of_eq_pt hb'] at h; exact absurd h Sum.inl_ne_inr
      · rw [(regular p).toGlue_of_eq_neg_pt hb'] at h; exact absurd h Sum.inl_ne_inr
  · rcases eq_or_eq_neg_of_tpMk_eq_zero ha with ha' | ha'
    · by_cases hb : tpMk p ((b.2 : HS 2) : 𝕄) ≠ 0
      · rw [(regular p).toGlue_of_ne hb, (regular p).toGlue_of_eq_pt ha'] at h
        exact absurd h.symm Sum.inl_ne_inr
      rcases eq_or_eq_neg_of_tpMk_eq_zero hb with hb' | hb'
      · exact ha'.trans hb'.symm
      · rw [(regular p).toGlue_of_eq_pt ha', (regular p).toGlue_of_eq_neg_pt hb'] at h
        simp at h
    · by_cases hb : tpMk p ((b.2 : HS 2) : 𝕄) ≠ 0
      · rw [(regular p).toGlue_of_ne hb, (regular p).toGlue_of_eq_neg_pt ha'] at h
        exact absurd h.symm Sum.inl_ne_inr
      rcases eq_or_eq_neg_of_tpMk_eq_zero hb with hb' | hb'
      · rw [(regular p).toGlue_of_eq_neg_pt ha', (regular p).toGlue_of_eq_pt hb'] at h
        simp at h
      · exact ha'.trans hb'.symm

/-- The map `[q] ↦ q`. -/
def regularToHS (p : HS 2) : (regular p).Quot → HS 2 :=
  Quotient.lift (fun a : (regular p).Rep => (a.2 : HS 2)) fun _ _ h => regular_toGlue_eq h

theorem regularToHS_qmk (p : HS 2) (a : (regular p).Rep) :
    regularToHS p ((regular p).qmk a) = a.2 := rfl

/-- **The instance: for `L = ℓ(p)` with its tautological one-chart atlas, the quotient is `HS²`**,
`[q] ↦ q` (the gluing is trivial: rigidity forces `g = 1`). -/
def regularQuotHomeomorph (p : HS 2) : (regular p).Quot ≃ₜ HS 2 where
  toFun := regularToHS p
  invFun y := (regular p).qmk ⟨(), ⟨y, mem_ePiece_univ p y⟩⟩
  left_inv z := by
    obtain ⟨⟨⟨⟩, y, hy⟩, rfl⟩ := (regular p).qmk_surjective z
    rw [regularToHS_qmk]
  right_inv _ := rfl
  continuous_toFun := Continuous.quotient_lift (continuous_sigma fun _ => continuous_subtype_val) _
  continuous_invFun :=
    (regular p).continuous_qmk.comp (continuous_sigmaMk.comp (continuous_id.subtype_mk _))

/-- For every developing data `Δ` of `ℓ(p)`, the quotient over the tautological atlas is
`BiSusp ℓ(p)` (the theorem) and `HS²` (the instance): `𝔢(ℓ(p))` is `HS²` once more, now as the
paper's quotient. -/
def regularSuspHomeomorph (p : HS 2) (Δ : (GammaLinkCircle.regular p).DevData) :
    BiSusp (Link p) ≃ₜ HS 2 :=
  ((regular p).homeomorphOfRelCompact Δ (regular_isRelCompact p)).symm.trans
    (regularQuotHomeomorph p)

end LinkAtlas

end Instances

/-! ## 8. Off the vertices: the gluing `C.Glue` over the maximal atlas is `𝔢(L) ∖ {p̄, −p̄}` -/

section Regular

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable (Δ : C.DevData)

/-- **Chart changes of the cone charts, forward**: if `c' = h • c` near the base point of `x`, then
`cone c' x = h • cone c x`. -/
theorem cone_smul {c c' : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    (hc' : c' ∈ C.maxAtlas) {q : L × Icc (0 : ℝ) Real.pi} (hq : q ∈ BiSusp.regSet c.source)
    (hq' : q.1 ∈ c'.source) {h : GammaP C.pt} (hh : ∀ᶠ z in 𝓝 q.1, c' z = h • c z) :
    Δ.cone c' hc' (BiSusp.mk' q) = (h : Causal.Flat.lorentz 2) • Δ.cone c hc (BiSusp.mk' q) := by
  show arcPt C.pt (Δ.canLift c' q.1) q.2 = (h : Causal.Flat.lorentz 2) •
    arcPt C.pt (Δ.canLift c q.1) q.2
  rw [Δ.canLift_smul hc hq.1 hq' hh,
    smul_arcPt _ h ((Δ.isConeLift_canLift hc).tpMk_ne _ hq.1)]

theorem cone_mem_hsReg {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    {x : BiSusp L} (hx : x ∈ (Δ.cone c hc).source) : tpMk C.pt ((Δ.cone c hc x : HS 2) : 𝕄) ≠ 0 :=
  ((Δ.cone c hc).map_source hx).1

theorem dirOf_cone_mem {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    {x : BiSusp L} (hx : x ∈ (Δ.cone c hc).source) :
    dirProj C.pt ⟨_, Δ.cone_mem_hsReg hc hx⟩ ∈ c.target :=
  ((Δ.cone c hc).map_source hx).2

/-- The point `[c, x, cone_c(x)]` of the gluing, for `x` in the source of the cone chart. -/
def regMk {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas) {x : BiSusp L}
    (hx : x ∈ (Δ.cone c hc).source) : C.Glue :=
  letI := C.atlas
  GXGlue.mk (π := dirProj C.pt) c hc (c.symm (dirProj C.pt ⟨_, Δ.cone_mem_hsReg hc hx⟩))
    ⟨_, Δ.cone_mem_hsReg hc hx⟩ (c.map_target (Δ.dirOf_cone_mem hc hx))
    (c.right_inv (Δ.dirOf_cone_mem hc hx)).symm

theorem symm_dirOf_cone {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    {q : L × Icc (0 : ℝ) Real.pi} (hq : q ∈ BiSusp.regSet c.source) :
    c.symm (dirOf C.pt ((Δ.cone c hc (BiSusp.mk' q) : HS 2) : 𝕄)) = q.1 := by
  have hW := Δ.isConeLift_canLift hc
  show c.symm (dirOf C.pt (arcPt C.pt (Δ.canLift c q.1) q.2 : 𝕄)) = q.1
  rw [dirOf_arcPt _ (hW.tpMk_ne _ hq.1) hq.2.1 hq.2.2, hW.dirOf_eq _ hq.1, c.left_inv hq.1]

/-- `regMk` does not depend on the chart. -/
theorem regMk_eq {c c' : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    (hc' : c' ∈ C.maxAtlas) {x : BiSusp L} (hx : x ∈ (Δ.cone c hc).source)
    (hx' : x ∈ (Δ.cone c' hc').source) : Δ.regMk hc hx = Δ.regMk hc' hx' := by
  obtain ⟨q, hq, rfl⟩ := hx
  have hq' : q ∈ BiSusp.regSet c'.source := by
    obtain ⟨q', hq', hqq⟩ := hx'
    rwa [BiSusp.mk'_injOn_regSet ⟨trivial, hq'.2⟩ ⟨trivial, hq.2⟩ hqq] at hq'
  letI := C.atlas
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_maximalAtlas hc hc' hq.1 hq'.1
  refine GXGlue.mk_eq_mk_iff.2 ⟨?_, g, ?_, Subtype.ext ?_⟩
  · exact (Δ.symm_dirOf_cone hc hq).trans (Δ.symm_dirOf_cone hc' hq').symm
  · simp only [dirProj_apply]
    rw [Δ.symm_dirOf_cone hc hq]
    exact hg
  · exact Δ.cone_smul hc hc' hq hq'.1 hg

/-- **The inverse map** `𝔢(L) ∖ {p̄, −p̄} → C.Glue`, through the cone chart at the base point. -/
def regToGlue (x : ↥((BiSusp.poles L)ᶜ)) : C.Glue :=
  letI := C.atlas
  haveI := C.hasGroupoid
  have hx : (x : BiSusp L) ∈ BiSusp.mk' '' BiSusp.regSet univ := by
    rw [BiSusp.image_mk'_regSet_univ]; exact x.2
  Δ.regMk ((gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas hx.choose.1)
    ⟨hx.choose, ⟨mem_chart_source _ _, hx.choose_spec.1.2⟩, hx.choose_spec.2⟩

theorem regToGlue_eq {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    (x : ↥((BiSusp.poles L)ᶜ)) (hx : (x : BiSusp L) ∈ (Δ.cone c hc).source) :
    Δ.regToGlue x = Δ.regMk hc hx := by
  unfold regToGlue
  exact Δ.regMk_eq _ _ _ hx

theorem glueToSusp_regMk {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    {x : BiSusp L} (hx : x ∈ (Δ.cone c hc).source) : Δ.glueToSusp (Δ.regMk hc hx) = x :=
  (Δ.cone c hc).left_inv hx

theorem glueToSusp_notMem_poles (z : C.Glue) : Δ.glueToSusp z ∉ BiSusp.poles L := by
  letI := C.atlas
  obtain ⟨c, hc, x, y, hx, hy, rfl⟩ := GXGlue.exists_eq_mk (π := dirProj C.pt) z
  have htgt : (y : HS 2) ∈ (Δ.cone c hc).target :=
    ⟨y.2, by rw [← dirProj_apply, hy]; exact c.map_source hx⟩
  obtain ⟨q, hq, hqz⟩ := (Δ.cone c hc).map_target htgt
  show (Δ.cone c hc).symm (y : HS 2) ∈ (BiSusp.poles L)ᶜ
  rw [← BiSusp.image_mk'_regSet_univ, ← hqz]
  exact ⟨q, ⟨trivial, hq.2⟩, rfl⟩

/-- `C.Glue → 𝔢(L) ∖ {p̄, −p̄}`. -/
def glueToReg (z : C.Glue) : ↥((BiSusp.poles L)ᶜ) :=
  ⟨Δ.glueToSusp z, Δ.glueToSusp_notMem_poles z⟩

theorem regToGlue_glueToReg (z : C.Glue) : Δ.regToGlue (Δ.glueToReg z) = z := by
  letI := C.atlas
  obtain ⟨c, hc, x, y, hx, hy, rfl⟩ := GXGlue.exists_eq_mk (π := dirProj C.pt) z
  have htgt : (y : HS 2) ∈ (Δ.cone c hc).target :=
    ⟨y.2, by rw [← dirProj_apply, hy]; exact c.map_source hx⟩
  have hsrc := (Δ.cone c hc).map_target htgt
  rw [Δ.regToGlue_eq hc _ hsrc]
  have hr := (Δ.cone c hc).right_inv htgt
  refine GXGlue.mk_eq_mk_iff.2 ⟨?_, 1, Eventually.of_forall fun _ => (one_smul _ _).symm, ?_⟩
  · have hg : (Δ.glueToReg (GXGlue.mk c hc x y hx hy) : BiSusp L) = (Δ.cone c hc).symm y := rfl
    simp only [dirProj_apply, hg]
    rw [hr, ← dirProj_apply, hy, c.left_inv hx]
  · rw [one_smul]
    exact Subtype.ext hr.symm

theorem glueToReg_regToGlue (x : ↥((BiSusp.poles L)ᶜ)) : Δ.glueToReg (Δ.regToGlue x) = x := by
  letI := C.atlas
  haveI := C.hasGroupoid
  apply Subtype.ext
  obtain ⟨q, hq, hqx⟩ : (x : BiSusp L) ∈ BiSusp.mk' '' BiSusp.regSet univ := by
    rw [BiSusp.image_mk'_regSet_univ]; exact x.2
  have hc := (gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas q.1
  have hx : (x : BiSusp L) ∈ (Δ.cone _ hc).source := by
    rw [← hqx]
    exact ⟨q, ⟨mem_chart_source _ _, hq.2⟩, rfl⟩
  show Δ.glueToSusp (Δ.regToGlue x) = x
  rw [Δ.regToGlue_eq hc x hx]
  exact Δ.glueToSusp_regMk hc hx

theorem continuous_glueToReg : Continuous Δ.glueToReg := by
  letI := C.atlas
  refine Continuous.subtype_mk ?_ _
  refine Continuous.quotient_lift (continuous_sigma fun c => ?_) _
  refine (Δ.cone c.1 c.2).continuousOn_symm.comp_continuous
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) ?_
  rintro ⟨⟨x, y⟩, hx, hy⟩
  exact ⟨y.2, by rw [← dirProj_apply, hy]; exact c.1.map_source hx⟩

theorem continuous_regToGlue : Continuous Δ.regToGlue := by
  letI := C.atlas
  haveI := C.hasGroupoid
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨q, hq, hqx⟩ : (x₀ : BiSusp L) ∈ BiSusp.mk' '' BiSusp.regSet univ := by
    rw [BiSusp.image_mk'_regSet_univ]; exact x₀.2
  have hc := (gxGroupoid (GammaP C.pt) (Link C.pt)).chart_mem_maximalAtlas q.1
  set c := chartAt (Link C.pt) q.1
  set S : Set ↥((BiSusp.poles L)ᶜ) := Subtype.val ⁻¹' (Δ.cone c hc).source
  have hS : IsOpen S := (Δ.cone c hc).open_source.preimage continuous_subtype_val
  have hx₀ : x₀ ∈ S := by
    show (x₀ : BiSusp L) ∈ (Δ.cone c hc).source
    rw [← hqx]
    exact ⟨q, ⟨mem_chart_source _ _, hq.2⟩, rfl⟩
  have hon : ContinuousOn Δ.regToGlue S := by
    rw [continuousOn_iff_continuous_restrict]
    have heq : S.restrict Δ.regToGlue = fun x : S => Δ.regMk hc x.2 :=
      funext fun x => Δ.regToGlue_eq hc x.1 x.2
    rw [heq]
    have hf : Continuous fun x : S => (⟨⟨Δ.cone c hc x.1.1, Δ.cone_mem_hsReg hc x.2⟩,
        Δ.dirOf_cone_mem hc x.2⟩ : (dirProj C.pt).piece c.target) := by
      refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact (Δ.cone c hc).continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) fun x => x.2
    exact (GXGlue.continuous_mkSymm c hc).comp hf
  exact hon.continuousAt (hS.mem_nhds hx₀)

/-- **Off the vertices, the gluing over the maximal atlas is `𝔢(L) ∖ {p̄, −p̄}`**: `C.Glue`
(the strict `GX.GXGlue` at `G = Γ_p`, `X = ℓ(p)`, `Y = HS² ∖ {±p}`; germ-wise relation, DEC-213)
is homeomorphic to the regular part of `GX.BiSusp L`, for every developing data `Δ`. -/
def glueHomeomorph : C.Glue ≃ₜ ↥((BiSusp.poles L)ᶜ) where
  toFun := Δ.glueToReg
  invFun := Δ.regToGlue
  left_inv := Δ.regToGlue_glueToReg
  right_inv := Δ.glueToReg_regToGlue
  continuous_toFun := Δ.continuous_glueToReg
  continuous_invFun := Δ.continuous_regToGlue

/-- **HS-isomorphism, in charts**: the chart of `C.Glue` defined by a chart `c` of `L`
(`GX.GXGlue.chart`, into `HS² ∖ {±p}`) is the cone chart of `c` (a chart of `suspAtlas Δ`)
composed with the homeomorphism: chart changes on both sides are the same elements of `Γ_p`. -/
theorem cone_glueHomeomorph {c : OpenPartialHomeomorph L (Link C.pt)} (hc : c ∈ C.maxAtlas)
    {z : C.Glue} (hz : (letI := C.atlas; GXGlue.proj (π := dirProj C.pt) z) ∈ c.source) :
    Δ.cone c hc (Δ.glueHomeomorph z : BiSusp L) =
      ((letI := C.atlas; GXGlue.chartFun (π := dirProj C.pt) c hc z : HSReg C.pt) : HS 2) := by
  letI := C.atlas
  show Δ.cone c hc (Δ.glueToSusp z) = _
  conv_lhs => rw [← GXGlue.mk_chartFun (hc := hc) hz]
  rw [glueToSusp_mk]
  refine (Δ.cone c hc).right_inv ⟨(GXGlue.chartFun c hc z).2, ?_⟩
  rw [← dirProj_apply, GXGlue.proj_chartFun hz]
  exact c.map_source hz

end GammaLinkCircle.DevData

end Regular

end GX
