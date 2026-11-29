import GX.BBS.KappaModel
import GX.BBS.RP1Circles

/-!
# The regular part `e*(Σ) = e(Σ) ∖ p̄` of the κ-suspension of an HS-surface, through one gluing construction

Target `T-bbs-kappa-suspension` (`roadmap/roadmap.toml`, kind `research`; DEC-214, DEC-216,
DEC-225 (b)). Source `papers/bbs/legacy/labeled/colI_v1.tex`, l.640–659. No ledger label is
anchored here (none is marked). 0 `sorry`; imports the strict `GX.BBS.KappaModel` and
`GX.BBS.RP1Circles` (for `GX.hasGroupoid_comp_of_equivariant`). The vertex `p̄` and the cone
topology are `T-bbs-kappa-suspension-vertex`.

> The HS-surface $\Sigma$ can be understood as the disjoint union of open domains $U_i$ in
> $\HS^2$, glued one to the other by coordinate change maps $g_{ij}$ given by restrictions of
> elements of $\SO_0(1,2)$: $g_{ij}: U_{ij} \subset U_j \to U_{ji} \subset U_i$ (l.640–644)
>
> But $\SO_0(1,2)$ can be considered as the group of isometries of $\AdS_3$ fixing $p$. Hence
> every $g_{ij}$ induces an identification between $e(U_{ij})$ and $e(U_{ji})$. Define
> $e(\Sigma)$ as the disjoint union of the $e(U_i)$, quotiented by the relation identifying $q$ in
> $e(U_{ij})$ with $g_{ij}(q)$ in $e(U_{ji})$. (l.646–651)
>
> The fact that $\Sigma$ is a surface implies that $e(\Sigma) \setminus \bar{p}$ is a
> three-dimensional manifold, homeomorphic to $\Sigma \times \R$. (l.654–656)
>
> the suspension $e(\HS^2)$ is simply the regular AdS-manifold $E(p)$. (l.658–659)

## Main declarations

* **The gluing, once** (DEC-213/214: one construction, any `(G, X)`). For a group `G` acting on
  `X` (rigidly and faithfully: `GX.IsAnalyticAction`), a `G`-space `Y` and an equivariant
  continuous `π : Y → X` (`GX.EquivProj`; the assignment `U ↦ Y_U := π⁻¹(U)`, with
  `Y_{U ∩ V} = Y_U ∩ Y_V` and `Y_{gU} = g · Y_U`: `GX.EquivProj.piece_inter`,
  `GX.EquivProj.piece_smul`), and a `(G, X)`-manifold `M`, **`GX.GXGlue G π M`** is the disjoint
  union over the charts `c` of the maximal atlas of `{(x, y) : x ∈ c.source, π y = c x}`,
  quotiented by `(c, x, y) ∼ (c', x, g • y)` whenever `c' = g • c` near `x` (`GX.GXGlue.setoid`,
  `GX.GXGlue.mk_eq_mk_iff`). It projects continuously onto `M` (`GX.GXGlue.proj`,
  `GX.GXGlue.continuous_proj`, onto when every fibre is nonempty: `GX.GXGlue.proj_surjective`);
  each chart `c` gives a chart `GX.GXGlue.chart` with source `proj⁻¹(c.source)` and target
  `Y_{c.target}`, reading `[c, x, y]` as `y` (`GX.GXGlue.chartFun_mk`); **it is a `(G, Y)`-manifold**
  (`GX.GXGlue.hasGroupoid`, chart changes those of `M`: `GX.GXGlue.chart_eventually_smul_eq`)
  and **Hausdorff** when `M` and `Y` are (`GX.GXGlue.t2Space`). A chart with source `M` gives
  `e*_π(M) ≃ₜ Y_{c(M)}` (`GX.GXGlue.homeomorphOfSourceEqUniv`). **Functor**: an isomorphism
  `f : M ≃ₜ N` of `(G, X)`-manifolds gives `GX.GXGlue.mapHomeomorph`, over `f`
  (`GX.GXGlue.proj_mapHomeomorph`), a `(G, Y)`-morphism (`GX.GXGlue.isGXMorphism_map`), the
  identity in charts (`GX.GXGlue.chartFun_map`), with `GX.GXGlue.map_id`, `GX.GXGlue.map_trans`.
* **The κ-instance.** `Y = E_κ(p₀) ∖ p₀ = GX.kPunct κ d` (open in `X_κ`; `GX.mem_kPunct_iff'`),
  `SO₀(1,d)` acting through `diag(1, A)` (`GX.kPunctAction`), `π = GX.kProj κ d`, `q ↦ [q_w]`
  (equivariant: `GX.lorentz_smul_rayNormalize`), with `Y_U = e(U) ∖ p₀`
  (`GX.mem_piece_kProj_iff`) and nonempty fibres (`GX.exists_kProj_eq`).
  **`e*(Σ) = GX.KSuspReg κ d Σ`**. Its `X_κ`-charts are the charts into `E_κ(p₀) ∖ p₀` followed
  by the inclusion (`GX.kSuspChartedSpace`), **a `(G_κ, X_κ)`-manifold** (`GX.kSusp_hasGroupoid`,
  chart changes `diag(1, A)` through `GX.kLinGroup`) **with charts into `E_κ(p₀) ∖ p₀`**
  (`GX.kSusp_chart_mem_kPunct`). For an HS-surface: `GX.kSuspReg_hsSurface` (Hausdorff, `proj`
  continuous and onto, both structures) and `GX.kSuspReg_functorial` (HS-isomorphisms).
* **Instances.** `e*(HSᵈ) ≃ₜ E_κ(p₀) ∖ p₀` (`GX.kSuspRegHS`, over the projection:
  `GX.kProj_kSuspRegHS`), at `κ = 0` the sheet `x₀ = 1` minus `p₀` (`GX.kSuspRegHS_zero`), at
  `κ = −1` `{x₀ > −1}` in AdS minus `p₀` (`GX.kSuspRegHS_neg_one`); `e*(U) ≃ₜ e(U) ∖ p₀` for every
  open `U` (`GX.kSuspRegOpens`), at `U = ℍ²₊` (`GX.kSuspRegHypPlus`); `HSᵈ` with the two-chart
  atlas `{id, B ·}` (`GX.HSTwoChart`) gives the same space (`GX.kSuspRegTwoChart`,
  `GX.kSuspRegTwoChartEquiv`; at a boost `GX.kSuspRegTwoChartBoost`); the HS-isomorphism `B ·` of
  `HSᵈ` acts on `e*(HSᵈ)` (`GX.kSuspRegSmul`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `Σ` an HS-surface (l.640) | ✓ `[ChartedSpace (HS 2) S] [IsHSSurface S]` (DEC-216); the gluing itself only uses `HasGroupoid`, Hausdorffness of `S` gives that of `e*(S)` |
| the atlas `(U_i)`, chart changes `g_ij` « restrictions of elements of `SO₀(1,2)` » (l.640–644) | ⚠ reading (definitional choice, DEC-213): the maximal atlas, chart changes germ-wise (an element of `SO₀(1,2)` near each point, `gxGroupoid`), SCOPE (a) |
| « `SO₀(1,2)` … isometries of AdS fixing `p` » (l.646–648) | ✓ `diag(1, A)` (`GX.kLorentz`), acting on `E_κ(p₀) ∖ p₀` |
| « `g_ij` induces an identification between `e(U_ij)` and `e(U_ji)` » (l.648–649) | ✓ `GX.kLin_image_kSusp`, and here `Y_{gU} = g · Y_U` |
| the quotient (l.649–651) | ✓ `GX.GXGlue` (off the vertex), SCOPE (a) |
| `e(Σ) ∖ p̄` a 3-manifold (l.654–655) | ✓ a `(G_κ, X_κ)`-manifold, Hausdorff (`kSuspReg_hsSurface`); « `≅ Σ × ℝ` » not formalized, SCOPE (b) |
| `e(HS²) = E(p)` (l.658–659) | ✓ off the vertex: `e*(HSᵈ) ≃ₜ E_κ(p₀) ∖ p₀` (`kSuspRegHS`), in the quadric (KappaModel SCOPE (b)) |
| κ (DEC-214) | ✓ every `κ ∈ ℝ`, every `d`; instances `κ = 0`, `κ = −1` |

## SCOPE (disclosed)

* **(a) The gluing relation.** The paper glues a chosen atlas `(U_i)` by elements `g_ij`, one per
  overlap. On a disconnected overlap an HS-atlas only gives one element per component, so the
  relation of record is germ-wise, over the maximal atlas: `(c, x, y) ∼ (c', x, g • y)` with
  `c' = g • c` near `x` (a definitional choice, DEC-213). The printed relation, on an atlas whose
  chart changes are single elements, identifies the same pairs of representatives from that atlas;
  that the paper's quotient over a sub-atlas is homeomorphic to `GX.GXGlue` is not proved in
  general (every point has a representative in every chart through it,
  `GX.GXGlue.exists_mk_of_mem`), only on the two-chart atlas `{id, B ·}` of `HSᵈ`. Rigidity of `SO₀(1,2)` on `HS²`
  (`GX.isAnalyticAction_hs`) makes the chart maps injective.
* **(b) Not here.** The vertex `p̄`, the cone topology of `e(Σ)` and `e(Σ) ∖ p̄ ≅ Σ × ℝ` (which
  needs a choice of radial trivialisation, NOTES-3+1 N6) are `T-bbs-kappa-suspension-vertex`.
  The gluing at `X = Link p`, `G = Γ_p` (`T-bbs-bisusp-quotient`) is the same `GX.GXGlue`.
* **(c) HS-isomorphisms** (DEC-225 (b)): a homeomorphism both of whose directions are
  `(SO₀(1,2), HS²)`-morphisms (`GX.IsGXMorphism`).
* **(d) AdS versus uAdS**, and `kGroup` as `Isom₀`: as in `GX.BBS.KappaModel`, SCOPE (a)–(b).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal
through `GX.BBS.HSModel`.
-/

noncomputable section

open Set Filter Topology
open scoped Pointwise

namespace GX

universe u v w y z

/-! ### Equivariant projections -/

/-- **An equivariant projection** `π : Y → X` of `G`-spaces: continuous and
`π (g • y) = g • π y`. It encodes the assignment `U ↦ Y_U := π⁻¹(U)` of the gluing. -/
structure EquivProj (G : Type w) (Y : Type y) (X : Type v) [Group G] [TopologicalSpace X]
    [TopologicalSpace Y] [MulAction G X] [MulAction G Y] where
  /-- The map. -/
  toFun : Y → X
  continuous_toFun : Continuous toFun
  map_smul' : ∀ (g : G) (q : Y), toFun (g • q) = g • toFun q

namespace EquivProj

variable {G : Type w} {Y : Type y} {X : Type v} [Group G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

instance : CoeFun (EquivProj G Y X) fun _ => Y → X := ⟨EquivProj.toFun⟩

variable (π : EquivProj G Y X)

theorem continuous : Continuous π := π.continuous_toFun

theorem map_smul (g : G) (q : Y) : π (g • q) = g • π q := π.map_smul' g q

/-- The assignment `U ↦ Y_U = π⁻¹(U)`. -/
def piece (U : Set X) : Set Y := π ⁻¹' U

/-- `Y_U` is open for `U` open. -/
theorem isOpen_piece {U : Set X} (hU : IsOpen U) : IsOpen (π.piece U) :=
  hU.preimage π.continuous

/-- `Y_{U ∩ V} = Y_U ∩ Y_V`. -/
theorem piece_inter (U V : Set X) : π.piece (U ∩ V) = π.piece U ∩ π.piece V := rfl

/-- `Y_{g U} = g · Y_U`. -/
theorem piece_smul (g : G) (U : Set X) : π.piece (g • U) = g • π.piece U := by
  ext q
  simp only [piece, mem_preimage, Set.mem_smul_set_iff_inv_smul_mem, π.map_smul]

end EquivProj

/-! ### The gluing of the `Y_U` over the maximal atlas -/

section Glue

variable (G : Type w) {Y : Type y} {X : Type v} [Group G] [TopologicalSpace X]
  [TopologicalSpace Y] [MulAction G X] [MulAction G Y] [ContinuousConstSMul G X]
  (π : EquivProj G Y X) (M : Type u) [TopologicalSpace M] [ChartedSpace X M]

/-- A representative of a point of the gluing: a chart `c` of the maximal atlas, a point `x` of
its source and a point `y` of `Y_{c x}`, i.e. `π y = c x`. The topology is that of the disjoint
union over the charts of the subspaces `{(x, y) | x ∈ c.source, π y = c x} ⊆ M × Y`. -/
abbrev GXGlue.Rep : Type _ :=
  Σ c : ((gxGroupoid G X).maximalAtlas M),
    {p : M × Y // p.1 ∈ (c : OpenPartialHomeomorph M X).source ∧
      π p.2 = (c : OpenPartialHomeomorph M X) p.1}

/-- The gluing relation, germ-wise: `(c, x, y) ∼ (c', x', y')` iff `x = x'` and `y' = g • y` for
some `g ∈ G` with `c' = g • c` near `x`. -/
def GXGlue.setoid : Setoid (GXGlue.Rep G π M) where
  r a b := a.2.1.1 = b.2.1.1 ∧ ∃ g : G,
    (∀ᶠ z in 𝓝 a.2.1.1, (b.1 : OpenPartialHomeomorph M X) z = g • (a.1 : OpenPartialHomeomorph M X) z) ∧
      b.2.1.2 = g • a.2.1.2
  iseqv := by
    refine ⟨fun a => ⟨rfl, 1, Eventually.of_forall fun _ => (one_smul G _).symm,
      (one_smul G _).symm⟩, ?_, ?_⟩
    · rintro a b ⟨hx, g, hg, hy⟩
      refine ⟨hx.symm, g⁻¹, ?_, ?_⟩
      · rw [← hx]
        filter_upwards [hg] with z hz
        rw [hz, inv_smul_smul]
      · rw [hy, inv_smul_smul]
    · rintro a b c ⟨hx, g, hg, hy⟩ ⟨hx', h, hh, hy'⟩
      refine ⟨hx.trans hx', h * g, ?_, ?_⟩
      · rw [← hx] at hh
        filter_upwards [hg, hh] with z hz hz'
        rw [hz', hz, mul_smul]
      · rw [hy', hy, mul_smul]

/-- **The gluing** `e*_π(M)`: the disjoint union of the `Y_{c(c.source)}` over the charts `c` of
the maximal atlas of `M`, quotiented by the chart changes. -/
def GXGlue : Type _ := Quotient (GXGlue.setoid G π M)

instance : TopologicalSpace (GXGlue G π M) :=
  inferInstanceAs (TopologicalSpace (Quotient (GXGlue.setoid G π M)))

namespace GXGlue

variable {G π M}

/-- The class of `(c, x, y)`. -/
def mk (c : OpenPartialHomeomorph M X) (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (x : M)
    (q : Y) (hx : x ∈ c.source) (hq : π q = c x) : GXGlue G π M :=
  Quotient.mk _ ⟨⟨c, hc⟩, ⟨(x, q), hx, hq⟩⟩

/-- The quotient map. -/
def qmk (a : Rep G π M) : GXGlue G π M := Quotient.mk _ a

theorem qmk_eq_mk (a : Rep G π M) :
    qmk a = mk a.1.1 a.1.2 a.2.1.1 a.2.1.2 a.2.2.1 a.2.2.2 := rfl

theorem continuous_qmk : Continuous (qmk : Rep G π M → GXGlue G π M) :=
  continuous_quotient_mk'

theorem isOpen_iff {s : Set (GXGlue G π M)} : IsOpen s ↔ IsOpen (qmk ⁻¹' s) :=
  (isQuotientMap_quotient_mk' (s := setoid G π M)).isOpen_preimage.symm

theorem exists_eq_mk (z : GXGlue G π M) : ∃ c hc x q hx hq, z = mk (π := π) c hc x q hx hq := by
  induction z using Quotient.inductionOn with
  | h a => exact ⟨a.1.1, a.1.2, a.2.1.1, a.2.1.2, a.2.2.1, a.2.2.2, rfl⟩

theorem mk_eq_mk_iff {c c' : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {hc' : c' ∈ (gxGroupoid G X).maximalAtlas M} {x x' : M} {q q' : Y} {hx : x ∈ c.source}
    {hq : π q = c x} {hx' : x' ∈ c'.source} {hq' : π q' = c' x'} :
    mk c hc x q hx hq = mk c' hc' x' q' hx' hq' ↔
      x = x' ∧ ∃ g : G, (∀ᶠ z in 𝓝 x, c' z = g • c z) ∧ q' = g • q :=
  Quotient.eq

theorem mk_eq_mk {c c' : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {hc' : c' ∈ (gxGroupoid G X).maximalAtlas M} {x : M} {q : Y} {g : G} {hx : x ∈ c.source}
    {hq : π q = c x} {hx' : x ∈ c'.source} {hq' : π (g • q) = c' x}
    (h : ∀ᶠ z in 𝓝 x, c' z = g • c z) :
    mk c hc x q hx hq = mk c' hc' x (g • q) hx' hq' :=
  mk_eq_mk_iff.2 ⟨rfl, g, h, rfl⟩

/-- **The projection** `e*_π(M) → M`, `[c, x, y] ↦ x`. -/
def proj : GXGlue G π M → M :=
  Quotient.lift (fun a : Rep G π M => a.2.1.1) fun _ _ h => h.1

@[simp] theorem proj_mk (c : OpenPartialHomeomorph M X) (hc) (x : M) (q : Y) (hx hq) :
    proj (mk (π := π) c hc x q hx hq) = x := rfl

/-- **The projection is continuous.** -/
theorem continuous_proj : Continuous (proj : GXGlue G π M → M) :=
  Continuous.quotient_lift (continuous_sigma fun _ => continuous_fst.comp continuous_subtype_val) _

omit [ContinuousConstSMul G X] [ChartedSpace X M] in
/-- **Rigidity, read in one chart**: two elements `g, h` with `c' = g • c` and `c' = h • c` near a
point of `c.source` are equal. -/
theorem eq_of_eventually_smul_eq [IsAnalyticAction G X] {c c' : OpenPartialHomeomorph M X}
    {x : M} (hx : x ∈ c.source) {g h : G} (hg : ∀ᶠ z in 𝓝 x, c' z = g • c z)
    (hh : ∀ᶠ z in 𝓝 x, c' z = h • c z) : g = h := by
  obtain ⟨s, hs, hsx⟩ := (hg.and hh).exists_mem
  set W := interior s ∩ c.source
  have hW : IsOpen W := isOpen_interior.inter c.open_source
  have hxW : x ∈ W := ⟨mem_interior_iff_mem_nhds.2 hs, hx⟩
  refine eq_of_eqOn (c.isOpen_image_of_subset_source hW inter_subset_right) ⟨c x, x, hxW, rfl⟩ ?_
  rintro _ ⟨z, hz, rfl⟩
  have := hsx z (interior_subset hz.1)
  exact this.1.symm.trans this.2

/-- Every point over `c.source` has a representative in the chart `c`. -/
theorem exists_mk_of_mem (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (z : GXGlue G π M) (hz : proj z ∈ c.source) :
    ∃ q : Y, ∃ hq : π q = c (proj z), z = mk c hc (proj z) q hz hq := by
  obtain ⟨c', hc', x, q', hx', hq', rfl⟩ := exists_eq_mk z
  simp only [proj_mk] at hz ⊢
  obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_maximalAtlas hc' hc hx' hz
  have hq : π (g • q') = c x := by rw [π.map_smul, hq', hg.self_of_nhds]
  exact ⟨g • q', hq, mk_eq_mk hg⟩

open Classical in
/-- The value of the chart `c` at a point of the gluing: the `y` of its representative in `c`
(any value off `c.source`). -/
def chartFun (c : OpenPartialHomeomorph M X) (hc : c ∈ (gxGroupoid G X).maximalAtlas M)
    (z : GXGlue G π M) : Y :=
  if h : proj z ∈ c.source then (exists_mk_of_mem c hc z h).choose
  else (Quotient.out z : Rep G π M).2.1.2

theorem chartFun_spec {c : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {z : GXGlue G π M} (hz : proj z ∈ c.source) :
    ∃ hq : π (chartFun c hc z) = c (proj z), z = mk c hc (proj z) (chartFun c hc z) hz hq := by
  have h := (exists_mk_of_mem c hc z hz).choose_spec
  unfold chartFun
  rw [dif_pos hz]
  exact h

theorem proj_chartFun {c : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {z : GXGlue G π M} (hz : proj z ∈ c.source) : π (chartFun c hc z) = c (proj z) :=
  (chartFun_spec hz).1

theorem mk_chartFun {c : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {z : GXGlue G π M} (hz : proj z ∈ c.source) :
    mk c hc (proj z) (chartFun c hc z) hz (proj_chartFun hz) = z :=
  (chartFun_spec hz).2.symm

/-- **The chart `c` reads `[c, x, y]` as `y`.** -/
theorem chartFun_mk [IsAnalyticAction G X] {c : OpenPartialHomeomorph M X}
    {hc : c ∈ (gxGroupoid G X).maximalAtlas M} {x : M} {q : Y} {hx : x ∈ c.source}
    {hq : π q = c x} : chartFun c hc (mk c hc x q hx hq) = q := by
  have h := mk_chartFun (c := c) (hc := hc) (z := mk c hc x q hx hq) hx
  obtain ⟨-, g, hg, hgq⟩ := mk_eq_mk_iff.1 h
  have h1 : g = 1 := eq_of_eventually_smul_eq hx hg
    (Eventually.of_forall fun _ => (one_smul G _).symm)
  rw [h1, one_smul] at hgq
  exact hgq.symm

/-- **Chart changes**: if `c = g • c'` near `x`, the chart `c` reads `[c', x, y]` as `g • y`. -/
theorem chartFun_mk_of_eventually [IsAnalyticAction G X] {c c' : OpenPartialHomeomorph M X}
    {hc : c ∈ (gxGroupoid G X).maximalAtlas M} {hc' : c' ∈ (gxGroupoid G X).maximalAtlas M}
    {x : M} {q : Y} {hx : x ∈ c.source} {hx' : x ∈ c'.source} {hq : π q = c' x} {g : G}
    (hg : ∀ᶠ z in 𝓝 x, c z = g • c' z) : chartFun c hc (mk c' hc' x q hx' hq) = g • q := by
  have hq' : π (g • q) = c x := by rw [π.map_smul, hq, hg.self_of_nhds]
  rw [mk_eq_mk (hc' := hc) (hx' := hx) (hq' := hq') hg, chartFun_mk]

/-- **The key openness**: `{z ∈ p⁻¹(c.source) | c(z) ∈ V}` is open for `V` open. -/
theorem isOpen_chartFun_preimage [IsAnalyticAction G X] [ContinuousConstSMul G Y]
    (c : OpenPartialHomeomorph M X) (hc : c ∈ (gxGroupoid G X).maximalAtlas M) {V : Set Y}
    (hV : IsOpen V) :
    IsOpen (proj ⁻¹' c.source ∩ chartFun c hc ⁻¹' V : Set (GXGlue G π M)) := by
  rw [isOpen_iff, isOpen_sigma_iff]
  rintro ⟨c', hc'⟩
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨⟨x, q⟩, hx', hq⟩ ⟨hxc, hV'⟩
  simp only [qmk, mem_preimage] at hxc hV'
  change x ∈ c.source at hxc
  obtain ⟨g, O, hxO, hOs, hO⟩ := exists_smul_eq_of_mem_gxGroupoid
    ((gxGroupoid G X).compatible_of_mem_maximalAtlas hc' hc) hx' hxc
  have key : ∀ x'' ∈ O, ∀ (q'' : Y) (hx'' : x'' ∈ c'.source) (hq'' : π q'' = c' x''),
      chartFun c hc (mk c' hc' x'' q'' hx'' hq'') = g • q'' := fun x'' hx'' q'' _ _ =>
    chartFun_mk_of_eventually (hx := (hOs hx'').2)
      (Filter.mem_of_superset (O.isOpen.mem_nhds hx'') hO)
  refine ⟨Subtype.val ⁻¹' ((O : Set M) ×ˢ ((fun q'' => g • q'') ⁻¹' V)), ?_, ?_, ?_⟩
  · rintro ⟨⟨x'', q''⟩, hx'', hq''⟩ ⟨h1, h2⟩
    refine ⟨(hOs h1).2, ?_⟩
    change chartFun c hc (mk c' hc' x'' q'' hx'' hq'') ∈ V
    rw [key x'' h1 q'' hx'' hq'']
    exact h2
  · exact (O.isOpen.prod (hV.preimage (continuous_const_smul g))).preimage continuous_subtype_val
  · refine ⟨hxO, ?_⟩
    change g • q ∈ V
    have := hV'
    change chartFun c hc (mk c' hc' x q hx' hq) ∈ V at this
    rwa [key x hxO q hx' hq] at this

theorem continuousOn_chartFun [IsAnalyticAction G X] [ContinuousConstSMul G Y]
    (c : OpenPartialHomeomorph M X) (hc : c ∈ (gxGroupoid G X).maximalAtlas M) :
    ContinuousOn (chartFun c hc) (proj ⁻¹' c.source : Set (GXGlue G π M)) :=
  (continuousOn_open_iff (c.open_source.preimage continuous_proj)).2 fun _ hV =>
    isOpen_chartFun_preimage c hc hV

open Classical in
/-- The inverse of the chart `c`: `y ↦ [c, c⁻¹(π y), y]` on `Y_{c.target}` (`z₀` elsewhere). -/
def chartInv (c : OpenPartialHomeomorph M X) (hc : c ∈ (gxGroupoid G X).maximalAtlas M)
    (z₀ : GXGlue G π M) (q : Y) : GXGlue G π M :=
  if h : π q ∈ c.target then
    mk c hc (c.symm (π q)) q (c.map_target h) (by rw [c.right_inv h])
  else z₀

theorem chartInv_of_mem {c : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {z₀ : GXGlue G π M} {q : Y} (h : π q ∈ c.target) :
    chartInv c hc z₀ q = mk c hc (c.symm (π q)) q (c.map_target h) (by rw [c.right_inv h]) :=
  dif_pos h

theorem mk_congr_point {c : OpenPartialHomeomorph M X} {hc : c ∈ (gxGroupoid G X).maximalAtlas M}
    {x x' : M} {q : Y} {hx : x ∈ c.source} {hq : π q = c x} {hx' : x' ∈ c.source}
    {hq' : π q = c x'} (h : x = x') : mk c hc x q hx hq = mk c hc x' q hx' hq' := by
  subst h; rfl

/-- **The chart of `e*_π(M)` defined by a chart `c` of `M`**: source `p⁻¹(c.source)`, target
`Y_{c.target} = π⁻¹(c.target)`, `[c, x, y] ↦ y`. The point `z₀` is the (irrelevant) value of the
inverse off the target. -/
def chart [IsAnalyticAction G X] [ContinuousConstSMul G Y] (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (z₀ : GXGlue G π M) :
    OpenPartialHomeomorph (GXGlue G π M) Y where
  toFun := chartFun c hc
  invFun := chartInv c hc z₀
  source := proj ⁻¹' c.source
  target := π ⁻¹' c.target
  map_source' z hz := by
    change π (chartFun c hc z) ∈ c.target
    rw [proj_chartFun hz]; exact c.map_source hz
  map_target' q hq := by
    change proj (chartInv c hc z₀ q) ∈ c.source
    rw [chartInv_of_mem hq, proj_mk]; exact c.map_target hq
  left_inv' z hz := by
    have hq : π (chartFun c hc z) ∈ c.target := by
      rw [proj_chartFun hz]; exact c.map_source hz
    rw [chartInv_of_mem hq]
    conv_rhs => rw [← mk_chartFun (hc := hc) hz]
    exact mk_congr_point (by rw [proj_chartFun hz, c.left_inv hz])
  right_inv' q hq := by
    rw [chartInv_of_mem hq, chartFun_mk]
  open_source := c.open_source.preimage continuous_proj
  open_target := c.open_target.preimage π.continuous
  continuousOn_toFun := continuousOn_chartFun c hc
  continuousOn_invFun := by
    rw [continuousOn_iff_continuous_restrict]
    have hcont : Continuous fun q : (π ⁻¹' c.target : Set Y) =>
        (qmk ⟨⟨c, hc⟩, ⟨(c.symm (π q), (q : Y)), c.map_target q.2,
          by rw [c.right_inv q.2]⟩⟩ : GXGlue G π M) := by
      refine continuous_qmk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _))
      refine Continuous.prodMk ?_ continuous_subtype_val
      exact c.continuousOn_symm.comp_continuous (π.continuous.comp continuous_subtype_val)
        fun q => q.2
    refine hcont.congr fun q => ?_
    exact (chartInv_of_mem q.2).symm

section Charts

variable [IsAnalyticAction G X] [ContinuousConstSMul G Y]

@[simp] theorem chart_apply (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (z₀ z : GXGlue G π M) :
    chart c hc z₀ z = chartFun c hc z := rfl

@[simp] theorem chart_source (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (z₀ : GXGlue G π M) :
    (chart c hc z₀).source = proj ⁻¹' c.source := rfl

@[simp] theorem chart_target (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (z₀ : GXGlue G π M) :
    (chart c hc z₀).target = π ⁻¹' c.target := rfl

/-- The chart changes of `e*_π(M)` are those of `M`, acting on `Y`. -/
theorem chart_eventually_smul_eq {c c' : OpenPartialHomeomorph M X}
    {hc : c ∈ (gxGroupoid G X).maximalAtlas M} {hc' : c' ∈ (gxGroupoid G X).maximalAtlas M}
    {z₀ z₀' : GXGlue G π M} {z : GXGlue G π M} (hz : proj z ∈ c.source)
    (hz' : proj z ∈ c'.source) :
    ∃ g : G, ∀ᶠ w in 𝓝 z, chart c' hc' z₀' w = g • chart c hc z₀ w := by
  obtain ⟨g, O, hxO, hOs, hO⟩ := exists_smul_eq_of_mem_gxGroupoid
    ((gxGroupoid G X).compatible_of_mem_maximalAtlas hc hc') hz hz'
  refine ⟨g, ?_⟩
  filter_upwards [(O.isOpen.preimage continuous_proj).mem_nhds hxO] with w hw
  have hwc : proj w ∈ c.source := (hOs hw).1
  simp only [chart_apply]
  conv_lhs => rw [← mk_chartFun (hc := hc) hwc]
  exact chartFun_mk_of_eventually (hx := (hOs hw).2) (Filter.mem_of_superset (O.isOpen.mem_nhds hw) hO)

variable [HasGroupoid M (gxGroupoid G X)]

/-- **`e*_π(M)` is charted over `Y`**, one chart for each chart of the maximal atlas of `M`. -/
instance chartedSpace : ChartedSpace Y (GXGlue G π M) where
  atlas := {e | ∃ c hc z₀, e = chart c hc z₀}
  chartAt z := chart (chartAt X (proj z)) ((gxGroupoid G X).chart_mem_maximalAtlas _) z
  mem_chart_source z := mem_chart_source X (proj z)
  chart_mem_atlas _ := ⟨_, _, _, rfl⟩

/-- **`e*_π(M)` is a `(G, Y)`-manifold.** -/
instance hasGroupoid : HasGroupoid (GXGlue G π M) (gxGroupoid G Y) where
  compatible := by
    rintro _ _ ⟨c, hc, z₀, rfl⟩ ⟨c', hc', z₀', rfl⟩
    exact symm_trans_mem_gxGroupoid fun z hz => chart_eventually_smul_eq hz.1 hz.2

/-- **Hausdorff**: `e*_π(M)` is Hausdorff when `M` and `Y` are. -/
instance t2Space [T2Space M] [T2Space Y] : T2Space (GXGlue G π M) := by
  refine ⟨fun z z' hne => ?_⟩
  by_cases hp : proj z = proj z'
  · set c := chartAt X (proj z)
    have hc := StructureGroupoid.chart_mem_maximalAtlas (gxGroupoid G X) (proj z)
    have hz : proj z ∈ c.source := mem_chart_source X _
    have hz' : proj z' ∈ c.source := hp ▸ hz
    have hne' : chartFun c hc z ≠ chartFun c hc z' := by
      intro h
      apply hne
      calc z = _ := (mk_chartFun (hc := hc) hz).symm
        _ = mk c hc (proj z') (chartFun c hc z') hz' (proj_chartFun hz') :=
          mk_eq_mk_iff.2 ⟨hp, 1, Eventually.of_forall fun _ => (one_smul G _).symm,
            by rw [h, one_smul]⟩
        _ = z' := mk_chartFun hz'
    obtain ⟨V, V', hV, hV', hzV, hzV', hVV'⟩ := t2_separation hne'
    refine ⟨_, _, isOpen_chartFun_preimage c hc hV, isOpen_chartFun_preimage c hc hV',
      ⟨hz, hzV⟩, ⟨hz', hzV'⟩, ?_⟩
    exact Set.disjoint_left.2 fun w hw hw' => Set.disjoint_left.1 hVV' hw.2 hw'.2
  · obtain ⟨U, U', hU, hU', hzU, hzU', hUU'⟩ := t2_separation hp
    exact ⟨_, _, hU.preimage continuous_proj, hU'.preimage continuous_proj, hzU, hzU',
      hUU'.preimage _⟩

omit [IsAnalyticAction G X] [ContinuousConstSMul G Y] in
/-- **The projection is onto** as soon as every fibre `Y_{\{p\}}` is nonempty. -/
theorem proj_surjective (hne : ∀ p : X, ∃ q : Y, π q = p) :
    Function.Surjective (proj : GXGlue G π M → M) := by
  intro x
  set c := chartAt X x
  obtain ⟨q, hq⟩ := hne (c x)
  exact ⟨mk c (StructureGroupoid.chart_mem_maximalAtlas (gxGroupoid G X) x) x q
    (mem_chart_source X x) hq, rfl⟩

end Charts

section SourceUniv

variable [IsAnalyticAction G X] [ContinuousConstSMul G Y]

omit [IsAnalyticAction G X] [ContinuousConstSMul G Y] in
theorem continuous_mkSymm (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) :
    Continuous fun q : π.piece c.target =>
      (mk c hc (c.symm (π q)) (q : Y) (c.map_target q.2) (by rw [c.right_inv q.2]) :
        GXGlue G π M) := by
  refine continuous_qmk.comp (continuous_sigmaMk.comp (Continuous.subtype_mk ?_ _))
  refine Continuous.prodMk ?_ continuous_subtype_val
  exact c.continuousOn_symm.comp_continuous (π.continuous.comp continuous_subtype_val)
    fun q => q.2

/-- **A chart defined on all of `M` identifies `e*_π(M)` with `Y_{c(M)}`**: for `M = U` an open
subset of `X` (its identity chart), `e*_π(U) ≅ Y_U`. -/
def homeomorphOfSourceEqUniv (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (h : c.source = univ) :
    GXGlue G π M ≃ₜ π.piece c.target where
  toFun z := ⟨chartFun c hc z, by
    change π _ ∈ c.target
    have hz : proj z ∈ c.source := h ▸ mem_univ _
    rw [proj_chartFun hz]; exact c.map_source hz⟩
  invFun q := mk c hc (c.symm (π q)) (q : Y) (c.map_target q.2) (by rw [c.right_inv q.2])
  left_inv z := by
    have hz : proj z ∈ c.source := h ▸ mem_univ _
    conv_rhs => rw [← mk_chartFun (hc := hc) hz]
    exact mk_congr_point (by simp only; rw [proj_chartFun hz, c.left_inv hz])
  right_inv q := Subtype.ext chartFun_mk
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    rw [← continuousOn_univ]
    have := continuousOn_chartFun (π := π) c hc
    rwa [h, preimage_univ] at this
  continuous_invFun := continuous_mkSymm c hc

@[simp] theorem homeomorphOfSourceEqUniv_apply (c : OpenPartialHomeomorph M X)
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) (h : c.source = univ) (z : GXGlue G π M) :
    (homeomorphOfSourceEqUniv c hc h z : Y) = chartFun c hc z := rfl

end SourceUniv

/-! ### Functoriality in isomorphisms of `(G, X)`-manifolds -/

section Functor

variable {N : Type z} [TopologicalSpace N] [ChartedSpace X N]
  {P : Type*} [TopologicalSpace P] [ChartedSpace X P]

/-- A chart of the maximal atlas of `M`, read through an isomorphism `f : M ≃ₜ N` whose inverse
is a `(G,X)`-morphism, is a chart of the maximal atlas of `N`. -/
theorem symm_trans_mem_maximalAtlas [HasGroupoid M (gxGroupoid G X)]
    [HasGroupoid N (gxGroupoid G X)] (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm)
    {c : OpenPartialHomeomorph M X} (hc : c ∈ (gxGroupoid G X).maximalAtlas M) :
    f.symm.toOpenPartialHomeomorph.trans c ∈ (gxGroupoid G X).maximalAtlas N := by
  rw [mem_maximalAtlas_iff_eventually]
  intro x hx
  have hx' : f.symm x ∈ c.source := by simpa using hx
  obtain ⟨g, hg⟩ := hf'.exists_smul_eq_of_mem_maximalAtlas
    (StructureGroupoid.chart_mem_maximalAtlas (gxGroupoid G X) x) hc (mem_chart_source X x) hx'
  exact ⟨g, by simpa using hg⟩

variable [HasGroupoid M (gxGroupoid G X)] [HasGroupoid N (gxGroupoid G X)]

/-- The representative `(f⁻¹ ≫ c, f x, y)` of `(c, x, y)`. -/
def mapRep (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) (a : Rep G π M) : Rep G π N :=
  ⟨⟨f.symm.toOpenPartialHomeomorph.trans a.1.1, symm_trans_mem_maximalAtlas f hf' a.1.2⟩,
    ⟨(f a.2.1.1, a.2.1.2), by simpa using a.2.2.1, by simpa using a.2.2.2⟩⟩

theorem mapRep_rel (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) {a b : Rep G π M}
    (h : (setoid G π M).r a b) : (setoid G π N).r (mapRep f hf' a) (mapRep f hf' b) := by
  obtain ⟨hx, g, hg, hq⟩ := h
  refine ⟨by simp only [mapRep, hx], g, ?_, hq⟩
  have ht := f.symm.continuous.tendsto (f a.2.1.1)
  rw [f.symm_apply_apply] at ht
  simpa [mapRep] using ht.eventually hg

/-- **The functor** `e*_π` on an isomorphism `f : M ≃ₜ N` of `(G,X)`-manifolds:
`[c, x, y] ↦ [f⁻¹ ≫ c, f x, y]`. -/
def map (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) : GXGlue G π M → GXGlue G π N :=
  Quotient.lift (fun a => qmk (mapRep f hf' a)) fun _ _ h => Quotient.sound (mapRep_rel f hf' h)

theorem map_mk (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) (c : OpenPartialHomeomorph M X)
    (hc) (x : M) (q : Y) (hx hq) :
    map (π := π) f hf' (mk c hc x q hx hq) =
      mk (π := π) (f.symm.toOpenPartialHomeomorph.trans c) (symm_trans_mem_maximalAtlas f hf' hc)
        (f x) q
        (by simpa using hx) (by simpa using hq) := rfl

@[simp] theorem proj_map (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) (z : GXGlue G π M) :
    proj (map f hf' z) = f (proj z) := by
  obtain ⟨c, hc, x, q, hx, hq, rfl⟩ := exists_eq_mk z
  rfl

theorem continuous_map (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm) :
    Continuous (map (π := π) f hf') := by
  refine Continuous.quotient_lift (s := setoid G π M)
    (f := fun a : Rep G π M => qmk (π := π) (mapRep f hf' a))
    (continuous_qmk.comp (continuous_sigma fun i => ?_)) _
  refine Continuous.comp (g := Sigma.mk (β := fun c : ((gxGroupoid G X).maximalAtlas N) =>
    {p : N × Y // p.1 ∈ (c : OpenPartialHomeomorph N X).source ∧
      π p.2 = (c : OpenPartialHomeomorph N X) p.1})
    ⟨f.symm.toOpenPartialHomeomorph.trans i.1, symm_trans_mem_maximalAtlas f hf' i.2⟩)
    continuous_sigmaMk ?_
  refine continuous_induced_rng.2 ?_
  exact (f.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (continuous_snd.comp continuous_subtype_val)

/-- **`e*_π` of the identity is the identity.** -/
theorem map_id : map (π := π) (Homeomorph.refl M) (isGXMorphism_id (G := G) (X := X)) = id := by
  funext z
  obtain ⟨c, hc, x, q, hx, hq, rfl⟩ := exists_eq_mk z
  rw [map_mk]
  exact mk_eq_mk_iff.2 ⟨rfl, 1, Eventually.of_forall fun _ => by simp, by simp⟩

/-- **`e*_π` preserves composition.** -/
theorem map_trans [HasGroupoid P (gxGroupoid G X)] (f : M ≃ₜ N) (f' : N ≃ₜ P)
    (hf : IsGXMorphism G X f.symm) (hf' : IsGXMorphism G X f'.symm)
    (hff' : IsGXMorphism G X (f.trans f').symm) :
    map (π := π) (f.trans f') hff' = map f' hf' ∘ map f hf := by
  funext z
  obtain ⟨c, hc, x, q, hx, hq, rfl⟩ := exists_eq_mk z
  simp only [Function.comp_apply, map_mk]
  exact mk_eq_mk_iff.2 ⟨rfl, 1, Eventually.of_forall fun _ => by simp, by simp⟩

/-- **`e*_π(f)` is an isomorphism** (a homeomorphism; its inverse is `e*_π(f⁻¹)`). -/
def mapHomeomorph (f : M ≃ₜ N) (hf : IsGXMorphism G X f) (hf' : IsGXMorphism G X f.symm) :
    GXGlue G π M ≃ₜ GXGlue G π N where
  toFun := map f hf'
  invFun := map f.symm (by simpa using hf)
  left_inv z := by
    obtain ⟨c, hc, x, q, hx, hq, rfl⟩ := exists_eq_mk z
    simp only [map_mk]
    exact mk_eq_mk_iff.2 ⟨by simp, 1, Eventually.of_forall fun _ => by simp, by simp⟩
  right_inv z := by
    obtain ⟨c, hc, x, q, hx, hq, rfl⟩ := exists_eq_mk z
    simp only [map_mk]
    exact mk_eq_mk_iff.2 ⟨by simp, 1, Eventually.of_forall fun _ => by simp, by simp⟩
  continuous_toFun := continuous_map f hf'
  continuous_invFun := continuous_map f.symm _

/-- **`e*_π(f)` commutes with the projections**: `p ∘ e*_π(f) = f ∘ p`. -/
theorem proj_mapHomeomorph (f : M ≃ₜ N) (hf : IsGXMorphism G X f)
    (hf' : IsGXMorphism G X f.symm) (z : GXGlue G π M) :
    proj (mapHomeomorph (π := π) f hf hf' z) = f (proj z) :=
  proj_map f hf' z

/-- **`e*_π(f)` is the identity in charts**: the chart `f⁻¹ ≫ c` of `e*_π(N)` reads `e*_π(f)` as
the chart `c` of `e*_π(M)`. -/
theorem chartFun_map [IsAnalyticAction G X] (f : M ≃ₜ N) (hf' : IsGXMorphism G X f.symm)
    {c : OpenPartialHomeomorph M X} (hc : c ∈ (gxGroupoid G X).maximalAtlas M)
    {z : GXGlue G π M} (hz : proj z ∈ c.source) :
    chartFun (f.symm.toOpenPartialHomeomorph.trans c) (symm_trans_mem_maximalAtlas f hf' hc)
      (map f hf' z) = chartFun c hc z := by
  conv_lhs => rw [← mk_chartFun (hc := hc) hz]
  rw [map_mk, chartFun_mk]

/-- Chart changes of `e*_π(f)`: if `c' ∘ f = g • c` near `proj z`, then near `z` the chart `c'` of
`e*_π(N)` reads `e*_π(f)` as `g •` the chart `c` of `e*_π(M)`. -/
theorem eventually_chartFun_map [IsAnalyticAction G X] (f : M ≃ₜ N)
    (hf' : IsGXMorphism G X f.symm) {c : OpenPartialHomeomorph M X}
    (hc : c ∈ (gxGroupoid G X).maximalAtlas M) {c' : OpenPartialHomeomorph N X}
    (hc' : c' ∈ (gxGroupoid G X).maximalAtlas N) {z : GXGlue G π M} (hz : proj z ∈ c.source)
    (hz' : f (proj z) ∈ c'.source) {g : G} (hg : ∀ᶠ u in 𝓝 (proj z), c' (f u) = g • c u) :
    ∀ᶠ w in 𝓝 z, chartFun c' hc' (map f hf' w) = g • chartFun c hc w := by
  obtain ⟨s, hs, hsg⟩ := hg.exists_mem
  set W : Set M := interior s ∩ c.source ∩ f ⁻¹' c'.source
  have hW : IsOpen W :=
    (isOpen_interior.inter c.open_source).inter (c'.open_source.preimage f.continuous)
  have hzW : proj z ∈ W := ⟨⟨mem_interior_iff_mem_nhds.2 hs, hz⟩, hz'⟩
  filter_upwards [(hW.preimage continuous_proj).mem_nhds hzW] with w hw
  have hwc : proj w ∈ c.source := hw.1.2
  conv_lhs => rw [← mk_chartFun (hc := hc) hwc]
  rw [map_mk]
  refine chartFun_mk_of_eventually (hx := hw.2) ?_
  have hO : IsOpen (f.symm ⁻¹' interior s) := isOpen_interior.preimage f.symm.continuous
  filter_upwards [hO.mem_nhds (by simpa using hw.1.1)] with v hv
  have := hsg _ (interior_subset hv)
  simp only [Homeomorph.apply_symm_apply] at this
  simpa using this

/-- **`e*_π(f)` is a `(G, Y)`-morphism**, hence (with `e*_π(f⁻¹)`) an isomorphism of
`(G, Y)`-manifolds. -/
theorem isGXMorphism_map [IsAnalyticAction G X] [ContinuousConstSMul G Y] (f : M ≃ₜ N)
    (hf : IsGXMorphism G X f) (hf' : IsGXMorphism G X f.symm) :
    IsGXMorphism G Y (map (π := π) f hf') := by
  refine ⟨continuous_map f hf', fun z => ?_⟩
  obtain ⟨g, hg⟩ := hf.exists_smul_eq (proj z)
  rw [← proj_map f hf' z] at hg
  refine ⟨g, ?_⟩
  exact eventually_chartFun_map f hf' _ _ (mem_chart_source X _)
    (by rw [← proj_map f hf' z]; exact mem_chart_source X _) hg

end Functor

end GXGlue

end Glue

/-! ### The κ-instance: `Y = E_κ(p₀) ∖ p₀`, `G = SO₀(1,d)` acting through `kLin`, `X = HSᵈ` -/

section Kappa

variable {d : ℕ}

/-- `g • rayNormalize v = rayNormalize (g v)` for `g ∈ SO₀(1,d)`, `v ≠ 0`. -/
theorem lorentz_smul_rayNormalize (A : Causal.Flat.lorentz d) {u : Causal.Minkowski d}
    (hu : u ≠ 0) (σ₀ : HS d) :
    A • rayNormalize σ₀ u =
      rayNormalize σ₀ ((A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) u) := by
  have hgu : (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) u ≠ 0 :=
    (LinearEquiv.map_ne_zero_iff _).2 hu
  rw [hs_smul_def, linRaySmul_eq_iff]
  refine ⟨‖u‖⁻¹ * ‖(A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) u‖,
    mul_pos (inv_pos.2 (norm_pos_iff.2 hu)) (norm_pos_iff.2 hgu), ?_⟩
  rw [coe_rayNormalize _ hu, coe_rayNormalize _ hgu, map_smul, smul_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hgu), mul_one]

/-- **`E_κ(p₀) ∖ p₀`**, the open subset `e(HSᵈ) ∖ {p₀}` of `X_κ` (`GX.isOpen_kSusp_diff`). -/
def kPunct (κ : ℝ) (d : ℕ) : TopologicalSpace.Opens (kModel κ d) :=
  ⟨{q | (q : KAmb d) ∈ kSusp κ (univ : Set (HS d)) \ {kBase d}}, isOpen_kSusp_diff κ isOpen_univ⟩

theorem mem_kPunct_iff {κ : ℝ} {q : kModel κ d} :
    q ∈ kPunct κ d ↔ -1 < (q : KAmb d).1 ∧ (q : KAmb d).2 ≠ 0 := by
  change (q : KAmb d) ∈ kSusp κ univ \ {kBase d} ↔ _
  rw [mem_kSusp_diff_iff]
  exact ⟨fun h => ⟨h.2.1, h.2.2.1⟩, fun h => ⟨q.2, h.1, h.2, mem_univ _⟩⟩

/-- `E_κ(p₀) ∖ p₀` is `E_κ(p₀)` with `p₀` removed (`GX.kSusp_univ`). -/
theorem mem_kPunct_iff' {κ : ℝ} {q : kModel κ d} :
    q ∈ kPunct κ d ↔ (q : KAmb d) ∈ kE κ d ∧ (q : KAmb d) ≠ kBase d := by
  change (q : KAmb d) ∈ kSusp κ univ \ {kBase d} ↔ _
  rw [kSusp_univ]
  rfl

/-- At `κ = 0`, `E_0(p₀) ∖ p₀` is the sheet `x₀ = 1` (`E^{1,d}`) with `p₀` removed. -/
theorem mem_kPunct_zero_iff {q : kModel 0 d} :
    q ∈ kPunct 0 d ↔ (q : KAmb d).1 = 1 ∧ (q : KAmb d) ≠ kBase d := by
  rw [mem_kPunct_iff', kE_zero]
  rfl

/-- At `κ = −1`, `E_{−1}(p₀) ∖ p₀` is `{x₀ > −1}` in AdS with `p₀` removed. -/
theorem mem_kPunct_neg_one_iff {q : kModel (-1) d} :
    q ∈ kPunct (-1) d ↔ -1 < (q : KAmb d).1 ∧ (q : KAmb d) ≠ kBase d := by
  rw [mem_kPunct_iff']
  exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨q.2, h.1⟩, h.2⟩⟩

theorem kLin_mem_kPunct {κ : ℝ} (A : Causal.Flat.lorentz d) (q : kPunct κ d) :
    (⟨kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (q : kModel κ d),
      kGroup_mem_kModel (kLin_mem_kGroup κ A.2) (q : kModel κ d).2⟩ : kModel κ d) ∈ kPunct κ d := by
  have h := mem_kPunct_iff.1 q.2
  refine mem_kPunct_iff.2 ⟨h.1, ?_⟩
  exact (LinearEquiv.map_ne_zero_iff _).2 h.2

/-- **`SO₀(1,d)` acts on `E_κ(p₀) ∖ p₀`** through `A ↦ diag(1, A)` (the stabiliser of `p₀`,
`GX.kLorentz`). -/
instance kPunctAction (κ : ℝ) : MulAction (Causal.Flat.lorentz d) (kPunct κ d) where
  smul A q := ⟨⟨kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (q : kModel κ d),
    kGroup_mem_kModel (kLin_mem_kGroup κ A.2) (q : kModel κ d).2⟩, kLin_mem_kPunct A q⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem coe_kPunct_smul {κ : ℝ} (A : Causal.Flat.lorentz d) (q : kPunct κ d) :
    ((A • q : kPunct κ d) : KAmb d) =
      kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (q : KAmb d) := rfl

theorem continuous_kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) :
    Continuous (kLin A) :=
  LinearMap.continuous_of_finiteDimensional (kLin A : KAmb d →ₗ[ℝ] KAmb d)

instance (κ : ℝ) : ContinuousConstSMul (Causal.Flat.lorentz d) (kPunct κ d) :=
  ⟨fun A => by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 ?_)
    exact (continuous_kLin _).comp (continuous_subtype_val.comp continuous_subtype_val)⟩

/-- **The direction** `E_κ(p₀) ∖ p₀ → HSᵈ`, `q ↦ [q_w]`: `SO₀(1,d)`-equivariant and continuous;
`Y_U = kProj⁻¹(U)` is `e(U) ∖ p₀` (`GX.mem_kSusp_diff_iff`). -/
def kProj (κ : ℝ) (d : ℕ) : EquivProj (Causal.Flat.lorentz d) (kPunct κ d) (HS d) where
  toFun q := rayNormalize (HS.pole d) (q : KAmb d).2
  continuous_toFun := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : ContinuousAt (fun v : KAmb d => rayNormalize (HS.pole d) v.2) (q : KAmb d) :=
      (continuousAt_rayNormalize _ (mem_kPunct_iff.1 q.2).2).comp continuous_snd.continuousAt
    exact ContinuousAt.comp (f := fun q : kPunct κ d => ((q : kModel κ d) : KAmb d)) h1
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt
  map_smul' A q := by
    change rayNormalize _ ((A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d) (q : KAmb d).2) = _
    rw [lorentz_smul_rayNormalize A (mem_kPunct_iff.1 q.2).2]

theorem kProj_apply {κ : ℝ} (q : kPunct κ d) :
    kProj κ d q = rayNormalize (HS.pole d) (q : KAmb d).2 := rfl

/-- **`Y_U = e(U) ∖ p₀`**: a point of `E_κ(p₀) ∖ p₀` lies over `U` iff it lies in `e(U)`. -/
theorem mem_piece_kProj_iff {κ : ℝ} {U : Set (HS d)} {q : kPunct κ d} :
    q ∈ (kProj κ d).piece U ↔ (q : KAmb d) ∈ kSusp κ U \ {kBase d} := by
  rw [mem_kSusp_diff_iff]
  have h := mem_kPunct_iff.1 q.2
  exact ⟨fun hU => ⟨(q : kModel κ d).2, h.1, h.2, hU⟩, fun h' => h'.2.2.2⟩

/-- **Every fibre is nonempty**: the ray `e(σ)` leaves `p₀`. -/
theorem exists_kProj_eq (κ : ℝ) (σ : HS d) : ∃ q : kPunct κ d, kProj κ d q = σ := by
  set a := κ * Causal.Flat.minkQ (σ : Causal.Minkowski d)
  set s : ℝ := (1 + |a|)⁻¹
  have hs : 0 < s := inv_pos.2 (by positivity)
  have hs1 : s * (1 + |a|) = 1 := inv_mul_cancel₀ (by positivity)
  have hdom : s • (σ : Causal.Minkowski d) ∈ kDom κ d := by
    change κ * Causal.Flat.minkQ (s • (σ : Causal.Minkowski d)) < Real.pi ^ 2
    rw [Causal.Flat.minkQ_smul]
    have h1 : κ * (s ^ 2 * Causal.Flat.minkQ (σ : Causal.Minkowski d)) = s ^ 2 * a := by ring
    rw [h1]
    have h2 : s ^ 2 * a ≤ s * |a| := by
      have : s ≤ 1 := by
        rw [← hs1]; nlinarith [abs_nonneg a]
      calc s ^ 2 * a ≤ s ^ 2 * |a| := mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)
        _ ≤ s * |a| := by nlinarith [abs_nonneg a]
    have h3 : s * |a| < 1 := by nlinarith
    have h4 : (1 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    linarith
  have hE : kExp κ (s • (σ : Causal.Minkowski d)) ∈ kE κ d := by
    rw [← kExp_image_kDom]; exact ⟨_, hdom, rfl⟩
  have hk : 0 < kS (κ * Causal.Flat.minkQ (s • (σ : Causal.Minkowski d))) := kS_pos hdom
  have h2 : (kExp κ (s • (σ : Causal.Minkowski d))).2 =
      (kS (κ * Causal.Flat.minkQ (s • (σ : Causal.Minkowski d))) * s) • (σ : Causal.Minkowski d) := by
    simp only [kExp, smul_smul]
  have hne : (kExp κ (s • (σ : Causal.Minkowski d))).2 ≠ 0 := by
    rw [h2]; exact smul_ne_zero (mul_pos hk hs).ne' (raySphere_ne_zero σ)
  refine ⟨⟨⟨_, hE.1⟩, mem_kPunct_iff.2 ⟨hE.2, hne⟩⟩, ?_⟩
  rw [kProj_apply]
  change rayNormalize _ (kExp κ (s • (σ : Causal.Minkowski d))).2 = σ
  rw [h2, rayNormalize_smul_of_pos _ (raySphere_ne_zero σ) (mul_pos hk hs),
    rayNormalize_raySphere]

end Kappa

section KappaSusp

variable (κ : ℝ) (d : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (HS d) M]

/-- **`e*(Σ) = e(Σ) ∖ p̄`**, the regular part of the κ-suspension of a `(SO₀(1,d), HSᵈ)`-manifold
`Σ`: the gluing of the `e(U) ∖ p₀` along the chart changes of `Σ`. -/
abbrev KSuspReg : Type _ := GXGlue (Causal.Flat.lorentz d) (kProj κ d) M

/-- `G_κ` acts on `X_κ`. -/
instance kGroupAction : MulAction (kGroup κ d) (kModel κ d) where
  smul g q := ⟨(g : KAmb d ≃ₗ[ℝ] KAmb d) q, kGroup_mem_kModel g.2 q.2⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

instance : ContinuousConstSMul (kGroup κ d) (kModel κ d) :=
  ⟨fun g => by
    refine continuous_induced_rng.2 ?_
    exact (LinearMap.continuous_of_finiteDimensional
      ((g : KAmb d ≃ₗ[ℝ] KAmb d) : KAmb d →ₗ[ℝ] KAmb d)).comp continuous_subtype_val⟩

/-- `A ↦ diag(1, A)`, `SO₀(1,d) → G_κ`. -/
def kLinGroup (A : Causal.Flat.lorentz d) : kGroup κ d :=
  ⟨kLin (A : Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d), kLin_mem_kGroup κ A.2⟩

/-- **The `X_κ`-charts of `e*(Σ)`**: the charts into `E_κ(p₀) ∖ p₀`, followed by its inclusion
into `X_κ`. -/
@[reducible] def kSuspChartedSpace [HasGroupoid M (gxGroupoid (Causal.Flat.lorentz d) (HS d))] :
    ChartedSpace (kModel κ d) (KSuspReg κ d M) :=
  ChartedSpace.comp (kModel κ d) (kPunct κ d) (KSuspReg κ d M)

theorem coe_atlas_kPunct {c : OpenPartialHomeomorph (kPunct κ d) (kModel κ d)}
    (hc : c ∈ atlas (kModel κ d) (kPunct κ d)) : ⇑c = Subtype.val := by
  simp only [atlas] at hc
  obtain ⟨_, ⟨x, rfl⟩, hc⟩ := hc
  rw [mem_singleton_iff] at hc
  subst hc
  rfl

/-- **`e*(Σ)` is a `(G_κ, X_κ)`-manifold**, chart changes `diag(1, A)`, `A ∈ SO₀(1,d)`. -/
theorem kSusp_hasGroupoid [HasGroupoid M (gxGroupoid (Causal.Flat.lorentz d) (HS d))] :
    @HasGroupoid (kModel κ d) _ (KSuspReg κ d M) _ (kSuspChartedSpace κ d M)
      (gxGroupoid (kGroup κ d) (kModel κ d)) :=
  hasGroupoid_comp_of_equivariant (fun _ hc => coe_atlas_kPunct κ d hc) (kLinGroup κ d)
    fun _ _ => rfl

/-- **The charts of `e*(Σ)` take values in `E_κ(p₀) ∖ p₀`.** -/
theorem kSusp_chart_mem_kPunct [HasGroupoid M (gxGroupoid (Causal.Flat.lorentz d) (HS d))]
    {e : OpenPartialHomeomorph (KSuspReg κ d M) (kModel κ d)}
    (he : e ∈ @atlas (kModel κ d) _ (KSuspReg κ d M) _ (kSuspChartedSpace κ d M))
    (z : KSuspReg κ d M) : e z ∈ kPunct κ d := by
  obtain ⟨c, -, c', hc', rfl⟩ := he
  rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply, coe_atlas_kPunct κ d hc']
  exact (c z).2

/-- **The projection `e*(Σ) → Σ` is onto.** -/
theorem kSuspReg_proj_surjective [HasGroupoid M (gxGroupoid (Causal.Flat.lorentz d) (HS d))] :
    Function.Surjective (GXGlue.proj : KSuspReg κ d M → M) :=
  GXGlue.proj_surjective fun σ => exists_kProj_eq κ σ

/-! #### `e*(HSᵈ) = E_κ(p₀) ∖ p₀` and `e*(U) = e(U) ∖ p₀` -/

/-- The identity chart of `HSᵈ`, in its maximal atlas. -/
theorem refl_mem_maximalAtlas_hs :
    OpenPartialHomeomorph.refl (HS d) ∈
      (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas (HS d) :=
  StructureGroupoid.chart_mem_maximalAtlas _ (HS.pole d)

/-- **`e*(HSᵈ)`, with its identity chart, is `E_κ(p₀) ∖ p₀`** (l.658–659, off the vertex). -/
def kSuspRegHS : KSuspReg κ d (HS d) ≃ₜ kPunct κ d :=
  (GXGlue.homeomorphOfSourceEqUniv (OpenPartialHomeomorph.refl (HS d))
    (refl_mem_maximalAtlas_hs d) rfl).trans (Homeomorph.Set.univ _)

/-- The identification commutes with the projections: the direction of `e*(HSᵈ) ∋ z` is the
point of `HSᵈ` under `z`. -/
theorem kProj_kSuspRegHS (z : KSuspReg κ d (HS d)) :
    kProj κ d (kSuspRegHS κ d z) = GXGlue.proj z :=
  GXGlue.proj_chartFun (c := OpenPartialHomeomorph.refl (HS d)) (mem_univ _)

/-- `κ = 0`: `e*(HSᵈ)` is the sheet `x₀ = 1` of `X_0`, i.e. `E^{1,d}`, minus `p₀`. -/
theorem kSuspRegHS_zero (z : KSuspReg 0 d (HS d)) :
    ((kSuspRegHS 0 d z : kModel 0 d) : KAmb d).1 = 1 ∧
      ((kSuspRegHS 0 d z : kModel 0 d) : KAmb d) ≠ kBase d :=
  mem_kPunct_zero_iff.1 (kSuspRegHS 0 d z).2

/-- `κ = −1`: `e*(HSᵈ)` is `{x₀ > −1}` in AdS minus `p₀`. -/
theorem kSuspRegHS_neg_one (z : KSuspReg (-1) d (HS d)) :
    -1 < ((kSuspRegHS (-1) d z : kModel (-1) d) : KAmb d).1 ∧
      ((kSuspRegHS (-1) d z : kModel (-1) d) : KAmb d) ≠ kBase d :=
  mem_kPunct_neg_one_iff.1 (kSuspRegHS (-1) d z).2

/-- **`e(U) ∖ p₀`** as a subspace of `E_κ(p₀) ∖ p₀`. -/
abbrev KSuspDiff (U : Set (HS d)) : Type := {q : kPunct κ d // (q : KAmb d) ∈ kSusp κ U \ {kBase d}}

/-- The identity chart of an open `U ⊆ HSᵈ`. -/
theorem opens_chart_source {U : TopologicalSpace.Opens (HS d)} (hU : Nonempty U) :
    ((OpenPartialHomeomorph.refl (HS d)).subtypeRestr hU).source = univ := by
  rw [OpenPartialHomeomorph.subtypeRestr_source]; rfl

theorem opens_chart_target {U : TopologicalSpace.Opens (HS d)} (hU : Nonempty U) :
    ((OpenPartialHomeomorph.refl (HS d)).subtypeRestr hU).target = U := by
  rw [← OpenPartialHomeomorph.image_source_eq_target, opens_chart_source]
  ext σ
  simp

/-- **`e*(U) ≅ e(U) ∖ p₀`** for every open `U ⊆ HSᵈ` with its induced structure (l.633–636). -/
def kSuspRegOpens (U : TopologicalSpace.Opens (HS d)) : KSuspReg κ d U ≃ₜ KSuspDiff κ d U := by
  by_cases hU : Nonempty U
  · have hc : (OpenPartialHomeomorph.refl (HS d)).subtypeRestr hU ∈
        (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas U :=
      StructureGroupoid.chart_mem_maximalAtlas _ (Classical.choice hU)
    refine (GXGlue.homeomorphOfSourceEqUniv _ hc (opens_chart_source d hU)).trans
      (Homeomorph.setCongr ?_)
    rw [opens_chart_target]
    ext q
    exact mem_piece_kProj_iff
  · haveI : IsEmpty U := not_nonempty_iff.1 hU
    haveI : IsEmpty (KSuspReg κ d U) := ⟨fun z => isEmptyElim (GXGlue.proj z)⟩
    haveI : IsEmpty (KSuspDiff κ d U) := ⟨fun q => by
      have h := (mem_kSusp_diff_iff.1 q.2).2.2.2
      exact hU ⟨⟨_, h⟩⟩⟩
    exact Homeomorph.empty

/-- **`ℍ²₊`**: `e*(ℍ²₊) ≅ e(ℍ²₊) ∖ p₀`. -/
def kSuspRegHypPlus :
    KSuspReg κ d (⟨HS.piece d .hypPlus, HS.isOpen_hypPlus⟩ : TopologicalSpace.Opens (HS d)) ≃ₜ
      KSuspDiff κ d (HS.piece d .hypPlus) :=
  kSuspRegOpens κ d _

/-! #### Another atlas of `HSᵈ`, the same `e*(HSᵈ)` -/

/-- `HSᵈ` with the two-chart atlas `{id, B ·}` (`B ∈ SO₀(1,d)`). -/
def HSTwoChart (_B : Causal.Flat.lorentz d) : Type := HS d

instance (B : Causal.Flat.lorentz d) : TopologicalSpace (HSTwoChart d B) :=
  inferInstanceAs (TopologicalSpace (HS d))

instance (B : Causal.Flat.lorentz d) : ChartedSpace (HS d) (HSTwoChart d B) where
  atlas := {OpenPartialHomeomorph.refl (HS d),
    (Homeomorph.smul B : HS d ≃ₜ HS d).toOpenPartialHomeomorph}
  chartAt _ := (Homeomorph.smul B : HS d ≃ₜ HS d).toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := Or.inr rfl

theorem hsTwoChart_atlas (B : Causal.Flat.lorentz d)
    {e : OpenPartialHomeomorph (HSTwoChart d B) (HS d)} (he : e ∈ atlas (HS d) (HSTwoChart d B)) :
    ∃ g : Causal.Flat.lorentz d, ∀ σ, e σ = g • id (α := HS d) σ := by
  rcases he with rfl | rfl
  · exact ⟨1, fun σ => (one_smul _ _).symm⟩
  · exact ⟨B, fun _ => rfl⟩

instance (B : Causal.Flat.lorentz d) :
    HasGroupoid (HSTwoChart d B) (gxGroupoid (Causal.Flat.lorentz d) (HS d)) where
  compatible {e e'} he he' := by
    obtain ⟨g, hg⟩ := hsTwoChart_atlas d B he
    obtain ⟨g', hg'⟩ := hsTwoChart_atlas d B he'
    refine symm_trans_mem_gxGroupoid fun _ _ => ⟨g' * g⁻¹, Eventually.of_forall fun σ => ?_⟩
    rw [hg, hg', mul_smul, inv_smul_smul]

/-- The identity chart of `HSTwoChart d B`. -/
def twoChartId (B : Causal.Flat.lorentz d) : OpenPartialHomeomorph (HSTwoChart d B) (HS d) :=
  OpenPartialHomeomorph.refl (HS d)

theorem twoChartId_mem (B : Causal.Flat.lorentz d) :
    twoChartId d B ∈ (gxGroupoid (Causal.Flat.lorentz d) (HS d)).maximalAtlas (HSTwoChart d B) :=
  StructureGroupoid.subset_maximalAtlas _ (Or.inl rfl)

/-- **The two-chart atlas `{id, B ·}` gives the same `e*(HSᵈ)`**: `E_κ(p₀) ∖ p₀`. -/
def kSuspRegTwoChart (B : Causal.Flat.lorentz d) : KSuspReg κ d (HSTwoChart d B) ≃ₜ kPunct κ d :=
  (GXGlue.homeomorphOfSourceEqUniv (twoChartId d B) (twoChartId_mem d B) rfl).trans
    (Homeomorph.Set.univ _)

/-- Hence `e*(HSᵈ, {id, B ·}) ≅ e*(HSᵈ, {id})`. -/
def kSuspRegTwoChartEquiv (B : Causal.Flat.lorentz d) :
    KSuspReg κ d (HSTwoChart d B) ≃ₜ KSuspReg κ d (HS d) :=
  (kSuspRegTwoChart κ d B).trans (kSuspRegHS κ d).symm

/-- The instance at a boost of `SO₀(1,2)`. -/
def kSuspRegTwoChartBoost (ζ : ℝ) :
    KSuspReg κ 2 (HSTwoChart 2 (HS.boost 0 ζ)) ≃ₜ KSuspReg κ 2 (HS 2) :=
  kSuspRegTwoChartEquiv κ 2 _

/-! #### Functoriality and the HS-surface statement -/

/-- **An HS-isomorphism acts on `e*`**: the instance `σ ↦ B • σ` of `HSᵈ`. -/
def kSuspRegSmul (B : Causal.Flat.lorentz d) : KSuspReg κ d (HS d) ≃ₜ KSuspReg κ d (HS d) :=
  GXGlue.mapHomeomorph (Homeomorph.smul B) (isGXMorphism_smul B) (isGXMorphism_smul B⁻¹)

/-- **`e*(Σ)` of an HS-surface** (l.646–656, off the vertex; DEC-214 at every `κ`): Hausdorff,
projecting continuously onto `Σ`, a `(SO₀(1,2), E_κ(p₀) ∖ p₀)`-manifold, and a
`(G_κ, X_κ)`-manifold whose charts take values in `E_κ(p₀) ∖ p₀`. -/
theorem kSuspReg_hsSurface (S : Type u) [TopologicalSpace S] [ChartedSpace (HS 2) S]
    [IsHSSurface S] :
    T2Space (KSuspReg κ 2 S) ∧ Continuous (GXGlue.proj : KSuspReg κ 2 S → S) ∧
      Function.Surjective (GXGlue.proj : KSuspReg κ 2 S → S) ∧
      HasGroupoid (KSuspReg κ 2 S) (gxGroupoid (Causal.Flat.lorentz 2) (kPunct κ 2)) ∧
      @HasGroupoid (kModel κ 2) _ (KSuspReg κ 2 S) _ (kSuspChartedSpace κ 2 S)
        (gxGroupoid (kGroup κ 2) (kModel κ 2)) ∧
      ∀ e ∈ @atlas (kModel κ 2) _ (KSuspReg κ 2 S) _ (kSuspChartedSpace κ 2 S),
        ∀ z, e z ∈ kPunct κ 2 := by
  haveI : T2Space S := (isHSSurface_iff.1 ‹_›).1
  exact ⟨inferInstance, GXGlue.continuous_proj, kSuspReg_proj_surjective κ 2 S, inferInstance,
    kSusp_hasGroupoid κ 2 S, fun _ he z => kSusp_chart_mem_kPunct κ 2 S he z⟩

/-- **Functoriality in HS-isomorphisms** (DEC-225 (b)): an HS-isomorphism `f : S ≃ₜ S'` (both
directions `(SO₀(1,2), HS²)`-morphisms) induces a homeomorphism `e*(S) ≃ₜ e*(S')` over `f`, a
`(SO₀(1,2), E_κ(p₀) ∖ p₀)`-morphism, the identity in the corresponding charts. -/
theorem kSuspReg_functorial {S S' : Type u} [TopologicalSpace S] [ChartedSpace (HS 2) S]
    [IsHSSurface S] [TopologicalSpace S'] [ChartedSpace (HS 2) S'] [IsHSSurface S']
    (f : S ≃ₜ S') (hf : IsGXMorphism (Causal.Flat.lorentz 2) (HS 2) f)
    (hf' : IsGXMorphism (Causal.Flat.lorentz 2) (HS 2) f.symm) :
    (∀ z, GXGlue.proj (GXGlue.mapHomeomorph (π := kProj κ 2) f hf hf' z) = f (GXGlue.proj z)) ∧
      IsGXMorphism (Causal.Flat.lorentz 2) (kPunct κ 2)
        (GXGlue.mapHomeomorph (π := kProj κ 2) f hf hf') :=
  ⟨GXGlue.proj_mapHomeomorph f hf hf', GXGlue.isGXMorphism_map f hf hf'⟩

end KappaSusp


end GX
