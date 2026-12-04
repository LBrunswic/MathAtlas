import GX.BBS.Coincide
import GX.BBS.AdSCoverCausality
import GX.BTZ.LocalModel

/-!
# Geroch's theorem for AdS structures: a connected Hausdorff regular singular κ-structure at κ = −1 is second countable, and so is the connected regular part of any singular one; through the analytic action of `G_κ` on `X_κ` and the developing map lifted to `ũAdS₃ = ℝ × ℝ²`

Target `T-bbs-s6-geroch-regular` (`roadmap/roadmap.toml`, kind `research`; DEC-213, DEC-214;
route `papers/bbs/NOTES-3+1.md` N30 § 1 (ii)). Background of `colI_v1.tex` l.2672–2674 (the
inverse limit of a chain of extensions, whose second countability `CountableCofinality` amounts
to). No ledger label, so no label is marked. **0 `sorry`**, standard axioms only. Imports the
strict `GX.BBS.Coincide` (open-set rigidity), `GX.BBS.AdSCoverCausality` (`ũAdS₃` and its regular
structure) and `GX.BTZ.LocalModel` (lean-causal's core theorem, DEC-33: lean-causal only through
strict GX modules).

> Now, any totally ordered subset $A$ of $\overline{\mathcal M}$ admits an upper bound in $A$:
> the inverse limit of (representants of) the elements of $A$. (`colI_v1.tex` l.2672–2674)

> Take a connected, Hausdorff, regular κ = −1 structure. `kGroup_eq_of_eqOn_open` is rigidity on
> every nonempty open set, and its case `V = univ` is faithfulness. These give the
> `IsAnalyticAction` instance whose absence AdSGeodesics' SCOPE (c) records […]. The regular part
> is then a `(G₋₁, X₋₁)`-manifold. It is semilocally simply connected, because composing its
> charts with local inverses of the covering `adsCover` gives an atlas over the normed space
> `ℝ × ℝ²`. `developing_theorem` gives `dev : M̃ → X₋₁`, a local homeomorphism. `M̃` is simply
> connected and locally path connected, so `dev` lifts through `adsCover` to
> `AdSCover 2 = ℝ × EuclideanSpace ℝ (Fin 2)`, and the lift is again a local homeomorphism. The
> core theorem makes `M̃` second countable, and the open covering projection carries this down.
> (`NOTES-3+1.md` N30 § 1 (ii), a **[r]** claim, proved here)

## Main declarations

* **The analytic action.** `GX.isAnalyticAction_kGroup_kModel` — instance
  `IsAnalyticAction (kGroup κ 2) (kModel κ 2)` for **every κ**: rigidity is
  `kGroup_eq_of_eqOn_open`, faithfulness its case `V = univ` (`X_κ ∋ kBase`). This closes the gap
  recorded by kb/0379 and by AdSGeodesics' SCOPE (c).
* **Models covered by a normed space.** `GX.coverSheet`, `GX.liftedChartedSpace`: for a
  surjective local homeomorphism `p : E → X`, every space charted over `X` is charted over `E`
  (each chart composed with a local inverse of `p`); hence
  `GX.semilocallySimplyConnected_of_isLocalHomeomorph_surjective` (E a real normed space) and
  `GX.locPathConnectedSpace_of_isLocalHomeomorph_surjective`.
* **Geroch, general form.** **`GX.secondCountableTopology_of_normedCover`**: a connected Hausdorff
  `(G, X)`-manifold is second countable when `G` acts analytically on `X` and `X` is covered by a
  surjective covering map `p : E → X` from a separable real normed space. The developing map of
  the universal cover lifts through `p` (`IsCoveringMap.existsUnique_continuousMap_lifts`), the lift
  is a local homeomorphism (`IsLocalHomeomorph.of_comp`), lean-causal's
  `Causal.secondCountableTopology_of_isLocalHomeomorph` makes `M̃` second countable, and the open
  surjection `proj` carries it down.
* **AdS.** `GX.adsCoverNormed : ℝ × ℝ² → X₋₁` (`adsCover` read on the product, a surjective
  covering); **`GX.secondCountableTopology_of_adsManifold`**: every connected Hausdorff
  `(G₋₁, X₋₁)`-manifold is second countable.
* **Singular κ-structures at κ = −1.**
  **`GX.SingularChartStructure.secondCountableTopology_regOpens_of_isConnected`**: `M` Hausdorff,
  `A.singᶜ` connected ⇒ the regular part `A.regOpens` is second countable;
  **`GX.SingularChartStructure.secondCountableTopology_of_sing_eq_empty`**: `M` connected
  Hausdorff, `A.sing = ∅` ⇒ `M` second countable.
* **Instances.** `GX.secondCountableTopology_adsCover_geroch` (`ũAdS₃` with
  `adsCoverStructure`, `sing = ∅`); `GX.SingularChartStructure.declareSing` (declaring a closed set
  singular: the charts restricted to its complement) and `GX.adsCoverPunctured`, `ũAdS₃` with one
  point declared singular, whose regular part `{z}ᶜ` is connected
  (`GX.isConnected_compl_singleton_adsCover`): `GX.secondCountableTopology_adsCoverPunctured_reg`.

## Hypothesis checklist

| N30 § 1 (ii) / target | here |
|---|---|
| `M` Hausdorff | ✓ carried: `T2Space M` (the line with two origins is a non-Hausdorff manifold; Hausdorffness of `M̃` comes from `M` through the covering) |
| `M` connected (resp. `A.singᶜ` connected) | ✓ carried: `ConnectedSpace M` (resp. `IsConnected A.singᶜ`); a disjoint union of uncountably many copies is not second countable |
| a regular (`sing = ∅`) singular κ-structure at κ = −1 | ✓ `SingularKStructure (-1) M` with `A.sing = ∅` |
| the regular part `A.singᶜ` | ✓ `A.regOpens` with `regChartedSpace`, `hasGroupoid_reg` (strict SingularAdS) |
| `IsAnalyticAction (kGroup (−1) 2) (kModel (−1) 2)` | ✓ proved for every κ (instance) |
| `ũAdS₃` covering `X₋₁` | ✓ `isCoveringMap_adsCover`, `surjective_adsCover` (strict AdSCover) |
| the model a separable normed space | ⚠ weakened in the general form: any `X` covered by a separable real normed space, any analytic `G` |
| second countability of `M` | — not a hypothesis but the conclusion (DEC-49's precedent for the flat case) |

## SCOPE (disclosed)

* **(a) The regular part only.** The singular lines (N30 § 1 (iii)) are not here; the passage to
  the whole space of a particle structure is `GX/BBS/GerochSing.lean` (second countable iff the
  singular set is Lindelöf); nor is `CountableCofinality`.
* **(b) Connectedness.** Carried as stated by the target. N30's argument that each component of
  the regular part of a chain union meets a Lindelöf Cauchy surface (countably many components)
  is not formalized here.
* **(c) κ = −1 and `d = 2`.** The analytic action is proved for every κ (`d = 2`, the dimension of
  `kGroup_eq_of_eqOn_open`); second countability uses the covering `ũAdS₃ → X₋₁` and is stated at
  κ = −1. For κ = 0 and κ = 1 the general form `secondCountableTopology_of_normedCover` applies to
  any covering of `X_κ` by a separable normed space; none is built here.
* **(d) Route.** The developing theorem of `GX.Structure.Developing` (holonomy unused), lean-causal's
  core theorem on ball sections; semilocal simple connectedness from lean-causal's
  `Causal.semilocallySimplyConnected_of_chartedSpace` applied to the auxiliary atlas over `E`
  (`GX.SemilocallySimplyConnected` and lean-causal's port have the same definition).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal through
the strict `GX.BTZ.LocalModel` (`Causal.Flat.SecondCountable`, `Causal.Flat.Developing`).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. `G_κ` acts analytically on `X_κ` -/

/-- **`(G_κ, X_κ)` is analytic**, every κ: faithfulness is open-set rigidity on `V = X_κ`
(`kBase ∈ X_κ`), rigidity is `kGroup_eq_of_eqOn_open`. -/
instance isAnalyticAction_kGroup_kModel (κ : ℝ) : IsAnalyticAction (kGroup κ 2) (kModel κ 2) where
  eq_of_smul_eq_smul {g g'} h :=
    kGroup_eq_of_eqOn_open isOpen_univ ⟨⟨kBase 2, kBase_mem κ⟩, trivial⟩ fun q _ => h q
  smul_eq_of_eqOn {g g'} {_} hU hne h p := by
    rw [kGroup_eq_of_eqOn_open hU hne fun q hq => h hq]

/-! ## 2. Spaces charted over a model covered by a normed space -/

section LiftedCharts

variable {X : Type*} [TopologicalSpace X] {E : Type*} [TopologicalSpace E]

/-- **A local inverse of `p` at `q`**: a local homeomorphism of `E` onto an open set of `X`
containing `q`, agreeing with `p` (a choice). -/
def coverSheet {p : E → X} (hp : IsLocalHomeomorph p) (hps : Function.Surjective p) (q : X) :
    OpenPartialHomeomorph E X :=
  (hp (hps q).choose).choose

theorem coe_coverSheet {p : E → X} (hp : IsLocalHomeomorph p) (hps : Function.Surjective p)
    (q : X) : (coverSheet hp hps q : E → X) = p :=
  (hp (hps q).choose).choose_spec.2.symm

theorem mem_coverSheet_target {p : E → X} (hp : IsLocalHomeomorph p)
    (hps : Function.Surjective p) (q : X) : q ∈ (coverSheet hp hps q).target := by
  have h := (coverSheet hp hps q).map_source (hp (hps q).choose).choose_spec.1
  rwa [coe_coverSheet, (hps q).choose_spec] at h

/-- **The lifted atlas**: a space charted over `X` is charted over `E`, each chart of `X` followed
by a local inverse of `p`. -/
@[reducible] def liftedChartedSpace {p : E → X} (hp : IsLocalHomeomorph p)
    (hps : Function.Surjective p) (M : Type*) [TopologicalSpace M] [ChartedSpace X M] :
    ChartedSpace E M where
  atlas := range fun y : M => (chartAt X y).trans (coverSheet hp hps (chartAt X y y)).symm
  chartAt y := (chartAt X y).trans (coverSheet hp hps (chartAt X y y)).symm
  mem_chart_source y := by
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source]
    exact ⟨mem_chart_source X y, mem_coverSheet_target hp hps _⟩
  chart_mem_atlas y := ⟨y, rfl⟩

/-- A space charted over a model admitting a surjective local homeomorphism from a real normed
space is **semilocally simply connected** (lean-causal's ball argument on the lifted atlas). -/
theorem semilocallySimplyConnected_of_isLocalHomeomorph_surjective {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {p : E → X} (hp : IsLocalHomeomorph p)
    (hps : Function.Surjective p) (M : Type*) [TopologicalSpace M] [ChartedSpace X M] :
    SemilocallySimplyConnected M := by
  letI := liftedChartedSpace hp hps M
  exact Causal.semilocallySimplyConnected_of_chartedSpace (E := E) M

/-- … and **locally path-connected** when `E` is. -/
theorem locPathConnectedSpace_of_isLocalHomeomorph_surjective [LocPathConnectedSpace E]
    {p : E → X} (hp : IsLocalHomeomorph p) (hps : Function.Surjective p) (M : Type*)
    [TopologicalSpace M] [ChartedSpace X M] : LocPathConnectedSpace M := by
  letI := liftedChartedSpace hp hps M
  exact ChartedSpace.locPathConnectedSpace E M

end LiftedCharts

/-! ## 3. Geroch's theorem for `(G, X)`-manifolds with `X` covered by a separable normed space -/

/-- **Geroch's theorem, covered-model form.** Let `G` act analytically by homeomorphisms on `X`,
and `p : E → X` be a surjective covering map from a separable real normed space. Then every
connected Hausdorff `(G, X)`-manifold is second countable: the developing map `M̃ → X` of its
universal cover lifts through `p` to a local homeomorphism `M̃ → E`, so `M̃` is second countable
by lean-causal's core theorem, and so is its image under the open surjection `proj`. -/
theorem secondCountableTopology_of_normedCover {X : Type*} [TopologicalSpace X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E] {G : Type*} [Group G]
    [MulAction G X] [ContinuousConstSMul G X] [IsAnalyticAction G X] {p : E → X}
    (hp : IsCoveringMap p) (hps : Function.Surjective p) (M : Type*) [TopologicalSpace M]
    [T2Space M] [ConnectedSpace M] [ChartedSpace X M] [HasGroupoid M (gxGroupoid G X)] :
    SecondCountableTopology M := by
  haveI : LocPathConnectedSpace M :=
    locPathConnectedSpace_of_isLocalHomeomorph_surjective hp.isLocalHomeomorph hps M
  have hM := semilocallySimplyConnected_of_isLocalHomeomorph_surjective hp.isLocalHomeomorph hps M
  obtain ⟨x₀⟩ := (inferInstance : Nonempty M)
  letI := coverChartedSpace X hM x₀
  obtain ⟨dev, -, -, hdev, -⟩ := developing_theorem (G := G) (X := X) hM x₀
  have hproj := UniversalCover.isCoveringMap_proj (y₀ := x₀) hM
  haveI : T2Space (UniversalCover M x₀) := t2Space_of_isCoveringMap hproj
  haveI := UniversalCover.simplyConnectedSpace (y₀ := x₀) hM
  obtain ⟨F, -, hF⟩ := (hp.existsUnique_continuousMap_lifts ⟨dev, hdev.continuous⟩
    (UniversalCover.base x₀) (hps (dev (UniversalCover.base x₀))).choose
    (hps _).choose_spec).exists
  have hFl : IsLocalHomeomorph F :=
    IsLocalHomeomorph.of_comp (by rw [hF]; exact hdev) hp.isLocalHomeomorph F.continuous
  haveI : SecondCountableTopology (UniversalCover M x₀) :=
    Causal.secondCountableTopology_of_isLocalHomeomorph hFl
  haveI : PathConnectedSpace M := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  exact (hproj.isQuotientMap UniversalCover.proj_surjective).secondCountableTopology hproj.isOpenMap

/-! ## 4. AdS -/

/-- `π : ũAdS₃ → X₋₁` read on the normed space `ℝ × ℝ²`. -/
def adsCoverNormed : ℝ × EuclideanSpace ℝ (Fin 2) → kModel (-1) 2 :=
  adsCover ∘ AdSCover.toProd.symm

theorem isCoveringMap_adsCoverNormed : IsCoveringMap adsCoverNormed :=
  isCoveringMap_adsCover.comp_homeomorph _

theorem surjective_adsCoverNormed : Function.Surjective adsCoverNormed :=
  surjective_adsCover.comp AdSCover.toProd.symm.surjective

/-- **Geroch's theorem for AdS structures**: every connected Hausdorff `(G₋₁, X₋₁)`-manifold is
second countable. -/
theorem secondCountableTopology_of_adsManifold (M : Type*) [TopologicalSpace M] [T2Space M]
    [ConnectedSpace M] [ChartedSpace (kModel (-1) 2) M]
    [HasGroupoid M (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2))] : SecondCountableTopology M :=
  secondCountableTopology_of_normedCover (G := kGroup (-1) 2) isCoveringMap_adsCoverNormed
    surjective_adsCoverNormed M

namespace SingularChartStructure

variable {M : Type*} [TopologicalSpace M]

/-- **The regular part of a singular κ-structure at κ = −1 on a Hausdorff space is second
countable when it is connected.** -/
theorem secondCountableTopology_regOpens_of_isConnected [T2Space M]
    (A : SingularKStructure (-1) M) (hc : IsConnected A.singᶜ) :
    SecondCountableTopology A.regOpens := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  haveI : ConnectedSpace A.regOpens := isConnected_iff_connectedSpace.1 hc
  exact secondCountableTopology_of_adsManifold A.regOpens

/-- **A connected Hausdorff space carrying a regular (`sing = ∅`) singular κ-structure at
κ = −1 is second countable.** -/
theorem secondCountableTopology_of_sing_eq_empty [T2Space M] [ConnectedSpace M]
    (A : SingularKStructure (-1) M) (hA : A.sing = ∅) : SecondCountableTopology M := by
  have hU : A.singᶜ = univ := by rw [hA, compl_empty]
  let h : A.regOpens ≃ₜ M := (Homeomorph.setCongr hU).trans (Homeomorph.Set.univ M)
  haveI := A.secondCountableTopology_regOpens_of_isConnected (by rw [hU]; exact isConnected_univ)
  exact h.symm.secondCountableTopology

/-! ## 5. Declaring a closed set singular -/

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X]

/-- **Declaring a closed set `C` singular**: the singular set `A.sing ∪ C`, the charts of `A`
restricted to `Cᶜ`. -/
def declareSing (A : SingularChartStructure G X M) {C : Set M} (hC : IsClosed C) :
    SingularChartStructure G X M where
  sing := A.sing ∪ C
  atlas := (fun e => e.restrOpen Cᶜ hC.isOpen_compl) '' A.atlas
  compatible := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨e', he', rfl⟩
    refine symm_trans_mem_gxGroupoid fun x hx => ?_
    rw [OpenPartialHomeomorph.restrOpen_source, OpenPartialHomeomorph.restrOpen_source] at hx
    exact eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hx.1.1 hx.2.1
  support_eq := by
    ext x
    simp only [mem_support, mem_image, mem_compl_iff, mem_union, not_or]
    constructor
    · rintro ⟨_, ⟨e, he, rfl⟩, hx⟩
      rw [OpenPartialHomeomorph.restrOpen_source] at hx
      refine ⟨fun hs => ?_, hx.2⟩
      have : x ∈ support A.atlas := mem_support.2 ⟨e, he, hx.1⟩
      rw [A.support_eq] at this
      exact this hs
    · rintro ⟨hs, hc⟩
      obtain ⟨e, he, hxe⟩ := A.exists_chart hs
      exact ⟨_, ⟨e, he, rfl⟩, by rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hxe, hc⟩⟩

@[simp] theorem declareSing_sing (A : SingularChartStructure G X M) {C : Set M}
    (hC : IsClosed C) : (A.declareSing hC).sing = A.sing ∪ C := rfl

end SingularChartStructure

/-! ## 6. Instances -/

/-- `ũAdS₃` minus a point is connected. -/
theorem isConnected_compl_singleton_adsCover (z : AdSCover 2) :
    IsConnected ({z}ᶜ : Set (AdSCover 2)) := by
  have h : 1 < Module.rank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) := by
    rw [← Module.finrank_eq_rank, Module.finrank_prod, Module.finrank_self,
      finrank_euclideanSpace, Fintype.card_fin]
    norm_num
  have e : AdSCover.toProd.symm '' ({AdSCover.toProd z}ᶜ) = ({z}ᶜ : Set (AdSCover 2)) := by
    rw [Homeomorph.image_compl, image_singleton, Homeomorph.symm_apply_apply]
  rw [← e]
  exact (isConnected_compl_singleton_of_one_lt_rank h _).image _
    AdSCover.toProd.symm.continuous.continuousOn

/-- **Instance of the regular form**: `ũAdS₃` with its regular structure `adsCoverStructure`
(`sing = ∅`) is second countable by `secondCountableTopology_of_sing_eq_empty`. -/
theorem secondCountableTopology_adsCover_geroch : SecondCountableTopology (AdSCover 2) :=
  adsCoverStructure.secondCountableTopology_of_sing_eq_empty adsCoverStructure_sing

/-- `ũAdS₃` with the point `z` declared singular. -/
def adsCoverPunctured (z : AdSCover 2) : SingularKStructure (-1) (AdSCover 2) :=
  adsCoverStructure.declareSing (isClosed_singleton (x := z))

theorem adsCoverPunctured_sing (z : AdSCover 2) : (adsCoverPunctured z).sing = {z} := by
  rw [adsCoverPunctured, SingularChartStructure.declareSing_sing, adsCoverStructure_sing,
    empty_union]

/-- **Instance of the regular-part form**, with a non-empty singular set: the regular part
`{z}ᶜ` of `adsCoverPunctured z` is connected, so it is second countable by
`secondCountableTopology_regOpens_of_isConnected`. -/
theorem secondCountableTopology_adsCoverPunctured_reg (z : AdSCover 2) :
    SecondCountableTopology (adsCoverPunctured z).regOpens :=
  (adsCoverPunctured z).secondCountableTopology_regOpens_of_isConnected
    (by rw [adsCoverPunctured_sing]; exact isConnected_compl_singleton_adsCover z)

end GX
