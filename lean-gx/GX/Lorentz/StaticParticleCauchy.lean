import GX.Lorentz.StaticParticleDomain
import GX.Lorentz.LineStaticDevRel
import GX.Lorentz.CauchyClass
import GX.BBS.AdSSlice
import GX.BBS.CauchyEmbedding

/-!
# BBS § 6, research: the slice `t = 0` of a static diamond about the vertex of `e(𝔢(L))` is a Cauchy surface of record, so the diamond is a member of the Cauchy class with a singular point

Target `T-bbs-s6-gh-particle-record` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N42 § 3; DEC-213, DEC-214, DEC-286). No ledger label, so nothing is
marked. Lives under `GX/Lorentz/` once graduated (DEC-33).

> For `IsCauchySurfaceFor`, the slice must also be a space-like surface of record and acausal for
> FutPast's curves: the curve clauses follow from `staticLe_of_isCurve_kle` and the intermediate
> value theorem; the `C¹` clause off the line follows from `isIso_regChart` and
> `adsCoverStructure_isSpacelikeC1_adsSlice`. […] Then `(M_c, B, D)` is in
> `cauchyExtensionTargets` with `B.sing ≠ ∅`. (N42 § 3, a **[r]** claim, proved here)

Imports strict GX modules only (lean-causal through them). **0 `sorry`**, standard axioms only.

## Main declarations

* **§ 1, model-free in the structure.** `GX.SingularChartStructure.IsSpacelikeC1.of_local`: the
  `C¹` space-like clause is local (if `S` agrees near each of its points, on an open `O`, with a
  set carrying the clause, `S` carries it), every κ.
* **§ 2, any particle-type structure with a static chart.** First for any chart
  `e : N → ℝ × X`, `X` metric geodesic, a `ChartIso` from every Causality of record onto
  `staticCausality X` (T-gx-chart-diamond-dedup moved these here from
  `GX.Lorentz.CauchyLocalRegular`, same names), with `M_r = chartDiamond e a r` and the slice
  `chartSlice` of `GX.Lorentz.StaticParticleDomain`: `GX.chartPreimage_staticLe_of_isCurve` (a
  causal curve of record of `B = A.restrictOpens e⁻¹(W)` is a static causal curve in `W`, any open
  `W` of the target), `GX.isClosed_chartSlice`, `GX.chartPreimage_isAcausal_slice` (`B.IsAcausal
  T`), `GX.chartPreimage_isEdgeless_slice` (`B.IsEdgeless T`, the neighbourhood being all of
  `e⁻¹(W)`), `GX.chartPreimage_isSpacelikeC1_slice` (`B.IsSpacelikeC1 (T ∩ B.singᶜ)`, given
  `hreg`: every regular point of `e.source` is in the source of an isomorphism `Γ` onto `ũAdS₃`
  with `θ ∘ Γ = t ∘ e + t₀`), **`GX.chartDiamond_isCauchySurfaceFor`** and
  **`GX.chartDiamond_cauchyExtensionTargets`** (compactness in the superlevel form
  `∀ c' > 0, IsCompact {x | c' ≤ r − d(a, x)}`). Then their instances at `X = H_α`, `a = apex`,
  `r = c` (`M_c = diamondDomain e c`, `T = diamondSlice e c`, `t₀ = 0`, the superlevel sets from
  `SphHemiCone.isCompact_superlevel_sub_rad`, so `c = π/2` is covered):
  `GX.diamondDomain_staticLe_of_isCurve`, `GX.isClosed_diamondSlice`,
  `GX.diamondDomain_isAcausal_slice`, `GX.diamondDomain_isEdgeless_slice`,
  `GX.diamondDomain_isSpacelikeC1_slice`, **`GX.diamondDomain_isCauchySurfaceFor`** (`T` a Cauchy
  surface of record of `B` for `(C'.restrict M_c).toSubtype`, every `C'` of record) and
  **`GX.diamondDomain_cauchyExtensionTargets`** (`(M_c, B, D) ∈ cauchyExtensionTargets`,
  `B.sing ≠ ∅`).
* **§ 3, at the vertex of `e(𝔢(L))`.**
  **`GX.GammaLinkCircle.DevData.PushAngle.exists_staticParticleCauchy`** (the target's statement:
  every time-like `L`, every angle data; the static chart is `lineStaticChart`, `hreg` from the
  sector charts `regChart`; the vertex lies in `M_c`, on `T`, and is singular), and the instance
  **`GX.exists_staticParticleCauchy_instance`** (the elliptic circle of cone angle `π`: the first
  member of the Cauchy class with a singular point, the vertex on its Cauchy surface of record).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| `IsCauchySurfaceFor`: `C.toPrecausality = A.precausality` | ✓ `toPrecausality_restrict_toSubtype` |
| `A.IsSpacelikeSurface T`: closed in `M_c` | ✓ preimage of `{t = 0}` |
| edgeless | ✓ with `U = M_c` at every point; the intermediate value theorem on `t ∘ e ∘ γ` |
| locally acausal | ✓ from the global acausality |
| `C¹` off the line | ✓ through `isIso_regChart`, `IsIso.symm` (already strict, `GX/BBS/FutPastLine.lean` l.805, every `(G, X)`), `IsIso.trans` (`GX/BBS/SingularLines.lean` l.1195) and `IsIso.isSpacelikeC1_image` |
| `A.IsAcausal T` for FutPast's curves | ✓ route changed, see SCOPE (a) |
| `C.IsAcausal T`, `C.IsAchronal T`, `C.IsCauchySurface T` | ✓ from `diamondDomain_causal` |
| `(M_c, B, D) ∈ cauchyExtensionTargets`, `B.sing ≠ ∅` | ✓ every Causality `C'` of record |
| the vertex in `M_c` (prose only in `StaticParticleDomain`) | ✓ proved: on `T` and in `B.sing` |
| the static chart of `exists_lineStaticChartIso` | ✓ the same chart (`lineStaticChart`); § 2 is stated for any chart with the properties used |

## SCOPE (disclosed)

* **(a) Route of the curve clauses.** N42 § 3 routes `A.IsAcausal T` through
  `staticLe_of_isCurve_kle` and `dist_le_of_isCurve_kle` (window hypotheses `hcos`,
  `|Δt| < π/2`). Here a sub-arc of a causal curve of record is one `CurveJoin`, so it relates its
  ends in the Causality of record, and the `ChartIso` restricted to `M_c`
  (`isCausalIso_restrict_of_chartIso`) carries that to `staticLe` in `D_c`; no window hypothesis.
  The statement is the one N42 § 3 asks.
* **(b) The step « with a choice »** (an `IsIso.symm` at κ or the pointwise clause) has no choice
  left: `SingularChartStructure.IsIso.symm` is strict for every `(G, X)`.
* **(c) `hreg` in § 2** is a hypothesis of the general form only; at the vertex of `e(𝔢(L))` it is
  proved (`exists_mem_regChart_source`, `isIso_regChart`, `regChart_apply`). At a singular point of
  an arbitrary particle structure it is clause (vii) of `exists_particleStaticChart`
  (`GX/Lorentz/ParticleStaticCurves.lean`), consumed by `GX/Lorentz/ParticleCauchyLocal.lean`.
* **(d) No Hausdorff or countability hypothesis on `N`** in § 2: the diamond domain is T2 and
  second countable by `diamondDomain_t2Space_secondCountable` (`StaticParticleDomain`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports.
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX

/-! ## 1. Locality of the `C¹` space-like clause -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **The `C¹` space-like clause is local**: if near every point of `S` the set `S` agrees, on an
open `O`, with a set `S'` carrying the clause, then `S` carries it. -/
theorem IsSpacelikeC1.of_local {S : Set M}
    (h : ∀ x ∈ S, ∃ O : Set M, IsOpen O ∧ x ∈ O ∧ ∃ S' : Set M, A.IsSpacelikeC1 S' ∧
      S ∩ O ⊆ S' ∧ S' ∩ O ⊆ S) : A.IsSpacelikeC1 S := by
  intro x hx e he hxe
  obtain ⟨O, hO, hxO, S', hS', h1, h2⟩ := h x hx
  obtain ⟨V, hV, hVe, D, hDo, f, hf, hemb, himg, hpos⟩ := hS' x (h1 ⟨hx, hxO⟩) e he hxe
  have hOe : IsOpen (e '' (e.source ∩ O)) := e.isOpen_image_source_inter hO
  obtain ⟨Ot, hOt, hOteq⟩ := isOpen_induced_iff.1 hOe
  have hfmem : ∀ u ∈ D, ∃ y ∈ S' ∩ V, (e y : KAmb 2) = f u := fun u hu => by
    have : f u ∈ f '' D := ⟨u, hu, rfl⟩
    rw [himg] at this
    obtain ⟨y, hy, hye⟩ := this
    exact ⟨y, hy, hye⟩
  have hOt_iff : ∀ y ∈ e.source, ((e y : KAmb 2) ∈ Ot ↔ y ∈ O) := fun y hy => by
    constructor
    · intro hyO
      have : e y ∈ Subtype.val ⁻¹' Ot := hyO
      rw [hOteq] at this
      obtain ⟨y₀, ⟨hy₀s, hy₀O⟩, hy₀e⟩ := this
      rw [e.injOn hy₀s hy hy₀e] at hy₀O
      exact hy₀O
    · intro hyO
      have : e y ∈ e '' (e.source ∩ O) := ⟨y, ⟨hy, hyO⟩, rfl⟩
      rw [← hOteq] at this
      exact this
  refine ⟨V ∩ O, inter_mem hV (hO.mem_nhds hxO), fun y hy => hVe hy.1, D ∩ f ⁻¹' Ot,
    hf.continuousOn.isOpen_inter_preimage hDo hOt, f, hf.mono inter_subset_left,
    hemb.comp (IsEmbedding.inclusion inter_subset_left), ?_, fun u hu => hpos u hu.1⟩
  ext z
  constructor
  · rintro ⟨u, ⟨huD, huO⟩, rfl⟩
    obtain ⟨y, ⟨hyS, hyV⟩, hye⟩ := hfmem u huD
    have hyO : y ∈ O := (hOt_iff y (hVe hyV)).1 (by rw [hye]; exact huO)
    exact ⟨y, ⟨h2 ⟨hyS, hyO⟩, hyV, hyO⟩, hye⟩
  · rintro ⟨y, ⟨hyS, hyV, hyO⟩, rfl⟩
    have : (e y : KAmb 2) ∈ f '' D := by
      rw [himg]; exact ⟨y, ⟨h1 ⟨hyS, hyO⟩, hyV⟩, rfl⟩
    obtain ⟨u, huD, hu⟩ := this
    refine ⟨u, ⟨huD, ?_⟩, hu⟩
    show f u ∈ Ot
    rw [hu]
    exact (hOt_iff y (hVe hyV)).2 hyO

end SingularChartStructure

/-! ## 2. The diamond domain of a static chart: the Cauchy surface of record -/

section Chart

open SingularChartStructure

variable {N : Type} [TopologicalSpace N] {A : SingularKStructure (-1) N}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph N (ℝ × X)}

/-- **A causal curve of record of `e⁻¹(W)` is a static causal curve** between any two parameters
`0 ≤ u < v ≤ 1`, read in `W` (any open `W` of the target). -/
theorem chartPreimage_staticLe_of_isCurve {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) {γ : ℝ → chartPreimage e W}
    (hγ : (A.restrictOpens (chartPreimage e W)).IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) :
    Causal.staticLe (W : Set (ℝ × X)) (e (γ u)) (e (γ v)) := by
  have hiso := isCausalIso_restrict_of_chartIso he (chartPreimage_le_chartSource _)
    (image_chartPreimage hW)
  have hj : CurveJoin ((A.restrictOpens (chartPreimage e W)).IsCurve (KLe (-1)))
      (⊤ : Opens (chartPreimage e W)) (γ u) (γ v) :=
    ⟨fun r => γ (u + (v - u) * r), hγ.comp_affine hu huv hv, fun _ _ => trivial, by simp,
      by simp⟩
  have hle : ((C'.restrict (chartPreimage e W)).toSubtype).le ⊤ (γ u) (γ v) := by
    show ((C'.restrict (chartPreimage e W)).toSubtype).toPrecausality.le _ _ _
    rw [toPrecausality_restrict_toSubtype hC']
    exact Relation.TransGen.single hj
  have h2 := hiso.le_top_iff.1 hle
  exact Causal.staticLe.mono h2 (Causal.imageOpens_le _)

omit [Causal.GeodesicSpace X] in
/-- **The slice `t = 0` is closed** in `e⁻¹(W)`. -/
theorem isClosed_chartSlice {W : Opens (ℝ × X)} : IsClosed (chartSlice e W) :=
  isClosed_eq (continuous_fst.comp (e.continuousOn.comp_continuous continuous_subtype_val
    fun y => y.2.1)) continuous_const

/-- **The slice `t = 0` is acausal for the causal curves of record** (FutPast's curves of the
restricted structure): a causal curve of record from the slice to the slice is constant. -/
theorem chartPreimage_isAcausal_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) :
    (A.restrictOpens (chartPreimage e W)).IsAcausal (chartSlice e W) := by
  rintro γ hγ - h0 h1 ⟨s, hs, hne⟩
  apply hne
  have h0' : (e (γ 0)).1 = 0 := h0
  have h1' : (e (γ 1)).1 = 0 := h1
  have key : e (γ s) = e (γ 0) := by
    rcases hs.1.eq_or_lt with h | h
    · rw [← h]
    · have hle0 := chartPreimage_staticLe_of_isCurve hC' he hW hγ le_rfl h hs.2
      have ht1 : (e (γ s)).1 ≤ 0 := by
        rcases hs.2.eq_or_lt with h' | h'
        · rw [h']; exact h1'.le
        · exact (chartPreimage_staticLe_of_isCurve hC' he hW hγ h.le h' le_rfl).1.trans h1'.le
      exact (hle0.eq_of_fst_eq (by linarith [hle0.1])).symm
  exact Subtype.ext (e.injOn (γ s).2.1 (γ 0).2.1 key)

/-- **The slice `t = 0` is edgeless** (`bbsdef:locally_achronal_subset_edgeless`, with the
neighbourhood all of `e⁻¹(W)` at every point): every causal curve of record from the time-like
past of a point of the slice to its time-like future meets the slice (the intermediate value
theorem on `t ∘ e ∘ γ`). -/
theorem chartPreimage_isEdgeless_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {W : Opens (ℝ × X)}
    (hW : (W : Set (ℝ × X)) ⊆ e.target) :
    (A.restrictOpens (chartPreimage e W)).IsEdgeless (chartSlice e W) := by
  have hac := chartPreimage_isAcausal_slice hC' he hW
  refine ⟨IsAchronalFor.isLocallyAchronalFor hac.isAchronal, fun x hx => ⟨univ, univ_mem, ?_⟩⟩
  rintro γ hγ - ⟨δ, hδ, -, hδ0, hδ1⟩ ⟨η, hη, -, hη0, hη1⟩
  have hx' : (e x).1 = 0 := hx
  have ha : (e (γ 0)).1 ≤ 0 := by
    have := (chartPreimage_staticLe_of_isCurve hC' he hW (hδ.mono fun _ _ h => KLt.kle h) le_rfl
      zero_lt_one le_rfl).1
    rw [hδ0, hδ1, hx'] at this
    exact this
  have hb : 0 ≤ (e (γ 1)).1 := by
    have := (chartPreimage_staticLe_of_isCurve hC' he hW (hη.mono fun _ _ h => KLt.kle h) le_rfl
      zero_lt_one le_rfl).1
    rw [hη0, hη1, hx'] at this
    exact this
  have hc : ContinuousOn (fun s => (e (γ s : N)).1) (Icc 0 1) :=
    continuous_fst.comp_continuousOn (e.continuousOn.comp
      (continuous_subtype_val.comp_continuousOn hγ.1) fun s _ => (γ s).2.1)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hc ⟨ha, hb⟩
  exact ⟨s, hs, hfs⟩

omit [Causal.GeodesicSpace X] in
/-- **The `C¹` space-like clause off the line**: if every regular point of the source of `e` lies
in the source of an isomorphism `Γ` onto `ũAdS₃` whose time `θ` is the static time `t` of `e` up
to a constant `t₀`, then `(t = 0) ∩ (e⁻¹(W))*` is a `C¹` embedded space-like surface (it is read
in `Γ` as the slice `θ = t₀` of `ũAdS₃`, `adsCoverStructure_isSpacelikeC1_adsSlice`, moved by
`IsIso.isSpacelikeC1_image` along the inverse of `Γ` composed with the inclusion of `e⁻¹(W)`). -/
theorem chartPreimage_isSpacelikeC1_slice {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {W : Opens (ℝ × X)} :
    (A.restrictOpens (chartPreimage e W)).IsSpacelikeC1
      (chartSlice e W ∩ (A.restrictOpens (chartPreimage e W)).singᶜ) := by
  apply IsSpacelikeC1.of_local
  rintro y ⟨-, hys⟩
  have hys' : (y : N) ∉ A.sing := hys
  obtain ⟨Γ, hΓ, hyΓ, hang⟩ := hreg y y.2.1 hys'
  have hι := A.isIso_restrictOpens_incl (chartPreimage e W) ⟨y⟩
  set Φ := ((chartPreimage e W).openPartialHomeomorphSubtypeCoe ⟨y⟩).trans Γ with hΦdef
  have hΦ : (A.restrictOpens (chartPreimage e W)).IsIso adsCoverStructure Φ := hι.trans hΓ
  have hψ := hΦ.symm
  have hΦs : ∀ x, x ∈ Φ.source ↔ (x : N) ∈ Γ.source := by
    intro x
    rw [hΦdef, OpenPartialHomeomorph.trans_source,
      TopologicalSpace.Opens.openPartialHomeomorphSubtypeCoe_source]
    simp
  have hΦa : ∀ x ∈ Φ.source, (Φ x).angle = (e x).1 + t₀ := fun x hx =>
    hang x ((hΦs x).1 hx) x.2.1
  have hT' : adsCoverStructure.IsSpacelikeC1 (adsSlice t₀ ∩ Φ.symm.source) :=
    IsSpacelikeC1.of_local fun z hz => ⟨Φ.symm.source, Φ.symm.open_source, hz.2,
      adsSlice t₀ ∩ adsCoverStructure.singᶜ, adsCoverStructure_isSpacelikeC1_adsSlice t₀,
      fun w hw => ⟨hw.1.1, by simp⟩, fun w hw => ⟨hw.1.1, hw.2⟩⟩
  have hB1 := hψ.isSpacelikeC1_image inter_subset_right (fun w _ => by simp) hT'
  refine ⟨Φ.source, Φ.open_source, (hΦs y).2 hyΓ, _, hB1, ?_, ?_⟩
  · rintro x ⟨⟨hxT, -⟩, hxΦ⟩
    refine ⟨Φ x, ⟨?_, Φ.map_source hxΦ⟩, Φ.left_inv hxΦ⟩
    show (Φ x).angle = t₀
    rw [hΦa x hxΦ]
    have hxT' : (e x).1 = 0 := hxT
    rw [hxT', zero_add]
  · rintro _ ⟨⟨z, ⟨hz0, hzs⟩, rfl⟩, hxΦ⟩
    have hzx : Φ (Φ.symm z) = z := Φ.right_inv hzs
    refine ⟨?_, fun hsing => ?_⟩
    · show (e (Φ.symm z : N)).1 = 0
      have h1 := hΦa _ hxΦ
      rw [hzx] at h1
      have hz0' : z.angle = t₀ := hz0
      linarith
    · have := (hψ.1 z hzs).1 hsing
      simp at this

/-- **The slice `t = 0` of the diamond domain is a Cauchy surface of record**
(`IsCauchySurfaceFor`, DEC-269 (a)), for every Causality `C'` of record: `D` extends the
precausality of `B = A.restrictOpens M_r`; the slice is closed, edgeless, locally acausal, `C¹`
space-like off the line, acausal for the curves of record, acausal and achronal for `D`, and a
lean-causal Cauchy surface of `D`. Compactness in the superlevel form, as `chartDiamond_causal`
(a compact `closedBall a r` gives it by `isCompact_superlevel_diamondBound`). -/
theorem chartDiamond_isCauchySurfaceFor
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality X) e) {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {a : X} {r : ℝ}
    (hK : ∀ c' : ℝ, 0 < c' → IsCompact {x : X | c' ≤ r - dist a x})
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target)
    {C' : Causal.Causality N} (hC' : C'.toPrecausality = A.precausality) :
    (A.restrictOpens (chartDiamond e a r)).IsCauchySurfaceFor
      ((C'.restrict (chartDiamond e a r)).toSubtype) (chartSlice e (StaticGraph.staticDiamond a 0 r)) := by
  have hac := chartPreimage_isAcausal_slice hC' (hiso C' hC') hD
  obtain ⟨-, -, -, -, hS, hacc, hach⟩ := chartDiamond_causal (hiso C' hC') hK hD
  exact ⟨toPrecausality_restrict_toSubtype hC', ⟨isClosed_chartSlice,
    chartPreimage_isEdgeless_slice hC' (hiso C' hC') hD, hac.isLocallyAchronalFor,
    chartPreimage_isSpacelikeC1_slice hreg⟩, hac, hacc, hach, hS⟩

/-- **The diamond domain of any static chart of a particle structure is a member of the Cauchy
class** (DEC-286), connected, for every Causality `C'` of record, the slice `t = 0` a Cauchy
surface of record; compactness in the superlevel form, `X` second countable. -/
theorem chartDiamond_cauchyExtensionTargets [SecondCountableTopology X]
    (hA : A.IsParticleStructure)
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality X) e) {t₀ : ℝ}
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + t₀) {a : X} {r : ℝ}
    (hr : 0 < r) (hK : ∀ c' : ℝ, 0 < c' → IsCompact {x : X | c' ≤ r - dist a x})
    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :
    ConnectedSpace (chartDiamond e a r) ∧
      ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets (chartDiamond e a r) (A.restrictOpens (chartDiamond e a r))
            ((C'.restrict (chartDiamond e a r)).toSubtype) ∧
          (A.restrictOpens (chartDiamond e a r)).IsCauchySurfaceFor
            ((C'.restrict (chartDiamond e a r)).toSubtype)
            (chartSlice e (StaticGraph.staticDiamond a 0 r)) := by
  obtain ⟨hT2, hSC⟩ := chartDiamond_t2Space_secondCountable (e := e) hD
  have hB : (A.restrictOpens (chartDiamond e a r)).IsParticleStructure := hA.restrictOpens
  refine ⟨chartDiamond_connectedSpace hr hD, fun C' hC' => ?_⟩
  have hS := chartDiamond_isCauchySurfaceFor hiso hreg hK hD hC'
  obtain ⟨hcaus, -⟩ := chartDiamond_causal (hiso C' hC') hK hD
  exact ⟨⟨⟨⟨hT2, hSC, hB⟩, hcaus⟩, _, hS⟩, hS⟩

end Chart

section Particle

open SingularChartStructure

variable {N : Type} [TopologicalSpace N] {A : SingularKStructure (-1) N} {α : ℝ} [Fact (0 < α)]
  {e : OpenPartialHomeomorph N (ℝ × SphHemiCone α)}

omit [Fact (0 < α)] in
/-- `hreg` with no time offset is `hreg` with the offset `t₀ = 0`. -/
private theorem hreg_add_zero
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1) :
    ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1 + 0 := fun y hy hys =>
  (hreg y hy hys).imp fun _ h => ⟨h.1, h.2.1, fun z hz hz' => by rw [add_zero]; exact h.2.2 z hz hz'⟩

/-- **A causal curve of record of the diamond domain is a static causal curve** between any two
parameters `0 ≤ u < v ≤ 1`, read in `D_c`: `chartPreimage_staticLe_of_isCurve` at `W = D_c`. -/
theorem diamondDomain_staticLe_of_isCurve {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e) {c : ℝ}
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) {γ : ℝ → diamondDomain e c}
    (hγ : (A.restrictOpens (diamondDomain e c)).IsCurve (KLe (-1)) γ) {u v : ℝ} (hu : 0 ≤ u)
    (huv : u < v) (hv : v ≤ 1) :
    Causal.staticLe (sphDiamond α c : Set (ℝ × SphHemiCone α)) (e (γ u)) (e (γ v)) :=
  chartPreimage_staticLe_of_isCurve hC' he hD hγ hu huv hv

omit [Fact (0 < α)] in
/-- **The slice `t = 0` is closed** in the diamond domain. -/
theorem isClosed_diamondSlice {c : ℝ} : IsClosed (diamondSlice e c) :=
  isClosed_chartSlice (W := sphDiamond α c)

/-- **The slice `t = 0` is acausal for the causal curves of record** (FutPast's curves of the
restricted structure): `chartPreimage_isAcausal_slice` at `W = D_c`. -/
theorem diamondDomain_isAcausal_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e) {c : ℝ}
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    (A.restrictOpens (diamondDomain e c)).IsAcausal (diamondSlice e c) :=
  chartPreimage_isAcausal_slice hC' he hD

/-- **The slice `t = 0` is edgeless** (`bbsdef:locally_achronal_subset_edgeless`, with `U = M_c`
at every point): `chartPreimage_isEdgeless_slice` at `W = D_c`. -/
theorem diamondDomain_isEdgeless_slice {C' : Causal.Causality N}
    (hC' : C'.toPrecausality = A.precausality)
    (he : Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e) {c : ℝ}
    (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    (A.restrictOpens (diamondDomain e c)).IsEdgeless (diamondSlice e c) :=
  chartPreimage_isEdgeless_slice hC' he hD

omit [Fact (0 < α)] in
/-- **The `C¹` space-like clause off the line**: if every regular point of the source of `e` lies
in the source of an isomorphism `Γ` onto `ũAdS₃` whose time `θ` is the static time `t` of `e`,
then `(t = 0) ∩ M_c*` is a `C¹` embedded space-like surface: `chartPreimage_isSpacelikeC1_slice`
at `W = D_c`, `t₀ = 0`. -/
theorem diamondDomain_isSpacelikeC1_slice
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1) {c : ℝ} :
    (A.restrictOpens (diamondDomain e c)).IsSpacelikeC1
      (diamondSlice e c ∩ (A.restrictOpens (diamondDomain e c)).singᶜ) :=
  chartPreimage_isSpacelikeC1_slice (hreg_add_zero hreg) (W := sphDiamond α c)

/-- **The slice `t = 0` of the diamond domain is a Cauchy surface of record**
(`IsCauchySurfaceFor`, DEC-269 (a)), for every Causality `C'` of record:
`chartDiamond_isCauchySurfaceFor` at `X = H_α`, `a = apex`, `r = c`, `t₀ = 0`, the superlevel
sets from `SphHemiCone.isCompact_superlevel_sub_rad` (so `c = π/2` is covered). -/
theorem diamondDomain_isCauchySurfaceFor
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e)
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1) {c : ℝ}
    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target)
    {C' : Causal.Causality N} (hC' : C'.toPrecausality = A.precausality) :
    (A.restrictOpens (diamondDomain e c)).IsCauchySurfaceFor
      ((C'.restrict (diamondDomain e c)).toSubtype) (diamondSlice e c) :=
  chartDiamond_isCauchySurfaceFor hiso (hreg_add_zero hreg)
    (fun _ h => SphHemiCone.isCompact_superlevel_sub_rad hc h) hD hC'

/-- **The diamond domain is a member of the Cauchy class with a singular point** (DEC-286):
`(M_c, B, D) ∈ cauchyExtensionTargets` for every Causality `C'` of record, the slice `t = 0` a
Cauchy surface of record (`chartDiamond_cauchyExtensionTargets` at the apex), and `B.sing`
non-empty (`diamondDomain_sing_nonempty`). -/
theorem diamondDomain_cauchyExtensionTargets (hA : A.IsParticleStructure)
    (hiso : ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
      Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e)
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing)
    (hreg : ∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover 2),
      A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
        ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle = (e z).1) {c : ℝ} (hc0 : 0 < c)
    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :
    (A.restrictOpens (diamondDomain e c)).sing.Nonempty ∧
      ∀ C' : Causal.Causality N, C'.toPrecausality = A.precausality →
        cauchyExtensionTargets (diamondDomain e c) (A.restrictOpens (diamondDomain e c))
            ((C'.restrict (diamondDomain e c)).toSubtype) ∧
          (A.restrictOpens (diamondDomain e c)).IsCauchySurfaceFor
            ((C'.restrict (diamondDomain e c)).toSubtype) (diamondSlice e c) :=
  ⟨diamondDomain_sing_nonempty hsing hc0 hD,
    (chartDiamond_cauchyExtensionTargets hA hiso (hreg_add_zero hreg) hc0
      (fun _ h => SphHemiCone.isCompact_superlevel_sub_rad hc h) hD).2⟩

end Particle

/-! ## 3. At the vertex of `e(𝔢(L))` -/

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

namespace GammaLinkCircle.DevData

variable {Δ : C.DevData}

namespace PushAngle

open SingularChartStructure

/-- **The static diamond about the vertex of `e(𝔢(L))` is a member of the Cauchy class with a
singular point** (N42 § 3, the target's statement). For angle data `A` of a time-like line, there
are a radius `ε > 0`, the static chart `e` (source `Susp.ball ε`, a `Causal.ChartIso` from every
Causality of record onto `staticCausality H_α`, `α = C.coneAngle`) and `c₀ > 0` such that, for
every `0 < c ≤ c₀`, `D_c ⊆ e.target`, the vertex lies in `M_c = e⁻¹(D_c)` on the slice `t = 0`
and is singular for `B = (Δ.liftedSusp.kSuspStructure (−1)).restrictOpens M_c`, and for every
Causality `C'` of record, with `D = (C'.restrict M_c).toSubtype`: `(M_c, B, D)` is in the Cauchy
class and the slice `t = 0` is a Cauchy surface of record of `B` for `D`. -/
theorem exists_staticParticleCauchy (A : Δ.PushAngle) :
    haveI := A.fact_coneAngle_pos
    ∃ ε : NNReal, 0 < ε ∧ ∃ e : OpenPartialHomeomorph (Susp (BiSusp L))
        (ℝ × SphHemiCone C.coneAngle), e.source = Susp.ball ε ∧
      (∀ C' : Causal.Causality (Susp (BiSusp L)),
        C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle)) e) ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c : ℝ, 0 < c → c ≤ c₀ →
        (sphDiamond C.coneAngle c : Set (ℝ × SphHemiCone C.coneAngle)) ⊆ e.target ∧
        let B := (Δ.liftedSusp.kSuspStructure (-1)).restrictOpens (diamondDomain e c)
        (∀ y ∈ (Susp.O : Set (Susp (BiSusp L))), ∃ hy : y ∈ diamondDomain e c,
          (⟨y, hy⟩ : diamondDomain e c) ∈ diamondSlice e c ∩ B.sing) ∧
        ∀ C' : Causal.Causality (Susp (BiSusp L)),
          C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
          cauchyExtensionTargets (diamondDomain e c) B ((C'.restrict (diamondDomain e c)).toSubtype) ∧
            B.IsCauchySurfaceFor ((C'.restrict (diamondDomain e c)).toSubtype)
              (diamondSlice e c) := by
  haveI := C.nonempty
  haveI := A.fact_coneAngle_pos
  obtain ⟨ε₀, hε₀, hgood⟩ := A.exists_lineStatic_radius'
  obtain ⟨h, hT, -⟩ := hgood ε₀ le_rfl
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  have hOb : singLine L 0 ∈ (Susp.ball ε₀ : Set (Susp (BiSusp L))) := Susp.O_subset_ball hε₀ hO
  have h0 : ((0 : ℝ), (SphHemiCone.apex : SphHemiCone C.coneAngle)) ∈
      (A.lineStaticChart h hT).target := by
    rw [← A.lineStaticHomeo_of_mem_O h hT ⟨singLine L 0, hOb⟩ hO]
    exact (A.lineStaticHomeo h hT ⟨singLine L 0, hOb⟩).2
  have hiso : ∀ C' : Causal.Causality (Susp (BiSusp L)),
      C'.toPrecausality = (Δ.liftedSusp.kSuspStructure (-1)).precausality →
        Causal.ChartIso C' (Causal.staticCausality (SphHemiCone C.coneAngle))
          (A.lineStaticChart h hT) := fun C' hC' => A.chartIso_lineStaticChart h hT hC'
  have hsing : ∀ y ∈ (A.lineStaticChart h hT).source,
      ((A.lineStaticChart h hT) y).2 = SphHemiCone.apex ↔
        y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing := fun y hy => by
    rw [A.lineStaticChart_apply h hT hy]
    exact A.lineStaticHomeo_snd_eq_apex_iff h hT (-1) ⟨y, hy⟩
  have hvert : ∀ y ∈ (Susp.O : Set (Susp (BiSusp L))), y ∈ (A.lineStaticChart h hT).source ∧
      (A.lineStaticChart h hT) y = (0, SphHemiCone.apex) := fun y hy =>
    ⟨Susp.O_subset_ball hε₀ hy, by
      rw [A.lineStaticChart_apply h hT (Susp.O_subset_ball hε₀ hy)]
      exact A.lineStaticHomeo_of_mem_O h hT ⟨y, Susp.O_subset_ball hε₀ hy⟩ hy⟩
  have hreg : ∀ y ∈ (A.lineStaticChart h hT).source,
      y ∉ (Δ.liftedSusp.kSuspStructure (-1)).sing →
      ∃ Γ : OpenPartialHomeomorph (Susp (BiSusp L)) (AdSCover 2),
        (Δ.liftedSusp.kSuspStructure (-1)).IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧
          ∀ z ∈ Γ.source, z ∈ (A.lineStaticChart h hT).source →
            (Γ z).angle = ((A.lineStaticChart h hT) z).1 := fun y hy hys => by
    obtain ⟨φ₀, δ, hδα, hδ2, hyΓ⟩ := A.exists_mem_regChart_source h hT hy hys
    refine ⟨A.regChart h hT φ₀ δ hδα hδ2, A.isIso_regChart h hT φ₀ δ hδα hδ2, hyΓ,
      fun z hz _ => ?_⟩
    rw [A.regChart_apply h hT φ₀ δ hδα hδ2 hz, AdSCover.angle_mk]
  obtain ⟨c₀, hc₀, hc₀π, hsub⟩ := exists_sphDiamond_subset (A.isOpen_staticWin ε₀) h0
  refine ⟨ε₀, hε₀, A.lineStaticChart h hT, rfl, hiso, c₀, hc₀, fun c hc hcc => ?_⟩
  have hD := hsub c hcc
  obtain ⟨-, hrest⟩ := diamondDomain_cauchyExtensionTargets
    (Δ.isParticleStructure (-1) A.minkQ_pt_neg) hiso hsing hreg hc (hcc.trans hc₀π) hD
  refine ⟨hD, fun y hy => ?_, hrest⟩
  obtain ⟨hys, hey⟩ := hvert y hy
  have hyM : y ∈ diamondDomain (A.lineStaticChart h hT) c :=
    ⟨hys, by
      show (A.lineStaticChart h hT) y ∈ (sphDiamond C.coneAngle c : Set _)
      rw [hey]
      exact zero_apex_mem_sphDiamond hc⟩
  refine ⟨hyM, ?_, ?_⟩
  · show ((A.lineStaticChart h hT) y).1 = 0
    rw [hey]
  · show y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing
    exact (hsing y hys).1 (by rw [hey])

end PushAngle

end GammaLinkCircle.DevData

open SingularChartStructure in
/-- **Instance**: the elliptic circle of cone angle `π`. At the vertex of its model `e(𝔢(L))` at
`κ = −1`, an open set `M` and a set `T ⊆ M` such that, for `B` the restricted structure (a particle
structure) and `D` the restriction of its Causality of record `adsParticleCausality`, `(M, B, D)`
is in the Cauchy class, `T` is a Cauchy surface of record of `B` for `D`, and the vertex is a
point of `M` lying on `T` and in `B.sing`: the first member of the Cauchy class with a singular
point, as a Lean term. -/
theorem exists_staticParticleCauchy_instance :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)
      (hA : (Δ.liftedSusp.kSuspStructure (-1)).IsParticleStructure),
      C.coneAngle = Real.pi ∧
      ∃ (M : Opens (Susp (BiSusp L))) (T : Set M) (x : M),
        (x : Susp (BiSusp L)) ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
        x ∈ T ∩ ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).sing ∧
        cauchyExtensionTargets M ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M)
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M).toSubtype) ∧
        ((Δ.liftedSusp.kSuspStructure (-1)).restrictOpens M).IsCauchySurfaceFor
          ((((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality hA).restrict M).toSubtype)
          T := by
  obtain ⟨L, _, C, hpC, hθ⟩ := exists_elliptic_pi minkQ_pole_neg
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0 := hpC ▸ minkQ_pole_neg
  obtain ⟨A⟩ := Δ.nonempty_pushAngle hp
  haveI := C.nonempty
  have hA := Δ.isParticleStructure (-1) hp
  obtain ⟨ε, hε, e, -, -, c₀, hc₀, hall⟩ := A.exists_staticParticleCauchy
  obtain ⟨-, hvert, hrest⟩ := hall c₀ hc₀ le_rfl
  have hO : singLine L 0 ∈ (Susp.O : Set (Susp (BiSusp L))) := by
    show (singLine L 0).r = 0
    simp [singLine]
  obtain ⟨hyM, hyT⟩ := hvert _ hO
  obtain ⟨hK, hS⟩ := hrest _ ((Δ.liftedSusp.kSuspStructure (-1)).adsParticleCausality_toPrecausality
    hA)
  exact ⟨L, inferInstance, C, Δ, hA, hθ, _, _, ⟨singLine L 0, hyM⟩, hO, hyT, hK, hS⟩

end GX
