import GX.Lorentz.SlicePush

/-!
# BBS § 7.2, research: a push box, one vertical push fixed in advance with an amplitude for every space-like surface of record that meets its support in the core

Target `T-bbs-s7-slice-pushoff` (`roadmap/roadmap.toml`, kind `research`, paper `bbs`; route
`papers/bbs/NOTES-3+1.md` N68 § 4, corrected by the audit of T-bbs-s7-slice-push). No ledger label
is marked: this is the first lemma of the push-offs of a slice, toward
`bbsrem:itemize_spacelike_slice_through` (`colI_v1.tex` l.3031–3040),
`bbscor:hs_sphere_lemma_surgery_key_spacetime` (l.3042) and
`bbsrem:defined_cauchy_surfaces_smooth` (l.2469–2474). **0 `sorry`**, standard axioms only.

> *The push-off.* `S₀` is covered by the interiors of boxes `B_i`, locally finite. Composing the
> pushes with amplitudes `r_i` chosen one after the other, small, gives a homeomorphism `h` with
> `h(S₀)` a space-like surface of record (N68 § 4)

`GX.SlicePush.exists_isSlicePush` does not compose: its chart, support and push are chosen after the
surface. Here the push is chosen first, from one surface, and the amplitude after any other surface.

## Main declarations

* **`GX.SlicePush.exists_isPushBox`**: `M` Hausdorff, `A` a particle structure at κ = −1, `S` a
  space-like surface of record, `x ∈ S`, `O ∈ 𝓝 x`: a push box in `O` whose nucleus `V` contains `x`
  and with `S ∩ K ⊆ G`; if `x` is singular, the singular points of the chart are those of the vertical
  line through `x`; small balls about `(e x).2` are discs.
* `GX.SlicePush.IsPushBox A O e a ν w₀ β K G V δ₀ h`: the data. `e` is a static chart; `K ⊆ O` is
  compact, `h r` is the identity off `K`; on the open core `G ⊆ e.source`, for `|r| ≤ δ₀`, `h r` is
  `(t, y) ↦ (t + rβ(y), y)`; `β = 1` on the open nucleus `V ⊆ G ∩ K`; `r ↦ h r z` is constant or a
  future time-like curve of record. **`amplitude`**: every space-like surface of record `S` with
  `S ∩ K ⊆ G` has an `r₀ > 0` with `h r (S)` space-like of record for `|r| ≤ r₀`. **`graph`**: every
  space-like surface of record is a strict graph in `e` at each of its points in the source.
* `GX.SlicePush.PushBox A O`: the same, bundled, to speak of finite families of boxes.
* `GX.SlicePush.exists_isPushBox_of_graph`: the box in a given static chart.
* `GX.SlicePush.exists_amplitude`: the amplitude, for a push given by its formula on `G`.
* `GX.SlicePush.exists_isGraphAt_singular_gen`: at a point of a line, `GX.SlicePush.exists_isGraphAt_singular`
  for a chart where the point is `(b, apex)`, any `b` (there `b = 0`).
* `GX.SlicePush.ClausesAt`: the clauses of record of a space-like surface at one point.

## Hypothesis checklist

| the route | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1 | ✓ `T2Space M`, `A.IsParticleStructure` |
| `x ∈ S₀`, `O` a neighbourhood of `x` | ✓ `S₀` any space-like surface of record: no Cauchy, no compactness |
| the push chosen before the other surfaces | ✓ `amplitude` is quantified over `S` inside `IsPushBox` |
| `S ∩ K ⊆ G` | the hypothesis on the further surface `S`; true for `S₀` |
| the Causality of record | ✓ not a hypothesis: the chart serves every one (`IsStaticChart.iso`) |

## SCOPE (disclosed)

* **(a) The amplitude depends on `S`**, and is not claimed uniform over a family of surfaces.
* **(b) Not claimed** if `S ∩ K ⊄ G`: outside `G` the push is cut off in `t` by a Lipschitz function
  and `h r (S)` need not be space-like.
* **(c) For `|r| > δ₀`** the box says only that `h r` is a homeomorphism, the identity off `K`, keeping
  the singular set; the formula and the time-like curves are for `|r| ≤ δ₀`.
* **(d) Not here**: the sides of `h r (S)`, the composition of boxes (`SlicePushOff.lean`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at
lean-gx's pin, through the strict imports (DEC-33). First compiled by the auditor of
T-bbs-s7-slice-push.
-/

noncomputable section

open Set Filter Topology Metric
open GX.AdSCover GX.SingularChartStructure TopologicalSpace

namespace GX.SlicePush

open GX.SlicePush

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. The amplitude -/

section Amplitude

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}

/-- **The clauses of record of a space-like surface at one point** `z`: a neighbourhood of `z` in
which no causal curve of record joins two points of `S`, one with the edge condition, and, if `z` is
regular, a neighbourhood on which the regular part of `S` agrees with a `C¹` space-like set. -/
def ClausesAt (A : SingularKStructure (-1) M) (S : Set M) (z : M) : Prop :=
  ((∃ U ∈ 𝓝 z, IsAchronalFor (A.IsCurve (KLe (-1))) U (U ∩ S)) ∧
    ∃ U ∈ 𝓝 z, IsEdgeCond (A.IsCurve (KLt (-1))) (A.IsCurve (KLe (-1))) S U z) ∧
  (z ∉ A.sing → ∃ Q : Set M, IsOpen Q ∧ z ∈ Q ∧ ∃ T : Set M, A.IsSpacelikeC1 T ∧
    (S ∩ A.singᶜ) ∩ Q ⊆ T ∧ T ∩ Q ⊆ S ∩ A.singᶜ)

/-- **A closed set with the clauses at each of its points is a space-like surface of record.** -/
theorem isSpacelikeSurface_of_clausesAt {S : Set M} (hc : IsClosed S)
    (h : ∀ z ∈ S, ClausesAt A S z) : A.IsSpacelikeSurface S := by
  have hac : A.IsLocallyAcausal S := fun z hz => (h z hz).1.1
  exact ⟨hc, ⟨hac.isLocallyAchronal, fun z hz => (h z hz).1.2⟩, hac,
    IsSpacelikeC1.of_local fun z hz => (h z hz.1).2 hz.2⟩

/-- **The pushed graph near a point**, for a push given by its formula on an open `G`: if `S` is
`{t = f}` on the ball of radius `2ρ`, then `h r (S)` is `{t = f + rβ}` on that of radius `ρ`, for
`|r| < ρ`. -/
theorem pushed_graph {β : X → ℝ} (h0 : ∀ y, 0 ≤ β y) (h1 : ∀ y, β y ≤ 1) {G : Set M}
    {h : ℝ → M ≃ₜ M} {δ₀ : ℝ}
    (hcore : ∀ r, |r| ≤ δ₀ → ∀ z ∈ G, h r z ∈ e.source ∧
      e (h r z) = ((e z).1 + r * β (e z).2, (e z).2))
    {S : Set M} {f : X → ℝ} {c : ℝ × X} {ρ : ℝ}
    (hb : ball c (2 * ρ) ⊆ e.target ∩ e.symm ⁻¹' G)
    (hS : ∀ p ∈ ball c (2 * ρ), e.symm p ∈ S ↔ p.1 = f p.2) {r : ℝ} (hr : |r| ≤ δ₀) (hr' : |r| < ρ) :
    ∀ p ∈ ball c ρ, e.symm p ∈ h r '' S ↔ p.1 = f p.2 + r * β p.2 := by
  intro p hp
  set q : ℝ × X := (p.1 - r * β p.2, p.2) with hq
  have hrb : |r * β p.2| < ρ := by
    rw [abs_mul, abs_of_nonneg (h0 _)]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) (h1 _)) hr'
  have hqb : q ∈ ball c (2 * ρ) := by
    have hqp : dist q p < ρ := by
      rw [Prod.dist_eq, dist_self, Real.dist_eq]
      refine max_lt ?_ ((abs_nonneg _).trans_lt hr')
      simpa [hq] using hrb
    have := dist_triangle q p c
    rw [mem_ball] at hp ⊢
    linarith
  obtain ⟨hqt, hqG⟩ := hb hqb
  obtain ⟨k1, k2⟩ := hcore r hr _ hqG
  rw [e.right_inv hqt] at k2
  have k3 : h r (e.symm q) = e.symm p := by
    rw [← e.left_inv k1, k2]; congr 1; exact Prod.ext (by simp [hq]) rfl
  rw [← k3, (h r).injective.mem_set_image, hS q hqb]
  simp only [hq]
  constructor <;> intro h <;> linarith

/-- **One amplitude for a push fixed in advance, for ANY space-like surface that avoids the part of
the support where the push is not `(t, y) ↦ (t + rβ(y), y)`**: near each point of the compact
`S ∩ K` the clauses hold for all small `r` (at a line point the push is a translation; at a regular
one the slope `< 1` is open in `(r, y)`); off `K` nothing moves. -/
theorem exists_amplitude [T2Space M] [Causal.GeodesicSpace X] (hA : A.IsParticleStructure)
    {a : X} {ν : X → ℝ} {w₀ : 𝔼} (hchart : IsStaticChart A e a ν w₀) {η : ℝ} (hη : 0 < η)
    {K G : Set M} (hK : IsCompact K) (hG : IsOpen G) (hGs : G ⊆ e.source) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    {h : ℝ → M ≃ₜ M} (hc : Continuous fun p : ℝ × M => h p.1 p.2) (hz0 : ∀ z, h 0 z = z)
    (hself : ∀ r, ∀ z ∉ K, h r z = z)
    (hcore : ∀ r, |r| ≤ δ₀ → ∀ z ∈ G, h r z ∈ e.source ∧
      e (h r z) = ((e z).1 + r * baseBump ν η (e z).2, (e z).2))
    {S : Set M} (hS : A.IsSpacelikeSurface S) (hSG : S ∩ K ⊆ G)
    (hsg : ∀ z ∈ S ∩ K, z ∈ A.sing → ∃ f ρ, IsGraphAt e S z f ρ) :
    ∃ r₀ > 0, r₀ ≤ δ₀ ∧ ∀ r, |r| ≤ r₀ → A.IsSpacelikeSurface (h r '' S) := by
  obtain ⟨hScl, hSedge, hSac, hSC1⟩ := hS
  have hCrec := A.adsParticleCausality_toPrecausality hA
  have hiso := hchart.iso _ hCrec
  have hβ0 : ∀ y, 0 ≤ baseBump ν η y := fun y => Real.smoothTransition.nonneg _
  have hβ1 : ∀ y, baseBump ν η y ≤ 1 := fun y => Real.smoothTransition.le_one _
  have key : ∀ z ∈ S ∩ K, ∀ᶠ q : ℝ × M in 𝓝 (0, z), q.2 ∈ S → ClausesAt A (h q.1 '' S) (h q.1 q.2) := by
    rintro z ⟨hzS, hzK⟩
    have hzG := hSG ⟨hzS, hzK⟩
    have hzs := hGs hzG
    have hGn : e.target ∩ e.symm ⁻¹' G ∈ 𝓝 (e z) := by
      refine inter_mem (e.open_target.mem_nhds (e.map_source hzs)) ?_
      have := e.continuousAt_symm (e.map_source hzs)
      rw [ContinuousAt, e.left_inv hzs] at this
      exact this (hG.mem_nhds hzG)
    have hcz : Tendsto (fun q : ℝ × M => h q.1 q.2) (𝓝 (0, z)) (𝓝 z) := by
      have := hc.tendsto (0, z); simpa only [hz0] using this
    have hce : Tendsto (fun q : ℝ × M => e (h q.1 q.2)) (𝓝 (0, z)) (𝓝 (e z)) :=
      (e.continuousAt hzs).tendsto.comp hcz
    have hr : ∀ ε > 0, ∀ᶠ q : ℝ × M in 𝓝 (0, z), |q.1| < ε := fun ε hε => by
      have : Tendsto (fun q : ℝ × M => |q.1|) (𝓝 (0, z)) (𝓝 0) := by
        have := (continuous_fst.abs : Continuous fun q : ℝ × M => |q.1|).tendsto (0, z)
        simpa using this
      exact this.eventually (gt_mem_nhds hε)
    have hsrc := hcz.eventually (e.open_source.mem_nhds hzs)
    by_cases hzsg : z ∈ A.sing
    · obtain ⟨f, ρ₁, hρ₁, hρt, hgr, hstr⟩ := hsg z ⟨hzS, hzK⟩ hzsg
      have hza := hchart.snd_eq z hzs hzsg
      have hνo : IsOpen {p : ℝ × X | ν p.2 ^ 2 < η ^ 2} :=
        isOpen_lt ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const
      have hνz : e z ∈ {p : ℝ × X | ν p.2 ^ 2 < η ^ 2} := by
        show ν (e z).2 ^ 2 < η ^ 2
        rw [hza, hchart.rad_centre]; nlinarith [sq_pos_of_pos hη]
      obtain ⟨ρ₂, hρ₂, hb⟩ := Metric.mem_nhds_iff.1
        (inter_mem hGn (inter_mem (ball_mem_nhds (e z) hρ₁) (hνo.mem_nhds hνz)))
      set ρ := ρ₂ / 2 with hρ
      have hρ0 : 0 < ρ := by positivity
      have e2 : 2 * ρ = ρ₂ := by rw [hρ]; ring
      have hsubW : ball (e z) ρ ⊆ ball (e z) ρ₂ := ball_subset_ball (by linarith)
      have hcz2 : Tendsto (fun q : ℝ × M => e q.2) (𝓝 (0, z)) (𝓝 (e z)) :=
        (e.continuousAt hzs).tendsto.comp continuousAt_snd
      have hGq : ∀ᶠ q : ℝ × M in 𝓝 (0, z), q.2 ∈ G := continuousAt_snd.eventually (hG.mem_nhds hzG)
      filter_upwards [hsrc, hce (ball_mem_nhds _ hρ0), hr _ hδ₀, hr _ hρ0,
        hcz2 (ball_mem_nhds _ hρ₂), hGq] with q q1 q2 q3 q4 q5 q6 hqS
      have hgrr := pushed_graph hβ0 hβ1 hcore (S := S) (f := f) (c := e z) (ρ := ρ)
        (by rw [e2]; exact fun p hp => (hb hp).1)
        (by rw [e2]; exact fun p hp => hgr p (hb hp).2.1) q3.le q4
      have hcol : ∀ p ∈ ball (e z) ρ, p.2 ∈ ball (e z).2 ρ₁ := fun p hp =>
        (le_max_right (dist p.1 (e z).1) _).trans_lt (hb (hsubW hp)).2.1
      have hwt : ball (e z) ρ ⊆ e.target := fun p hp => (hb (hsubW hp)).1.1
      by_cases hw : h q.1 q.2 ∈ A.sing
      · refine ⟨?_, fun hn => absurd hw hn⟩
        obtain ⟨ρ', hρ', hb'⟩ := Metric.isOpen_iff.1 isOpen_ball _ q2
        have hc2 : ∀ y ∈ ball (e (h q.1 q.2)).2 ρ', y ∈ ball (e z).2 ρ₁ := fun y hy => by
          refine hcol ((e (h q.1 q.2)).1, y) (hb' ?_)
          rw [mem_ball, Prod.dist_eq, dist_self]
          exact max_lt hρ' (mem_ball.1 hy)
        refine acausal_edge_of_graph hCrec hiso q1 ⟨_, hqS, rfl⟩ (f := fun y => f y + q.1) hρ'
          (fun p hp => ?_) fun y hy y' hy' hne => ?_
        · rw [hgrr p (hb' hp), baseBump_eq_one hη (hb (hsubW (hb' hp))).2.2.le, mul_one]
        · rw [add_sub_add_right_eq_sub]
          exact hstr y (hc2 y hy) y' (hc2 y' hy') hne
      · obtain ⟨-, k2⟩ := hcore q.1 q3.le _ q6
        have hy2 : (e (h q.1 q.2)).2 = (e q.2).2 := by rw [k2]
        have hqW := hb q5
        have hfy : (f (e (h q.1 q.2)).2, (e (h q.1 q.2)).2) = e q.2 := by
          rw [hy2]
          refine Prod.ext ?_ rfl
          exact ((hgr _ hqW.2.1).1 (by rw [e.left_inv (hGs q6)]; exact hqS)).symm
        have hfc : ContinuousAt f (e (h q.1 q.2)).2 := by
          have hl : LipschitzOnWith 1 f (ball (e z).2 ρ₁) :=
            LipschitzOnWith.mk_one fun y hy y' hy' => by
              by_cases h : y = y'
              · subst h; simp
              · rw [Real.dist_eq]; exact (hstr y hy y' hy' h).le
          exact hl.continuousOn.continuousAt (isOpen_ball.mem_nhds (hcol _ q2))
        have hsl := (hasSlopeLT_push hSC1 isOpen_ball hρt hgr (by rw [hfy]; exact hqW.2.1) hfc
          (hchart.sector _ q1 hw) hη).1 (hb (hsubW q2)).2.2 q.1
        obtain ⟨⟨g, ρ', hρ', -, hg1, hg2⟩, Q, hQ, hzQ, hQs, hQC⟩ :=
          hsl.isGraphAt q1 isOpen_ball hwt q2 hgrr
        exact ⟨acausal_edge_of_graph hCrec hiso q1 ⟨_, hqS, rfl⟩ hρ' hg1 hg2, fun _ =>
          ⟨Q, hQ, hzQ, _, hQC, fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hQs hw.2⟩⟩⟩
    · obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector z hzs hzsg
      obtain ⟨u, N, P, hN, hu, hP, hzP, hPt, hPS⟩ := exists_sector_graph hsec hSC1 hzs hU hzS
      set f : X → ℝ := fun y => u (i y).coord with hf
      have hgr : ∀ p ∈ P, e.symm p ∈ S ↔ p.1 = f p.2 := fun p hp => (hPS p hp).2.2
      have hfz : (f (e z).2, (e z).2) = e z :=
        Prod.ext ((hgr _ hzP).1 (by rw [e.left_inv hzs]; exact hzS)).symm rfl
      have hfc : ContinuousAt f (e z).2 :=
        ContinuousAt.comp (f := fun q => (i q).coord) (hu _ (hPS _ hzP).2.1).1.continuousAt
          (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hU))
      have hsl := (hasSlopeLT_push hSC1 hP hPt hgr (by rw [hfz]; exact hzP) hfc
        ⟨Γ, U, i, hsec, hU⟩ hη).2
      have hsl' : ∀ᶠ q : ℝ × M in 𝓝 (0, z), HasSlopeLT A e ν w₀
          (fun x => f x + q.1 * baseBump ν η x) (e (h q.1 q.2)).2 := by
        have : Tendsto (fun q : ℝ × M => (q.1, (e (h q.1 q.2)).2)) (𝓝 (0, z)) (𝓝 (0, (e z).2)) := by
          rw [nhds_prod_eq (x := (0 : ℝ)) (y := (e z).2)]
          exact Tendsto.prodMk continuousAt_fst ((continuous_snd.tendsto _).comp hce)
        exact this.eventually hsl
      obtain ⟨ρ₂, hρ₂, hb⟩ := Metric.mem_nhds_iff.1 (inter_mem hGn (hP.mem_nhds hzP))
      set ρ := ρ₂ / 2 with hρ
      have hρ0 : 0 < ρ := by positivity
      have e2 : 2 * ρ = ρ₂ := by rw [hρ]; ring
      have hsubW : ball (e z) ρ ⊆ ball (e z) ρ₂ := ball_subset_ball (by linarith)
      filter_upwards [hsrc, hce (ball_mem_nhds _ hρ0), hr _ hδ₀, hr _ hρ0, hsl'] with
        q q1 q2 q3 q4 q5 hqS
      have hgrr := pushed_graph hβ0 hβ1 hcore (S := S) (f := f) (c := e z) (ρ := ρ)
        (by rw [e2]; exact fun p hp => (hb hp).1)
        (by rw [e2]; exact fun p hp => hgr p (hb hp).2) q3.le q4
      obtain ⟨⟨g, ρ', hρ', -, hg1, hg2⟩, Q, hQ, hzQ, hQs, hQC⟩ :=
        q5.isGraphAt q1 isOpen_ball (fun p hp => (hb (hsubW hp)).1.1) q2 hgrr
      exact ⟨acausal_edge_of_graph hCrec hiso q1 ⟨_, hqS, rfl⟩ hρ' hg1 hg2, fun _ =>
        ⟨Q, hQ, hzQ, _, hQC, fun w hw => ⟨hw.1.1, hw.2⟩, fun w hw => ⟨hw.1.1, hQs hw.2⟩⟩⟩
  have hunif : ∀ᶠ r : ℝ in 𝓝 0, ∀ z ∈ S ∩ K, z ∈ S → ClausesAt A (h r '' S) (h r z) :=
    (hK.inter_left hScl).eventually_forall_of_forall_eventually key
  obtain ⟨r₁, hr₁, hr₁b⟩ := Metric.eventually_nhds_iff.1 hunif
  refine ⟨min δ₀ (r₁ / 2), lt_min hδ₀ (by linarith), min_le_left _ _, fun r hr => ?_⟩
  have hgood := hr₁b (y := r) (by
    rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hr.trans (min_le_right _ _)) (by linarith))
  have hKo : IsOpen Kᶜ := hK.isClosed.isOpen_compl
  have hoff : ∀ z ∉ K, z ∈ h r '' S ↔ z ∈ S := by
    intro z hz
    constructor
    · rintro ⟨s, hs, hsz⟩
      have : h r s = h r z := by rw [hsz, hself r z hz]
      rwa [← (h r).injective this]
    · exact fun hs => ⟨z, hs, hself r z hz⟩
  refine isSpacelikeSurface_of_clausesAt ((h r).isClosed_image.2 hScl) ?_
  rintro _ ⟨z, hzS, rfl⟩
  by_cases hzK : z ∈ K
  · exact hgood z ⟨hzS, hzK⟩ hzS
  · rw [hself r z hzK]
    have hKn : Kᶜ ∈ 𝓝 z := hKo.mem_nhds hzK
    obtain ⟨U, hU, hUa⟩ := hSac z hzS
    obtain ⟨U', hU', hUe⟩ := hSedge.2 z hzS
    refine ⟨⟨⟨U ∩ Kᶜ, inter_mem hU hKn, ?_⟩, ⟨U' ∩ Kᶜ, inter_mem hU' hKn, ?_⟩⟩, fun _ =>
      ⟨Kᶜ, hKo, hzK, _, hSC1, fun w hw => ⟨(hoff w hw.2).1 hw.1.1, hw.1.2⟩,
        fun w hw => ⟨(hoff w hw.2).2 hw.1.1, hw.1.2⟩⟩⟩
    · exact (hUa.mono_open inter_subset_left).mono_set fun w hw =>
        ⟨hw.1.1, (hoff w hw.1.2).1 hw.2⟩
    · intro γ hγ hγU h0 h1
      obtain ⟨s, hs, hsS⟩ := (hUe.mono inter_subset_left) γ hγ hγU h0 h1
      exact ⟨s, hs, (hoff _ (hγU s hs).2).2 hsS⟩

end Amplitude

/-! ## 2. Every space-like surface is a graph in a static chart -/

section Box

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **At a line point a space-like surface of record is a strict graph over a ball about the
apex**, in a chart where the point is `(b, apex)`, `b` any real (`exists_isGraphAt_singular` is the
case `b = 0`, with the same proof): the graph lemma `StaticGraph.exists_lipschitz_graph` for the regular part of `S` in a small
static diamond. (L) is strict by the local acausality of `S`; the projection is open by the sector
graphs; the line point is not isolated in `S` by the edge condition on a vertical segment beside the
line. -/
theorem exists_isGraphAt_singular_gen {α : ℝ} [Fact (0 < α)]
    {e : OpenPartialHomeomorph M (ℝ × SphHemiCone α)} {ν : SphHemiCone α → ℝ} {w₀ : 𝔼} {S : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) (hxe : x ∈ e.source)
    {b : ℝ} (hex : e x = (b, SphHemiCone.apex))
    (hchart : IsStaticChart A e SphHemiCone.apex ν w₀)
    (hsing : ∀ y ∈ e.source, (e y).2 = SphHemiCone.apex ↔ y ∈ A.sing)
    (hconv : ∀ V : TopologicalSpace.Opens M, (V : Set M) ⊆ e.source →
        ∀ (c t₀ t₁ : ℝ) (g : ℝ → SphHemiCone α), c ≤ 1 → t₀ < t₁ →
        Causal.StaticCurve c (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) g t₀ t₁ →
          A.IsCurve (KLe (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u))) ∧
            (c < 1 → A.IsCurve (KLt (-1))
              (fun u => e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)))) ∧
            ∀ u ∈ Icc (0 : ℝ) 1, e.symm (t₀ + (t₁ - t₀) * u, g (t₀ + (t₁ - t₀) * u)) ∈ V) :
    ∃ f ρ, IsGraphAt e S x f ρ := by
  obtain ⟨hScl, hSedge, hSac, hSC1⟩ := hS
  set a : SphHemiCone α := SphHemiCone.apex with ha
  obtain ⟨Ua, hUa, hach⟩ := hSac x hxS
  obtain ⟨Ue, hUe, hedge⟩ := hSedge.2 x hxS
  -- preimages of open sets of the target
  have hpre : ∀ B : Set (ℝ × SphHemiCone α), ∀ hB : IsOpen B, B ⊆ e.target →
      ∃ V : Opens M, (V : Set M) = e.source ∩ e ⁻¹' B ∧
        (Causal.chartImage e V : Set (ℝ × SphHemiCone α)) = B := by
    intro B hB hBt
    refine ⟨⟨_, e.isOpen_inter_preimage hB⟩, rfl, ?_⟩
    rw [Causal.coe_chartImage]
    ext p
    constructor
    · rintro ⟨y, ⟨-, -, hy⟩, rfl⟩; exact hy
    · intro hp
      exact ⟨e.symm p, ⟨e.map_target (hBt hp), e.map_target (hBt hp), by
        show e (e.symm p) ∈ B; rw [e.right_inv (hBt hp)]; exact hp⟩, e.right_inv (hBt hp)⟩
  have hnear : ∀ n ∈ 𝓝 x, ∃ δ > 0, ball (b, a) δ ⊆ e.target ∧
      ∀ p ∈ ball (b, a) δ, e.symm p ∈ n := by
    intro n hn
    have h1 : e.target ∩ e.symm ⁻¹' n ∈ 𝓝 (b, a) := by
      rw [← hex]
      refine inter_mem (e.open_target.mem_nhds (e.map_source hxe)) ?_
      have := e.continuousAt_symm (e.map_source hxe)
      rw [ContinuousAt, e.left_inv hxe] at this
      exact this hn
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h1
    exact ⟨δ, hδ, fun p hp => (hb hp).1, fun p hp => (hb hp).2⟩
  obtain ⟨δ, hδ, hδt, hδU⟩ := hnear Ua hUa
  set D := StaticGraph.staticDiamond a b δ with hD
  have hDb : (D : Set (ℝ × SphHemiCone α)) ⊆ ball (b, a) δ := by
    intro p hp
    rw [SetLike.mem_coe, StaticGraph.mem_staticDiamond] at hp
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, dist_comm]
    exact max_lt (by linarith [dist_nonneg (x := a) (y := p.2)]) (by linarith [abs_nonneg (p.1 - b)])
  have hDt := hDb.trans hδt
  -- (L), strict
  have hL1 : ∀ p ∈ D, ∀ q ∈ D, e.symm p ∈ S → e.symm q ∈ S → p ≠ q →
      ¬ dist p.2 q.2 ≤ q.1 - p.1 := by
    intro p hp q hq hpS hqS hne hd
    have hle : (Causal.staticCausality (SphHemiCone α)).le D p q :=
      Causal.Causality.le_of_causallyConvexIn Causal.staticCausality.causallyArcConnected
        (StaticDomainCausal.staticDomain_causallyConvexIn (StaticGraph.lipschitzWith_diamondBound a _)
          (StaticGraph.lipschitzWith_diamondBound a _)) subset_rfl hp hq
        (Causal.staticCausality.le_top_iff.2 hd)
    obtain ⟨hpq, g, hg0, hg1, hg⟩ := hle
    have hlt : p.1 < q.1 := by
      refine hpq.lt_of_ne fun h => hne (Prod.ext h ?_)
      rw [h, sub_self] at hd
      exact dist_le_zero.1 hd
    obtain ⟨V, hV, hVi⟩ := hpre D D.isOpen hDt
    obtain ⟨hc, -, hm⟩ := hconv V (by rw [hV]; exact inter_subset_left) 1 p.1 q.1 g le_rfl hlt
      (by rw [hVi]; exact hg)
    have e0 : e.symm (p.1 + (q.1 - p.1) * 0, g (p.1 + (q.1 - p.1) * 0)) = e.symm p := by
      rw [mul_zero, add_zero, hg0]
    have e1 : e.symm (p.1 + (q.1 - p.1) * 1, g (p.1 + (q.1 - p.1) * 1)) = e.symm q := by
      rw [mul_one, add_sub_cancel, hg1]
    refine hach _ hc (fun s hs => ?_) ?_ ?_ ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    · have := hm s hs
      rw [← SetLike.mem_coe, hV] at this
      have h2 := hδU _ (hDb this.2)
      rwa [e.left_inv this.1] at h2
    · simp only [e0]; exact ⟨hδU _ (hDb hp), hpS⟩
    · simp only [e1]; exact ⟨hδU _ (hDb hq), hqS⟩
    · simp only [e0, e1]
      exact fun h => hne (e.symm.injOn (hDt hp) (hDt hq) h.symm)
  have hL : ∀ p ∈ D, ∀ q ∈ D, e.symm p ∈ S → e.symm q ∈ S → p ≠ q →
      |p.1 - q.1| < dist p.2 q.2 := by
    intro p hp q hq hpS hqS hne
    have h1 := not_le.1 (hL1 p hp q hq hpS hqS hne)
    have h2 := not_le.1 (hL1 q hq p hp hqS hpS hne.symm)
    rw [dist_comm] at h2
    exact abs_sub_lt_iff.2 ⟨h2, h1⟩
  -- the graph lemma
  set S' : Set (ℝ × SphHemiCone α) := {p | p ∈ D ∧ e.symm p ∈ S ∧ p.2 ≠ a} with hS'
  have hS'cl : ∀ p ∈ D, p ∈ closure S' → e.symm p ∈ S := by
    intro p hp hpc
    have h1 := mem_closure_image (e.continuousAt_symm (hDt hp)) hpc
    have h2 : e.symm '' S' ⊆ S := by rintro _ ⟨q, hq, rfl⟩; exact hq.2.1
    exact hScl.closure_subset_iff.2 h2 h1
  have hSD : S' ⊆ (D : Set (ℝ × SphHemiCone α)) \ {p | p.2 = a} := fun p hp => ⟨hp.1, hp.2.2⟩
  have hSc : closure S' ∩ ((D : Set (ℝ × SphHemiCone α)) \ {p | p.2 = a}) ⊆ S' :=
    fun p ⟨hpc, hpD, hpa⟩ => ⟨hpD, hS'cl p hpD hpc, hpa⟩
  have hLS : ∀ p ∈ S', ∀ q ∈ S', |p.1 - q.1| ≤ dist p.2 q.2 := by
    intro p hp q hq
    by_cases h : p = q
    · subst h; simp
    · exact (hL p hp.1 q hq.1 hp.2.1 hq.2.1 h).le
  have hO : IsOpen (Prod.snd '' S') := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨p, ⟨hpD, hpS, hpa⟩, rfl⟩
    have hpT := hDt hpD
    have hy : e.symm p ∈ e.source := e.map_target hpT
    have hyr : e.symm p ∉ A.sing := fun h => hpa (by
      have := (hsing _ hy).2 h; rwa [e.right_inv hpT] at this)
    obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector _ hy hyr
    obtain ⟨u, N, P, hN, hu, hP, hpP, hPt, hgr⟩ := exists_sector_graph hsec hSC1 hy hU hpS
    rw [e.right_inv hpT] at hU hpP
    obtain ⟨-, hpN, hiff⟩ := hgr p hpP
    have hpu := hiff.1 hpS
    have hc : ContinuousAt (fun q => ((u (i q).coord, q) : ℝ × SphHemiCone α)) p.2 :=
      (ContinuousAt.comp (f := fun q => (i q).coord) (hu _ hpN).1.continuousAt
        (hsec.continuousOn.continuousAt (hsec.isOpen.mem_nhds hU))).prodMk continuousAt_id
    have hmem : P ∩ (D ∩ {q | q.2 ≠ a}) ∈ 𝓝 ((u (i p.2).coord, p.2) : ℝ × SphHemiCone α) := by
      rw [← hpu]
      exact inter_mem (hP.mem_nhds hpP) (inter_mem (D.isOpen.mem_nhds hpD)
        ((isOpen_ne_fun continuous_snd continuous_const).mem_nhds hpa))
    filter_upwards [hc hmem] with q hq
    exact ⟨_, ⟨hq.2.1, (hgr _ hq.1).2.2.2 rfl, hq.2.2⟩, rfl⟩
  have h0D : (b, a) ∈ D := by
    rw [StaticGraph.mem_staticDiamond]; simpa using hδ
  have hcl : (b, a) ∈ closure S' := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hδ₁t, hδ₁U⟩ := hnear Ue hUe
    obtain ⟨δ₂, hδ₂, hδ₂D⟩ := Metric.isOpen_iff.1 D.isOpen _ h0D
    set η := min (min ε δ₁) δ₂ with hη
    have hη0 : 0 < η := lt_min (lt_min hε hδ₁) hδ₂
    have hηε : η ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
    have hη1 : η ≤ δ₁ := (min_le_left _ _).trans (min_le_right _ _)
    have hη2 : η ≤ δ₂ := min_le_right _ _
    set σ := min (η / 4) (Real.pi / 4) with hσ
    have hσ0 : 0 < σ := lt_min (by linarith) (by positivity)
    have hσ1 : σ < Real.pi / 2 := (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])
    have hσ2 : σ ≤ η / 4 := min_le_left _ _
    set y : SphHemiCone α := SphHemiCone.mk ⟨σ, 0, hσ0.le, hσ1⟩ with hy
    have hya : dist a y = σ := SphHemiCone.rad_mk _
    have hyne : y ≠ a := fun h => by rw [h, dist_self] at hya; linarith
    set B := ball (b, a) η with hB
    obtain ⟨V, hV, hVi⟩ := hpre B isOpen_ball ((ball_subset_ball hη1).trans hδ₁t)
    have hVs : (V : Set M) ⊆ e.source := by rw [hV]; exact inter_subset_left
    have hVU : ∀ z ∈ V, z ∈ Ue := fun z hz => by
      rw [← SetLike.mem_coe, hV] at hz
      have := hδ₁U _ (ball_subset_ball hη1 hz.2)
      rwa [e.left_inv hz.1] at this
    have hBm : ∀ (t : ℝ) (w : SphHemiCone α), |t - b| < η → dist w a < η → (t, w) ∈ B := by
      intro t w ht hw
      rw [hB, mem_ball, Prod.dist_eq, Real.dist_eq]; exact max_lt ht hw
    have hcurve : ∀ p q, Causal.staticLt B p q → ∃ β : ℝ → M, A.IsCurve (KLt (-1)) β ∧
        (∀ s ∈ Icc (0 : ℝ) 1, β s ∈ Ue) ∧ β 0 = e.symm p ∧ β 1 = e.symm q := by
      rintro p q ⟨hpq, c, hc, g, hg0, hg1, hg⟩
      obtain ⟨-, hlt', hmem⟩ := hconv V hVs c p.1 q.1 g hc.le hpq (by rw [hVi]; exact hg)
      refine ⟨_, hlt' hc, fun s hs => hVU _ (hmem s hs), ?_, ?_⟩
      · simp only [mul_zero, add_zero, hg0]
      · simp only [mul_one, add_sub_cancel, hg1]
    have h₀ : Causal.staticLt B (b - η / 3, y) (b, a) := by
      refine Causal.staticLt_of_ball (ρ := η / 2) (fun w hw => ?_) ?_ (by simp; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        have h1 := abs_lt.1 (max_lt_iff.1 hw).1
        have h2 := (max_lt_iff.1 hw).2
        simp only at h1 h2
        refine hBm w.1 w.2 (abs_lt.2 ⟨by linarith, by linarith⟩) ?_
        have := dist_triangle w.2 y a
        rw [dist_comm y a] at this
        linarith
      · simp only; rw [dist_comm]; linarith
    have h₁ : Causal.staticLt B (b, a) (b + η / 3, y) := by
      refine Causal.staticLt_of_ball (ρ := η / 2) (fun w hw => ?_) ?_ (by simp; linarith)
      · rw [Prod.dist_eq, Real.dist_eq] at hw
        have h1 := abs_lt.1 (max_lt_iff.1 hw).1
        have h2 := (max_lt_iff.1 hw).2
        simp only at h1 h2
        exact hBm w.1 w.2 (abs_lt.2 ⟨by linarith, by linarith⟩) (by linarith)
      · simp only; linarith
    obtain ⟨β₀, hβ₀, hβ₀U, e0, e1⟩ := hcurve _ _ h₀
    obtain ⟨β₁, hβ₁, hβ₁U, f0, f1⟩ := hcurve _ _ h₁
    have hseg : Causal.StaticCurve 0 B (fun _ => y) (b - η / 3) (b + η / 3) :=
      ⟨fun _ _ _ _ => by simp, fun τ hτ => hBm τ y (abs_lt.2 ⟨by linarith [hτ.1],
        by linarith [hτ.2]⟩) (by rw [dist_comm]; linarith)⟩
    obtain ⟨hγle, -, hγV⟩ := hconv V hVs 0 (b - η / 3) (b + η / 3) (fun _ => y) zero_le_one (by linarith)
      (by rw [hVi]; exact hseg)
    have hxs : e.symm (b, a) = x := by rw [← hex, e.left_inv hxe]
    obtain ⟨s, hs, hsS⟩ := hedge _ hγle (fun s hs => hVU _ (hγV s hs))
      ⟨β₀, hβ₀, hβ₀U, by rw [e0]; simp, by rw [e1, hxs]⟩
      ⟨β₁, hβ₁, hβ₁U, by rw [f0, hxs], by rw [f1]; simp⟩
    set τ := b - η / 3 + (b + η / 3 - (b - η / 3)) * s with hτ
    have hτ' : |τ - b| < η := abs_lt.2 ⟨by rw [hτ]; nlinarith [hs.1], by rw [hτ]; nlinarith [hs.2]⟩
    have hB' := hBm τ y hτ' (by rw [dist_comm]; linarith)
    refine ⟨(τ, y), ⟨hδ₂D (ball_subset_ball hη2 hB'), hsS, hyne⟩, ?_⟩
    rw [dist_comm]
    exact lt_of_lt_of_le hB' hηε
  obtain ⟨f, hf, hfa, -, h2, -⟩ := StaticGraph.exists_lipschitz_graph hSD hSc hLS hO hcl
    (SphHemiCone.isPreconnected_ball_diff_apex _)
  have hball : ∀ (t : ℝ) (w : SphHemiCone α), |t - b| < δ / 2 → dist w a < δ / 2 →
      (t, w) ∈ StaticGraph.diamondOverHalfBall a b δ := by
    intro t w ht hw
    refine ⟨?_, hw⟩
    rw [StaticGraph.mem_staticDiamond, dist_comm]
    simp only; linarith
  have hiff : ∀ p ∈ StaticGraph.diamondOverHalfBall a b δ, e.symm p ∈ S ↔ p.1 = f p.2 := by
    intro p hp
    rw [← h2 p hp]
    refine ⟨fun hpS => ?_, hS'cl p hp.1⟩
    by_cases hpa : p.2 = a
    · have : p = (b, a) := by
        by_contra hne
        have h3 := hL p hp.1 _ h0D hpS (by rw [← hex, e.left_inv hxe]; exact hxS) hne
        rw [hpa, dist_self] at h3
        exact absurd h3 (not_lt.2 (abs_nonneg _))
      rw [this]; exact hcl
    · exact subset_closure ⟨hp.1, hpS, hpa⟩
  have hfb : ∀ w, dist w a < δ / 2 → (f w, w) ∈ StaticGraph.diamondOverHalfBall a b δ := by
    intro w hw
    refine hball _ _ (lt_of_le_of_lt ?_ hw) hw
    have := hf.dist_le_mul w a
    rwa [NNReal.coe_one, one_mul, Real.dist_eq, hfa] at this
  refine ⟨f, δ / 2, half_pos hδ, ?_, fun p hp => ?_, fun y hy y' hy' hne => ?_⟩
  · rw [hex]; exact (ball_subset_ball (by linarith)).trans hδt
  · rw [hex, mem_ball, Prod.dist_eq, Real.dist_eq] at hp
    exact hiff p (hball p.1 p.2 (max_lt_iff.1 hp).1 (max_lt_iff.1 hp).2)
  · rw [hex] at hy hy'
    have h3 := hfb y hy
    have h4 := hfb y' hy'
    exact hL _ h3.1 _ h4.1 ((hiff _ h3).2 rfl) ((hiff _ h4).2 rfl) fun h => hne (congrArg Prod.snd h)

/-- **At a regular point a space-like surface of record is a strict graph in every static chart**
whose source contains the point. -/
theorem exists_isGraphAt_regular {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {a : X} {ν : X → ℝ} {w₀ : 𝔼}
    (hchart : IsStaticChart A e a ν w₀) {S : Set M} (hS : A.IsSpacelikeSurface S) {z : M}
    (hzS : z ∈ S) (hze : z ∈ e.source) (hz : z ∉ A.sing) : ∃ f ρ, IsGraphAt e S z f ρ := by
  obtain ⟨Γ, U, i, hsec, hU⟩ := hchart.sector z hze hz
  obtain ⟨u, N, P, -, hu, hP, hzP, hPt, hPS⟩ := exists_sector_graph hsec hS.2.2.2 hze hU hzS
  obtain ⟨h1, h2⟩ := hu _ (hPS _ hzP).2.1
  obtain ⟨ρ, hgr⟩ := isGraphAt_of_sector hsec h1 h2 hP hzP hPt hU fun p hp => (hPS p hp).2.2
  exact ⟨_, ρ, hgr⟩

/-! ## 3. Push boxes -/

/-- **A push box in `O`**, fixed once for all: a static chart `e` about the vertical line over `a`
(`isStaticChart`), in which every space-like surface of record is a strict graph at each of its
points (`graph`); a compact support `K ⊆ O`, an open core `G ⊆ e.source`, an open nucleus
`V ⊆ G ∩ K`; homeomorphisms `h r` of `M`, `r ∈ ℝ`, jointly continuous, `h 0 = id`, the identity off
`K`, keeping the singular set; `r ↦ h r z` is constant or a future time-like curve of record on
`[−δ₀, δ₀]`; for `|r| ≤ δ₀`, `h r` is `(t, y) ↦ (t + r β(y), y)` on `G` (`core`), `0 ≤ β ≤ 1`
continuous, `β = 1` over `V`; and every space-like surface of record `S` with `S ∩ K ⊆ G` has an
amplitude `r₀ > 0` with `h r (S)` a space-like surface of record for `|r| ≤ r₀` (`amplitude`); `β` is
the bump `baseBump ν η` for some `η > 0`, which is `C^∞` in each sector (`bump_eq`). -/
structure IsPushBox (A : SingularKStructure (-1) M) (O : Set M) {X : Type} [MetricSpace X]
    [Causal.GeodesicSpace X] (e : OpenPartialHomeomorph M (ℝ × X)) (a : X) (ν : X → ℝ) (w₀ : 𝔼)
    (β : X → ℝ) (K G V : Set M) (δ₀ : ℝ) (h : ℝ → M ≃ₜ M) : Prop where
  isStaticChart : IsStaticChart A e a ν w₀
  graph : ∀ S, A.IsSpacelikeSurface S → ∀ z ∈ S, z ∈ e.source → ∃ f ρ, IsGraphAt e S z f ρ
  isCompact : IsCompact K
  subset : K ⊆ O
  pos : 0 < δ₀
  isOpen_core : IsOpen G
  core_subset : G ⊆ e.source
  isOpen_nhd : IsOpen V
  nhd_subset : V ⊆ G ∩ K
  zero : ∀ z, h 0 z = z
  continuous : Continuous fun p : ℝ × M => h p.1 p.2
  eq_self : ∀ r, ∀ z ∉ K, h r z = z
  mem_sing_iff : ∀ r z, h r z ∈ A.sing ↔ z ∈ A.sing
  timelike : ∀ z, (∀ r, h r z = z) ∨ ∀ r₁ r₂, -δ₀ ≤ r₁ → r₁ < r₂ → r₂ ≤ δ₀ →
    A.IsCurve (KLt (-1)) fun s => h (r₁ + (r₂ - r₁) * s) z
  core : ∀ r, |r| ≤ δ₀ → ∀ z ∈ G, h r z ∈ e.source ∧
    e (h r z) = ((e z).1 + r * β (e z).2, (e z).2)
  continuous_bump : Continuous β
  bump_nonneg : ∀ y, 0 ≤ β y
  bump_le_one : ∀ y, β y ≤ 1
  bump_eq_one : ∀ z ∈ V, β (e z).2 = 1
  amplitude : ∀ S, A.IsSpacelikeSurface S → S ∩ K ⊆ G →
    ∃ r₀ > 0, r₀ ≤ δ₀ ∧ ∀ r, |r| ≤ r₀ → A.IsSpacelikeSurface (h r '' S)
  bump_eq : ∃ η > 0, β = baseBump ν η

/-- **The push box in a given static chart** at a point `x` of a space-like surface of record `S`,
provided every space-like surface of record is a strict graph in the chart at its singular points
(at the regular ones it always is, `exists_isGraphAt_regular`). -/
theorem exists_isPushBox_of_graph [T2Space M] (hA : A.IsParticleStructure) {S O : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hO : O ∈ 𝓝 x) {X : Type} [MetricSpace X]
    [Causal.GeodesicSpace X] [LocallyCompactSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
    {ν : X → ℝ} {w₀ : 𝔼} (hxe : x ∈ e.source) (hxS : x ∈ S)
    (hchart : IsStaticChart A e (e x).2 ν w₀)
    (hsg : ∀ S', A.IsSpacelikeSurface S' → ∀ z ∈ S', z ∈ e.source → z ∈ A.sing →
      ∃ f ρ, IsGraphAt e S' z f ρ) :
    ∃ β K G V δ₀ h, IsPushBox A O e (e x).2 ν w₀ β K G V δ₀ h ∧ x ∈ V ∧ S ∩ K ⊆ G := by
  have hall : ∀ S', A.IsSpacelikeSurface S' → ∀ z ∈ S', z ∈ e.source →
      ∃ f ρ, IsGraphAt e S' z f ρ := fun S' hS' z hz hze => by
    by_cases hzs : z ∈ A.sing
    · exact hsg S' hS' z hz hze hzs
    · exact exists_isGraphAt_regular hchart hS' hz hze hzs
  obtain ⟨f, ρ, hgr⟩ := hall S hS x hxS hxe
  obtain ⟨hρ, hρt, hgraph, hstrict⟩ := hgr
  set a := (e x).2 with ha
  set t₀ := (e x).1 with ht₀
  have hfa : t₀ = f a := (hgraph _ (mem_ball_self hρ)).1 (by rw [e.left_inv hxe]; exact hxS)
  -- the sizes
  have hOe : e.symm ⁻¹' O ∈ 𝓝 (e x) := by
    have := e.continuousAt_symm (e.map_source hxe)
    rw [ContinuousAt, e.left_inv hxe] at this
    exact this hO
  obtain ⟨ρO, hρO, hOb⟩ := Metric.mem_nhds_iff.1 hOe
  obtain ⟨rc, hrc, hcpt⟩ := Metric.exists_isCompact_closedBall a
  set ρ₂ := min (min ρ ρO) rc with hρ₂
  have hρ₂0 : 0 < ρ₂ := lt_min (lt_min hρ hρO) hrc
  have hρ₂a : ρ₂ ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ₂b : ρ₂ ≤ ρO := (min_le_left _ _).trans (min_le_right _ _)
  have hρ₂c : ρ₂ ≤ rc := min_le_right _ _
  set c := ρ₂ / 3 with hc
  have hc0 : 0 < c := by positivity
  obtain ⟨η₀, hη₀, hsmall⟩ := hchart.small c hc0
  set η := η₀ / 2 with hη
  have hη0 : 0 < η := by positivity
  have hν2 : ∀ y, ν y < 2 * η → dist y a < c := fun y hy => hsmall y (by rw [hη] at hy; linarith)
  have hsq : ∀ y, ν y ^ 2 ≤ 2 * η ^ 2 → ν y < 2 * η := fun y hy => by
    have := hchart.rad_nonneg y
    nlinarith
  have hfc : ∀ y, ν y < 2 * η → |f y - t₀| ≤ c := by
    intro y hy
    have hd := hν2 y hy
    by_cases h : y = a
    · rw [h, hfa, sub_self, abs_zero]; exact hc0.le
    · rw [hfa]
      exact ((hstrict y (mem_ball.2 (by linarith)) a (mem_ball_self hρ) h).trans hd).le
  -- the window, the compact set, the bump
  set W : Set (ℝ × X) := {p | |p.1 - t₀| < 3 * c ∧ ν p.2 < 2 * η} with hW
  have hWo : IsOpen W := (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
    (isOpen_lt (hchart.continuous_rad.comp continuous_snd) continuous_const)
  have hWb : W ⊆ ball (e x) ρ₂ := by
    rintro p ⟨h1, h2⟩
    rw [mem_ball, Prod.dist_eq, Real.dist_eq]
    exact max_lt (by rw [hc] at h1; linarith) ((hν2 _ h2).trans (by linarith))
  have hWt : W ⊆ e.target := hWb.trans ((ball_subset_ball hρ₂a).trans hρt)
  have hWS : ∀ p ∈ W, e.symm p ∈ S ↔ p.1 = f p.2 := fun p hp =>
    hgraph p (ball_subset_ball hρ₂a (hWb hp))
  have hWa : ∀ p ∈ W, p.2 ∈ ball a ρ := fun p hp =>
    mem_ball.2 ((hν2 _ hp.2).trans (by linarith))
  set K₀ : Set (ℝ × X) := {p | |p.1 - t₀| ≤ 2 * c ∧ ν p.2 ^ 2 ≤ 2 * η ^ 2} with hK₀
  have hK₀W : K₀ ⊆ W := fun p hp => ⟨lt_of_le_of_lt hp.1 (by linarith), hsq _ hp.2⟩
  have hK₀t : K₀ ⊆ e.target := hK₀W.trans hWt
  have hK₀c : IsCompact K₀ := by
    refine ((isCompact_Icc (a := t₀ - 2 * c) (b := t₀ + 2 * c)).prod hcpt).of_isClosed_subset
      ((isClosed_le (continuous_fst.sub continuous_const).abs continuous_const).inter
        (isClosed_le ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const))
      fun p hp => ⟨?_, ?_⟩
    · have := abs_le.1 hp.1
      exact ⟨by linarith, by linarith⟩
    · exact mem_closedBall.2 ((hν2 _ (hsq _ hp.2)).le.trans (by linarith))
  set β := baseBump ν η with hβdef
  have hβ : Continuous β := by
    rw [hβdef]; unfold baseBump
    exact Real.smoothTransition.continuous.comp
      (continuous_const.sub ((hchart.continuous_rad.pow 2).div_const _))
  have hβ0 : ∀ y, 0 ≤ β y := fun y => Real.smoothTransition.nonneg _
  have hβ1 : ∀ y, β y ≤ 1 := fun y => Real.smoothTransition.le_one _
  have hid : ∀ r, ∀ q ∉ K₀, SlicePush.pushFun t₀ c β r q = q := by
    intro r q hq
    have : timeBump t₀ c q.1 * β q.2 = 0 := by
      by_cases h1 : |q.1 - t₀| ≤ 2 * c
      · have h2 : ¬ ν q.2 ^ 2 ≤ 2 * η ^ 2 := fun h2 => hq ⟨h1, h2⟩
        rw [hβdef, baseBump_eq_zero hη0 (not_le.1 h2).le, mul_zero]
      · rw [timeBump_eq_zero hc0 (not_le.1 h1).le, zero_mul]
    rw [SlicePush.pushFun, this, mul_zero, add_zero]
  set P := pushHomeo t₀ hc0 hβ hβ0 hβ1 with hP
  have hPa : ∀ r q, P r q = SlicePush.pushFun t₀ c β r q := fun _ _ => rfl
  have hPm : ∀ r, ∀ q ∈ K₀, SlicePush.pushFun t₀ c β r q ∈ K₀ := fun r q hq => by
    by_contra h
    have h1 : P r (P r q) = P r q := hid r _ h
    have h2 : SlicePush.pushFun t₀ c β r q = q := (P r).injective h1
    rw [h2] at h
    exact h hq
  set h : ℝ → M ≃ₜ M := fun r => conjHomeo e (P r) hK₀c hK₀t (hid r) with hh
  have hhs : ∀ r, ∀ z ∈ e.source, h r z = e.symm (SlicePush.pushFun t₀ c β r (e z)) := fun r z hz =>
    conjFun_of_mem hz
  have hhn : ∀ r, ∀ z ∉ e.source, h r z = z := fun r z hz => conjFun_of_notMem hz
  have hPt : ∀ r, ∀ q ∈ e.target, SlicePush.pushFun t₀ c β r q ∈ e.target := fun r q hq => by
    by_cases hqK : q ∈ K₀
    · exact hK₀t (hPm r q hqK)
    · rw [hid r q hqK]; exact hq
  have hhe : ∀ r, ∀ z ∈ e.source, h r z ∈ e.source ∧ e (h r z) = SlicePush.pushFun t₀ c β r (e z) :=
    fun r z hz => by
      rw [hhs r z hz]
      exact ⟨e.map_target (hPt r _ (e.map_source hz)), e.right_inv (hPt r _ (e.map_source hz))⟩
  set K := e.symm '' K₀ with hK
  have hKs : K ⊆ e.source := by rintro _ ⟨p, hp, rfl⟩; exact e.map_target (hK₀t hp)
  have hKe : ∀ z ∈ K, e z ∈ K₀ := by
    rintro _ ⟨p, hp, rfl⟩; rw [e.right_inv (hK₀t hp)]; exact hp
  have hKcpt : IsCompact K := hK₀c.image_of_continuousOn (e.continuousOn_symm.mono hK₀t)
  have hself : ∀ r, ∀ z ∉ K, h r z = z := by
    intro r z hz
    by_cases hzs : z ∈ e.source
    · rw [hhs r z hzs, hid r _ fun hq => hz ⟨_, hq, e.left_inv hzs⟩, e.left_inv hzs]
    · exact hhn r z hzs
  have hfs : ∀ y, ν y < 2 * η → |f y - t₀| < c := by
    intro y hy
    have hd := hν2 y hy
    by_cases h : y = a
    · rw [h, hfa, sub_self, abs_zero]; exact hc0
    · rw [hfa]
      exact (hstrict y (mem_ball.2 (by linarith)) a (mem_ball_self hρ) h).trans hd
  set r₀ := c / 2 with hr₀
  have hr₀0 : 0 < r₀ := by positivity
  have hr₀c : r₀ ≤ c / 2 := le_rfl
  set G : Set M := e.source ∩ e ⁻¹' {p | |p.1 - t₀| < c} with hG
  have hGo : IsOpen G := e.isOpen_inter_preimage
    (isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const)
  set V : Set M := e.source ∩ e ⁻¹' {p | |p.1 - t₀| < c ∧ ν p.2 ^ 2 < η ^ 2} with hV
  have hVo : IsOpen V := e.isOpen_inter_preimage
    ((isOpen_lt (continuous_fst.sub continuous_const).abs continuous_const).inter
      (isOpen_lt ((hchart.continuous_rad.comp continuous_snd).pow 2) continuous_const))
  have hνa : ν a ^ 2 < η ^ 2 := by rw [hchart.rad_centre]; nlinarith [sq_pos_of_pos hη0]
  have hcont : Continuous fun p : ℝ × M => h p.1 p.2 :=
    continuous_conjFun (continuous_pushFun t₀ c hβ) hK₀c hK₀t hid hPm
  have hz0 : ∀ z, h 0 z = z := by
    intro z
    by_cases hz : z ∈ e.source
    · have : SlicePush.pushFun t₀ c β 0 (e z) = e z := by
        rw [SlicePush.pushFun, clampAmp_eq (by rw [abs_zero]; linarith), zero_mul, add_zero]
      rw [hhs 0 z hz, this, e.left_inv hz]
    · exact hhn 0 z hz
  have hcore : ∀ r, |r| ≤ r₀ → ∀ z ∈ G, h r z ∈ e.source ∧
      e (h r z) = ((e z).1 + r * β (e z).2, (e z).2) := by
    rintro r hr z ⟨hz, h1⟩
    have h1' : |(e z).1 - t₀| < c := h1
    refine ⟨(hhe r z hz).1, ?_⟩
    rw [(hhe r z hz).2, SlicePush.pushFun, timeBump_eq_one hc0 h1'.le, clampAmp_eq hr, one_mul]
  refine ⟨β, K, G, V, r₀, h, ⟨hchart, hall, hKcpt, ?_, hr₀0, hGo, fun z hz => hz.1, hVo, ?_, hz0, hcont, hself,
    ?_, ?_, hcore, hβ, hβ0, hβ1, fun z hz => baseBump_eq_one hη0 hz.2.2.le, fun S' hS' hSG => ?_, ⟨η, hη0, hβdef⟩⟩,
    ⟨hxe, by show |(e x).1 - t₀| < c; rw [← ht₀, sub_self, abs_zero]; exact hc0, hνa⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact hOb (ball_subset_ball hρ₂b (hWb (hK₀W hp)))
  · rintro z ⟨hz, h1, h2⟩
    refine ⟨⟨hz, h1⟩, e z, ⟨?_, ?_⟩, e.left_inv hz⟩
    · have h1' : |(e z).1 - t₀| < c := h1
      linarith
    · have h2' : ν (e z).2 ^ 2 < η ^ 2 := h2
      nlinarith [sq_nonneg η]
  · -- the singular set
    intro r z
    by_cases hz : z ∈ e.source
    · obtain ⟨h1, h2⟩ := hhe r z hz
      have h3 : (e (h r z)).2 = (e z).2 := by rw [h2]; rfl
      exact ⟨hchart.mem_sing _ h1 _ hz h3, hchart.mem_sing _ hz _ h1 h3.symm⟩
    · rw [hhn r z hz]
  · -- time-like or constant
    intro z
    by_cases hz : z ∈ e.source
    swap
    · exact Or.inl fun r => hhn r z hz
    set m := timeBump t₀ c (e z).1 * β (e z).2 with hm
    have hm0 : 0 ≤ m := mul_nonneg (timeBump_nonneg _ _ _) (hβ0 _)
    rcases hm0.eq_or_lt with hm1 | hm1
    · refine Or.inl fun r => ?_
      rw [hhs r z hz, SlicePush.pushFun, ← hm, ← hm1, mul_zero, add_zero, e.left_inv hz]
    · refine Or.inr fun r₁ r₂ h₁ h₁₂ h₂ => ?_
      have hzK : e z ∈ K₀ := by
        by_contra hn
        have h1 := congrArg Prod.fst (hid (c / 2) _ hn)
        rw [SlicePush.pushFun, clampAmp_eq (by rw [abs_of_pos (by linarith)])] at h1
        simp only [← hm] at h1
        nlinarith
      have hrng : ∀ r, -r₀ ≤ r → r ≤ r₀ → SlicePush.pushFun t₀ c β r (e z) = ((e z).1 + r * m, (e z).2) :=
        fun r ha hb => by rw [SlicePush.pushFun, clampAmp_eq ((abs_le.2 ⟨ha, hb⟩).trans hr₀c)]
      have hlt : (e z).1 + r₁ * m < (e z).1 + r₂ * m := by nlinarith
      have hcv := hchart.vert (e z).2 _ _ hlt fun τ hτ => by
        have k1 := hPm r₁ _ hzK
        have k2 := hPm r₂ _ hzK
        rw [hrng r₁ h₁ (by linarith)] at k1
        rw [hrng r₂ (by linarith) h₂] at k2
        refine hK₀t ⟨?_, k1.2⟩
        have l1 := abs_le.1 k1.1
        have l2 := abs_le.1 k2.1
        simp only at l1 l2
        exact abs_le.2 ⟨by linarith [hτ.1, hτ.2], by linarith [hτ.1, hτ.2]⟩
      refine isCurve_congr_Icc hcv fun s hs => ?_
      have ha : -r₀ ≤ r₁ + (r₂ - r₁) * s := by nlinarith [hs.1]
      have hb : r₁ + (r₂ - r₁) * s ≤ r₀ := by nlinarith [hs.2]
      rw [hhs _ z hz, hrng _ ha hb]
      congr 2; ring
  · exact exists_amplitude hA hchart hη0 hKcpt hGo (fun z hz => hz.1) hr₀0 hcont hz0 hself hcore hS'
      hSG fun z hz hs => hsg S' hS' z hz.1 (hKs hz.2) hs
  · rintro z ⟨hzS, hzK⟩
    have hzs := hKs hzK
    have hzW := hK₀W (hKe z hzK)
    refine ⟨hzs, ?_⟩
    show |(e z).1 - t₀| < c
    rw [(hWS _ hzW).1 (by rw [e.left_inv hzs]; exact hzS)]
    exact hfs _ hzW.2

/-- **A push box at every point of a space-like surface of record** (N68 § 4, the lemma the
composition of pushes needs). `M` Hausdorff, `A` a particle structure at κ = −1, `S` a space-like
surface of record, `x ∈ S`, `O` a neighbourhood of `x`: a push box in `O`, its chart centred at
`(e x).2`, with `x` in the nucleus `V` and `S ∩ K ⊆ G`. If `x` is singular the singular points of the
source are those of the vertical line through `x`; small balls about `(e x).2` are discs. -/
theorem exists_isPushBox [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : 𝔼) (β : X → ℝ)
      (K G V : Set M) (δ₀ : ℝ) (h : ℝ → M ≃ₜ M),
      IsPushBox A O e (e x).2 ν w₀ β K G V δ₀ h ∧ x ∈ V ∧ S ∩ K ⊆ G ∧
      (x ∈ A.sing → ∀ y ∈ e.source, (e y).2 = (e x).2 ↔ y ∈ A.sing) ∧
      ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball (e x).2 R ≃ₜ ℂ) := by
  by_cases hx : x ∈ A.sing
  · obtain ⟨α, hα, e, hxe, hex, hchart, hsing, hconv⟩ := exists_isStaticChart_singular hA hx
    have ha : (e x).2 = SphHemiCone.apex := by rw [hex]
    haveI := SphHemiCone.locallyCompactSpace (α := α)
    obtain ⟨β, K, G, V, δ₀, h, H, hxV, hSK⟩ := exists_isPushBox_of_graph hA hS hO hxe hxS
      (by rw [ha]; exact hchart) fun S' hS' z hz hze hzs =>
        exists_isGraphAt_singular_gen (b := (e z).1) hS' hz hze
          (Prod.ext rfl ((hsing z hze).2 hzs)) hchart hsing hconv
    exact ⟨_, _, _, inferInstance, e, _, _, β, K, G, V, δ₀, h, H, hxV, hSK,
      fun _ y hy => by rw [ha]; exact hsing y hy,
      1, one_pos, fun R hR _ => by rw [ha]; exact ⟨SphHemiCone.ballApexHomeoComplex hR⟩⟩
  · obtain ⟨e, ν, w₀, hxe, hchart, hreg⟩ := exists_isStaticChart_regular hx
    obtain ⟨β, K, G, V, δ₀, h, H, hxV, hSK⟩ := exists_isPushBox_of_graph hA hS hO hxe hxS hchart
      fun S' _ z _ hze hzs => absurd hzs (hreg hze)
    exact ⟨_, _, _, inferInstance, e, _, _, β, K, G, V, δ₀, h, H, hxV, hSK,
      fun h => absurd h hx, AdSHemi.exists_ball_homeomorph_complex _⟩

/-- **A bundled push box in `O`**, to speak of families of boxes with charts over different bases. -/
structure PushBox (A : SingularKStructure (-1) M) (O : Set M) where
  /-- The base of the static chart. -/
  X : Type
  [metricSpace : MetricSpace X]
  [geodesicSpace : Causal.GeodesicSpace X]
  /-- The static chart. -/
  e : OpenPartialHomeomorph M (ℝ × X)
  /-- The centre of the chart. -/
  a : X
  /-- The radius function of the chart. -/
  ν : X → ℝ
  /-- The gnomonic centre of the chart. -/
  w₀ : 𝔼
  /-- The bump. -/
  β : X → ℝ
  /-- The compact support. -/
  K : Set M
  /-- The core, where the push is `(t + rβ(y), y)`. -/
  G : Set M
  /-- The nucleus, where `β = 1`. -/
  V : Set M
  /-- The largest amplitude for which the formula holds. -/
  δ₀ : ℝ
  /-- The push. -/
  h : ℝ → M ≃ₜ M
  isPushBox : IsPushBox A O e a ν w₀ β K G V δ₀ h

attribute [instance] PushBox.metricSpace PushBox.geodesicSpace

/-- A push box in `O` is one in every larger set. -/
def PushBox.mono {O O' : Set M} (b : PushBox A O) (h : O ⊆ O') : PushBox A O' :=
  { b with isPushBox := { b.isPushBox with subset := b.isPushBox.subset.trans h } }

/-- `exists_isPushBox`, bundled, without the two clauses on the chart. -/
theorem exists_pushBox [T2Space M] (hA : A.IsParticleStructure) {S : Set M}
    (hS : A.IsSpacelikeSurface S) {x : M} (hxS : x ∈ S) {O : Set M} (hO : O ∈ 𝓝 x) :
    ∃ b : PushBox A O, x ∈ b.V ∧ S ∩ b.K ⊆ b.G := by
  obtain ⟨X, _, _, _, e, ν, w₀, β, K, G, V, δ₀, h, H, hxV, hSK, -⟩ := exists_isPushBox hA hS hxS hO
  exact ⟨⟨X, e, _, ν, w₀, β, K, G, V, δ₀, h, H⟩, hxV, hSK⟩

end Box

end GX.SlicePush
