import GX.BBS.ExtLeafCCC

/-!
# The shapes of the de Sitter regions of a closed causal HS-surface, whatever the closed leaves continued through tachyons: `bbscor:de_sitter_region_homeomorphic` without sign

Research target `T-bbs-ds-shapes-regular` (`roadmap/roadmap.toml`), `papers/bbs/legacy/labeled/colI_v1.tex` l.2035–2039. 0 `sorry`, standard axioms only.

* **`bbscor:de_sitter_region_homeomorphic`** — `colI_v1.tex:2035` — `GX.DSShapesRegular.dsRegions_shapes`, its first conclusion, in the readings of DEC-229 (a), DEC-231 (a), DEC-293 and DEC-347.
  « Positive » (l.1862) is not a hypothesis, so the statement does not depend on OQ-179, nor on OQ-193.

> Every de Sitter region is homeomorphic to the  annulus, the disk or the sphere.
> Moreover, it contains at most two BTZ-like singularities. If it contains two such singularities,
> it is homeomorphic to the 2-sphere, and if it contains exactly one BTZ-like singularity, it is homeomorphic to the disk.
> (l.2036–2038)
>
> A singular HS-surface is causal if it admits no singularity of degree $\geq 4$ and no CCC. (l.1116)

## Main declarations

* **The corollary** `dsRegions_shapes`: `Σ` closed, connected, causal of record (`GX.HyphypNonPositive.IsClosedCausalHSSurface`: no singular point of degree `≥ 4`, no closed causal
  curve of the regular part). Then `GX.ThierryAssembly.DSShapesPrinted`, the text of l.2036–2038, and `DSShapes`, with the exact number of BTZ-like points. No sign, no condition on the
  holonomies, none on the leaves that close up through tachyons. `dsRegions_shapes'`: the hypotheses written out. `dsRegions_shapes_of_noExt`: with the closed causal curves of
  `bbslem:CTC` in place of those of the regular part, a stronger hypothesis.
* **One region** `hasShape` (`GX.RegionShapesTachyon.HasShape`): `Σ` compact, no photon of degree `≥ 4`, `T` without closed causal curve of the regular part, `T ∩ 𝒮` made of BTZ-like points and
  points of `S₂ = GX.LeafExtended.sTwo A`. `isOpenAnnulus_deBTZ`: `T` minus its BTZ-like points is an open annulus. `ends_of_region`: `T` has an end of each sign, only one of the sign of an
  isolated one. `GX.RegionShapesTachyon.dsShape` asks moreover that one of the two foliations have no closed continued leaf in `T`.
* **The theorem behind** `homeo_of_grid`, topology only: `X` a connected Hausdorff second countable space with an atlas `𝓑` of squares, whose changes preserve locally the order of each
  coordinate (`Grid`); `Step`, `J` the causal relation of the squares, `Fut` its future sets; no closed time-like curve (`Chrono`); `W₀ ≠ ∅` open, a future set, off which the future of each point is in a
  compact set. Then `X ≃ₜ W₀`. The leaves of both families may close up. `no_compact_future`: no non-empty compact set is a future set.
* `Sh W W'` (`W ⪯ W'`): for every compact `C ⊆ W` an open embedding of `W` onto `W'`, the identity on `C`. `Sh.iUnion`: it passes to increasing unions. `sh_of_chart`: from one chart.
* `sqAtlas`: the squares at the regular points and at the points of `S₂`, from `GX.ApexFlowBox.IsFlowBox`. `chrono_sqAtlas`: a closed time-like curve through points of `S₂` gives one
  of the regular part. `exists_endNbd_isolated`, `exists_endNbd_circle`: small future neighbourhoods of the ends. `EndsOf.core`: the assembly.
* **Instance** `instance_tachyons`: spheres with two tachyons, of both signs of record.

## Proof

No index formula, no Poincaré–Bendixson. (1) Among the open future sets `W ⊇ W₀` with `W₀ ⪯ W` there is a maximal one, by Zorn: `⪯` passes to countable increasing unions, and every union reduces to
one. If `W = X`, done. (2) Otherwise let `p` be a frontier point. Unless one of the two half-plaques of the future of `p` is in the frontier, `W` with a small future quadrant, of vertex just before `p`, is
larger, and `W ⪯` it by a push along the lines `s − h = const` of the square. (3) So a half-leaf is in the frontier. It stays in a compact set, and passes twice in one square; the frontier
has no two points one strictly after the other, so both passages are on one plaque: the leaf `c` closes up. (4) Then take `a` just before a point of `c`, and add to `W` the points near `c` that
are not in the closure of the past of `a`. They are above a level that is as near `c` as one likes, since the past of `a` contains the points at that level; `c` is not in that closure, otherwise a closed
time-like curve passes just before `c`. The result is a larger future set, and `W ⪯` it by finitely many pushes along the leaves of the other family (`exists_vertical`). (5) On `Σ`: `W₀` is a
union of neighbourhoods of the future ends of `T`, not empty by `no_compact_future`; it is connected, so there is one isolated end, or one circle of photons, and `W₀` is a sublevel of the gauge,
resp. is fibred by the leaves over the circle: an annulus.

## Hypothesis checklist

| roadmap (T-bbs-ds-shapes-regular) / BBS | here |
|---|---|
| « closed », « connected » (l.1862) | ✓ carried; « connected » is used only for `T = Σ` in `DSShapes` |
| « singular HS-surface » | ✓ carried; « an oriented surface » (l.949) is not asked |
| no singular point of degree `≥ 4` (l.1116) | ✓ carried; the points of trivial holonomy of degree `k ≥ 4`, not in the list l.855–922, are among them (DEC-229 (a)) |
| no CCC (l.1116), of the regular part (DEC-231 (a)) | ✓ carried; the weaker of the two hypotheses of OQ-193 |
| « positive » (l.1862, l.2022–2023) | ⚠ weakened: not used, in either convention (OQ-179) |
| non-trivial holonomy (DEC-323) | ⚠ weakened: not used |
| the four assertions of l.2036–2038 | ✓ `DSShapesPrinted` |

## SCOPE (disclosed)

* **(a) What is not decided.** The meaning of « positive » (OQ-179), and whether « CCC » includes the curves through the points of `𝒮` (OQ-193). In the wider sense « no CCC » is a stronger hypothesis (`dsRegions_shapes_of_noExt`).
* **(b) `bbscor:Lclosed`** (l.2046–2053) is not treated: it fails without sign, for the closed causal curves of the regular part, on a torus to which this file applies (`GX.LclosedCycle.lclosed_fails`, `GX.BBS.LclosedTachyonCycle`).
* **(c) The instance** has no closed continued leaf. The torus of `T-bbs-lclosed-tachyon-cycle`, not imported here, has one, through a tachyon of non-trivial holonomy; the corollary applied to it,
  a region with such a leaf being an annulus, is in `lean-gx/campaign/T-bbs-ds-shapes-regular/REPORT.json` (`probe`). No compiled statement gives a region with one in each foliation.
* **(d)** « Annulus » and « disk » are open ones (DEC-293): `Circle × ℝ` and the plane; a de Sitter region is open in `Σ`. « BTZ-like » is not extreme; an extreme BTZ-like point is a photon, so it is in no de Sitter region.
* **(e)** The index formula (l.2031) is not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal only through the imports (DEC-33).
-/

noncomputable section

open Set Filter Topology

namespace GX.DSShapesRegular


/-! ## 1. Homeomorphisms that move the points of a rectangle along its vertical lines -/

section Vertical

/-- A continuous function on `R ∩ O` strictly decreasing on the vertical lines, `0` on the top side, with compact sublevels. -/
structure IsHeight (a₀ a₁ b β : ℝ) (O : Set (ℝ × ℝ)) (G : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn G ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O)
  anti : ∀ x y y', (x, y) ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O → (x, y') ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O → y < y' → G (x, y') < G (x, y)
  top : ∀ x ∈ Icc a₀ a₁, G (x, β) = 0
  proper : ∀ N, IsCompact {p | p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O ∧ G p ≤ N}

variable {a₀ a₁ b β : ℝ} {O O' : Set (ℝ × ℝ)} {G G' : ℝ × ℝ → ℝ}

theorem IsHeight.nonneg (h : IsHeight a₀ a₁ b β O G) (htop : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O) {p : ℝ × ℝ}
    (hp : p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O) : 0 ≤ G p := by
  obtain ⟨x, y⟩ := p
  rcases hp.1.2.2.eq_or_lt with h1 | h1
  · rw [show y = β from h1, h.top x hp.1.1]
  · rw [← h.top x hp.1.1]
    exact (h.anti x y β hp ⟨⟨hp.1.1, hp.1.2.1.trans hp.1.2.2, le_rfl⟩, htop x hp.1.1⟩ h1).le

/-- `(x, G)` is a homeomorphism of `R ∩ O` onto `[a₀, a₁] × [0, ∞[`. -/
theorem IsHeight.exists_homeo (h : IsHeight a₀ a₁ b β O G) (hO : IsOpen O) (hbβ : b ≤ β)
    (htop : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O) (hbot : ∀ x ∈ Icc a₀ a₁, (x, b) ∉ O) :
    ∃ Θ : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) ≃ₜ (Icc a₀ a₁ ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)),
      ∀ p : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)), (Θ p : ℝ × ℝ) = ((p : ℝ × ℝ).1, G p) := by
  set f : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) → (Icc a₀ a₁ ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) := fun p =>
    ⟨((p : ℝ × ℝ).1, G p), p.2.1.1, h.nonneg htop p.2⟩ with hf
  have hG : Continuous fun p : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) => G p := continuousOn_iff_continuous_restrict.1 h.cont
  have hfc : Continuous f := Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk hG) _
  have hinj : Function.Injective f := by
    rintro ⟨⟨x, y⟩, hp⟩ ⟨⟨x', y'⟩, hp'⟩ hxy
    have h1 := congrArg Subtype.val hxy
    simp only [hf, Prod.mk.injEq] at h1
    obtain ⟨rfl, h2⟩ := h1
    rcases lt_trichotomy y y' with h3 | rfl | h3
    · exact absurd h2 (h.anti x y y' hp hp' h3).ne'
    · rfl
    · exact absurd h2 (h.anti x y' y hp' hp h3).ne
  have hsurj : Function.Surjective f := by
    rintro ⟨⟨x, t⟩, hx, ht⟩
    have hx : x ∈ Icc a₀ a₁ := hx
    have ht : 0 ≤ t := ht
    set S : Set ℝ := (fun y => (x, y)) ⁻¹' {p | p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O ∧ G p ≤ t} with hS
    have hSc : IsCompact S := by
      have : IsClosedEmbedding fun y : ℝ => (x, y) :=
        ⟨isEmbedding_prodMkRight x, by
          have : range (fun y : ℝ => (x, y)) = {p : ℝ × ℝ | p.1 = x} := by
            ext ⟨u, v⟩; simp [eq_comm]
          rw [this]; exact isClosed_eq continuous_fst continuous_const⟩
      exact this.isCompact_preimage (h.proper t)
    have hSn : S.Nonempty := ⟨β, ⟨⟨hx, hbβ, le_rfl⟩, htop x hx⟩, by rw [h.top x hx]; exact ht⟩
    obtain ⟨y, hyS, hmin⟩ := hSc.exists_isLeast hSn
    obtain ⟨hy1, hy2⟩ : (x, y) ∈ _ ∧ G (x, y) ≤ t := hyS
    refine ⟨⟨(x, y), hy1⟩, Subtype.ext (Prod.ext rfl ?_)⟩
    show G (x, y) = t
    by_contra hne
    have hlt := lt_of_le_of_ne hy2 hne
    have hby : b < y := lt_of_le_of_ne hy1.1.2.1 fun h' => hbot x hx (h' ▸ hy1.2)
    have hyβ : y ≤ β := hy1.1.2.2
    have hcy : ContinuousWithinAt (fun v : ℝ => G (x, v)) ({v | (x, v) ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O}) y :=
      ContinuousWithinAt.comp (t := (Icc a₀ a₁ ×ˢ Icc b β) ∩ O) (h.cont (x, y) hy1) (by fun_prop) fun v hv => hv
    have hnh : {v | (x, v) ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O} ∈ 𝓝[<] y := by
      have h1 : ∀ᶠ v in 𝓝 y, (x, v) ∈ O := (Continuous.prodMk_right x).continuousAt.eventually (hO.mem_nhds hy1.2)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h1, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hby), self_mem_nhdsWithin]
        with v h1 h2 h3
      exact ⟨⟨hx, h2.le, (le_of_lt h3).trans hyβ⟩, h1⟩
    have h4 : ∀ᶠ v in 𝓝[<] y, G (x, v) < t := by
      have := hcy.eventually (gt_mem_nhds hlt)
      exact nhdsWithin_le_of_mem hnh this
    obtain ⟨v, ⟨h5, h6⟩, h7⟩ := ((h4.and hnh).and self_mem_nhdsWithin).exists
    exact absurd (hmin (show v ∈ S from ⟨h6, h5.le⟩)) (not_le.2 h7)
  have hproper : IsClosedMap f := by
    haveI : LocallyCompactSpace (Icc a₀ a₁ ×ˢ Ici (0 : ℝ) : Set (ℝ × ℝ)) := (isClosed_Icc.prod isClosed_Ici).locallyCompactSpace
    refine (isProperMap_iff_isCompact_preimage.2 ⟨hfc, fun K hK => ?_⟩).isClosedMap
    obtain ⟨N, hN⟩ := (hK.image (continuous_snd.comp continuous_subtype_val)).bddAbove
    have hc : IsCompact ((Subtype.val : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) → ℝ × ℝ) ⁻¹'
        {p | p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O ∧ G p ≤ N}) :=
      Subtype.isCompact_iff.2 (by
        rw [Subtype.image_preimage_coe, inter_eq_right.2 fun p hp => hp.1]
        exact h.proper N)
    refine hc.of_isClosed_subset (hK.isClosed.preimage hfc) fun p hp => ⟨p.2, ?_⟩
    exact hN ⟨f p, hp, rfl⟩
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hfc hproper, fun p => rfl⟩

/-- Two sets with heights are homeomorphic, along the vertical lines, by the equality of the heights. -/
theorem IsHeight.exists_homeo_pair (h : IsHeight a₀ a₁ b β O G) (h' : IsHeight a₀ a₁ b β O' G') (hO : IsOpen O) (hO' : IsOpen O')
    (hbβ : b ≤ β) (htop : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O) (hbot : ∀ x ∈ Icc a₀ a₁, (x, b) ∉ O')
    (hsub : (Icc a₀ a₁ ×ˢ Icc b β) ∩ O ⊆ O') :
    ∃ Θ : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) ≃ₜ ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O' : Set (ℝ × ℝ)),
      ∀ p : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)), G p = G' p → (Θ p : ℝ × ℝ) = p := by
  have htop' : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O' := fun x hx => hsub ⟨⟨hx, hbβ, le_rfl⟩, htop x hx⟩
  obtain ⟨Θ, h1⟩ := h.exists_homeo hO hbβ htop fun x hx h2 => hbot x hx (hsub ⟨⟨hx, le_rfl, hbβ⟩, h2⟩)
  obtain ⟨Θ', h2⟩ := h'.exists_homeo hO' hbβ htop' hbot
  refine ⟨Θ.trans Θ'.symm, fun p hp => ?_⟩
  have h3 : Θ p = Θ' ⟨(p : ℝ × ℝ), p.2.1, hsub p.2⟩ := Subtype.ext (by rw [h1, h2, hp])
  rw [Homeomorph.trans_apply, h3, Homeomorph.symm_apply_apply]

/-- The standard height of an open set `O` that contains, with a point of the rectangle, those above it. -/
def stdH (a₀ a₁ b β : ℝ) (O : Set (ℝ × ℝ)) (p : ℝ × ℝ) : ℝ :=
  (Metric.infDist p ((Icc a₀ a₁ ×ˢ Icc b β) \ O))⁻¹ + (β - p.2) - (Metric.infDist (p.1, β) ((Icc a₀ a₁ ×ˢ Icc b β) \ O))⁻¹

theorem stdH_facts (ha : a₀ ≤ a₁) (hbβ : b ≤ β) (hO : IsOpen O) (htop : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O)
    (hbot : ∀ x ∈ Icc a₀ a₁, (x, b) ∉ O)
    (hup : ∀ x ∈ Icc a₀ a₁, ∀ y y', b ≤ y → (x, y) ∈ O → y ≤ y' → y' ≤ β → (x, y') ∈ O) :
    IsHeight a₀ a₁ b β O (stdH a₀ a₁ b β O) ∧ ∀ N, ∃ δ > 0, ∀ p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O,
      stdH a₀ a₁ b β O p ≤ N → δ ≤ Metric.infDist p ((Icc a₀ a₁ ×ˢ Icc b β) \ O) := by
  set R : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc b β with hR
  set F := R \ O with hF
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hFc : IsCompact F := hRc.diff hO
  have hFn : F.Nonempty := ⟨(a₀, b), ⟨⟨le_rfl, ha⟩, le_rfl, hbβ⟩, hbot a₀ ⟨le_rfl, ha⟩⟩
  have hpos : ∀ p ∈ R ∩ O, 0 < Metric.infDist p F := fun p hp =>
    (hFc.isClosed.notMem_iff_infDist_pos hFn).1 fun h => h.2 hp.2
  have hd : Continuous fun p => Metric.infDist p F := Metric.continuous_infDist_pt F
  have hmono : ∀ x y y', (x, y) ∈ R ∩ O → (x, y') ∈ R ∩ O → y ≤ y' → Metric.infDist (x, y) F ≤ Metric.infDist (x, y') F := by
    intro x y y' hy hy' hyy
    refine (Metric.le_infDist hFn).2 fun q hq => ?_
    obtain ⟨u, v⟩ := q
    obtain ⟨⟨hu, hv⟩, hqO⟩ := hq
    have hv : b ≤ v ∧ v ≤ β := hv
    have hu : u ∈ Icc a₀ a₁ := hu
    have hby : b ≤ y := hy.1.2.1
    have hq' : (u, max (v - (y' - y)) b) ∈ F := ⟨⟨hu, le_max_right _ _, max_le (by linarith) hbβ⟩, fun h =>
      hqO (hup u hu _ v (le_max_right _ _) h (max_le (by linarith) hv.1) hv.2)⟩
    refine (Metric.infDist_le_dist_of_mem hq').trans ?_
    · rw [Prod.dist_eq, Prod.dist_eq]
      refine max_le_max le_rfl ?_
      simp only [Real.dist_eq]
      rcases max_cases (v - (y' - y)) b with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, show y - (v - (y' - y)) = y' - v by ring]
      · rw [h1, abs_of_nonneg (by linarith)]
        exact le_trans (by linarith) (le_abs_self _)
  have htR : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ R ∩ O := fun x hx => ⟨⟨hx, hbβ, le_rfl⟩, htop x hx⟩
  have hc1 : ContinuousOn (stdH a₀ a₁ b β O) (R ∩ O) := by
    unfold stdH
    refine ((hd.continuousOn.inv₀ fun p hp => (hpos p hp).ne').add (by fun_prop)).sub
      (ContinuousOn.inv₀ (hd.comp (by fun_prop)).continuousOn fun p hp => (hpos _ (htR p.1 hp.1.1)).ne')
  -- a bound below of the distance on the sublevels
  obtain ⟨m, hm0, hm⟩ : ∃ m > 0, ∀ x ∈ Icc a₀ a₁, m ≤ Metric.infDist (x, β) F := by
    obtain ⟨x₀, hx₀, h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ha) (f := fun x => Metric.infDist (x, β) F)
      (hd.comp (by fun_prop)).continuousOn
    exact ⟨_, hpos _ (htR x₀ hx₀), fun x hx => h hx⟩
  have hbd : ∀ N, ∃ δ > 0, ∀ p ∈ R ∩ O, stdH a₀ a₁ b β O p ≤ N → δ ≤ Metric.infDist p F := by
    intro N
    refine ⟨(|N| + m⁻¹ + 1)⁻¹, by positivity, fun p hp h => ?_⟩
    have h1 := hpos p hp
    have h2 := inv_anti₀ hm0 (hm p.1 hp.1.1)
    have h3 : p.2 ≤ β := hp.1.2.2
    unfold stdH at h
    rw [inv_le_comm₀ (by positivity) h1]
    linarith [le_abs_self N]
  refine ⟨⟨hc1, fun x y y' hy hy' hyy => ?_, fun x hx => by simp [stdH], fun N => ?_⟩, hbd⟩
  · have := inv_anti₀ (hpos _ hy) (hmono x y y' hy hy' hyy.le)
    simp only [stdH]
    linarith
  · obtain ⟨δ, hδ, h⟩ := hbd N
    have hK : IsCompact {p | p ∈ R ∧ δ ≤ Metric.infDist p F} :=
      hRc.of_isClosed_subset (hRc.isClosed.inter (isClosed_le continuous_const hd)) fun p hp => hp.1
    have hKO : {p | p ∈ R ∧ δ ≤ Metric.infDist p F} ⊆ R ∩ O := fun p hp => ⟨hp.1, by
      by_contra hn
      have := Metric.infDist_zero_of_mem (show p ∈ F from ⟨hp.1, hn⟩)
      linarith [hp.2]⟩
    have := (hc1.mono hKO).preimage_isClosed_of_isClosed hK.isClosed (isClosed_Iic (a := N))
    have he : {p | p ∈ R ∩ O ∧ stdH a₀ a₁ b β O p ≤ N} = {p | p ∈ R ∧ δ ≤ Metric.infDist p F} ∩ stdH a₀ a₁ b β O ⁻¹' Iic N := by
      ext p
      exact ⟨fun hp => ⟨⟨hp.1.1, h p hp.1 hp.2⟩, hp.2⟩, fun hp => ⟨hKO hp.1, hp.2⟩⟩
    rw [he]
    exact hK.of_isClosed_subset this inter_subset_left

/-- **The vertical homeomorphism in the plane.** `O ⊆ O'` on the rectangle, equal off the vertical strip `[c₀, c₁]`; both contain the top
side, not the bottom one, and the points above theirs. Then `R ∩ O ≃ₜ R ∩ O'`, the identity on the sides and on a given compact set. -/
theorem exists_vertical {c₀ c₁ : ℝ} (h0 : a₀ < c₀) (h1 : c₁ < a₁) (hc : c₀ ≤ c₁) (hbβ : b ≤ β) (hO : IsOpen O) (hO' : IsOpen O')
    (htop : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O) (hbot : ∀ x ∈ Icc a₀ a₁, (x, b) ∉ O')
    (hup : ∀ x ∈ Icc a₀ a₁, ∀ y y', b ≤ y → (x, y) ∈ O → y ≤ y' → y' ≤ β → (x, y') ∈ O)
    (hup' : ∀ x ∈ Icc a₀ a₁, ∀ y y', b ≤ y → (x, y) ∈ O' → y ≤ y' → y' ≤ β → (x, y') ∈ O')
    (hsub : (Icc a₀ a₁ ×ˢ Icc b β) ∩ O ⊆ O')
    (heq : ∀ p ∈ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O', p.1 ∉ Icc c₀ c₁ → p ∈ O)
    {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hCO : C ⊆ (Icc a₀ a₁ ×ˢ Icc b β) ∩ O) :
    ∃ Θ : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)) ≃ₜ ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O' : Set (ℝ × ℝ)),
      ∀ p : ((Icc a₀ a₁ ×ˢ Icc b β) ∩ O : Set (ℝ × ℝ)),
        ((p : ℝ × ℝ) ∈ C ∨ (p : ℝ × ℝ).1 = a₀ ∨ (p : ℝ × ℝ).1 = a₁ ∨ (p : ℝ × ℝ).2 = β) → (Θ p : ℝ × ℝ) = p := by
  have ha : a₀ ≤ a₁ := by linarith
  set R : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc b β with hR
  have htop' : ∀ x ∈ Icc a₀ a₁, (x, β) ∈ O' := fun x hx => hsub ⟨⟨hx, hbβ, le_rfl⟩, htop x hx⟩
  obtain ⟨hT, hTd⟩ := stdH_facts ha hbβ hO htop (fun x hx h => hbot x hx (hsub ⟨⟨hx, le_rfl, hbβ⟩, h⟩)) hup
  obtain ⟨hT', -⟩ := stdH_facts ha hbβ hO' htop' hbot hup'
  set T := stdH a₀ a₁ b β O
  set T' := stdH a₀ a₁ b β O'
  obtain ⟨n, hn⟩ := (hC.image_of_continuousOn (hT.cont.mono hCO)).bddAbove
  set lam : ℝ → ℝ := fun x => min 1 (min ((x - a₀) / (c₀ - a₀)) ((a₁ - x) / (a₁ - c₁))) with hlam
  have hlc : Continuous lam := by fun_prop
  have hl0 : ∀ x ∈ Icc a₀ a₁, 0 ≤ lam x := fun x hx => le_min zero_le_one (le_min
    (div_nonneg (by linarith [hx.1]) (by linarith)) (div_nonneg (by linarith [hx.2]) (by linarith)))
  have hl1 : ∀ x ∈ Icc c₀ c₁, lam x = 1 := fun x hx => min_eq_left (le_min
    ((one_le_div (by linarith)).2 (by linarith [hx.1])) ((one_le_div (by linarith)).2 (by linarith [hx.2])))
  have hl2 : lam a₀ = 0 := by
    have : 0 ≤ (a₁ - a₀) / (a₁ - c₁) := div_nonneg (by linarith) (by linarith)
    simp [hlam, this]
  have hl3 : lam a₁ = 0 := by
    have : 0 ≤ (a₁ - a₀) / (c₀ - a₀) := div_nonneg (by linarith) (by linarith)
    simp [hlam, this]
  set m := max n 0 with hm
  set G : ℝ × ℝ → ℝ := fun p => T' p + lam p.1 * max (T p - m) 0 with hG
  have hRO : R ∩ O ⊆ R ∩ O' := fun p hp => ⟨hp.1, hsub hp⟩
  have hGc : ContinuousOn G (R ∩ O) := (hT'.cont.mono hRO).add
    ((hlc.comp continuous_fst).continuousOn.mul (ContinuousOn.sup (hT.cont.sub continuousOn_const) continuousOn_const))
  have hTG : ∀ p ∈ R ∩ O, T' p ≤ G p := fun p hp =>
    le_add_of_nonneg_right (mul_nonneg (hl0 p.1 hp.1.1) (le_max_right _ _))
  have hGh : IsHeight a₀ a₁ b β O G := by
    refine ⟨hGc, fun x y y' hy hy' hyy => ?_, fun x hx => ?_, fun N => ?_⟩
    · have e1 := hT'.anti x y y' (hRO hy) (hRO hy') hyy
      have e2 := (hT.anti x y y' hy hy' hyy).le
      have e3 : lam x * max (T (x, y') - m) 0 ≤ lam x * max (T (x, y) - m) 0 :=
        mul_le_mul_of_nonneg_left (max_le_max (by linarith) le_rfl) (hl0 x hy.1.1)
      show T' (x, y') + lam x * _ < T' (x, y) + lam x * _
      linarith
    · show T' (x, β) + lam x * max (T (x, β) - m) 0 = 0
      rw [hT'.top x hx, hT.top x hx, max_eq_right (by linarith [le_max_right n 0])]
      ring
    · -- the sublevel is closed in the compact sublevel of `T'`
      have hK := hT'.proper N
      refine hK.of_isClosed_subset (isSeqClosed_iff_isClosed.1 fun u p hu hp => ?_) fun p hp => ⟨hRO hp.1, (hTG p hp.1).trans hp.2⟩
      have hpK : p ∈ {p | p ∈ R ∩ O' ∧ T' p ≤ N} :=
        hK.isClosed.mem_of_tendsto hp (.of_forall fun k => ⟨hRO (hu k).1, (hTG _ (hu k).1).trans (hu k).2⟩)
      by_cases hpO : p ∈ O
      · have hpR : p ∈ R ∩ O := ⟨hpK.1.1, hpO⟩
        refine ⟨hpR, le_of_tendsto ((hGc p hpR).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp, .of_forall fun k => (hu k).1⟩))
          (.of_forall fun k => (hu k).2)⟩
      · exfalso
        have hx : p.1 ∈ Icc c₀ c₁ := by by_contra h; exact hpO (heq p hpK.1 h)
        have h2 : ∀ᶠ k in atTop, 1 / 2 < lam (u k).1 := by
          have : Tendsto (fun k => lam (u k).1) atTop (𝓝 (lam p.1)) := (hlc.comp continuous_fst).continuousAt.tendsto.comp hp
          exact this.eventually (lt_mem_nhds (by rw [hl1 _ hx]; norm_num))
        obtain ⟨δ, hδ, hd⟩ := hTd (m + 2 * max N 0)
        have h3 : ∀ᶠ k in atTop, δ ≤ Metric.infDist (u k) (R \ O) := by
          filter_upwards [h2] with k hk
          refine hd _ (hu k).1 ?_
          have e1 := (hu k).2
          have e2 := hT'.nonneg htop' (hRO (hu k).1)
          by_contra hlt
          push Not at hlt
          have e3 : T (u k) - m ≤ max (T (u k) - m) 0 := le_max_left _ _
          have e4 : G (u k) = T' (u k) + lam (u k).1 * max (T (u k) - m) 0 := rfl
          have e5 := le_max_left N 0
          have e6 := le_max_right N 0
          nlinarith
        have h4 : Tendsto (fun k => Metric.infDist (u k) (R \ O)) atTop (𝓝 (Metric.infDist p (R \ O))) :=
          (Metric.continuous_infDist_pt _).continuousAt.tendsto.comp hp
        have h5 := ge_of_tendsto h4 h3
        rw [Metric.infDist_zero_of_mem (show p ∈ R \ O from ⟨hpK.1.1, hpO⟩)] at h5
        linarith
  obtain ⟨Θ, h⟩ := hGh.exists_homeo_pair hT' hO hO' hbβ htop hbot hsub
  refine ⟨Θ, fun p hp => h p ?_⟩
  show T' p + lam (p : ℝ × ℝ).1 * max (T p - m) 0 = T' p
  rcases hp with hp | hp | hp | hp
  · have := hn (mem_image_of_mem T hp)
    rw [max_eq_right (by linarith [le_max_left n 0]), mul_zero, add_zero]
  · rw [hp, hl2, zero_mul, add_zero]
  · rw [hp, hl3, zero_mul, add_zero]
  · have : (p : ℝ × ℝ) = ((p : ℝ × ℝ).1, β) := Prod.ext rfl hp
    rw [this, hT.top _ p.2.1.1, max_eq_right (by linarith [le_max_right n 0]), mul_zero, add_zero]

/-- Two homeomorphic pieces glued by the identity. -/
theorem exists_glue {X : Type*} [TopologicalSpace X] {W W' K I : Set X} (hK : IsClosed K) (hI : IsOpen I) (hIK : I ⊆ K)
    (hWW : ∀ x, x ∉ I → (x ∈ W ↔ x ∈ W')) (ρ : (W ∩ K : Set X) ≃ₜ (W' ∩ K : Set X))
    (hρ : ∀ x : (W ∩ K : Set X), (x : X) ∉ I → (ρ x : X) = x) :
    ∃ g : W ≃ₜ W', (∀ x (hx : x ∈ W) (hxK : x ∈ K), (g ⟨x, hx⟩ : X) = ρ ⟨x, hx, hxK⟩) ∧
      ∀ x (hx : x ∈ W), x ∉ K → (g ⟨x, hx⟩ : X) = x := by
  classical
  -- one direction
  have key : ∀ {W W' : Set X} (hWW : ∀ x, x ∉ I → (x ∈ W ↔ x ∈ W')) (ρ : (W ∩ K : Set X) ≃ₜ (W' ∩ K : Set X))
      (_ : ∀ x : (W ∩ K : Set X), (x : X) ∉ I → (ρ x : X) = x),
      ∃ f : W → W', Continuous f ∧ (∀ (x : W) (h : (x : X) ∈ K), (f x : X) = ρ ⟨x, x.2, h⟩) ∧ ∀ x : W, (x : X) ∉ K → (f x : X) = x := by
    intro W W' hWW ρ hρ
    set f : W → X := fun x => if h : (x : X) ∈ K then (ρ ⟨x, x.2, h⟩ : X) else x with hf
    have f1 : ∀ (x : W) (h : (x : X) ∈ K), f x = ρ ⟨x, x.2, h⟩ := fun x h => dif_pos h
    have f2 : ∀ x : W, (x : X) ∉ I → f x = x := fun x h => by
      by_cases h' : (x : X) ∈ K
      · rw [f1 x h', hρ _ h]
      · exact dif_neg h'
    have hfm : ∀ x : W, f x ∈ W' := fun x => by
      by_cases h : (x : X) ∈ K
      · rw [f1 x h]; exact (ρ _).2.1
      · rw [f2 x fun h' => h (hIK h')]; exact (hWW x fun h' => h (hIK h')).1 x.2
    have hcov : (univ : Set W) = (Subtype.val ⁻¹' K) ∪ (Subtype.val ⁻¹' Iᶜ) := by
      ext x
      simp only [mem_univ, mem_union, mem_preimage, mem_compl_iff, true_iff]
      by_cases h : (x : X) ∈ I
      · exact Or.inl (hIK h)
      · exact Or.inr h
    have hc : Continuous f := by
      rw [← continuousOn_univ, hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (hK.preimage continuous_subtype_val) (hI.isClosed_compl.preimage continuous_subtype_val)
      · rw [continuousOn_iff_continuous_restrict]
        have : Continuous fun x : (Subtype.val ⁻¹' K : Set W) => (ρ ⟨x, x.1.2, x.2⟩ : X) :=
          continuous_subtype_val.comp (ρ.continuous.comp (by fun_prop))
        exact this.congr fun x => (f1 x.1 x.2).symm
      · exact continuous_subtype_val.continuousOn.congr fun x hx => f2 x hx
    exact ⟨fun x => ⟨f x, hfm x⟩, hc.subtype_mk _, f1, fun x h => f2 x fun h' => h (hIK h')⟩
  obtain ⟨f, hfc, hf1, hf2⟩ := key hWW ρ hρ
  obtain ⟨f', hfc', hf1', hf2'⟩ := key (fun x h => (hWW x h).symm) ρ.symm fun x h => by
    have := hρ ⟨x, (hWW x h).2 x.2.1, x.2.2⟩ h
    have h2 : ρ ⟨x, (hWW x h).2 x.2.1, x.2.2⟩ = x := Subtype.ext this
    rw [← h2, Homeomorph.symm_apply_apply]
    exact this.symm
  have inv : ∀ {W W' : Set X} (ρ : (W ∩ K : Set X) ≃ₜ (W' ∩ K : Set X)) (f : W → W') (f' : W' → W)
      (_ : ∀ (x : W) (h : (x : X) ∈ K), (f x : X) = ρ ⟨x, x.2, h⟩) (_ : ∀ x : W, (x : X) ∉ K → (f x : X) = x)
      (_ : ∀ (x : W') (h : (x : X) ∈ K), (f' x : X) = ρ.symm ⟨x, x.2, h⟩) (_ : ∀ x : W', (x : X) ∉ K → (f' x : X) = x),
      ∀ x, f' (f x) = x := by
    intro W W' ρ f f' h1 h2 h3 h4 x
    by_cases h : (x : X) ∈ K
    · have e := h1 x h
      have hK' : (f x : X) ∈ K := e ▸ (ρ _).2.2
      refine Subtype.ext ?_
      rw [h3 _ hK', show (⟨f x, (f x).2, hK'⟩ : (W' ∩ K : Set X)) = ρ ⟨x, x.2, h⟩ from Subtype.ext e, Homeomorph.symm_apply_apply]
    · have e := h2 x h
      exact Subtype.ext ((h4 _ (by rwa [e])).trans e)
  refine ⟨⟨⟨f, f', inv ρ f f' hf1 hf2 hf1' hf2', inv ρ.symm f' f hf1' hf2' (fun x h => by rw [Homeomorph.symm_symm]; exact hf1 x h) hf2⟩, hfc, hfc'⟩, fun x hx hxK => hf1 ⟨x, hx⟩ hxK, fun x hx hxK => hf2 ⟨x, hx⟩ hxK⟩

end Vertical

/-! ## 2. Open sets that are homeomorphic by maps that fix any given compact set -/

section Shift

variable {X : Type*} [TopologicalSpace X] {W W' W'' : Set X}

/-- **`W ⪯ W'`**: `W ⊆ W'`, and for every compact `C ⊆ W` there is an open embedding of `W`, onto `W'`, that is the identity on `C`. -/
def Sh (W W' : Set X) : Prop :=
  W ⊆ W' ∧ ∀ C : Set X, IsCompact C → C ⊆ W → ∃ g : W → X, IsOpenEmbedding g ∧ range g = W' ∧ ∀ x : W, (x : X) ∈ C → g x = x

theorem Sh.refl (hW : IsOpen W) : Sh W W :=
  ⟨Subset.rfl, fun _ _ _ => ⟨Subtype.val, hW.isOpenEmbedding_subtypeVal, Subtype.range_val, fun _ _ => rfl⟩⟩

theorem Sh.trans (h : Sh W W') (h' : Sh W' W'') : Sh W W'' := by
  refine ⟨h.1.trans h'.1, fun C hC hCW => ?_⟩
  obtain ⟨g, hg, hgr, hgC⟩ := h.2 C hC hCW
  obtain ⟨g', hg', hgr', hgC'⟩ := h'.2 C hC (hCW.trans h.1)
  have hm : ∀ x, g x ∈ W' := fun x => hgr ▸ mem_range_self x
  have hW' : IsOpen W' := hgr ▸ hg.isOpen_range
  have h1 : IsOpenEmbedding fun x => (⟨g x, hm x⟩ : W') := by
    refine hW'.isOpenEmbedding_subtypeVal.of_comp _ hg
  refine ⟨fun x => g' ⟨g x, hm x⟩, hg'.comp h1, ?_, fun x hx => ?_⟩
  · rw [← hgr']
    ext y
    constructor
    · rintro ⟨x, rfl⟩; exact mem_range_self _
    · rintro ⟨⟨z, hz⟩, rfl⟩
      obtain ⟨x, rfl⟩ : z ∈ range g := hgr ▸ hz
      exact ⟨x, rfl⟩
  · have e := hgC x hx
    exact (hgC' ⟨g x, hm x⟩ (show g x ∈ C by rwa [e])).trans e

theorem Sh.homeo (h : Sh W W') : Nonempty (W ≃ₜ W') := by
  obtain ⟨g, hg, hr, -⟩ := h.2 ∅ isCompact_empty (empty_subset _)
  exact ⟨hg.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩

/-- An open set of a locally compact second countable space is exhausted by compact sets. -/
theorem exists_exhaustion [LocallyCompactSpace X] [SecondCountableTopology X] (hW : IsOpen W) :
    ∃ E : ℕ → Set X, (∀ k, IsCompact (E k) ∧ E k ⊆ W) ∧ Monotone E ∧ ∀ x ∈ W, ∃ k, x ∈ interior (E k) := by
  haveI : LocallyCompactSpace W := hW.locallyCompactSpace
  let K : CompactExhaustion W := default
  refine ⟨fun k => Subtype.val '' K k, fun k => ⟨(K.isCompact k).image continuous_subtype_val, by rintro _ ⟨x, -, rfl⟩; exact x.2⟩,
    fun i j h => image_mono (K.subset h), fun x hx => ?_⟩
  obtain ⟨k, hk⟩ := K.exists_mem ⟨x, hx⟩
  refine ⟨k + 1, ?_⟩
  have h1 : IsOpen (Subtype.val '' interior (K (k + 1)) : Set X) := hW.isOpenMap_subtype_val _ isOpen_interior
  exact interior_maximal (image_mono interior_subset) h1 ⟨⟨x, hx⟩, K.subset_interior_succ k hk, rfl⟩

/-- **`⪯` passes to increasing unions.** -/
theorem Sh.iUnion [LocallyCompactSpace X] [SecondCountableTopology X] {W : ℕ → Set X} (hWo : ∀ n, IsOpen (W n))
    (h : ∀ n, Sh (W n) (W (n + 1))) : Sh (W 0) (⋃ n, W n) := by
  classical
  have hWm : Monotone W := monotone_nat_of_le_succ fun n => (h n).1
  refine ⟨subset_iUnion W 0, fun C₀ hC₀ hCW => ?_⟩
  choose E hE hEm hEi using fun n => exists_exhaustion (hWo n)
  set D : ℕ → Set X := fun n => ⋃ j ∈ Iic n, E j n with hD
  have hDc : ∀ n, IsCompact (D n) := fun n => (finite_Iic n).isCompact_biUnion fun j _ => (hE j n).1
  have hDW : ∀ n, D n ⊆ W n := fun n => iUnion₂_subset fun j hj => (hE j n).2.trans (hWm hj)
  let P : ℕ → (W 0 → X) × Set X → Prop := fun n p => IsOpenEmbedding p.1 ∧ range p.1 = W n ∧ IsCompact p.2 ∧ p.2 ⊆ W 0
  have step : ∀ n (p : {p // P n p}), ∃ q : {q // P (n + 1) q}, p.1.2 ⊆ q.1.2 ∧ (∀ x : W 0, (x : X) ∈ p.1.2 → q.1.1 x = p.1.1 x) ∧
      E 0 (n + 1) ⊆ q.1.2 ∧ ∀ y ∈ D (n + 1), ∃ x : W 0, (x : X) ∈ q.1.2 ∧ q.1.1 x = y := by
    rintro n ⟨⟨g, C⟩, hg, hgr, hC, hCW⟩
    have hgr : range g = W n := hgr
    have hg : IsOpenEmbedding g := hg
    have hC : IsCompact C := hC
    have hCW : C ⊆ W 0 := hCW
    have hC' : IsCompact (g '' (Subtype.val ⁻¹' C)) := by
      refine IsCompact.image ?_ hg.continuous
      exact Subtype.isCompact_iff.2 (by rwa [Subtype.image_preimage_coe, inter_eq_right.2 hCW])
    obtain ⟨k, hk, hkr, hkC⟩ := (h n).2 _ hC' (by rintro _ ⟨x, -, rfl⟩; exact hgr ▸ mem_range_self x)
    have hm : ∀ x, g x ∈ W n := fun x => hgr ▸ mem_range_self x
    have h1 : IsOpenEmbedding fun x => (⟨g x, hm x⟩ : W n) := (hWo n).isOpenEmbedding_subtypeVal.of_comp _ hg
    set g' : W 0 → X := fun x => k ⟨g x, hm x⟩ with hg'
    have hg'e : IsOpenEmbedding g' := hk.comp h1
    have hg'r : range g' = W (n + 1) := by
      rw [← hkr]
      ext y
      constructor
      · rintro ⟨x, rfl⟩; exact mem_range_self _
      · rintro ⟨⟨z, hz⟩, rfl⟩
        obtain ⟨x, rfl⟩ : z ∈ range g := hgr ▸ hz
        exact ⟨x, rfl⟩
    have hpre : IsCompact (g' ⁻¹' D (n + 1)) := hg'e.toIsInducing.isCompact_preimage' (hDc _) (hg'r ▸ hDW _)
    refine ⟨⟨⟨g', C ∪ E 0 (n + 1) ∪ Subtype.val '' (g' ⁻¹' D (n + 1))⟩, hg'e, hg'r,
      (hC.union (hE 0 _).1).union (hpre.image continuous_subtype_val), ?_⟩, ?_, ?_, ?_, ?_⟩
    · exact union_subset (union_subset hCW (hE 0 _).2) (by rintro _ ⟨x, -, rfl⟩; exact x.2)
    · exact fun x hx => Or.inl (Or.inl hx)
    · exact fun x hx => hkC ⟨g x, hm x⟩ ⟨x, hx, rfl⟩
    · exact fun x hx => Or.inl (Or.inr hx)
    · intro y hy
      obtain ⟨x, rfl⟩ : y ∈ range g' := hg'r ▸ hDW _ hy
      exact ⟨x, Or.inr ⟨x, hy, rfl⟩, rfl⟩
  choose nx h1 h2 h3 h4 using step
  let s : (n : ℕ) → {p // P n p} := fun n => Nat.rec ⟨(Subtype.val, C₀), (hWo 0).isOpenEmbedding_subtypeVal, Subtype.range_val, hC₀, hCW⟩
    (fun n p => nx n p) n
  have hs : ∀ n, s (n + 1) = nx n (s n) := fun n => rfl
  have hCm : Monotone fun n => (s n).1.2 := monotone_nat_of_le_succ fun n => by rw [hs]; exact h1 n (s n)
  have hgm : ∀ n m, n ≤ m → ∀ x : W 0, (x : X) ∈ (s n).1.2 → (s m).1.1 x = (s n).1.1 x := by
    intro n m hnm x hx
    induction m, hnm using Nat.le_induction with
    | base => rfl
    | succ m hm ih => rw [hs, h2 m (s m) x (hCm hm hx), ih]
  have hEs : ∀ x : W 0, ∃ k, (x : X) ∈ interior (s k).1.2 := fun x => by
    obtain ⟨k, hk⟩ := hEi 0 x x.2
    refine ⟨k + 1, interior_mono ?_ hk⟩
    rw [hs]
    exact (hEm 0 k.le_succ).trans (h3 k (s k))
  choose N hN using hEs
  set G : W 0 → X := fun x => (s (N x)).1.1 x with hG
  have hGe : ∀ (k) (x : W 0), (x : X) ∈ (s k).1.2 → G x = (s k).1.1 x := fun k x hx => by
    rcases le_total k (N x) with h | h
    · exact hgm k _ h x hx
    · exact (hgm _ k h x (interior_subset (hN x))).symm
  have hGn : ∀ x : W 0, G =ᶠ[𝓝 x] (s (N x)).1.1 := fun x => by
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds (hN x))] with y hy
    exact hGe _ y (interior_subset hy)
  refine ⟨G, .of_continuous_injective_isOpenMap ?_ ?_ ?_, ?_, fun x hx => hGe 0 x hx⟩
  · exact continuous_iff_continuousAt.2 fun x => (s (N x)).2.1.continuous.continuousAt.congr (hGn x).symm
  · intro x y hxy
    have hx := interior_subset (hN x)
    have hy := interior_subset (hN y)
    have e1 := hGe (max (N x) (N y)) x (hCm (le_max_left _ _) hx)
    have e2 := hGe (max (N x) (N y)) y (hCm (le_max_right _ _) hy)
    rw [e1, e2] at hxy
    exact (s _).2.1.injective hxy
  · refine isOpenMap_iff_nhds_le.2 fun x => ?_
    rw [Filter.map_congr (hGn x), (hGn x).self_of_nhds]
    exact (s (N x)).2.1.isOpenMap.nhds_le x
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact mem_iUnion.2 ⟨N x, (s (N x)).2.2.1 ▸ mem_range_self x⟩
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.1 hy
      obtain ⟨k, hk⟩ := hEi n y hn
      have : y ∈ D (max n k + 1) := mem_iUnion₂.2 ⟨n, (le_max_left n k).trans (Nat.le_succ _),
        hEm n ((le_max_right n k).trans (Nat.le_succ _)) (interior_subset hk)⟩
      obtain ⟨x, hx, rfl⟩ := h4 _ (s (max n k)) y this
      exact ⟨x, by rw [hGe (max n k + 1) x (by rw [hs]; exact hx), hs]⟩

/-- **A maximal open set for `⪯`**, in a class of sets stable under unions. -/
theorem exists_maximal_sh [LocallyCompactSpace X] [SecondCountableTopology X] {F : Set X → Prop}
    (hF : ∀ S : Set (Set X), (∀ W ∈ S, F W) → F (⋃₀ S)) {W₀ : Set X} (h0 : IsOpen W₀) (hF0 : F W₀) :
    ∃ W, Sh W₀ W ∧ IsOpen W ∧ F W ∧ ∀ W', Sh W W' → IsOpen W' → F W' → W' ⊆ W := by
  classical
  let α := {W : Set X // IsOpen W ∧ F W ∧ Sh W₀ W}
  have hch : ∀ c : Set α, IsChain (fun a b : α => Sh a.1 b.1) c → ∃ ub : α, ∀ a ∈ c, Sh a.1 ub.1 := by
    intro c hc
    rcases c.eq_empty_or_nonempty with rfl | ⟨w₀, hw₀⟩
    · exact ⟨⟨W₀, h0, hF0, .refl h0⟩, fun a ha => ha.elim⟩
    set S : Set (Set X) := Subtype.val '' c with hS
    have hSo : ∀ W ∈ S, IsOpen W := by rintro _ ⟨a, -, rfl⟩; exact a.2.1
    have hSF : ∀ W ∈ S, F W := by rintro _ ⟨a, -, rfl⟩; exact a.2.2.1
    have key : ∀ a ∈ c, Sh a.1 (⋃₀ S) := by
      intro a ha
      obtain ⟨T, hTc, hTS, hTU⟩ := TopologicalSpace.isOpen_sUnion_countable S hSo
      obtain ⟨f, hf⟩ := (hTc.insert a.1).exists_eq_range (insert_nonempty _ _)
      have hfc : ∀ n, ∃ b ∈ c, b.1 = f n := fun n => by
        have : f n ∈ insert a.1 T := hf ▸ mem_range_self n
        rcases this with h | h
        · exact ⟨a, ha, h.symm⟩
        · obtain ⟨b, hb, h⟩ := hTS h; exact ⟨b, hb, h⟩
      choose b hbc hbf using hfc
      let m : ℕ → c := fun n => Nat.rec ⟨a, ha⟩ (fun n p => if Sh p.1.1 (b n).1 then ⟨b n, hbc n⟩ else p) n
      have hms : ∀ n, m (n + 1) = if Sh (m n).1.1 (b n).1 then ⟨b n, hbc n⟩ else m n := fun n => rfl
      have hstep : ∀ n, Sh (m n).1.1 (m (n + 1)).1.1 ∧ f n ⊆ (m (n + 1)).1.1 := fun n => by
        rw [hms]
        split_ifs with h
        · exact ⟨h, (hbf n).symm.subset⟩
        · refine ⟨.refl (m n).1.2.1, ?_⟩
          rw [← hbf]
          by_cases he : (m n).1 = b n
          · exact absurd (he ▸ .refl (m n).1.2.1) h
          · exact ((hc (m n).2 (hbc n) he).resolve_left h).1
      have h1 := Sh.iUnion (W := fun n => (m n).1.1) (fun n => (m n).1.2.1) fun n => (hstep n).1
      have h2 : ⋃ n, (m n).1.1 = ⋃₀ S := by
        refine Subset.antisymm (iUnion_subset fun n => subset_sUnion_of_mem (mem_image_of_mem _ (m n).2)) ?_
        rw [← hTU]
        refine sUnion_subset fun t ht => ?_
        obtain ⟨n, rfl⟩ : t ∈ range f := hf ▸ mem_insert_of_mem _ ht
        exact (hstep n).2.trans (subset_iUnion (fun n => (m n).1.1) (n + 1))
      rwa [h2] at h1
    exact ⟨⟨⋃₀ S, isOpen_sUnion hSo, hF S hSF, w₀.2.2.2.trans (key w₀ hw₀)⟩, key⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded hch fun h h' => h.trans h'
  exact ⟨m.1, m.2.2.2, m.2.1, m.2.2.1, fun W' h h1 h2 => (hm ⟨W', h1, h2, m.2.2.2.trans h⟩ h).1⟩

end Shift


section ShiftChart

variable {X : Type*} [TopologicalSpace X] {W W' : Set X} {a₀ a₁ c₀ c₁ b β : ℝ}

/-- A chart reads `W ∩ e.symm '' R` as `R ∩ (e.target ∩ e.symm ⁻¹' W)`. -/
theorem exists_read (e : OpenPartialHomeomorph X (ℝ × ℝ)) {R : Set (ℝ × ℝ)} (hR : R ⊆ e.target) (W : Set X) :
    ∃ r : (W ∩ e.symm '' R : Set X) ≃ₜ (R ∩ (e.target ∩ e.symm ⁻¹' W) : Set (ℝ × ℝ)),
      (∀ p : (W ∩ e.symm '' R : Set X), (r p : ℝ × ℝ) = e p) ∧ ∀ p, (r.symm p : X) = e.symm p := by
  have h1 : ∀ p ∈ W ∩ e.symm '' R, p ∈ e.source ∧ e p ∈ R ∩ (e.target ∩ e.symm ⁻¹' W) := by
    rintro _ ⟨hW, q, hq, rfl⟩
    have h := hR hq
    refine ⟨e.map_target h, ?_, ?_, ?_⟩
    · rwa [e.right_inv h]
    · rwa [e.right_inv h]
    · rw [mem_preimage, e.right_inv h]; exact hW
  have h2 : ∀ q ∈ R ∩ (e.target ∩ e.symm ⁻¹' W), e.symm q ∈ W ∩ e.symm '' R := fun q hq => ⟨hq.2.2, q, hq.1, rfl⟩
  refine ⟨⟨⟨fun p => ⟨e p, (h1 p p.2).2⟩, fun q => ⟨e.symm q, h2 q q.2⟩, fun p => Subtype.ext (e.left_inv (h1 p p.2).1),
    fun q => Subtype.ext (e.right_inv q.2.2.1)⟩, ?_, ?_⟩, fun p => rfl, fun q => rfl⟩
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 (e.continuousOn.mono fun p hp => (h1 p hp).1)) _
  · exact Continuous.subtype_mk (continuousOn_iff_continuous_restrict.1 (e.continuousOn_symm.mono fun q hq => hq.2.1)) _

/-- **`W ⪯ W'` from one chart**: `W' ∖ W` is in a rectangle, away from its sides, where `W` and `W'` contain the top side, the points
above theirs, and `W'` does not meet the bottom side. -/
theorem sh_of_chart [T2Space X] (e : OpenPartialHomeomorph X (ℝ × ℝ)) (h0 : a₀ < c₀) (h1 : c₁ < a₁) (hc : c₀ ≤ c₁) (hbβ : b < β)
    (hR : Icc a₀ a₁ ×ˢ Icc b β ⊆ e.target) (hW : IsOpen W) (hW' : IsOpen W') (hWW : W ⊆ W')
    (hd : ∀ p ∈ W', p ∉ W → p ∈ e.source ∧ (e p).1 ∈ Icc c₀ c₁ ∧ (e p).2 ∈ Ioo b β)
    (htop : ∀ x ∈ Icc a₀ a₁, e.symm (x, β) ∈ W) (hbot : ∀ x ∈ Icc a₀ a₁, e.symm (x, b) ∉ W')
    (hup : ∀ x ∈ Icc a₀ a₁, ∀ y y', b ≤ y → e.symm (x, y) ∈ W → y ≤ y' → y' ≤ β → e.symm (x, y') ∈ W)
    (hup' : ∀ x ∈ Icc a₀ a₁, ∀ y y', b ≤ y → e.symm (x, y) ∈ W' → y ≤ y' → y' ≤ β → e.symm (x, y') ∈ W') : Sh W W' := by
  refine ⟨hWW, fun C hC hCW => ?_⟩
  set R : Set (ℝ × ℝ) := Icc a₀ a₁ ×ˢ Icc b β with hRdef
  have hRc : IsCompact R := isCompact_Icc.prod isCompact_Icc
  have hOo : ∀ {V : Set X}, IsOpen V → IsOpen (e.target ∩ e.symm ⁻¹' V) := fun hV => e.isOpen_inter_preimage_symm hV
  have hRt : ∀ {x y}, x ∈ Icc a₀ a₁ → b ≤ y → y ≤ β → (x, y) ∈ e.target := fun hx h h' => hR ⟨hx, h, h'⟩
  set K : Set X := e.symm '' R with hK
  have hKc : IsClosed K := (hRc.image_of_continuousOn (e.continuousOn_symm.mono hR)).isClosed
  set I : Set X := e.symm '' (Ioo a₀ a₁ ×ˢ Ioo b β) with hI
  have hIR : Ioo a₀ a₁ ×ˢ Ioo b β ⊆ R := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hIo : IsOpen I := e.symm.isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hIR.trans hR)
  -- the compact set in the plane
  have hC' : IsCompact (R ∩ e.symm ⁻¹' C) :=
    hRc.of_isClosed_subset ((e.continuousOn_symm.mono hR).preimage_isClosed_of_isClosed hRc.isClosed hC.isClosed) inter_subset_left
  obtain ⟨Θ, hΘ⟩ := exists_vertical (a₀ := a₀) (a₁ := a₁) (b := b) (β := β) (O := e.target ∩ e.symm ⁻¹' W) (O' := e.target ∩ e.symm ⁻¹' W')
    h0 h1 hc hbβ.le (hOo hW) (hOo hW') (fun x hx => ⟨hRt hx hbβ.le le_rfl, htop x hx⟩) (fun x hx h => hbot x hx h.2)
    (fun x hx y y' hy h hyy hy' => ⟨hRt hx (hy.trans hyy) hy', hup x hx y y' hy h.2 hyy hy'⟩)
    (fun x hx y y' hy h hyy hy' => ⟨hRt hx (hy.trans hyy) hy', hup' x hx y y' hy h.2 hyy hy'⟩)
    (fun p hp => ⟨hp.2.1, hWW hp.2.2⟩)
    (fun p hp hx => ⟨hp.2.1, by
      by_contra hn
      have := (hd _ hp.2.2 hn).2.1
      rw [e.right_inv hp.2.1] at this
      exact hx this⟩) hC' (fun p hp => ⟨hp.1, hR hp.1, hCW hp.2⟩)
  obtain ⟨r, hr, -⟩ := exists_read e hR W
  obtain ⟨r', hr', hrs'⟩ := exists_read e hR W'
  have hfix : ∀ p : (W ∩ K : Set X), ((r p : ℝ × ℝ) ∈ R ∩ e.symm ⁻¹' C ∨ (r p : ℝ × ℝ).1 = a₀ ∨ (r p : ℝ × ℝ).1 = a₁ ∨ (r p : ℝ × ℝ).2 = β) →
      (((r.trans Θ).trans r'.symm) p : X) = p := by
    intro p hp
    obtain ⟨_, hpW, q, hq, rfl⟩ := p
    show (r'.symm (Θ (r _)) : X) = _
    rw [hrs', hΘ _ hp, hr]
    exact e.left_inv (e.map_target (hR hq))
  have hside : ∀ q ∈ R, e.symm q ∉ I → q.1 = a₀ ∨ q.1 = a₁ ∨ q.2 = b ∨ q.2 = β := by
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, hy1, hy2⟩ hq
    by_contra hn
    push Not at hn
    exact hq ⟨(x, y), ⟨⟨lt_of_le_of_ne hx1 (Ne.symm hn.1), lt_of_le_of_ne hx2 hn.2.1⟩, lt_of_le_of_ne hy1 (Ne.symm hn.2.2.1),
      lt_of_le_of_ne hy2 hn.2.2.2⟩, rfl⟩
  obtain ⟨g, hg1, hg2⟩ := exists_glue (W := W) (W' := W') hKc hIo (image_mono hIR) (fun x hx => ⟨fun h => hWW h, fun h => by
      by_contra hn
      obtain ⟨h3, h4, h5⟩ := hd x h hn
      exact hx ⟨e x, ⟨⟨by linarith [h4.1], by linarith [h4.2]⟩, h5⟩, e.left_inv h3⟩⟩) ((r.trans Θ).trans r'.symm) (fun p hp => by
    obtain ⟨_, hpW, q, hq, rfl⟩ := p
    have h3 : (r ⟨e.symm q, hpW, q, hq, rfl⟩ : ℝ × ℝ) = q := (hr _).trans (e.right_inv (hR hq))
    refine hfix _ ?_
    rw [h3]
    rcases hside q hq hp with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exfalso
      have : q = (q.1, b) := Prod.ext rfl h
      rw [this] at hpW
      exact hbot q.1 hq.1 (hWW hpW)
    · exact Or.inr (Or.inr (Or.inr h)))
  refine ⟨Subtype.val ∘ g, hW'.isOpenEmbedding_subtypeVal.comp g.isOpenEmbedding, ?_, fun x hx => ?_⟩
  · rw [range_comp, g.surjective.range_eq, image_univ, Subtype.range_val]
  · by_cases hxK : (x : X) ∈ K
    · show (g x : X) = x
      rw [show g x = g ⟨x, x.2⟩ from rfl, hg1 x x.2 hxK]
      obtain ⟨q, hq, hqx⟩ := id hxK
      refine hfix ⟨x, x.2, hxK⟩ (Or.inl ?_)
      rw [hr]
      show e x ∈ _
      rw [← hqx, e.right_inv (hR hq)]
      exact ⟨hq, show e.symm q ∈ C by rw [hqx]; exact hx⟩
    · exact hg2 x x.2 hxK

end ShiftChart


/-! ## 3. Surfaces with two transverse oriented foliations -/

section Grid

variable {X : Type*} [TopologicalSpace X]

/-- **An atlas by squares that preserves two orders**: charts onto `]−1, 1[²`, arbitrarily small, whose changes preserve locally the order of
the first coordinates and that of the second ones. The lines `{second = const}` and `{first = const}` are two oriented foliations. -/
structure Grid (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) : Prop where
  small : ∀ x, ∀ V ∈ 𝓝 x, ∃ B ∈ 𝓑, x ∈ B.source ∧ B.source ⊆ V
  target : ∀ B ∈ 𝓑, B.target = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1
  fst : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∀ q ∈ B.source, q ∈ B'.source → ∀ᶠ p in 𝓝 (q, q), (B p.1).1 ≤ (B p.2).1 → (B' p.1).1 ≤ (B' p.2).1
  snd : ∀ B ∈ 𝓑, ∀ B' ∈ 𝓑, ∀ q ∈ B.source, q ∈ B'.source → ∀ᶠ p in 𝓝 (q, q), (B p.1).2 ≤ (B p.2).2 → (B' p.1).2 ≤ (B' p.2).2

/-- One causal step: two points of one square, in the order of both coordinates. -/
def Step (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (x y : X) : Prop :=
  ∃ B ∈ 𝓑, x ∈ B.source ∧ y ∈ B.source ∧ (B x).1 ≤ (B y).1 ∧ (B x).2 ≤ (B y).2

/-- The causal relation, generated by the steps. -/
def J (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) : X → X → Prop := Relation.ReflTransGen (Step 𝓑)

/-- Future sets. -/
def Fut (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (W : Set X) : Prop := ∀ x ∈ W, ∀ y, Step 𝓑 x y → y ∈ W

/-- Past sets. -/
def Past (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (P : Set X) : Prop := ∀ y ∈ P, ∀ x, Step 𝓑 x y → x ∈ P

/-- **No closed time-like curve**: `x` strictly before `y` in a square, for both coordinates, is not after `y`. -/
def Chrono (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) : Prop :=
  ∀ B ∈ 𝓑, ∀ x ∈ B.source, ∀ y ∈ B.source, (B x).1 < (B y).1 → (B x).2 < (B y).2 → ¬ J 𝓑 y x

variable {𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))} {B : OpenPartialHomeomorph X (ℝ × ℝ)} {W V P D : Set X} {x y z p q : X}

theorem Fut.of_J (hW : Fut 𝓑 W) (hx : x ∈ W) (h : J 𝓑 x y) : y ∈ W := by
  induction h with
  | refl => exact hx
  | tail _ h ih => exact hW _ ih _ h

theorem Grid.mem_target (G : Grid 𝓑) (hB : B ∈ 𝓑) {a b : ℝ} : (a, b) ∈ B.target ↔ (-1 < a ∧ a < 1) ∧ -1 < b ∧ b < 1 := by
  rw [G.target B hB]; exact Iff.rfl

theorem Grid.mem_of (G : Grid 𝓑) (hB : B ∈ 𝓑) (hx : x ∈ B.source) : (-1 < (B x).1 ∧ (B x).1 < 1) ∧ -1 < (B x).2 ∧ (B x).2 < 1 :=
  (G.mem_target hB).1 (B.map_source hx)

theorem read_pt {a b : ℝ} (h : (a, b) ∈ B.target) : B.symm (a, b) ∈ B.source ∧ (B (B.symm (a, b))).1 = a ∧ (B (B.symm (a, b))).2 = b := by
  refine ⟨B.map_target h, ?_, ?_⟩ <;> rw [B.right_inv h]

theorem pt_read (hx : x ∈ B.source) : B.symm ((B x).1, (B x).2) = x := B.left_inv hx

/-- The points of the square near `x` are in a given neighbourhood. -/
theorem exists_near (B : OpenPartialHomeomorph X (ℝ × ℝ)) (hx : x ∈ B.source) {N : Set X} (hN : N ∈ 𝓝 x) :
    ∃ δ > 0, ∀ a b : ℝ, |a - (B x).1| < δ → |b - (B x).2| < δ → (a, b) ∈ B.target ∧ B.symm (a, b) ∈ N := by
  have h1 : B.target ∩ B.symm ⁻¹' N ∈ 𝓝 (B x) := inter_mem (B.open_target.mem_nhds (B.map_source hx))
    ((B.continuousAt_symm (B.map_source hx)).preimage_mem_nhds (by rwa [B.left_inv hx]))
  obtain ⟨δ, hδ, h⟩ := Metric.mem_nhds_iff.1 h1
  exact ⟨δ, hδ, fun a b ha hb => h (by rw [Metric.mem_ball, Prod.dist_eq]; exact max_lt ha hb)⟩

theorem above_mem_nhds (hx : x ∈ B.source) {a b : ℝ} (h1 : a < (B x).1) (h2 : b < (B x).2) :
    ∀ᶠ z in 𝓝 x, z ∈ B.source ∧ a < (B z).1 ∧ b < (B z).2 := by
  have hc := B.continuousAt hx
  filter_upwards [B.open_source.mem_nhds hx, (continuousAt_fst.comp hc).eventually (lt_mem_nhds h1),
    (continuousAt_snd.comp hc).eventually (lt_mem_nhds h2)] with z h3 h4 h5 using ⟨h3, h4, h5⟩

theorem below_mem_nhds (hx : x ∈ B.source) {a b : ℝ} (h1 : (B x).1 < a) (h2 : (B x).2 < b) :
    ∀ᶠ z in 𝓝 x, z ∈ B.source ∧ (B z).1 < a ∧ (B z).2 < b := by
  have hc := B.continuousAt hx
  filter_upwards [B.open_source.mem_nhds hx, (continuousAt_fst.comp hc).eventually (gt_mem_nhds h1),
    (continuousAt_snd.comp hc).eventually (gt_mem_nhds h2)] with z h3 h4 h5 using ⟨h3, h4, h5⟩

/-- A point after a point of the closure of a future set, strictly for both coordinates, is in the set. -/
theorem Fut.strict_above (hW : Fut 𝓑 W) (hB : B ∈ 𝓑) (hp : p ∈ B.source) (hpW : p ∈ closure W) (hy : y ∈ B.source)
    (h1 : (B p).1 < (B y).1) (h2 : (B p).2 < (B y).2) : y ∈ W := by
  obtain ⟨z, ⟨hz, h3, h4⟩, hzW⟩ := mem_closure_iff_nhds.1 hpW _ (below_mem_nhds hp h1 h2)
  exact hW z hzW y ⟨B, hB, hz, hy, h3.le, h4.le⟩

theorem Past.strict_below (hP : Past 𝓑 P) (hB : B ∈ 𝓑) (hp : p ∈ B.source) (hpP : p ∈ closure P) (hy : y ∈ B.source)
    (h1 : (B y).1 < (B p).1) (h2 : (B y).2 < (B p).2) : y ∈ P := by
  obtain ⟨z, ⟨hz, h3, h4⟩, hzP⟩ := mem_closure_iff_nhds.1 hpP _ (above_mem_nhds hp h1 h2)
  exact hP z hzP y ⟨B, hB, hy, hz, h3.le, h4.le⟩

/-- The interior of a future set is a future set. -/
theorem Fut.interior (hV : Fut 𝓑 V) : Fut 𝓑 (interior V) := by
  rintro x hx y ⟨B, hB, hxB, hyB, h1, h2⟩
  obtain ⟨δ, hδ, h⟩ := exists_near B hxB (mem_interior_iff_mem_nhds.1 hx)
  obtain ⟨h3, h4⟩ := h ((B x).1 - δ / 2) ((B x).2 - δ / 2) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨h5, h6, h7⟩ := read_pt h3
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [above_mem_nhds (a := (B x).1 - δ / 2) (b := (B x).2 - δ / 2) hyB (by linarith) (by linarith)] with z hz
  exact hV _ h4 z ⟨B, hB, h5, hz.1, by rw [h6]; exact hz.2.1.le, by rw [h7]; exact hz.2.2.le⟩

/-- The closure of a past set is a past set. -/
theorem Past.closure (hP : Past 𝓑 P) : Past 𝓑 (closure P) := by
  rintro y hy x ⟨B, hB, hxB, hyB, h1, h2⟩
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  obtain ⟨δ, hδ, h⟩ := exists_near B hxB hN
  obtain ⟨h3, h4⟩ := h ((B x).1 - δ / 2) ((B x).2 - δ / 2) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨h5, h6, h7⟩ := read_pt h3
  exact ⟨_, h4, hP.strict_below hB hyB hy h5 (by rw [h6]; linarith) (by rw [h7]; linarith)⟩

theorem fut_J (x : X) : Fut 𝓑 {y | J 𝓑 x y} := fun _ hy _ h => hy.tail h
theorem past_J (x : X) : Past 𝓑 {y | J 𝓑 y x} := fun _ hy _ h => hy.head h

/-- **Where a monotone segment of a square leaves an open set.** -/
theorem Grid.exit (G : Grid 𝓑) (hB : B ∈ 𝓑) (hx : x ∈ B.source) (hy : y ∈ B.source) (h1 : (B x).1 ≤ (B y).1) (h2 : (B x).2 ≤ (B y).2)
    (hW : IsOpen W) (hxW : x ∈ W) (hyW : y ∉ W) : ∃ q ∈ B.source, q ∉ W ∧ (B q).1 ≤ (B y).1 ∧ (B q).2 ≤ (B y).2 ∧
      ∃ᶠ z in 𝓝 q, z ∈ W ∧ z ∈ B.source ∧ ((B x).1 ≤ (B z).1 ∧ (B x).2 ≤ (B z).2) ∧ (B z).1 ≤ (B q).1 ∧ (B z).2 ≤ (B q).2 := by
  have hxt := G.mem_of hB hx
  have hyt := G.mem_of hB hy
  set γ : ℝ → ℝ × ℝ := fun t => ((B x).1 + t * ((B y).1 - (B x).1), (B x).2 + t * ((B y).2 - (B x).2)) with hγ
  have hγc : Continuous γ := by fun_prop
  have hγt : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ B.target := fun t ht => (G.mem_target hB).2 (by
    have e1 : 0 ≤ (B y).1 - (B x).1 := by linarith
    have e2 : 0 ≤ (B y).2 - (B x).2 := by linarith
    have e3 := mul_nonneg ht.1 e1
    have e4 := mul_nonneg ht.1 e2
    have e5 := mul_nonneg (sub_nonneg.2 ht.2) e1
    have e6 := mul_nonneg (sub_nonneg.2 ht.2) e2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith)
  have hmono : ∀ s t, s ≤ t → (γ s).1 ≤ (γ t).1 ∧ (γ s).2 ≤ (γ t).2 := fun s t hst => by
    constructor
    · show _ + s * _ ≤ _ + t * _
      have := mul_le_mul_of_nonneg_right hst (show 0 ≤ (B y).1 - (B x).1 by linarith)
      linarith
    · show _ + s * _ ≤ _ + t * _
      have := mul_le_mul_of_nonneg_right hst (show 0 ≤ (B y).2 - (B x).2 by linarith)
      linarith
  have hγ0 : γ 0 = B x := by simp [hγ]
  have hγ1 : γ 1 = B y := by simp [hγ]
  have hcs : ContinuousOn (fun t => B.symm (γ t)) (Icc 0 1) := B.continuousOn_symm.comp hγc.continuousOn hγt
  set T := {t | t ∈ Icc (0 : ℝ) 1 ∧ B.symm (γ t) ∉ W} with hT
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset (hcs.preimage_isClosed_of_isClosed isClosed_Icc hW.isClosed_compl) fun t ht => ht.1
  obtain ⟨t, ⟨ht, htW⟩, hmin⟩ := hTc.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hγ1, B.left_inv hy]; exact hyW⟩
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 fun h => htW (by rw [← h, hγ0, B.left_inv hx]; exact hxW)
  have hr : ∀ s ∈ Icc (0 : ℝ) 1, B.symm (γ s) ∈ B.source ∧ B (B.symm (γ s)) = γ s := fun s hs => ⟨B.map_target (hγt s hs), B.right_inv (hγt s hs)⟩
  refine ⟨B.symm (γ t), (hr t ht).1, htW, ?_, ?_, ?_⟩
  · rw [(hr t ht).2, ← hγ1]; exact (hmono t 1 ht.2).1
  · rw [(hr t ht).2, ← hγ1]; exact (hmono t 1 ht.2).2
  · have hl : Tendsto (fun s => B.symm (γ s)) (𝓝[<] t) (𝓝 (B.symm (γ t))) :=
      ((hcs t ht).mono_left (nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht0)] with s h3 h4
        exact ⟨h4.le, (le_of_lt h3).trans ht.2⟩)))
    refine hl.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht0)] with s h3 h4
    have hs : s ∈ Icc (0 : ℝ) 1 := ⟨h4.le, (le_of_lt h3).trans ht.2⟩
    refine ⟨by_contra fun h => absurd (hmin ⟨hs, h⟩) (not_le.2 h3), (hr s hs).1, ?_, ?_⟩
    · rw [(hr s hs).2, ← hγ0]; exact hmono 0 s h4.le
    · rw [(hr s hs).2, (hr t ht).2]; exact hmono s t (le_of_lt h3)

/-- An open set `W ∪ D`, `W` a future set, is one if no limit of points of `D ∖ W` before it is outside. -/
theorem Grid.fut_union (G : Grid 𝓑) (hW : Fut 𝓑 W) (ho : IsOpen (W ∪ D))
    (h : ∀ B ∈ 𝓑, ∀ q ∈ B.source, q ∉ W ∪ D → ¬ ∃ᶠ z in 𝓝 q, (z ∈ D ∧ z ∉ W) ∧ z ∈ B.source ∧ (B z).1 ≤ (B q).1 ∧ (B z).2 ≤ (B q).2) :
    Fut 𝓑 (W ∪ D) := by
  rintro x hx y ⟨B, hB, hxB, hyB, h1, h2⟩
  by_contra hy
  obtain ⟨q, hq, hqW, -, -, hf⟩ := G.exit hB hxB hyB h1 h2 ho hx hy
  refine h B hB q hq hqW (hf.mono fun z ⟨h3, h4, _, h5⟩ => ⟨?_, h4, h5⟩)
  have hzW : z ∉ W := fun h6 => hqW (Or.inl (hW z h6 q ⟨B, hB, h4, hq, h5.1, h5.2⟩))
  exact ⟨h3.resolve_left hzW, hzW⟩

/-- The comparison of two squares at `q`, for the pairs `(z, q)`. -/
theorem Grid.compare (G : Grid 𝓑) {B' : OpenPartialHomeomorph X (ℝ × ℝ)} (hB : B ∈ 𝓑) (hB' : B' ∈ 𝓑) (hq : q ∈ B.source) (hq' : q ∈ B'.source) :
    ∀ᶠ z in 𝓝 q, ((B z).1 ≤ (B q).1 → (B' z).1 ≤ (B' q).1) ∧ ((B z).2 ≤ (B q).2 → (B' z).2 ≤ (B' q).2) ∧
      ((B q).1 ≤ (B z).1 → (B' q).1 ≤ (B' z).1) ∧ ((B q).2 ≤ (B z).2 → (B' q).2 ≤ (B' z).2) := by
  have h1 : Tendsto (fun z : X => (z, q)) (𝓝 q) (𝓝 (q, q)) := (Continuous.prodMk_left q).tendsto q
  have h2 : Tendsto (fun z : X => (q, z)) (𝓝 q) (𝓝 (q, q)) := (Continuous.prodMk_right q).tendsto q
  filter_upwards [h1.eventually (G.fst B hB B' hB' q hq hq'), h1.eventually (G.snd B hB B' hB' q hq hq'),
    h2.eventually (G.fst B hB B' hB' q hq hq'), h2.eventually (G.snd B hB B' hB' q hq hq')] with z h3 h4 h5 h6
  exact ⟨h3, h4, h5, h6⟩

/-- **A future open set which is maximal for `⪯`.** -/
structure Maxi (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (W : Set X) : Prop where
  isOpen : IsOpen W
  fut : Fut 𝓑 W
  max : ∀ W', Sh W W' → IsOpen W' → Fut 𝓑 W' → W' ⊆ W

/-- The change of coordinates `(s, h) ↦ (s − h, s + h)`. -/
def tilt : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun p := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp <;> ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- **At a frontier point of a maximal set, one of the two half-plaques of the future is in the frontier**, read in a square. -/
theorem Maxi.false_of_both [T2Space X] (M : Maxi 𝓑 W) (G : Grid 𝓑) (hB : B ∈ 𝓑) (hp : p ∈ B.source) (hpW : p ∉ W) (hpc : p ∈ closure W)
    (h : ∀ r > 0, (∃ w ∈ W, w ∈ B.source ∧ (B p).1 < (B w).1 ∧ (B w).1 < (B p).1 + r ∧ (B w).2 < (B p).2) ∧
      ∃ w ∈ W, w ∈ B.source ∧ (B p).2 < (B w).2 ∧ (B w).2 < (B p).2 + r ∧ (B w).1 < (B p).1) : False := by
  obtain ⟨r', hr', hr0⟩ := exists_near B hp univ_mem
  obtain ⟨r, hr, hrt⟩ : ∃ r > 0, ∀ a b : ℝ, |a - (B p).1| < 4 * r → |b - (B p).2| < 4 * r → (a, b) ∈ B.target :=
    ⟨r' / 4, by linarith, fun a b ha hb => (hr0 a b (by linarith) (by linarith)).1⟩
  obtain ⟨⟨w₁, hw₁, hw₁B, h1, h2, h3⟩, w₂, hw₂, hw₂B, h4, h5, h6⟩ := h r hr
  set s₀ := (B p).1
  set h₀ := (B p).2
  obtain ⟨ε, hε, hε1, hε2, hε3⟩ : ∃ ε > 0, ε < r / 2 ∧ ε ≤ h₀ - (B w₁).2 ∧ ε ≤ s₀ - (B w₂).1 :=
    ⟨min (r / 4) (min (h₀ - (B w₁).2) (s₀ - (B w₂).1)), lt_min (by linarith) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  set D : Set X := B.source ∩ B ⁻¹' (Ioi (s₀ - ε) ×ˢ Ioi (h₀ - ε)) with hD
  have hDo : IsOpen D := B.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_Ioi)
  have hDW : ∀ z ∈ D, z ∉ W → (B z).1 < s₀ + r ∧ (B z).2 < h₀ + r := by
    intro z ⟨hz, hz1, hz2⟩ hzW
    have hz1 : s₀ - ε < (B z).1 := hz1
    have hz2 : h₀ - ε < (B z).2 := hz2
    constructor
    · by_contra hn
      exact hzW (M.fut w₁ hw₁ z ⟨B, hB, hw₁B, hz, by linarith, by linarith⟩)
    · by_contra hn
      exact hzW (M.fut w₂ hw₂ z ⟨B, hB, hw₂B, hz, by linarith, by linarith⟩)
  have hWo : IsOpen (W ∪ D) := M.isOpen.union hDo
  have hpD : p ∈ D := ⟨hp, show s₀ - ε < s₀ by linarith, show h₀ - ε < h₀ by linarith⟩
  -- it is a future set
  have hfut : Fut 𝓑 (W ∪ D) := by
    refine G.fut_union M.fut hWo fun B' hB' q hq hqW hf => ?_
    have hQ : IsCompact (B.symm '' (Icc (s₀ - ε) (s₀ + r) ×ˢ Icc (h₀ - ε) (h₀ + r))) := by
      refine (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (B.continuousOn_symm.mono ?_)
      rintro ⟨a, b⟩ ⟨⟨ha, ha'⟩, hb, hb'⟩
      exact hrt a b (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
    have hqQ : q ∈ B.symm '' (Icc (s₀ - ε) (s₀ + r) ×ˢ Icc (h₀ - ε) (h₀ + r)) := by
      refine hQ.isClosed.mem_of_frequently_of_tendsto (hf.mono fun z hz => ?_) tendsto_id
      obtain ⟨h7, h8⟩ := hDW z hz.1.1 hz.1.2
      exact ⟨B z, ⟨⟨le_of_lt hz.1.1.2.1, h7.le⟩, le_of_lt hz.1.1.2.2, h8.le⟩, B.left_inv hz.1.1.1⟩
    have hqB : q ∈ B.source := by
      obtain ⟨⟨a, b⟩, ⟨⟨ha, ha'⟩, hb, hb'⟩, rfl⟩ := hqQ
      exact B.map_target (hrt a b (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith))
    obtain ⟨z, hz, h7, h8, -⟩ := (hf.and_eventually (G.compare hB' hB hq hqB)).exists
    exact hqW (Or.inr ⟨hqB, lt_of_lt_of_le hz.1.1.2.1 (h7 hz.2.2.1), lt_of_lt_of_le hz.1.1.2.2 (h8 hz.2.2.2)⟩)
  -- it is obtained by a push along the lines `s − h = const`
  set e : OpenPartialHomeomorph X (ℝ × ℝ) := B.transHomeomorph tilt with he
  have hes : ∀ x y : ℝ, e.symm (x, y) = B.symm ((x + y) / 2, (y - x) / 2) := fun x y => rfl
  have hin : ∀ {x y : ℝ}, x ∈ Icc (s₀ - h₀ - 2 * r) (s₀ - h₀ + 2 * r) → s₀ + h₀ - 3 * r ≤ y → y ≤ s₀ + h₀ + 3 * r →
      ((x + y) / 2, (y - x) / 2) ∈ B.target := fun {x y} hx hy hy' =>
    hrt _ _ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
  have hup : ∀ V : Set X, (∀ z ∈ V, z ∈ B.source → ∀ z' ∈ B.source, (B z).1 ≤ (B z').1 → (B z).2 ≤ (B z').2 → z' ∈ V) →
      ∀ x ∈ Icc (s₀ - h₀ - 2 * r) (s₀ - h₀ + 2 * r), ∀ y y', s₀ + h₀ - 3 * r ≤ y → e.symm (x, y) ∈ V → y ≤ y' → y' ≤ s₀ + h₀ + 3 * r →
        e.symm (x, y') ∈ V := by
    intro V hV x hx y y' hy hyV hyy hy'
    have h7 := read_pt (hin hx hy (hyy.trans hy'))
    have h8 := read_pt (hin hx (hy.trans hyy) hy')
    rw [hes] at hyV ⊢
    exact hV _ hyV h7.1 _ h8.1 (by rw [h7.2.1, h8.2.1]; linarith) (by rw [h7.2.2, h8.2.2]; linarith)
  have hsh : Sh W (W ∪ D) := by
    refine sh_of_chart e (a₀ := s₀ - h₀ - 2 * r) (a₁ := s₀ - h₀ + 2 * r) (c₀ := s₀ - h₀ - 3 * r / 2) (c₁ := s₀ - h₀ + 3 * r / 2)
      (b := s₀ + h₀ - 3 * r) (β := s₀ + h₀ + 3 * r) (by linarith) (by linarith) (by linarith) (by linarith) ?_ M.isOpen hWo subset_union_left ?_ ?_ ?_
      (hup W fun z hz hzB z' hz' h7 h8 => M.fut z hz z' ⟨B, hB, hzB, hz', h7, h8⟩)
      (hup _ fun z hz hzB z' hz' h7 h8 => hfut z hz z' ⟨B, hB, hzB, hz', h7, h8⟩)
    · rintro ⟨x, y⟩ ⟨hx, hy, hy'⟩
      exact hin hx hy hy'
    · intro z hz hzW
      have hzD := hz.resolve_left hzW
      obtain ⟨h7, h8⟩ := hDW z hzD hzW
      have h9 : s₀ - ε < (B z).1 := hzD.2.1
      have h10 : h₀ - ε < (B z).2 := hzD.2.2
      refine ⟨hzD.1, ⟨?_, ?_⟩, ?_, ?_⟩
      · show _ ≤ (B z).1 - (B z).2; linarith
      · show (B z).1 - (B z).2 ≤ _; linarith
      · show _ < (B z).1 + (B z).2; linarith
      · show (B z).1 + (B z).2 < _; linarith
    · intro x hx
      have h7 := read_pt (hin hx (by linarith) le_rfl)
      rw [hes]
      exact M.fut.strict_above hB hp hpc h7.1 (by rw [h7.2.1]; show s₀ < _; linarith [hx.1]) (by rw [h7.2.2]; show h₀ < _; linarith [hx.2])
    · intro x hx
      have h7 := read_pt (hin hx le_rfl (by linarith))
      rw [hes]
      rintro (h8 | h8)
      · exact hpW (M.fut _ h8 p ⟨B, hB, h7.1, hp, by rw [h7.2.1]; show _ ≤ s₀; linarith [hx.2], by rw [h7.2.2]; show _ ≤ h₀; linarith [hx.1]⟩)
      · have h9 : s₀ - ε < _ := h8.2.1
        rw [h7.2.1] at h9
        linarith [hx.2]
  exact hpW (M.max _ hsh hWo hfut (Or.inr hpD))

end Grid


section Null

variable {X : Type*} [TopologicalSpace X] {𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))} {B : OpenPartialHomeomorph X (ℝ × ℝ)}
  {W V P D c : Set X} {x y z p q : X}

/-- **`p` is a frontier point of `W`, and the future half of the plaque `{second = const}` of `p` is in the frontier near `p`.** -/
def PS (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (W : Set X) (p : X) : Prop :=
  p ∉ W ∧ p ∈ closure W ∧ ∃ B ∈ 𝓑, p ∈ B.source ∧ ∃ r > 0, ∀ w ∈ W, w ∈ B.source → (B p).1 < (B w).1 → (B w).1 < (B p).1 + r →
    (B p).2 ≤ (B w).2

/-- The property does not depend on the square. -/
theorem PS.any (h : PS 𝓑 W p) (G : Grid 𝓑) (hW : Fut 𝓑 W) (hB : B ∈ 𝓑) (hp : p ∈ B.source) :
    ∃ r > 0, ∀ w ∈ W, w ∈ B.source → (B p).1 < (B w).1 → (B w).1 < (B p).1 + r → (B p).2 ≤ (B w).2 := by
  obtain ⟨-, -, B₀, hB₀, hp₀, r, hr, h⟩ := h
  have h1 : ∀ᶠ z in 𝓝 p, (B₀ z).1 < (B₀ p).1 + r ∧ z ∈ B₀.source := by
    have := (continuousAt_fst.comp (B₀.continuousAt hp₀)).eventually (gt_mem_nhds (show (B₀ p).1 < (B₀ p).1 + r by linarith))
    exact this.and (B₀.open_source.mem_nhds hp₀)
  obtain ⟨δ, hδ, hn⟩ := exists_near B hp (h1.and (G.compare hB₀ hB hp₀ hp))
  refine ⟨δ, hδ, fun w hw hwB h2 h3 => ?_⟩
  by_contra h4
  rw [not_le] at h4
  -- a point of `W` above `w`, near `p`
  set b := max (B w).2 ((B p).2 - δ / 2) with hb
  have hb1 : b < (B p).2 := max_lt h4 (by linarith)
  obtain ⟨h5, h6, h7, h8, -, -⟩ := hn (B w).1 b (by rw [abs_lt]; constructor <;> linarith) (by
    rw [abs_lt]; constructor <;> linarith [le_max_right (B w).2 ((B p).2 - δ / 2)])
  obtain ⟨e1, e2, e3⟩ := read_pt h5
  have hzW : B.symm ((B w).1, b) ∈ W := hW w hw _ ⟨B, hB, hwB, e1, by rw [e2], by rw [e3]; exact le_max_left _ _⟩
  have h9 : (B₀ p).1 < (B₀ (B.symm ((B w).1, b))).1 := by
    by_contra hn
    have := h7 (not_lt.1 hn)
    rw [e2] at this; linarith
  have h10 := h _ hzW h6.2 h9 h6.1
  have := (hn (B w).1 b (by rw [abs_lt]; constructor <;> linarith) (by
    rw [abs_lt]; constructor <;> linarith [le_max_right (B w).2 ((B p).2 - δ / 2)])).2.2.2.2.2 h10
  rw [e3] at this
  linarith

/-- In a whole square, no point of `W` is after `p` for the first coordinate and strictly before it for the second one. -/
theorem PS.box [T2Space X] (h : PS 𝓑 W p) (G : Grid 𝓑) (M : Maxi 𝓑 W) (hB : B ∈ 𝓑) (hp : p ∈ B.source) :
    ∀ w ∈ W, w ∈ B.source → (B p).1 < (B w).1 → (B p).2 ≤ (B w).2 := by
  obtain ⟨r, hr, hs⟩ := h.any G M.fut hB hp
  intro w₀ hw₀ hw₀B h1
  by_contra h2
  rw [not_le] at h2
  set s₀ := (B p).1
  set h₀ := (B p).2
  have hpt := G.mem_of hB hp
  have hwt := G.mem_of hB hw₀B
  set A : Set ℝ := {s | ∃ w ∈ W, w ∈ B.source ∧ (B w).1 = s ∧ s₀ < s ∧ (B w).2 < h₀} with hA
  have hA0 : (B w₀).1 ∈ A := ⟨w₀, hw₀, hw₀B, rfl, h1, h2⟩
  have hAb : ∀ s ∈ A, s₀ + r ≤ s := by
    rintro s ⟨w, hw, hwB, rfl, h3, h4⟩
    by_contra h5
    exact absurd (hs w hw hwB h3 (not_le.1 h5)) (not_le.2 h4)
  have hbdd : BddBelow A := ⟨_, hAb⟩
  set t := sInf A with ht
  have ht1 : s₀ + r ≤ t := le_csInf ⟨_, hA0⟩ hAb
  have ht2 : t ≤ (B w₀).1 := csInf_le hbdd hA0
  have hqt : (t, h₀) ∈ B.target := (G.mem_target hB).2 ⟨⟨by linarith, by linarith⟩, hpt.2⟩
  obtain ⟨hq, hq1, hq2⟩ := read_pt hqt
  set q := B.symm (t, h₀)
  -- the points strictly above `p`
  have hab : ∀ a b, s₀ < a → h₀ < b → a < 1 → b < 1 → ∃ z ∈ W, z ∈ B.source ∧ (B z).1 = a ∧ (B z).2 = b := fun a b ha hb ha' hb' => by
    obtain ⟨e1, e2, e3⟩ := read_pt (B := B) (a := a) (b := b) ((G.mem_target hB).2 ⟨⟨by linarith, ha'⟩, by linarith, hb'⟩)
    exact ⟨_, M.fut.strict_above hB hp h.2.1 e1 (by rw [e2]; exact ha) (by rw [e3]; exact hb), e1, e2, e3⟩
  have hqW : q ∉ W := fun hqW => by
    obtain ⟨δ, hδ, hn⟩ := exists_near B hq (M.isOpen.mem_nhds hqW)
    set δ' := min (δ / 2) (r / 2)
    have d1 : 0 < δ' := lt_min (by linarith) (by linarith)
    have d2 : δ' ≤ δ / 2 := min_le_left _ _
    have d3 : δ' ≤ r / 2 := min_le_right _ _
    obtain ⟨h3, h4⟩ := hn (t - δ') (h₀ - δ') (by rw [hq1, abs_lt]; constructor <;> linarith) (by rw [hq2, abs_lt]; constructor <;> linarith)
    obtain ⟨e1, e2, e3⟩ := read_pt h3
    have := csInf_le hbdd (show t - δ' ∈ A from ⟨_, h4, e1, e2, by linarith, by rw [e3]; linarith⟩)
    linarith
  have hqc : q ∈ closure W := mem_closure_iff_nhds.2 fun N hN => by
    obtain ⟨δ, hδ, hn⟩ := exists_near B hq hN
    obtain ⟨h3, h4⟩ := hn (t + δ / 2) (h₀ + δ / 2) (by rw [hq1, abs_lt]; constructor <;> linarith) (by rw [hq2, abs_lt]; constructor <;> linarith)
    obtain ⟨e1, e2, e3⟩ := read_pt h3
    exact ⟨_, h4, M.fut.strict_above hB hp h.2.1 e1 (by rw [e2]; show s₀ < _; linarith) (by rw [e3]; show h₀ < _; linarith)⟩
  refine M.false_of_both G hB hq hqW hqc fun r' hr' => ⟨?_, ?_⟩
  · obtain ⟨s, ⟨w, hw, hwB, rfl, h3, h4⟩, h5⟩ := exists_lt_of_csInf_lt ⟨_, hA0⟩ (show sInf A < t + r' by linarith)
    have h6 : t ≤ (B w).1 := csInf_le hbdd ⟨w, hw, hwB, rfl, h3, h4⟩
    have hwt' := G.mem_of hB hwB
    set a := ((B w).1 + min (t + r') 1) / 2 with ha
    have h7 : (B w).1 < min (t + r') 1 := lt_min h5 hwt'.1.2
    have h8 : a < min (t + r') 1 := by linarith
    obtain ⟨e1, e2, e3⟩ := read_pt (B := B) (a := a) (b := (B w).2) ((G.mem_target hB).2 ⟨⟨by linarith, h8.trans_le (min_le_right _ _)⟩, hwt'.2⟩)
    refine ⟨_, M.fut w hw _ ⟨B, hB, hwB, e1, by rw [e2]; linarith, by rw [e3]⟩, e1, ?_, ?_, ?_⟩
    · rw [hq1, e2]; linarith
    · rw [hq1, e2]; exact h8.trans_le (min_le_left _ _)
    · rw [hq2, e3]; exact h4
  · set d := min (r / 2) (min (r' / 2) ((1 - h₀) / 2)) with hd
    have d1 : 0 < d := lt_min (by linarith) (lt_min (by linarith) (by linarith [hpt.2.2]))
    have d2 : d ≤ r / 2 := min_le_left _ _
    have d3 : d ≤ r' / 2 := (min_le_right _ _).trans (min_le_left _ _)
    have d4 : d ≤ (1 - h₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨z, hz, hzB, e1, e2⟩ := hab (t - d) (h₀ + d) (by linarith) (by linarith) (by linarith) (by linarith [hpt.2.2])
    exact ⟨z, hz, hzB, by rw [hq2, e2]; linarith, by rw [hq2, e2]; linarith, by rw [hq1, e1]; linarith⟩

/-- **The property goes to the whole future half-plaque.** -/
theorem PS.plaque [T2Space X] (h : PS 𝓑 W p) (G : Grid 𝓑) (M : Maxi 𝓑 W) (hB : B ∈ 𝓑) (hp : p ∈ B.source) {s : ℝ}
    (hs : (B p).1 ≤ s) (hs' : s < 1) : PS 𝓑 W (B.symm (s, (B p).2)) := by
  rcases hs.eq_or_lt with h0 | h0
  · rw [← h0, pt_read hp]; exact h
  have hb := h.box G M hB hp
  have hpt := G.mem_of hB hp
  obtain ⟨hq, hq1, hq2⟩ := read_pt (B := B) (a := s) (b := (B p).2) ((G.mem_target hB).2 ⟨⟨by linarith, hs'⟩, hpt.2⟩)
  refine ⟨fun hqW => ?_, ?_, B, hB, hq, 1, one_pos, fun w hw hwB h1 _ => ?_⟩
  · obtain ⟨δ, hδ, hn⟩ := exists_near B hq (M.isOpen.mem_nhds hqW)
    obtain ⟨h3, h4⟩ := hn s ((B p).2 - δ / 2) (by rw [hq1, sub_self, abs_zero]; exact hδ) (by rw [hq2, abs_lt]; constructor <;> linarith)
    obtain ⟨e1, e2, e3⟩ := read_pt h3
    have := hb _ h4 e1 (by rw [e2]; exact h0)
    rw [e3] at this
    linarith
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨δ, hδ, hn⟩ := exists_near B hq hN
    obtain ⟨h3, h4⟩ := hn s ((B p).2 + δ / 2) (by rw [hq1, sub_self, abs_zero]; exact hδ) (by rw [hq2, abs_lt]; constructor <;> linarith)
    obtain ⟨e1, e2, e3⟩ := read_pt h3
    exact ⟨_, h4, M.fut.strict_above hB hp h.2.1 e1 (by rw [e2]; exact h0) (by rw [e3]; linarith)⟩
  · rw [hq2]
    rw [hq1] at h1
    exact hb w hw hwB (h0.trans h1)

/-- **A closed leaf in the frontier**: a compact set of points as in `PS`, each after each other, that contains the plaque
`{second = const}` of each of its points near it, on both sides. -/
structure Loop (𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))) (W c : Set X) : Prop where
  compact : IsCompact c
  nonempty : c.Nonempty
  ps : ∀ x ∈ c, PS 𝓑 W x
  joined : ∀ x ∈ c, ∀ y ∈ c, J 𝓑 x y
  plaque : ∀ x ∈ c, ∃ B ∈ 𝓑, x ∈ B.source ∧ ∃ κ > 0, ∀ s, |s - (B x).1| < κ → B.symm (s, (B x).2) ∈ c

/-- **A frontier point as in `PS`, the future of which is compact, is on a leaf that closes up.** -/
theorem exists_loop [T2Space X] (G : Grid 𝓑) (M : Maxi 𝓑 W) (hp : PS 𝓑 W p) {K : Set X} (hK : IsCompact K) (hpK : p ∈ K)
    (hKs : ∀ x ∈ K, ∀ y, Step 𝓑 x y → y ∉ W → y ∈ K) : ∃ c, Loop 𝓑 W c := by
  classical
  choose β hβ hxβ _ using fun x => G.small x univ univ_mem
  set m : X → ℝ := fun x => (((β x) x).1 + 1) / 2 with hm
  have hm1 : ∀ x, ((β x) x).1 < m x ∧ m x < 1 := fun x => by
    have := G.mem_of (hβ x) (hxβ x)
    constructor <;> simp only [hm] <;> linarith [this.1.2]
  have hU : ∀ x ∈ K, {z | z ∈ (β x).source ∧ ((β x) z).1 < m x} ∈ 𝓝 x := fun x _ =>
    inter_mem ((β x).open_source.mem_nhds (hxβ x)) ((continuousAt_fst.comp ((β x).continuousAt (hxβ x))).eventually (gt_mem_nhds (hm1 x).1))
  obtain ⟨t, htK⟩ := hK.elim_nhds_subcover' (fun x _ => {z | z ∈ (β x).source ∧ ((β x) z).1 < m x}) hU
  have hi : ∀ z ∈ K, ∃ i : t, z ∈ (β i.1).source ∧ ((β i.1) z).1 < m i.1 := fun z hz => by
    obtain ⟨i, hi, h⟩ := mem_iUnion₂.1 (htK hz)
    exact ⟨⟨i, hi⟩, h⟩
  haveI : Nonempty t := ⟨(hi p hpK).choose⟩
  choose! i hi using hi
  set nx : X → X := fun z => (β (i z).1).symm (m (i z).1, ((β (i z).1) z).2) with hnx
  -- one move
  have hmt : ∀ z ∈ K, (m (i z).1, ((β (i z).1) z).2) ∈ (β (i z).1).target := fun z hz => by
    have h1 := G.mem_of (hβ (i z).1) (hi z hz).1
    exact (G.mem_target (hβ _)).2 ⟨⟨by linarith [(hi z hz).2], (hm1 _).2⟩, h1.2⟩
  have hmv : ∀ z ∈ K, PS 𝓑 W z → PS 𝓑 W (nx z) ∧ nx z ∈ K := fun z hz hzP => by
    have h1 := hzP.plaque G M (hβ (i z).1) (hi z hz).1 (hi z hz).2.le (hm1 _).2
    obtain ⟨e1, e2, e3⟩ := read_pt (hmt z hz)
    exact ⟨h1, hKs z hz _ ⟨_, hβ (i z).1, (hi z hz).1, e1, by rw [e2]; exact (hi z hz).2.le, by rw [e3]⟩ h1.1⟩
  set u : ℕ → X := fun n => nx^[n] p with hu
  have hus : ∀ n, u (n + 1) = nx (u n) := fun n => Function.iterate_succ_apply' nx n p
  have huK : ∀ n, u n ∈ K ∧ PS 𝓑 W (u n) := fun n => by
    induction n with
    | zero => exact ⟨hpK, hp⟩
    | succ n ih => rw [hus]; exact ⟨(hmv _ ih.1 ih.2).2, (hmv _ ih.1 ih.2).1⟩
  -- the segment from `u n` to `u (n + 1)`
  set seg : ℕ → Set X := fun n => (fun s => (β (i (u n)).1).symm (s, ((β (i (u n)).1) (u n)).2)) '' Icc ((β (i (u n)).1) (u n)).1 (m (i (u n)).1) with hseg
  have hst : ∀ n, ∀ s ∈ Icc ((β (i (u n)).1) (u n)).1 (m (i (u n)).1), (s, ((β (i (u n)).1) (u n)).2) ∈ (β (i (u n)).1).target := fun n s hs => by
    have h1 := G.mem_of (hβ (i (u n)).1) (hi _ (huK n).1).1
    exact (G.mem_target (hβ _)).2 ⟨⟨by linarith [hs.1], by linarith [hs.2, (hm1 (i (u n)).1).2]⟩, h1.2⟩
  have hsc : ∀ n, IsCompact (seg n) := fun n => isCompact_Icc.image_of_continuousOn
    ((β (i (u n)).1).continuousOn_symm.comp (by fun_prop) fun s hs => hst n s hs)
  have hsp : ∀ n, ∀ x ∈ seg n, PS 𝓑 W x ∧ J 𝓑 (u n) x ∧ J 𝓑 x (u (n + 1)) := by
    rintro n _ ⟨s, hs, rfl⟩
    obtain ⟨e1, e2, e3⟩ := read_pt (hst n s hs)
    obtain ⟨f1, f2, f3⟩ := read_pt (hmt _ (huK n).1)
    refine ⟨(huK n).2.plaque G M (hβ _) (hi _ (huK n).1).1 hs.1 (by linarith [hs.2, (hm1 (i (u n)).1).2]), ?_, ?_⟩
    · exact .single ⟨_, hβ (i (u n)).1, (hi _ (huK n).1).1, e1, by dsimp only; rw [e2]; exact hs.1, by dsimp only; rw [e3]⟩
    · rw [hus]
      exact .single ⟨_, hβ (i (u n)).1, e1, f1, by simp only [hnx]; rw [e2, f2]; exact hs.2, by simp only [hnx]; rw [e3, f3]⟩
  have hJ : ∀ a b, a ≤ b → J 𝓑 (u a) (u b) := fun a b hab => by
    induction b, hab using Nat.le_induction with
    | base => exact .refl
    | succ b _ ih =>
      have h1 := hsp b (u b) ⟨_, ⟨le_rfl, (hi _ (huK b).1).2.le⟩, pt_read (hi _ (huK b).1).1⟩
      exact ih.trans h1.2.2
  -- two visits in one square
  obtain ⟨a, b, hab, hiab⟩ := Finite.exists_ne_map_eq_of_infinite fun n => i (u n)
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hiab.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
  replace hiab : i (u a) = i (u b) := hiab
  have ha1 := hi _ (huK a).1
  have hb1 := hi _ (huK b).1
  have ha2 := read_pt (hmt _ (huK a).1)
  have hb2 := read_pt (hmt _ (huK b).1)
  have ha3 := (huK (a + 1)).2.1
  have hb3 := (huK (b + 1)).2.1
  rw [hus] at ha3 hb3
  have hh : ((β (i (u a)).1) (u a)).2 = ((β (i (u a)).1) (u b)).2 := by
    rcases lt_trichotomy ((β (i (u a)).1) (u a)).2 ((β (i (u a)).1) (u b)).2 with h | h | h
    · refine absurd (M.fut.strict_above (hβ (i (u b)).1) (hiab ▸ ha1.1) (huK a).2.2.1 hb2.1 ?_ ?_) hb3
      · rw [hb2.2.1, ← hiab]; exact ha1.2
      · rw [hb2.2.2, ← hiab]; exact h
    · exact h
    · refine absurd (M.fut.strict_above (hβ (i (u a)).1) (hiab ▸ hb1.1) (huK b).2.2.1 ha2.1 ?_ ?_) ha3
      · rw [ha2.2.1, hiab]; exact hb1.2
      · rw [ha2.2.2]; exact h
  have hclose : u (a + 1) = u (b + 1) := by
    rw [hus, hus]
    simp only [hnx]
    rw [← hiab, hh]
  refine ⟨⋃ n ∈ Ioc a b, seg n, (finite_Ioc a b).isCompact_biUnion fun n _ => hsc n, ?_, ?_, ?_, ?_⟩
  · exact ⟨u b, mem_iUnion₂.2 ⟨b, ⟨hlt, le_rfl⟩, _, ⟨le_rfl, hb1.2.le⟩, pt_read hb1.1⟩⟩
  · intro x hx
    obtain ⟨n, -, hx⟩ := mem_iUnion₂.1 hx
    exact (hsp n x hx).1
  · intro x hx y hy
    obtain ⟨n, hn, hx⟩ := mem_iUnion₂.1 hx
    obtain ⟨k, hk, hy⟩ := mem_iUnion₂.1 hy
    have h1 := (hsp n x hx).2.2
    have h2 := (hsp k y hy).2.1
    exact ((h1.trans (hJ (n + 1) (b + 1) (by have := hn.2; omega))).trans (hclose ▸ hJ (a + 1) k hk.1)).trans h2
  · intro x hx
    obtain ⟨n, hn, s, hs, rfl⟩ := mem_iUnion₂.1 hx
    obtain ⟨e1, e2, e3⟩ := read_pt (hst n s hs)
    -- inside the segments
    have hins : ∀ n ∈ Ioc a b, ∀ v ∈ Icc ((β (i (u n)).1) (u n)).1 (m (i (u n)).1),
        (β (i (u n)).1).symm (v, ((β (i (u n)).1) (u n)).2) ∈ ⋃ n ∈ Ioc a b, seg n := fun n hn v hv => mem_iUnion₂.2 ⟨n, hn, v, hv, rfl⟩
    -- the junction at `u k`, `k ∈ ]a, b]`
    have hjun : ∀ k ∈ Ioc a b, ∃ B ∈ 𝓑, u k ∈ B.source ∧ ∃ κ > 0, ∀ v, |v - (B (u k)).1| < κ → B.symm (v, (B (u k)).2) ∈ ⋃ n ∈ Ioc a b, seg n := by
      intro k hk
      obtain ⟨l, hl, hlk⟩ : ∃ l ∈ Ioc a b, u (l + 1) = u k := by
        by_cases h : k = a + 1
        · exact ⟨b, ⟨hlt, le_rfl⟩, by rw [h, hclose]⟩
        · have h1 := hk.1
          have h2 := hk.2
          exact ⟨k - 1, ⟨by omega, by omega⟩, by congr 1; omega⟩
      have hk1 := hi _ (huK k).1
      have hl1 := hi _ (huK l).1
      have hl2 := read_pt (hmt _ (huK l).1)
      have hl3 : u k = (β (i (u l)).1).symm (m (i (u l)).1, ((β (i (u l)).1) (u l)).2) := by rw [← hlk, hus]
      rw [← hl3] at hl2
      set B := β (i (u k)).1
      set B' := β (i (u l)).1
      have h1 : ∀ᶠ z in 𝓝 (u k), (B' (u l)).1 < (B' z).1 ∧ z ∈ B'.source :=
        ((continuousAt_fst.comp (B'.continuousAt hl2.1)).eventually (lt_mem_nhds (show (B' (u l)).1 < (B' (u k)).1 by rw [hl2.2.1]; exact hl1.2))).and
          (B'.open_source.mem_nhds hl2.1)
      obtain ⟨δ, hδ, hn⟩ := exists_near B hk1.1 (h1.and (G.compare (hβ _) (hβ (i (u l)).1) hk1.1 hl2.1))
      refine ⟨B, hβ _, hk1.1, min δ (m (i (u k)).1 - (B (u k)).1), lt_min hδ (by linarith [hk1.2]), fun v hv => ?_⟩
      have hv1 := hv.trans_le (min_le_left _ _)
      have hv2 := (le_abs_self _).trans_lt (hv.trans_le (min_le_right _ _))
      rcases le_total (B (u k)).1 v with hkv | hkv
      · exact hins k hk v ⟨hkv, by linarith⟩
      · obtain ⟨h3, h4, h5, h6, -, h8⟩ := hn v (B (u k)).2 hv1 (by rw [sub_self, abs_zero]; exact hδ)
        obtain ⟨f1, f2, f3⟩ := read_pt h3
        have g1 := h5 (by rw [f2]; exact hkv)
        have g2 := le_antisymm (h6 (by rw [f3])) (h8 (by rw [f3]))
        rw [hl2.2.1] at g1
        rw [hl2.2.2] at g2
        have := hins l hl _ ⟨h4.1.le, g1⟩
        rwa [← g2, pt_read h4.2] at this
    rcases hs.1.eq_or_lt with h1 | h1
    · dsimp only
      rw [← h1, pt_read (hi _ (huK n).1).1]
      exact hjun n hn
    rcases hs.2.eq_or_lt with h2 | h2
    · dsimp only
      rw [h2]
      have h3 : (β (i (u n)).1).symm (m (i (u n)).1, ((β (i (u n)).1) (u n)).2) = u (n + 1) := (hus n).symm
      rw [h3]
      rcases hn.2.eq_or_lt with h4 | h4
      · rw [h4, ← hclose]; exact hjun (a + 1) ⟨by omega, by omega⟩
      · exact hjun (n + 1) ⟨by have := hn.1; omega, by omega⟩
    · refine ⟨_, hβ (i (u n)).1, e1, min (s - ((β (i (u n)).1) (u n)).1) (m (i (u n)).1 - s), lt_min (by linarith) (by linarith), fun v hv => ?_⟩
      dsimp only at hv ⊢
      rw [e2] at hv
      rw [e3]
      have h3 := abs_lt.1 (hv.trans_le (min_le_left _ _))
      have h4 := abs_lt.1 (hv.trans_le (min_le_right _ _))
      exact hins n hn v ⟨by linarith, by linarith⟩

end Null


section Cross

variable {X : Type*} [TopologicalSpace X] {𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))} {B : OpenPartialHomeomorph X (ℝ × ℝ)}
  {W V P D c : Set X} {x y z p q : X}

/-- **The square at a point of a closed leaf of the frontier**: near `x`, `W` is what is above the plaque of `x`, which is in the leaf. -/
theorem Loop.exists_square [T2Space X] (L : Loop 𝓑 W c) (G : Grid 𝓑) (M : Maxi 𝓑 W) (hx : x ∈ c) :
    ∃ B ∈ 𝓑, x ∈ B.source ∧ ∃ r > 0, ∀ a b : ℝ, |a - (B x).1| < 4 * r → |b - (B x).2| < 4 * r →
      (a, b) ∈ B.target ∧ (B.symm (a, b) ∈ W ↔ (B x).2 < b) ∧ (b = (B x).2 → B.symm (a, b) ∈ c) := by
  obtain ⟨B, hB, hxB, κ, hκ, h⟩ := L.plaque x hx
  obtain ⟨δ, hδ, hn⟩ := exists_near B hxB univ_mem
  set d := min κ δ with hd
  have d0 : 0 < d := lt_min hκ hδ
  have hxt := G.mem_of hB hxB
  refine ⟨B, hB, hxB, d / 8, by linarith, fun a b ha hb => ?_⟩
  have ha' := ha.trans (show 4 * (d / 8) < d by linarith)
  have hb' := hb.trans (show 4 * (d / 8) < d by linarith)
  have hab := (hn a b (ha'.trans_le (min_le_right _ _)) (hb'.trans_le (min_le_right _ _))).1
  obtain ⟨e1, e2, e3⟩ := read_pt hab
  -- a point of the leaf a little before
  have hm : |((B x).1 - d / 2) - (B x).1| < d := by rw [abs_lt]; constructor <;> linarith
  have hy := h _ (hm.trans_le (min_le_left _ _))
  have hyt := (hn _ (B x).2 (hm.trans_le (min_le_right _ _)) (by rw [sub_self, abs_zero]; exact hδ)).1
  obtain ⟨f1, f2, f3⟩ := read_pt hyt
  have hyP := L.ps _ hy
  have ha2 := (abs_lt.1 ha).1
  refine ⟨hab, ⟨fun hW => ?_, fun hb1 => ?_⟩, fun hbx => by rw [hbx]; exact h a (ha'.trans_le (min_le_left _ _))⟩
  · have key : ∀ b', B.symm (a, b') ∈ W → (a, b') ∈ B.target → (B x).2 ≤ b' := fun b' hW' ht => by
      obtain ⟨g1, g2, g3⟩ := read_pt ht
      have := hyP.box G M hB f1 _ hW' g1 (by rw [f2, g2]; linarith)
      rwa [f3, g3] at this
    refine lt_of_le_of_ne (key b hW hab) fun h0 => ?_
    obtain ⟨η, hη, hn'⟩ := exists_near B e1 (M.isOpen.mem_nhds hW)
    obtain ⟨g1, g2⟩ := hn' a (b - η / 2) (by rw [e2, sub_self, abs_zero]; exact hη) (by rw [e3, abs_lt]; constructor <;> linarith)
    linarith [key _ g2 g1]
  · exact M.fut.strict_above hB f1 hyP.2.1 e1 (by rw [f2, e2]; linarith) (by rw [f3, e3]; exact hb1)

theorem Past.of_J (hP : Past 𝓑 P) (hy : y ∈ P) (h : J 𝓑 x y) : x ∈ P := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact hy
  | head h _ ih => exact hP _ ih _ h

/-- **A maximal set has no closed leaf in its frontier**, if there is no closed time-like curve. -/
theorem Loop.false [T2Space X] (L : Loop 𝓑 W c) (G : Grid 𝓑) (hchr : Chrono 𝓑) (M : Maxi 𝓑 W) : False := by
  classical
  haveI : Nonempty (OpenPartialHomeomorph X (ℝ × ℝ)) := by
    obtain ⟨x, hx⟩ := L.nonempty
    obtain ⟨B, -⟩ := L.plaque x hx
    exact ⟨B⟩
  choose! β hβ hxβ r hr hsq using fun x (hx : x ∈ c) => L.exists_square G M hx
  set Q : X → Set X := fun x => {z | z ∈ (β x).source ∧ |((β x) z).1 - ((β x) x).1| < r x ∧ |((β x) z).2 - ((β x) x).2| < r x} with hQ
  have hQo : ∀ x, IsOpen (Q x) := fun x => by
    have : Q x = (β x).source ∩ (β x) ⁻¹' {p | |p.1 - ((β x) x).1| < r x ∧ |p.2 - ((β x) x).2| < r x} := rfl
    rw [this]
    have h1 : IsOpen {p : ℝ × ℝ | |p.1 - ((β x) x).1| < r x} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {p : ℝ × ℝ | |p.2 - ((β x) x).2| < r x} := isOpen_lt (by fun_prop) continuous_const
    exact (β x).isOpen_inter_preimage (h1.inter h2)
  have hxQ : ∀ x ∈ c, x ∈ Q x := fun x hx => ⟨hxβ x hx, by rw [sub_self, abs_zero]; exact hr x hx, by rw [sub_self, abs_zero]; exact hr x hx⟩
  obtain ⟨t, htc, hcov⟩ := L.compact.elim_nhds_subcover Q fun x hx => (hQo x).mem_nhds (hxQ x hx)
  set N : Set X := ⋃ x ∈ t, Q x with hN
  have hNo : IsOpen N := isOpen_biUnion fun x _ => hQo x
  -- the depth at `x`
  have hη : ∀ x ∈ c, ∃ η > 0, η < r x ∧ ∀ a b, |a - ((β x) x).1| ≤ r x → ((β x) x).2 - η ≤ b → b ≤ ((β x) x).2 → (β x).symm (a, b) ∈ N := by
    intro x hx
    set A : Set (ℝ × ℝ) := Icc (((β x) x).1 - r x) (((β x) x).1 + r x) ×ˢ {((β x) x).2} with hA
    have hAc : IsCompact A := isCompact_Icc.prod isCompact_singleton
    have hAN : A ⊆ (β x).target ∩ (β x).symm ⁻¹' N := by
      rintro ⟨a, b⟩ ⟨⟨ha, ha'⟩, hb⟩
      have hb : b = ((β x) x).2 := hb
      have h1 := hsq x hx a b (by have := hr x hx; rw [abs_lt]; constructor <;> linarith) (by rw [hb, sub_self, abs_zero]; linarith [hr x hx])
      exact ⟨h1.1, hcov (h1.2.2 hb)⟩
    obtain ⟨δ, hδ, h⟩ := hAc.exists_thickening_subset_open ((β x).isOpen_inter_preimage_symm hNo) hAN
    refine ⟨min (δ / 2) (r x / 2), lt_min (by linarith) (by linarith [hr x hx]), (min_le_right _ _).trans_lt (by linarith [hr x hx]), fun a b ha hb hb' => ?_⟩
    have h2 := abs_le.1 ha
    refine (h (Metric.mem_thickening_iff.2 ⟨(a, ((β x) x).2), ⟨⟨by linarith, by linarith⟩, rfl⟩, ?_⟩)).2
    rw [Prod.dist_eq, dist_self, Real.dist_eq]
    refine max_lt hδ ?_
    rw [abs_lt]
    constructor <;> linarith [min_le_left (δ / 2) (r x / 2)]
  choose! η hη0 hηr hηN using hη
  obtain ⟨x₁, hx₁⟩ := L.nonempty
  obtain ⟨k₁, hk₁, -⟩ := mem_iUnion₂.1 (hcov hx₁)
  have hx₁ := htc k₁ hk₁
  clear hk₁
  set x₁ := k₁
  -- the low points, and the point `a` below the leaf
  set lo : X → X := fun x => (β x).symm (((β x) x).1 + 2 * r x, ((β x) x).2 - η x) with hlo
  have hlot : ∀ x ∈ c, ∀ s h, |s - ((β x) x).1| ≤ 3 * r x → |h - ((β x) x).2| ≤ 3 * r x → (s, h) ∈ (β x).target := fun x hx s h hs hh =>
    (hsq x hx s h (by linarith [hr x hx]) (by linarith [hr x hx])).1
  have hint : ∀ x ∈ c, x₁ ∈ interior {z | J 𝓑 (lo x) z} := by
    intro x hx
    have h0 := hr x hx
    have h0' := hη0 x hx
    have h0'' := hηr x hx
    have h1 := read_pt (hlot x hx (((β x) x).1 + 2 * r x) (((β x) x).2 - η x) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))
    have h2 := read_pt (hlot x hx (((β x) x).1 + 3 * r x) ((β x) x).2 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))
    have h3 : (β x).symm (((β x) x).1 + 3 * r x, ((β x) x).2) ∈ c :=
      (hsq x hx _ _ (by rw [abs_lt]; constructor <;> linarith) (by rw [sub_self, abs_zero]; linarith)).2.2 rfl
    refine (fut_J (𝓑 := 𝓑) (lo x)).interior.of_J (mem_interior_iff_mem_nhds.2 ?_) (L.joined _ h3 _ hx₁)
    filter_upwards [above_mem_nhds (a := ((β x) x).1 + 2 * r x) (b := ((β x) x).2 - η x) h2.1 (by rw [h2.2.1]; linarith) (by rw [h2.2.2]; linarith)] with z hz
    exact .single ⟨β x, hβ x hx, h1.1, hz.1, by rw [h1.2.1]; exact hz.2.1.le, by rw [h1.2.2]; exact hz.2.2.le⟩
  obtain ⟨δ, hδ, hδn⟩ := exists_near (β x₁) (hxβ x₁ hx₁) ((isOpen_biInter_finset (s := t) (f := fun x => interior {z | J 𝓑 (lo x) z})
    fun x _ => isOpen_interior).mem_nhds (mem_iInter₂.2 fun x hx => hint x (htc x hx)))
  obtain ⟨ε, hε, hεδ, hεr⟩ : ∃ ε > 0, ε < δ ∧ ε < r x₁ := ⟨min (δ / 2) (r x₁ / 2), lt_min (by linarith) (by linarith [hr x₁ hx₁]),
    (min_le_left _ _).trans_lt (by linarith), (min_le_right _ _).trans_lt (by linarith [hr x₁ hx₁])⟩
  obtain ⟨hat, haI⟩ := hδn ((β x₁) x₁).1 (((β x₁) x₁).2 - ε) (by rw [sub_self, abs_zero]; exact hδ) (by rw [abs_lt]; constructor <;> linarith)
  obtain ⟨ha1, ha2, ha3⟩ := read_pt hat
  set a := (β x₁).symm (((β x₁) x₁).1, ((β x₁) x₁).2 - ε) with ha
  have haJ : ∀ x ∈ t, J 𝓑 (lo x) a := fun x hx => interior_subset (mem_iInter₂.1 haI x hx)
  have haW : a ∉ W := fun h => by
    have := (hsq x₁ hx₁ ((β x₁) x₁).1 (((β x₁) x₁).2 - ε) (by rw [sub_self, abs_zero]; linarith [hr x₁ hx₁]) (by rw [abs_lt]; constructor <;> linarith [hr x₁ hx₁])).2.1.1 h
    linarith
  set P : Set X := closure {z | J 𝓑 z a} with hP
  have hPp : Past 𝓑 P := (past_J a).closure
  have hPW : ∀ z ∈ W, z ∉ P := fun z hz hzP => by
    obtain ⟨w, hw, hw'⟩ := mem_closure_iff_nhds.1 hzP W (M.isOpen.mem_nhds hz)
    exact haW (M.fut.of_J hw hw')
  -- the leaf does not meet `P`
  have hcP : ∀ x ∈ c, x ∉ P := by
    intro x hx hxP
    have hall : ∀ y ∈ c, y ∈ P := fun y hy => hPp.of_J hxP (L.joined y hy x hx)
    have h0 := hr x₁ hx₁
    have h1 := read_pt (hlot x₁ hx₁ (((β x₁) x₁).1 + 2 * r x₁) ((β x₁) x₁).2 (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))
    have h2 := read_pt (hlot x₁ hx₁ (((β x₁) x₁).1 + r x₁) (((β x₁) x₁).2 - ε / 2) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))
    have h3 := (hsq x₁ hx₁ (((β x₁) x₁).1 + 2 * r x₁) ((β x₁) x₁).2 (by rw [abs_lt]; constructor <;> linarith) (by rw [sub_self, abs_zero]; linarith)).2.2 rfl
    have h4 : J 𝓑 ((β x₁).symm (((β x₁) x₁).1 + r x₁, ((β x₁) x₁).2 - ε / 2)) a :=
      (past_J (𝓑 := 𝓑) a).strict_below (hβ x₁ hx₁) h1.1 (hall _ h3) h2.1 (by rw [h1.2.1, h2.2.1]; linarith) (by rw [h1.2.2, h2.2.2]; linarith)
    exact hchr _ (hβ x₁ hx₁) _ ha1 _ h2.1 (by rw [ha2, h2.2.1]; linarith) (by rw [ha3, h2.2.2]; linarith) h4
  -- the low points are in `P`
  have hlow : ∀ x ∈ t, ∀ s h, |s - ((β x) x).1| ≤ 2 * r x → ((β x) x).2 - 3 * r x ≤ h → h ≤ ((β x) x).2 - η x → J 𝓑 ((β x).symm (s, h)) a := by
    intro x hx s h hs hh hh'
    have hxc := htc x hx
    have h0 := hr x hxc
    have h0' := hη0 x hxc
    have h0'' := hηr x hxc
    have hs' := abs_le.1 hs
    have h1 := read_pt (hlot x hxc (((β x) x).1 + 2 * r x) (((β x) x).2 - η x) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith))
    have h2 := read_pt (hlot x hxc s h (by linarith) (by rw [abs_le]; constructor <;> linarith))
    exact (haJ x hx).head ⟨β x, hβ x hxc, h2.1, h1.1, by rw [h2.2.1, h1.2.1]; linarith, by rw [h2.2.2, h1.2.2]; exact hh'⟩
  -- the points that are added
  have hbd : ∀ x ∈ t, ∀ z ∈ Q x, z ∉ P → z ∉ W → ((β x) x).2 - η x < ((β x) z).2 ∧ ((β x) z).2 ≤ ((β x) x).2 := by
    intro x hx z hz hzP hzW
    have hxc := htc x hx
    have h0 := hr x hxc
    have h1 := abs_lt.1 hz.2.1
    have h2 := abs_lt.1 hz.2.2
    constructor
    · by_contra hn
      have := hlow x hx _ _ (by linarith [hz.2.1]) (by linarith) (not_lt.1 hn)
      rw [pt_read hz.1] at this
      exact hzP (subset_closure this)
    · by_contra hn
      have := (hsq x hxc ((β x) z).1 ((β x) z).2 (by linarith [hz.2.1]) (by linarith [hz.2.2])).2.1.2 (not_le.1 hn)
      rw [pt_read hz.1] at this
      exact hzW this
  set S : X → Set X := fun x => (fun p : ℝ × ℝ => (β x).symm p) '' (Icc (((β x) x).1 - r x) (((β x) x).1 + r x) ×ˢ Icc (((β x) x).2 - η x) ((β x) x).2) with hS
  have hSt : ∀ x ∈ c, Icc (((β x) x).1 - r x) (((β x) x).1 + r x) ×ˢ Icc (((β x) x).2 - η x) ((β x) x).2 ⊆ (β x).target := by
    rintro x hx ⟨s, h⟩ ⟨⟨h1, h2⟩, h3, h4⟩
    have h0 := hr x hx
    have h0'' := hηr x hx
    dsimp only at h1 h2 h3 h4
    exact hlot x hx s h (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have hSc : ∀ x ∈ c, IsClosed (S x) := fun x hx =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((β x).continuousOn_symm.mono (hSt x hx))).isClosed
  have hzS : ∀ x ∈ t, ∀ z ∈ Q x, z ∉ P → z ∉ W → z ∈ S x := fun x hx z hz hzP hzW => by
    have h1 := hbd x hx z hz hzP hzW
    have h2 := abs_lt.1 hz.2.1
    exact ⟨(β x) z, ⟨⟨by linarith, by linarith⟩, h1.1.le, h1.2⟩, (β x).left_inv hz.1⟩
  have hSN : ∀ x ∈ c, ∀ q ∈ S x, q ∈ N ∧ q ∈ (β x).source ∧ |((β x) q).1 - ((β x) x).1| ≤ r x ∧ |((β x) q).2 - ((β x) x).2| < r x := by
    rintro x hx _ ⟨⟨s, h⟩, hsh, rfl⟩
    have h1 := read_pt (hSt x hx hsh)
    obtain ⟨⟨h2, h3⟩, h4, h5⟩ := hsh
    dsimp only at h2 h3 h4 h5 ⊢
    have h0 := hr x hx
    have h0'' := hηr x hx
    refine ⟨hηN x hx s h (by rw [abs_le]; constructor <;> linarith) h4 h5, h1.1, ?_, ?_⟩
    · rw [h1.2.1, abs_le]; constructor <;> linarith
    · rw [h1.2.2, abs_lt]; constructor <;> linarith
  -- a limit of added points is in one of the compact strips
  have hlim : ∀ s ⊆ t, ∀ q, ∀ R : X → Prop, (∃ᶠ z in 𝓝 q, (∃ x ∈ s, z ∈ Q x ∧ z ∉ P) ∧ z ∉ W ∧ R z) → ∃ x ∈ s, q ∈ S x ∧ ∃ᶠ z in 𝓝 q, z ∈ Q x ∧ z ∉ P ∧ R z := by
    intro s hs q R hf
    by_contra hn
    refine hf ?_
    have h1 : ∀ x ∈ s, ∀ᶠ z in 𝓝 q, ¬ (z ∈ Q x ∧ z ∉ P ∧ z ∉ W ∧ R z) := fun x hx => by
      by_cases hq : q ∈ S x
      · exact (not_frequently.1 fun hf' => hn ⟨x, hx, hq, hf'⟩).mono fun z hz h => hz ⟨h.1, h.2.1, h.2.2.2⟩
      · filter_upwards [(hSc x (htc x (hs hx))).isOpen_compl.mem_nhds hq] with z hz h
        exact hz (hzS x (hs hx) z h.1 h.2.1 h.2.2.1)
    filter_upwards [(Finset.eventually_all s).2 h1] with z hz ⟨⟨x, hx, h2, h3⟩, h4, h5⟩
    exact hz x hx ⟨h2, h3, h4, h5⟩
  set E : Set X := N \ P with hE
  have hEo : IsOpen E := hNo.sdiff isClosed_closure
  have hWEo : IsOpen (W ∪ E) := M.isOpen.union hEo
  have hfut : Fut 𝓑 (W ∪ E) := by
    refine G.fut_union M.fut hWEo fun B hB q hq hqW hf => ?_
    obtain ⟨x, hx, hqS, hf'⟩ := hlim t (Finset.Subset.refl t) q (fun z => z ∈ B.source ∧ (B z).1 ≤ (B q).1 ∧ (B z).2 ≤ (B q).2) (hf.mono fun z hz => by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 hz.1.1.1
      exact ⟨⟨x, hx, hzx, hz.1.1.2⟩, hz.1.2, hz.2⟩)
    obtain ⟨z, -, hzP, h1, h2, h3⟩ := hf'.exists
    refine hqW (Or.inr ⟨(hSN x (htc x hx) q hqS).1, fun hqP => hzP (hPp q hqP z ⟨B, hB, h1, hq, h2, h3⟩)⟩)
  -- the push, square by square
  have hWs : ∀ s ⊆ t, IsOpen (W ∪ ⋃ x ∈ s, Q x \ P) := fun s _ => M.isOpen.union (isOpen_biUnion fun x _ => (hQo x).sdiff isClosed_closure)
  have hup : ∀ s ⊆ t, ∀ B ∈ 𝓑, ∀ z ∈ B.source, ∀ z' ∈ B.source, (B z).1 = (B z').1 → (B z).2 ≤ (B z').2 → z ∈ W ∪ (⋃ x ∈ s, Q x \ P) → z' ∈ W ∪ ⋃ x ∈ s, Q x \ P := by
    intro s hs B hB z hz z' hz' h1 h2 hzW
    by_contra hn
    obtain ⟨q, hq, hqW, h3, -, hf⟩ := G.exit hB hz hz' h1.le h2 (hWs s hs) hzW hn
    obtain ⟨x, hx, hqS, hf'⟩ := hlim s hs q (fun w => w ∈ B.source ∧ (B w).1 = (B q).1 ∧ (B w).2 ≤ (B q).2) (hf.mono fun w ⟨h4, h5, h6, h7⟩ => by
      have hwW : w ∉ W := fun h => hqW (Or.inl (M.fut w h q ⟨B, hB, h5, hq, h7.1, h7.2⟩))
      obtain ⟨x, hx, h8⟩ := mem_iUnion₂.1 (h4.resolve_left hwW)
      exact ⟨⟨x, hx, h8.1, h8.2⟩, hwW, h5, le_antisymm h7.1 (by linarith [h6.1]), h7.2⟩)
    have hxc := htc x (hs hx)
    obtain ⟨h9, h10, h11, h12⟩ := hSN x hxc q hqS
    obtain ⟨w, ⟨hwQ, hwP, h4, h5, h6⟩, hw⟩ := (hf'.and_eventually (G.compare hB (hβ x hxc) hq h10)).exists
    have h7 : ((β x) q).1 = ((β x) w).1 := le_antisymm (hw.2.2.1 h5.ge) (hw.1 h5.le)
    refine hqW (Or.inr (mem_iUnion₂.2 ⟨x, hx, ⟨h10, by rw [h7]; exact hwQ.2.1, h12⟩, fun hqP => hwP (hPp q hqP w ⟨B, hB, h4, hq, h5.le, h6⟩)⟩))
  have hsh : ∀ s ⊆ t, Sh W (W ∪ ⋃ x ∈ s, Q x \ P) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simpa using Sh.refl M.isOpen
    | insert k s hks ih =>
      intro hs
      have hs' : s ⊆ t := (Finset.subset_insert k s).trans hs
      have hkt : k ∈ t := hs (Finset.mem_insert_self k s)
      have hkc := htc k hkt
      have h0 := hr k hkc
      have h0' := hη0 k hkc
      have h0'' := hηr k hkc
      refine (ih hs').trans ?_
      have hT : ∀ {x y}, x ∈ Icc (((β k) k).1 - 2 * r k) (((β k) k).1 + 2 * r k) → ((β k) k).2 - η k ≤ y → y ≤ ((β k) k).2 + 2 * r k →
          (x, y) ∈ (β k).target := fun {x y} hx hy hy' =>
        hlot k hkc x y (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by rw [abs_le]; constructor <;> linarith)
      have hupk : ∀ s' ⊆ t, ∀ x ∈ Icc (((β k) k).1 - 2 * r k) (((β k) k).1 + 2 * r k), ∀ y y', ((β k) k).2 - η k ≤ y →
          (β k).symm (x, y) ∈ W ∪ (⋃ x ∈ s', Q x \ P) → y ≤ y' → y' ≤ ((β k) k).2 + 2 * r k → (β k).symm (x, y') ∈ W ∪ ⋃ x ∈ s', Q x \ P := by
        intro s' hs' x hx y y' hy hW hyy hy'
        have h1 := read_pt (hT hx hy (hyy.trans hy'))
        have h2 := read_pt (hT hx (hy.trans hyy) hy')
        exact hup s' hs' _ (hβ k hkc) _ h1.1 _ h2.1 (by rw [h1.2.1, h2.2.1]) (by rw [h1.2.2, h2.2.2]; exact hyy) hW
      refine sh_of_chart (β k) (a₀ := ((β k) k).1 - 2 * r k) (a₁ := ((β k) k).1 + 2 * r k) (c₀ := ((β k) k).1 - r k) (c₁ := ((β k) k).1 + r k)
        (b := ((β k) k).2 - η k) (β := ((β k) k).2 + 2 * r k) (by linarith) (by linarith) (by linarith) (by linarith) ?_ (hWs s hs') (hWs _ hs) ?_ ?_ ?_ ?_
        (hupk s hs') (hupk _ hs)
      · rintro ⟨x, y⟩ ⟨hx, hy, hy'⟩
        exact hT hx hy hy'
      · exact union_subset_union_right _ (biUnion_subset_biUnion_left fun x hx => Finset.mem_insert_of_mem hx)
      · intro z hz hzn
        have hzW : z ∉ W := fun h => hzn (Or.inl h)
        obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hz.resolve_left hzW)
        rcases Finset.mem_insert.1 hx with rfl | hx
        · obtain ⟨h1, h2⟩ := hbd x hkt z hzx.1 hzx.2 hzW
          have h3 := abs_lt.1 hzx.1.2.1
          exact ⟨hzx.1.1, ⟨by linarith, by linarith⟩, h1, by linarith⟩
        · exact absurd (Or.inr (mem_iUnion₂.2 ⟨x, hx, hzx⟩)) hzn
      · intro x hx
        exact Or.inl ((hsq k hkc x _ (by rw [abs_lt]; constructor <;> linarith [hx.1, hx.2]) (by rw [abs_lt]; constructor <;> linarith)).2.1.2 (by linarith))
      · intro x hx h
        have h1 := hlow k hkt x (((β k) k).2 - η k) (by rw [abs_le]; constructor <;> linarith [hx.1, hx.2]) (by linarith) le_rfl
        rcases h with h | h
        · exact haW (M.fut.of_J h h1)
        · obtain ⟨_, _, h2⟩ := mem_iUnion₂.1 h
          exact h2.2 (subset_closure h1)
  have hE' : (⋃ x ∈ t, Q x \ P) = E := by
    refine Subset.antisymm (iUnion₂_subset fun x hx z hz => ⟨mem_iUnion₂.2 ⟨x, hx, hz.1⟩, hz.2⟩) ?_
    rintro z ⟨hz, hzP⟩
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 hz
    exact mem_iUnion₂.2 ⟨x, hx, hz, hzP⟩
  have h1 := hsh t (Finset.Subset.refl t)
  rw [hE'] at h1
  have h2 := M.max _ h1 hWEo hfut (Or.inr ⟨hcov hx₁, hcP x₁ hx₁⟩)
  exact (L.ps x₁ hx₁).1 h2

/-! ### The other family of lines -/

/-- The square with its two coordinates exchanged. -/
def sw (B : OpenPartialHomeomorph X (ℝ × ℝ)) : OpenPartialHomeomorph X (ℝ × ℝ) := B.transHomeomorph (Homeomorph.prodComm ℝ ℝ)

theorem sw_apply (B : OpenPartialHomeomorph X (ℝ × ℝ)) (x : X) : (sw B x).1 = (B x).2 ∧ (sw B x).2 = (B x).1 := ⟨rfl, rfl⟩

theorem step_sw : Step (sw '' 𝓑) x y ↔ Step 𝓑 x y := by
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, h1, h2, h3, h4⟩; exact ⟨B, hB, h1, h2, h4, h3⟩
  · rintro ⟨B, hB, h1, h2, h3, h4⟩; exact ⟨_, ⟨B, hB, rfl⟩, h1, h2, h4, h3⟩

theorem step_sw_eq : Step (sw '' 𝓑) = Step 𝓑 := by ext x y; exact step_sw

theorem Grid.sw (G : Grid 𝓑) : Grid (sw '' 𝓑) where
  small x V hV := by
    obtain ⟨B, hB, h⟩ := G.small x V hV
    exact ⟨_, ⟨B, hB, rfl⟩, h⟩
  target := by
    rintro _ ⟨B, hB, rfl⟩
    ext ⟨a, b⟩
    show (b, a) ∈ B.target ↔ _
    rw [G.mem_target hB]
    exact and_comm
  fst := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ q hq hq'
    exact G.snd B hB B' hB' q hq hq'
  snd := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ q hq hq'
    exact G.fst B hB B' hB' q hq hq'

theorem Chrono.sw (h : Chrono 𝓑) : Chrono (sw '' 𝓑) := by
  rintro _ ⟨B, hB, rfl⟩ x hx y hy h1 h2
  unfold J
  rw [step_sw_eq]
  exact h B hB x hx y hy h2 h1

theorem Maxi.sw (M : Maxi 𝓑 W) : Maxi (sw '' 𝓑) W := by
  refine ⟨M.isOpen, ?_, fun W' h1 h2 h3 => M.max W' h1 h2 ?_⟩
  · have := M.fut; unfold Fut at this ⊢; rwa [step_sw_eq]
  · unfold Fut at h3 ⊢; rwa [step_sw_eq] at h3

/-! ### The theorem -/

/-- **The theorem on surfaces with two transverse oriented foliations.** `X` a connected Hausdorff second countable surface, with squares `𝓑` that
preserve the two orders (`Grid`), without closed time-like curve (`Chrono`); `W₀` a non-empty open future set such that the future of every point is, off
`W₀`, in a compact set. Then `X` is homeomorphic to `W₀`. Closed leaves of either foliation are allowed. -/
theorem homeo_of_grid [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [PreconnectedSpace X] (G : Grid 𝓑) (hchr : Chrono 𝓑)
    {W₀ : Set X} (h0 : IsOpen W₀) (hf : Fut 𝓑 W₀) (hn : W₀.Nonempty)
    (hK : ∀ p, ∃ K, IsCompact K ∧ p ∈ K ∧ ∀ x ∈ K, ∀ y, Step 𝓑 x y → y ∉ W₀ → y ∈ K) : Nonempty (W₀ ≃ₜ X) := by
  obtain ⟨W, h1, h2, h3, h4⟩ := exists_maximal_sh (F := Fut 𝓑) (fun S hS x ⟨W, hW, hx⟩ y h => ⟨W, hW, hS W hW x hx y h⟩) h0 hf
  have M : Maxi 𝓑 W := ⟨h2, h3, h4⟩
  have hWu : W = univ := by
    by_contra hne
    have hcl : ¬ IsClosed W := fun hc => by
      rcases isClopen_iff.1 ⟨hc, h2⟩ with h | h
      · exact (hn.mono h1.1).ne_empty h
      · exact hne h
    obtain ⟨p, hpc, hpW⟩ : ∃ p ∈ closure W, p ∉ W := by
      by_contra hn
      push Not at hn
      exact hcl (isClosed_of_closure_subset hn)
    obtain ⟨B, hB, hpB, -⟩ := G.small p univ univ_mem
    obtain ⟨K, hKc, hpK, hKs⟩ := hK p
    have h5 := mt (M.false_of_both G hB hpB hpW hpc) not_false
    push Not at h5
    obtain ⟨r, hr, h5⟩ := h5
    by_cases h6 : ∃ w ∈ W, w ∈ B.source ∧ (B p).1 < (B w).1 ∧ (B w).1 < (B p).1 + r ∧ (B w).2 < (B p).2
    · have hps : PS (sw '' 𝓑) W p := ⟨hpW, hpc, _, ⟨B, hB, rfl⟩, hpB, r, hr, fun w hw hwB h7 h8 => h5 h6 w hw hwB h7 h8⟩
      obtain ⟨c, L⟩ := exists_loop G.sw M.sw hps hKc hpK fun x hx y hxy hy => hKs x hx y (step_sw.1 hxy) fun h => hy (h1.1 h)
      exact L.false G.sw hchr.sw M.sw
    · have hps : PS 𝓑 W p := ⟨hpW, hpc, B, hB, hpB, r, hr, fun w hw hwB h7 h8 => by
        by_contra h9
        exact h6 ⟨w, hw, hwB, h7, h8, not_le.1 h9⟩⟩
      obtain ⟨c, L⟩ := exists_loop G M hps hKc hpK fun x hx y hxy hy => hKs x hx y hxy fun h => hy (h1.1 h)
      exact L.false G hchr M
  obtain ⟨g⟩ := h1.homeo
  rw [hWu] at g
  exact ⟨g.trans (Homeomorph.Set.univ X)⟩

/-- **A non-empty compact set is not a future set**, if there is no closed time-like curve. -/
theorem no_compact_future (G : Grid 𝓑) (hchr : Chrono 𝓑) {K : Set X} (hKc : IsCompact K) (hKn : K.Nonempty) : ¬ Fut 𝓑 K := by
  classical
  intro hf
  set I : X → Set X := fun y => {x | ∃ B ∈ 𝓑, x ∈ B.source ∧ ∃ z ∈ B.source, (B x).1 < (B z).1 ∧ (B x).2 < (B z).2 ∧ J 𝓑 z y} with hI
  have hex : ∀ x ∈ K, ∃ y ∈ K, x ∈ I y := fun x hx => by
    obtain ⟨B, hB, hxB, -⟩ := G.small x univ univ_mem
    obtain ⟨δ, hδ, h⟩ := exists_near B hxB univ_mem
    obtain ⟨h1, h2, h3⟩ := read_pt (h ((B x).1 + δ / 2) ((B x).2 + δ / 2) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)).1
    exact ⟨_, hf x hx _ ⟨B, hB, hxB, h1, by rw [h2]; linarith, by rw [h3]; linarith⟩, B, hB, hxB, _, h1, by rw [h2]; linarith, by rw [h3]; linarith, .refl⟩
  have hIo : ∀ y, ∀ x ∈ I y, I y ∈ 𝓝 x := by
    rintro y x ⟨B, hB, hxB, z, hz, h1, h2, h3⟩
    filter_upwards [below_mem_nhds hxB h1 h2] with w hw
    exact ⟨B, hB, hw.1, z, hz, hw.2.1, hw.2.2, h3⟩
  choose! n hnK hn using hex
  obtain ⟨t, htK, hcov⟩ := hKc.elim_nhds_subcover (fun x => I (n x)) fun x hx => hIo _ _ (hn x hx)
  -- a strict order on the finitely many `n x`
  have hirr : ∀ y, y ∉ I y := by
    rintro y ⟨B, hB, hy, z, hz, h1, h2, h3⟩
    exact hchr B hB y hy z hz h1 h2 h3
  have htr : ∀ {x y z}, x ∈ I y → y ∈ I z → x ∈ I z := by
    rintro x y z ⟨B, hB, hx, w, hw, h1, h2, h3⟩ ⟨B', hB', hy, w', hw', h4, h5, h6⟩
    exact ⟨B, hB, hx, w, hw, h1, h2, (h3.tail ⟨B', hB', hy, hw', h4.le, h5.le⟩).trans h6⟩
  obtain ⟨x₀, hx₀⟩ := hKn
  obtain ⟨x₁, hx₁, -⟩ := mem_iUnion₂.1 (hcov hx₀)
  set T : Finset X := t.image n with hT
  haveI : Nonempty T := ⟨⟨n x₁, Finset.mem_image_of_mem n hx₁⟩⟩
  haveI : IsTrans T fun a b => (b : X) ∈ I a := ⟨fun a b d h h' => htr h' h⟩
  haveI : Std.Irrefl fun a b : T => (b : X) ∈ I a := ⟨fun a => hirr a⟩
  obtain ⟨m, -, hm⟩ := (Finite.wellFounded_of_trans_of_irrefl fun a b : T => (b : X) ∈ I a).has_min univ univ_nonempty
  obtain ⟨x, hx, hmx⟩ := Finset.mem_image.1 m.2
  obtain ⟨y, hy, hy'⟩ := mem_iUnion₂.1 (hcov (hmx ▸ hnK x (htK x hx) : (m : X) ∈ K))
  exact hm ⟨n y, Finset.mem_image_of_mem n hy⟩ (mem_univ _) hy'

end Cross


/-! ## 4. The squares of the two isotropic foliations at the regular de Sitter points and at the points of `S₂` -/

section Squares

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {ε : ℝ} {x y y' q : M} {V U N : Set M}
  {H H' : OpenPartialHomeomorph M (ℝ × ℝ)}

/-- **A square at `x`**: a flow box of the two foliations (`GX.ApexFlowBox.IsFlowBox`, `ε = 1`), for `A` or for `A` with `x` declared
singular: the arcs are those of `A`, and those of `A` that avoid `x` are arcs of the other structure. -/
def Sq (A : SingularHSStructure M) (x : M) (H : OpenPartialHomeomorph M (ℝ × ℝ)) : Prop :=
  ∃ A' : SingularHSStructure M, IsFlowBox A' 1 x H ∧ (∀ ε V y y', A'.IsoFutArcIn ε V y y' → A.IsoFutArcIn ε V y y') ∧
    (∀ ε V y y', x ∉ V → A.IsoFutArcIn ε V y y' → A'.IsoFutArcIn ε V y y') ∧ ∀ y ∈ H.source, y ≠ x → y ∈ A.regDeSitter

/-- **There are arbitrarily small squares at the regular de Sitter points and at the points of `S₂`.** -/
theorem exists_sq [T1Space M] (hx : x ∈ A.regDeSitter ∪ sTwo A) (hV : V ∈ 𝓝 x) : ∃ H, Sq A x H ∧ x ∈ H.source ∧ H.source ⊆ V := by
  rcases hx with hx | ⟨L, _, C, hC, hp, hd⟩
  · obtain ⟨p, hp, hl, hC⟩ := exists_isApexLink_declareAt hx
    obtain ⟨H, hH, hHV⟩ := exists_isFlowBox (ε := 1) hl hp (by rw [GammaLinkCircle.hasType_iff.1 hC]; rfl) (one_pow 2) hV
    refine ⟨H, ⟨_, hH, ?_, ?_, fun y hy hyx => ?_⟩, hH.mem, hHV⟩
    · rintro ε V y y' ⟨e, he, hd, c, a, b, hab, hc, h1, h2, h3, h4, h5⟩
      obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he
      refine ⟨e₀, he₀, by rwa [← hee], c, a, b, hab, hc, h1, h2, fun t ht => ⟨(hes ▸ (h3 t ht).1).1, ?_⟩, fun t ht t' ht' htt => ?_, h5⟩
      · rw [← hee, ← hee]; exact (h3 t ht).2
      · rw [← hee, ← hee]; exact h4 t ht t' ht' htt
    · rintro ε V y y' hxV ⟨e₀, he₀, hd, c, a, b, hab, hc, h1, h2, h3, h4, h5⟩
      exact ⟨_, ⟨e₀, he₀, rfl⟩, hd, c, a, b, hab, hc, h1, h2, fun t ht => ⟨by
        rw [OpenPartialHomeomorph.restrOpen_source]
        exact ⟨(h3 t ht).1, fun he => hxV (he ▸ h5 ht)⟩, (h3 t ht).2⟩, h4, h5⟩
    · have := hH.reg y hy hyx
      rw [regDeSitter_declareAt] at this
      exact this.1
  · obtain ⟨H, hH, hHV⟩ := exists_isFlowBox (ε := 1) hC hp hd (one_pow 2) hV
    exact ⟨H, ⟨A, hH, fun _ _ _ _ h => h, fun _ _ _ _ _ h => h, hH.reg⟩, hH.mem, hHV⟩

theorem Sq.target (h : Sq A x H) : H.target = Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 := by
  obtain ⟨A', hH, -⟩ := h; exact hH.target_eq

theorem Sq.mem_target (h : Sq A x H) {a b : ℝ} : (a, b) ∈ H.target ↔ (-1 < a ∧ a < 1) ∧ -1 < b ∧ b < 1 := by
  rw [h.target]; exact Iff.rfl

theorem Sq.mem (h : Sq A x H) : x ∈ H.source := by obtain ⟨A', hH, -⟩ := h; exact hH.mem
theorem Sq.center (h : Sq A x H) : H x = (0, 0) := by obtain ⟨A', hH, -⟩ := h; exact hH.center

theorem Sq.reg (h : Sq A x H) (hy : y ∈ H.source) (h0 : (H y).1 ≠ 0 ∨ (H y).2 ≠ 0) : y ∈ A.regDeSitter := by
  have := h.center
  obtain ⟨A', -, -, -, h1⟩ := h
  refine h1 y hy fun he => ?_
  rw [he, this] at h0
  simp at h0

/-- An arc in a flow box is in every set that contains the piece of the plaque between its ends. -/
theorem restrict_arc {A' : SingularHSStructure M} (hε : ε ^ 2 = 1) (hH : IsFlowBox A' ε x H) (h : A'.IsoFutArcIn ε H.source y y')
    (hV : ∀ w ∈ H.source, (H w).2 = (H y).2 → (H y).1 ≤ (H w).1 → (H w).1 ≤ (H y').1 → w ∈ V) : A'.IsoFutArcIn ε V y y' := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, h3, h4, h5⟩ := h
  refine ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, h3, h4, fun t ht => ?_⟩
  have h6 := hH.arc _ _ (isoFutArcIn_split hε he hd hc h3 h4 h5 ⟨le_rfl, hab⟩ ht ht.1)
  have h7 := hH.arc _ _ (isoFutArcIn_split hε he hd hc h3 h4 h5 ht ⟨hab, le_rfl⟩ ht.2)
  exact hV _ (h5 ht) h6.1 h6.2 h7.2

theorem restrict_chain {A' : SingularHSStructure M} (hε : ε ^ 2 = 1) (hH : IsFlowBox A' ε x H)
    (h : Relation.TransGen (A'.IsoFutArcIn ε H.source) y y')
    (hV : ∀ w ∈ H.source, (H w).2 = (H y).2 → (H y).1 ≤ (H w).1 → (H w).1 ≤ (H y').1 → w ∈ V) :
    Relation.TransGen (A'.IsoFutArcIn ε V) y y' := by
  induction h with
  | single h => exact .single (restrict_arc hε hH h hV)
  | @tail u v h1 h2 ih =>
    obtain ⟨i1, i2, -⟩ := hH.of_chain hε h1
    obtain ⟨j1, j2⟩ := hH.arc _ _ h2
    exact .tail (ih fun w hw a b c => hV w hw a b (c.trans j2)) (restrict_arc hε hH h2 fun w hw a b c => hV w hw (a.trans i1) (i2.trans b) c)

/-- **A horizontal segment of a square that avoids its centre is a chain of future `1`-arcs of `A` in every set that contains it.** -/
theorem Sq.horiz (h : Sq A x H) {a a' b : ℝ} (haa : a ≤ a') (ht : (a, b) ∈ H.target) (ht' : (a', b) ∈ H.target) (hxV : x ∉ V)
    (hV : ∀ s ∈ Icc a a', H.symm (s, b) ∈ V) : Relation.TransGen (A.IsoFutArcIn 1 V) (H.symm (a, b)) (H.symm (a', b)) := by
  obtain ⟨A', hH, h1, -, -⟩ := h
  obtain ⟨e1, e2, e3⟩ := read_pt ht
  obtain ⟨f1, f2, f3⟩ := read_pt ht'
  have key : Relation.TransGen (A'.IsoFutArcIn 1 V) (H.symm (a, b)) (H.symm (a', b)) := by
    refine restrict_chain (one_pow 2) hH (hH.chain (one_pow 2) e1 f1 (by rw [e3, f3]) (by rw [e2, f2]; exact haa) ?_) fun w hw i1 i2 i3 => ?_
    · by_contra hn
      push Not at hn
      rw [e2, e3, f2] at hn
      obtain ⟨rfl, hn⟩ := hn
      have h0 : a ≤ 0 ∧ 0 ≤ a' := by
        constructor
        · by_contra h; nlinarith [mul_pos (not_le.1 h) ((not_le.1 h).trans_le haa)]
        · by_contra h; nlinarith [mul_pos_of_neg_of_neg (haa.trans_lt (not_le.1 h)) (not_le.1 h)]
      have := hV 0 h0
      rw [← hH.center, H.left_inv hH.mem] at this
      exact hxV this
    · rw [e3] at i1
      rw [e2] at i2
      rw [f2] at i3
      have := hV (H w).1 ⟨i2, i3⟩
      rwa [← i1, pt_read hw] at this
  exact Relation.TransGen.mono (fun _ _ h => h1 _ _ _ _ h) key

/-- **A vertical segment**: the same for the future `(−1)`-arcs. -/
theorem Sq.vert (h : Sq A x H) {a b b' : ℝ} (hbb : b ≤ b') (ht : (a, b) ∈ H.target) (ht' : (a, b') ∈ H.target) (hxV : x ∉ V)
    (hV : ∀ s ∈ Icc b b', H.symm (a, s) ∈ V) : Relation.TransGen (A.IsoFutArcIn (-1) V) (H.symm (a, b)) (H.symm (a, b')) := by
  obtain ⟨A', hH, h1, -, -⟩ := h
  obtain ⟨e1, e2, e3⟩ := read_pt ht
  obtain ⟨f1, f2, f3⟩ := read_pt ht'
  have hs := hH.swap
  have key : Relation.TransGen (A'.IsoFutArcIn (-1) V) (H.symm (a, b)) (H.symm (a, b')) := by
    refine restrict_chain (by norm_num) hs (hs.chain (by norm_num) e1 f1 (show (H _).1 = (H _).1 by rw [e2, f2])
      (show (H _).2 ≤ (H _).2 by rw [e3, f3]; exact hbb) ?_) fun w hw i1 i2 i3 => ?_
    · show (H _).1 ≠ 0 ∨ 0 < (H _).2 * (H _).2
      by_contra hn
      push Not at hn
      rw [e2, e3, f3] at hn
      obtain ⟨rfl, hn⟩ := hn
      have h0 : b ≤ 0 ∧ 0 ≤ b' := by
        constructor
        · by_contra h; nlinarith [mul_pos (not_le.1 h) ((not_le.1 h).trans_le hbb)]
        · by_contra h; nlinarith [mul_pos_of_neg_of_neg (hbb.trans_lt (not_le.1 h)) (not_le.1 h)]
      have := hV 0 h0
      rw [← hH.center, H.left_inv hH.mem] at this
      exact hxV this
    · replace i1 : (H w).1 = (H _).1 := i1
      replace i2 : (H _).2 ≤ (H w).2 := i2
      replace i3 : (H w).2 ≤ (H _).2 := i3
      rw [e2] at i1
      rw [e3] at i2
      rw [f3] at i3
      have := hV (H w).2 ⟨i2, i3⟩
      rwa [← i1, pt_read (show w ∈ H.source from hw)] at this
  exact Relation.TransGen.mono (fun _ _ h => h1 _ _ _ _ h) key

theorem isOpen_near (a b δ : ℝ) : IsOpen {p : ℝ × ℝ | |p.1 - a| < δ ∧ |p.2 - b| < δ} := by
  have h1 : IsOpen {p : ℝ × ℝ | |p.1 - a| < δ} := isOpen_lt (by fun_prop) continuous_const
  have h2 : IsOpen {p : ℝ × ℝ | |p.2 - b| < δ} := isOpen_lt (by fun_prop) continuous_const
  exact h1.inter h2

/-- **A function that does not decrease along the arcs of one foliation does not decrease along the plaques**, near each point of the square. -/
theorem Sq.mono (h : Sq A x H) (hq : q ∈ H.source) (hU : U ∈ 𝓝 q) : ∃ δ > 0,
    (∀ a b, |a - (H q).1| < δ → |b - (H q).2| < δ → (a, b) ∈ H.target ∧ H.symm (a, b) ∈ U) ∧
    ∀ f : M → ℝ, ContinuousOn f U →
      ((∀ y y', A.IsoFutArcIn 1 U y y' → f y ≤ f y') → ∀ a a' b, |a - (H q).1| < δ → |a' - (H q).1| < δ → |b - (H q).2| < δ → a ≤ a' →
        f (H.symm (a, b)) ≤ f (H.symm (a', b))) ∧
      ((∀ y y', A.IsoFutArcIn (-1) U y y' → f y ≤ f y') → ∀ a b b', |a - (H q).1| < δ → |b - (H q).2| < δ → |b' - (H q).2| < δ → b ≤ b' →
        f (H.symm (a, b)) ≤ f (H.symm (a, b'))) := by
  obtain ⟨δ, hδ, hn⟩ := exists_near H hq hU
  have hU' : ∀ a b, |a - (H q).1| < δ → |b - (H q).2| < δ → ∀ ι : ℝ → ℝ × ℝ, Continuous ι → ι 0 = (a, b) → ∀ f : M → ℝ, ContinuousOn f U →
      Tendsto (fun t => f (H.symm (ι t))) (𝓝[>] 0) (𝓝 (f (H.symm (a, b)))) := by
    intro a b ha hb ι hι h0 f hf
    obtain ⟨h1, h2⟩ := hn a b ha hb
    have h3 : Tendsto ι (𝓝[>] 0) (𝓝 (a, b)) := h0 ▸ (hι.tendsto 0).mono_left nhdsWithin_le_nhds
    have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(ι t).1 - (H q).1| < δ ∧ |(ι t).2 - (H q).2| < δ := by
      have : IsOpen {p : ℝ × ℝ | |p.1 - (H q).1| < δ ∧ |p.2 - (H q).2| < δ} :=
        isOpen_near _ _ _
      exact h3.eventually (this.mem_nhds ⟨ha, hb⟩)
    refine (hf _ h2).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(H.continuousAt_symm h1).tendsto.comp h3, ?_⟩)
    filter_upwards [h4] with t ht using (hn _ _ ht.1 ht.2).2
  have hc := h.center
  refine ⟨δ, hδ, hn, fun f hf => ⟨fun hm a a' b ha ha' hb haa => ?_, fun hm a b b' ha hb hb' hbb => ?_⟩⟩
  · refine le_of_tendsto_of_tendsto (hU' a b ha hb (fun t => (a, b + t)) (by fun_prop) (by simp) f hf)
      (hU' a' b ha' hb (fun t => (a', b + t)) (by fun_prop) (by simp) f hf) ?_
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |b + t - (H q).2| < δ :=
      ((show Continuous fun t : ℝ => |b + t - (H q).2| by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using hb))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), b + t ≠ 0 := by
      rcases eq_or_ne b 0 with rfl | hb0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [zero_add]; exact ne_of_gt ht
      · exact ((show Continuous fun t : ℝ => b + t by fun_prop).continuousAt.eventually_ne (by simpa using hb0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with t h3 h4
    have hin : ∀ s ∈ Icc a a', |s - (H q).1| < δ := fun s hs => abs_lt.2 ⟨by linarith [(abs_lt.1 ha).1, hs.1], by linarith [(abs_lt.1 ha').2, hs.2]⟩
    have h5 := h.horiz (V := U \ {x}) haa (hn a _ ha h3).1 (hn a' _ ha' h3).1 (fun h => h.2 rfl) fun s hs => ⟨(hn s _ (hin s hs) h3).2, fun he => h4 (by
      have := (read_pt (hn s _ (hin s hs) h3).1).2.2
      rw [he, hc] at this; exact this.symm)⟩
    have : ∀ {u v}, Relation.TransGen (A.IsoFutArcIn 1 (U \ {x})) u v → f u ≤ f v := fun h => by
      induction h with
      | single h => exact hm _ _ (h.mono sdiff_subset)
      | tail _ h ih => exact ih.trans (hm _ _ (h.mono sdiff_subset))
    exact this h5
  · refine le_of_tendsto_of_tendsto (hU' a b ha hb (fun t => (a + t, b)) (by fun_prop) (by simp) f hf)
      (hU' a b' ha hb' (fun t => (a + t, b')) (by fun_prop) (by simp) f hf) ?_
    have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), |a + t - (H q).1| < δ :=
      ((show Continuous fun t : ℝ => |a + t - (H q).1| by fun_prop).continuousAt.eventually (gt_mem_nhds (by simpa using ha))).filter_mono nhdsWithin_le_nhds
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), a + t ≠ 0 := by
      rcases eq_or_ne a 0 with rfl | hb0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [zero_add]; exact ne_of_gt ht
      · exact ((show Continuous fun t : ℝ => a + t by fun_prop).continuousAt.eventually_ne (by simpa using hb0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, h2] with t h3 h4
    have hin : ∀ s ∈ Icc b b', |s - (H q).2| < δ := fun s hs => abs_lt.2 ⟨by linarith [(abs_lt.1 hb).1, hs.1], by linarith [(abs_lt.1 hb').2, hs.2]⟩
    have h5 := h.vert (V := U \ {x}) hbb (hn _ b h3 hb).1 (hn _ b' h3 hb').1 (fun h => h.2 rfl) fun s hs => ⟨(hn _ s h3 (hin s hs)).2, fun he => h4 (by
      have := (read_pt (hn _ s h3 (hin s hs)).1).2.1
      rw [he, hc] at this; exact this.symm)⟩
    have : ∀ {u v}, Relation.TransGen (A.IsoFutArcIn (-1) (U \ {x})) u v → f u ≤ f v := fun h => by
      induction h with
      | single h => exact hm _ _ (h.mono sdiff_subset)
      | tail _ h ih => exact ih.trans (hm _ _ (h.mono sdiff_subset))
    exact this h5

/-- **The coordinates of a square along the arcs of `A` inside it**, those through its centre included. -/
theorem Sq.arc [T1Space M] (h : Sq A x H) :
    (∀ y y', A.IsoFutArcIn 1 H.source y y' → (H y').2 = (H y).2 ∧ (H y).1 ≤ (H y').1) ∧
      ∀ y y', A.IsoFutArcIn (-1) H.source y y' → (H y').1 = (H y).1 ∧ (H y).2 ≤ (H y').2 := by
  obtain ⟨A', hH, -, h2, -⟩ := h
  -- both cases at once: `f` constant and `g` monotone along the arcs that avoid `x`
  have key : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ f g : M → ℝ, ContinuousOn f H.source → ContinuousOn g H.source →
      (∀ y y', A.IsoFutArcIn ε (H.source \ {x}) y y' → f y' = f y ∧ g y ≤ g y') →
      ∀ y y', A.IsoFutArcIn ε H.source y y' → f y' = f y ∧ g y ≤ g y' := by
    rintro ε hε f g hf hg hfg _ _ ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, h3, h4, h5⟩
    have hfc : ContinuousOn (fun t => f (c t)) (Icc a b) := hf.comp hc h5
    have hgc : ContinuousOn (fun t => g (c t)) (Icc a b) := hg.comp hc h5
    have sub : ∀ t t', a ≤ t → t ≤ t' → t' ≤ b → (∀ s ∈ Icc t t', c s ≠ x) → f (c t') = f (c t) ∧ g (c t) ≤ g (c t') := by
      intro t t' h6 h7 h8 h9
      refine hfg _ _ ?_
      obtain ⟨e', he', hd', c', a', b', hab', hc', h10, h11, h12, h13, h14⟩ := isoFutArcIn_split hε he hd hc h3 h4 h5 (t := t) (t' := t')
        ⟨h6, h7.trans h8⟩ ⟨h6.trans h7, h8⟩ h7
      have hsubI : Icc t t' ⊆ Icc a b := Icc_subset_Icc h6 h8
      have htI : t ∈ Icc a b := ⟨h6, h7.trans h8⟩
      refine ⟨e, he, isoLeaf_subset_deSitter hε hd (h3 t htI).2, c, t, t', h7, hc.mono hsubI, rfl, rfl, fun s hs => ⟨(h3 s (hsubI hs)).1, ?_⟩,
        fun s hs s' hs' => h4 s (hsubI hs) s' (hsubI hs'), fun s hs => ⟨h5 (hsubI hs), h9 s hs⟩⟩
      rw [isoLeaf_eq_of_mem hε hd (h3 t htI).2]
      exact (h3 s (hsubI hs)).2
    set S : Set ℝ := {t | t ∈ Icc a b ∧ c t = x} with hS
    have hSc : IsCompact S := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) fun t ht => ht.1
    rcases S.eq_empty_or_nonempty with h0 | h0
    · exact sub a b le_rfl hab le_rfl fun s hs he => by
        have : s ∈ S := ⟨hs, he⟩
        rw [h0] at this; exact this
    obtain ⟨s₁, ⟨hs₁, hx₁⟩, hmin⟩ := hSc.exists_isLeast h0
    obtain ⟨s₂, ⟨hs₂, hx₂⟩, hmax⟩ := hSc.exists_isGreatest h0
    have h1 : f x = f (c a) ∧ g (c a) ≤ g x := by
      rcases hs₁.1.eq_or_lt with h6 | h6
      · rw [h6, hx₁]; exact ⟨rfl, le_rfl⟩
      have hev : ∀ᶠ t in 𝓝[<] s₁, f (c t) = f (c a) ∧ g (c a) ≤ g (c t) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h6)] with t h7 h8
        exact sub a t le_rfl h8.le ((le_of_lt h7).trans hs₁.2) fun s hs he => absurd (hmin ⟨⟨hs.1, hs.2.trans ((le_of_lt h7).trans hs₁.2)⟩, he⟩)
          (not_le.2 (hs.2.trans_lt h7))
      have hle : 𝓝[<] s₁ ≤ 𝓝[Icc a b] s₁ := nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (lt_mem_nhds h6)] with t h7 h8 using ⟨h8.le, (le_of_lt h7).trans hs₁.2⟩)
      have t1 := (hfc s₁ hs₁).tendsto.mono_left hle
      have t2 := (hgc s₁ hs₁).tendsto.mono_left hle
      rw [hx₁] at t1 t2
      exact ⟨tendsto_nhds_unique t1 (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.1.symm)), ge_of_tendsto t2 (hev.mono fun t ht => ht.2)⟩
    have h2 : f (c b) = f x ∧ g x ≤ g (c b) := by
      rcases hs₂.2.eq_or_lt with h6 | h6
      · rw [← h6, hx₂]; exact ⟨rfl, le_rfl⟩
      have hev : ∀ᶠ t in 𝓝[>] s₂, f (c b) = f (c t) ∧ g (c t) ≤ g (c b) := by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h6)] with t h7 h8
        exact sub t b (hs₂.1.trans (le_of_lt h7)) h8.le le_rfl fun s hs he => absurd (hmax ⟨⟨(hs₂.1.trans (le_of_lt h7)).trans hs.1, hs.2⟩, he⟩)
          (not_le.2 (lt_of_lt_of_le h7 hs.1))
      have hle : 𝓝[>] s₂ ≤ 𝓝[Icc a b] s₂ := nhdsWithin_le_of_mem (by
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h6)] with t h7 h8 using ⟨hs₂.1.trans (le_of_lt h7), h8.le⟩)
      have t1 := (hfc s₂ hs₂).tendsto.mono_left hle
      have t2 := (hgc s₂ hs₂).tendsto.mono_left hle
      rw [hx₂] at t1 t2
      exact ⟨tendsto_nhds_unique (tendsto_const_nhds.congr' (hev.mono fun t ht => ht.1)) t1, le_of_tendsto t2 (hev.mono fun t ht => ht.2)⟩
    exact ⟨h2.1.trans h1.1, h1.2.trans h2.2⟩
  constructor
  · exact key 1 (one_pow 2) (fun w => (H w).2) (fun w => (H w).1) (continuous_snd.comp_continuousOn H.continuousOn) (continuous_fst.comp_continuousOn H.continuousOn)
      fun y y' h => hH.arc _ _ ((h2 _ _ _ _ (fun h => h.2 rfl) h).mono sdiff_subset)
  · exact key (-1) (by norm_num) (fun w => (H w).1) (fun w => (H w).2) (continuous_fst.comp_continuousOn H.continuousOn) (continuous_snd.comp_continuousOn H.continuousOn)
      fun y y' h => hH.arc_neg _ _ ((h2 _ _ _ _ (fun h => h.2 rfl) h).mono sdiff_subset)

/-- **Two squares give the same local orders**, for each coordinate. -/
theorem Sq.compat [T1Space M] {x' : M} (h : Sq A x H) (h' : Sq A x' H') (hq : q ∈ H.source) (hq' : q ∈ H'.source) :
    ∀ᶠ p in 𝓝 (q, q), ((H p.1).1 ≤ (H p.2).1 → (H' p.1).1 ≤ (H' p.2).1) ∧ ((H p.1).2 ≤ (H p.2).2 → (H' p.1).2 ≤ (H' p.2).2) := by
  obtain ⟨δ, hδ, hn, hm⟩ := h.mono hq (H'.open_source.mem_nhds hq')
  have c1 : ContinuousOn (fun w => (H' w).1) H'.source := continuous_fst.comp_continuousOn H'.continuousOn
  have c2 : ContinuousOn (fun w => (H' w).2) H'.source := continuous_snd.comp_continuousOn H'.continuousOn
  obtain ⟨a1, a2⟩ := h'.arc
  have near : ∀ᶠ w in 𝓝 q, w ∈ H.source ∧ |(H w).1 - (H q).1| < δ ∧ |(H w).2 - (H q).2| < δ := by
    have hc := H.continuousAt hq
    have : IsOpen {p : ℝ × ℝ | |p.1 - (H q).1| < δ ∧ |p.2 - (H q).2| < δ} :=
      isOpen_near _ _ _
    exact (show ∀ᶠ w in 𝓝 q, w ∈ H.source from H.open_source.mem_nhds hq).and (hc.eventually (this.mem_nhds (by simp [hδ])))
  filter_upwards [near.prod_nhds near] with ⟨y, y'⟩ ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩
  dsimp only at h1 h2 h3 h4 h5 h6 ⊢
  -- constancy of each coordinate of `H'` along the lines of the other family
  have v1 : ∀ a b b', |a - (H q).1| < δ → |b - (H q).2| < δ → |b' - (H q).2| < δ → (H' (H.symm (a, b))).1 = (H' (H.symm (a, b'))).1 := by
    have up : ∀ a b b', |a - (H q).1| < δ → |b - (H q).2| < δ → |b' - (H q).2| < δ → b ≤ b' → (H' (H.symm (a, b))).1 = (H' (H.symm (a, b'))).1 :=
      fun a b b' i1 i2 i3 i4 => le_antisymm ((hm _ c1).2 (fun y y' h => (a2 y y' h).1.ge) a b b' i1 i2 i3 i4)
        (neg_le_neg_iff.1 ((hm _ c1.neg).2 (fun y y' h => neg_le_neg (a2 y y' h).1.le) a b b' i1 i2 i3 i4))
    intro a b b' i1 i2 i3
    rcases le_total b b' with i4 | i4
    · exact up a b b' i1 i2 i3 i4
    · exact (up a b' b i1 i3 i2 i4).symm
  have v2 : ∀ a a' b, |a - (H q).1| < δ → |a' - (H q).1| < δ → |b - (H q).2| < δ → (H' (H.symm (a, b))).2 = (H' (H.symm (a', b))).2 := by
    have up : ∀ a a' b, |a - (H q).1| < δ → |a' - (H q).1| < δ → |b - (H q).2| < δ → a ≤ a' → (H' (H.symm (a, b))).2 = (H' (H.symm (a', b))).2 :=
      fun a a' b i1 i2 i3 i4 => le_antisymm ((hm _ c2).1 (fun y y' h => (a1 y y' h).1.ge) a a' b i1 i2 i3 i4)
        (neg_le_neg_iff.1 ((hm _ c2.neg).1 (fun y y' h => neg_le_neg (a1 y y' h).1.le) a a' b i1 i2 i3 i4))
    intro a a' b i1 i2 i3
    rcases le_total a a' with i4 | i4
    · exact up a a' b i1 i2 i3 i4
    · exact (up a' a b i2 i1 i3 i4).symm
  constructor
  · intro h7
    have := (hm _ c1).1 (fun y y' h => (a1 y y' h).2) _ _ (H y').2 h2 h5 h6 h7
    rwa [← v1 _ _ _ h2 h3 h6, pt_read h1, pt_read h4] at this
  · intro h7
    have := (hm _ c2).2 (fun y y' h => (a2 y y' h).2) (H y').1 _ _ h5 h3 h6 h7
    rwa [← v2 _ _ _ h2 h5 h3, pt_read h1, pt_read h4] at this

/-- **Beside the centre**: from `y = (a, b)` to `y′ = (a′, b′)`, `a ≤ a′`, `b ≤ b′`, `a ≠ 0`, `b′ ≠ 0`, a future causal path of the regular part. -/
theorem Sq.path (h : Sq A x H) (hy : y ∈ H.source) (hy' : y' ∈ H.source) (h1 : (H y).1 ≤ (H y').1) (h2 : (H y).2 ≤ (H y').2)
    (h3 : (H y).1 ≠ 0) (h4 : (H y').2 ≠ 0) : A.FutPathRel y y' := by
  obtain ⟨A', hH, h5, -⟩ := h
  obtain ⟨w, -, -, -, h6, h7⟩ := hH.pass_beside (one_pow 2) hy hy' h1 h2 h3 h4
  have up : ∀ {ε u v}, Relation.TransGen (A'.IsoFutArcIn ε H.source) u v → A.FutPathRel u v := fun h =>
    (isoFutLeafRel_of_chain (Relation.TransGen.mono (fun _ _ h => h5 _ _ _ _ h) h)).futPathRel
  exact (up h6).trans (up h7)

end Squares


/-! ### The reversed time -/

section Flip

variable {X : Type*} [TopologicalSpace X] {𝓑 : Set (OpenPartialHomeomorph X (ℝ × ℝ))} {N P : Set X} {x y : X}

/-- The square with the two coordinates reversed. -/
def fl (B : OpenPartialHomeomorph X (ℝ × ℝ)) : OpenPartialHomeomorph X (ℝ × ℝ) := B.transHomeomorph (Homeomorph.neg (ℝ × ℝ))

theorem fl_apply (B : OpenPartialHomeomorph X (ℝ × ℝ)) (x : X) : (fl B x).1 = -(B x).1 ∧ (fl B x).2 = -(B x).2 := ⟨rfl, rfl⟩

theorem step_fl : Step (fl '' 𝓑) x y ↔ Step 𝓑 y x := by
  constructor
  · rintro ⟨_, ⟨B, hB, rfl⟩, h1, h2, h3, h4⟩
    rw [(fl_apply B x).1, (fl_apply B y).1] at h3
    rw [(fl_apply B x).2, (fl_apply B y).2] at h4
    exact ⟨B, hB, h2, h1, neg_le_neg_iff.1 h3, neg_le_neg_iff.1 h4⟩
  · rintro ⟨B, hB, h1, h2, h3, h4⟩
    refine ⟨_, ⟨B, hB, rfl⟩, h2, h1, ?_, ?_⟩
    · rw [(fl_apply B x).1, (fl_apply B y).1]; exact neg_le_neg h3
    · rw [(fl_apply B x).2, (fl_apply B y).2]; exact neg_le_neg h4

theorem Grid.fl (G : Grid 𝓑) : Grid (fl '' 𝓑) where
  small x V hV := by
    obtain ⟨B, hB, h⟩ := G.small x V hV
    exact ⟨_, ⟨B, hB, rfl⟩, h⟩
  target := by
    rintro _ ⟨B, hB, rfl⟩
    ext ⟨a, b⟩
    show (-a, -b) ∈ B.target ↔ _
    rw [G.mem_target hB]
    show _ ↔ (-1 < a ∧ a < 1) ∧ -1 < b ∧ b < 1
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  fst := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ q hq hq'
    have := (continuous_swap.tendsto (q, q)).eventually (G.fst B hB B' hB' q hq hq')
    filter_upwards [this] with p hp h
    exact neg_le_neg (hp (neg_le_neg_iff.1 h))
  snd := by
    rintro _ ⟨B, hB, rfl⟩ _ ⟨B', hB', rfl⟩ q hq hq'
    have := (continuous_swap.tendsto (q, q)).eventually (G.snd B hB B' hB' q hq hq')
    filter_upwards [this] with p hp h
    exact neg_le_neg (hp (neg_le_neg_iff.1 h))

/-- An open set is a future set if no limit of points of it before a point of a square is outside. -/
theorem Grid.fut_of_limit (G : Grid 𝓑) (ho : IsOpen N)
    (h : ∀ B ∈ 𝓑, ∀ q ∈ B.source, ∀ᶠ z in 𝓝 q, z ∈ N → z ∈ B.source → (B z).1 ≤ (B q).1 → (B z).2 ≤ (B q).2 → q ∈ N) : Fut 𝓑 N := by
  rintro x hx y ⟨B, hB, hxB, hyB, h1, h2⟩
  by_contra hy
  obtain ⟨q, hq, hqW, -, -, hf⟩ := G.exit hB hxB hyB h1 h2 ho hx hy
  obtain ⟨z, ⟨h3, h4, -, h5⟩, h6⟩ := (hf.and_eventually (h B hB q hq)).exists
  exact hqW (h6 h3 h4 h5.1 h5.2)

theorem Grid.past_of_limit (G : Grid 𝓑) (ho : IsOpen N)
    (h : ∀ B ∈ 𝓑, ∀ q ∈ B.source, ∀ᶠ z in 𝓝 q, z ∈ N → z ∈ B.source → (B q).1 ≤ (B z).1 → (B q).2 ≤ (B z).2 → q ∈ N) : Past 𝓑 N := by
  have : Fut (GX.DSShapesRegular.fl '' 𝓑) N := by
    refine G.fl.fut_of_limit ho ?_
    rintro _ ⟨B, hB, rfl⟩ q hq
    filter_upwards [h B hB q hq] with z hz h1 h2 h3 h4
    exact hz h1 h2 (neg_le_neg_iff.1 h3) (neg_le_neg_iff.1 h4)
  exact fun y hy x hxy => this y hy x (step_fl.2 hxy)

theorem Chrono.fl (h : Chrono 𝓑) : Chrono (fl '' 𝓑) := by
  rintro _ ⟨B, hB, rfl⟩ x hx y hy h1 h2 hJ
  refine h B hB y hy x hx (neg_lt_neg_iff.1 h1) (neg_lt_neg_iff.1 h2) ?_
  have : ∀ {u v}, J (GX.DSShapesRegular.fl '' 𝓑) u v → J 𝓑 v u := fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact ih.head (step_fl.1 h)
  exact this hJ

end Flip

/-! ## 5. The atlas of squares of an open set of regular points and points of `S₂` -/

section Atlas

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {E N : Set M} {x y : E}

/-- A chart of `M` read on an open set `E`. -/
def res (hE : IsOpen E) [Nonempty E] (H : OpenPartialHomeomorph M (ℝ × ℝ)) : OpenPartialHomeomorph E (ℝ × ℝ) :=
  (hE.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : E → M)).trans H

variable {H : OpenPartialHomeomorph M (ℝ × ℝ)}

theorem res_apply (hE : IsOpen E) [Nonempty E] (x : E) : res hE H x = H x := rfl

theorem mem_res_source {hE : IsOpen E} [Nonempty E] : x ∈ (res hE H).source ↔ (x : M) ∈ H.source := by simp [res]

theorem res_target {hE : IsOpen E} [Nonempty E] (h : H.source ⊆ E) : (res hE H).target = H.target := by
  ext p
  simp only [res, OpenPartialHomeomorph.trans_target, mem_inter_iff, mem_preimage]
  refine and_iff_left_of_imp fun hp => ?_
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_target, Subtype.range_coe]
  exact h (H.map_target hp)

/-- **The atlas**: the squares contained in `E`. -/
def sqAtlas (A : SingularHSStructure M) (hE : IsOpen E) [Nonempty E] : Set (OpenPartialHomeomorph E (ℝ × ℝ)) :=
  {B | ∃ x H, Sq A x H ∧ H.source ⊆ E ∧ B = res hE H}

theorem grid_sqAtlas [T1Space M] (hE : IsOpen E) [Nonempty E] (hEs : E ⊆ A.regDeSitter ∪ sTwo A) : Grid (sqAtlas A hE) where
  small x V hV := by
    obtain ⟨W, hW, hWV⟩ := (mem_nhds_subtype _ _ _).1 hV
    obtain ⟨H, h1, h2, h3⟩ := exists_sq (hEs x.2) (inter_mem hW (hE.mem_nhds x.2))
    exact ⟨_, ⟨x, H, h1, fun y hy => (h3 hy).2, rfl⟩, mem_res_source.2 h2, fun y hy => hWV (h3 (mem_res_source.1 hy)).1⟩
  target := by
    rintro _ ⟨x, H, h1, h2, rfl⟩
    rw [res_target h2, h1.target]
  fst := by
    rintro _ ⟨x, H, h1, h2, rfl⟩ _ ⟨x', H', h1', h2', rfl⟩ q hq hq'
    have := (h1.compat h1' (mem_res_source.1 hq) (mem_res_source.1 hq')).mono fun p hp => hp.1
    exact ((continuous_subtype_val.prodMap continuous_subtype_val).tendsto (q, q)).eventually this
  snd := by
    rintro _ ⟨x, H, h1, h2, rfl⟩ _ ⟨x', H', h1', h2', rfl⟩ q hq hq'
    have := (h1.compat h1' (mem_res_source.1 hq) (mem_res_source.1 hq')).mono fun p hp => hp.2
    exact ((continuous_subtype_val.prodMap continuous_subtype_val).tendsto (q, q)).eventually this

/-- In a non-empty open set of the domain of a square there are points off the two axes. -/
theorem exists_off {X : Type*} [TopologicalSpace X] {B B' : OpenPartialHomeomorph X (ℝ × ℝ)} {O : Set X} (hO : IsOpen O) (hn : O.Nonempty)
    (hB : O ⊆ B.source) (hB' : O ⊆ B'.source) : ∃ z ∈ O, (B z).1 ≠ 0 ∧ (B' z).2 ≠ 0 := by
  have one : ∀ {B : OpenPartialHomeomorph X (ℝ × ℝ)} {O : Set X}, IsOpen O → O.Nonempty → O ⊆ B.source → ∀ g : ℝ × ℝ → ℝ, Continuous g →
      (∀ a b : ℝ, ∀ δ > 0, ∃ a' b', |a' - a| < δ ∧ |b' - b| < δ ∧ g (a', b') ≠ 0) → ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ z ∈ O', g (B z) ≠ 0 := by
    intro B O hO ⟨z, hz⟩ hB g hg hgp
    refine ⟨O ∩ (B.source ∩ B ⁻¹' {p | g p ≠ 0}), inter_subset_left, hO.inter (B.isOpen_inter_preimage (isOpen_ne_fun hg continuous_const)), ?_,
      fun z hz => hz.2.2⟩
    obtain ⟨δ, hδ, h⟩ := exists_near B (hB hz) (hO.mem_nhds hz)
    obtain ⟨a', b', h1, h2, h3⟩ := hgp (B z).1 (B z).2 δ hδ
    obtain ⟨h4, h5⟩ := h a' b' h1 h2
    refine ⟨_, h5, B.map_target h4, ?_⟩
    show g (B _) ≠ 0
    rw [B.right_inv h4]; exact h3
  obtain ⟨O₁, h1, h2, h3, h4⟩ := one hO hn hB Prod.fst continuous_fst fun a b δ hδ => by
    rcases eq_or_ne a 0 with rfl | h
    · exact ⟨δ / 2, b, by rw [sub_zero, abs_of_pos (by linarith)]; linarith, by simpa using hδ, by show δ / 2 ≠ 0; positivity⟩
    · exact ⟨a, b, by simpa using hδ, by simpa using hδ, h⟩
  obtain ⟨O₂, h5, -, ⟨z, hz⟩, h8⟩ := one h2 h3 (h1.trans hB') Prod.snd continuous_snd fun a b δ hδ => by
    rcases eq_or_ne b 0 with rfl | h
    · exact ⟨a, δ / 2, by simpa using hδ, by rw [sub_zero, abs_of_pos (by linarith)]; linarith, by show δ / 2 ≠ 0; positivity⟩
    · exact ⟨a, b, by simpa using hδ, by simpa using hδ, h⟩
  exact ⟨z, h1 (h5 hz), h4 z (h5 hz), h8 z hz⟩

/-- **No closed causal curve of the regular part in `E`, so no closed time-like curve through the points of `S₂`**: such a curve can be moved beside them. -/
theorem chrono_sqAtlas [T1Space M] (hE : IsOpen E) [Nonempty E] (hEs : E ⊆ A.regDeSitter ∪ sTwo A)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ γ 0 ∈ E) : Chrono (sqAtlas A hE) := by
  have G := grid_sqAtlas (A := A) hE hEs
  -- the points strictly after a point `w ≠ 0` of a square to which a path goes from `u`
  set Q : E → Set E := fun u => {v | ∃ B ∈ sqAtlas A hE, v ∈ B.source ∧ ∃ w ∈ B.source, (B w).1 ≠ 0 ∧ (B w).1 < (B v).1 ∧ (B w).2 < (B v).2 ∧ A.FutPathRel u w} with hQ
  have path : ∀ B ∈ sqAtlas A hE, ∀ z ∈ B.source, ∀ z' ∈ B.source, (B z).1 ≤ (B z').1 → (B z).2 ≤ (B z').2 → (B z).1 ≠ 0 → (B z').2 ≠ 0 →
      A.FutPathRel (z : M) z' := by
    rintro _ ⟨x, H, h1, h2, rfl⟩ z hz z' hz' h3 h4 h5 h6
    exact h1.path (mem_res_source.1 hz) (mem_res_source.1 hz') h3 h4 h5 h6
  have hQf : ∀ u, Fut (sqAtlas A hE) (Q u) := by
    rintro u v ⟨B, hB, hvB, w, hwB, h1, h2, h3, h4⟩ v' ⟨B', hB', hvB', hv', h5, h6⟩
    -- a point strictly before `v` in `B'`, strictly after `w` in `B`
    obtain ⟨δ, hδ, hn⟩ := exists_near B' hvB' (above_mem_nhds hvB h2 h3)
    set O : Set E := {z | (z ∈ B.source ∧ (B w).1 < (B z).1 ∧ (B w).2 < (B z).2) ∧ z ∈ B'.source ∧ (B' z).1 < (B' v).1 ∧ (B' z).2 < (B' v).2} with hO
    have hOo : IsOpen O := (B.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_Ioi (s := Ioi (B w).1) (t := Ioi (B w).2))).inter
      (B'.isOpen_inter_preimage (isOpen_Iio.prod isOpen_Iio (s := Iio (B' v).1) (t := Iio (B' v).2)))
    have hOn : O.Nonempty := by
      obtain ⟨h7, h8⟩ := hn ((B' v).1 - δ / 2) ((B' v).2 - δ / 2) (by rw [abs_lt]; constructor <;> linarith) (by rw [abs_lt]; constructor <;> linarith)
      obtain ⟨e1, e2, e3⟩ := read_pt h7
      exact ⟨_, h8, e1, by rw [e2]; linarith, by rw [e3]; linarith⟩
    obtain ⟨z, ⟨⟨hz1, hz2, hz3⟩, hz4, hz5, hz6⟩, hz7, hz8⟩ := exists_off hOo hOn (fun z hz => hz.2.1) (fun z hz => hz.1.1) (B := B') (B' := B)
    exact ⟨B', hB', hv', z, hz4, hz7, hz5.trans_le h5, hz6.trans_le h6, h4.trans (path B hB w hwB z hz1 hz2.le hz3.le h1 hz8)⟩
  intro B hB x hx y hy h1 h2 hJ
  -- a point strictly between `x` and `y`
  obtain ⟨u, ⟨hu, ⟨hu1, hu2⟩, hu3, hu4⟩, hu5, hu6⟩ : ∃ z ∈ B.source ∩ B ⁻¹' (Ioo (B x).1 (B y).1 ×ˢ Ioo (B x).2 (B y).2), (B z).1 ≠ 0 ∧ (B z).2 ≠ 0 := by
    refine exists_off (B.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)) ?_ inter_subset_left inter_subset_left
    have hxt := G.mem_of hB hx
    have hyt := G.mem_of hB hy
    have ht : (((B x).1 + (B y).1) / 2, ((B x).2 + (B y).2) / 2) ∈ B.target := (G.mem_target hB).2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    obtain ⟨e1, e2, e3⟩ := read_pt ht
    exact ⟨_, e1, ⟨by rw [e2]; linarith, by rw [e2]; linarith⟩, by rw [e3]; linarith, by rw [e3]; linarith⟩
  have huu : A.FutPathRel (u : M) u := path B hB u hu u hu le_rfl le_rfl hu5 hu6
  obtain ⟨B', hB', hxB', w, hw, h3, h4, h5, h6⟩ := (hQf u).of_J (show y ∈ Q u from ⟨B, hB, hy, u, hu, hu5, hu2, hu4, huu⟩) hJ
  -- a point near `x`, after `w` and before `u`
  set O : Set E := {z | (z ∈ B'.source ∧ (B' w).1 < (B' z).1 ∧ (B' w).2 < (B' z).2) ∧ z ∈ B.source ∧ (B z).1 < (B u).1 ∧ (B z).2 < (B u).2} with hO
  have hOo : IsOpen O := (B'.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_Ioi (s := Ioi (B' w).1) (t := Ioi (B' w).2))).inter
    (B.isOpen_inter_preimage (isOpen_Iio.prod isOpen_Iio (s := Iio (B u).1) (t := Iio (B u).2)))
  obtain ⟨z, ⟨⟨hz1, hz2, hz3⟩, hz4, hz5, hz6⟩, hz7, hz8⟩ := exists_off hOo ⟨x, ⟨hxB', h4, h5⟩, hx, hu1, hu3⟩ (fun z hz => hz.2.1) (fun z hz => hz.1.1) (B := B) (B' := B')
  have h7 := path B hB z hz4 u hu hz5.le hz6.le hz7 hu6
  have h8 := h6.trans (path B' hB' w hw z hz1 hz2.le hz3.le h3 hz8)
  obtain ⟨γ, h9, h10, -⟩ := PosposSurvival.exists_ccc_of_futPathRel h8 h7 fun he => by
    rw [show u = z from Subtype.ext he] at hz5
    exact lt_irrefl _ hz5
  exact hc ⟨γ, h9, h10 ▸ u.2⟩

/-- **A half-leaf of the regular part contained in `E` is a causal chain.** -/
theorem J_of_leaf [T1Space M] (hE : IsOpen E) [Nonempty E] (hEs : E ⊆ A.regDeSitter ∪ sTwo A) (hsat : ∀ p ∈ E, ∀ w, A.IsoFutLeafRel 1 p w → w ∈ E)
    (h : A.IsoFutLeafRel 1 (x : M) y) : J (sqAtlas A hE) x y := by
  have hε : (1 : ℝ) ^ 2 = 1 := one_pow 2
  have arc : ∀ {u v : M} (hu : u ∈ E) (hv : v ∈ E), A.IsoFutArc 1 u v → J (sqAtlas A hE) ⟨u, hu⟩ ⟨v, hv⟩ := by
    rintro _ _ hu hv ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, h3, h4⟩
    have hcE : ∀ t ∈ Icc a b, c t ∈ E := fun t ht => hsat _ hu _ (.single
      (isoFutArcIn_split hε he hd hc h3 h4 (mapsTo_univ _ _) ⟨le_rfl, hab⟩ ht ht.1).isoFutArc)
    set f : ℝ → E := fun t => if ht : t ∈ Icc a b then ⟨c t, hcE t ht⟩ else ⟨c a, hu⟩ with hf
    have hfv : ∀ t (ht : t ∈ Icc a b), f t = ⟨c t, hcE t ht⟩ := fun t ht => dif_pos ht
    have key := rel_of_local_Icc (R := J (sqAtlas A hE)) (f := f) (fun h h' => h.trans h') hab fun t ht => by
      obtain ⟨H, h5, h6, h7⟩ := exists_sq (hEs (hcE t ht)) (hE.mem_nhds (hcE t ht))
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht) (H.open_source.mem_nhds h6))
      refine ⟨δ, hδ, fun s hs s' hs' h8 h9 hss => ?_⟩
      have hin : ∀ r ∈ Icc s s', c r ∈ H.source := fun r hr => hball ⟨by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [(abs_lt.1 h8).1, hr.1], by linarith [(abs_lt.1 h9).2, hr.2]⟩, hs.1.trans hr.1, hr.2.trans hs'.2⟩
      have hsub : Icc s s' ⊆ Icc a b := Icc_subset_Icc hs.1 hs'.2
      have h10 : A.IsoFutArcIn 1 H.source (c s) (c s') := by
        refine ⟨e, he, isoLeaf_subset_deSitter hε hd (h3 s hs).2, c, s, s', hss, hc.mono hsub, rfl, rfl, fun r hr => ⟨(h3 r (hsub hr)).1, ?_⟩,
          fun r hr r' hr' => h4 r (hsub hr) r' (hsub hr'), fun r hr => hin r hr⟩
        rw [isoLeaf_eq_of_mem hε hd (h3 s hs).2]
        exact (h3 r (hsub hr)).2
      obtain ⟨h11, h12⟩ := h5.arc.1 _ _ h10
      rw [hfv s hs, hfv s' hs']
      exact .single ⟨_, ⟨_, H, h5, h7, rfl⟩, mem_res_source.2 (hin s ⟨le_rfl, hss⟩), mem_res_source.2 (hin s' ⟨hss, le_rfl⟩), h12, h11.ge⟩
    rwa [hfv a ⟨le_rfl, hab⟩, hfv b ⟨hab, le_rfl⟩] at key
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  replace h : A.IsoFutLeafRel 1 x y := h
  induction h with
  | single h => exact arc hx hy h
  | @tail u v h1 h2 ih =>
    have hu := hsat x hx _ h1
    exact (ih hu).trans (arc hu hy h2)

/-- **A guard of `N` at `q`**: near `q`, functions that do not increase along the future arcs of the two foliations, the values of which decide
that `q ∈ N` when a point of `N` before `q` has larger ones. -/
def Guard (A : SingularHSStructure M) (N : Set M) (q : M) : Prop :=
  ∃ U ∈ 𝓝 q, ∃ (ι : Type) (f : ι → M → ℝ), (∀ i, ContinuousOn (f i) U ∧ ∀ ε : ℝ, ε ^ 2 = 1 → ∀ y y', A.IsoFutArcIn ε U y y' → f i y' ≤ f i y) ∧
    ∀ w ∈ U, w ∈ N → (∀ i, f i q ≤ f i w) → q ∈ N

theorem Guard.near {q x : M} (h : Guard A N q) (hH : Sq A x H) (hq : q ∈ H.source) :
    ∀ᶠ z in 𝓝 q, z ∈ N → z ∈ H.source → (H z).1 ≤ (H q).1 → (H z).2 ≤ (H q).2 → q ∈ N := by
  obtain ⟨U, hU, ι, f, hf, hN⟩ := h
  obtain ⟨δ, hδ, hn, hm⟩ := hH.mono hq hU
  have hc := H.continuousAt hq
  filter_upwards [hU, hc.eventually ((isOpen_near (H q).1 (H q).2 δ).mem_nhds (by simp [hδ]))] with z hz ⟨h1, h2⟩ hzN hzH h3 h4
  refine hN z hz hzN fun i => ?_
  obtain ⟨m1, m2⟩ := hm (fun w => -f i w) (hf i).1.neg
  have h5 := m1 (fun y y' h => neg_le_neg ((hf i).2 1 (one_pow 2) y y' h)) (H z).1 (H q).1 (H z).2 h1 (by simpa using hδ) h2 h3
  have h6 := m2 (fun y y' h => neg_le_neg ((hf i).2 (-1) (by norm_num) y y' h)) (H q).1 (H z).2 (H q).2 (by simpa using hδ) h2 (by simpa using hδ) h4
  rw [pt_read hzH] at h5
  rw [pt_read hq] at h6
  linarith

/-- The same for the reversed time. -/
theorem Guard.near_past {q x : M} (h : Guard (antipodal A) N q) (hH : Sq A x H) (hq : q ∈ H.source) :
    ∀ᶠ z in 𝓝 q, z ∈ N → z ∈ H.source → (H q).1 ≤ (H z).1 → (H q).2 ≤ (H z).2 → q ∈ N := by
  obtain ⟨U, hU, ι, f, hf, hN⟩ := h
  obtain ⟨δ, hδ, hn, hm⟩ := hH.mono hq hU
  have hc := H.continuousAt hq
  filter_upwards [hU, hc.eventually ((isOpen_near (H q).1 (H q).2 δ).mem_nhds (by simp [hδ]))] with z hz ⟨h1, h2⟩ hzN hzH h3 h4
  refine hN z hz hzN fun i => ?_
  obtain ⟨m1, m2⟩ := hm (f i) (hf i).1
  have rev : ∀ ε : ℝ, ε ^ 2 = 1 → ∀ y y', A.IsoFutArcIn ε U y y' → f i y ≤ f i y' := fun ε hε y y' h => by
    refine (hf i).2 (-ε) (neg_sq_eq_one hε) y' y (isoFutArcIn_of_antipodal (neg_sq_eq_one hε) ?_)
    rw [neg_neg, show antipodal (antipodal A) = A from DeSitterSideFullTurn.neg_neg_eq A]
    exact h
  have h5 := m1 (rev 1 (one_pow 2)) (H q).1 (H z).1 (H z).2 (by simpa using hδ) h1 h2 h3
  have h6 := m2 (rev (-1) (by norm_num)) (H q).1 (H q).2 (H z).2 (by simpa using hδ) (by simpa using hδ) h2 h4
  rw [pt_read hzH] at h5
  rw [pt_read hq] at h6
  linarith

end Atlas


/-! ## 6. The ends -/

/-- **An open set of `Y × ℝ` the fibres of which are non-empty and connected is homeomorphic to `Y × ℝ`.** -/
theorem nonempty_product {Y : Type*} [TopologicalSpace Y] [TopologicalSpace.PseudoMetrizableSpace Y] [SecondCountableTopology Y] {O : Set (Y × ℝ)}
    (hO : IsOpen O) (hn : ∀ y, ∃ t, (y, t) ∈ O) (hc : ∀ y t t' r, (y, t) ∈ O → (y, t') ∈ O → t ≤ r → r ≤ t' → (y, r) ∈ O) : Nonempty (O ≃ₜ Y × ℝ) := by
  set q : O → Y := fun p => (p : Y × ℝ).1 with hq
  set R : O → O → Prop := fun p p' => q p = q p' ∧ (p : Y × ℝ).2 < (p' : Y × ℝ).2 with hR
  have hqc : Continuous q := continuous_fst.comp continuous_subtype_val
  have hfo : LineFoliation.IsFibreOrder q R :=
    ⟨fun h => h.1, fun x h => lt_irrefl _ h.2, fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩, fun {x y} h hne => by
      have : (x : Y × ℝ).2 ≠ (y : Y × ℝ).2 := fun h' => hne (Subtype.ext (Prod.ext h h'))
      exact this.lt_or_gt.imp (fun h' => ⟨h, h'⟩) fun h' => ⟨h.symm, h'⟩⟩
  have hoo : LineFoliation.IsOpenOrder q R := by
    have : {p : {p : O × O // q p.1 = q p.2} | R p.1.1 p.1.2} = {p | (p.1.1 : Y × ℝ).2 < (p.1.2 : Y × ℝ).2} := by
      ext p; exact and_iff_right p.2
    unfold LineFoliation.IsOpenOrder
    rw [this]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  rcases isEmpty_or_nonempty O with hE | hE
  · haveI : IsEmpty Y := ⟨fun y => by obtain ⟨t, ht⟩ := hn y; exact hE.false ⟨_, ht⟩⟩
    exact ⟨Homeomorph.empty⟩
  set e : OpenPartialHomeomorph O (Y × ℝ) := hO.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph (Subtype.val : O → Y × ℝ) with he
  have hconn : ∀ y, IsPreconnected (q ⁻¹' {y}) := fun y => by
    set I : Set ℝ := {t | (y, t) ∈ O} with hI
    have hIo : I.OrdConnected := ⟨fun t ht t' ht' r hr => hc y t t' r ht ht' hr.1 hr.2⟩
    have h1 : Continuous fun t : I => (⟨(y, (t : ℝ)), t.2⟩ : O) := by fun_prop
    haveI : PreconnectedSpace I := Subtype.preconnectedSpace hIo.isPreconnected
    have h2 : q ⁻¹' {y} = range fun t : I => (⟨(y, (t : ℝ)), t.2⟩ : O) := by
      ext ⟨⟨y', t⟩, h⟩
      constructor
      · rintro rfl; exact ⟨⟨t, h⟩, rfl⟩
      · rintro ⟨t, h⟩; exact congrArg q h.symm
    rw [h2]
    exact isPreconnected_range h1
  obtain ⟨Ψ, -⟩ := LineFoliation.exists_homeomorph_of_local hfo hoo hqc (fun y => by obtain ⟨t, ht⟩ := hn y; exact ⟨⟨_, ht⟩, rfl⟩) hconn
    (fun x => LineFoliation.exists_lineBox_of_chart e (fun _ _ => rfl) (fun x _ y _ h => and_iff_right h) (x := x) (by simp [he]))
  exact ⟨Ψ⟩

section Ends

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionShapes GX.RegionShapesTachyon GX.RegionAnnulus

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {E N T Z : Set M} {x y z q : M} {ε : ℝ}

/-- Along an arc of `A` in `U`, a function that is read locally in the charts as one that does not increase along the leaves does not increase. -/
theorem le_of_arc (hε : ε ^ 2 = 1) {U : Set M} {f : M → ℝ}
    (h : ∀ u ∈ U, ∀ e ∈ A.atlas, u ∈ e.source → e u ∈ HS.piece 2 .deSitter → ∀ᶠ p in 𝓝 (u, u), e p.2 ∈ isoLeaf ε (e p.1) → DSLe (e p.1) (e p.2) → f p.2 ≤ f p.1)
    (hy : A.IsoFutArcIn ε U x y) : f y ≤ f x := by
  obtain ⟨e, he, hd, c, a, b, hab, hc, rfl, rfl, h3, h4, h5⟩ := hy
  refine rel_of_local_Icc (R := fun u v => f v ≤ f u) (f := c) (fun h h' => h'.trans h) hab fun t ht => ?_
  have hdt := isoLeaf_subset_deSitter hε hd (h3 t ht).2
  have h6 := (h _ (h5 ht) e he (h3 t ht).1 hdt)
  rw [nhds_prod_eq] at h6
  obtain ⟨O, hO, h6⟩ := mem_prod_same_iff.1 h6
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhdsWithin_iff.1 ((hc t ht) hO)
  refine ⟨δ, hδ, fun s hs s' hs' h8 h9 hss => ?_⟩
  refine h6 (show (c s, c s') ∈ O ×ˢ O from ⟨hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs⟩, hball ⟨by rwa [Metric.mem_ball, Real.dist_eq], hs'⟩⟩) ?_ (h4 s hs s' hs' hss)
  dsimp only
  rw [isoLeaf_eq_of_mem hε hd (h3 s hs).2]
  exact (h3 s' hs').2

/-- **A gauge that decreases to the future does not increase along the arcs.** -/
theorem le_of_down (hε : ε ^ 2 = 1) {U : Set M} {f : M → ℝ} (h : ∀ u ∈ U, Down A ε f u) (hy : A.IsoFutArcIn ε U x y) : f y ≤ f x := by
  refine le_of_arc hε (fun u hu e he hue hed => ?_) hy
  obtain ⟨v, h1, -, h2⟩ := (h u hu).chart hε he hue
  have h3 : ∀ᶠ w in 𝓝 u, f w = gz v (e w) ∧ e w ∈ HS.piece 2 .deSitter ∧ Causal.Flat.minkB (isoDir ε ((e w : HS 2) : 𝕄)) v < 0 := by
    refine h1.and ((show ∀ᶠ w in 𝓝 u, e w ∈ HS.piece 2 .deSitter from (e.continuousAt hue).preimage_mem_nhds (HS.isOpen_deSitter.mem_nhds hed)).and ?_)
    have h4 : ContinuousAt (fun σ : HS 2 => Causal.Flat.minkB (isoDir ε (σ : 𝕄)) v) (e u) := by
      have h5 : Continuous fun w : 𝕄 => Causal.Flat.minkB w v := by simp only [minkB_coords]; fun_prop
      have h6 : ContinuousAt (fun σ : HS 2 => ((isoField ε σ : HS 2) : 𝕄)) (e u) := TachyonPassage.continuousAt_coe_isoField hε hed
      refine (h5.continuousAt.comp h6).congr ?_
      filter_upwards [HS.isOpen_deSitter.mem_nhds hed] with σ hσ
      exact congrArg (fun w => Causal.Flat.minkB w v) (TachyonPassage.coe_isoField_dS hε hσ)
    exact (ContinuousAt.comp (f := e) h4 (e.continuousAt hue)).eventually (gt_mem_nhds h2)
  filter_upwards [h3.prod_nhds h3] with ⟨w, w'⟩ ⟨⟨h4, h5, h6⟩, h7, h8, _⟩ h9 h10
  dsimp only at h9 h10 ⊢
  obtain ⟨s, hs⟩ := (isoLeaf_eq_range_isoCurve ε (e w)).subset h9
  rw [h4, h7, ← hs]
  have hs0 : 0 ≤ s := by
    have := (dsLe_isoCurve_iff hε h5 (s := 0) (s' := s)).1 (by rw [isoCurve_zero, hs]; exact h10)
    exact this
  rw [gz_isoCurve hε h5]
  have h11 : gz v (e w) = (Real.sqrt (Causal.Flat.minkQ ((e w : HS 2) : 𝕄)))⁻¹ * (Causal.Flat.minkB ((e w : HS 2) : 𝕄) v + 0 * Causal.Flat.minkB (isoDir ε ((e w : HS 2) : 𝕄)) v) := by
    rw [← gz_isoCurve hε h5, isoCurve_zero]
  rw [h11]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  nlinarith [mul_nonneg hs0 (neg_nonneg.2 h6.le)]

/-- **A neighbourhood of an end `z` in `E`**: `N ⊆ E` is open, contains the points of `E` near `z`, is guarded at each point of `E`, and the future
`1`-half-leaves of its points, which are regular, end in `Z`. -/
structure EndNbd (A : SingularHSStructure M) (E Z : Set M) (z : M) (N : Set M) : Prop where
  isOpen : IsOpen N
  sub : N ⊆ E
  near : ∀ᶠ w in 𝓝 z, w ∈ E → w ∈ N
  guard : ∀ q ∈ E, Guard A N q
  ends : ∀ w ∈ N, w ∈ A.regDeSitter ∧ ∃ z' ∈ Z, FutureEnd A 1 w z'

/-- **At an isolated end** of sign `b`. `z` is BTZ-like or extreme BTZ-like, of sign `b`; the structure is `A` for `b = true`, the antipodal one for `b = false`; `E` is open and contains a punctured neighbourhood of `z`, not `z`: in every
neighbourhood of `z` there is an `EndNbd`, homeomorphic to `Circle × ℝ`: a sublevel of the gauge. -/
theorem exists_endNbd_isolated [T2Space M] {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (hz : A.IsApexLink z C)
    {b : Bool} (hC : IsolatedType C b) (hzE : z ∉ E) (hE : ∀ᶠ q in 𝓝 z, q ≠ z → q ∈ E) {V : Set M} (hV : V ∈ 𝓝 z) :
    ∃ N ⊆ V, EndNbd (cond b A (antipodal A)) E {z} z N ∧ Nonempty (N ≃ₜ Circle × ℝ) := by
  have hzr := LeafSink.notMem_regDeSitter_of_isApexLink hz
  set B := cond b A (antipodal A) with hB
  have hBr : B.regDeSitter = A.regDeSitter := by cases b; exacts [regDeSitter_antipodal A, rfl]
  have hends : ∀ᶠ q in 𝓝 z, q ∈ A.regDeSitter → FutureEnd B 1 q z := by
    cases b
    · filter_upwards [pastEnd_near_isolated hz hC (ε := -1) (by norm_num) hV] with q hq hqd
      have h1 := congrFun (congrFun (futureEnd_antipodal (A := A) (ε := -1) (by norm_num)) q) z
      rw [neg_neg] at h1
      exact h1 ▸ (hq hqd).1
    · filter_upwards [futureEnd_near_isolated hz hC (one_pow 2) hV] with q hq hqd using (hq hqd).1
  have hV' : {q | q ∈ V ∧ (q ≠ z → q ∈ E) ∧ (q ∈ A.regDeSitter → FutureEnd B 1 q z)} ∈ 𝓝 z :=
    (show ∀ᶠ q in 𝓝 z, q ∈ V from hV).and (hE.and hends)
  obtain ⟨Δ, φ, hx, hφ, h0⟩ := hz
  haveI := C.nonempty
  haveI : CompactSpace L := C.isCircle.some.symm.compactSpace
  have hπ := Real.pi_pos
  have hN : φ z = BiSusp.north L := BiSusp.eq_north_of_ht h0
  obtain ⟨δ₁, hδ₁, hδπ, hsub⟩ := PhotonSides.exists_ht_subset C (U := φ '' ({q | q ∈ V ∧ (q ≠ z → q ∈ E) ∧ (q ∈ A.regDeSitter → FutureEnd B 1 q z)} ∩ φ.source)) (by
    rw [← hN]
    exact φ.image_mem_nhds hx (inter_mem hV' (φ.open_source.mem_nhds hx)))
  obtain ⟨t₀, ht₀, hg⟩ := gauge_near (A := A) (ε := 1) Δ hC (one_pow 2) hφ
  obtain ⟨t₀', ht₀', hg'⟩ := gauge_near (A := A) (ε := -1) Δ hC (by norm_num) hφ
  obtain ⟨t₁, c, a1, a2, a3, τ, hτc, hτ, δ, hδ, hδc⟩ := exists_level_susp Δ hC (lt_min hδ₁ (lt_min ht₀ ht₀'))
  have hsmall : ∀ y, BiSusp.ht y ≤ t₁ → y ∈ φ.target ∧ φ.symm y ∈ V ∧ (φ.symm y ≠ z → φ.symm y ∈ E) ∧ (φ.symm y ∈ A.regDeSitter → FutureEnd B 1 (φ.symm y) z) := fun y hy => by
    obtain ⟨u, hu, rfl⟩ := hsub (show BiSusp.ht y < δ₁ from hy.trans_lt (a3.trans_le (min_le_left _ _)))
    rw [φ.left_inv hu.2]
    exact ⟨φ.map_source hu.2, hu.1.1, hu.1.2.1, hu.1.2.2⟩
  set h : M → ℝ := fun u => LeafSinkExtreme.photonGauge Δ (φ u) with hh
  set W : Set M := φ.source ∩ φ ⁻¹' {y | 0 < BiSusp.ht y ∧ BiSusp.ht y < t₁} with hWdef
  have hWo : IsOpen W := φ.isOpen_inter_preimage
    ((isOpen_lt continuous_const BiSusp.continuous_ht).inter (isOpen_lt BiSusp.continuous_ht continuous_const))
  have hWd : ∀ u ∈ W, u ∈ A.regDeSitter ∧ Down B 1 h u ∧ Down B (-1) h u := fun u hu => by
    obtain ⟨k1, k2⟩ := hg u hu.1 hu.2.1 (hu.2.2.trans (a3.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
    obtain ⟨-, k3⟩ := hg' u hu.1 hu.2.1 (hu.2.2.trans (a3.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
    cases b
    · refine ⟨k1, ?_, k2⟩
      have k4 : Down (antipodal A) (- -1) h u := k3
      rwa [neg_neg] at k4
    · exact ⟨k1, k2, k3⟩
  have hhc : ContinuousOn h W := fun u hu => by
    obtain ⟨e, he, hue, hed, v, hv⟩ := (hWd u hu).2.1.gaugeAt
    have h2 : ContinuousAt (gz v) (e u) := by
      have : Continuous fun v' : 𝕄 => Causal.Flat.minkB v' v := by
        simp only [minkB_coords]; fun_prop
      exact this.continuousAt.comp (continuousAt_dsHat hed)
    exact ((ContinuousAt.comp (g := gz v) h2 (e.continuousAt hue)).congr hv.symm).continuousWithinAt
  set m : L → ℝ → M := fun l t => φ.symm (pt l t) with hm
  have hmt : ∀ l t, 0 ≤ t → t ≤ t₁ → pt l t ∈ φ.target := fun l t h1 h2 => (hsmall _ (by
    rw [pt, BiSusp.ht_mk, coe_projIcc_of_mem ⟨h1, h2.trans a2.le⟩]; exact h2)).1
  have hφm : ∀ l t, 0 ≤ t → t ≤ t₁ → φ (m l t) = pt l t := fun l t h1 h2 => φ.right_inv (hmt l t h1 h2)
  have hmW : ∀ l t, 0 < t → t < t₁ → m l t ∈ W := fun l t h1 h2 => by
    refine ⟨φ.map_target (hmt l t h1.le h2.le), ?_⟩
    show 0 < BiSusp.ht (φ (m l t)) ∧ BiSusp.ht (φ (m l t)) < t₁
    rw [hφm l t h1.le h2.le, ht_pt l h1 (h2.trans a2)]; exact ⟨h1, h2⟩
  have hWm : ∀ u ∈ W, ∃ l t, 0 < t ∧ t < t₁ ∧ u = m l t := fun u hu => by
    obtain ⟨l, hl⟩ := exists_eq_pt hu.2.1
    exact ⟨l, _, hu.2.1, hu.2.2, by rw [hm]; show u = φ.symm (pt l _); rw [← hl, φ.left_inv hu.1]⟩
  have hhm : ∀ l t, 0 < t → t < t₁ → (h (m l t) < c ↔ t < τ l) := fun l t h1 h2 => by
    have : h (m l t) = LeafSinkExtreme.photonGauge Δ (pt l t) := by rw [hh]; show LeafSinkExtreme.photonGauge Δ (φ _) = _; rw [hφm l t h1.le h2.le]
    rw [this]; exact ((hτ l).2.2 t h1 h2.le).1
  have hmz : ∀ l, m l 0 = z := fun l => by
    have : pt l 0 = BiSusp.north L := BiSusp.eq_north_of_ht (by
      rw [pt, BiSusp.ht_mk, coe_projIcc_of_mem ⟨le_rfl, hπ.le⟩])
    rw [hm]; show φ.symm (pt l 0) = z; rw [this, ← hN, φ.left_inv hx]
  set D : Set M := {u | u ∈ W ∧ h u < c} with hD
  have hDo : IsOpen D := by
    have : D = W ∩ h ⁻¹' Iio c := rfl
    rw [this]; exact hhc.isOpen_inter_preimage hWo isOpen_Iio
  have hWz : ∀ u ∈ W, u ≠ z := fun u hu he => hzr (he ▸ (hWd u hu).1)
  -- a compact set between `D` and `W ∪ {z}`
  have hcl : closure D ⊆ insert z W := by
    have hK : IsCompact ((fun q : L × ℝ => m q.1 (q.2 * τ q.1)) '' (univ ×ˢ Icc 0 1)) := by
      refine (isCompact_univ.prod isCompact_Icc).image_of_continuousOn ?_
      refine φ.continuousOn_symm.comp (f := fun q : L × ℝ => pt q.1 (q.2 * τ q.1)) ?_ fun q hq => hmt q.1 _
        (mul_nonneg hq.2.1 (hτ q.1).1.le) ((mul_le_of_le_one_left (hτ q.1).1.le hq.2.2).trans (hτ q.1).2.1.le)
      exact (continuous_pt.comp (f := fun q : L × ℝ => (q.1, q.2 * τ q.1)) (by fun_prop)).continuousOn
    refine (closure_minimal ?_ hK.isClosed).trans ?_
    · intro u hu
      obtain ⟨l, t, h1, h2, rfl⟩ := hWm u hu.1
      have h3 : t ≤ τ l := ((hhm l t h1 h2).1 hu.2).le
      refine ⟨(l, t / τ l), ⟨trivial, div_nonneg h1.le (hτ l).1.le, (div_le_one (hτ l).1).2 h3⟩, ?_⟩
      show m l (t / τ l * τ l) = m l t
      rw [div_mul_cancel₀ _ (hτ l).1.ne']
    · rintro _ ⟨⟨l, r⟩, ⟨-, hr0, hr1⟩, rfl⟩
      show m l (r * τ l) ∈ _
      rcases hr0.eq_or_lt with rfl | hr0
      · rw [zero_mul, hmz]; exact mem_insert _ _
      exact Or.inr (hmW l _ (mul_pos hr0 (hτ l).1) ((mul_le_of_le_one_left (hτ l).1.le hr1).trans_lt (hτ l).2.1))
  have hDs : ∀ u ∈ D, u ∈ V ∧ u ∈ E ∧ FutureEnd B 1 u z := fun u hu => by
    obtain ⟨l, t, h1, h2, rfl⟩ := hWm u hu.1
    obtain ⟨-, h3, h4, h5⟩ := hsmall (pt l t) (by rw [ht_pt l h1 (h2.trans a2)]; exact h2.le)
    exact ⟨h3, h4 (hWz _ hu.1), h5 (hWd _ hu.1).1⟩
  refine ⟨D, fun u hu => (hDs u hu).1, ⟨hDo, fun u hu => (hDs u hu).2.1, ?_, fun q hq => ?_, fun w hw => ⟨hBr ▸ (hWd w hw.1).1, z, rfl, (hDs w hw).2.2⟩⟩, ?_⟩
  · have : ∀ᶠ q in 𝓝 z, BiSusp.ht (φ q) < min t₁ δ :=
      (BiSusp.continuous_ht.continuousAt.comp (φ.continuousAt hx)).eventually_lt continuousAt_const
        (by show BiSusp.ht (φ z) < _; rw [h0]; exact lt_min a1 hδ)
    filter_upwards [φ.open_source.mem_nhds hx, this] with q hq hqt hqE
    have hqz : q ≠ z := fun h => hzE (h ▸ hqE)
    have hq0 : 0 < BiSusp.ht (φ q) := lt_of_le_of_ne (BiSusp.ht_mem _).1 fun h' =>
      hqz (φ.injOn hq hx (by rw [hN, BiSusp.eq_north_of_ht h'.symm]))
    exact ⟨⟨hq, hq0, hqt.trans_le (min_le_left _ _)⟩, hδc _ hq0 (hqt.trans_le (min_le_right _ _))⟩
  · by_cases hqW : q ∈ W
    · refine ⟨W, hWo.mem_nhds hqW, Unit, fun _ => h, fun _ => ⟨hhc, fun ε hε y y' hy => ?_⟩, fun w hw hwD hle => ⟨hqW, (hle ()).trans_lt hwD.2⟩⟩
      rcases eq_or_eq_neg_of_sq_eq_sq ε 1 (by rw [hε, one_pow]) with rfl | rfl
      · exact le_of_down hε (fun u hu => (hWd u hu).2.1) hy
      · exact le_of_down hε (fun u hu => (hWd u hu).2.2) hy
    · have hqc : q ∉ closure D := fun h' => (hcl h').elim (fun h' => hzE (h' ▸ hq)) hqW
      exact ⟨(closure D)ᶜ, isClosed_closure.isOpen_compl.mem_nhds hqc, Empty, fun i => i.elim, fun i => i.elim, fun w hw hwD => absurd (subset_closure hwD) hw⟩
  · -- the band `{0 < t < τ l}`
    set O : Set (L × ℝ) := {q | 0 < q.2 ∧ q.2 < τ q.1} with hO
    have hOo : IsOpen O := (isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd (hτc.comp continuous_fst))
    haveI : TopologicalSpace.MetrizableSpace L := C.isCircle.some.isEmbedding.metrizableSpace
    haveI : SecondCountableTopology L := C.isCircle.some.isEmbedding.secondCountableTopology
    obtain ⟨g⟩ := nonempty_product hOo (fun l => ⟨τ l / 2, by have := (hτ l).1; constructor <;> simp only <;> linarith⟩)
      fun l t t' r h1 h2 h3 h4 => ⟨h1.1.trans_le h3, h4.trans_lt h2.2⟩
    have hOt : ∀ q ∈ O, q.2 < t₁ := fun q hq => hq.2.trans (hτ q.1).2.1
    -- the open embedding of the band
    set j : O → L × Ioo (0 : ℝ) Real.pi := fun q => (q.1.1, ⟨q.1.2, q.2.1, (hOt q q.2).trans a2⟩) with hj
    have hje : IsOpenEmbedding j := by
      refine .of_continuous_injective_isOpenMap (by fun_prop) (fun q q' h' => ?_) ?_
      · simp only [hj, Prod.mk.injEq, Subtype.mk.injEq] at h'
        exact Subtype.ext (Prod.ext h'.1 h'.2)
      · have h1 : IsOpenEmbedding (Prod.map id Subtype.val : L × Ioo (0 : ℝ) Real.pi → L × ℝ) := IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
        have h2 : IsOpenEmbedding ((Prod.map id Subtype.val : L × Ioo (0 : ℝ) Real.pi → L × ℝ) ∘ j) := hOo.isOpenEmbedding_subtypeVal
        exact (h1.of_comp _ h2).isOpenMap
    have hre := HyphypNonPositive.isOpenEmbedding_regMap.comp hje
    have hrv : ∀ q : O, (HyphypNonPositive.regMap ∘ j) q = pt q.1.1 q.1.2 := fun q => by
      show BiSusp.mk _ _ = BiSusp.mk _ _
      congr 1
      exact Subtype.ext (LeafSinkLight.coe_proj q.2.1 ((hOt q q.2).trans a2)).symm
    have hrange : range (HyphypNonPositive.regMap ∘ j) = φ '' D := by
      ext y
      constructor
      · rintro ⟨q, rfl⟩
        rw [hrv]
        exact ⟨m q.1.1 q.1.2, ⟨hmW _ _ q.2.1 (hOt q q.2), (hhm _ _ q.2.1 (hOt q q.2)).2 q.2.2⟩, hφm _ _ q.2.1.le (hOt q q.2).le⟩
      · rintro ⟨u, hu, rfl⟩
        obtain ⟨l, t, h1, h2, rfl⟩ := hWm u hu.1
        exact ⟨⟨(l, t), h1, (hhm l t h1 h2).1 hu.2⟩, by rw [hrv, hφm l t h1.le h2.le]⟩
    have hDφ : D ⊆ φ.source := fun u hu => hu.1.1
    have he1 : IsEmbedding fun u : D => φ u := φ.isOpenEmbedding_restrict.isEmbedding.comp (IsEmbedding.inclusion hDφ)
    have he2 : range (fun u : D => φ u) = φ '' D := by ext y; simp
    have e1 : D ≃ₜ φ '' D := he1.toHomeomorph.trans (Homeomorph.setCongr he2)
    exact ⟨(e1.trans ((Homeomorph.setCongr hrange.symm).trans hre.isEmbedding.toHomeomorph.symm)).trans (g.trans (C.isCircle.some.prodCongr (Homeomorph.refl ℝ)))⟩

end Ends


section Circle

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionShapes GX.RegionShapesTachyon GX.RegionAnnulus
  GX.ExtLeafProduct GX.LeafEndsNoTachyon

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {E N T Z : Set M} {x y z q : M} {ε : ℝ}

/-- The points of `HS²` off which, in `∂ℍ²₊ ∖ J`, the product is negative. For `σ ∈ dS²`: the arc of `∂ℍ²₊` seen from `σ` is in `J`. -/
def Seen (J : Set (HS 2)) : Set (HS 2) := {σ | ∀ n ∈ HS.piece 2 .bdPlus, n ∉ J → Causal.Flat.minkB (σ : 𝕄) (n : 𝕄) < 0}

theorem isOpen_seen {J : Set (HS 2)} (hJ : IsOpen J) : IsOpen (Seen J) := by
  have h1 : IsClosed {p : HS 2 × HS 2 | (p.2 ∈ HS.piece 2 .bdPlus ∧ p.2 ∉ J) ∧ 0 ≤ Causal.Flat.minkB (p.1 : 𝕄) (p.2 : 𝕄)} := by
    have h : IsClosed {p : HS 2 × HS 2 | 0 ≤ Causal.Flat.minkB (p.1 : 𝕄) (p.2 : 𝕄)} := isClosed_le continuous_const (by simp only [minkB_coords]; fun_prop)
    exact ((HS.isClosed_bdPlus.preimage continuous_snd).inter (hJ.isClosed_compl.preimage continuous_snd)).inter h
  have h2 : Seen J = (Prod.fst '' {p : HS 2 × HS 2 | (p.2 ∈ HS.piece 2 .bdPlus ∧ p.2 ∉ J) ∧ 0 ≤ Causal.Flat.minkB (p.1 : 𝕄) (p.2 : 𝕄)})ᶜ := by
    ext σ
    constructor
    · rintro h ⟨⟨σ', n⟩, ⟨⟨h3, h4⟩, h5⟩, rfl⟩
      exact absurd (h n h3 h4) (not_lt.2 h5)
    · intro h n h3 h4
      by_contra h5
      exact h ⟨(σ, n), ⟨⟨h3, h4⟩, not_lt.1 h5⟩, rfl⟩
  rw [h2]
  exact (isClosedMap_fst_of_compactSpace _ h1).isOpen_compl

/-- The labels of a point of `dS²` are in the arc that it sees. -/
theorem isoField_mem_of_seen (hε : ε ^ 2 = 1) {J : Set (HS 2)} {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (h : σ ∈ Seen J) : isoField ε σ ∈ J := by
  by_contra hn
  have h1 := h _ (isoField_mem_bdPlus hε hσ) hn
  rw [TachyonPassage.coe_isoField_dS hε hσ, (isIsoNull_isoDir hε (minkQ_pos_of_mem_deSitter hσ)).2.2.2] at h1
  exact lt_irrefl _ h1

theorem gz_neg_iff {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (n : 𝕄) : gz n σ < 0 ↔ Causal.Flat.minkB (σ : 𝕄) n < 0 := by
  rw [gz, dsHat, Causal.Flat.minkB_smul_left]
  exact ⟨fun h => by
    by_contra hn
    exact absurd h (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 hn))),
    fun h => mul_neg_of_pos_of_neg (inv_pos.2 (Real.sqrt_pos.2 (minkQ_pos_of_mem_deSitter hσ))) h⟩

/-- **At a point of a circle of photons**, singular or not: in every neighbourhood there is an `EndNbd`, given by the arc of `∂ℍ²₊` seen from
the developed points. `E` is an open subset of `T`. -/
theorem exists_endNbd_circle [CompactSpace M] {H : Set M} (h : SideLocal.Hyps A T H Z true) (hE : IsOpen E) (hET : E ⊆ T)
    (hz : z ∈ Z) {V : Set M} (hV : V ∈ 𝓝 z) : ∃ N ⊆ V, EndNbd A E Z z N := by
  have hA := h.surface
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  letI : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  have hT := h.sides.mem_ds
  have hZP := HyphypRegular.subset_photonPart_of_mem h.component
  have hN := h.nearSide
  have hTo := hA.isOpen_of_mem_dsRegions hT
  obtain ⟨V₀, hV₀, dev, hd⟩ := hN.dev z hz
  obtain ⟨W₁, hW₁, hW₁s⟩ := HypDegreeLightlike.exists_nhds_inter_sing hA z
  obtain ⟨V₂, hV₂o, hzV₂, hV₂⟩ := HypDegreeLightlike.exists_open_of_circle hZP h.circle hz
    ((hA.photonPart_isolated_or_line h.degrees z (hZP hz)).resolve_left (HypDegreeLightlike.nonisolated_of_circle hZP h.circle hz))
  obtain ⟨Nz, hNz, hinj⟩ := hN.labels_injOn (z := ⟨z, hz⟩) (one_pow 2) (hN.labels_dev hV₀ hd (one_pow 2))
  obtain ⟨W₃, hW₃, hW₃N⟩ := (mem_nhds_subtype _ _ _).1 hNz
  -- the points of `closure T` near `z`
  have near : ∀ w ∈ W₁ ∩ V₂, w ∈ closure T → w ∈ A.regDeSitter ∨ w ∈ Z := fun w hw hwT => by
    rcases mem_or_photon_of_closure hT hwT with h1 | h1
    · by_cases hws : w ∈ A.sing
      · exact Or.inr ((show w = z from hW₁s ⟨hw.1, hws⟩) ▸ hz)
      · exact Or.inl ((diff_sing_eq hT).subset ⟨h1, hws⟩).2
    · exact Or.inr (hV₂ ⟨hw.2, h1⟩)
  have hsink := hN.sink 1 (one_pow 2) z hz (W₁ ∩ V₂) (inter_mem hW₁ (hV₂o.mem_nhds hzV₂))
  obtain ⟨K, hK, hKc, hKs⟩ := exists_mem_nhds_isClosed_subset (inter_mem hV (inter_mem hV₀ (inter_mem hW₁ (inter_mem (hV₂o.mem_nhds hzV₂) (inter_mem hW₃ hsink)))))
  have hKE : ∀ w ∈ K, w ∈ E → w ∈ A.regDeSitter := fun w hw hwE =>
    (near w ⟨(hKs hw).2.2.1, (hKs hw).2.2.2.1⟩ (subset_closure (hET hwE))).resolve_right fun hwZ =>
      PhotonSides.notMem_dsPart_of_photon (hZP hwZ) (PhotonSides.dsRegions_subset hT (hET hwE))
  have hzb := h.sides.sign hz
  have hp := hd.photon z (mem_of_mem_nhds hV₀) hzb
  set p := dev z with hpdef
  -- the candidates
  set Nb : Set (HS 2) → Set M := fun J => (interior K ∩ E) ∩ dev ⁻¹' Seen J with hNb
  have hNbK : ∀ J, ∀ w ∈ Nb J, w ∈ K ∧ w ∈ E ∧ w ∈ A.regDeSitter ∧ dev w ∈ HS.piece 2 .deSitter := fun J w hw => by
    have h1 := interior_subset hw.1.1
    have h2 := hKE w h1 hw.1.2
    exact ⟨h1, hw.1.2, h2, hd.mem_deSitter (hKs h1).2.1 h2⟩
  -- a small arc
  obtain ⟨J, hJo, hpJ, hJ⟩ : ∃ J, IsOpen J ∧ p ∈ J ∧ ∀ q ∈ E, q ∉ interior K → q ∉ closure (Nb J) := by
    by_contra hcon
    push Not at hcon
    have hk := fun k : ℕ => hcon (Metric.ball p (1 / ((k : ℝ) + 1))) Metric.isOpen_ball (Metric.mem_ball_self (by positivity))
    choose u hu hui huc using hk
    have hk2 := fun k : ℕ => Metric.mem_closure_iff.1 (huc k) (1 / ((k : ℝ) + 1)) (by positivity)
    choose w hw huw using hk2
    obtain ⟨v, -, φ, hφ, hv⟩ := isCompact_univ.tendsto_subseq fun k => mem_univ (u k)
    have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hwv : Tendsto (w ∘ φ) atTop (𝓝 v) := (tendsto_iff_of_dist (squeeze_zero (fun _ => dist_nonneg) (fun k => (huw (φ k)).le) h0)).1 hv
    have hvi : v ∉ interior K := fun h => by
      obtain ⟨k, hk⟩ := (hv.eventually (isOpen_interior.mem_nhds h)).exists
      exact hui _ hk
    have hvK : v ∈ K := hKc.mem_of_tendsto hwv (.of_forall fun k => (hNbK _ _ (hw (φ k))).1)
    have hvT : v ∈ closure T := isClosed_closure.mem_of_tendsto hwv (.of_forall fun k => subset_closure (hET (hNbK _ _ (hw (φ k))).2.1))
    have hlab : ∀ η : ℝ, η ^ 2 = 1 → Tendsto (fun k => isoField η (dev (w (φ k)))) atTop (𝓝 p) := fun η hη => by
      refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun k => ?_) h0)
      exact (Metric.mem_ball.1 (isoField_mem_of_seen hη (hNbK _ _ (hw (φ k))).2.2.2 (hw (φ k)).2)).le
    have hdevv : v ∈ A.regDeSitter ∪ PhotonSides.bdPart A true → Tendsto (fun k => dev (w (φ k))) atTop (𝓝 (dev v)) := fun hv' =>
      (hd.cont v ⟨(hKs hvK).2.1, hv'⟩).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hwv, .of_forall fun k =>
        ⟨(hKs (hNbK _ _ (hw (φ k))).1).2.1, Or.inl (hNbK _ _ (hw (φ k))).2.2.1⟩⟩)
    rcases near v ⟨(hKs hvK).2.2.1, (hKs hvK).2.2.2.1⟩ hvT with h1 | h1
    · have h2 := hd.mem_deSitter (hKs hvK).2.1 h1
      have h3 : ∀ η : ℝ, η ^ 2 = 1 → isoField η (dev v) = p := fun η hη => tendsto_nhds_unique
        ((((continuousOn_isoField hη) _ h2).continuousAt (HS.isOpen_deSitter.mem_nhds h2)).tendsto.comp (hdevv (Or.inl h1))) (hlab η hη)
      exact GX.isoField_ne h2 ((h3 1 (one_pow 2)).trans (h3 (-1) (by norm_num)).symm)
    · have h2 := h.sides.sign h1
      have h3 := tendsto_nhds_unique (DeSitterSide.tendsto_isoField (one_pow 2) (fun k => (hNbK _ _ (hw (φ k))).2.2.2)
        (hd.photon v (hKs hvK).2.1 h2) (hdevv (Or.inr h2))) (hlab 1 (one_pow 2))
      have h4 : (⟨v, h1⟩ : Z) = ⟨z, hz⟩ := hinj (hW₃N (show v ∈ W₃ from (hKs hvK).2.2.2.2.1)) (mem_of_mem_nhds hNz) h3
      rw [show v = z from congrArg Subtype.val h4] at hvi
      exact hvi (mem_interior_iff_mem_nhds.2 hK)
  have hcd : ContinuousOn dev (interior K ∩ E) := fun w hw => by
    have h1 := interior_subset hw.1
    exact (hd.cont w ⟨(hKs h1).2.1, Or.inl (hKE w h1 hw.2)⟩).mono fun w' hw' =>
      ⟨(hKs (interior_subset hw'.1)).2.1, Or.inl (hKE w' (interior_subset hw'.1) hw'.2)⟩
  have hKEo : IsOpen (interior K ∩ E) := isOpen_interior.inter hE
  refine ⟨Nb J, fun w hw => (hKs (hNbK J w hw).1).1, ⟨hcd.isOpen_inter_preimage hKEo (isOpen_seen hJo), fun w hw => hw.1.2, ?_, fun q hq => ?_, fun w hw => ?_⟩⟩
  · -- near `z`
    have h1 : z ∈ V₀ ∩ (A.regDeSitter ∪ PhotonSides.bdPart A true) := ⟨mem_of_mem_nhds hV₀, Or.inr hzb⟩
    have h2 : p ∈ Seen J := fun n hn hnJ => Cheminsing.minkB_neg_of_bdPlus hp hn fun h => hnJ (h ▸ hpJ)
    have h3 := (hd.cont z h1).eventually ((isOpen_seen hJo).mem_nhds h2)
    filter_upwards [eventually_nhdsWithin_iff.1 h3, isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 hK)] with w h4 h5 h6
    have h7 := interior_subset h5
    exact ⟨⟨h5, h6⟩, h4 ⟨(hKs h7).2.1, Or.inl (hKE w h7 h6)⟩⟩
  · by_cases hqK : q ∈ interior K
    · refine ⟨_, hKEo.mem_nhds ⟨hqK, hq⟩, HS.piece 2 .bdPlus, fun n w => gz ((n : HS 2) : 𝕄) (dev w), fun n => ⟨?_, fun η hη y y' hy => ?_⟩, fun w hw hwN hle => ?_⟩
      · intro w hw
        have h1 := interior_subset hw.1
        have h2 := hd.mem_deSitter (hKs h1).2.1 (hKE w h1 hw.2)
        have h3 : ContinuousAt (gz ((n : HS 2) : 𝕄)) (dev w) := by
          have : Continuous fun v' : 𝕄 => Causal.Flat.minkB v' ((n : HS 2) : 𝕄) := by simp only [minkB_coords]; fun_prop
          exact this.continuousAt.comp (continuousAt_dsHat h2)
        exact h3.comp_continuousWithinAt (hcd w hw)
      · refine le_of_arc (f := fun w => gz ((n : HS 2) : 𝕄) (dev w)) hη (fun u hu e he hue hed => ?_) hy
        have h1 := interior_subset hu.1
        obtain ⟨g, hg⟩ := hd.reads_chart (hKs h1).2.1 (hKE u h1 hu.2) he hue
        filter_upwards [hg.prod_nhds hg] with ⟨w, w'⟩ ⟨h2, h3⟩ _ h5
        dsimp only at h2 h3 h5 ⊢
        rw [h2, h3, dsLe_smul_iff] at h5
        have h6 := minkB_nonpos_of_isFutureCausal h5.2.2 (show Causal.Flat.IsFutureCausal ((n : HS 2) : 𝕄) from ⟨n.2.2.le, n.2.1.le⟩)
        rw [Causal.Flat.minkB_sub_left] at h6
        show Causal.Flat.minkB _ _ ≤ Causal.Flat.minkB _ _
        linarith
      · have h1 := (hNbK J w hwN).2.2.2
        have h2 := hd.mem_deSitter (hKs (interior_subset hqK)).2.1 (hKE q (interior_subset hqK) hq)
        exact ⟨⟨hqK, hq⟩, fun n hn hnJ => (gz_neg_iff h2 _).1 ((hle ⟨n, hn⟩).trans_lt ((gz_neg_iff h1 _).2 (hwN.2 n hn hnJ)))⟩
    · exact ⟨_, isClosed_closure.isOpen_compl.mem_nhds (hJ q hq hqK), Empty, fun i => i.elim, fun i => i.elim, fun w hw hwN => absurd (subset_closure hwN) hw⟩
  · obtain ⟨h1, h2, h3, -⟩ := hNbK J w hw
    obtain ⟨z', h4, h5, h6, -⟩ := (hKs h1).2.2.2.2.2 h3
    refine ⟨h3, z', (near z' h4 ?_).resolve_left h5, h6⟩
    have h7 := ConvergesTo.closure_eq h6
    have h8 : z' ∈ closure {w' | A.IsoFutLeafRel 1 w w'} := h7 ▸ mem_insert _ _
    exact closure_mono (future_subset (one_pow 2) hT (hET h2)) h8

end Circle


/-! ## 7. The regions -/

section Region

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionShapes GX.RegionShapesTachyon GX.RegionAnnulus
  GX.ExtLeafProduct GX.LeafEndsNoTachyon

universe u

variable {M : Type u} [TopologicalSpace M] {A B : SingularHSStructure M} {E N T Z F P : Set M} {x y z q : M} {ε : ℝ} {b : Bool}

/-- **The ends of an open set `E` of regular points and points of `S₂`.** `F`, `P` are the future and the past ends: with `E` they contain its closure; each
has arbitrarily small neighbourhoods as in `EndNbd`, for the reversed time at the points of `P`; `cls z` is the set of the ends to which the leaves of the
neighbourhoods of `z ∈ F` go. -/
structure EndsOf (B : SingularHSStructure M) (E F P : Set M) (cls : M → Set M) : Prop where
  isOpen : IsOpen E
  sub : E ⊆ B.regDeSitter ∪ sTwo B
  conn : IsPreconnected E
  nonempty : E.Nonempty
  sat : ∀ p ∈ E, ∀ w, B.IsoFutLeafRel 1 p w → w ∈ E
  no_ccc : ¬ ∃ γ : ℝ → M, B.IsClosedCausalCurve γ ∧ γ 0 ∈ E
  closure_sub : closure E ⊆ E ∪ (F ∪ P)
  adh : F ⊆ closure E
  disj : ∀ z ∈ P, z ∉ E
  fut : ∀ z ∈ F, ∀ V ∈ 𝓝 z, ∃ N ⊆ V, EndNbd B E (cls z) z N
  past : ∀ z ∈ P, ∀ V ∈ 𝓝 z, ∃ N ⊆ V, EndNbd (antipodal B) E (cls z) z N
  self : ∀ z, z ∈ cls z
  eq : ∀ z w, (cls z ∩ cls w).Nonempty → cls z = cls w

/-- An open set guarded at the points of `E` is a future set of the atlas of squares. -/
theorem fut_of_guard [T1Space M] (hE : IsOpen E) [Nonempty E] (hEs : E ⊆ B.regDeSitter ∪ sTwo B) (hN : IsOpen N) (hg : ∀ q ∈ E, Guard B N q) :
    Fut (sqAtlas B hE) (Subtype.val ⁻¹' N : Set E) := by
  refine (grid_sqAtlas hE hEs).fut_of_limit (hN.preimage continuous_subtype_val) ?_
  rintro _ ⟨x, H, h1, h2, rfl⟩ q hq
  filter_upwards [continuous_subtype_val.continuousAt.eventually ((hg q q.2).near h1 (mem_res_source.1 hq))] with z hz h3 h4 h5 h6
  exact hz h3 (mem_res_source.1 h4) h5 h6

theorem past_of_guard [T1Space M] (hE : IsOpen E) [Nonempty E] (hEs : E ⊆ B.regDeSitter ∪ sTwo B) (hN : IsOpen N) (hg : ∀ q ∈ E, Guard (antipodal B) N q) :
    Past (sqAtlas B hE) (Subtype.val ⁻¹' N : Set E) := by
  refine (grid_sqAtlas hE hEs).past_of_limit (hN.preimage continuous_subtype_val) ?_
  rintro _ ⟨x, H, h1, h2, rfl⟩ q hq
  filter_upwards [continuous_subtype_val.continuousAt.eventually ((hg q q.2).near_past h1 (mem_res_source.1 hq))] with z hz h3 h4 h5 h6
  exact hz h3 (mem_res_source.1 h4) h5 h6

/-- **The topology of `E` is that of the neighbourhoods of its future ends, which are in one class.** -/
theorem EndsOf.core [T2Space M] [CompactSpace M] [SecondCountableTopology M] {cls : M → Set M} (h : EndsOf B E F P cls) :
    F.Nonempty ∧ ∀ N : M → Set M, (∀ z ∈ F, EndNbd B E (cls z) z (N z)) → ∀ z₀ ∈ F, (∀ z ∈ F, z ∈ cls z₀) ∧
      Nonempty ((⋃ z ∈ F, N z : Set M) ≃ₜ E) ∧ ∀ p ∈ ⋃ z ∈ F, N z, ∀ w, B.IsoFutLeafRel 1 p w → w ∈ ⋃ z ∈ F, N z := by
  classical
  haveI : Nonempty E := h.nonempty.to_subtype
  haveI : LocallyCompactSpace E := h.isOpen.locallyCompactSpace
  haveI : PreconnectedSpace E := Subtype.preconnectedSpace h.conn
  have G := grid_sqAtlas h.isOpen h.sub
  have hchr := chrono_sqAtlas h.isOpen h.sub h.no_ccc
  have hNo : ∀ {B' : SingularHSStructure M} {z N Z}, EndNbd B' E Z z N → z ∈ interior (N ∪ Eᶜ) ∧ ∀ w ∈ interior (N ∪ Eᶜ), w ∈ E → w ∈ N := fun hN =>
    ⟨mem_interior_iff_mem_nhds.2 (hN.near.mono fun w hw => (em (w ∈ E)).imp hw id), fun w hw hwE => (interior_subset hw).resolve_right fun h => h hwE⟩
  -- the compact sets
  have key : ∀ N : M → Set M, (∀ z ∈ F, EndNbd B E (cls z) z (N z)) → ∀ p : E, ∃ K : Set E, IsCompact K ∧ p ∈ K ∧
      ∀ x ∈ K, ∀ y, Step (sqAtlas B h.isOpen) x y → (y : M) ∉ ⋃ z ∈ F, N z → y ∈ K := by
    intro N hN p
    have hP := fun z (hz : z ∈ P) => h.past z hz {(p : M)}ᶜ (isOpen_compl_singleton.mem_nhds fun he => h.disj z hz (he ▸ p.2))
    choose! R hRp hR using hP
    set O : Set M := (⋃ z ∈ F, interior (N z ∪ Eᶜ)) ∪ ⋃ z ∈ P, interior (R z ∪ Eᶜ) with hO
    have hOo : IsOpen O := (isOpen_biUnion fun _ _ => isOpen_interior).union (isOpen_biUnion fun _ _ => isOpen_interior)
    have hKE : closure E \ O ⊆ E := fun w hw => by
      rcases h.closure_sub hw.1 with h1 | h1 | h1
      · exact h1
      · exact absurd (Or.inl (mem_iUnion₂.2 ⟨w, h1, (hNo (hN w h1)).1⟩)) hw.2
      · exact absurd (Or.inr (mem_iUnion₂.2 ⟨w, h1, (hNo (hR w h1)).1⟩)) hw.2
    have hKc : IsCompact (Subtype.val ⁻¹' (closure E \ O) : Set E) := by
      refine Subtype.isCompact_iff.2 ?_
      rw [Subtype.image_preimage_coe, inter_eq_right.2 hKE]
      exact isClosed_closure.isCompact.diff hOo
    refine ⟨insert p (Subtype.val ⁻¹' (closure E \ O)), hKc.insert p, mem_insert _ _, fun x hx y hxy hy => Or.inr ⟨subset_closure y.2, ?_⟩⟩
    rintro (h1 | h1)
    · obtain ⟨z, hz, h2⟩ := mem_iUnion₂.1 h1
      exact hy (mem_iUnion₂.2 ⟨z, hz, (hNo (hN z hz)).2 _ h2 y.2⟩)
    · obtain ⟨z, hz, h2⟩ := mem_iUnion₂.1 h1
      have h3 := (hNo (hR z hz)).2 _ h2 y.2
      have h4 : (x : M) ∈ R z := past_of_guard h.isOpen h.sub (hR z hz).isOpen (hR z hz).guard y h3 x hxy
      rcases hx with rfl | hx
      · exact hRp z hz h4 rfl
      · exact hx.2 (Or.inr (mem_iUnion₂.2 ⟨z, hz, mem_interior.2 ⟨R z, subset_union_left, (hR z hz).isOpen, h4⟩⟩))
  have hfutN : ∀ N : M → Set M, (∀ z ∈ F, EndNbd B E (cls z) z (N z)) → Fut (sqAtlas B h.isOpen) (Subtype.val ⁻¹' (⋃ z ∈ F, N z) : Set E) := by
    intro N hN x hx y hxy
    obtain ⟨z, hz, hx⟩ := mem_iUnion₂.1 hx
    exact mem_iUnion₂.2 ⟨z, hz, fut_of_guard h.isOpen h.sub (hN z hz).isOpen (hN z hz).guard x hx y hxy⟩
  have hNn : ∀ {N z Z}, z ∈ F → EndNbd B E Z z N → N.Nonempty := fun {N z Z} hz hN => by
    obtain ⟨w, hw, hwE⟩ := mem_closure_iff_nhds.1 (h.adh hz) _ hN.near
    exact ⟨w, hw hwE⟩
  have hF : F.Nonempty := by
    by_contra hF
    rw [not_nonempty_iff_eq_empty] at hF
    obtain ⟨p⟩ := ‹Nonempty E›
    obtain ⟨K, hK, hpK, hKs⟩ := key (fun _ => ∅) (by rw [hF]; exact fun z hz => hz.elim) p
    exact no_compact_future G hchr hK ⟨p, hpK⟩ fun x hx y hxy => hKs x hx y hxy (by simp)
  refine ⟨hF, fun N hN z₀ hz₀ => ?_⟩
  set W : Set M := ⋃ z ∈ F, N z with hW
  have hWo : IsOpen W := isOpen_biUnion fun z hz => (hN z hz).isOpen
  have hWE : W ⊆ E := iUnion₂_subset fun z hz => (hN z hz).sub
  have hWn : (N z₀).Nonempty := hNn hz₀ (hN z₀ hz₀)
  obtain ⟨g⟩ := homeo_of_grid G hchr (W₀ := Subtype.val ⁻¹' W) (hWo.preimage continuous_subtype_val) (hfutN N hN)
    (by obtain ⟨w, hw⟩ := hWn; exact ⟨⟨w, (hN z₀ hz₀).sub hw⟩, mem_iUnion₂.2 ⟨z₀, hz₀, hw⟩⟩) (key N hN)
  have g' : W ≃ₜ E := by
    have h1 : IsEmbedding fun w : W => (⟨w, hWE w.2⟩ : E) := IsEmbedding.inclusion hWE
    have h2 : range (fun w : W => (⟨w, hWE w.2⟩ : E)) = Subtype.val ⁻¹' W := by
      ext ⟨w, hw⟩
      exact ⟨by rintro ⟨w', h'⟩; rw [← h']; exact w'.2, fun h' => ⟨⟨w, h'⟩, rfl⟩⟩
    exact (h1.toHomeomorph.trans (Homeomorph.setCongr h2)).trans g
  have hWc : IsPreconnected W := by
    haveI : PreconnectedSpace W := ⟨by
      have := (isPreconnected_univ (α := E)).image g'.symm g'.symm.continuous.continuousOn
      rwa [image_univ, g'.symm.surjective.range_eq] at this⟩
    exact isPreconnected_iff_preconnectedSpace.2 inferInstance
  refine ⟨fun z hz => ?_, ⟨g'⟩, fun p hp w hw => ?_⟩
  · -- the class of `z₀` and the others separate `W`
    by_contra hzn
    set W₁ : Set M := ⋃ z ∈ F ∩ cls z₀, N z
    set W₂ : Set M := ⋃ z ∈ F \ cls z₀, N z
    have h1 : IsOpen W₁ := isOpen_biUnion fun z hz => (hN z hz.1).isOpen
    have h2 : IsOpen W₂ := isOpen_biUnion fun z hz => (hN z hz.1).isOpen
    have h3 : W ⊆ W₁ ∪ W₂ := fun w hw => by
      obtain ⟨v, hv, hw⟩ := mem_iUnion₂.1 hw
      by_cases h4 : v ∈ cls z₀
      · exact Or.inl (mem_iUnion₂.2 ⟨v, ⟨hv, h4⟩, hw⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨v, ⟨hv, h4⟩, hw⟩)
    obtain ⟨w₁, hw₁⟩ := hWn
    obtain ⟨w₂, hw₂⟩ := hNn hz (hN z hz)
    obtain ⟨w, -, hw, hw'⟩ := hWc W₁ W₂ h1 h2 h3 ⟨w₁, mem_iUnion₂.2 ⟨z₀, hz₀, hw₁⟩, mem_iUnion₂.2 ⟨z₀, ⟨hz₀, h.self z₀⟩, hw₁⟩⟩
      ⟨w₂, mem_iUnion₂.2 ⟨z, hz, hw₂⟩, mem_iUnion₂.2 ⟨z, ⟨hz, hzn⟩, hw₂⟩⟩
    obtain ⟨u, hu, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨v, hv, hw'⟩ := mem_iUnion₂.1 hw'
    obtain ⟨-, e, he, hwe⟩ := (hN u hu.1).ends w hw
    obtain ⟨-, e', he', hwe'⟩ := (hN v hv.1).ends w hw'
    have hee := hwe.unique hwe'
    have h4 := h.eq u v ⟨e, he, hee ▸ he'⟩
    have h5 := h.eq u z₀ ⟨u, h.self u, hu.2⟩
    exact hv.2 (by rw [← h5, h4]; exact h.self v)
  · have hpE := hWE hp
    have hwE := h.sat p hpE w hw
    exact (hfutN N hN).of_J (x := ⟨p, hpE⟩) (y := ⟨w, hwE⟩) hp (J_of_leaf h.isOpen h.sub h.sat hw)

end Region


section Shapes

open GX.SingularHSStructure GX.ApexFlowBox GX.LeafExtended GX.LeafNotTrapped GX.LeafEndsRegular GX.RegionShapes GX.RegionShapesTachyon GX.RegionAnnulus
  GX.ExtLeafProduct GX.LeafEndsNoTachyon

universe u

variable {M : Type u} [TopologicalSpace M] {A B : SingularHSStructure M} {E N T Z Z' F P : Set M} {x y z q : M} {b : Bool}

/-- The class of an end: itself, and its component of the photons if it is a photon. -/
def cls (A : SingularHSStructure M) (z : M) : Set M := insert z (connectedComponentIn A.photonPart z)

theorem cls_eq {z w : M} (h : (cls A z ∩ cls A w).Nonempty) : cls A z = cls A w := by
  have key : ∀ {u z : M}, u ∈ cls A z → cls A u = cls A z := fun {u z} hu => by
    rcases hu with rfl | hu
    · rfl
    · have h1 := connectedComponentIn_eq hu
      have hz : z ∈ connectedComponentIn A.photonPart z := by
        refine mem_connectedComponentIn ?_
        by_contra hz
        rw [connectedComponentIn_eq_empty hz] at hu
        exact hu
      unfold cls
      rw [← h1, insert_eq_of_mem hz, insert_eq_of_mem hu]
  obtain ⟨u, h1, h2⟩ := h
  rw [← key h1, key h2]

theorem EndNbd.mono (h : EndNbd B E Z z N) (hZ : Z ⊆ Z') : EndNbd B E Z' z N :=
  ⟨h.isOpen, h.sub, h.near, h.guard, fun w hw => ⟨(h.ends w hw).1, (h.ends w hw).2.imp fun _ h => ⟨hZ h.1, h.2⟩⟩⟩

variable [CompactSpace M]

/-- An end that is not isolated is on a circle of photons. -/
theorem circle_of_end (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hz : IsEnd A T b z) (hi : ¬ IsIsolatedEnd A T b z) :
    z ∈ connectedComponentIn A.photonPart z ∧ connectedComponentIn A.photonPart z ⊆ frontier T ∩ PhotonSides.bdPart A b ∧
      ∃ H, SideLocal.Hyps A T H (connectedComponentIn A.photonPart z) b := by
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact absurd (isIsolatedEnd_of_btz h1 h2) hi
  · obtain ⟨h3, h4, h5⟩ := boundary_component hA hhd hT h1 h2
    rcases h5 with ⟨-, L, _, C, hC, ht⟩ | ⟨h5, -⟩
    · refine absurd ⟨h1.1, ?_⟩ hi
      cases b
      · exact ⟨L, inferInstance, C, hC, Or.inr ht⟩
      · exact ⟨L, inferInstance, C, hC, Or.inr ht⟩
    · exact ⟨h3, h4, SideLocal.Hyps.of_adjacent hA hhd hT h5 (CompactOneManifold.nonisolatedComponents_circle hA hhd _ h5) ⟨z, ⟨h3, h1.1⟩, h2⟩⟩

theorem cls_isolated (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions) (h : IsIsolatedEnd A T b z) : cls A z = {z} := by
  haveI := hA.1.t2Space
  have hnear := h.near hA hT
  by_cases hz : z ∈ A.photonPart
  · have : connectedComponentIn A.photonPart z = {z} := by
      refine RegionFrontier.component_eq_singleton_of_isolated (mem_connectedComponentIn hz) ⟨_, hnear, ?_⟩
      refine subset_antisymm (fun q hq => ?_) (singleton_subset_iff.2 ⟨fun h => absurd rfl h, hz⟩)
      by_contra hqz
      exact PhotonSides.notMem_dsPart_of_photon hq.2 (PhotonSides.dsRegions_subset hT (hq.1 hqz).1)
    rw [cls, this, insert_eq_of_mem (mem_singleton z)]
  · rw [cls, connectedComponentIn_eq_empty hz]; exact insert_empty_eq z

/-- **The neighbourhoods of the ends of `T°`** of sign `b`, for `A` or for the antipodal structure. At an isolated end there is an annulus. -/
theorem exists_endNbd (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hz : IsEnd A T b z) {V : Set M} (hV : V ∈ 𝓝 z) : ∃ N ⊆ V, EndNbd (cond b A (antipodal A)) (deBTZ A T) (cls A z) z N ∧
      (IsIsolatedEnd A T b z → Nonempty (N ≃ₜ Circle × ℝ)) := by
  haveI := hA.1.t2Space
  by_cases hi : IsIsolatedEnd A T b z
  · obtain ⟨L, _, C, hC, ht⟩ := hi.link
    obtain ⟨N, h1, h2, h3⟩ := exists_endNbd_isolated hC ht (isEnd_notMem hA hT hz) (hi.near hA hT) hV
    exact ⟨N, h1, h2.mono (singleton_subset_iff.2 (mem_insert _ _)), fun _ => h3⟩
  · obtain ⟨h1, -, H, h2⟩ := circle_of_end hA hhd hT hz hi
    obtain ⟨N, h3, h4⟩ := exists_endNbd_circle h2.signed (deBTZ_topology hA hT).1 sdiff_subset h1 hV
    exact ⟨N, h3, h4.mono (subset_insert _ _), fun h => absurd h hi⟩

/-- **The data on the ends of `T°`.** `Σ` a compact singular HS-surface, no photon of degree `≥ 4`, no closed causal curve of the regular part in `T`. -/
theorem endsOf (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (b : Bool) :
    EndsOf (cond b A (antipodal A)) (deBTZ A T) {z | IsEnd A T b z} {z | IsEnd A T (!b) z} (cls A) := by
  haveI := hA.1.t2Space
  obtain ⟨hEo, hEc⟩ := deBTZ_topology hA hT
  have hEq := deBTZ_eq hA hT hs
  have hTcl : closure T ⊆ closure (deBTZ A T) := closure_minimal (fun w hw => by
    by_cases hb : A.IsBTZLikeAt w
    · obtain ⟨c, hc⟩ := isBTZLikeAt_iff.1 hb
      exact mem_closure_of_near hA.1 ((isIsolatedEnd_of_btz hw hc).near hA hT)
    · exact subset_closure ⟨hw, hb⟩) isClosed_closure
  have hreg : (cond b A (antipodal A)).regDeSitter = A.regDeSitter := by cases b; exacts [regDeSitter_antipodal A, rfl]
  have hTb : T ∈ (cond b A (antipodal A)).dsRegions := by
    cases b
    · show T ∈ A.neg.dsRegions; rw [dsRegions_neg]; exact hT
    · exact hT
  refine ⟨hEo, ?_, hEc, ?_, fun p hp w hw => ?_, ?_, fun w hw => ?_, fun z hz => ?_, fun z hz => isEnd_notMem hA hT hz,
    fun z hz V hV => (exists_endNbd hA hhd hT hz hV).imp fun _ h => ⟨h.1, h.2.1⟩, fun z hz V hV => ?_, fun z => mem_insert _ _, fun z w => cls_eq⟩
  · have hS : sTwo (cond b A (antipodal A)) = sTwo A := by cases b; exacts [TurnTachyon.sTwo_neg, rfl]
    rw [hreg, hS, hEq]; exact inter_subset_right
  · obtain ⟨p, hpT, hp⟩ := LeafEndsGeneral.exists_regular hA hT hs
    exact ⟨p, by rw [hEq]; exact ⟨hpT, Or.inl hp⟩⟩
  · rw [hEq]
    exact ⟨future_subset (one_pow 2) hTb hp.1 hw, Or.inl (hreg ▸ (isoLeafRel_regDeSitter (one_pow 2) hw.isoLeafRel).2)⟩
  · have hc' : ¬ ∃ γ : ℝ → M, (cond b A (antipodal A)).IsClosedCausalCurve γ ∧ range γ ⊆ T := by
      cases b
      · exact TurnTachyon.no_ccc_neg hc
      · exact hc
    exact fun ⟨γ, h1, h2⟩ => hc' ⟨γ, h1, range_subset_dsRegion h1 hTb h2.1⟩
  · have hwT := closure_mono (sdiff_subset : deBTZ A T ⊆ T) hw
    have hor : ∀ c, IsEnd A T c w → w ∈ {z | IsEnd A T b z} ∪ {z | IsEnd A T (!b) z} := fun c h => by
      rcases eq_or_ne c b with rfl | hne
      · exact Or.inl h
      · exact Or.inr (Bool.eq_not_of_ne hne ▸ h)
    by_cases hwt : w ∈ T
    · by_cases hb : A.IsBTZLikeAt w
      · obtain ⟨c, hc⟩ := isBTZLikeAt_iff.1 hb
        exact Or.inr (hor c (Or.inl ⟨hwt, hc⟩))
      · exact Or.inl ⟨hwt, hb⟩
    · have hwP := (mem_or_photon_of_closure hT hwT).resolve_left hwt
      obtain ⟨c, hc, -⟩ := ThierryAssembly.component_cases hA hhd hT hwP hwT
      refine Or.inr (hor c (Or.inr ⟨?_, hc (mem_connectedComponentIn hwP)⟩))
      rw [(hA.isOpen_of_mem_dsRegions hT).frontier_eq]; exact ⟨hwT, hwt⟩
  · refine hTcl ?_
    rcases hz with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact subset_closure h1
    · exact h1.1
  · have h1 : antipodal (cond b A (antipodal A)) = cond (!b) A (antipodal A) := by
      cases b
      · exact DeSitterSideFullTurn.neg_neg_eq A
      · rfl
    rw [h1]
    exact (exists_endNbd hA hhd hT hz hV).imp fun _ h => ⟨h.1, h.2.1⟩

/-- **`T` has an end of each sign**, and if one is isolated it is the only one of its sign. -/
theorem ends_of_region (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) (b : Bool) :
    (∃ z, IsEnd A T b z) ∧ ∀ z z', IsIsolatedEnd A T b z → IsEnd A T b z' → z' = z := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  obtain ⟨h1, h2⟩ := (endsOf hA hhd hT hc hs b).core
  refine ⟨h1, fun z z' hz hz' => ?_⟩
  choose! N hN using fun z (hz : IsEnd A T b z) => exists_endNbd hA hhd hT hz univ_mem
  have := (h2 N (fun z hz => (hN z hz).2.1) z (hz.isEnd hT)).1 z' hz'
  rwa [cls_isolated hA hT hz] at this

/-- **`T°`, the region minus its BTZ-like points, is an open annulus.** Closed leaves continued through the points of `S₂` are allowed, for both foliations. -/
theorem isOpenAnnulus_deBTZ (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : IsOpenAnnulus (deBTZ A T) := by
  haveI := hA.1.t2Space
  haveI := secondCountable_of_compact hA.1
  have hEO := endsOf hA hhd hT hc hs true
  have hEq := deBTZ_eq hA hT hs
  obtain ⟨⟨z₀, hz₀⟩, h2⟩ := hEO.core
  choose! N hN using fun z (hz : IsEnd A T true z) => exists_endNbd hA hhd hT hz univ_mem
  have hN1 : ∀ z, IsEnd A T true z → EndNbd A (deBTZ A T) (cls A z) z (N z) := fun z hz => (hN z hz).2.1
  refine ⟨hEO.isOpen, ?_⟩
  by_cases hi : ∃ z, IsIsolatedEnd A T true z
  · obtain ⟨z, hz⟩ := hi
    obtain ⟨h3, ⟨g⟩, -⟩ := h2 N hN1 z (hz.isEnd hT)
    rw [cls_isolated hA hT hz] at h3
    have h4 : (⋃ z ∈ {z | IsEnd A T true z}, N z) = N z := by
      rw [show {z | IsEnd A T true z} = {z} from subset_antisymm h3 (singleton_subset_iff.2 (hz.isEnd hT)), biUnion_singleton]
    obtain ⟨g'⟩ := (hN z (hz.isEnd hT)).2.2 hz
    exact ⟨(g.symm.trans (Homeomorph.setCongr h4)).trans g'⟩
  push Not at hi
  obtain ⟨hz1, hz2, H, hH⟩ := circle_of_end hA hhd hT hz₀ (hi z₀)
  set Z := connectedComponentIn A.photonPart z₀ with hZ
  have hcz : cls A z₀ = Z := insert_eq_of_mem hz1
  obtain ⟨h3, ⟨g⟩, h4⟩ := h2 N hN1 z₀ hz₀
  rw [hcz] at h3
  set W := ⋃ z ∈ {z | IsEnd A T true z}, N z with hW
  have hZe : ∀ z ∈ Z, IsEnd A T true z := fun z hz => Or.inr (hz2 hz)
  -- the product by the ends of the `1`-leaves
  have hNS := hH.nearSide
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hsat : ∀ p ∈ T, ∀ w, A.IsoFutLeafRel 1 p w → w ∈ T := fun p hp w hw => future_subset (one_pow 2) hT hp hw
  have hZP := HyphypRegular.subset_photonPart_of_mem hH.component
  have hhdz : ∀ z ∈ Z, ¬ A.HasHighDegreeAt z := fun z hz hh => by
    obtain ⟨L, _, C, hC, -⟩ := id hh
    exact hhd z hC.mem_sing (hZP hz) hh
  have hends := fun z (hz : z ∈ Z) => ends_at_circle_point (one_pow 2) hT (hz2 hz).1.1 (hz2 hz).2 (hhdz z hz)
    (HypDegreeLightlike.nonisolated_of_circle hZP hH.circle hz)
  set U : Set M := {q | q ∈ T ∧ ∃ z ∈ Z, FutureEnd A 1 q z} with hU
  have hUd : U ⊆ A.regDeSitter := fun q ⟨_, z, _, h⟩ => mem_of_futureEnd (one_pow 2) h
  have hUE : U ⊆ deBTZ A T := fun q hq => by rw [hEq]; exact ⟨hq.1, Or.inl (hUd hq)⟩
  have hWU : W ⊆ U := fun w hw => by
    obtain ⟨z, hz, hw⟩ := mem_iUnion₂.1 hw
    obtain ⟨-, z', h5, h6⟩ := (hN1 z hz).ends w hw
    have h7 : cls A z = Z := by rw [← hcz]; exact cls_eq ⟨z, mem_insert _ _, by rw [hcz]; exact h3 z hz⟩
    exact ⟨((hN1 z hz).sub hw).1, z', h7 ▸ h5, h6⟩
  have hUo : IsOpen U := by
    refine isOpen_iff_mem_nhds.2 fun q ⟨hq, z, hz, h⟩ => ?_
    have h5 : {w | w ∈ deBTZ A T → w ∈ N z} ∈ 𝓝 z := (hN1 z (hZe z hz)).near
    obtain ⟨w, hw, hw'⟩ := ConvergesTo.eventually h isoFutLeafRel_trans h5
    replace hw : A.IsoFutLeafRel 1 q w := hw
    have hwd := (isoLeafRel_regDeSitter (one_pow 2) hw.isoLeafRel).2
    have hwE : w ∈ deBTZ A T := by rw [hEq]; exact ⟨hsat q hq w hw, Or.inl hwd⟩
    have hwN : w ∈ N z := hw' w (isoFutLeafRel_refl hwd) hwE
    filter_upwards [eventually_flow (one_pow 2) hw ((hN1 z (hZe z hz)).isOpen.mem_nhds hwN), hTo.mem_nhds hq] with q' ⟨w', h6, h7⟩ h8
    obtain ⟨-, z', h9, h10⟩ := hWU (mem_iUnion₂.2 ⟨z, hZe z hz, h6⟩)
    have hzr : z' ∉ A.regDeSitter := fun hr => (A.mem_regDeSitter_iff.1 hr) |> fun h => by
      exact PhotonSides.notMem_dsPart_of_photon (hZP h9) (Or.inl hr)
    exact ⟨h8, z', h9, LeafSink.futureEnd_of_rel (one_pow 2) hzr h7 h10⟩
  obtain ⟨φ⟩ := id hH.circle
  haveI : TopologicalSpace.MetrizableSpace M := TopologicalSpace.metrizableSpace_of_t3_secondCountable M
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_product (one_pow 2) hUo hUd (fun p hp w hw => by
      obtain ⟨h5, z, hz, h6⟩ := hp
      exact ⟨hsat p h5 w hw, z, hz, futureEnd_of_later h6 hw⟩)
    (fun p hp => by
      obtain ⟨h5, z, hz, h6⟩ := hp
      exact ⟨z, hz, h6, hNS.sink 1 (one_pow 2) z hz⟩)
    (fun z hz => by
      obtain ⟨p, hp, h5⟩ := hNS.leaf 1 (one_pow 2) ⟨z, hz⟩
      exact ⟨p, ⟨hp, z, hz, h5⟩, h5⟩)
    (fun z hz p _ p' _ => (hends z hz).2 p p')
    (fun _ => .of_homeomorph (φ.trans rp1ToBdPlus) (locallyRealAt_bdPlus _))
  -- `W` in the product
  have hWo : IsOpen W := isOpen_biUnion fun z hz => (hN1 z hz).isOpen
  set O : Set (Z × ℝ) := Ψ.symm ⁻¹' (Subtype.val ⁻¹' W) with hO
  have hOo : IsOpen O := (hWo.preimage continuous_subtype_val).preimage Ψ.symm.continuous
  have e1 : W ≃ₜ O := by
    have h5 : W ≃ₜ (Subtype.val ⁻¹' W : Set U) := by
      have h6 : IsEmbedding fun w : W => (⟨w, hWU w.2⟩ : U) := IsEmbedding.inclusion hWU
      have h7 : range (fun w : W => (⟨w, hWU w.2⟩ : U)) = Subtype.val ⁻¹' W := by
        ext ⟨w, hw⟩
        exact ⟨by rintro ⟨w', h'⟩; rw [← h']; exact w'.2, fun h' => ⟨⟨w, h'⟩, rfl⟩⟩
      exact h6.toHomeomorph.trans (Homeomorph.setCongr h7)
    exact h5.trans (Ψ.symm.sets rfl).symm
  obtain ⟨g2⟩ := nonempty_product hOo (fun z => by
      obtain ⟨p, hp, h5⟩ := hNS.leaf 1 (one_pow 2) z
      obtain ⟨w, hw, hw'⟩ := ConvergesTo.eventually h5 isoFutLeafRel_trans (hN1 z (hZe z z.2)).near
      replace hw : A.IsoFutLeafRel 1 p w := hw
      have hwd := (isoLeafRel_regDeSitter (one_pow 2) hw.isoLeafRel).2
      have hwW : w ∈ W := mem_iUnion₂.2 ⟨z, hZe z z.2, hw' w (isoFutLeafRel_refl hwd) (by rw [hEq]; exact ⟨hsat p hp w hw, Or.inl hwd⟩)⟩
      refine ⟨(Ψ ⟨w, hWU hwW⟩).2, ?_⟩
      have h6 : (Ψ ⟨w, hWU hwW⟩).1 = z := Subtype.ext ((hΨ1 ⟨w, hWU hwW⟩).unique (futureEnd_of_later h5 hw)).symm
      show ((Ψ.symm (z, _) : U) : M) ∈ W
      rw [← h6, Prod.mk.eta, Ψ.symm_apply_apply]
      exact hwW) (fun z t t' r h5 _ h6 _ => by
      refine h4 _ h5 _ ((hΨ2 _ _).2 ?_)
      rw [Ψ.apply_symm_apply, Ψ.apply_symm_apply]
      exact ⟨rfl, h6⟩)
  exact ⟨(g.symm.trans (e1.trans g2)).trans (φ.prodCongr (Homeomorph.refl ℝ))⟩

/-- **The shape of a de Sitter region**, closed leaves continued through tachyons being allowed. `Σ` a compact singular HS-surface, no photon of degree
`≥ 4`, no closed causal curve of the regular part in `T`, every singular point of `T` BTZ-like or in `S₂`. -/
theorem hasShape (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) (hT : T ∈ A.dsRegions)
    (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hs : ∀ x ∈ T ∩ A.sing, A.IsBTZLikeAt x ∨ x ∈ sTwo A) : HasShape A T := by
  haveI := hA.1.t2Space
  have hU := isOpenAnnulus_deBTZ hA hhd hT hc hs
  have hTo := hA.isOpen_of_mem_dsRegions hT
  have hends := fun b => ends_of_region hA hhd hT hc hs b
  have huniq : ∀ {c x y}, x ∈ T → y ∈ T → IsBTZOfSign A c x → IsBTZOfSign A c y → x = y := fun {c x y} hx hy h1 h2 =>
    (hends c).2 y x (isIsolatedEnd_of_btz hy h2) (Or.inl ⟨hx, h1⟩)
  by_cases h : ∃ x ∈ T, A.IsBTZLikeAt x
  swap
  · push Not at h
    refine Or.inl ⟨?_, h⟩
    rwa [show deBTZ A T = T from sdiff_eq_left.2 (Set.disjoint_left.2 h)] at hU
  right
  obtain ⟨x, hxT, hxB⟩ := h
  obtain ⟨b, hb⟩ := isBTZLikeAt_iff.1 hxB
  by_cases h2 : ∃ y ∈ T, IsBTZOfSign A (!b) y
  · right
    obtain ⟨y, hyT, hy⟩ := h2
    have key : ∀ x y, x ∈ T → y ∈ T → IsBTZOfSign A false x → IsBTZOfSign A true y →
        IsClosed T ∧ Nonempty (T ≃ₜ Sph2) ∧ ∃ x y, x ≠ y ∧ IsBTZOfSign A false x ∧ IsBTZOfSign A true y ∧
          {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y} := by
      intro x y hxT hyT h1 h2
      have hS : {w | w ∈ T ∧ A.IsBTZLikeAt w} = {x, y} := by
        ext w
        constructor
        · rintro ⟨hw, hw'⟩
          obtain ⟨c, hc'⟩ := isBTZLikeAt_iff.1 hw'
          cases c
          · exact Or.inl (huniq hw hxT hc' h1)
          · exact Or.inr (huniq hw hyT hc' h2)
        · rintro (rfl | rfl)
          · exact ⟨hxT, isBTZLikeAt_iff.2 ⟨_, h1⟩⟩
          · exact ⟨hyT, isBTZLikeAt_iff.2 ⟨_, h2⟩⟩
      have hix := isIsolatedEnd_of_btz hxT h1
      have hiy := isIsolatedEnd_of_btz hyT h2
      have hxy : x ≠ y := isEnd_ne hA hT (hiy.isEnd hT) (hix.isEnd hT)
      obtain ⟨h4, -, ⟨g⟩⟩ := sphere_of_two_near hA.1 hU hxy (isEnd_notMem hA hT (hix.isEnd hT)) (isEnd_notMem hA hT (hiy.isEnd hT))
        (hix.near hA hT) (hiy.near hA hT)
      have : closure (deBTZ A T) = T := by
        rw [h4]
        ext w
        constructor
        · rintro (rfl | rfl | hw)
          exacts [hyT, hxT, hw.1]
        · intro hw
          by_cases hwB : A.IsBTZLikeAt w
          · have : w ∈ ({x, y} : Set M) := hS ▸ ⟨hw, hwB⟩
            rcases this with rfl | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨hw, hwB⟩)
      exact ⟨this ▸ isClosed_closure, ⟨(Homeomorph.setCongr this.symm).trans g⟩, x, y, hxy, h1, h2, hS⟩
    cases b
    · exact key x y hxT hyT hb hy
    · exact key y x hyT hxT hy hb
  · left
    push Not at h2
    have hu : ∀ y, y ∈ T ∧ A.IsBTZLikeAt y → y = x := fun y ⟨hy, hyB⟩ => by
      obtain ⟨c, hc'⟩ := isBTZLikeAt_iff.1 hyB
      rcases eq_or_ne c b with rfl | hne
      · exact huniq hy hxT hc' hb
      · exact absurd hc' (by rw [Bool.eq_not_of_ne hne]; exact h2 y hy)
    refine ⟨isOpenDisk_of_diff_singleton hA.1 hTo hxT ?_ ?_, x, ⟨hxT, hxB⟩, hu⟩
    · have : deBTZ A T = T \ {x} := by
        ext y
        exact ⟨fun hy => ⟨hy.1, fun e => hy.2 (e ▸ hxB)⟩, fun hy => ⟨hy.1, fun e => hy.2 (hu y ⟨hy.1, e⟩)⟩⟩
      rwa [this] at hU
    · obtain ⟨z, ⟨h5, h6⟩ | ⟨h5, -⟩⟩ := (hends (!b)).1
      · exact absurd h6 (h2 z h5)
      · exact ⟨z, h5⟩

end Shapes


/-! ## 8. The corollary -/

section Corollary

open GX.SingularHSStructure GX.LeafExtended GX.RegionShapesTachyon GX.HyphypNonPositive

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **The shapes of the de Sitter regions** of a closed connected causal singular HS-surface, « causal » being the notion of record (l.1116): each is an open annulus
without BTZ-like point, an open disc with exactly one, or closed, homeomorphic to the sphere, with exactly two, one past and one future. -/
theorem hasShape_of_causal (hS : IsClosedCausalHSSurface A) : ∀ T ∈ A.dsRegions, HasShape A T := fun T hT => by
  haveI := hS.compactSpace
  exact hasShape hS.isSingularHSSurface (PhotonSides.not_highDegree_of_isCausal hS.isCausal) hT (fun ⟨γ, hγ, _⟩ => hS.isCausal.2 ⟨γ, hγ⟩)
    fun x hx => MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (PhotonSides.dsRegions_subset hT hx.1)

/-- **The corollary** `bbscor:de_sitter_region_homeomorphic` (l.2035–2039), every sentence of it, for a closed connected causal singular HS-surface: no closed causal curve of the
regular part, no singular point of degree `≥ 4`. Nothing on the signs, on the holonomies, nor on the closed leaves continued through the tachyons. The
second conclusion is the form with the exact number of BTZ-like points. -/
theorem dsRegions_shapes (hS : IsClosedCausalHSSurface A) : ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A := by
  haveI := hS.connectedSpace
  have key := hasShape_of_causal hS
  constructor
  · intro T hT
    rcases key T hT with ⟨h1, h2⟩ | ⟨h1, x, h2, h3⟩ | ⟨-, h1, x, y, h2, -, -, h3⟩
    · have : {x | x ∈ T ∧ A.IsBTZLikeAt x} = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => h2 x hx.1 hx.2
      rw [this, encard_empty]
      exact ⟨Or.inl h1, by simp, fun h => by simp at h, fun h => by simp at h⟩
    · have : {x | x ∈ T ∧ A.IsBTZLikeAt x} = {x} := subset_antisymm (fun y hy => h3 y hy) (singleton_subset_iff.2 h2)
      rw [this, encard_singleton]
      exact ⟨Or.inr (Or.inl h1), one_le_two, fun h => absurd h (by norm_num), fun _ => h1⟩
    · rw [h3, encard_pair h2]
      exact ⟨Or.inr (Or.inr h1), le_rfl, fun _ => h1, fun h => absurd h (by norm_num)⟩
  · intro T hT
    refine (key T hT).imp_right (Or.imp_right ?_)
    rintro ⟨h1, -, x, y, h2, -, -, h3⟩
    exact ⟨IsClopen.eq_univ ⟨h1, hS.isSingularHSSurface.isOpen_of_mem_dsRegions hT⟩ (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty,
      by rw [h3, encard_pair h2]⟩

/-- The same, the hypotheses written out: « closed », « connected », « causal » (l.1116). -/
theorem dsRegions_shapes' [CompactSpace M] [ConnectedSpace M] (hA : IsSingularHSSurface M A) (hd : ∀ x ∈ A.sing, ¬ A.HasHighDegreeAt x)
    (hc : ¬ A.HasCCC) : ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A :=
  dsRegions_shapes ⟨hA, inferInstance, inferInstance, hd, hc⟩

/-- **The same when « CCC » is read with the curves of `bbslem:CTC`**, which may pass through the points of `𝒮` (OQ-193): a surface without them is causal in the
sense of record. So the corollary does not depend on that reading. -/
theorem dsRegions_shapes_of_noExt [CompactSpace M] [ConnectedSpace M] {B : LiftedSingularHSStructure M} {κ : ℝ} (hB : IsLiftedSingularHSSurface M B)
    (hd : ∀ x ∈ B.sing, ¬ B.toSingular.HasHighDegreeAt x) (hc : ¬ B.HasExtCCC κ) :
    ThierryAssembly.DSShapesPrinted B.toSingular ∧ ThierryAssembly.DSShapes B.toSingular :=
  dsRegions_shapes (ExtLeafCCC.surface_of_ext hB hd hc)

/-- **Each de Sitter region has an end of each sign**: a BTZ-like point of `T`, or a frontier photon, of that sign. -/
theorem exists_ends (hS : IsClosedCausalHSSurface A) : ∀ T ∈ A.dsRegions, ∀ b, ∃ z, LeafEndsNoTachyon.IsEnd A T b z := fun T hT b => by
  haveI := hS.compactSpace
  exact (ends_of_region hS.isSingularHSSurface (PhotonSides.not_highDegree_of_isCausal hS.isCausal) hT (fun ⟨γ, hγ, _⟩ => hS.isCausal.2 ⟨γ, hγ⟩)
    (fun x hx => MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (PhotonSides.dsRegions_subset hT hx.1)) b).1

/-- **Instance**: spheres with two tachyons of non-trivial holonomy, of both signs of record (`GX.ExtLeafCCC.corollaries_instance_tachyons`): the hypotheses hold together, and there is
a de Sitter region. For `b = true` the surface is not positive of record. -/
theorem instance_tachyons (b : Bool) : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M), IsClosedCausalHSSurface A ∧ Nonempty (M ≃ₜ Sph2) ∧
    (sTwo A).Nonempty ∧ (∀ x ∈ sTwo A, CycleReturn.HasHolonomyAt A x) ∧ (b = true → ¬ A.IsPositiveGlue) ∧ A.dsRegions.Nonempty ∧
    ThierryAssembly.DSShapesPrinted A ∧ ThierryAssembly.DSShapes A := by
  obtain ⟨L, _, C, Δ, -, -, h1, h2, -, h3, h4, h5, -⟩ := ExtLeafCCC.corollaries_instance_tachyons b isoBasePt_mem
  refine ⟨_, _, _, h1, h2, h3, h4, h5, ?_, dsRegions_shapes h1⟩
  obtain ⟨x, hx⟩ := h3
  obtain ⟨L', _, C', hC', hp, -⟩ := hx
  exact ⟨_, x, Or.inr ⟨L', inferInstance, C', hC', hp⟩, rfl⟩

end Corollary

end GX.DSShapesRegular
