import GX.BTZ.EGeZeroTube
import GX.BTZ.SmoothCauchy

/-!
# btz l.1090–1093, l.1571: the BTZ points of a Cauchy surface have disjoint spears, a locally finite family, in every `𝔼_{≥0}`-manifold

`papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no added hypothesis. No row is marked.

`M` is a globally hyperbolic Cauchy-maximal `𝔼_{≥0}`-manifold, massive particles included, connected or not; `Σ` is a Cauchy surface.

* `exists_spears`: spear neighbourhoods `U_b`, one for each BTZ point `b` of `Σ`, with `b` in the interior of `U_b`, in each of which `Σ` is a graph; they are pairwise
  disjoint and the family is locally finite. No condition on `Σ`, compact or not, smooth or not.
* `exists_star`: the surface `Σ*` of l.1090–1093 and l.1574 in `reg_{>0}(M)`, smooth, space-like, complete, for `Σ` complete or compact; near each massive point it is
  `Σ`, and it has the same massive points: what DEC-365 (c) asks of the two rows below.
* `isSmoothCauchyComplete_reg`: if `M` is Cauchy-complete, so is `reg_{>0}(M)`: the last clause of `btzprop:abs_max` (l.1078) and of `btzprop:reg_complete`
  (l.1566), in the strong sense of DEC-365 (`GX.SmoothCauchy.IsSmoothCauchyComplete`). `isSmoothCauchyComplete_reg_of_compact`: for `M` Cauchy-compact.
* `exists_instance`, `exists_instance_massive`: all the hypotheses at once; the first in a connected `M`, the second with a massive point on `Σ`.

**The proof.** The BTZ points of `Σ` are closed and isolated in `M` (`exists_nhds_subset`), so they have disjoint open neighbourhoods `O_b`, a locally finite
family (`exists_disjoint_nhds`). The domains of dependence `D(Σ ∩ O_b)` are then disjoint (`disjoint_dom`) and locally finite (`locallyFinite_dom`), each point
of `M` being related to a point of `Σ`. A spear whose vertex is in `D(Σ ∩ O_b)`, a little below `b`, is in it when its radius is small
(`GX.EGeZeroTube.exists_spear_subset_dom`). Nothing is asked on the sum of the radii.

## Hypothesis checklist

| paper | here |
|---|---|
| globally hyperbolic (l.224) | ⚠ reading: causal, with compact diamonds (DEC-358) |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal C {α \| 0 ≤ α}`; used by `GX.EGeZeroTube.btzlem_tube` only |
| Cauchy-complete (l.227) | ✓ `GX.SmoothCauchy.IsSmoothCauchyComplete` (DEC-365) |

## SCOPE (disclosed)

* That `reg_{>0}(M)` is Cauchy-maximal, or `𝔼_{A*}`-maximal, the other clause of the two rows, is not here.
* The instance with a massive point on `Σ` is not connected; no instance here has infinitely many BTZ points on `Σ`, and none has `Σ` compact.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal as pinned in `lake-manifest.json`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroSpearFamily

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroSpears
open EGeZeroTube (dom mem_dom_iff mem_dom isOpen_dom isAcausal cauchySide)

/-- In a metric space, the points of a closed set of isolated points have disjoint open neighbourhoods, which form a locally finite family. -/
theorem exists_disjoint_nhds {X : Type*} [MetricSpace X] {D : Set X} (hD : ∀ x, ∃ Z ∈ 𝓝 x, Z ∩ D ⊆ {x}) :
    ∃ O : D → Set X, (∀ b, IsOpen (O b)) ∧ (∀ b, (b : X) ∈ O b) ∧ (Pairwise fun b c => Disjoint (O b) (O c)) ∧ LocallyFinite O := by
  have h1 : ∀ x : X, ∃ r > 0, ∀ y ∈ D, dist y x < r → y = x := fun x => by
    obtain ⟨Z, hZ, h⟩ := hD x
    obtain ⟨r, hr, hrZ⟩ := Metric.mem_nhds_iff.1 hZ
    exact ⟨r, hr, fun y hy hyx => h ⟨hrZ hyx, hy⟩⟩
  choose r hr hrD using h1
  have h2 : ∀ x : X, ∀ y ∈ D, y ≠ x → r x ≤ dist y x := fun x y hy hne => not_lt.1 fun h => hne (hrD x y hy h)
  refine ⟨fun b => Metric.ball (b : X) (r b / 3), fun b => Metric.isOpen_ball, fun b => Metric.mem_ball_self (by linarith [hr b]), fun b c hbc => ?_,
    fun x => ⟨Metric.ball x (r x / 3), Metric.ball_mem_nhds _ (by linarith [hr x]), Set.Subsingleton.finite ?_⟩⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    have hne : (b : X) ≠ c := fun h => hbc (Subtype.ext h)
    have h3 := h2 c b b.2 hne
    have h4 := h2 b c c.2 hne.symm
    have h5 := dist_triangle_left (b : X) c y
    have h6 := dist_comm (b : X) c
    rw [Metric.mem_ball] at hy hy'
    linarith [hr b, hr c]
  · rintro b ⟨y, hy, hyx⟩ c ⟨z, hz, hzx⟩
    by_contra hbc
    have hne : (b : X) ≠ c := fun h => hbc (Subtype.ext h)
    rw [Metric.mem_ball] at hy hyx hz hzx
    have h3 := h2 c b b.2 hne
    have h4 := h2 b c c.2 hne.symm
    have h5 := dist_comm (b : X) c
    have h6 := dist_triangle_left (b : X) x y
    have h7 := dist_triangle_left (c : X) x z
    have h8 := dist_triangle_right (b : X) c x
    by_cases hb : (b : X) = x
    · have h9 := h2 x c c.2 (hb ▸ hne.symm)
      rw [hb] at h3 h5
      linarith [hr x, hr c]
    · have h9 := h2 x b b.2 hb
      by_cases hc : (c : X) = x
      · rw [hc] at h4 h5
        linarith [hr x, hr b]
      · have h10 := h2 x c c.2 hc
        linarith [hr x, hr b, hr c]

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M} {S : Set M}

/-- Disjoint parts of a Cauchy surface have disjoint domains of dependence. -/
theorem disjoint_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {U V : Set M} (h : Disjoint U V) :
    Disjoint (dom C S U) (dom C S V) := by
  refine disjoint_left.2 fun x hx hy => ?_
  rcases (cauchySide hC hG hS).cover x with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · exact disjoint_left.1 h ((mem_dom_iff.1 hx).1 σ hσ h1) ((mem_dom_iff.1 hy).1 σ hσ h1)
  · exact disjoint_left.1 h ((mem_dom_iff.1 hx).2 σ hσ h1) ((mem_dom_iff.1 hy).2 σ hσ h1)

/-- The domains of dependence of a locally finite family of parts of a Cauchy surface form a locally finite family. -/
theorem locallyFinite_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {ι : Type*} {O : ι → Set M}
    (hO : LocallyFinite O) : LocallyFinite fun i => dom C S (O i) := by
  have hs := cauchySide hC hG hS
  intro x
  have hK : IsCompact ((C.Jminus ⊤ {x} ∪ C.Jplus ⊤ {x}) ∩ S) := by
    refine (((hs.isCompact_future x).union (hs.isCompact_past x)).inter_right hs.isClosed).of_isClosed_subset ?_ ?_
    · exact ((Causal.Causality.isClosed_Jminus_of_isCompact hs.isClosed_le isCompact_singleton).union
        (Causal.Causality.isClosed_Jplus_of_isCompact hs.isClosed_le isCompact_singleton)).inter hs.isClosed
    · rintro y ⟨h | h, hy⟩
      · exact ⟨Or.inl ⟨⟨y, hy, C.le_refl trivial⟩, h⟩, hy⟩
      · exact ⟨Or.inr ⟨⟨y, hy, C.le_refl trivial⟩, h⟩, hy⟩
  obtain ⟨G, hG0, hKG, hfin⟩ : ∃ G : Set M, IsOpen G ∧ (C.Jminus ⊤ {x} ∪ C.Jplus ⊤ {x}) ∩ S ⊆ G ∧ {i | (O i ∩ G).Nonempty}.Finite := by
    refine hK.induction_on (p := fun K => ∃ G : Set M, IsOpen G ∧ K ⊆ G ∧ {i | (O i ∩ G).Nonempty}.Finite) ⟨∅, isOpen_empty, subset_rfl, by simp⟩
      (fun s t hst ⟨G, h1, h2, h3⟩ => ⟨G, h1, hst.trans h2, h3⟩) ?_ fun a _ => ?_
    · rintro s t ⟨G, h1, h2, h3⟩ ⟨G', h1', h2', h3'⟩
      refine ⟨G ∪ G', h1.union h1', union_subset_union h2 h2', (h3.union h3').subset ?_⟩
      rintro i ⟨y, hy, hy' | hy'⟩
      exacts [Or.inl ⟨y, hy, hy'⟩, Or.inr ⟨y, hy, hy'⟩]
    · obtain ⟨Z, hZ, hf⟩ := hO a
      exact ⟨interior Z, mem_nhdsWithin_of_mem_nhds (interior_mem_nhds.2 hZ), interior Z, isOpen_interior, subset_rfl,
        hf.subset fun i hi => hi.mono (inter_subset_inter_right _ interior_subset)⟩
  refine ⟨dom C S G, (isOpen_dom hC hG hS hG0).mem_nhds ⟨fun z hz => hKG ⟨Or.inl hz.1, hz.2⟩, fun z hz => hKG ⟨Or.inr hz.1, hz.2⟩⟩, hfin.subset ?_⟩
  rintro i ⟨y, hy, hyG⟩
  rcases hs.cover y with ⟨σ, hσ, h1⟩ | ⟨σ, hσ, h1⟩
  · exact ⟨σ, (mem_dom_iff.1 hy).1 σ hσ h1, (mem_dom_iff.1 hyG).1 σ hσ h1⟩
  · exact ⟨σ, (mem_dom_iff.1 hy).2 σ hσ h1, (mem_dom_iff.1 hyG).2 σ hσ h1⟩

/-- A point strictly before a point of a Cauchy surface `Σ` is in `I⁻(Σ)`. -/
theorem mem_Iminus_of_le_of_mem (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) {p q : M} (hq : q ∈ S) (hpq : C.le ⊤ p q)
    (hne : p ≠ q) : p ∈ C.Iminus ⊤ S := by
  have hA := singularFlatAxioms hC
  have hs := cauchySide hC hG hS
  have hpJ : p ∉ C.Jplus ⊤ S := by
    rintro ⟨s, h1, hsp⟩
    have hsq := isAcausal hC hG hS s h1 q hq (C.le_trans hsp hpq)
    subst hsq
    exact hne (hG.1 hpq hsp)
  have hcl : p ∈ closure (C.Iplus ⊤ {p}) := E0LM.Jplus_subset_closure_Iplus hA.pushUp hA.mem_Zplus p
    (Causal.Precausality.mem_Jplus_singleton.2 (C.le_refl trivial))
  obtain ⟨y, hyN, hyI⟩ := mem_closure_iff_nhds.1 hcl _ ((E0LM.sfa_isClosed_Jplus_cauchy hA hG (EGeZeroAddParam.curvesExtend hC hG) hS).isOpen_compl.mem_nhds hpJ)
  obtain ⟨s, h1, hys⟩ := (hs.cover y).resolve_left hyN
  exact ⟨s, h1, hA.pushUp.lt_of_lt_of_le (Causal.Precausality.mem_Iplus_singleton.1 hyI) hys⟩

/-- Near a BTZ point: a chart into `𝔼₀`, and a piece of its axis. -/
theorem exists_axis (hC : IsSpacetime C) {b : M} (hb : b ∈ singType M 0) : ∃ (e : OpenPartialHomeomorph M (ℝ × ℂ)) (t η : ℝ), IsEChart none e ∧
    0 < η ∧ b ∈ e.source ∧ e b = (t, 0) ∧ Metric.ball ((t, 0) : ℝ × ℂ) η ⊆ e.target ∧ ∀ s, |s - t| < η → ((s, 0) : ℝ × ℂ) ∈ e.target := by
  haveI := hC.isEManifold.locallyConnectedSpace
  obtain ⟨e, ⟨a, he⟩, hbe⟩ := IsEGeZeroManifold.exists_chart hC.isEManifold b
  obtain rfl : a = none := by
    have h5 := (hasType_of_isEChart he hbe).unique hb.1 hb.2
    rcases a with _ | θ
    · rfl
    · exact absurd h5 (ne_of_gt θ.2)
  have h0 : e b = ((e b).1, 0) := Prod.ext rfl ((he.mem_sing_iff none_ne_twoPi hbe).1 hb.1)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 e.open_target _ (e.map_source hbe)
  rw [h0] at hball
  exact ⟨e, _, η, he, hη, hbe, h0, hball, fun s hs => hball (by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt (by rwa [Real.dist_eq]) hη)⟩

/-- The BTZ points of a Cauchy surface are isolated, and they form a closed set. -/
theorem exists_nhds_subset (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : C.IsCauchySurface S) (x : M) :
    ∃ Z ∈ 𝓝 x, Z ∩ (S ∩ singType M 0) ⊆ {x} := by
  haveI := hC.isEManifold.locallyConnectedSpace
  by_cases hx : x ∈ S ∩ singType M 0
  · obtain ⟨e, t, η, he, hη, hxe, hxt, hball, -⟩ := exists_axis hC hx.2
    refine ⟨e.source ∩ e ⁻¹' Metric.ball ((t, 0) : ℝ × ℂ) η, (e.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds ⟨hxe, by
      show e x ∈ Metric.ball ((t, 0) : ℝ × ℂ) η; rw [hxt]; exact Metric.mem_ball_self hη⟩, ?_⟩
    rintro y ⟨⟨hye, hyb⟩, hyS, hy0⟩
    have h1 : e y = ((e y).1, 0) := Prod.ext rfl ((he.mem_sing_iff none_ne_twoPi hye).1 hy0.1)
    rw [mem_preimage, h1, Metric.mem_ball, Prod.dist_eq, dist_self, max_lt_iff, Real.dist_eq, abs_lt] at hyb
    have hI : ∀ s, |s - t| < η → ((s, 0) : ℝ × ℂ) ∈ e.target := fun s hs => hball (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self]; exact max_lt (by rwa [Real.dist_eq]) hη)
    have e1 : y = e.symm ((e y).1, 0) := by rw [← h1, e.left_inv hye]
    have e2 : x = e.symm (t, 0) := by rw [← hxt, e.left_inv hxe]
    have hac := isAcausal hC hG hS
    rcases le_total (e y).1 t with h | h
    · have h2 := le_of_axis hC he h fun s hs => hI s (abs_lt.2 ⟨by linarith [hs.1, hyb.1.1], by linarith [hs.2]⟩)
      rw [← e1, ← e2] at h2
      exact hac _ hyS _ hx.1 h2
    · have h2 := le_of_axis hC he h fun s hs => hI s (abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2, hyb.1.2]⟩)
      rw [← e1, ← e2] at h2
      exact (hac _ hx.1 _ hyS h2).symm
  · exact ⟨_, ((cauchySide hC hG hS).isClosed.inter (isClosed_singType hC.isEManifold 0)).isOpen_compl.mem_nhds hx, fun y hy => absurd hy.2 hy.1⟩

/-- **One spear, as small as wanted**: `b` a BTZ point of the Cauchy surface `Σ`, `O` a neighbourhood of `b`. There is a spear neighbourhood contained in the
domain of dependence of `Σ ∩ O`, with `b` in its interior, in which `Σ` is a graph. -/
theorem exists_spear_in_dom (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) (hS : C.IsCauchySurface S) {b : M}
    (hbS : b ∈ S) (hb : b ∈ singType M 0) {O : Set M} (hO : IsOpen O) (hbO : b ∈ O) :
    ∃ (p : M) (R : ℝ) (U : Set M), IsSpearNbhd C (connectedComponentIn (Sing 𝐆 𝐗 M) b) p R U ∧ CuspCauchy.IsGraphIn S R U ∧ b ∈ interior U ∧
      U ⊆ dom C S O := by
  haveI := hC.isEManifold.locallyConnectedSpace
  obtain ⟨e₀, t, η, he₀, hη, hbe, hbt, -, hax⟩ := exists_axis hC hb
  have hb' : e₀.symm (t, 0) = b := by rw [← hbt, e₀.left_inv hbe]
  have ht : ((t, 0) : ℝ × ℂ) ∈ e₀.target := hax t (by simpa using hη)
  -- the vertex `p`, on the axis, a little below `b`
  have hcont : ContinuousAt (fun s : ℝ => e₀.symm (s, 0)) t :=
    ContinuousAt.comp (f := fun s : ℝ => ((s, 0) : ℝ × ℂ)) (e₀.continuousAt_symm ht) (by fun_prop)
  obtain ⟨δ, hδ, hδO⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually ((isOpen_dom hC hG hS hO).mem_nhds
    (show e₀.symm (t, 0) ∈ dom C S O by rw [hb']; exact mem_dom hC hG hS hbS hbO)))
  obtain ⟨s, hst, hsδ, hsη⟩ : ∃ s < t, t - s < δ ∧ t - s < η :=
    ⟨t - min δ η / 2, by linarith [lt_min hδ hη], by linarith [min_le_left δ η, lt_min hδ hη], by linarith [min_le_right δ η, lt_min hδ hη]⟩
  have hI : ∀ u ∈ Icc s t, ((u, 0) : ℝ × ℂ) ∈ e₀.target := fun u hu => hax u (abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  have hss : s ∈ Icc s t := left_mem_Icc.2 hst.le
  have hpdom : e₀.symm (s, 0) ∈ dom C S O := hδO (by rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩)
  have hpb : C.le ⊤ (e₀.symm (s, 0)) b := hb' ▸ le_of_axis hC he₀ hst.le hI
  have hne : e₀.symm (s, 0) ≠ b := fun h => hst.ne (congrArg Prod.fst (e₀.symm.injOn (hI s hss) ht (h.trans hb'.symm)))
  have hsing : ∀ u ∈ Icc s t, e₀.symm (u, 0) ∈ Sing 𝐆 𝐗 M := fun u hu =>
    (he₀.mem_sing_iff none_ne_twoPi (e₀.map_target (hI u hu))).2 (by rw [e₀.right_inv (hI u hu)])
  have hp0 : e₀.symm (s, 0) ∈ singType M 0 := ⟨hsing s hss, hasType_of_isEChart he₀ (e₀.map_target (hI s hss))⟩
  have hpΔ : e₀.symm (s, 0) ∈ connectedComponentIn (Sing 𝐆 𝐗 M) b := by
    have hc : ContinuousOn (fun u : ℝ => e₀.symm (u, 0)) (Icc s t) := e₀.continuousOn_symm.comp
      (continuous_id.prodMk continuous_const).continuousOn fun u hu => hI u hu
    exact (isPreconnected_Icc.image _ hc).subset_connectedComponentIn ⟨t, right_mem_Icc.2 hst.le, hb'⟩
      (by rintro _ ⟨u, hu, rfl⟩; exact hsing u hu) ⟨s, hss, rfl⟩
  have hΔ : IsBTZLine (connectedComponentIn (Sing 𝐆 𝐗 M) b) := ⟨b, hb, rfl⟩
  obtain ⟨v, ρ, e, τ, hρ, he, hsub, hv, hc, hpos, hgr, -⟩ := EGeZeroAddParam.exists_chart_graph hC hG hS
    ⟨_, EGeZeroTube.btzlem_tube hC hG hmax hΔ hpΔ⟩ hpΔ (mem_Iminus_of_le_of_mem hC hG hS hbS hpb hne)
  -- the radius
  let W := EGeZeroAddParam.dom e
  let f : W → M := EGeZeroAddParam.inv e
  have hfa : IsAEMorphism 𝐆 𝐗 f := EGeZeroAddParam.isAEMorphism_inv he
  have hfo : IsOpenEmbedding f := EGeZeroAddParam.isOpenEmbedding_inv e
  have hW : spear v ρ ⊆ W := EGeZeroAddParam.spear_subset_dom hsub
  have hfv : f ⟨vertex v, hW (vertex_mem_spear hρ.le le_rfl)⟩ = e₀.symm (s, 0) := by show e.symm (co (vertex v)) = _; rw [co_vertex, hv]
  obtain ⟨R, hR, hRρ, hRsub⟩ := EGeZeroTube.exists_spear_subset_dom hC hG hfa hfo hρ hW hS hO (by rw [hfv]; exact hpdom)
  have hW' : spear v R ⊆ W := fun x hx => hW ⟨hx.1, hx.2.trans hRρ⟩
  have hN := isSpearNbhd_of_chart hC hG hfa hfo hR hW'
  rw [show f ⟨vertex v, hW' (vertex_mem_spear hR.le le_rfl)⟩ = e₀.symm (s, 0) from hfv, ← hΔ.eq_of_mem hpΔ] at hN
  obtain ⟨φ, h1, h2, -, h3⟩ := exists_isSingIso hfa hfo hR hW'
  refine ⟨_, R, _, hN, ⟨hR, v, φ, τ, h1, (frontier_eq_iff hR φ).2 ⟨isClosed_img hC hG hfa hfo hR hW', h3⟩,
    hc.mono (Metric.closedBall_subset_closedBall hRρ), fun z hz => ?_, fun x => ?_⟩, ?_, hRsub⟩
  · linarith [hpos z (hz.trans hRρ)]
  · have h4 := h2 (φ.symm x)
    rw [← h4]
    simp only [φ.apply_symm_apply]
    exact hgr (co x) ⟨x.2.1, x.2.2.trans hRρ⟩
  · exact subset_interior_iff_mem_nhdsSet.2 hN.mem_nhdsSet ⟨mem_connectedComponentIn hb.1, hpb, hne.symm⟩

/-- **The BTZ points of a Cauchy surface have disjoint spears, a locally finite family** (l.1090–1093, l.1571): `M` globally hyperbolic and Cauchy-maximal,
massive particles included, connected or not, `Σ` any Cauchy surface. Each BTZ point `b` of `Σ` is in the interior of a spear neighbourhood `U_b` around its line,
in which `Σ` is a graph; the `U_b` are pairwise disjoint and locally finite. For one `b` the spear can be as small as wanted: `exists_spear_in_dom`. -/
theorem exists_spears (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) (hS : C.IsCauchySurface S) :
    ∃ (p : ↥(S ∩ singType M 0) → M) (R : ↥(S ∩ singType M 0) → ℝ) (U : ↥(S ∩ singType M 0) → Set M),
      (∀ b : ↥(S ∩ singType M 0), IsSpearNbhd C (connectedComponentIn (Sing 𝐆 𝐗 M) (b : M)) (p b) (R b) (U b)) ∧ (∀ b, CuspCauchy.IsGraphIn S (R b) (U b)) ∧
      (∀ b : ↥(S ∩ singType M 0), (b : M) ∈ interior (U b)) ∧ (Pairwise fun b c => Disjoint (U b) (U c)) ∧ LocallyFinite U := by
  haveI := hC.t2; haveI := hC.secondCountable
  haveI := (singularFlatAxioms hC).locallyCompact
  letI := metrizableSpaceMetric M
  obtain ⟨O, h1, h2, h3, h4⟩ := exists_disjoint_nhds (exists_nhds_subset hC hG hS)
  choose p R U h5 h6 h7 h8 using fun b : ↥(S ∩ singType M 0) => exists_spear_in_dom hC hG hmax hS b.2.1 b.2.2 (h1 b) (h2 b)
  exact ⟨p, R, U, h5, h6, h7, fun b c hbc => (disjoint_dom hC hG hS (h3 hbc)).mono (h8 b) (h8 c), (locallyFinite_dom hC hG hS h4).subset h8⟩

/-- **The surface `Σ*`** (l.1090–1093, l.1574), no spear being given: `M` globally hyperbolic and Cauchy-maximal, `Σ` a smooth space-like Cauchy surface, complete or
compact. There is a smooth space-like Cauchy surface `Σ*` of `reg_{>0}(M)`, metrically complete; it has the massive points of `Σ` and no other one, and it is `Σ` near
each of them, so that what is asked of `Σ` there, « space-like » in any sense (DEC-365 (c)), holds for `Σ*`; it is smooth at them (l.395) if `Σ` is. -/
theorem exists_star (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) (hS : CuspCauchy.IsSmoothCauchySurface C S)
    (hc : CuspCauchy.IsMetricallyComplete S ∨ IsCompact S) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    ∃ S' : Set O, CuspCauchy.IsSmoothCauchySurface (openCausality C O) S' ∧ CuspCauchy.IsMetricallyComplete S' ∧
      (∀ y : O, (y : M) ∈ Sing 𝐆 𝐗 M → (y ∈ S' ↔ (y : M) ∈ S) ∧ (y ∈ S' → ∀ᶠ z : O in 𝓝 y, z ∈ S' ↔ (z : M) ∈ S)) ∧
      (EGeZeroAddParam.IsSurface ∞ S → EGeZeroAddParam.IsSurface ∞ S') := by
  haveI := hC.isEManifold.locallyConnectedSpace
  obtain ⟨p, R, U, -, h5, h6, h7, h8⟩ := exists_spears hC hG hmax hS.cauchy
  obtain ⟨S', h1, h2, -, h3⟩ := CuspCauchy.exists_star hC hG hS hc h5 h7 h8 (fun b hb => mem_iUnion.2 ⟨⟨b, hb⟩, h6 _⟩) hO
  have hOs := (btzrem_reg_GH hC hG hO).2.1
  refine ⟨S', h1, h2, fun y hy => ⟨⟨fun h => (h3 y h hy).self_of_nhds.1 h, fun hyS => ?_⟩, fun h => h3 y h hy⟩, fun hS' => ?_⟩
  · -- the massive line of `y` meets `Σ*` in a point of `Σ`, which is `y` since `Σ` is acausal
    obtain ⟨γ, h0, -, hγ, hr⟩ := exists_line hOs (p := y) (by rw [sing_opensSingular]; exact hy)
    obtain ⟨_, ⟨⟨t, -, rfl⟩, htS⟩, -⟩ := h1.cauchy univ γ hγ
    have ht : (γ t : M) ∈ Sing 𝐆 𝐗 M := by
      have h4 : γ t ∈ Sing 𝐆 𝐗 O := connectedComponentIn_subset _ _ (hr ▸ mem_range_self t)
      rwa [sing_opensSingular] at h4
    have htS' := (h3 _ htS ht).self_of_nhds.1 htS
    have hle : ∀ a b : O, (openCausality C O).le ⊤ a b → C.le ⊤ (a : M) b := fun a b h => C.le_mono le_top h
    have hEq : (γ t : M) = y := by
      rcases le_total t 0 with h | h
      · exact isAcausal hC hG hS.cauchy _ htS' _ hyS (hle _ _ (by simpa only [h0] using hγ.1.le_of_le trivial trivial h))
      · exact (isAcausal hC hG hS.cauchy _ hyS _ htS' (hle _ _ (by simpa only [h0] using hγ.1.le_of_le trivial trivial h))).symm
    rwa [← Subtype.ext hEq]
  · refine (SmoothCauchy.isSurface_iff (n := ⊤) le_top h1.spacelike).2 fun y hy hs => ?_
    have h4 := h3 y hy (by rwa [sing_opensSingular] at hs)
    exact SmoothCauchy.isSurfaceAt_congr (SmoothCauchy.isSurfaceAt_opens (n := ⊤) le_top O hOs.isEManifold (hS' y (h4.self_of_nhds.1 hy))) h4

/-- **`reg_{>0}(M)` is Cauchy-complete**, in the strong sense of DEC-365: the last clause of `btzprop:abs_max` (l.1078) and of `btzprop:reg_complete` (l.1566), for
every globally hyperbolic Cauchy-maximal `𝔼_{≥0}`-manifold `M` that is Cauchy-complete, massive particles included, finitely many BTZ lines or not, connected or not.
A row says also that the surface is that of `M` near the massive points (DEC-365 (c)): `exists_star`. -/
theorem isSmoothCauchyComplete_reg (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α})
    (h : SmoothCauchy.IsSmoothCauchyComplete C) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    SmoothCauchy.IsSmoothCauchyComplete (openCausality C O) := by
  obtain ⟨S, h1, h2, h3⟩ := h
  obtain ⟨S', h4, h5, -, h6⟩ := exists_star hC hG hmax h1 (Or.inl h3) hO
  exact ⟨S', h4, h6 h2, h5⟩

/-- The same for a Cauchy-compact `M`, the hypothesis of l.1078. -/
theorem isSmoothCauchyComplete_reg_of_compact (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α})
    (h : SmoothCauchy.IsSmoothCauchyCompact C) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    SmoothCauchy.IsSmoothCauchyComplete (openCausality C O) :=
  isSmoothCauchyComplete_reg hC hG hmax (h.isSmoothCauchyComplete hC hG) hO

attribute [local instance] causalStr in
/-- **An instance of all the hypotheses of `isSmoothCauchyComplete_reg`**, with a BTZ point on `Σ`: the maximal Cauchy extension `M` of `𝔼₀`, and the image of
the slice `τ = 0`. For `exists_spears` with a massive line in a connected `M`, take the manifold of `GX.EGeZeroTube.exists_instance` and any Cauchy surface. -/
theorem exists_instance : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M) (S : Set M), IsSpacetime C ∧
    ConnectedSpace M ∧ C.GloballyHyperbolic ∧ E0Class.IsCauchyMaximal C {α | 0 ≤ α} ∧ CuspCauchy.IsSmoothCauchySurface C S ∧ EGeZeroAddParam.IsSurface ∞ S ∧
      CuspCauchy.IsMetricallyComplete S ∧ (S ∩ singType M 0).Nonempty := by
  have hn : (none : AIdx) ≠ twoPi := none_ne_twoPi
  have hE := isSpacetime_model none
  haveI : ConnectedSpace (EAll none) := (eCoord none).symm.surjective.connectedSpace (eCoord none).symm.continuous
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hE) (globallyHyperbolic_model none)
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : E0Class.IsCauchyEmb (modelCausality none) C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hE hC).2 h2
  have hφo := hφ.isOpenEmbedding
  have hS' : CuspCauchy.IsSmoothCauchySurface C (φ '' CuspCauchy.slice none) := by
    refine ⟨EGeZeroTube.image_cauchy hE hC hφ (CuspCauchy.isCauchySurface_slice none), ?_⟩
    rintro _ ⟨x, -, rfl⟩ hr
    exact CuspCauchy.isSpacelikeAt_slice hn hφ.isAEMorphism hφo (fun x => hφo.injective.mem_set_image) hr
  refine ⟨M, _, _, C, _, hC, hφ.connectedSpace hC, hφ.globallyHyperbolic_target, (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).2 h3, hS', ?_,
    CuspCauchy.isMetricallyComplete_slice hC hφ.globallyHyperbolic_target hS' hn hφ.isAEMorphism hφo rfl,
    ⟨φ ((eCoord none).symm (0, 0)), ⟨_, by simp [CuspCauchy.slice], rfl⟩, ?_⟩⟩
  · rintro _ ⟨x, -, rfl⟩
    exact (EGeZeroAddParam.slice_at hn hφ.isAEMorphism hφo (fun x => hφo.injective.mem_set_image) (by simp) x).1
  · exact mem_singType_image hφ.isAEMorphism hφo ⟨fun h => (IsomFamily.mem_reg_iff hn _).1 h (by simp), hasType_model none _⟩

/-- A Cauchy sequence of a slice converges if the curves of the slice that begin in the image of one model stay in it. -/
theorem exists_tendsto_of_side {S : Set M} {a : AIdx} {j : EAll a → M} (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hS : CuspCauchy.IsSmoothCauchySurface C S)
    (ha : a ≠ twoPi) (hj : IsAEMorphism 𝐆 𝐗 j) (ho : IsOpenEmbedding j) (hjS : ∀ x, j x ∈ S ↔ (eCoord a x).1 = 0)
    (hside : ∀ g : ℝ → M, Continuous g → (∀ t, g t ∈ S) → g 0 ∈ range j → ∀ t, g t ∈ range j) {u : ℕ → S} (hu : CauchySeq fun k => CuspCauchy.Len.mk (u k)) {N : ℕ}
    (hN : ∀ k ≥ N, (u k : M) ∈ range j) : ∃ y, Tendsto (fun k => CuspCauchy.Len.mk (u k)) atTop (𝓝 y) := by
  obtain ⟨k, hk, hlen⟩ := CuspCauchy.exists_length_ge ha hj ho hjS
  choose x hx using fun i : ℕ => hN (i + N) (Nat.le_add_left N i)
  have hcz : CauchySeq fun i => (eCoord a (x i)).2 := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    have hε' : 0 < ENNReal.ofReal k * ε := ENNReal.mul_pos (ENNReal.ofReal_pos.2 hk).ne' hε.ne'
    obtain ⟨N', hN'⟩ := EMetric.cauchySeq_iff.1 hu _ hε'
    refine ⟨N', fun m hm n hn => ?_⟩
    obtain ⟨g, g1, g2, g3, g4, g5, g6⟩ := CuspCauchy.exists_curve (hN' (n + N) (by omega) (m + N) (by omega))
    have h2 := (hlen g (x n) (x m) g1 g2 g3 (g4.trans (hx n).symm) (g5.trans (hx m).symm) (hside g g1 g2 (by rw [g4]; exact ⟨_, hx n⟩))).trans_lt g6
    rw [ENNReal.ofReal_mul hk.le] at h2
    have h3 := lt_of_mul_lt_mul_left' h2
    rwa [← dist_eq_norm, ← edist_dist] at h3
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcz
  have h0 : ∀ i, (eCoord a (x i)).1 = 0 := fun i => (hjS _).1 (by rw [hx i]; exact (u _).2)
  have hqS : j ((eCoord a).symm (0, z)) ∈ S := (hjS _).2 (by simp)
  refine ⟨CuspCauchy.Len.mk ⟨_, hqS⟩, CuspCauchy.tendsto_len_of_subseq hC hG hS.cauchy (n := ⊤) le_top hS.spacelike hu (φ := fun i => i + N) (strictMono_id.add_const N) ?_⟩
  rw [tendsto_subtype_rng]
  have h1 : Tendsto (fun i => eCoord a (x i)) atTop (𝓝 (0, z)) := by
    refine (Tendsto.prodMk_nhds tendsto_const_nhds hz).congr fun i => ?_
    exact Prod.ext (h0 i).symm rfl
  have h2 : Tendsto (fun i => j ((eCoord a).symm (eCoord a (x i)))) atTop (𝓝 (j ((eCoord a).symm (0, z)))) :=
    ((ho.continuous.comp (eCoord a).symm.continuous).tendsto _).comp h1
  refine h2.congr fun i => ?_
  rw [Homeomorph.symm_apply_apply, hx i]

attribute [local instance] causalStr sumStructure in
/-- **An instance of all the hypotheses of `exists_star` with a massive point and a BTZ point on `Σ`**, for every angle `α ≠ 2π`: the maximal Cauchy extension of
`𝔼_α ⊔ 𝔼₀`, and the image of the two slices. It is not connected. -/
theorem exists_instance_massive {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M)
    (C : Causal.Causality M) (S : Set M), IsSpacetime C ∧ C.GloballyHyperbolic ∧ E0Class.IsCauchyMaximal C {α | 0 ≤ α} ∧ CuspCauchy.IsSmoothCauchySurface C S ∧
      EGeZeroAddParam.IsSurface ∞ S ∧ CuspCauchy.IsMetricallyComplete S ∧ (S ∩ singType M α).Nonempty ∧ (S ∩ singType M 0).Nonempty := by
  let a : AIdx := some ⟨α, h0⟩
  have ha : a ≠ twoPi := fun h => h2 (congrArg Subtype.val (Option.some_injective _ h))
  have hn : (none : AIdx) ≠ twoPi := none_ne_twoPi
  let D := E0.sumCausality (modelCausality a) (modelCausality none)
  have hD : IsSpacetime D := isSpacetime_sum (isSpacetime_model a) (isSpacetime_model none)
    (absolutelyMinimal_sum (isSpacetime_model a).4 (isSpacetime_model none).4)
  have hDG : D.GloballyHyperbolic := globallyHyperbolic_sum (globallyHyperbolic_model a) (globallyHyperbolic_model none)
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hD) hDG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : E0Class.IsCauchyEmb D C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hD hC).2 h2
  have hφo := hφ.isOpenEmbedding
  have hla : IsAEMorphism 𝐆 𝐗 (φ ∘ Sum.inl : EAll a → M) := hφ.isAEMorphism.comp isAEMorphism_inl
  have hra : IsAEMorphism 𝐆 𝐗 (φ ∘ Sum.inr : EAll none → M) := hφ.isAEMorphism.comp isAEMorphism_inr
  have hlo : IsOpenEmbedding (φ ∘ Sum.inl : EAll a → M) := hφo.comp IsOpenEmbedding.inl
  have hro : IsOpenEmbedding (φ ∘ Sum.inr : EAll none → M) := hφo.comp IsOpenEmbedding.inr
  let S : Set M := φ '' CuspCauchy.slice₂ a none
  have hlS : ∀ x, (φ ∘ Sum.inl : EAll a → M) x ∈ S ↔ (eCoord a x).1 = 0 := fun x => hφo.injective.mem_set_image.trans (CuspCauchy.inl_mem_slice₂ x)
  have hrS : ∀ x, (φ ∘ Sum.inr : EAll none → M) x ∈ S ↔ (eCoord none x).1 = 0 := fun x => hφo.injective.mem_set_image.trans (CuspCauchy.inr_mem_slice₂ x)
  have hS : CuspCauchy.IsSmoothCauchySurface C S := by
    refine ⟨EGeZeroTube.image_cauchy hD hC hφ (CuspCauchy.isCauchySurface_slice₂ a none), ?_⟩
    rintro _ ⟨x | x, -, rfl⟩ hr
    · exact CuspCauchy.isSpacelikeAt_slice ha hla hlo hlS hr
    · exact CuspCauchy.isSpacelikeAt_slice hn hra hro hrS hr
  have hcov : ∀ y ∈ S, y ∈ range (φ ∘ Sum.inl : EAll a → M) ∨ y ∈ range (φ ∘ Sum.inr : EAll none → M) := by
    rintro _ ⟨x | x, -, rfl⟩
    exacts [Or.inl ⟨x, rfl⟩, Or.inr ⟨x, rfl⟩]
  have hdis : Disjoint (range (φ ∘ Sum.inl : EAll a → M)) (range (φ ∘ Sum.inr : EAll none → M)) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    cases hφo.injective hy
  have hl : ∀ g : ℝ → M, Continuous g → (∀ t, g t ∈ S) → g 0 ∈ range (φ ∘ Sum.inl : EAll a → M) → ∀ t, g t ∈ range (φ ∘ Sum.inl : EAll a → M) :=
    fun g hg hgS h t => (isPreconnected_range hg).subset_left_of_subset_union hlo.isOpen_range hro.isOpen_range hdis
      (by rintro _ ⟨t, rfl⟩; exact hcov _ (hgS t)) ⟨g 0, mem_range_self 0, h⟩ (mem_range_self t)
  have hr : ∀ g : ℝ → M, Continuous g → (∀ t, g t ∈ S) → g 0 ∈ range (φ ∘ Sum.inr : EAll none → M) → ∀ t, g t ∈ range (φ ∘ Sum.inr : EAll none → M) :=
    fun g hg hgS h t => (isPreconnected_range hg).subset_right_of_subset_union hlo.isOpen_range hro.isOpen_range hdis
      (by rintro _ ⟨t, rfl⟩; exact hcov _ (hgS t)) ⟨g 0, mem_range_self 0, h⟩ (mem_range_self t)
  refine ⟨M, _, _, C, S, hC, hφ.globallyHyperbolic_target, (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hC.isEManifold).2 h3, hS, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨x | x, -, rfl⟩
    · exact (EGeZeroAddParam.slice_at ha hla hlo hlS (by simp) x).1
    · exact (EGeZeroAddParam.slice_at hn hra hro hrS (by simp) x).1
  · refine EMetric.complete_of_cauchySeq_tendsto fun u hu => ?_
    let v : ℕ → S := fun k => Causal.Flat.LocalLengthSpace.toSpace (u k)
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff'.1 hu 1 one_pos
    have hc : ∀ k ≥ N, ∃ g : ℝ → M, Continuous g ∧ (∀ t, g t ∈ S) ∧ g 0 = v N ∧ g 1 = v k := fun k hk => by
      have h := hN k hk
      rw [edist_comm] at h
      obtain ⟨g, g1, g2, -, g4, g5, -⟩ := CuspCauchy.exists_curve (x := v N) (y := v k) h
      exact ⟨g, g1, g2, g4, g5⟩
    rcases hcov _ (v N).2 with h | h
    · refine exists_tendsto_of_side hC hφ.globallyHyperbolic_target hS ha hla hlo hlS hl (u := v) hu (N := N) fun k hk => ?_
      obtain ⟨g, g1, g2, g3, g4⟩ := hc k hk
      rw [← g4]; exact hl g g1 g2 (g3 ▸ h) 1
    · refine exists_tendsto_of_side hC hφ.globallyHyperbolic_target hS hn hra hro hrS hr (u := v) hu (N := N) fun k hk => ?_
      obtain ⟨g, g1, g2, g3, g4⟩ := hc k hk
      rw [← g4]; exact hr g g1 g2 (g3 ▸ h) 1
  · exact ⟨_, (hlS ((eCoord a).symm (0, 0))).2 (by simp), mem_singType_image hla hlo ⟨fun h => (IsomFamily.mem_reg_iff ha _).1 h (by simp), hasType_model a _⟩⟩
  · exact ⟨_, (hrS ((eCoord none).symm (0, 0))).2 (by simp), mem_singType_image hra hro ⟨fun h => (IsomFamily.mem_reg_iff hn _).1 h (by simp), hasType_model none _⟩⟩

end EGeZeroSpearFamily

end GX
