import GX.Singular.CylinderRegular
import GX.SingularII.Developing

/-!
# A leaf of codimension at least three with nothing singular around it is regular

Target `T-gx-leaf-codim-three` (`roadmap/roadmap.toml`; research target, kind `research`, no ledger label).
Source: `lectures/particles/PLAN.md`, « Why two ». 0 `sorry`, standard axioms only. No row of a paper is
claimed.

> A sheet of codimension k ≥ 3 with no other singular point near it, along which the space is a cone, and whose
> directions form a sphere, is regular: S^{k−1} is compact and simply connected, so its developing map is a
> homeomorphism.

The sheets of the lecture notes are called leaves here. More generally it is enough that the developing map
extends continuously to the leaf and sends it into a leaf of `X`, without folding it. Without « a cone » the
sentence is false in every codimension at least two (inversion).

In what follows `𝓜` is the maximal atlas of a singular `(G, X)`-manifold `M`, and `support 𝓜` the set of its
regular points (`GX.Reg` is `support (aeAtlas G X M)` by definition).
A map `D` is a *developing map* on a set if near each of its points it is a chart of `𝓜` followed by an
element of `G`.

## Main declarations

* **The sphere of the directions.** `GX.isHomeomorph_of_isProperMap`, `GX.isHomeomorph_of_compactSpace`: a
  local homeomorphism from a compact connected Hausdorff space (a proper one, from a connected one) to a simply
  connected space is a homeomorphism. `GX.simplyConnectedSpace_sphere`: the unit sphere is simply connected
  in dimension at least three; `GX.isHomeomorph_sphere`, the two together. `GX.exists_homeomorph_isGXMorphism`:
  a compact simply connected `(Γ, Y)`-manifold is isomorphic to `Y`, if `Y` is simply connected.
* **The cone.** `GX.isHomeomorph_of_conical`: a map `Φ : E → F` with `Φ (t w) = t Φ w`, a local homeomorphism
  outside `0`, is a homeomorphism if `dim F ≥ 3`. `GX.mem_support_of_cone`, `GX.mem_support_of_cone_sphere`:
  if near `x` the space `M` is `E × Z`, and the developing map is the cone over a map of the directions, times
  the identity of `Z`, outside `{0} × Z`, then `x` is regular. `GX.mem_support_of_cone_charts`: the same where the
  cone is given direction by direction; one developing map outside the leaf is then a consequence of `dim E ≥ 3`.
* **The strongest form.** `GX.exists_mem_atlas_of_leaf`, `GX.mem_support_of_leaf`: `D` is continuous near `x`,
  a developing map at the regular points, injective on the singular points, and sends them into a leaf `{0} × Z`
  of codimension at least three of `X`. Then `x` is regular. Nothing is assumed on the form of `M` around
  the singular points: no product, no cone, no sphere. It rests on a statement of topology,
  `GX.exists_openPartialHomeomorph_of_leaf` (removable singularities of local homeomorphisms).
* **An isolated point.** `GX.mem_support_iff_exists_tendsto`: if a developing map is defined around `x`, without
  `x`, and `dim X ≥ 3`, then `x` is regular iff this map has a limit at `x`.
  `GX.exists_dev_not_tendsto_of_isolated`: if `M` is a manifold of dimension at least three, such a map exists
  around an isolated singular point, and has no limit there.
* **When `D` exists.** `GX.exists_dev_of_isSimplyConnected`: when the regular points of an open set form a
  simply connected set. For a product this is so: `GX.isSimplyConnected_ball_diff_leaf`.
* **The hypotheses are needed.** `GX.inversion_support`: the chart `(w, z) ↦ (w / |w|², z)` outside
  `{0} × Z`, in any codimension at least two; the whole leaf is singular. `GX.collapse_singular`: a developing
  map which extends, sends the leaf into the leaf, and folds a segment of it to a point; the segment is singular.
  `GX.antipodal_quotient`: the quotient of `E` by `{1, -1}`, the cone over a projective space; its vertex is
  the only singular point (`GX.orbitMk_notMem_support`: the image of a fixed point is singular). In codimension
  two, the cone of angle `4π`, `GX.cylinder_cone_regular_iff`.
* **An instance**: `GX.support_eq_univ_of_leaf_removed`, all the hypotheses of `GX.mem_support_of_cone` at once.

## Hypothesis checklist

| text | here |
|---|---|
| codimension `k ≥ 3` | ✓ `2 < Module.rank ℝ F`, where `X` has coordinates with values in `F × Z` near the leaf |
| no other singular point near the leaf | ✓ in `mem_support_of_cone`: the charts are given outside `{0} × Z`; in `mem_support_of_leaf` the singular set is any set which `D` sends injectively into the leaf |
| the directions form a sphere | ⚠ weakened: in `mem_support_of_cone` the unit sphere of `E`, `dim E ≥ 2`; `isHomeomorph_sphere` asks for a compact connected Hausdorff space; not asked in `mem_support_of_leaf`. In these theorems `D` is given, single valued; in `mem_support_of_cone_charts` it is deduced from the sphere being simply connected, `dim E ≥ 3` |
| the space is a cone along the leaf | ✓ `mem_support_of_cone_charts`, and needed: `inversion_support`. In `mem_support_of_cone` the map `Φ` is continuous with `Φ 0 = 0`; that it is homogeneous is not used |
| `(G, X)` rigid, `X` Hausdorff and locally connected | ✓ carried |
| `M` Hausdorff, locally connected, with a countable basis | ✓ carried; `M` locally compact is added (true for a manifold); `M` locally path-connected and the action faithful where `D` is constructed |

## SCOPE (disclosed)

* **(a)** `F` and `Z` are normed spaces. `F` may have infinite dimension, but then `M` is not locally compact near
  a regular point.
* **(b)** In the topological category, a leaf `P` of `X` has to be flat (`X = F × Z` near it, `P = {0} × Z`).
  For a wild `P` the statement is expected to fail (branched coverings from the double suspension
  theorem); this is a remark, and nothing is proved about it.
* **(c)** That the geometry near a leaf of a given `(G, X)` is a cone is not proved here; it is a hypothesis.
* **(d)** `GX.antipodal_quotient` does not say that the quotient is not a manifold; for `dim E = 3` it is known
  that it is not one.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. Simply connected spaces: two open pieces, a ball without a leaf, the sphere -/

section SimplyConnected

/-- **Two simply connected open sets with a connected intersection have a simply connected union**, in a
locally path-connected space (the easy case of van Kampen's theorem). -/
theorem isSimplyConnected_union {A : Type*} [TopologicalSpace A] [LocPathConnectedSpace A] {U V : Set A}
    (hU : IsOpen U) (hV : IsOpen V) (hUs : IsSimplyConnected U) (hVs : IsSimplyConnected V)
    (hUV : IsConnected (U ∩ V)) : IsSimplyConnected (U ∪ V) := by
  haveI := hUs.simplyConnectedSpace
  haveI := hVs.simplyConnectedSpace
  haveI : LocPathConnectedSpace U := hU.locPathConnectedSpace
  haveI : LocPathConnectedSpace V := hV.locPathConnectedSpace
  haveI : LocPathConnectedSpace (U ∪ V : Set A) := (hU.union hV).locPathConnectedSpace
  show SimplyConnectedSpace (U ∪ V : Set A)
  set Y := (U ∪ V : Set A)
  let iU : U → Y := fun u => ⟨u, Or.inl u.2⟩
  let iV : V → Y := fun u => ⟨u, Or.inr u.2⟩
  have hiU : Continuous iU := continuous_subtype_val.subtype_mk _
  have hiV : Continuous iV := continuous_subtype_val.subtype_mk _
  have hslsc : SemilocallySimplyConnected Y := by
    have key : ∀ (W : Set A) (hW : IsOpen W) (_ : SimplyConnectedSpace W) (hWY : W ⊆ U ∪ V) (y : Y),
        (y : A) ∈ W → ∃ O ∈ 𝓝 y, ∀ γ : Path y y, (∀ t, γ t ∈ O) → γ.Homotopic (Path.refl y) := by
      intro W hW _ hWY y hy
      refine ⟨Subtype.val ⁻¹' W, (hW.preimage continuous_subtype_val).mem_nhds hy, fun γ hγ => ?_⟩
      let γ' : Path (⟨y, hy⟩ : W) ⟨y, hy⟩ :=
        ⟨⟨fun t => ⟨γ t, hγ t⟩, (continuous_subtype_val.comp γ.continuous).subtype_mk _⟩,
          Subtype.ext (by simp), Subtype.ext (by simp)⟩
      have h := (SimplyConnectedSpace.paths_homotopic γ' (Path.refl _)).map
        (⟨fun w => ⟨w, hWY w.2⟩, continuous_subtype_val.subtype_mk _⟩ : C(W, Y))
      exact h
    rintro ⟨y, hy⟩
    rcases hy with hy | hy
    · exact key U hU inferInstance subset_union_left _ hy
    · exact key V hV inferInstance subset_union_right _ hy
  obtain ⟨a, haU, haV⟩ := hUV.nonempty
  let y₀ : Y := ⟨a, Or.inl haU⟩
  have hp := UniversalCover.isCoveringMap_proj (y₀ := y₀) hslsc
  haveI := UniversalCover.simplyConnectedSpace (y₀ := y₀) hslsc
  set p := UniversalCover.proj Y y₀
  let e₀ := UniversalCover.base y₀
  obtain ⟨sU, ⟨hU0, hUp⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨iU, hiU⟩ ⟨a, haU⟩ e₀ rfl
  obtain ⟨sV, ⟨hV0, hVp⟩, -⟩ := hp.existsUnique_continuousMap_lifts ⟨iV, hiV⟩ ⟨a, haV⟩ e₀ rfl
  have hagree : ∀ b (hbU : b ∈ U) (hbV : b ∈ V), sU ⟨b, hbU⟩ = sV ⟨b, hbV⟩ := by
    haveI : PreconnectedSpace (U ∩ V : Set A) := isPreconnected_iff_preconnectedSpace.1 hUV.2
    have h := hp.eq_of_comp_eq (A := (U ∩ V : Set A)) (g₁ := fun b => sU ⟨b, b.2.1⟩)
      (g₂ := fun b => sV ⟨b, b.2.2⟩) (sU.continuous.comp (continuous_subtype_val.subtype_mk _))
      (sV.continuous.comp (continuous_subtype_val.subtype_mk _)) (funext fun b =>
        (congrFun hUp ⟨b, b.2.1⟩).trans (congrFun hVp ⟨b, b.2.2⟩).symm) ⟨a, haU, haV⟩
        (hU0.trans hV0.symm)
    exact fun b h1 h2 => congrFun h ⟨b, h1, h2⟩
  classical
  let s : Y → UniversalCover Y y₀ := fun y =>
    if h : (y : A) ∈ U then sU ⟨y, h⟩ else sV ⟨y, y.2.resolve_left h⟩
  have hsU : ∀ (y : Y) (h : (y : A) ∈ U), s y = sU ⟨y, h⟩ := fun y h => dif_pos h
  have hsV : ∀ (y : Y) (h : (y : A) ∈ V), s y = sV ⟨y, h⟩ := fun y h => by
    by_cases h' : (y : A) ∈ U
    · rw [hsU y h', hagree _ h' h]
    · exact dif_neg h'
  have hsc : Continuous s := by
    rw [continuous_iff_continuousAt]
    rintro ⟨y, hy⟩
    have h1 : ∀ (W : Set A), IsOpen W → y ∈ W → ContinuousOn s (Subtype.val ⁻¹' W) →
        ContinuousAt s ⟨y, hy⟩ := fun W hW hyW h =>
      h.continuousAt ((hW.preimage continuous_subtype_val).mem_nhds hyW)
    rcases hy with hy' | hy'
    · refine h1 U hU hy' (continuousOn_iff_continuous_restrict.2 ?_)
      exact (sU.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z : (Subtype.val ⁻¹' U : Set Y) => z.2)).congr fun z => (hsU z z.2).symm
    · refine h1 V hV hy' (continuousOn_iff_continuous_restrict.2 ?_)
      exact (sV.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk
        fun z : (Subtype.val ⁻¹' V : Set Y) => z.2)).congr fun z => (hsV z z.2).symm
  have hps : ∀ y, p (s y) = y := by
    rintro ⟨y, hy⟩
    by_cases h : y ∈ U
    · rw [hsU ⟨y, hy⟩ h]; exact congrFun hUp ⟨y, h⟩
    · rw [hsV ⟨y, hy⟩ (hy.resolve_left h)]; exact congrFun hVp ⟨y, hy.resolve_left h⟩
  have hsp : s ∘ p = id := hp.eq_of_comp_eq (hsc.comp hp.continuous) continuous_id
    (funext fun e => hps (p e)) e₀ (by show s y₀ = e₀; rw [hsU y₀ haU]; exact hU0)
  let Φ : Y ≃ₜ UniversalCover Y y₀ :=
    { toFun := s, invFun := p, left_inv := hps, right_inv := congrFun hsp
      continuous_toFun := hsc, continuous_invFun := hp.continuous }
  exact Φ.toHomotopyEquiv.simplyConnectedSpace

/-- **A retract of a simply connected space is simply connected.** -/
theorem simplyConnectedSpace_of_retract {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [SimplyConnectedSpace B] {i : A → B} {ρ : B → A} (hi : Continuous i) (hρ : Continuous ρ)
    (h : ∀ a, ρ (i a) = a) : SimplyConnectedSpace A := by
  rw [simply_connected_iff_paths_homotopic']
  have hsurj : Function.Surjective ρ := fun a => ⟨i a, h a⟩
  refine ⟨hsurj.pathConnectedSpace hρ, fun {x y} p₁ p₂ => ?_⟩
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic (p₁.map hi) (p₂.map hi)
  refine ⟨⟨⟨⟨fun q => ρ (F q), by fun_prop⟩, fun t => ?_, fun t => ?_⟩, fun t s hs => ?_⟩⟩
  · simp [h]
  · simp [h]
  · have := F.prop t s hs
    simp only [ContinuousMap.coe_mk]
    change ρ (F (t, s)) = _
    have h2 : F (t, s) = (p₁.map hi) s := this
    rw [h2]; simp [h]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- **A ball without a leaf of codimension at least three is simply connected.** In `F × Z`, with
`dim F ≥ 3`, the ball of centre `(0, z)` without `{0} × Z`. -/
theorem isSimplyConnected_ball_diff_leaf (hF : 2 < Module.rank ℝ F) (z : Z) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball ((0 : F), z) r \ {q : F × Z | q.1 = 0}) := by
  haveI : Nontrivial F := (rank_pos_iff_nontrivial (R := ℝ)).1 (lt_trans (by norm_num) hF)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  let R : F → Set (F × Z) := fun v =>
    {q | ‖q.1‖ < r ∧ q.2 ∈ Metric.ball z r ∧ ∀ t : ℝ, 0 ≤ t → q.1 ≠ t • v}
  have hopen : ∀ v : F, v ≠ 0 → IsOpen (R v) := by
    intro v hv
    have hc : IsClosed ((fun t : ℝ => t • v) '' Ici 0) :=
      (isClosedEmbedding_smul_left hv).isClosedMap _ isClosed_Ici
    have : R v = {q | ‖q.1‖ < r} ∩ (Prod.snd ⁻¹' Metric.ball z r ∩
        Prod.fst ⁻¹' ((fun t : ℝ => t • v) '' Ici 0)ᶜ) := by
      ext q
      simp only [R, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_image, mem_Ici,
        not_exists, not_and]
      exact and_congr_right fun _ => and_congr_right fun _ =>
        forall₂_congr fun t _ => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩
    rw [this]
    exact (isOpen_lt (by fun_prop) continuous_const).inter
      ((Metric.isOpen_ball.preimage continuous_snd).inter (hc.isOpen_compl.preimage continuous_fst))
  have hstar : ∀ v : F, v ≠ 0 → IsSimplyConnected (R v) := by
    intro v hv
    have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
    set ε := r / (2 * ‖v‖)
    have hε : 0 < ε := by positivity
    have hb : (-ε) • v ∈ Metric.ball (0 : F) r := by
      rw [mem_ball_zero_iff, norm_smul, norm_neg, Real.norm_of_nonneg hε.le]
      have : ε * ‖v‖ = r / 2 := by simp only [ε]; field_simp
      linarith
    have hx : ((-ε) • v, z) ∈ R v := by
      refine ⟨by simpa using hb, Metric.mem_ball_self hr, fun t ht h => ?_⟩
      have := smul_left_injective ℝ hv h
      linarith
    have hsc : StarConvex ℝ ((-ε) • v, z) (R v) := by
      rintro ⟨w, z'⟩ ⟨h1, h2, h3⟩ a b ha hb' hab
      refine ⟨?_, ?_, fun t ht h => ?_⟩
      · have := (convex_ball (0 : F) r) hb (by simpa using h1 : w ∈ Metric.ball (0 : F) r) ha hb' hab
        simpa using this
      · exact (convex_ball z r) (Metric.mem_ball_self hr) h2 ha hb' hab
      · change a • (-ε) • v + b • w = t • v at h
        rcases hb'.eq_or_lt with h0 | h0
        · subst h0
          have ha1 : a = 1 := by linarith
          subst ha1
          rw [one_smul, zero_smul, add_zero] at h
          have := smul_left_injective ℝ hv h
          linarith
        · refine h3 ((t + a * ε) / b) (by positivity) ?_
          have : b • w = (t + a * ε) • v := by
            rw [add_smul, ← h, mul_smul, neg_smul, smul_neg]; abel
          rw [div_eq_inv_mul, mul_smul, ← this, smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
    haveI := hsc.contractibleSpace ⟨_, hx⟩
    exact (inferInstance : SimplyConnectedSpace (R v))
  have hinter : IsConnected (R v ∩ R (-v)) := by
    have hq : 1 < Module.rank ℝ (F ⧸ Submodule.span ℝ {v}) := by
      by_contra hle
      push Not at hle
      have h1 := Submodule.rank_quotient_add_rank (Submodule.span ℝ {v})
      have h2 : Module.rank ℝ (Submodule.span ℝ {v}) ≤ 1 := rank_span_le _ |>.trans (by simp)
      have h3 : Module.rank ℝ F ≤ 2 := by
        rw [← h1, ← one_add_one_eq_two]; exact add_le_add hle h2
      exact absurd hF (not_lt.2 h3)
    have hc := (isConnected_compl_of_one_lt_codim hq).prod
      ((Metric.isConnected_ball (x := z) hr))
    have him : (fun q : F × Z => ((r / (1 + ‖q.1‖)) • q.1, q.2)) ''
        (((Submodule.span ℝ {v} : Set F))ᶜ ×ˢ Metric.ball z r) = R v ∩ R (-v) := by
      ext ⟨w, z'⟩
      constructor
      · rintro ⟨⟨w', z''⟩, ⟨h1, h2⟩, h⟩
        obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
        simp only at h1 h2 ⊢
        have hpos : 0 < r / (1 + ‖w'‖) := by positivity
        have hn : ‖(r / (1 + ‖w'‖)) • w'‖ < r := by
          rw [norm_smul, Real.norm_of_nonneg hpos.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [norm_nonneg w']
        have hline : ∀ t : ℝ, (r / (1 + ‖w'‖)) • w' ≠ t • v := fun t ht => h1 (by
          have : w' = ((r / (1 + ‖w'‖))⁻¹ * t) • v := by
            rw [mul_smul, ← ht, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
          rw [this]
          exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
        exact ⟨⟨hn, h2, fun t _ => hline t⟩, hn, h2, fun t _ => by
          rw [smul_neg, ← neg_smul]; exact hline _⟩
      · rintro ⟨⟨h1, h2, h3⟩, -, -, h4⟩
        simp only at h1 h2 h3 h4
        have hs : 0 < r - ‖w‖ := by linarith
        refine ⟨((r - ‖w‖)⁻¹ • w, z'), ⟨fun hw => ?_, h2⟩, Prod.ext ?_ rfl⟩
        · obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 hw
          have hw' : w = ((r - ‖w‖) * t) • v := by
            rw [mul_smul, ht, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
          rcases le_total 0 ((r - ‖w‖) * t) with h0 | h0
          · exact h3 _ h0 hw'
          · exact h4 (-((r - ‖w‖) * t)) (by linarith) (by rw [smul_neg, neg_smul, neg_neg]; exact hw')
        · simp only [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, smul_smul]
          have : r / (1 + (r - ‖w‖)⁻¹ * ‖w‖) * (r - ‖w‖)⁻¹ = 1 := by
            field_simp
            ring
          rw [this, one_smul]
    rw [← him]
    refine hc.image _ (Continuous.continuousOn ?_)
    refine Continuous.prodMk (Continuous.smul (Continuous.div continuous_const (by fun_prop)
      fun q => by positivity) continuous_fst) continuous_snd
  have hun : R v ∪ R (-v) = Metric.ball ((0 : F), z) r \ {q : F × Z | q.1 = 0} := by
    ext ⟨w, z'⟩
    have hball : (w, z') ∈ Metric.ball ((0 : F), z) r ↔ ‖w‖ < r ∧ z' ∈ Metric.ball z r := by
      rw [← ball_prod_same, mem_prod, mem_ball_zero_iff]
    rw [Set.mem_sdiff, hball]
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) <;>
        exact ⟨⟨h1, h2⟩, fun h0 => h3 0 le_rfl (by rw [zero_smul]; exact h0)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_contra hno
      simp only [R, mem_union, mem_setOf_eq, not_or, not_and, not_forall, not_not] at hno
      obtain ⟨t, ht, h4⟩ := hno.1 h1 h2
      obtain ⟨t', ht', h5⟩ := hno.2 h1 h2
      rw [h4, smul_neg, ← neg_smul] at h5
      have h6 := smul_left_injective ℝ hv h5
      have h6' : t = -t' := h6
      have : t = 0 := by linarith
      exact h3 (by show w = 0; rw [h4, this, zero_smul])
  rw [← hun]
  haveI : LocPathConnectedSpace (F × Z) := inferInstance
  exact isSimplyConnected_union (hopen v hv) (hopen _ (neg_ne_zero.2 hv)) (hstar v hv)
    (hstar _ (neg_ne_zero.2 hv)) hinter

/-- **The unit sphere of a normed space of dimension at least three is simply connected.** -/
theorem simplyConnectedSpace_sphere (hF : 2 < Module.rank ℝ F) :
    SimplyConnectedSpace (Metric.sphere (0 : F) 1) := by
  haveI := (isSimplyConnected_ball_diff_leaf hF (0 : ℝ) one_pos).simplyConnectedSpace
  refine simplyConnectedSpace_of_retract
    (B := (Metric.ball ((0 : F), (0 : ℝ)) 1 \ {q : F × ℝ | q.1 = 0} : Set (F × ℝ)))
    (i := fun s => ⟨((2 : ℝ)⁻¹ • (s : F), 0), ?_, ?_⟩)
    (ρ := fun q => ⟨‖(q : F × ℝ).1‖⁻¹ • (q : F × ℝ).1, ?_⟩) (by fun_prop) ?_ ?_
  · have hs : ‖(s : F)‖ = 1 := by simp
    rw [← ball_prod_same, mem_prod, mem_ball_zero_iff]
    refine ⟨?_, Metric.mem_ball_self one_pos⟩
    simp only [norm_smul, hs]; norm_num
  · have hs : ‖(s : F)‖ = 1 := by simp
    intro h0
    have h0' : (2 : ℝ)⁻¹ • (s : F) = 0 := h0
    rw [smul_eq_zero] at h0'
    rcases h0' with h | h
    · norm_num at h
    · rw [h, norm_zero] at hs; exact zero_ne_one hs
  · have : ‖(q : F × ℝ).1‖ ≠ 0 := norm_ne_zero_iff.2 q.2.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]
  · refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop) fun q =>
      norm_ne_zero_iff.2 q.2.2) (by fun_prop)) _
  · intro s
    have hs : ‖(s : F)‖ = 1 := by simp
    refine Subtype.ext ?_
    simp only [norm_smul, hs, smul_smul]
    norm_num

end SimplyConnected

/-! ## 2. A proper local homeomorphism onto a simply connected space -/

section Proper

/-- **A proper local homeomorphism from a connected Hausdorff space to a simply connected one is a
homeomorphism.** -/
theorem isHomeomorph_of_isProperMap {L Y : Type*} [TopologicalSpace L] [TopologicalSpace Y] [T2Space L]
    [PreconnectedSpace L] [Nonempty L] [SimplyConnectedSpace Y] [LocPathConnectedSpace Y] {D : L → Y}
    (hD : IsLocalHomeomorph D) (hp : IsProperMap D) : IsHomeomorph D := by
  have hloc : ∀ e : L, ∃ φ : OpenPartialHomeomorph L Y, e ∈ φ.source ∧ φ = D := fun e => by
    obtain ⟨φ, h1, h2⟩ := hD e
    exact ⟨φ, h1, h2.symm⟩
  have hfin : ∀ y, (D ⁻¹' {y}).Finite := fun y =>
    (hp.isCompact_preimage isCompact_singleton).finite
      (.of_openPartialHomeomorph D subset_rfl fun e _ => hloc e)
  have hcov : IsCoveringMap D := isCoveringMap_iff_isCoveringMapOn_univ.2
    (hp.isClosedMap.isCoveringMapOn_of_openPartialHomeomorph (fun y _ => hfin y) fun e _ => hloc e)
  obtain ⟨l₀⟩ := (inferInstance : Nonempty L)
  obtain ⟨s, ⟨hs0, hs⟩, -⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id Y) (D l₀) l₀ rfl
  have hsD : s ∘ D = id := hcov.eq_of_comp_eq (s.continuous.comp hD.continuous) continuous_id
    (funext fun l => congrFun hs (D l)) l₀ hs0
  exact ⟨hD.continuous, hD.isOpenMap,
    (fun a b h => by
      have := congrArg s h
      rwa [show s (D a) = a from congrFun hsD a, show s (D b) = b from congrFun hsD b] at this),
    fun y => ⟨s y, congrFun hs y⟩⟩

/-- **A local homeomorphism from a compact connected Hausdorff space to a simply connected Hausdorff
space is a homeomorphism.** -/
theorem isHomeomorph_of_compactSpace {L Y : Type*} [TopologicalSpace L] [TopologicalSpace Y] [T2Space L]
    [CompactSpace L] [PreconnectedSpace L] [Nonempty L] [T2Space Y] [SimplyConnectedSpace Y]
    [LocPathConnectedSpace Y] {D : L → Y} (hD : IsLocalHomeomorph D) : IsHomeomorph D :=
  isHomeomorph_of_isProperMap hD hD.continuous.isProperMap

end Proper

/-! ## 3. A map which is a local homeomorphism outside a set sent into a leaf -/

section Removable

/-- **Removable singularities of local homeomorphisms.** Let `D : A → B` be continuous on the open set `O`,
and a local homeomorphism at each point of `O ∖ T`, where `T` is skeletal. Suppose that `D` is injective on
`O ∩ T` and sends it into a skeletal set `P`, and, if `x ∈ T`, that `D x` has arbitrarily small open
neighbourhoods `V` for which `V ∖ P` is simply connected. Then `D` is a homeomorphism from an open
neighbourhood of `x` onto an open set. -/
theorem exists_openPartialHomeomorph_of_leaf {A B : Type*} [TopologicalSpace A] [T2Space A]
    [LocallyCompactSpace A] [LocallyConnectedSpace A] [SecondCountableTopology A] [TopologicalSpace B]
    [T2Space B] [LocPathConnectedSpace B] {T : Set A} (hT : IsSkeletal T) {P : Set B} (hP : IsSkeletal P)
    {D : A → B} {O : Set A} (hO : IsOpen O) (hDc : ContinuousOn D O)
    (hDl : IsLocalHomeomorphOn D (O \ T)) (hTP : ∀ y ∈ O ∩ T, D y ∈ P) (hinj : InjOn D (O ∩ T)) {x : A}
    (hx : x ∈ O) (hV : x ∈ T → ∀ W ∈ 𝓝 (D x), ∃ V ⊆ W, IsOpen V ∧ D x ∈ V ∧ IsSimplyConnected (V \ P)) :
    ∃ e : OpenPartialHomeomorph A B, x ∈ e.source ∧ e.source ⊆ O ∧ EqOn e D e.source := by
  by_cases hxT : x ∉ T
  · obtain ⟨e, hxe, he⟩ := hDl x ⟨hx, hxT⟩
    exact ⟨e.restrOpen O hO, ⟨hxe, hx⟩, fun _ h => h.2, fun _ _ => by rw [he]; rfl⟩
  push Not at hxT
  -- a compact neighbourhood of `x` whose boundary does not meet the fibre of `D x`
  set Fb : Set A := {y | y ∈ O \ T ∧ D y = D x}
  have hFb : Fb.Countable := by
    have hd : IsDiscrete Fb := .of_openPartialHomeomorph D (x := D x) (fun y hy => hy.2) fun e he => by
      obtain ⟨φ, h1, h2⟩ := hDl e he.1
      exact ⟨φ, h1, h2.symm⟩
    haveI := hd.1
    haveI : Countable Fb := countable_of_Lindelof_of_discrete
    exact Fb.to_countable
  obtain ⟨K, hKn, hKO, hKc⟩ := local_compact_nhds (hO.mem_nhds hx)
  obtain ⟨f, hf0, hf1, -⟩ := exists_continuous_zero_one_of_isCompact (isCompact_singleton (x := x))
    (isOpen_interior (s := K)).isClosed_compl
    (disjoint_singleton_left.2 fun h => h (mem_interior_iff_mem_nhds.2 hKn))
  have hfx : f x = 0 := hf0 rfl
  obtain ⟨r, ⟨hr0, hr1⟩, hrF⟩ := ((hFb.image f).dense_compl ℝ).inter_open_nonempty (Ioo 0 1) isOpen_Ioo
    ⟨2⁻¹, by norm_num, by norm_num⟩
  have hfK : ∀ y, f y ≤ r → y ∈ K := fun y hy => by
    by_contra h
    have := hf1 (show y ∈ (interior K)ᶜ from fun h' => h (interior_subset h'))
    simp only [Pi.one_apply] at this
    linarith
  set C : Set A := {y | f y = r}
  have hCc : IsCompact (D '' C) := by
    have h1 : IsCompact C := hKc.of_isClosed_subset (isClosed_eq f.continuous continuous_const)
      fun y hy => hfK y (le_of_eq hy)
    exact h1.image_of_continuousOn (hDc.mono fun y hy => hKO (hfK y (le_of_eq hy)))
  have hpC : D x ∉ D '' C := by
    rintro ⟨y, hy, hyx⟩
    have hyO := hKO (hfK y (le_of_eq hy))
    by_cases hyT : y ∈ T
    · have := hinj ⟨hyO, hyT⟩ ⟨hx, hxT⟩ hyx
      subst this
      have hy' : f y = r := hy
      linarith
    · exact hrF ⟨y, ⟨⟨hyO, hyT⟩, hyx⟩, hy⟩
  obtain ⟨V, hVC, hVo, hxV, hVs⟩ := hV hxT _ (hCc.isClosed.isOpen_compl.mem_nhds hpC)
  set U : Set A := {y | f y < r} ∩ (O ∩ D ⁻¹' V)
  have hUo : IsOpen U := (isOpen_lt f.continuous continuous_const).inter
    (hDc.isOpen_inter_preimage hO hVo)
  have hxU : x ∈ U := ⟨by rw [mem_setOf_eq, hfx]; exact hr0, hx, hxV⟩
  set U₁ := connectedComponentIn U x
  have hU₁o : IsOpen U₁ := hUo.connectedComponentIn
  have hU₁U : U₁ ⊆ U := connectedComponentIn_subset _ _
  have hxU₁ : x ∈ U₁ := mem_connectedComponentIn hxU
  have hU₁c : IsPreconnected U₁ := isPreconnected_connectedComponentIn
  have hcl : closure U₁ ∩ U ⊆ U₁ := by
    have h1 : IsPreconnected (closure U₁ ∩ U) :=
      hU₁c.subset_closure (subset_inter subset_closure hU₁U) inter_subset_left
    exact h1.subset_connectedComponentIn ⟨subset_closure hxU₁, hxU⟩ inter_subset_right
  have hDU₁ : ContinuousOn D U₁ := hDc.mono fun y hy => (hU₁U hy).2.1
  -- `D : U₁ → V` is proper
  let δ : U₁ → V := fun y => ⟨D y, (hU₁U y.2).2.2⟩
  have hδc : Continuous δ := hDU₁.restrict.subtype_mk _
  have hδp : IsProperMap δ := by
    refine isProperMap_iff_ultrafilter.2 ⟨hδc, fun 𝒰 b hb => ?_⟩
    have hmem : ∀ᶠ a in (𝒰.map Subtype.val : Ultrafilter A), a ∈ U₁ :=
      Filter.mem_map.2 (univ_mem' fun y => y.2)
    obtain ⟨a, haK, ha⟩ := hKc.ultrafilter_le_nhds (𝒰.map Subtype.val)
      (le_principal_iff.2 (mem_of_superset hmem fun y hy => hfK y (le_of_lt (hU₁U hy).1)))
    have hav : Tendsto (Subtype.val : U₁ → A) 𝒰 (𝓝 a) := ha
    have haO : a ∈ O := hKO haK
    have hDa : D a = b := by
      have h1 : Tendsto (fun y : U₁ => D y) 𝒰 (𝓝 (D a)) :=
        (hDc.continuousAt (hO.mem_nhds haO)).tendsto.comp hav
      exact tendsto_nhds_unique h1 (continuous_subtype_val.continuousAt.tendsto.comp hb)
    have hfa : f a ≤ r := le_of_tendsto (f.continuous.continuousAt.tendsto.comp hav)
      (Eventually.of_forall fun y => le_of_lt (hU₁U y.2).1)
    have hfa' : f a < r := lt_of_le_of_ne hfa fun h => hVC b.2 ⟨a, h, hDa⟩
    have haU : a ∈ U := ⟨hfa', haO, by rw [mem_preimage, hDa]; exact b.2⟩
    have haU₁ : a ∈ U₁ := hcl ⟨mem_closure_of_tendsto hav (univ_mem' fun y => y.2), haU⟩
    refine ⟨⟨a, haU₁⟩, Subtype.ext hDa, ?_⟩
    rw [nhds_subtype_eq_comap]
    exact tendsto_iff_comap.1 hav
  -- the part of `U₁` which `D` sends outside `P` is connected, and dense in `U₁`
  have hA' : IsOpen (U₁ ∩ Tᶜ) := hU₁o.inter hT.isOpen
  have hA'c : IsConnected (U₁ ∩ Tᶜ) := IsPortly.isConnected_inter hT hU₁o ⟨⟨x, hxU₁⟩, hU₁c⟩
  haveI : LocallyConnectedSpace (U₁ ∩ Tᶜ : Set A) := hA'.locallyConnectedSpace
  haveI : ConnectedSpace (U₁ ∩ Tᶜ : Set A) := isConnected_iff_connectedSpace.1 hA'c
  have hd' : IsLocalHomeomorph (fun y : (U₁ ∩ Tᶜ : Set A) => D y) := by
    rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
    exact hDl.comp hA'.isOpenEmbedding_subtypeVal.isLocalHomeomorph.isLocalHomeomorphOn
      fun y _ => ⟨(hU₁U y.2.1).2.1, y.2.2⟩
  have hport := IsPortly.preimage_of_isLocalHomeomorph hd' (show IsPortly Pᶜ from hP)
  set L : Set A := {y | y ∈ U₁ ∧ D y ∉ P}
  have hLimg : Subtype.val '' ((fun y : (U₁ ∩ Tᶜ : Set A) => D y) ⁻¹' Pᶜ) = L := by
    ext y
    constructor
    · rintro ⟨y, hy, rfl⟩; exact ⟨y.2.1, hy⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨y, h1, fun h => h2 (hTP y ⟨(hU₁U h1).2.1, h⟩)⟩, h2, rfl⟩
  have hLc : IsConnected L := by
    rw [← hLimg]; exact hport.isConnected.image _ continuous_subtype_val.continuousOn
  have hLd : ∀ N : Set A, IsOpen N → N ⊆ U₁ → N.Nonempty → (N ∩ L).Nonempty := by
    intro N hN hNU hne
    obtain ⟨y, hyN, hyT⟩ := hT.dense.inter_open_nonempty N hN hne
    obtain ⟨z, hz, hz'⟩ := hport.dense.inter_open_nonempty (Subtype.val ⁻¹' N)
      (hN.preimage continuous_subtype_val) ⟨⟨y, hNU hyN, hyT⟩, hyN⟩
    exact ⟨z, hz, z.2.1, hz'⟩
  -- there, `D` is a proper local homeomorphism onto the simply connected `V ∖ P`
  set P' : Set V := {v | (v : B) ∉ P}
  have hδ' : IsProperMap (P'.restrictPreimage δ) := hδp.restrictPreimage P'
  have hkey : InjOn D L ∧ ∀ v ∈ V, v ∉ P → ∃ y ∈ U₁, D y = v := by
    let hh : P' ≃ₜ (V \ P : Set B) :=
      { toFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        invFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    haveI := hVs.simplyConnectedSpace
    haveI : SimplyConnectedSpace P' := hh.toHomotopyEquiv.simplyConnectedSpace
    haveI : LocPathConnectedSpace (V \ P : Set B) := (hVo.sdiff hP.isClosed).locPathConnectedSpace
    haveI : LocPathConnectedSpace P' := hh.isOpenEmbedding.locPathConnectedSpace
    let hl : L ≃ₜ (δ ⁻¹' P') :=
      { toFun := fun v => ⟨⟨v.1, v.2.1⟩, v.2.2⟩
        invFun := fun v => ⟨v.1.1, v.1.2, v.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    haveI : ConnectedSpace L := isConnected_iff_connectedSpace.1 hLc
    haveI : ConnectedSpace (δ ⁻¹' P') := hl.surjective.connectedSpace hl.continuous
    have hloc : IsLocalHomeomorph (P'.restrictPreimage δ) := by
      have h1 : IsLocalHomeomorph (fun v : P' => (v.1.1 : B)) :=
        (hVo.isOpenEmbedding_subtypeVal.comp ((hP.isClosed.isOpen_compl.preimage
          continuous_subtype_val).isOpenEmbedding_subtypeVal)).isLocalHomeomorph
      refine IsLocalHomeomorph.of_comp (g := fun v : P' => (v.1.1 : B)) ?_ h1 hδ'.continuous
      have h2 : IsOpen (δ ⁻¹' P') := (hP.isClosed.isOpen_compl.preimage
        continuous_subtype_val).preimage hδc
      rw [isLocalHomeomorph_iff_isLocalHomeomorphOn_univ]
      exact hDl.comp (hU₁o.isOpenEmbedding_subtypeVal.comp
        h2.isOpenEmbedding_subtypeVal).isLocalHomeomorph.isLocalHomeomorphOn
        fun y _ => ⟨(hU₁U y.1.2).2.1, fun h => y.2 (hTP _ ⟨(hU₁U y.1.2).2.1, h⟩)⟩
    have hb := (isHomeomorph_of_isProperMap hloc hδ').bijective
    refine ⟨fun y hy z hz hyz => ?_, fun v hv hvP => ?_⟩
    swap
    · obtain ⟨y, hy⟩ := hb.2 ⟨⟨v, hv⟩, hvP⟩
      exact ⟨y.1.1, y.1.2, congrArg (fun v => (v.1.1 : B)) hy⟩
    have := @hb.1 ⟨⟨y, hy.1⟩, hy.2⟩ ⟨⟨z, hz.1⟩, hz.2⟩ (Subtype.ext (Subtype.ext hyz))
    exact congrArg (fun v => (v.1 : A)) this
  obtain ⟨hLinj, hLsurj⟩ := hkey
  -- hence `D` is injective on `U₁`
  have hinjU : ∀ y ∈ U₁, ∀ z ∈ U₁, y ∉ T → D y = D z → y = z := by
    intro y hy z hz hyT hyz
    by_contra hne
    obtain ⟨N, N', hN, hN', hyN, hzN', hdis⟩ := t2_separation hne
    have hm : D '' (N ∩ U₁) ∈ 𝓝 (D z) := by
      obtain ⟨φ, h1, h2⟩ := hDl y ⟨(hU₁U hy).2.1, hyT⟩
      rw [← hyz, h2, ← φ.map_nhds_eq h1]
      exact image_mem_map ((hN.inter hU₁o).mem_nhds ⟨hyN, hy⟩)
    have hn : N' ∩ U₁ ∩ D ⁻¹' (D '' (N ∩ U₁)) ∈ 𝓝 z :=
      inter_mem ((hN'.inter hU₁o).mem_nhds ⟨hzN', hz⟩) ((hDU₁.continuousAt (hU₁o.mem_nhds hz)) hm)
    obtain ⟨O', hO's, hO'o, hzO'⟩ := mem_nhds_iff.1 hn
    obtain ⟨w, hw, hwL⟩ := hLd O' hO'o (fun w hw => (hO's hw).1.2) ⟨z, hzO'⟩
    obtain ⟨w', ⟨hw'N, hw'U⟩, hww'⟩ := (hO's hw).2
    have hw'L : w' ∈ L := ⟨hw'U, by rw [hww']; exact hwL.2⟩
    have := hLinj hw'L hwL hww'
    subst this
    exact disjoint_left.1 hdis hw'N (hO's hw).1.1
  have hδinj : Function.Injective δ := by
    intro y z hyz
    have hyz' : D y = D z := congrArg Subtype.val hyz
    refine Subtype.ext ?_
    by_cases hyT : (y : A) ∈ T
    · by_cases hzT : (z : A) ∈ T
      · exact hinj ⟨(hU₁U y.2).2.1, hyT⟩ ⟨(hU₁U z.2).2.1, hzT⟩ hyz'
      · exact (hinjU z z.2 y y.2 hzT hyz'.symm).symm
    · exact hinjU y y.2 z z.2 hyT hyz'
  have hδsurj : Function.Surjective δ := by
    intro v
    by_contra hv
    have hW : IsOpen (Subtype.val '' (range δ)ᶜ : Set B) :=
      hVo.isOpenMap_subtype_val _ hδp.isClosedMap.isClosed_range.isOpen_compl
    obtain ⟨_, ⟨w, hw, rfl⟩, hwP⟩ := hP.dense.inter_open_nonempty _ hW ⟨_, v, hv, rfl⟩
    obtain ⟨y, hy, hyw⟩ := hLsurj w w.2 hwP
    exact hw ⟨⟨y, hy⟩, Subtype.ext hyw⟩
  have hδh : IsHomeomorph δ :=
    isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hδc, hδp.isClosedMap, hδinj, hδsurj⟩
  haveI : Nonempty A := ⟨x⟩
  have hDinj : InjOn D U₁ := fun y hy z hz h =>
    congrArg Subtype.val (@hδinj ⟨y, hy⟩ ⟨z, hz⟩ (Subtype.ext h))
  exact ⟨OpenPartialHomeomorph.ofContinuousOpenRestrict (hDinj.toPartialEquiv D U₁) hDU₁
    (hVo.isOpenMap_subtype_val.comp hδh.isOpenMap) hU₁o, hxU₁, fun y hy => (hU₁U hy).2.1,
    fun _ _ => rfl⟩

end Removable

/-! ## 4. A singular set sent into a leaf of codimension at least three -/

section Leaf

variable {G X M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [TopologicalSpace M]

/-- **A homeomorphism compatible with a maximal atlas at the regular points of its domain belongs to it.** -/
theorem IsMaximalAEAtlas.mem_of_forall_support {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) {ψ : OpenPartialHomeomorph M X}
    (h : ∀ y ∈ ψ.source ∩ support 𝓜, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, ψ y' = g • e y') :
    ψ ∈ 𝓜 := by
  refine h𝓜.mem_of_compatible fun c hc y hy => ?_
  have hN : ψ.source ∩ c.source ∈ 𝓝 y := (ψ.open_source.inter c.open_source).mem_nhds hy
  set W := connectedComponentIn (ψ.source ∩ c.source) y
  have hWs : W ⊆ ψ.source ∩ c.source := connectedComponentIn_subset _ _
  have hWo : IsOpen W := isOpen_connectedComponentIn_of_subset_source ψ
    (ψ.open_source.inter c.open_source) inter_subset_left y
  have hyW : y ∈ W := mem_connectedComponentIn hy
  have hport := h𝓜.1.2
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := ψ) (F := c)
    ψ.open_source (fun z hz => ⟨ψ, hz, rfl⟩)
    (hport.locallyConnectedIn W hWo isPreconnected_connectedComponentIn)
    (fun z hz => (hWs hz.1).1) fun z hz => by
      obtain ⟨e, he, hze, g, hg⟩ := h z ⟨(hWs hz.1).1, hz.2⟩
      obtain ⟨g', hg'⟩ := h𝓜.1.1.eventually_smul_eq he hc hze (hWs hz.1).2
      refine ⟨g' * g⁻¹, ?_⟩
      filter_upwards [hg, hg'] with w h1 h2
      rw [h2, h1, mul_smul, inv_smul_smul]
  have hcl : W ⊆ closure (W ∩ support 𝓜) := fun z hz => hWo.inter_closure ⟨hz, hport.dense z⟩
  have heq : EqOn c (fun z => g • ψ z) W :=
    (show EqOn c (fun z => g • ψ z) (W ∩ support 𝓜) from hg).of_subset_closure
      (c.continuousOn.mono fun z hz => (hWs hz).2)
      ((ψ.continuousOn.mono fun z hz => (hWs hz).1).const_smul g) inter_subset_left hcl
  exact ⟨g, mem_of_superset (hWo.mem_nhds hyW) heq⟩

variable [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

/-- **A singular set which a developing map sends into a leaf of codimension at least three is empty.**
Let `M` be a singular `(G, X)`-manifold, with maximal atlas `𝓜`, and `D` a map from a neighbourhood `O` of
`x` to `X`, continuous, which is a developing map outside the singular points: near each regular point, an
element of `G` followed by a chart. Let `κ` be coordinates of `X` near `D x`, with values in `F × Z`, where
`dim F ≥ 3`. If `D` is injective on the singular points of `O`, and sends them into the leaf `{0} × Z`, then
`x` is regular, and `D` is a chart near `x`. -/
theorem exists_mem_atlas_of_leaf {𝓜 : Set (OpenPartialHomeomorph M X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hF : 2 < Module.rank ℝ F) {x : M} {O : Set M} (hO : O ∈ 𝓝 x) {D : M → X} (hDc : ContinuousOn D O)
    (hdev : ∀ y ∈ O ∩ support 𝓜, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y')
    (κ : OpenPartialHomeomorph X (F × Z)) (hκ : D x ∈ κ.source)
    (hleaf : ∀ y ∈ O, y ∉ support 𝓜 → D y ∈ κ.source → (κ (D y)).1 = 0)
    (hinj : InjOn D (O ∩ (support 𝓜)ᶜ)) :
    ∃ ψ ∈ 𝓜, x ∈ ψ.source ∧ EqOn ψ D ψ.source := by
  set T := (support 𝓜)ᶜ
  have hT : IsSkeletal T := isSkeletal_compl_iff.2 h𝓜.1.2
  have hP : IsSkeletal {q : F × Z | q.1 = 0} := by
    refine isSkeletal_of_locallyFlat (F := Z) (G := F) (lt_trans (by norm_num) hF)
      (isClosed_eq continuous_fst continuous_const) fun q _ =>
        ⟨(Homeomorph.prodComm F Z).toOpenPartialHomeomorph, trivial, fun y _ => Iff.rfl⟩
  set O' := interior O ∩ D ⁻¹' κ.source
  have hO' : IsOpen O' :=
    (hDc.mono interior_subset).isOpen_inter_preimage isOpen_interior κ.open_source
  have hO'O : O' ⊆ O := inter_subset_left.trans interior_subset
  have hxO' : x ∈ O' := ⟨mem_interior_iff_mem_nhds.2 hO, hκ⟩
  have hloc : IsLocalHomeomorphOn (κ ∘ D) (O' \ T) := by
    refine IsLocalHomeomorphOn.mk _ _ fun y hy => ?_
    obtain ⟨e, he, hye, g, hg⟩ := hdev y ⟨hO'O hy.1, not_not.1 hy.2⟩
    obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 hg
    refine ⟨((e.restrOpen N hNo).transHomeomorph (Homeomorph.smul g)).trans κ, ?_, ?_⟩
    · rw [OpenPartialHomeomorph.trans_source]
      refine ⟨⟨hye, hyN⟩, ?_⟩
      show g • e y ∈ κ.source
      rw [← hN y hyN]; exact hy.1.2
    · intro z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      show κ (D z) = κ (g • e z)
      rw [hN z hz.1.2]
  obtain ⟨e₀, hxe, he₀O, he₀⟩ := exists_openPartialHomeomorph_of_leaf hT hP hO'
    (κ.continuousOn.comp (hDc.mono hO'O) fun y hy => hy.2) hloc
    (fun y hy => hleaf y (hO'O hy.1) hy.2 hy.1.2)
    (fun y hy z hz hyz => hinj ⟨hO'O hy.1, hy.2⟩ ⟨hO'O hz.1, hz.2⟩ (κ.injOn hy.1.2 hz.1.2 hyz)) hxO'
    fun hxT W hW => by
      obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
      have h0 : (κ ∘ D) x = (0, (κ (D x)).2) := Prod.ext (hleaf x (hO'O hxO') hxT hκ) rfl
      refine ⟨_, hrW, Metric.isOpen_ball, Metric.mem_ball_self hr, ?_⟩
      rw [h0]
      exact isSimplyConnected_ball_diff_leaf hF _ hr
  set ψ := e₀.trans κ.symm
  have hψs : ∀ y ∈ ψ.source, y ∈ e₀.source ∧ ψ y = D y := fun y hy => by
    rw [OpenPartialHomeomorph.trans_source] at hy
    refine ⟨hy.1, ?_⟩
    show κ.symm (e₀ y) = D y
    rw [he₀ hy.1]
    exact κ.left_inv (he₀O hy.1).2
  refine ⟨ψ, h𝓜.mem_of_forall_support fun y hy => ?_, ?_, fun y hy => (hψs y hy).2⟩
  · obtain ⟨e, he, hye, g, hg⟩ := hdev y ⟨hO'O (he₀O (hψs y hy.1).1), hy.2⟩
    refine ⟨e, he, hye, g, ?_⟩
    filter_upwards [hg, ψ.open_source.mem_nhds hy.1] with z h1 h2
    rw [(hψs z h2).2, h1]
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨hxe, ?_⟩
    show e₀ x ∈ κ.target
    rw [he₀ hxe]; exact κ.map_source hκ

/-- The same: **`x` is regular.** -/
theorem mem_support_of_leaf {𝓜 : Set (OpenPartialHomeomorph M X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hF : 2 < Module.rank ℝ F) {x : M} {O : Set M} (hO : O ∈ 𝓝 x) {D : M → X} (hDc : ContinuousOn D O)
    (hdev : ∀ y ∈ O ∩ support 𝓜, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y')
    (κ : OpenPartialHomeomorph X (F × Z)) (hκ : D x ∈ κ.source)
    (hleaf : ∀ y ∈ O, y ∉ support 𝓜 → D y ∈ κ.source → (κ (D y)).1 = 0)
    (hinj : InjOn D (O ∩ (support 𝓜)ᶜ)) : x ∈ support 𝓜 := by
  obtain ⟨ψ, h, hx, -⟩ := exists_mem_atlas_of_leaf h𝓜 hF hO hDc hdev κ hκ hleaf hinj
  exact mem_support.2 ⟨ψ, h, hx⟩

omit [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M] [SecondCountableTopology M] in
/-- **A map which is a developing map outside a thin set is one at every regular point**, when it is
continuous. Here `T` is thin: each point of `O` has arbitrarily small open neighbourhoods `W` in which `W ∖ T` is
dense and connected. -/
theorem exists_eventually_eq_smul_of_thin {𝓜 : Set (OpenPartialHomeomorph M X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    {O T : Set M} (hO : IsOpen O) (hT : ∀ y ∈ O, ∀ N ∈ 𝓝 y, ∃ W ⊆ N, IsOpen W ∧ y ∈ W ∧
      IsPreconnected (W \ T) ∧ W ⊆ closure (W \ T)) {D : M → X} (hDc : ContinuousOn D O)
    (hdev : ∀ y ∈ O \ T, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y') :
    ∀ y ∈ O ∩ support 𝓜, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y' := by
  rintro y ⟨hyO, hys⟩
  obtain ⟨e, he, hye⟩ := mem_support.1 hys
  obtain ⟨W, hWN, hWo, hyW, hWc, hWd⟩ := hT y hyO _ ((hO.inter e.open_source).mem_nhds ⟨hyO, hye⟩)
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := e) (F := D)
    e.open_source (fun z hz => ⟨e, hz, rfl⟩) hWc (fun z hz => (hWN hz.1).2) fun z hz => by
      obtain ⟨c, hc, hzc, g, hg⟩ := hdev z ⟨(hWN hz.1).1, hz.2⟩
      obtain ⟨g', hg'⟩ := h𝓜.1.1.eventually_smul_eq he hc (hWN hz.1).2 hzc
      refine ⟨g * g', ?_⟩
      filter_upwards [hg, hg'] with w h1 h2
      rw [h1, h2, mul_smul]
  have heq : EqOn D (fun z => g • e z) W :=
    (show EqOn D (fun z => g • e z) (W \ T) from hg).of_subset_closure
      (hDc.mono fun z hz => (hWN hz).1)
      ((e.continuousOn.mono fun z hz => (hWN hz).2).const_smul g) sdiff_subset hWd
  exact ⟨e, he, hye, g, mem_of_superset (hWo.mem_nhds hyW) heq⟩

omit [T2Space M] [LocallyCompactSpace M] [LocallyConnectedSpace M] [SecondCountableTopology M] in
/-- In coordinates with values in `E × Z`, `dim E ≥ 2`, the leaf `{0} × Z` is thin. -/
theorem thin_of_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) (h : OpenPartialHomeomorph M (E × Z)) {y : M} (hy : y ∈ h.source)
    {N : Set M} (hN : N ∈ 𝓝 y) : ∃ W ⊆ N, IsOpen W ∧ y ∈ W ∧
      IsPreconnected (W \ {y | (h y).1 = 0}) ∧ W ⊆ closure (W \ {y | (h y).1 = 0}) := by
  have hP : IsSkeletal {q : E × Z | q.1 = 0} :=
    isSkeletal_of_locallyFlat (F := Z) (G := E) hE
      (isClosed_eq continuous_fst continuous_const) fun q _ =>
        ⟨(Homeomorph.prodComm E Z).toOpenPartialHomeomorph, trivial, fun y _ => Iff.rfl⟩
  have hN' : h.target ∩ h.symm ⁻¹' N ∈ 𝓝 (h y) := inter_mem (h.open_target.mem_nhds (h.map_source hy))
    ((h.continuousAt_symm (h.map_source hy)) (by rwa [h.left_inv hy]))
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 hN'
  set B := Metric.ball (h y) r
  have hBt : B ⊆ h.target := fun q hq => (hrN hq).1
  have hbc : IsPreconnected (B ∩ {q : E × Z | q.1 = 0}ᶜ) :=
    hP.locallyConnectedIn B Metric.isOpen_ball (convex_ball _ _).isPreconnected
  have him : h.symm '' (B ∩ {q : E × Z | q.1 = 0}ᶜ) = h.symm '' B \ {y | (h y).1 = 0} := by
    ext z
    constructor
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, ?_⟩
      show ¬ (h (h.symm q)).1 = 0
      rw [h.right_inv (hBt hq)]; exact hq0
    · rintro ⟨⟨q, hq, rfl⟩, hz⟩
      refine ⟨q, ⟨hq, ?_⟩, rfl⟩
      have hz' : ¬ (h (h.symm q)).1 = 0 := hz
      rwa [h.right_inv (hBt hq)] at hz'
  refine ⟨h.symm '' B, ?_, h.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt,
    ⟨h y, Metric.mem_ball_self hr, h.left_inv hy⟩, ?_, ?_⟩
  · rintro _ ⟨q, hq, rfl⟩; exact (hrN hq).2
  · rw [← him]; exact hbc.image _ (h.continuousOn_symm.mono (inter_subset_left.trans hBt))
  · rw [← him]
    rintro _ ⟨q, hq, rfl⟩
    have hq' : q ∈ closure (B ∩ {q : E × Z | q.1 = 0}ᶜ) :=
      Metric.isOpen_ball.inter_closure ⟨hq, hP.dense q⟩
    exact ((h.continuousAt_symm (hBt hq)).continuousWithinAt).mem_closure_image hq'

/-- **The cone along a leaf.** Let `h` be a homeomorphism from a neighbourhood of `x` in `M` onto an open set
of `E × Z`, with `h x = (0, z₀)` and `dim E ≥ 2`, and `κ` coordinates of `X` with values in `F × Z`,
`dim F ≥ 3`, one of which has the value `(0, z₀)`. Suppose that outside `{0} × Z` the map
`(w, z) ↦ (Φ w, z)`, read through `h` and `κ`, is a developing map, where `Φ : E → F` is continuous and
`Φ 0 = 0`. Then `x` is regular. The geometry is a cone when `Φ (t w) = t Φ w` for `t > 0`. -/
theorem mem_support_of_cone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hE : 1 < Module.rank ℝ E) {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) (hF : 2 < Module.rank ℝ F) {x : M} (h : OpenPartialHomeomorph M (E × Z))
    (hx : x ∈ h.source) (hx0 : (h x).1 = 0) (κ : OpenPartialHomeomorph X (F × Z))
    (hκ : ((0 : F), (h x).2) ∈ κ.target) {Φ : E → F} (hΦ : Continuous Φ) (hΦ0 : Φ 0 = 0)
    (hcone : ∀ᶠ y in 𝓝 x, (h y).1 ≠ 0 → ∃ e ∈ 𝓜, y ∈ e.source ∧
      ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (Φ (h y').1, (h y').2) = g • e y') : x ∈ support 𝓜 := by
  have hc : ContinuousOn (fun y => (Φ (h y).1, (h y).2)) h.source :=
    (by fun_prop : Continuous fun q : E × Z => (Φ q.1, q.2)).comp_continuousOn h.continuousOn
  set Q := h.source ∩ (fun y => (Φ (h y).1, (h y).2)) ⁻¹' κ.target
  have hQ : IsOpen Q := hc.isOpen_inter_preimage h.open_source κ.open_target
  have hxQ : x ∈ Q := ⟨hx, by rw [mem_preimage, hx0, hΦ0]; exact hκ⟩
  set D : M → X := fun y => κ.symm (Φ (h y).1, (h y).2)
  have hκD : ∀ y ∈ Q, κ (D y) = (Φ (h y).1, (h y).2) := fun y hy => κ.right_inv hy.2
  obtain ⟨S, hS, hSo, hxS⟩ := eventually_nhds_iff.1 hcone
  have hOo : IsOpen (Q ∩ S) := hQ.inter hSo
  have h0 : ∀ y ∈ Q ∩ S, y ∉ support 𝓜 → (h y).1 = 0 := fun y hy hys => by
    by_contra hne
    obtain ⟨e, he, hye, -⟩ := hS y hy.2 hne
    exact hys (mem_support.2 ⟨e, he, hye⟩)
  have hDc : ContinuousOn D (Q ∩ S) :=
    (κ.continuousOn_symm.comp (hc.mono inter_subset_left) fun y hy => hy.2).mono inter_subset_left
  refine mem_support_of_leaf h𝓜 hF (hOo.mem_nhds ⟨hxQ, hxS⟩) hDc
    (exists_eventually_eq_smul_of_thin h𝓜 hOo (T := {y | (h y).1 = 0})
      (fun y hy N hN => thin_of_coordinates hE h hy.1.1 hN) hDc
      fun y hy => hS y hy.1.2 hy.2) κ ?_ ?_ ?_
  · exact κ.map_target hxQ.2
  · intro y hy hys _
    rw [hκD y hy.1, h0 y hy hys, hΦ0]
  · intro y hy z hz hyz
    have h1 := hκD y hy.1.1
    rw [hyz, hκD z hz.1.1, h0 y hy.1 hy.2, h0 z hz.1 hz.2] at h1
    refine h.injOn hy.1.1.1 hz.1.1.1 (Prod.ext ?_ (Prod.ext_iff.1 h1).2.symm)
    rw [h0 y hy.1 hy.2, h0 z hz.1 hz.2]

open Classical in
/-- **The cone over a map `δ` of the sphere of the directions**: `r σ ↦ r δ(σ)`. -/
def directionCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (δ : Metric.sphere (0 : E) 1 → F) (w : E) :
    F :=
  if h : w = 0 then 0 else ‖w‖ • δ ⟨‖w‖⁻¹ • w, by
    have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 h
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]⟩

omit [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem directionCone_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : Metric.sphere (0 : E) 1 → F) {r : ℝ} (hr : 0 < r) (σ : Metric.sphere (0 : E) 1) :
    directionCone δ (r • (σ : E)) = r • δ σ := by
  have hs : ‖(σ : E)‖ = 1 := by simp
  have h0 : (σ : E) ≠ 0 := fun h => by rw [h, norm_zero] at hs; exact zero_ne_one hs
  have hn : ‖r • (σ : E)‖ = r := by rw [norm_smul, hs, mul_one, Real.norm_of_nonneg hr.le]
  rw [directionCone, dif_neg (smul_ne_zero hr.ne' h0)]
  exact congrArg₂ (· • ·) hn (congrArg δ (Subtype.ext (by
    show ‖r • (σ : E)‖⁻¹ • r • (σ : E) = σ
    rw [hn, smul_smul, inv_mul_cancel₀ hr.ne', one_smul])))

omit [NormedSpace ℝ Z] [NormedAddCommGroup Z] in
theorem directionCone_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (δ : Metric.sphere (0 : E) 1 → F) : directionCone δ 0 = 0 := by
  rw [directionCone, dif_pos rfl]

theorem continuous_directionCone {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {δ : Metric.sphere (0 : E) 1 → F} (hδ : Continuous δ) : Continuous (directionCone δ) := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨C, hC⟩ := (isCompact_range hδ).isBounded.exists_norm_le
  rw [continuous_iff_continuousAt]
  intro w
  by_cases hw : w = 0
  · subst hw
    have h1 : Tendsto (fun w : E => ‖w‖ * |C|) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun w : E => ‖w‖ * |C| := by fun_prop
      have := h2.tendsto (0 : E)
      rwa [norm_zero, zero_mul] at this
    rw [ContinuousAt, directionCone_zero]
    refine squeeze_zero_norm (fun w => ?_) h1
    by_cases h : w = 0
    · rw [directionCone, dif_pos h, norm_zero]; positivity
    · rw [directionCone, dif_neg h, norm_smul, norm_norm]
      exact mul_le_mul_of_nonneg_left ((hC _ ⟨_, rfl⟩).trans (le_abs_self C)) (norm_nonneg _)
  · have h1 : ContinuousOn (directionCone δ) {0}ᶜ := by
      rw [continuousOn_iff_continuous_restrict]
      have h2 : Continuous fun v : ({0}ᶜ : Set E) => ‖(v : E)‖ • δ ⟨‖(v : E)‖⁻¹ • (v : E), by
          have : ‖(v : E)‖ ≠ 0 := norm_ne_zero_iff.2 v.2
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]⟩ :=
        Continuous.smul (by fun_prop) (hδ.comp (Continuous.subtype_mk (Continuous.smul
          (Continuous.inv₀ (by fun_prop) fun v => norm_ne_zero_iff.2 v.2) (by fun_prop)) _))
      refine h2.congr fun v => ?_
      have hv : (v : E) ≠ 0 := v.2
      rw [restrict_apply, directionCone, dif_neg hv]
    exact h1.continuousAt (isOpen_compl_singleton.mem_nhds hw)

/-- **The cone along a leaf, written with the sphere of the directions.** As `GX.mem_support_of_cone`, where the
developing map is `(r σ, z) ↦ (r δ(σ), z)` for `r > 0`, `σ` in the unit sphere of `E`, and a continuous map
`δ` from this sphere to `F`. -/
theorem mem_support_of_cone_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 < Module.rank ℝ E) {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) (hF : 2 < Module.rank ℝ F) {x : M} (h : OpenPartialHomeomorph M (E × Z))
    (hx : x ∈ h.source) (hx0 : (h x).1 = 0) (κ : OpenPartialHomeomorph X (F × Z))
    (hκ : ((0 : F), (h x).2) ∈ κ.target) {δ : Metric.sphere (0 : E) 1 → F} (hδ : Continuous δ)
    (hcone : ∀ᶠ y in 𝓝 x, (h y).1 ≠ 0 → ∃ e ∈ 𝓜, y ∈ e.source ∧
      ∃ g : G, ∀ᶠ y' in 𝓝 y, ∀ (r : ℝ) (σ : Metric.sphere (0 : E) 1), 0 < r → (h y').1 = r • (σ : E) →
        κ.symm (r • δ σ, (h y').2) = g • e y') : x ∈ support 𝓜 := by
  refine mem_support_of_cone hE h𝓜 hF h hx hx0 κ hκ (continuous_directionCone hδ) (directionCone_zero δ) ?_
  filter_upwards [hcone, h.open_source.mem_nhds hx] with y hy hys hy0
  obtain ⟨e, he, hye, g, hg⟩ := hy hy0
  refine ⟨e, he, hye, g, ?_⟩
  have h1 : ∀ᶠ y' in 𝓝 y, (h y').1 ≠ 0 :=
    (continuous_fst.continuousAt.comp (h.continuousAt hys)).eventually_ne hy0
  filter_upwards [hg, h1] with y' h2 h3
  have h4 : ‖(h y').1‖ ≠ 0 := norm_ne_zero_iff.2 h3
  have h5 : ‖(h y').1‖⁻¹ • (h y').1 ∈ Metric.sphere (0 : E) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]
  rw [← h2 ‖(h y').1‖ ⟨_, h5⟩ (norm_pos_iff.2 h3) (by
    show _ = ‖(h y').1‖ • ‖(h y').1‖⁻¹ • (h y').1
    rw [smul_smul, mul_inv_cancel₀ h4, one_smul])]
  show κ.symm (directionCone δ (h y').1, _) = _
  rw [directionCone, dif_neg h3]

end Leaf

/-! ## 5. An isolated point: a limit of the developing map -/

section Point

variable {G X M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [LocallyConnectedSpace M] [SecondCountableTopology M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [ChartedSpace F X]

/-- **In dimension at least three, an isolated point around which a developing map is defined is regular if
and only if this map has a limit there.** In dimension two the limit does not suffice: the cone of angle `4π`,
`GX.cylinder_cone_regular_iff` where `Z` is a point. -/
theorem mem_support_iff_exists_tendsto {𝓜 : Set (OpenPartialHomeomorph M X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hF : 2 < Module.rank ℝ F) {x : M} {O : Set M} (hO : O ∈ 𝓝 x) {D : M → X}
    (hdev : ∀ y ∈ O \ {x}, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y') :
    x ∈ support 𝓜 ↔ ∃ p, Tendsto D (𝓝[≠] x) (𝓝 p) := by
  constructor
  · intro hx
    obtain ⟨φ, hφ, hxφ⟩ := mem_support.1 hx
    set ψ := φ.trans (chartAt F (φ x))
    have hxψ : x ∈ ψ.source := by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨hxφ, mem_chart_source F (φ x)⟩
    obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem (ψ.open_target.mem_nhds (ψ.map_source hxψ))
      ((ψ.continuousAt_symm (ψ.map_source hxψ)) (by rwa [ψ.left_inv hxψ])) :
        ψ.target ∩ ψ.symm ⁻¹' O ∈ 𝓝 (ψ x))
    set B := Metric.ball (ψ x) r
    have hBt : B ⊆ ψ.target := fun q hq => (hrN hq).1
    have hBφ : ∀ q ∈ B, ψ.symm q ∈ φ.source := fun q hq => by
      have := ψ.map_target (hBt hq)
      rw [OpenPartialHomeomorph.trans_source] at this; exact this.1
    have hpre := isPreconnected_ball_diff_countable (lt_trans (by norm_num) hF) (ψ x) r
      (countable_singleton (ψ x))
    have hne : ∀ q ∈ B, q ≠ ψ x → ψ.symm q ≠ x := fun q hq hq' h =>
      hq' (by rw [← h, ψ.right_inv (hBt hq)])
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := φ) (F := D)
      φ.open_source (fun z hz => ⟨φ, hz, rfl⟩)
      (hpre.image ψ.symm (ψ.continuousOn_symm.mono (sdiff_subset.trans hBt)))
      (by rintro _ ⟨q, hq, rfl⟩; exact hBφ q hq.1) (by
        rintro _ ⟨q, hq, rfl⟩
        obtain ⟨c, hc, hzc, g, hg⟩ := hdev _ ⟨(hrN hq.1).2, hne q hq.1 hq.2⟩
        obtain ⟨g', hg'⟩ := h𝓜.1.1.eventually_smul_eq hφ hc (hBφ q hq.1) hzc
        refine ⟨g * g', ?_⟩
        filter_upwards [hg, hg'] with w h1 h2
        rw [h1, h2, mul_smul])
    refine ⟨g • φ x, Tendsto.congr' ?_
      (((continuous_const_smul g).continuousAt.comp (φ.continuousAt hxφ)).tendsto.mono_left
        nhdsWithin_le_nhds)⟩
    have hW : ψ.source ∩ ψ ⁻¹' B ∈ 𝓝 x := (ψ.isOpen_inter_preimage Metric.isOpen_ball).mem_nhds
      ⟨hxψ, Metric.mem_ball_self hr⟩
    filter_upwards [nhdsWithin_le_nhds hW, self_mem_nhdsWithin] with y hy hyx
    refine (hg y ⟨ψ y, ⟨hy.2, fun h => hyx (ψ.injOn hy.1 hxψ h)⟩, ψ.left_inv hy.1⟩).symm
  · rintro ⟨p, hp⟩
    by_contra hxs
    classical
    have hDx : Function.update D x p x = p := Function.update_self _ _ _
    have hDn : ∀ y, y ≠ x → Function.update D x p =ᶠ[𝓝 y] D := fun y hy =>
      mem_of_superset (isOpen_ne.mem_nhds hy) fun z hz => Function.update_of_ne hz _ _
    have hxo : ∀ y ∈ O, y ∉ support 𝓜 → y = x := fun y hy hys => by
      by_contra hne
      obtain ⟨e, he, hye, -⟩ := hdev y ⟨hy, hne⟩
      exact hys (mem_support.2 ⟨e, he, hye⟩)
    let c : OpenPartialHomeomorph X (F × Unit) := (((chartAt F p).transHomeomorph
      (Homeomorph.addRight (-(chartAt F p p)))).transHomeomorph (Homeomorph.prodPUnit F).symm)
    refine hxs (mem_support_of_leaf h𝓜 hF hO (D := Function.update D x p) ?_ ?_ c ?_ ?_ ?_)
    · intro y hy
      by_cases hyx : y = x
      · subst hyx
        exact (continuousAt_update_same.2 hp).continuousWithinAt
      · obtain ⟨e, he, hye, g, hg⟩ := hdev y ⟨hy, hyx⟩
        exact (((continuous_const_smul g).continuousAt.comp (e.continuousAt hye)).congr
          ((hDn y hyx).trans hg).symm).continuousWithinAt
    · rintro y ⟨hy, hys⟩
      have hyx : y ≠ x := fun h => hxs (h ▸ hys)
      obtain ⟨e, he, hye, g, hg⟩ := hdev y ⟨hy, hyx⟩
      exact ⟨e, he, hye, g, (hDn y hyx).trans hg⟩
    · rw [hDx]; exact mem_chart_source F p
    · intro y hy hys _
      rw [hxo y hy hys, hDx]
      show chartAt F p p + -(chartAt F p p) = 0
      exact add_neg_cancel _
    · intro y hy z hz _
      rw [hxo y hy.1 hy.2, hxo z hz.1 hz.2]

end Point

/-! ## 6. When the developing map exists -/

section Exists

variable {G X M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [FaithfulSMul G X] [TopologicalSpace M]

/-- **If the regular points of an open set form a simply connected set, a developing map is defined on
it.** -/
theorem exists_dev_of_isSimplyConnected [LocPathConnectedSpace M] {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) {O : Set M} (hO : IsOpen O) (hs : IsSimplyConnected (O ∩ support 𝓜)) :
    ∃ D : M → X, ContinuousOn D (O ∩ support 𝓜) ∧
      ∀ y ∈ O ∩ support 𝓜, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y' := by
  have hR : IsOpen (O ∩ support 𝓜) := hO.inter (isOpen_support _)
  haveI := hs.simplyConnectedSpace
  haveI : LocPathConnectedSpace (O ∩ support 𝓜 : Set M) := hR.locPathConnectedSpace
  obtain ⟨f, hf, hf'⟩ := exists_developing_of_simplyConnected (G := G) h𝓜.1
    hR.isOpenEmbedding_subtypeVal.isLocalHomeomorph fun z => z.2.2
  classical
  obtain ⟨z₀⟩ := (inferInstance : Nonempty (O ∩ support 𝓜 : Set M))
  let D : M → X := fun y => if h : y ∈ O ∩ support 𝓜 then f ⟨y, h⟩ else f z₀
  have hD : ∀ z : (O ∩ support 𝓜 : Set M), D z = f z := fun z => dif_pos z.2
  refine ⟨D, continuousOn_iff_continuous_restrict.2 (hf.congr fun z => (hD z).symm), fun y hy => ?_⟩
  obtain ⟨e, he, hye, g, hg⟩ := hf' ⟨y, hy⟩
  refine ⟨e, he, hye, g, ?_⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hg
  filter_upwards [hg, hR.mem_nhds hy] with z h1 h2
  rw [show D z = f ⟨z, h2⟩ from hD ⟨z, h2⟩]
  exact h1 ⟨z, h2⟩ rfl

end Exists

/-! ## 7. The sphere of the directions -/

section Directions

/-- **A compact simply connected `(Γ, Y)`-manifold is isomorphic to `Y`**, when `Y` is simply connected. -/
theorem exists_homeomorph_isGXMorphism {Γ Y N : Type*} [TopologicalSpace Y] [Group Γ] [MulAction Γ Y]
    [ContinuousConstSMul Γ Y] [IsAnalyticAction Γ Y] [T2Space Y] [SimplyConnectedSpace Y]
    [LocPathConnectedSpace Y] [TopologicalSpace N] [T2Space N] [CompactSpace N] [SimplyConnectedSpace N]
    [ChartedSpace Y N] [HasGroupoid N (gxGroupoid Γ Y)] :
    ∃ Φ : N ≃ₜ Y, IsGXMorphism Γ Y Φ := by
  haveI : LocPathConnectedSpace N := ChartedSpace.locPathConnectedSpace Y N
  obtain ⟨D, hD⟩ := exists_developingMap (G := Γ) (X := Y) (N := N)
  exact ⟨(isHomeomorph_of_compactSpace hD.isLocalHomeomorph).homeomorph, hD⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The unit sphere of a normed space is locally path-connected. -/
theorem locPathConnectedSpace_sphere : LocPathConnectedSpace (Metric.sphere (0 : F) 1) := by
  haveI : LocPathConnectedSpace ({0}ᶜ : Set F) := isOpen_compl_singleton.locPathConnectedSpace
  have hs : ∀ s : Metric.sphere (0 : F) 1, ‖(s : F)‖ = 1 := fun s => by simp
  let i : Metric.sphere (0 : F) 1 → ({0}ᶜ : Set F) := fun s => ⟨s, fun h => by
    have h1 := hs s
    rw [show (s : F) = 0 from h, norm_zero] at h1
    exact zero_ne_one h1⟩
  let ρ : ({0}ᶜ : Set F) → Metric.sphere (0 : F) 1 := fun w => ⟨‖(w : F)‖⁻¹ • (w : F), by
    have : ‖(w : F)‖ ≠ 0 := norm_ne_zero_iff.2 w.2
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ this]⟩
  have hρ : Continuous ρ := Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ (by fun_prop)
    fun w => norm_ne_zero_iff.2 w.2) (by fun_prop)) _
  have hi : Continuous i := continuous_subtype_val.subtype_mk _
  have h : Function.LeftInverse ρ i := fun s => Subtype.ext (by
    show ‖(s : F)‖⁻¹ • (s : F) = s
    rw [hs s, inv_one, one_smul])
  exact (Topology.IsQuotientMap.of_inverse hi hρ h).locPathConnectedSpace

/-- **The directions around a leaf of codimension at least three.** A local homeomorphism from a compact
connected Hausdorff space `L` to the unit sphere of `F`, `dim F ≥ 3`, is a homeomorphism. It is not
assumed that `L` is a sphere. -/
theorem isHomeomorph_sphere (hF : 2 < Module.rank ℝ F) {L : Type*} [TopologicalSpace L] [T2Space L]
    [CompactSpace L] [ConnectedSpace L] {δ : L → Metric.sphere (0 : F) 1} (hδ : IsLocalHomeomorph δ) :
    IsHomeomorph δ := by
  haveI := locPathConnectedSpace_sphere (F := F)
  haveI := simplyConnectedSpace_sphere hF
  exact isHomeomorph_of_compactSpace hδ

/-- A ball without its centre is simply connected, in dimension at least three. -/
theorem isSimplyConnected_ball_diff_zero (hF : 2 < Module.rank ℝ F) {r : ℝ} (hr : 0 < r) :
    IsSimplyConnected (Metric.ball (0 : F) r \ {0}) := by
  haveI := (isSimplyConnected_ball_diff_leaf hF (0 : ℝ) hr).simplyConnectedSpace
  have hb : ∀ q : F × ℝ, q ∈ Metric.ball ((0 : F), (0 : ℝ)) r ↔
      q.1 ∈ Metric.ball (0 : F) r ∧ q.2 ∈ Metric.ball (0 : ℝ) r := fun q => by
    rw [← ball_prod_same, mem_prod]
  exact simplyConnectedSpace_of_retract
    (B := (Metric.ball ((0 : F), (0 : ℝ)) r \ {q : F × ℝ | q.1 = 0} : Set (F × ℝ)))
    (i := fun w => ⟨((w : F), 0), (hb _).2 ⟨w.2.1, Metric.mem_ball_self hr⟩, w.2.2⟩)
    (ρ := fun q => ⟨(q : F × ℝ).1, ((hb _).1 q.2.1).1, q.2.2⟩) (by fun_prop) (by fun_prop) fun _ => rfl

/-- **A conical map is a homeomorphism.** Let `Φ : E → F` be continuous, with `Φ (t w) = t Φ w` for `t > 0`,
and a local homeomorphism outside `0`. If `dim F ≥ 3`, and `dim E ≥ 2`, `Φ` is a homeomorphism. In dimension
two, `w ↦ w² / |w|` is a counterexample (`GX.cylinder_cone_regular_iff`, the cone of angle `4π`). -/
theorem isHomeomorph_of_conical {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : 1 < Module.rank ℝ E) (hF : 2 < Module.rank ℝ F) {Φ : E → F} (hΦ : Continuous Φ)
    (hh : ∀ t : ℝ, 0 < t → ∀ w, Φ (t • w) = t • Φ w) (hl : IsLocalHomeomorphOn Φ {0}ᶜ) :
    IsHomeomorph Φ := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  have h0 : Φ 0 = 0 := by
    have h1 := hh 2 (by norm_num) 0
    rw [smul_zero, two_smul] at h1
    exact left_eq_add.1 h1
  have hsk : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V], 1 < Module.rank ℝ V →
      IsSkeletal ({0} : Set V) := fun hV => isSkeletal_of_countable hV (countable_singleton 0)
        isClosed_singleton
  obtain ⟨e, h0e, -, he⟩ := exists_openPartialHomeomorph_of_leaf (hsk hE)
    (isSkeletal_of_countable (lt_trans (by norm_num) hF) (countable_singleton (0 : F)) isClosed_singleton)
    isOpen_univ hΦ.continuousOn (hl.mono fun _ h => h.2)
    (fun y hy => by rw [show y = 0 from hy.2, h0]; rfl)
    (fun y hy z hz _ => (show y = 0 from hy.2).trans (show z = 0 from hz.2).symm) (mem_univ 0)
    fun _ W hW => by
      rw [h0] at hW ⊢
      obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.1 hW
      exact ⟨_, hrW, Metric.isOpen_ball, Metric.mem_ball_self hr, isSimplyConnected_ball_diff_zero hF hr⟩
  have hsmall : ∀ w : E, ∃ t : ℝ, 0 < t ∧ t • w ∈ e.source := fun w => by
    have h1 : Tendsto (fun t : ℝ => t • w) (𝓝 0) (𝓝 0) := by
      have := (continuous_id.smul (continuous_const (y := w))).tendsto (0 : ℝ)
      simpa using this
    obtain ⟨t, ht, ht'⟩ := ((eventually_nhdsWithin_of_eventually_nhds
      (h1 (e.open_source.mem_nhds h0e))).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨t, ht', ht⟩
  have hball : ∃ r > 0, ∀ w : E, ‖w‖ < r → w ∈ e.source := by
    obtain ⟨r, hr, h1⟩ := Metric.mem_nhds_iff.1 (e.open_source.mem_nhds h0e)
    exact ⟨r, hr, fun w hw => h1 (by simpa using hw)⟩
  refine ⟨hΦ, ?_, ?_, ?_⟩
  · refine isOpenMap_iff_nhds_le.2 fun w => ?_
    by_cases hw : w = 0
    · subst hw
      rw [h0, ← h0, ← he h0e, ← e.map_nhds_eq h0e]
      exact (Filter.map_congr (he.eventuallyEq_of_mem (e.open_source.mem_nhds h0e))).le
    · exact (hl.map_nhds_eq hw).ge
  · intro a b hab
    obtain ⟨r, hr, h1⟩ := hball
    set t : ℝ := r / (1 + ‖a‖ + ‖b‖)
    have hd : 0 < 1 + ‖a‖ + ‖b‖ := by positivity
    have ht : 0 < t := by positivity
    have h2 : ∀ c : E, ‖c‖ ≤ ‖a‖ + ‖b‖ → t • c ∈ e.source := fun c hc => h1 _ (by
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ hd]
      nlinarith)
    have h3 := e.injOn (h2 a (by linarith [norm_nonneg b])) (h2 b (by linarith [norm_nonneg a]))
      (by rw [he (h2 a (by linarith [norm_nonneg b])), he (h2 b (by linarith [norm_nonneg a])),
        hh t ht, hh t ht, hab])
    exact smul_right_injective E ht.ne' h3
  · intro v
    have h1 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 (0 : F)) := by
      have := (continuous_id.smul (continuous_const (y := v))).tendsto (0 : ℝ)
      simp only [id_eq, zero_smul] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 : e.target ∈ 𝓝 (0 : F) := by
      refine e.open_target.mem_nhds ?_
      rw [← h0, ← he h0e]; exact e.map_source h0e
    obtain ⟨t, ht, ht'⟩ := ((h1.eventually_mem h2).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have ht0 : 0 < t := ht'
    refine ⟨t⁻¹ • e.symm (t • v), ?_⟩
    rw [hh _ (inv_pos.2 ht0), ← he (e.map_target ht), e.right_inv ht, smul_smul,
      inv_mul_cancel₀ ht0.ne', one_smul]

end Directions

/-! ## 8. The developing map constructed: an isolated point, a cone given direction by direction -/

section Local

variable {G X M : Type*} [TopologicalSpace X] [Group G] [MulAction G X] [ContinuousConstSMul G X]
  [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] [FaithfulSMul G X] [TopologicalSpace M] [T2Space M]
  [LocallyCompactSpace M] [LocPathConnectedSpace M] [SecondCountableTopology M]

/-- **An isolated singular point, in dimension at least three, is wild.** Let `M` be a singular
`(G, X)`-manifold which is a topological manifold of the same dimension as `X`, at least three, and `x` a
singular point without other singular point near it. Then a developing map is defined around `x`, without `x`,
and it has no limit at `x`. By `GX.mem_support_iff_exists_tendsto` this is true of every developing map defined
around `x`, without `x`. Only a neighbourhood of `x` has to be homeomorphic to an open set of `F`. The action is
faithful. -/
theorem exists_dev_not_tendsto_of_isolated {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [ChartedSpace F X] {𝓜 : Set (OpenPartialHomeomorph M X)} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hF : 2 < Module.rank ℝ F) {x : M} (φ : OpenPartialHomeomorph M F) (hxφ : x ∈ φ.source)
    (hx : x ∉ support 𝓜) (hiso : ∀ᶠ y in 𝓝[≠] x, y ∈ support 𝓜) :
    ∃ (O : Set M) (D : M → X), IsOpen O ∧ x ∈ O ∧
      (∀ y ∈ O \ {x}, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y') ∧
      ¬ ∃ p, Tendsto D (𝓝[≠] x) (𝓝 p) := by
  rw [eventually_nhdsWithin_iff] at hiso
  obtain ⟨r, hr, hrN⟩ := Metric.mem_nhds_iff.1 (inter_mem (φ.open_target.mem_nhds (φ.map_source hxφ))
    ((φ.continuousAt_symm (φ.map_source hxφ)) (by rw [φ.left_inv hxφ]; exact hiso)))
  set B := Metric.ball (φ x) r
  have hBt : B ⊆ φ.target := fun q hq => (hrN hq).1
  set O := φ.symm '' B
  have hO : IsOpen O := φ.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hxO : x ∈ O := ⟨φ x, Metric.mem_ball_self hr, φ.left_inv hxφ⟩
  have hsup : φ.symm '' (B \ {φ x}) = O ∩ support 𝓜 := by
    ext y
    constructor
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      refine ⟨⟨q, hq, rfl⟩, (hrN hq).2 fun h => hq' ?_⟩
      have := congrArg φ (show φ.symm q = x from h)
      rwa [φ.right_inv (hBt hq)] at this
    · rintro ⟨⟨q, hq, rfl⟩, h⟩
      refine ⟨q, ⟨hq, fun h' => hx ?_⟩, rfl⟩
      rw [show q = φ x from h', φ.left_inv hxφ] at h; exact h
  have hsc : IsSimplyConnected (O ∩ support 𝓜) := by
    have h0 : IsSimplyConnected (B \ {φ x}) := by
      have h2 : Homeomorph.addRight (φ x) '' (Metric.ball (0 : F) r \ {0}) = B \ {φ x} := by
        rw [Set.image_sdiff (Homeomorph.addRight (φ x)).injective]
        simp [B]
      rw [← h2, Homeomorph.isSimplyConnected_image]
      exact isSimplyConnected_ball_diff_zero hF hr
    haveI := h0.simplyConnectedSpace
    exact (φ.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans hBt)
      hsup).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D, -, hD⟩ := exists_dev_of_isSimplyConnected h𝓜 hO hsc
  have hdev : ∀ y ∈ O \ {x}, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D y' = g • e y' := by
    rintro y ⟨hy, hyx⟩
    refine hD y ⟨hy, ?_⟩
    obtain ⟨q, hq, rfl⟩ := hy
    exact (hrN hq).2 hyx
  exact ⟨O, D, hO, hxO, hdev,
    fun h => hx ((mem_support_iff_exists_tendsto h𝓜 hF (hO.mem_nhds hxO) hdev).2 h)⟩

/-- **A cone along a leaf, seen direction by direction.** As `GX.mem_support_of_cone_sphere`, but nothing is
given on the whole sphere of the directions: near each direction `σ` there are a map `δ` from the sphere to
`F`, continuous at `σ`, and a neighbourhood `U` of `σ`, such that near `x`, in the directions of `U`, the map
`(r τ, z) ↦ (r δ(τ), z)`, `r > 0`, is a chart followed by an element of `G`. Here `dim E ≥ 3`. Since the sphere is
simply connected, these maps, each followed by an element of `G`, come from one developing map; it extends to the
leaf, and `x` is regular. Two hypotheses are added to those of `GX.mem_support_of_cone_sphere`: the action is
faithful, and `M` is locally path-connected. -/
theorem mem_support_of_cone_charts {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (hE : 2 < Module.rank ℝ E) {𝓜 : Set (OpenPartialHomeomorph M X)}
    (h𝓜 : IsMaximalAEAtlas G 𝓜) (hF : 2 < Module.rank ℝ F) {x : M} (h : OpenPartialHomeomorph M (E × Z))
    (hx : x ∈ h.source) (hx0 : (h x).1 = 0) (κ : OpenPartialHomeomorph X (F × Z))
    (hκ : ((0 : F), (h x).2) ∈ κ.target)
    (hcone : ∀ σ : Metric.sphere (0 : E) 1, ∃ U ∈ 𝓝 σ, ∃ δ : Metric.sphere (0 : E) 1 → F, ContinuousAt δ σ ∧
      ∀ᶠ y in 𝓝 x, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U → (h y).1 = r • (τ : E) →
        ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone δ (h y').1, (h y').2) = g • e y') :
    x ∈ support 𝓜 := by
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI := simplyConnectedSpace_sphere hE
  haveI := locPathConnectedSpace_sphere (F := E)
  have hE1 : 1 < Module.rank ℝ E := lt_trans (by norm_num) hE
  -- small connected neighbourhoods of the directions, on which `δ` is bounded
  choose U₀ hU₀ δ hδ hc using hcone
  have hU₁ : ∀ σ, ∃ U ⊆ U₀ σ ∩ {τ | ‖δ σ τ‖ < ‖δ σ σ‖ + 1}, IsOpen U ∧ σ ∈ U ∧ IsConnected U := fun σ =>
    locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance σ _
      (inter_mem (hU₀ σ) ((hδ σ).norm.eventually (gt_mem_nhds (lt_add_one _))))
  choose U hUs hUo hσU hUc using hU₁
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hUo fun σ _ => mem_iUnion.2 ⟨σ, hσU σ⟩
  have hcov : ∀ τ, ∃ σ ∈ t, τ ∈ U σ := fun τ => by simpa using ht (mem_univ τ)
  set z₀ := (h x).2
  have hhx : h x = (0, z₀) := Prod.ext hx0 rfl
  set C := ∑ σ ∈ t, (‖δ σ σ‖ + 1)
  have hC : ∀ σ ∈ t, ∀ τ ∈ U σ, ‖δ σ τ‖ ≤ C := fun σ hσ τ hτ =>
    (le_of_lt (hUs σ hτ).2).trans (Finset.single_le_sum (f := fun σ => ‖δ σ σ‖ + 1)
      (fun _ _ => by positivity) hσ)
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => by positivity
  clear_value C
  have hC1 : 0 < 1 + C := by linarith
  -- a ball around `(0, z₀)`
  have hN : ∀ᶠ y in 𝓝 x, ∀ σ ∈ t, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U₀ σ →
      (h y).1 = r • (τ : E) → ∃ e ∈ 𝓜, y ∈ e.source ∧
        ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone (δ σ) (h y').1, (h y').2) = g • e y' :=
    (Filter.eventually_all_finset t).2 fun σ _ => hc σ
  obtain ⟨r₁, hr₁, hr₁N⟩ := Metric.mem_nhds_iff.1 (κ.open_target.mem_nhds hκ)
  obtain ⟨r₂, hr₂, hr₂N⟩ := Metric.mem_nhds_iff.1 (inter_mem (h.open_target.mem_nhds (h.map_source hx))
    ((h.continuousAt_symm (h.map_source hx)) (by rw [h.left_inv hx]; exact hN)))
  set ρ := min r₂ (r₁ / (1 + C))
  have hρ : 0 < ρ := lt_min hr₂ (div_pos hr₁ hC1)
  have hρ1 : ρ ≤ r₁ := (min_le_right _ _).trans (div_le_self hr₁.le (by linarith))
  have hρC : ρ * C < r₁ := by
    have h1 : ρ * (1 + C) ≤ r₁ := (le_div_iff₀ hC1).1 (min_le_right _ _)
    nlinarith
  set B := Metric.ball (h x) ρ
  have hBmem : ∀ w z, ((w, z) : E × Z) ∈ B ↔ ‖w‖ < ρ ∧ z ∈ Metric.ball z₀ ρ := fun w z => by
    simp only [B]; rw [hhx, ← ball_prod_same, mem_prod, mem_ball_zero_iff]
  have hBN := (show B ⊆ Metric.ball (h x) r₂ from Metric.ball_subset_ball (min_le_left _ _)).trans hr₂N
  have hBt : B ⊆ h.target := fun q hq => (hBN hq).1
  have hκt : ∀ σ ∈ t, ∀ τ ∈ U σ, ∀ r, 0 ≤ r → r < ρ → ∀ z ∈ Metric.ball z₀ ρ, (r • δ σ τ, z) ∈ κ.target := by
    intro σ hσ τ hτ r hr hr' z hz
    refine hr₁N ?_
    rw [← ball_prod_same, mem_prod, mem_ball_zero_iff]
    refine ⟨?_, Metric.ball_subset_ball hρ1 hz⟩
    rw [norm_smul, Real.norm_of_nonneg hr]
    exact (mul_le_mul hr'.le (hC σ hσ τ hτ) (norm_nonneg _) hρ.le).trans_lt hρC
  have hκ0 : ∀ z ∈ Metric.ball z₀ ρ, ((0 : F), z) ∈ κ.target := fun z hz => hr₁N (by
    rw [← ball_prod_same, mem_prod]
    exact ⟨Metric.mem_ball_self hr₁, Metric.ball_subset_ball hρ1 hz⟩)
  set O := h.symm '' B
  have hO : IsOpen O := h.symm.isOpen_image_of_subset_source Metric.isOpen_ball hBt
  have hxO : x ∈ O := ⟨h x, Metric.mem_ball_self hρ, h.left_inv hx⟩
  have hOs : ∀ y ∈ O, y ∈ h.source ∧ h y ∈ B := by
    rintro _ ⟨q, hq, rfl⟩; exact ⟨h.map_target (hBt hq), by rwa [h.right_inv (hBt hq)]⟩
  set P : Set M := {y | (h y).1 = 0}
  set O' := h.symm '' (B \ {q | q.1 = 0})
  have hO'o : IsOpen O' := h.symm.isOpen_image_of_subset_source
    (Metric.isOpen_ball.sdiff (isClosed_eq continuous_fst continuous_const)) (sdiff_subset.trans hBt)
  have hO'eq : ∀ y, y ∈ O' ↔ y ∈ O ∧ y ∉ P := fun y => by
    constructor
    · rintro ⟨q, ⟨hq, hq0⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by show ¬ (h (h.symm q)).1 = 0; rw [h.right_inv (hBt hq)]; exact hq0⟩
    · rintro ⟨⟨q, hq, rfl⟩, h0⟩
      refine ⟨q, ⟨hq, fun h' => h0 ?_⟩, rfl⟩
      show (h (h.symm q)).1 = 0
      rw [h.right_inv (hBt hq)]; exact h'
  -- the direction of a point outside the leaf
  have hdir : ∀ w : E, w ≠ 0 → ∃ τ : Metric.sphere (0 : E) 1, w = ‖w‖ • (τ : E) := fun w hw => by
    have h4 : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
    exact ⟨⟨‖w‖⁻¹ • w, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h4]⟩,
      by rw [smul_smul, mul_inv_cancel₀ h4, one_smul]⟩
  have hloc : ∀ y ∈ O, ∀ σ ∈ t, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r → τ ∈ U σ →
      (h y).1 = r • (τ : E) → ∃ e ∈ 𝓜, y ∈ e.source ∧
        ∃ g : G, ∀ᶠ y' in 𝓝 y, κ.symm (directionCone (δ σ) (h y').1, (h y').2) = g • e y' := by
    rintro _ ⟨q, hq, rfl⟩ σ hσ r τ hr hτ hy
    exact (hBN hq).2 σ hσ r τ hr (hUs σ hτ).1 hy
  have hO's : O' ⊆ support 𝓜 := fun y hy => by
    obtain ⟨hyO, hy0⟩ := (hO'eq y).1 hy
    obtain ⟨τ, hτ⟩ := hdir _ hy0
    obtain ⟨σ, hσ, hτσ⟩ := hcov τ
    obtain ⟨e, he, hye, -⟩ := hloc y hyO σ hσ _ τ (norm_pos_iff.2 hy0) hτσ hτ
    exact mem_support.2 ⟨e, he, hye⟩
  -- one developing map outside the leaf
  have hsc : IsSimplyConnected (O' ∩ support 𝓜) := by
    rw [inter_eq_left.2 hO's]
    have h0 : IsSimplyConnected (B \ {q : E × Z | q.1 = 0}) := by
      simp only [B]; rw [hhx]; exact isSimplyConnected_ball_diff_leaf hE z₀ hρ
    haveI := h0.simplyConnectedSpace
    exact (h.symm.homeomorphOfImageSubsetSource (sdiff_subset.trans hBt)
      rfl).symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨D, -, hD⟩ := exists_dev_of_isSimplyConnected h𝓜 hO'o hsc
  rw [inter_eq_left.2 hO's] at hD
  -- in the directions of `U σ` it is the cone, followed by one element of `G`
  have hg : ∀ σ ∈ t, ∃ g : G, ∀ (r : ℝ) (τ : Metric.sphere (0 : E) 1) (z : Z), 0 < r → r < ρ → τ ∈ U σ →
      z ∈ Metric.ball z₀ ρ → D (h.symm (r • (τ : E), z)) = g • κ.symm (r • δ σ τ, z) := by
    intro σ hσ
    set S := (fun p : ℝ × Metric.sphere (0 : E) 1 × Z => h.symm (p.1 • (p.2.1 : E), p.2.2)) ''
      (Ioo 0 ρ ×ˢ U σ ×ˢ Metric.ball z₀ ρ)
    have hmem : ∀ p ∈ Ioo 0 ρ ×ˢ U σ ×ˢ Metric.ball z₀ ρ, (p.1 • (p.2.1 : E), p.2.2) ∈ B := fun p hp => by
      rw [hBmem, norm_smul, Real.norm_of_nonneg hp.1.1.le]
      refine ⟨?_, hp.2.2⟩
      rw [show ‖(p.2.1 : E)‖ = 1 by simp, mul_one]; exact hp.1.2
    have hS : IsPreconnected S := by
      refine (isPreconnected_Ioo.prod ((hUc σ).isPreconnected.prod
        (Metric.isConnected_ball hρ).isPreconnected)).image _ ?_
      exact h.continuousOn_symm.comp (by fun_prop) fun p hp => hBt (hmem p hp)
    have hS' : ∀ y ∈ S, ∃ (r : ℝ) (τ : Metric.sphere (0 : E) 1), 0 < r ∧ τ ∈ U σ ∧ (h y).1 = r • (τ : E) ∧
        y ∈ O' := by
      rintro _ ⟨p, hp, rfl⟩
      have h1 : h (h.symm (p.1 • (p.2.1 : E), p.2.2)) = (p.1 • (p.2.1 : E), p.2.2) := h.right_inv (hBt (hmem p hp))
      refine ⟨p.1, p.2.1, hp.1.1, hp.2.1, by rw [h1], (hO'eq _).2 ⟨⟨_, hmem p hp, rfl⟩, fun h0 => ?_⟩⟩
      have h2 : (h (h.symm (p.1 • (p.2.1 : E), p.2.2))).1 = 0 := h0
      rw [h1] at h2
      have h3 : (p.2.1 : E) = 0 := (smul_eq_zero.1 h2).resolve_left hp.1.1.ne'
      have h4 : ‖(p.2.1 : E)‖ = 1 := by simp
      rw [h3, norm_zero] at h4; exact zero_ne_one h4
    -- `D` is a local homeomorphism near `S`, and the cone is a translate of it
    obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := D)
      (F := fun y => κ.symm (directionCone (δ σ) (h y).1, (h y).2)) hO'o
      (IsLocalHomeomorphOn.mk _ _ fun y hy => by
        obtain ⟨e, he, hye, g, hg⟩ := hD y hy
        obtain ⟨N, hN, hNo, hyN⟩ := eventually_nhds_iff.1 hg
        exact ⟨(e.restrOpen N hNo).transHomeomorph (Homeomorph.smul g), ⟨hye, hyN⟩, fun z hz => hN z hz.2⟩)
      hS (fun y hy => (hS' y hy).choose_spec.choose_spec.2.2.2) fun y hy => by
        obtain ⟨r, τ, hr, hτ, h1, hyO'⟩ := hS' y hy
        obtain ⟨e, he, hye, g, hg⟩ := hloc y ((hO'eq y).1 hyO').1 σ hσ r τ hr hτ h1
        obtain ⟨e', he', hye', g', hg'⟩ := hD y hyO'
        obtain ⟨g'', hg''⟩ := h𝓜.1.1.eventually_smul_eq he' he hye' hye
        refine ⟨g * g'' * g'⁻¹, ?_⟩
        filter_upwards [hg, hg', hg''] with z h2 h3 h4
        rw [h2, h3, h4, mul_smul, mul_smul, inv_smul_smul]
    refine ⟨g⁻¹, fun r τ z hr hr' hτ hz => ?_⟩
    have h1 := hg _ ⟨(r, τ, z), ⟨⟨hr, hr'⟩, hτ, hz⟩, rfl⟩
    simp only at h1
    rw [h.right_inv (hBt (hmem (r, τ, z) ⟨⟨hr, hr'⟩, hτ, hz⟩)), directionCone_smul _ hr] at h1
    rw [h1, inv_smul_smul]
  choose! g hg using hg
  -- the limits at the points of the leaf do not depend on the direction
  have hlim : ∀ σ ∈ t, ∀ τ ∈ U σ, ∀ z ∈ Metric.ball z₀ ρ,
      Tendsto (fun r : ℝ => D (h.symm (r • (τ : E), z))) (𝓝[>] 0) (𝓝 (g σ • κ.symm (0, z))) := by
    intro σ hσ τ hτ z hz
    have h1 : Tendsto (fun r : ℝ => ((r • δ σ τ, z) : F × Z)) (𝓝[>] 0) (𝓝 (0, z)) := by
      have h2 := (show Continuous fun r : ℝ => ((r • δ σ τ, z) : F × Z) by fun_prop).tendsto 0
      rw [zero_smul] at h2; exact h2.mono_left nhdsWithin_le_nhds
    refine Tendsto.congr' ?_ (((continuous_const_smul (g σ)).continuousAt.comp
      (κ.continuousAt_symm (hκ0 z hz))).tendsto.comp h1)
    filter_upwards [Ioo_mem_nhdsGT hρ] with r hr
    exact (hg σ hσ r τ z hr.1 hr.2 hτ hz).symm
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀, σ₀ ∈ t := by
    obtain ⟨τ⟩ := (inferInstance : Nonempty (Metric.sphere (0 : E) 1))
    obtain ⟨σ, hσ, -⟩ := hcov τ; exact ⟨σ, hσ⟩
  have hindep : ∀ σ ∈ t, ∀ z ∈ Metric.ball z₀ ρ, g σ • κ.symm (0, z) = g σ₀ • κ.symm (0, z) := by
    intro σ hσ z hz
    choose s hst hs using hcov
    have hlc : IsLocallyConstant fun τ => g (s τ) • κ.symm ((0 : F), z) := by
      refine (IsLocallyConstant.iff_eventually_eq _).2 fun τ => ?_
      filter_upwards [(hUo (s τ)).mem_nhds (hs τ)] with τ' hτ'
      exact tendsto_nhds_unique (hlim _ (hst τ') τ' (hs τ') z hz) (hlim _ (hst τ) τ' hτ' z hz)
    have hall : ∀ σ ∈ t, g σ • κ.symm ((0 : F), z) = g (s σ) • κ.symm ((0 : F), z) := fun σ hσ =>
      tendsto_nhds_unique (hlim σ hσ σ (hσU σ) z hz) (hlim _ (hst σ) σ (hs σ) z hz)
    rw [hall σ hσ, hall σ₀ hσ₀]
    exact hlc.apply_eq_of_preconnectedSpace σ σ₀
  -- the developing map, extended to the leaf
  classical
  let D' : M → X := fun y => if (h y).1 = 0 then g σ₀ • κ.symm (0, (h y).2) else D y
  have hD0 : ∀ y, (h y).1 = 0 → D' y = g σ₀ • κ.symm (0, (h y).2) := fun y hy => if_pos hy
  have hD1 : ∀ y, (h y).1 ≠ 0 → D' y = D y := fun y hy => if_neg hy
  have hD'ev : ∀ y ∈ O', D' =ᶠ[𝓝 y] D := fun y hy =>
    mem_of_superset (hO'o.mem_nhds hy) fun z hz => hD1 z ((hO'eq z).1 hz).2
  have hdev : ∀ y ∈ O \ P, ∃ e ∈ 𝓜, y ∈ e.source ∧ ∃ g : G, ∀ᶠ y' in 𝓝 y, D' y' = g • e y' := fun y hy => by
    obtain ⟨e, he, hye, g, hg⟩ := hD y ((hO'eq y).2 hy)
    exact ⟨e, he, hye, g, (hD'ev y ((hO'eq y).2 hy)).trans hg⟩
  have hDc : ContinuousOn D' O := by
    intro y hy
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hy0 : (h y).1 = 0
    swap
    · obtain ⟨e, -, hye, g, hg⟩ := hdev y ⟨hy, hy0⟩
      have hg' : D' =ᶠ[𝓝 y] fun y' => g • e y' := hg
      exact ((continuous_const_smul g).continuousAt.comp (e.continuousAt hye)).congr hg'.symm
    obtain ⟨hys, hyB⟩ := hOs y hy
    have hyz : (h y).2 ∈ Metric.ball z₀ ρ := ((hBmem (h y).1 (h y).2).1 hyB).2
    rw [ContinuousAt, hD0 y hy0]
    intro W hW
    have hh2 : Tendsto (fun y' => (h y').2) (𝓝 y) (𝓝 (h y).2) := continuous_snd.continuousAt.comp (h.continuousAt hys)
    have hh1 : Tendsto (fun y' => ‖(h y').1‖) (𝓝 y) (𝓝 0) := by
      have := (continuous_fst.norm.continuousAt (x := h y)).comp (h.continuousAt hys)
      rwa [ContinuousAt, Function.comp_apply, hy0, norm_zero] at this
    have hmain : ∀ σ ∈ t, {q : F × Z | g σ • κ.symm q ∈ W} ∈ 𝓝 ((0 : F), (h y).2) := fun σ hσ =>
      ((continuous_const_smul (g σ)).continuousAt.comp (κ.continuousAt_symm (hκ0 _ hyz))) (by
        show W ∈ 𝓝 (g σ • κ.symm (0, (h y).2)); rw [hindep σ hσ _ hyz]; exact hW)
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1 ((Filter.biInter_finset_mem t).2 hmain)
    have hb : Tendsto (fun y' => ‖(h y').1‖ * C) (𝓝 y) (𝓝 0) := by simpa using hh1.mul_const C
    show ∀ᶠ y' in 𝓝 y, D' y' ∈ W
    filter_upwards [hO.mem_nhds hy, hh2 (Metric.ball_mem_nhds _ hε), hb (gt_mem_nhds hε)] with y' h1 h2 h3
    have hW' : ∀ w : F, ‖w‖ < ε → ∀ σ ∈ t, g σ • κ.symm (w, (h y').2) ∈ W := fun w hw σ hσ =>
      mem_iInter₂.1 (hεW (show (w, (h y').2) ∈ Metric.ball ((0 : F), (h y).2) ε by
        rw [← ball_prod_same, mem_prod, mem_ball_zero_iff]; exact ⟨hw, h2⟩)) σ hσ
    by_cases hy'0 : (h y').1 = 0
    · rw [hD0 y' hy'0]; exact hW' 0 (by rwa [norm_zero]) σ₀ hσ₀
    · obtain ⟨τ, hτ⟩ := hdir _ hy'0
      obtain ⟨σ, hσ, hτσ⟩ := hcov τ
      obtain ⟨hy's, hy'B⟩ := hOs y' h1
      have hB' := (hBmem (h y').1 (h y').2).1 hy'B
      rw [hD1 y' hy'0]
      have h5 := hg σ hσ _ τ (h y').2 (norm_pos_iff.2 hy'0) hB'.1 hτσ hB'.2
      rw [← hτ, h.left_inv hy's] at h5
      rw [h5]
      refine hW' _ ?_ σ hσ
      rw [norm_smul, norm_norm]
      exact (mul_le_mul_of_nonneg_left (hC σ hσ τ hτσ) (norm_nonneg _)).trans_lt h3
  have h0 : ∀ y ∈ O, y ∉ support 𝓜 → (h y).1 = 0 := fun y hy hys => by
    by_contra hne
    exact hys (hO's ((hO'eq y).2 ⟨hy, hne⟩))
  have hκD : ∀ y ∈ O, (h y).1 = 0 → (g σ₀)⁻¹ • D' y ∈ κ.source ∧ κ ((g σ₀)⁻¹ • D' y) = (0, (h y).2) :=
    fun y hy hy0 => by
      have h1 := hκ0 _ ((hBmem (h y).1 (h y).2).1 (hOs y hy).2).2
      rw [hD0 y hy0, inv_smul_smul]; exact ⟨κ.map_target h1, κ.right_inv h1⟩
  refine mem_support_of_leaf h𝓜 hF (hO.mem_nhds hxO) hDc
    (exists_eventually_eq_smul_of_thin h𝓜 hO (T := P)
      (fun y hy N hN => thin_of_coordinates hE1 h (hOs y hy).1 hN) hDc hdev)
    ((Homeomorph.smul (g σ₀)⁻¹).toOpenPartialHomeomorph.trans κ) ?_ ?_ ?_
  · rw [OpenPartialHomeomorph.trans_source]
    exact ⟨trivial, (hκD x hxO hx0).1⟩
  · intro y hy hys _
    exact congrArg Prod.fst (hκD y hy (h0 y hy hys)).2
  · intro y hy z hz hyz
    have h1 := (hκD y hy.1 (h0 y hy.1 hy.2)).2
    rw [hyz, (hκD z hz.1 (h0 z hz.1 hz.2)).2] at h1
    refine h.injOn (hOs y hy.1).1 (hOs z hz.1).1 (Prod.ext ?_ (Prod.ext_iff.1 h1).2.symm)
    rw [h0 y hy.1 hy.2, h0 z hz.1 hz.2]

end Local

/-! ## 9. The developing map must extend: inversion -/

section Inversion

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {Z : Type*} [NormedAddCommGroup Z]
  [NormedSpace ℝ Z]

variable (F Z) in
/-- The inversion `(w, z) ↦ (w / |w|², z)` of `F × Z` without `{0} × Z`. -/
def inversionChart : OpenPartialHomeomorph (F × Z) (F × Z) where
  toFun q := ((‖q.1‖ ^ 2)⁻¹ • q.1, q.2)
  invFun q := ((‖q.1‖ ^ 2)⁻¹ • q.1, q.2)
  source := {q | q.1 ≠ 0}
  target := {q | q.1 ≠ 0}
  map_source' q hq := smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hq))) hq
  map_target' q hq := smul_ne_zero (inv_ne_zero (pow_ne_zero _ (norm_ne_zero_iff.2 hq))) hq
  left_inv' q hq := by
    have h : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
    refine Prod.ext ?_ rfl
    simp only [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
    rw [show ((((‖q.1‖ ^ 2)⁻¹ * ‖q.1‖) ^ 2)⁻¹ * (‖q.1‖ ^ 2)⁻¹) = 1 by field_simp, one_smul]
  right_inv' q hq := by
    have h : ‖q.1‖ ≠ 0 := norm_ne_zero_iff.2 hq
    refine Prod.ext ?_ rfl
    simp only [norm_smul, norm_inv, norm_pow, norm_norm, smul_smul]
    rw [show ((((‖q.1‖ ^ 2)⁻¹ * ‖q.1‖) ^ 2)⁻¹ * (‖q.1‖ ^ 2)⁻¹) = 1 by field_simp, one_smul]
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun q hq =>
    pow_ne_zero _ (norm_ne_zero_iff.2 hq)) (by fun_prop)).prodMk (by fun_prop)
  continuousOn_invFun := (ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun q hq =>
    pow_ne_zero _ (norm_ne_zero_iff.2 hq)) (by fun_prop)).prodMk (by fun_prop)

/-- **One chart outside the leaf.** Let `c` be a homeomorphism from `F × Z` without `{0} × Z` onto an open set
of `F × Z`, `dim F ≥ 2`. One and only one maximal atlas contains it. If a point `q` of the leaf is regular,
there is a homeomorphism from a ball around `q` onto an open set which is, outside the leaf, `c` followed by an
element of `G`. -/
theorem single_chart (hF : 1 < Module.rank ℝ F) {G : Type*} [Group G] [MulAction G (F × Z)]
    [ContinuousConstSMul G (F × Z)] [IsRigidAction G (F × Z)] {c : OpenPartialHomeomorph (F × Z) (F × Z)}
    (hc : c.source = {q | q.1 ≠ 0}) :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (F × Z) (F × Z)), IsMaximalAEAtlas G 𝓜 ∧ c ∈ 𝓜) ∧
      ∀ 𝓜 : Set (OpenPartialHomeomorph (F × Z) (F × Z)), IsMaximalAEAtlas G 𝓜 → c ∈ 𝓜 →
        {q | q.1 ≠ 0} ⊆ support 𝓜 ∧ ∀ q ∈ support 𝓜, ∃ ψ : OpenPartialHomeomorph (F × Z) (F × Z),
          ∃ r > 0, Metric.ball q r ⊆ ψ.source ∧ ∃ g : G, ∀ p ∈ Metric.ball q r, p.1 ≠ 0 → c p = g • ψ p := by
  have hP : IsSkeletal {q : F × Z | q.1 = 0} :=
    isSkeletal_of_locallyFlat (F := Z) (G := F) hF
      (isClosed_eq continuous_fst continuous_const) fun q _ =>
        ⟨(Homeomorph.prodComm F Z).toOpenPartialHomeomorph, trivial, fun y _ => Iff.rfl⟩
  have hA : IsGXAtlas G {c} := isGXAtlas_of_eventually fun e he e' he' x _ => by
    rw [mem_singleton_iff.1 he, mem_singleton_iff.1 he']
    exact ⟨1, Eventually.of_forall fun _ => (one_smul G _).symm⟩
  have hs : support {c} = {q : F × Z | q.1 = 0}ᶜ := by
    ext q; rw [mem_support]; simp [hc]
  have key := existsUnique_maximalAEAtlas_of_isSkeletal (G := G) hP hA hs
  simp only [singleton_subset_iff] at key
  refine ⟨key.1, fun 𝓜 h𝓜 hi => ⟨fun q hq => mem_support.2 ⟨_, hi, by rw [hc]; exact hq⟩, fun q hq => ?_⟩⟩
  obtain ⟨ψ, hψ, hqψ⟩ := mem_support.1 hq
  obtain ⟨r, hr, hrψ⟩ := Metric.mem_nhds_iff.1 (ψ.open_source.mem_nhds hqψ)
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := ψ) (F := c)
    ψ.open_source (fun z hz => ⟨ψ, hz, rfl⟩)
    (hP.locallyConnectedIn _ Metric.isOpen_ball (convex_ball q r).isPreconnected)
    (fun z hz => hrψ hz.1) fun z hz => h𝓜.1.1.eventually_smul_eq hψ hi (hrψ hz.1) (by rw [hc]; exact hz.2)
  exact ⟨ψ, r, hr, hrψ, g, fun p hp hp0 => hg p ⟨hp, hp0⟩⟩

/-- **A singular leaf of any codimension at least two, around which there is nothing to see.** On `F × Z`,
`dim F ≥ 2`, let the only chart be the inversion `(w, z) ↦ (w / |w|², z)`, defined outside the leaf `{0} × Z`. For every rigid
group `G`, all the points of the leaf are singular. If `dim F ≥ 3`, small neighbourhoods of these points,
without the leaf, are simply connected (`GX.isSimplyConnected_ball_diff_leaf`), and one injective developing
map is defined on them: it has no limit on the leaf. -/
theorem inversion_support (hF : 1 < Module.rank ℝ F) {G : Type*} [Group G] [MulAction G (F × Z)]
    [ContinuousConstSMul G (F × Z)] [IsRigidAction G (F × Z)] :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (F × Z) (F × Z)), IsMaximalAEAtlas G 𝓜 ∧ inversionChart F Z ∈ 𝓜) ∧
      ∀ 𝓜 : Set (OpenPartialHomeomorph (F × Z) (F × Z)), IsMaximalAEAtlas G 𝓜 → inversionChart F Z ∈ 𝓜 →
        support 𝓜 = {q | q.1 ≠ 0} := by
  have key := single_chart (G := G) hF (c := inversionChart F Z) rfl
  refine ⟨key.1, fun 𝓜 h𝓜 hi => Subset.antisymm (fun q hq hq0 => ?_) (key.2 𝓜 h𝓜 hi).1⟩
  obtain ⟨ψ, r, hr, hrψ, g, hg⟩ := (key.2 𝓜 h𝓜 hi).2 q hq
  haveI : Nontrivial F := (rank_pos_iff_nontrivial (R := ℝ)).1 (lt_trans (by norm_num) hF)
  obtain ⟨v, hv⟩ := exists_ne (0 : F)
  have hnv : 0 < ‖v‖ := norm_pos_iff.2 hv
  -- along `(t v, z)`, `t → 0⁺`, the inversion tends to infinity
  have hγ : Tendsto (fun t : ℝ => ((t • v, q.2) : F × Z)) (𝓝[>] 0) (𝓝 q) := by
    have h1 : Continuous fun t : ℝ => ((t • v, q.2) : F × Z) := by fun_prop
    have h2 := (h1.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    have h3 : ((0 : ℝ) • v, q.2) = q := Prod.ext (by rw [zero_smul]; exact hq0.symm) rfl
    rwa [h3] at h2
  have hlim : Tendsto (fun t : ℝ => inversionChart F Z (t • v, q.2)) (𝓝[>] 0) (𝓝 (g • ψ q)) := by
    refine Tendsto.congr' ?_ ((((continuous_const_smul g).continuousAt.comp
      (ψ.continuousAt (hrψ (Metric.mem_ball_self hr)))).tendsto).comp hγ)
    filter_upwards [hγ (Metric.ball_mem_nhds q hr), self_mem_nhdsWithin] with t ht ht'
    exact (hg _ ht (smul_ne_zero (ne_of_gt ht') hv)).symm
  have hn : Tendsto (fun t : ℝ => ‖(inversionChart F Z (t • v, q.2)).1‖) (𝓝[>] 0) atTop := by
    refine Tendsto.congr' (f₁ := fun t : ℝ => ‖v‖⁻¹ * t⁻¹) ?_
      (Tendsto.const_mul_atTop (inv_pos.2 hnv) tendsto_inv_nhdsGT_zero)
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : 0 < t := ht
    show _ = ‖(‖t • v‖ ^ 2)⁻¹ • t • v‖
    rw [norm_smul, norm_inv, norm_pow, norm_norm, norm_smul, Real.norm_of_nonneg ht0.le]
    field_simp
  exact not_tendsto_nhds_of_tendsto_atTop hn _ ((continuous_fst.norm.tendsto _).comp hlim)

/-- The function `max (-a) (min a s)`. -/
def symClamp (a s : ℝ) : ℝ := max (-a) (min a s)

/-- For `r > 0`, `z ↦ z - max (-1) (min 1 z) / (1 + r)` is a bijection of `ℝ`, with an explicit inverse. -/
theorem symClamp_left {r : ℝ} (hr : 0 < r) (z : ℝ) :
    (z - symClamp 1 z / (1 + r)) + symClamp (1 / (1 + r)) ((z - symClamp 1 z / (1 + r)) / r) = z := by
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 / (1 + r) := by positivity
  unfold symClamp
  rcases le_total z 1 with h | h
  · rcases le_total (-1) z with h' | h'
    · have e1 : max (-1) (min 1 z) = z := by rw [min_eq_right h, max_eq_right h']
      have e2 : (z - z / (1 + r)) / r = z / (1 + r) := by field_simp; ring
      rw [e1, e2, min_eq_right (by gcongr), max_eq_right (by rw [← neg_div]; gcongr)]; ring
    · have e1 : max (-1) (min 1 z) = -1 := by rw [min_eq_right h, max_eq_left h']
      have e2 : (z - -1 / (1 + r)) / r ≤ -(1 / (1 + r)) := by
        rw [div_le_iff₀ hr]
        have : -(1 / (1 + r)) * r = -1 + 1 / (1 + r) := by field_simp; ring
        rw [this, neg_div]; linarith
      rw [e1, max_eq_left ((min_le_right _ _).trans e2)]; ring
  · have e1 : max (-1) (min 1 z) = 1 := by rw [min_eq_left h, max_eq_right (by norm_num)]
    have e2 : 1 / (1 + r) ≤ (z - 1 / (1 + r)) / r := by
      rw [le_div_iff₀ hr]
      have : 1 / (1 + r) * r = 1 - 1 / (1 + r) := by field_simp; ring
      rw [this]; linarith
    rw [e1, min_eq_left e2, max_eq_right (by linarith)]; ring

theorem symClamp_right {r : ℝ} (hr : 0 < r) (z : ℝ) :
    (z + symClamp (1 / (1 + r)) (z / r)) - symClamp 1 (z + symClamp (1 / (1 + r)) (z / r)) / (1 + r) = z := by
  have h1 : 0 < 1 + r := by linarith
  have h2 : 0 < 1 / (1 + r) := by positivity
  have h3 : 1 / (1 + r) + 1 / (1 + r) * r = 1 := by field_simp
  unfold symClamp
  rcases le_total (z / r) (1 / (1 + r)) with h | h
  · rcases le_total (-(1 / (1 + r))) (z / r) with h' | h'
    · have e1 : max (-(1 / (1 + r))) (min (1 / (1 + r)) (z / r)) = z / r := by
        rw [min_eq_right h, max_eq_right h']
      have e2 : z + z / r = z / r * (1 + r) := by field_simp; ring
      have e3 : z / r * (1 + r) ≤ 1 := by rwa [← le_div_iff₀ h1]
      have e4 : -1 ≤ z / r * (1 + r) := by rwa [← div_le_iff₀ h1, neg_div]
      rw [e1, e2, min_eq_right e3, max_eq_right e4, mul_div_assoc, div_self h1.ne', mul_one, ← e2]; ring
    · have e1 : max (-(1 / (1 + r))) (min (1 / (1 + r)) (z / r)) = -(1 / (1 + r)) := by
        rw [min_eq_right h, max_eq_left h']
      have e2 : z + -(1 / (1 + r)) ≤ -1 := by
        rw [div_le_iff₀ hr] at h'; linarith
      rw [e1, max_eq_left ((min_le_right _ _).trans e2)]; ring
  · have e1 : max (-(1 / (1 + r))) (min (1 / (1 + r)) (z / r)) = 1 / (1 + r) := by
      rw [min_eq_left h, max_eq_right (by linarith)]
    have e2 : 1 ≤ z + 1 / (1 + r) := by
      rw [le_div_iff₀ hr] at h; linarith
    rw [e1, min_eq_left e2, max_eq_right (by norm_num)]; ring

variable (F) in
/-- The map `(w, z) ↦ (w, z - max (-1) (min 1 z) / (1 + |w|))` of `F × ℝ`. It sends the segment
`{0} × [-1, 1]` to one point, and is a homeomorphism of the complement of the leaf `{0} × ℝ`. -/
def collapse (q : F × ℝ) : F × ℝ := (q.1, q.2 - symClamp 1 q.2 / (1 + ‖q.1‖))

omit [NormedSpace ℝ F] in
theorem continuous_collapse : Continuous (collapse F) := by
  unfold collapse symClamp
  exact continuous_fst.prodMk (continuous_snd.sub (Continuous.div (by fun_prop) (by fun_prop)
    fun q => by positivity))

variable (F) in
/-- The map `GX.collapse` outside the leaf. -/
def collapseChart : OpenPartialHomeomorph (F × ℝ) (F × ℝ) where
  toFun := collapse F
  invFun q := (q.1, q.2 + symClamp (1 / (1 + ‖q.1‖)) (q.2 / ‖q.1‖))
  source := {q | q.1 ≠ 0}
  target := {q | q.1 ≠ 0}
  map_source' _ hq := hq
  map_target' _ hq := hq
  left_inv' q hq := Prod.ext rfl (symClamp_left (norm_pos_iff.2 hq) q.2)
  right_inv' q hq := Prod.ext rfl (symClamp_right (norm_pos_iff.2 hq) q.2)
  open_source := isOpen_ne_fun continuous_fst continuous_const
  open_target := isOpen_ne_fun continuous_fst continuous_const
  continuousOn_toFun := continuous_collapse.continuousOn
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun q : F × ℝ => q.2 / ‖q.1‖) {q | q.1 ≠ 0} :=
      ContinuousOn.div (by fun_prop) (by fun_prop) fun q hq => norm_ne_zero_iff.2 hq
    have h2 : Continuous fun q : F × ℝ => 1 / (1 + ‖q.1‖) :=
      Continuous.div (by fun_prop) (by fun_prop) fun q => by positivity
    unfold symClamp
    exact continuousOn_fst.prodMk (continuousOn_snd.add
      (ContinuousOn.sup h2.neg.continuousOn (ContinuousOn.inf h2.continuousOn h1)))

/-- **The developing map must be injective on the singular set.** On `F × ℝ`, `dim F ≥ 2`, let the only chart be
`GX.collapse`, outside the leaf `{0} × ℝ`. It extends continuously to the leaf, and sends it into itself; but
the points of `{0} × ]-1, 1[` are singular. -/
theorem collapse_singular (hF : 1 < Module.rank ℝ F) {G : Type*} [Group G] [MulAction G (F × ℝ)]
    [ContinuousConstSMul G (F × ℝ)] [IsRigidAction G (F × ℝ)] :
    (∃! 𝓜 : Set (OpenPartialHomeomorph (F × ℝ) (F × ℝ)), IsMaximalAEAtlas G 𝓜 ∧ collapseChart F ∈ 𝓜) ∧
      ∀ 𝓜 : Set (OpenPartialHomeomorph (F × ℝ) (F × ℝ)), IsMaximalAEAtlas G 𝓜 → collapseChart F ∈ 𝓜 →
        {q | q.1 ≠ 0} ⊆ support 𝓜 ∧ ∀ z ∈ Ioo (-1 : ℝ) 1, ((0 : F), z) ∉ support 𝓜 := by
  have key := single_chart (G := G) hF (c := collapseChart F) rfl
  refine ⟨key.1, fun 𝓜 h𝓜 hi => ⟨(key.2 𝓜 h𝓜 hi).1, fun z hz hs => ?_⟩⟩
  obtain ⟨ψ, r, hr, hrψ, g, hg⟩ := (key.2 𝓜 h𝓜 hi).2 _ hs
  have hP : IsSkeletal {q : F × ℝ | q.1 = 0} :=
    isSkeletal_of_locallyFlat (F := ℝ) (G := F) hF
      (isClosed_eq continuous_fst continuous_const) fun q _ =>
        ⟨(Homeomorph.prodComm F ℝ).toOpenPartialHomeomorph, trivial, fun y _ => Iff.rfl⟩
  set B := Metric.ball ((0 : F), z) r
  have heq : EqOn (collapse F) (fun p => g • ψ p) B :=
    (show EqOn (collapse F) (fun p => g • ψ p) (B ∩ {q : F × ℝ | q.1 = 0}ᶜ) from
      fun p hp => hg p hp.1 hp.2).of_subset_closure continuous_collapse.continuousOn
      ((ψ.continuousOn.mono hrψ).const_smul g) inter_subset_left
      fun p hp => Metric.isOpen_ball.inter_closure ⟨hp, hP.dense p⟩
  have hc : ∀ s ∈ Ioo (-1 : ℝ) 1, collapse F (0, s) = (0, 0) := fun s hs => by
    unfold collapse symClamp
    rw [min_eq_right hs.2.le, max_eq_right hs.1.le]
    simp
  set ε := min (r / 2) ((1 - z) / 2)
  have hε : 0 < ε := lt_min (by linarith) (by linarith [hz.2])
  have hz' : z + ε ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [hz.1], by linarith [min_le_right (r / 2) ((1 - z) / 2), hz.2]⟩
  have hB : ((0 : F), z + ε) ∈ B := by
    show _ ∈ Metric.ball ((0 : F), z) r
    rw [← ball_prod_same, mem_prod]
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq]
    simp only [add_sub_cancel_left, abs_of_pos hε]
    linarith [min_le_left (r / 2) ((1 - z) / 2)]
  have h1 : g • ψ ((0 : F), z + ε) = g • ψ (0, z) := by
    exact (heq hB).symm.trans (((hc _ hz').trans (hc _ hz).symm).trans (heq (Metric.mem_ball_self hr)))
  have h2 := congrArg Prod.snd (ψ.injOn (hrψ hB) (hrψ (Metric.mem_ball_self hr)) (smul_left_cancel g h1))
  simp only at h2
  linarith

end Inversion

/-! ## 10. The developing map must be defined: the quotient by `±1` -/

section Antipodal

/-- **The image of a fixed point is singular.** Let the subgroup `Γ` of `G` act freely on a portly set of `X`. For
a structure of singular manifold on `Γ\X` for which the projection is a morphism, the image of a point fixed by an
element `γ ≠ 1` of `Γ` is singular. -/
theorem orbitMk_notMem_support {G X : Type*} [TopologicalSpace X] [Group G] [MulAction G X]
    [ContinuousConstSMul G X] [LocallyConnectedSpace X] [T2Space X] [IsRigidAction G X] (Γ : Subgroup G)
    {U : Set X} (hU : IsPortly U) (hfree : ∀ x ∈ U, ∀ γ : Γ, γ • x = x → γ = 1)
    {B : Set (OpenPartialHomeomorph (Orbits Γ X) X)} (hB : IsMaximalAEAtlas G B)
    (hπ : IsAEMorphismOf G ((gxGroupoid G X).maximalAtlas X) B (orbitMk Γ)) {x : X} {γ : Γ} (hγ : γ ≠ 1)
    (hx : γ • x = x) : orbitMk Γ x ∉ support B := by
  intro hs
  obtain ⟨ψ, hψ, hxψ⟩ := mem_support.1 hs
  obtain ⟨hc, R, hR, hreg⟩ := (isAEMorphismOf_iff hB.1).1 hπ
  obtain ⟨W, hWψ, hWo, hxW, hWc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance x _
    (hc.continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds hxψ))
  have hid : OpenPartialHomeomorph.refl X ∈ (gxGroupoid G X).maximalAtlas X :=
    StructureGroupoid.subset_maximalAtlas _ (by simp [atlas, ChartedSpace.atlas])
  obtain ⟨g, hg⟩ := exists_smul_eq_on_of_isLocalHomeomorphOn (G := G) (f := (id : X → X))
    (F := fun y => ψ (orbitMk Γ y)) isOpen_univ
    (fun z _ => ⟨OpenPartialHomeomorph.refl X, trivial, rfl⟩)
    (hR.locallyConnectedIn W hWo hWc.isPreconnected) (subset_univ _) fun z hz =>
      hreg.exists_smul_eq z hz.2 _ hid ψ hψ trivial (hWψ hz.1)
  have hcl : W ⊆ closure (W ∩ R) := fun z hz => hWo.inter_closure ⟨hz, hR.dense z⟩
  have heq : EqOn (fun y => ψ (orbitMk Γ y)) (fun y => g • y) W :=
    (show EqOn (fun y => ψ (orbitMk Γ y)) (fun y => g • y) (W ∩ R) from hg).of_subset_closure
      (ψ.continuousOn.comp hc.continuousOn fun y hy => hWψ hy)
      (continuous_const_smul g).continuousOn inter_subset_left hcl
  have hγc : Continuous fun y : X => γ • y := continuous_const_smul (γ : G)
  obtain ⟨y, ⟨hyW, hyW'⟩, hyU⟩ := hU.dense.inter_open_nonempty (W ∩ (fun y : X => γ • y) ⁻¹' W)
    (hWo.inter (hWo.preimage hγc)) ⟨x, hxW, by rw [mem_preimage, hx]; exact hxW⟩
  have h1 : g • (γ • y) = g • y := by
    exact (heq hyW').symm.trans ((congrArg ψ (orbitMk_smul γ y)).trans (heq hyW))
  exact hγ (hfree y hyU γ (smul_left_cancel g h1))

/-- **A cone over a projective space.** Let `E` be a normed space with `dim E ≥ 2`, and let the group `{1, -1}`
act on `E`. The quotient has a structure of singular manifold for which the projection is a morphism (there is
only one, `GX.quotient_finite_model_analytical`). The image of `0` is singular, and it is the only singular point.
For `dim E = 3`, the directions around it form a projective plane, and not a sphere. -/
theorem antipodal_quotient {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (hE : 1 < Module.rank ℝ E) :
    ∃ (_ : ContinuousConstSMul ℤˣ E) (_ : IsRigidAction ℤˣ E)
      (B : Set (OpenPartialHomeomorph (Orbits (⊤ : Subgroup ℤˣ) E) E)), IsMaximalAEAtlas ℤˣ B ∧
      IsAEMorphismOf ℤˣ ((gxGroupoid ℤˣ E).maximalAtlas E) B (orbitMk (⊤ : Subgroup ℤˣ)) ∧
      (∀ w : E, orbitMk (⊤ : Subgroup ℤˣ) w ∈ support B ↔ w ≠ 0) := by
  haveI : Nontrivial E := (rank_pos_iff_nontrivial (R := ℝ)).1 (lt_trans (by norm_num) hE)
  have hneg : ∀ w : E, (-1 : ℤˣ) • w = -w := fun w => by simp [Units.smul_def]
  have hfr : ∀ w : E, w ≠ 0 → ∀ u : ℤˣ, u • w = w → u = 1 := fun w hw u hu => by
    rcases Int.units_eq_one_or u with h | h
    · exact h
    · rw [h, hneg] at hu
      refine absurd ?_ hw
      have h2 : (2 : ℝ) • w = 0 := by rw [two_smul]; nth_rewrite 1 [← hu]; exact neg_add_cancel w
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
  have hc : ContinuousConstSMul ℤˣ E := ⟨fun u => by
    rcases Int.units_eq_one_or u with h | h
    · simp only [h, one_smul]; exact continuous_id
    · simp only [h, hneg]; exact continuous_neg⟩
  have hP : IsPortly ({0}ᶜ : Set E) := isSkeletal_of_countable hE (countable_singleton (0 : E))
    isClosed_singleton
  have hr : IsRigidAction ℤˣ E := ⟨fun {g h U} hU hne heq p => by
    obtain ⟨q, hq, hq0⟩ := hP.dense.inter_open_nonempty U hU hne
    have h1 : (h⁻¹ * g) • q = q := by
      rw [mul_smul, show g • q = h • q from heq hq, inv_smul_smul]
    have h2 := hfr q hq0 _ h1
    rw [inv_mul_eq_one.1 h2]⟩
  have hfree : ∀ x ∈ ({0}ᶜ : Set E), ∀ γ : (⊤ : Subgroup ℤˣ), γ • x = x → γ = 1 := fun x hx γ h =>
    Subtype.ext (hfr x hx γ h)
  obtain ⟨B, ⟨hB, hπ⟩, -⟩ := (quotient_finite_model_analytical (⊤ : Subgroup ℤˣ) hP hfree).1
  refine ⟨hc, hr, B, hB, hπ, fun w => ⟨fun h hw => ?_, fun hw => ?_⟩⟩
  · subst hw
    exact orbitMk_notMem_support (⊤ : Subgroup ℤˣ) hP hfree hB hπ
      (γ := ⟨-1, trivial⟩) (fun h => by simpa using congrArg Subtype.val h) (smul_zero _) h
  · have hsup : w ∈ support ((gxGroupoid ℤˣ E).maximalAtlas E) := by
      rw [support_maximalAtlas]; trivial
    refine hπ.mem_support_of_isLocalHomeomorphOn isMaximalAEAtlas_maximalAtlas.1 hB hsup ?_
    refine isLocalHomeomorphOn_orbitMk (IsProperlyDiscontinuous.of_finite).exists_nhds ?_
    rintro x rfl
    exact hfree x hw

end Antipodal

/-! ## 11. An instance of the hypotheses -/

section Instance

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Z : Type*}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- **All the hypotheses at once.** On `F × Z`, `dim F ≥ 3`, let the only chart be the identity outside the
leaf `{0} × Z`. The hypotheses of `GX.mem_support_of_cone` hold at each point of the leaf, with `Φ` the
identity: nothing is singular. -/
theorem support_eq_univ_of_leaf_removed (hF : 2 < Module.rank ℝ F) {G : Type*} [Group G]
    [MulAction G (F × Z)] [ContinuousConstSMul G (F × Z)] [IsRigidAction G (F × Z)]
    {𝓜 : Set (OpenPartialHomeomorph (F × Z) (F × Z))} (h𝓜 : IsMaximalAEAtlas G 𝓜)
    (hi : (OpenPartialHomeomorph.refl (F × Z)).restrOpen {q | q.1 ≠ 0}
      (isOpen_ne_fun continuous_fst continuous_const) ∈ 𝓜) : support 𝓜 = univ := by
  haveI : ProperSpace F := FiniteDimensional.proper_real F
  haveI : ProperSpace Z := FiniteDimensional.proper_real Z
  refine eq_univ_of_forall fun q => ?_
  by_cases hq : q.1 = 0
  · exact mem_support_of_cone (lt_trans (by norm_num) hF) h𝓜 hF (OpenPartialHomeomorph.refl _) trivial hq
      (OpenPartialHomeomorph.refl _) trivial continuous_id rfl (Eventually.of_forall fun y hy =>
        ⟨_, hi, ⟨trivial, hy⟩, 1, Eventually.of_forall fun z => (one_smul G _).symm⟩)
  · exact mem_support.2 ⟨_, hi, trivial, hq⟩

end Instance

end GX
