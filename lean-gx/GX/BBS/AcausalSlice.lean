import GX.BBS.SurgeryCorollary

/-!
# BBS § 7.2 with an acausal slice, not a Cauchy surface: cylindrical neighbourhoods, and the corollary

Target `T-bbs-s7-acausal-slice` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N70 § 3); `l.` is a line of
`papers/bbs/legacy/labeled/colI_v1.tex`. 0 `sorry`, standard axioms only.

* **`bbscor:hs_sphere_lemma_surgery_key_spacetime`** — `colI_v1.tex:3042` — `surgery_corollary_of_isAcausal`, in the
  readings of DEC-331, DEC-335, DEC-337, DEC-389.

The row
`bbsrem:itemize_spacelike_slice_through` (l.3031) is marked in `GX/Lorentz/SmoothSlices.lean`, for a Cauchy surface; here is its first
sentence for more slices.

> If a spacelike slice through $p$ exists then cylindrical neighborhoods form a fundamental family of neighborhoods.
> (l.3035–3036)
>
> […] let us fix a point $p$ on it and suppose that a spacelike slice through $p$ exists. There is a cylindrical
> neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the interaction point $p_0$ in $e(\Sigma)$ such that
> $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. (l.3045–3050)

## Main declarations

* `nhds_hasBasis_isSmoothCylindrical`: the first sentence. `S₀` is closed, edgeless and acausal, not asked to be smooth nor
  Cauchy; its points are regular or on particles; `M` may have other lines, SCOPE (c). The slices are `C^∞` off the lines.
  `nhds_hasBasis_isSmoothCylindrical_of_isParticleStructure`: the same for a particle structure, `M` Hausdorff;
  `nhds_hasBasis_isSmoothCylindrical_of_isSpacelikeSurface`: with the printed notions.
* `surgery_corollary_of_isAcausal`, `surgery_corollary_of_isSpacelikeSurface`: the corollary, in the first and the last form.
* `exists_isSlabFor_of_isAcausal`: with the slab `M'` between the slices, `closure M' ⊆ O` for a given open `O ⊇ S₀`.
  Nothing is said of a retraction of `M` on it. `exists_flat_isSlabFor_of_isAcausal`: flat tubes at a particle.
* Cauchy surfaces are a case: `isEdgeless_of_isTopCauchySurfaceFor`,
  `nhds_hasBasis_isSmoothCylindrical_of_isTopCauchySurfaceFor` (rough), `nhds_hasBasis_isSmoothCylindrical_of_isCauchySurfaceFor`
  (other lines off it, `C^∞` slices, where `GX.CylindricalRetract` has `C¹` ones).
* Acausal and achronal: `isAchronal_of_isAcausal` with `exists_ne_mem_of_regularOrParticle` (an acausal edgeless set is
  achronal), `isAcausal_of_isAchronal` (an achronal space-like surface is acausal, in a particle structure).
* `isSided_of_isEdgeless`: an acausal edgeless set, rough or not, has `I^∓` as sides; `isEdgeless_of_isSided`, the converse.
* « Closed and space-like » is not enough: `isCylindricalWith_false` (`p ≪ y ≪ p` for every `y`), `isSurgeryPair_false`;
  `adsQuadric_instance`: `AdS₃` itself, homeomorphic to `(𝕊¹ × ℝ) × ℝ`, with a closed `C^∞` space-like disc, where no point
  has a cylindrical neighbourhood of any type.
* `cut_instance`: `ℝ × HypPlaneCone θ` less a half-line, homeomorphic to `S₀ × ℝ`, `p` on the particle, no Cauchy surface:
  all the hypotheses at once. `cut_instance_smooth`, `cut_instance_rough`: `S₀` smooth, or not space-like of record.

## The proof

Let `W` be the open set of the points regular or on particles that are in `I⁻_W(S₀) ∪ S₀ ∪ I⁺_W(S₀)` (`exists_opens_sided`).
In `W` the sides of `S₀` fill, and this is all that `GX.CauchySmoothing.exists_smoothing` asks; the surface obtained is made to
pass through `p` (`exists_smooth_flat_of_isSided`), then pushed off (`exists_slab_of_isSided`), all of it in an `O` whose closure
in `M` is in `W`. The clauses go from `W` to `M` because `I^±(p)`, taken in `M`, is the same on the closure of the slab: the set
`B` of what is between `S₀` and `S₊` is closed in `M`, and a causal curve of `M` that stays
on or above `S₀` is in `B` just before each of its points in `B`; so if it ends in `B` it is in `B`, hence in `W`, all along
(`region_spec`, `lt_sub_of_lt`). That `S₀` is acausal in `M`, not only in `W`, is used in `mem_of_mem_Jplus`.

## Hypothesis checklist

| the paper | here |
|---|---|
| `M` a singular (AdS) spacetime (l.3020, l.3044) | ⚠ `T3Space M`, `SecondCountableTopology M`, any structure at `κ = −1` with a Causality `C` of record; for a particle structure `T2Space M`. The slice crosses no line but particles |
| `M` homeomorphic to `S × ℝ` | ⚠ read: `T ≃ₜ S₀`, `T` is the printed `S` (DEC-292); `M ≃ₜ T × ℝ` is not used |
| a space-like slice through `p` | ⚠ read: closed, edgeless (l.2368), acausal in `M`; weakened: no smoothness; not a Cauchy surface |
| `p`, the particle, `Σ` | ✓ as in `GX.SurgeryCorollary.surgery_corollary_smooth` |
| cylindrical | ✓ the definition of record with `C^∞` slices |

## SCOPE (disclosed)

* (a) « Acausal » is added to « space-like slice » (a Cauchy surface, which the author means, is acausal: DEC-389 (a)); with « closed and space-like » alone the sentence is false:
  `adsQuadric_instance`, where `M ≃ₜ (𝕊¹ × ℝ) × ℝ` and the slice is a disc. For a closed space-like slice homeomorphic to
  the `S` of `M ≃ₜ S × ℝ` nothing is refuted. That example has no particle; for the corollary only `isSurgeryPair_false`
  is here.
* (b) The slices `S₋`, `S₊` are not said to be acausal in `M`, nor Cauchy when `S₀` is: for that,
  `GX.SmoothSlices` and `surgery_corollary_smooth`.
* (c) A `C` with `C.toPrecausality = A.precausality` is a hypothesis; it exists for particle structures
  (`adsParticleCausality`). By hand there is none when `M` has a line of degree `≥ 4` (l.543), `I⁺` of a point not being
  open there: such an `M` is not covered, even with this line off the slice. No instance is given with a line that is
  not a particle.
* (d) Second countability is asked of `M`; it is not studied whether it is enough for `S₀`.
* (e) Not here: the second sentence of the remark (l.3038).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin, through the
strict imports (DEC-33). First proofs, for a `C^∞` slice of a particle structure: `campaign/T-bbs-s7-surgery-cor/AUDIT-2.json`.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.SmoothGraph
open GX.CauchySmoothing GX.CauchyTrap GX.CylindricalCaps GX.CylindricalBasis GX.CylindricalRetract
open GX.SmoothSlices GX.RadialGraph GX.GraphReplace

namespace GX.AcausalSlice

/-! ## 1. Acausal edgeless sets, rough or not -/

section Rough

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S : Set M} {x : M}

/-- `x ≪_V y` is one time-like curve of record inside `V`. -/
theorem curveJoin_of_lt (hC : C.toPrecausality = A.precausality) {V : Opens M} {x y : M}
    (h : C.lt V x y) : CurveJoin (A.IsCurve (KLt (-1))) V x y :=
  (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_klt _) (isLocTrans_klt_neg (by norm_num))).1
    ((lt_iff_of_toPrecausality hC V x y).1 h)

/-- **An edgeless set is met by every short vertical segment near each of its points**, in a static chart. -/
theorem exists_mem_vertical {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {a : X} {ν : X → ℝ} {w₀ : EuclideanSpace ℝ (Fin 2)}
    (hchart : IsStaticChart A e a ν w₀) (hC : C.toPrecausality = A.precausality) (hS : A.IsEdgeless S)
    (hxS : x ∈ S) (hxe : x ∈ e.source) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ r > 0, ball (e x) r ⊆ e.target ∧ (∀ q ∈ ball (e x) r, e.symm q ∈ N) ∧
      ∀ y ∈ ball (e x).2 r, ∃ t, (t, y) ∈ ball (e x) r ∧ e.symm (t, y) ∈ S := by
  obtain ⟨U, hU, hE⟩ := hS.2 x hxS
  set V : Opens M := ⟨interior U ∩ interior N, isOpen_interior.inter isOpen_interior⟩ with hV
  have hxV : x ∈ V := ⟨mem_interior_iff_mem_nhds.2 hU, mem_interior_iff_mem_nhds.2 hN⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (e.isOpen_inter_preimage_symm V.isOpen) (e x)
    ⟨e.map_source hxe, by rw [mem_preimage, e.left_inv hxe]; exact hxV⟩
  set c := e x with hc
  obtain ⟨r, hr, hrε⟩ : ∃ r, 0 < r ∧ 3 * r = ε := ⟨ε / 3, by linarith, by ring⟩
  have hsub : ball c r ⊆ ball c ε := ball_subset_ball (by linarith)
  have hcx : e.symm c = x := e.left_inv hxe
  have hrel : ∀ p ∈ ball c r, ∀ q ∈ ball c r, dist p.2 q.2 < q.1 - p.1 → C.lt V (e.symm p) (e.symm q) := by
    intro p hp q hq
    have hp' := (mem_ball_prod.1 hp).1
    have hq' := (mem_ball_prod.1 hq).1
    have hb : ∀ z ∈ ball p (2 * r), z ∈ ball c ε := fun z hz => by
      have := dist_triangle z p c
      rw [mem_ball] at hz hp ⊢; linarith
    refine (rel_of_ball (hchart.iso C hC) (δ := 2 * r) (fun z hz => (hball (hb z hz)).1)
      (fun z hz => (hball (hb z hz)).2) ?_).2
    linarith [(abs_lt.1 hp').1, (abs_lt.1 hq').2]
  refine ⟨r, hr, hsub.trans fun q hq => (hball hq).1, fun q hq => interior_subset (hball (hsub hq)).2.2,
    fun y hy => ?_⟩
  have h0 := dist_nonneg (x := y) (y := c.2)
  have hy' := mem_ball.1 hy
  have hlo : (c.1 - (r + dist y c.2) / 2, y) ∈ ball c r := mem_ball_prod.2
    ⟨by simp only [sub_sub_cancel_left, abs_neg]; rw [abs_of_pos (by linarith)]; linarith, hy⟩
  have hhi : (c.1 + (r + dist y c.2) / 2, y) ∈ ball c r := mem_ball_prod.2
    ⟨by simp only [add_sub_cancel_left]; rw [abs_of_pos (by linarith)]; linarith, hy⟩
  have hlt : c.1 - (r + dist y c.2) / 2 < c.1 + (r + dist y c.2) / 2 := by linarith
  have hb := fun t (ht : t ∈ Icc (c.1 - (r + dist y c.2) / 2) (c.1 + (r + dist y c.2) / 2)) =>
    GX.SlicePushOff.mem_ball_of_between hlo hhi ht
  have l1 := hrel _ hlo c (mem_ball_self hr) (by simp only; linarith)
  have l2 := hrel c (mem_ball_self hr) _ hhi (by simp only; rw [dist_comm]; linarith)
  rw [hcx] at l1 l2
  obtain ⟨β, hβ, hβV, b0, b1⟩ := curveJoin_of_lt hC l1
  obtain ⟨γ, hγ, hγV, g0, g1⟩ := curveJoin_of_lt hC l2
  have hcv := hchart.vert y _ _ hlt fun τ hτ => (hball (hsub (hb τ hτ))).1
  have hm : ∀ s ∈ Icc (0 : ℝ) 1, c.1 - (r + dist y c.2) / 2 + (c.1 + (r + dist y c.2) / 2 -
      (c.1 - (r + dist y c.2) / 2)) * s ∈ Icc (c.1 - (r + dist y c.2) / 2) (c.1 + (r + dist y c.2) / 2) :=
    fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  obtain ⟨s, hs, hsS⟩ := hE _ (hcv.mono fun _ _ h => KLt.kle h)
    (fun s hs => interior_subset (hball (hsub (hb _ (hm s hs)))).2.1)
    ⟨β, hβ, fun s hs => interior_subset (hβV s hs).1, by simp only [b0, mul_zero, add_zero], b1⟩
    ⟨γ, hγ, fun s hs => interior_subset (hγV s hs).1, g0, by simp only [g1, mul_one, add_sub_cancel]⟩
  exact ⟨_, hb _ (hm s hs), hsS⟩

/-- **An edgeless set has no isolated point**, `A` a particle structure. -/
theorem exists_ne_mem_of_isEdgeless (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hS : A.IsEdgeless S) (hxS : x ∈ S) {N : Set M} (hN : N ∈ 𝓝 x) : ∃ s ∈ S, s ∈ N ∧ s ≠ x := by
  obtain ⟨X, _, _, e, a, ν, w₀, hxe, hchart, H, -⟩ : ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (a : X) (ν : X → ℝ) (w₀ : EuclideanSpace ℝ (Fin 2)), x ∈ e.source ∧
        IsStaticChart A e a ν w₀ ∧ ∃ H : X ≃ₜ ℂ, True := by
    by_cases hs : x ∈ A.sing
    · obtain ⟨α, hα, e, hxe, -, hchart, -⟩ := exists_isStaticChart_singular hA hs
      exact ⟨_, _, _, e, _, _, _, hxe, hchart, SphHemiCone.polarHomeo, trivial⟩
    · obtain ⟨e, ν, w₀, hxe, hchart, -⟩ := exists_isStaticChart_regular hs
      obtain ⟨H, -⟩ := isPolarAt_adsHemi (e x).2
      exact ⟨_, _, _, e, _, _, _, hxe, hchart, H, trivial⟩
  obtain ⟨r, hr, ht, hrN, hv⟩ := exists_mem_vertical hchart hC hS hxS hxe hN
  haveI : (𝓝[≠] (e x).2).NeBot := by
    have h1 : (𝓝[≠] (H (e x).2)).NeBot := inferInstance
    rw [← mem_closure_iff_nhdsWithin_neBot] at h1 ⊢
    have : H ⁻¹' {H (e x).2}ᶜ = {(e x).2}ᶜ := by ext y; simp
    rw [← this, ← H.preimage_closure]; exact h1
  obtain ⟨y, hy, hne⟩ := Filter.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds (e x).2 hr)) (self_mem_nhdsWithin (a := (e x).2) (s := {(e x).2}ᶜ)))
  obtain ⟨t, h1, h2⟩ := hv y hy
  refine ⟨_, h2, hrN _ h1, fun h => hne ?_⟩
  have := congrArg (fun z => (e z).2) h
  simp only [e.right_inv (ht h1)] at this
  exact this

/-- **Acausal implies achronal**, if `S` has no isolated point. -/
theorem isAchronal_of_isAcausal (hac : C.IsAcausal S)
    (hiso : ∀ x ∈ S, ∀ N ∈ 𝓝 x, ∃ s ∈ S, s ∈ N ∧ s ≠ x) : C.IsAchronal S := by
  intro x hx y hy hxy
  obtain rfl := hac x hx y hy (C.le_of_lt hxy)
  obtain ⟨s, hs, hsN, hne⟩ := hiso x hx _ ((C.isOpen_lt_right ⊤ x).mem_nhds hxy)
  exact hne (hac x hx s hs (C.le_of_lt hsN)).symm

/-- **An acausal edgeless set, rough or not, has its chronological past and future as sides**: `M` a `T1` space
with a particle structure at κ = −1. -/
theorem isSided_of_isEdgeless [T1Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hS : A.IsEdgeless S) (hac : C.IsAcausal S) :
    IsSided C S (C.Iminus ⊤ S) (C.Iplus ⊤ S) := by
  have hach := isAchronal_of_isAcausal hac fun x hx N hN => exists_ne_mem_of_isEdgeless hA hC hS hx hN
  have harc := causallyArcConnected hC
  have hpu := pushUp_particle hA hC
  have hloc : ∀ x ∈ S, C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S ∈ 𝓝 x ∧ x ∈ closure (C.Iminus ⊤ S) ∧
      x ∈ closure (C.Iplus ⊤ S) := by
    intro x hxS
    obtain ⟨X, _, _, _, e, ν, w₀, -, hxe, hchart, -⟩ := exists_chart_capCentre hA x
    refine ⟨?_, ?_⟩
    · obtain ⟨r, hr, ht, -, hv⟩ := exists_mem_vertical hchart hC hS hxS hxe univ_mem
      filter_upwards [(e.isOpen_inter_preimage (isOpen_ball (x := e x) (ε := r))).mem_nhds
        ⟨hxe, mem_ball_self hr⟩] with z hz
      obtain ⟨t, h1, h2⟩ := hv (e z).2 (mem_ball_prod.1 hz.2).2
      have e0 : e.symm ((e z).1, (e z).2) = z := e.left_inv hz.1
      rcases lt_trichotomy (e z).1 t with h | h | h
      · refine Or.inl (Or.inl ⟨_, h2, ?_⟩)
        have := lt_of_vertical hchart hC (e z).2 h fun τ hτ =>
          ht (GX.SlicePushOff.mem_ball_of_between hz.2 h1 hτ)
        rwa [e0] at this
      · exact Or.inl (Or.inr (by rwa [← h, e0] at h2))
      · refine Or.inr ⟨_, h2, ?_⟩
        have := lt_of_vertical hchart hC (e z).2 h fun τ hτ =>
          ht (GX.SlicePushOff.mem_ball_of_between h1 hz.2 hτ)
        rwa [e0] at this
    have key : ∀ N ∈ 𝓝 x, (∃ z ∈ N, C.lt ⊤ z x) ∧ ∃ z ∈ N, C.lt ⊤ x z := by
      intro N hN
      obtain ⟨r, hr, ht, hrN, -⟩ := exists_mem_vertical hchart hC hS hxS hxe hN
      have e0 : e.symm ((e x).1, (e x).2) = x := e.left_inv hxe
      have m : ∀ σ : ℝ, |σ| < r → ((e x).1 + σ, (e x).2) ∈ ball (e x) r := fun σ hσ =>
        mem_ball_prod.2 ⟨by simpa using hσ, mem_ball_self hr⟩
      have m0 : ((e x).1, (e x).2) ∈ ball (e x) r := mem_ball_self hr
      have m1 := m (-(r / 2)) (by rw [abs_neg, abs_of_pos (by linarith)]; linarith)
      have m2 := m (r / 2) (by rw [abs_of_pos (by linarith)]; linarith)
      refine ⟨⟨_, hrN _ m1, ?_⟩, _, hrN _ m2, ?_⟩
      · have := lt_of_vertical hchart hC (e x).2 (by linarith : (e x).1 + -(r / 2) < (e x).1) fun τ hτ =>
          ht (GX.SlicePushOff.mem_ball_of_between m1 m0 hτ)
        rwa [e0] at this
      · have := lt_of_vertical hchart hC (e x).2 (by linarith : (e x).1 < (e x).1 + r / 2) fun τ hτ =>
          ht (GX.SlicePushOff.mem_ball_of_between m0 m2 hτ)
        rwa [e0] at this
    constructor <;> rw [mem_closure_iff_nhds] <;> intro N hN
    · obtain ⟨z, hz, h⟩ := (key N hN).1
      exact ⟨z, hz, x, hxS, h⟩
    · obtain ⟨z, hz, h⟩ := (key N hN).2
      exact ⟨z, hz, x, hxS, h⟩
  have hW : IsOpen (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ((hx | hx) | hx)
    · exact mem_of_superset (C.isOpen_Iminus.mem_nhds hx) fun _ h => Or.inl (Or.inl h)
    · exact (hloc x hx).1
    · exact mem_of_superset (C.isOpen_Iplus.mem_nhds hx) fun _ h => Or.inr h
  have hW' : IsOpen (C.dual.Iminus ⊤ S ∪ S ∪ C.dual.Iplus ⊤ S) := by
    convert hW using 1
    ext z
    simp only [mem_union]
    show (z ∈ C.Iplus ⊤ S ∨ z ∈ S) ∨ z ∈ C.Iminus ⊤ S ↔ _
    tauto
  refine ⟨C.isOpen_Iminus, C.isOpen_Iplus, hW, ?_, ?_, ?_, fun x hx => (hloc x hx).2.1,
    fun x hx => (hloc x hx).2.2, fun a b hab ha => future_clause harc hpu hac hach hW hab ha,
    fun a b hab hb => ?_⟩
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ hz => hach z hz s hs hzs
  · exact disjoint_left.2 fun z hz ⟨s, hs, hsz⟩ => hach s hs z hz hsz
  · exact disjoint_left.2 fun z ⟨s, hs, hzs⟩ ⟨s', hs', hsz⟩ => hach s' hs' s hs (C.lt_trans hsz hzs)
  · exact future_clause (C := C.dual) (Causal.Causality.dual_causallyArcConnectedOn.2 harc)
      (Causal.Causality.dual_pushUp.2 hpu) (fun x hx y hy h => (hac y hy x hx h).symm)
      (fun x hx y hy h => hach y hy x hx h) hW' hab hb

/-- **A surface with sides is edgeless.** -/
theorem isEdgeless_of_isSided (hC : C.toPrecausality = A.precausality) {P F : Set M} (hs : IsSided C S P F) :
    A.IsEdgeless S := by
  refine ⟨(hs.isAcausal_record hC).isAchronal.isLocallyAchronal, fun x hx =>
    ⟨P ∪ S ∪ F, hs.isOpen_union.mem_nhds (Or.inl (Or.inr hx)), fun γ hγ hγU h0 h1 => ?_⟩⟩
  have hP : γ 0 ∈ P := by
    obtain ⟨β, hβ, hβU, b0, b1⟩ := h0
    refine hs.mem_past_of_lt (b := x) ?_ (Or.inl hx)
    exact (lt_iff_of_toPrecausality hC ⊤ _ _).2 (.single ⟨β, hβ, fun _ _ => trivial, b0, b1⟩)
  have hF : γ 1 ∈ F := by
    obtain ⟨β, hβ, hβU, b0, b1⟩ := h1
    refine hs.mem_future_of_lt (a := x) ?_ (Or.inl hx)
    exact (lt_iff_of_toPrecausality hC ⊤ _ _).2 (.single ⟨β, hβ, fun _ _ => trivial, b0, b1⟩)
  by_contra hno
  push Not at hno
  obtain ⟨_, ⟨u, -, rfl⟩, h1, h2⟩ := (isPreconnected_Icc.image γ hγ.1) P F hs.isOpen_past hs.isOpen_future (by
      rintro _ ⟨u, hu, rfl⟩
      rcases hγU u hu with (h | h) | h
      exacts [Or.inl h, absurd h (hno u hu), Or.inr h])
    ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩, hP⟩ ⟨_, ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩, hF⟩
  exact disjoint_left.1 hs.disjoint h1 h2

/-- Acausal for the curves of record is acausal for `≤`, any singular structure. -/
theorem isAcausal_of_record (hC : C.toPrecausality = A.precausality) (h : A.IsAcausal S) : C.IsAcausal S := by
  intro x hx y hy hxy
  obtain ⟨γ, hγ, -, h0, h1⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle _)
    (isLocTrans_kle_neg (by norm_num))).1 ((le_iff_of_toPrecausality hC ⊤ x y).1 hxy)
  by_contra hne
  exact h γ hγ (fun _ _ => trivial) (h0 ▸ hx) (h1 ▸ hy) ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hne
    (h0.symm.trans (e.symm.trans h1))⟩

section Restrict

variable {W : Opens M}

/-- « Edgeless » passes to an open set that contains the surface. -/
theorem isEdgeless_restrict (hSW : S ⊆ W) (hS : A.IsEdgeless S) (hne : Nonempty W) :
    (A.restrictOpens W).IsEdgeless (Subtype.val ⁻¹' S) := by
  set ψ := W.openPartialHomeomorphSubtypeCoe hne
  have htgt : ψ.symm.source = W := W.openPartialHomeomorphSubtypeCoe_target hne
  have hψ : A.IsIso (A.restrictOpens W) ψ.symm := (A.isIso_restrictOpens_incl W hne).symm
  have himg : ψ.symm '' S = Subtype.val ⁻¹' S := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      show (ψ (ψ.symm q) : M) ∈ S
      rw [ψ.right_inv (show q ∈ ψ.symm.source by rw [htgt]; exact hSW hq)]; exact hq
    · intro hz
      refine ⟨z, hz, ?_⟩
      show ψ.symm (ψ z) = z
      exact ψ.left_inv (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)
  rw [← himg]
  exact hψ.isEdgeless_image (by rw [htgt]; exact hSW) hS

/-- The part of an edgeless set in an open set is edgeless. -/
theorem isEdgeless_inter (hS : A.IsEdgeless S) (W : Opens M) : A.IsEdgeless (S ∩ W) := by
  refine ⟨hS.1.mono_set inter_subset_left, fun x hx => ?_⟩
  obtain ⟨U, hU, hE⟩ := hS.2 x hx.1
  refine ⟨U ∩ W, inter_mem hU (W.isOpen.mem_nhds hx.2), ?_⟩
  rintro γ hγ hγU ⟨β, hβ, hβU, b⟩ ⟨δ, hδ, hδU, d⟩
  obtain ⟨s, hs, hsS⟩ := hE γ hγ (fun s hs => (hγU s hs).1) ⟨β, hβ, fun s hs => (hβU s hs).1, b⟩
    ⟨δ, hδ, fun s hs => (hδU s hs).1, d⟩
  exact ⟨s, hs, hsS, (hγU s hs).2⟩

/-- **A space-like surface that is achronal is acausal**: for a closed, edgeless, locally acausal set « acausal »
and « achronal » are the same, `A` a particle structure (`isAchronal_of_isAcausal` is the converse). -/
theorem isAcausal_of_isAchronal [T1Space M] (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hS : A.IsEdgeless S) (hloc : A.IsLocallyAcausal S) (hach : C.IsAchronal S) : C.IsAcausal S := by
  intro x hx y hy hxy
  by_contra hne
  obtain ⟨U, hU, hUac⟩ := hloc x hx
  let W : Opens M := ⟨interior U, isOpen_interior⟩
  have hxW : x ∈ W := mem_interior_iff_mem_nhds.2 hU
  have hC' := toPrecausality_restrict_toSubtype (A := A) (U := W) hC
  have hac' : (sub C W).IsAcausal (Subtype.val ⁻¹' (S ∩ W)) := by
    intro a ha b hb hab
    obtain ⟨γ, hγ, hγW, h0, h1⟩ := (GX.CauchyPrinted.transGen_curveJoin_iff_all (isKInvariant_kle _)
      (isLocTrans_kle_neg (by norm_num))).1 ((le_iff_of_toPrecausality hC W a b).1 (sub_le_iff.1 hab))
    by_contra hn
    exact hUac γ hγ (fun s hs => interior_subset (hγW s hs)) (h0 ▸ ⟨interior_subset a.2, ha.1⟩)
      (h1 ▸ ⟨interior_subset b.2, hb.1⟩) ⟨1, ⟨zero_le_one, le_rfl⟩, fun e => hn
        (Subtype.ext (h0.symm.trans (e.symm.trans h1)))⟩
  have hs := isSided_of_isEdgeless (hA.restrictOpens (U := W)) hC'
    (isEdgeless_restrict inter_subset_right (isEdgeless_inter hS W) ⟨⟨x, hxW⟩⟩) hac'
  obtain ⟨b, hby, s, hs, hsb⟩ := exists_leave (causallyArcConnected hC) inter_subset_right hs
    (fun z ⟨s, hs, h⟩ => ⟨s, hs, C.lt_mono le_top (sub_lt_iff.1 h)⟩) ⟨hx, hxW⟩ hxy fun e => hne e.symm
  exact hach s hs.1 y hy ((pushUp_particle hA hC).lt_of_lt_of_le hsb hby)

end Restrict

end Rough

/-! ## 2. A rough sided surface that fills `M`: a smooth one through the same point -/

section Smooth

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {S P F O : Set M} {p : M}

/-- **A smooth surface through the same point, flat near it, close to a rough one**: `S` closed, with sides `P`,
`F` that fill `M`, rough or not, Cauchy or not; `e` a static chart at `p ∈ S`; `O ⊇ S` open. `H(S)` is smooth, with
the sides `H(P)`, `H(F)`, contains `p`, is `{t = t(p)}` near `p`, and what is between `S` and `H(S)` is in `O`. -/
theorem exists_smooth_flat_of_isSided [T2Space M] [SecondCountableTopology M] {X : Type} [MetricSpace X]
    [Causal.GeodesicSpace X] [LocallyCompactSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin 2)} (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S) (hpS : p ∈ S) (hpe : p ∈ e.source)
    (hchart : IsStaticChart A e (e p).2 ν w₀) {ρc : ℝ} (hρc : 0 < ρc) (hcap : IsCapCentre A e ν w₀ (e p).2 ρc)
    (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ (H : M ≃ₜ M) (ρ : ℝ), IsSmoothSpacelikeSurface A (H '' S) ∧ IsSided C (H '' S) (H '' P) (H '' F) ∧
      H '' P ∪ H '' S ∪ H '' F = univ ∧ (S ∪ F) ∩ (H '' S ∪ H '' P) ⊆ O ∧ (S ∪ P) ∩ (H '' S ∪ H '' F) ⊆ O ∧
      p ∈ H '' S ∧ (∀ z, H z ∈ A.sing ↔ z ∈ A.sing) ∧ IsGraphAt e (H '' S) p (fun _ => (e p).1) ρ := by
  have hiso := hchart.iso C hC
  obtain ⟨f, ρ₀, hg⟩ := exists_isGraphAt_of_isSided hs hiso hpe hpS
  have hfa : (e p).1 = f (e p).2 := fst_eq hg hpe hpS
  have hO' : e.target ∩ e.symm ⁻¹' O ∈ 𝓝 (e p) := by
    refine (e.isOpen_inter_preimage_symm hO).mem_nhds ⟨e.map_source hpe, ?_⟩
    rw [mem_preimage, e.left_inv hpe]; exact hSO hpS
  obtain ⟨σ, hσ, hσO⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨rc, hrc, hcpt⟩ := Metric.exists_isCompact_closedBall (e p).2
  obtain ⟨R, hR, h1, h2, h3, h4⟩ : ∃ R > 0, R < ρ₀ ∧ 3 * R < σ ∧ R ≤ rc ∧ R ≤ ρc := by
    have hm : 0 < min (min ρ₀ σ) (min rc ρc) := lt_min (lt_min hg.1 hσ) (lt_min hrc hρc)
    refine ⟨min (min ρ₀ σ) (min rc ρc) / 4, by linarith, ?_, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
  have hKR : IsCompact (closedBall (e p).2 R) := hcpt.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall h3)
  have ht3 : ball (e p) (3 * R) ⊆ e.target := fun q hq => (hσO (ball_subset_ball h2.le hq)).1
  have htar : ball (e p) R ⊆ e.target := (ball_subset_ball (by linarith)).trans ht3
  have hsubρ : closedBall (e p).2 R ⊆ ball (e p).2 ρ₀ := closedBall_subset_ball h1
  obtain ⟨τ, k, ε, hτ, hτR, hk, hε, hfε, hF⟩ := GX.SmoothSlices.exists_params hR h1 hKR hg.2.2.2
  rw [← hfa] at hfε hF
  have hcolumn : ∀ y ∈ closedBall (e p).2 R, ∀ t ∈ Icc (f y) (f y + ε), (t, y) ∈ ball (e p) (3 * R) :=
    fun y hy t ht => by
      have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y hy])
      refine mem_ball_iff.2 ⟨?_, mem_ball.2 ((mem_closedBall.1 hy).trans_lt (by linarith))⟩
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [ht.1, ht.2]
  have hfS : ∀ y ∈ closedBall (e p).2 R, e.symm (f y, y) ∈ S := fun y hy => by
    refine (hg.2.2.1 _ (mem_ball_iff.2 ⟨?_, hsubρ hy⟩)).2 rfl
    rw [mem_ball, Real.dist_eq]; linarith [hfε y hy]
  set L : Set M := e.symm '' ((fun y => (f y + ε, y)) '' closedBall (e p).2 R) with hL
  have hLc : IsCompact L := by
    have hfc : ContinuousOn f (closedBall (e p).2 R) := (lipschitz_of_strict hg.2.2.2).mono hsubρ
    refine (hKR.image_of_continuousOn ((hfc.add continuousOn_const).prodMk continuousOn_id)).image_of_continuousOn
      (e.continuousOn_symm.mono ?_)
    rintro _ ⟨y, hy, rfl⟩
    exact ht3 (hcolumn y hy (f y + ε) ⟨by linarith, le_rfl⟩)
  have hLF : L ⊆ F := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact hs.mem_future_of_lt (lt_vertical hiso y (by linarith) fun t ht => ht3 (hcolumn y hy t ht))
      (Or.inl (hfS y hy))
  -- the smoothing, above `S`, below what is out of `O`
  have hPc : Pᶜ = S ∪ F := (GX.CylindricalRetract.compl_eq hs hu).symm
  have hZF : Oᶜ ∩ Pᶜ ⊆ F := fun z hz => (hPc.subset hz.2).resolve_left fun h => hz.1 (hSO h)
  obtain ⟨K₁, γ, ℓ, φ, H₁, hH, hsp, hZH, hlt, hsing⟩ := exists_smoothing hA hC hs hu hcl ⟨p, hpS⟩
    ((hO.isClosed_compl.inter hs.isOpen_past.isClosed_compl).union hLc.isClosed) (union_subset hZF hLF)
  have hs₂ := hH.sided
  have hu₂ : H₁ '' P ∪ H₁ '' S ∪ H₁ '' F = univ := by rw [hH.image_union, hu]
  obtain ⟨F', hF1, hF2, hF3⟩ := exists_graph_of_isSided hs₂ hchart hC (c := e p) (r := R) ht3
    (fun q _ => hu₂ ▸ mem_univ _) (lo := f) (hi := fun y => f y + ε)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.1], hs₂.mem_past_of_lt (hlt _ (hfS y (ball_subset_closedBall hy)))
          (Or.inl ⟨_, hfS y (ball_subset_closedBall hy), rfl⟩)⟩)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.2], hZH (Or.inr ⟨_, ⟨y, ball_subset_closedBall hy, rfl⟩, rfl⟩)⟩)
    (fun y _ => by linarith)
  obtain ⟨hoff, hflat⟩ := hF F' fun y hy => ⟨(hF2 y hy).1.le, (hF2 y hy).2.le⟩
  have hNR : closedBall (e p).2 (R / 2) ⊆ ball (e p).2 R := closedBall_subset_ball (by linarith)
  obtain ⟨h, K, hKc, hKs, hKid, hhs, -, hsm, hsd, hun, hpm, hG⟩ := exists_flat_of_graph hC hchart hs₂ hsp
    hpe (R := R) (fun G g1 g2 g3 y hy hr => hcap G g1 g2 g3 y (hy.trans_le h4) hr) htar hF1 hF3
    (hKR.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))) hτ hτR hk
    (fun y hy => by
      have := abs_lt.1 (show |f y - (e p).1| < R - ε by
        linarith [hfε y (ball_subset_closedBall (hNR hy))])
      have := hF2 y (hNR hy)
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]) hoff hflat
  have himg : ∀ T : Set M, H₁.trans h '' T = h '' (H₁ '' T) := fun T => by rw [image_image]; rfl
  have hKO : K ⊆ O := fun z hz => by
    have := (hσO (ball_subset_ball (by linarith : R ≤ σ) (hKs hz).2)).2
    rwa [mem_preimage, e.left_inv (hKs hz).1] at this
  refine ⟨H₁.trans h, τ / 2, ?_⟩
  rw [himg, himg, himg]
  refine ⟨hsm, hsd, by rw [hun, hu₂], ?_, ?_, hpm, fun z => (hhs _).trans (hsing z), hG⟩
  · rintro z ⟨hz, hz'⟩
    by_cases hzK : z ∈ K
    · exact hKO hzK
    rw [mem_union, mem_image_iff_of_notMem hKid hzK, mem_image_iff_of_notMem hKid hzK] at hz'
    by_contra hzO
    have := hZH (Or.inl ⟨hzO, hPc ▸ hz⟩)
    exact hz'.elim (fun h => disjoint_left.1 hs₂.disjoint_future h this) fun h =>
      disjoint_left.1 hs₂.disjoint h this
  · rintro z ⟨hz, hz'⟩
    by_cases hzK : z ∈ K
    · exact hKO hzK
    rw [mem_union, mem_image_iff_of_notMem hKid hzK, mem_image_iff_of_notMem hKid hzK] at hz'
    have hzF : z ∈ F := by
      rcases hz' with ⟨s, hs', rfl⟩ | h
      · exact hs.mem_future_of_lt (hlt s hs') (Or.inl hs')
      · exact hH.image_future_subset h
    exact (hz.elim (fun h => disjoint_left.1 hs.disjoint_future h hzF) fun h =>
      disjoint_left.1 hs.disjoint h hzF).elim

end Smooth

/-! ## 3. The region between two surfaces, and the relation of `M` read in an open set -/

section Region

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F S' P' F' Sm Sp O : Set M}

/-- **The region between `S` and the upper face of a slab about `S'`**: closed, and a causal curve that ends in it
and stays on or above `S` was in it just before. -/
theorem region_spec (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hs' : IsSided C S' P' F')
    (hu' : P' ∪ S' ∪ F' = univ) (h₀ : (S ∪ F) ∩ (S' ∪ P') ⊆ O) (hsp : IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp))
    (hΩ : IsOpen (C.Iminus ⊤ S' ∪ S' ∪ C.Iplus ⊤ S')) (hSpΩ : Sp ⊆ C.Iminus ⊤ S' ∪ S' ∪ C.Iplus ⊤ S')
    (hSm : Sm ⊆ P') (hmid : S' ⊆ C.Iplus ⊤ Sm) (hcl : closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O)
    (hfr : frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp) :
    ∃ B : Set M, IsClosed B ∧ B ⊆ O ∧ (S ∪ F) ∩ closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ B ∧
      ∀ w ∈ B, ∀ᶠ w' in 𝓝 w, C.le ⊤ w' w → w' ∈ S ∪ F → w' ∈ B := by
  set Q := C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp with hQ
  have hQo : IsOpen Q := C.isOpen_Iplus.inter C.isOpen_Iminus
  have hSpQ : Sp ⊆ closure Q := fun z hz => frontier_subset_closure (hfr ▸ Or.inr hz)
  refine ⟨(S ∪ F) ∩ ((S' ∪ P') ∪ closure Q), ?_, ?_, fun z hz => ⟨hz.1, Or.inr hz.2⟩, ?_⟩
  · refine IsClosed.inter ?_ (IsClosed.union ?_ isClosed_closure)
    · rw [GX.CylindricalRetract.compl_eq hs hu]; exact hs.isOpen_past.isClosed_compl
    · rw [union_comm, GX.CylindricalRetract.compl_eq' hs' hu']; exact hs'.isOpen_future.isClosed_compl
  · rintro z ⟨h1, h2 | h2⟩
    exacts [h₀ ⟨h1, h2⟩, hcl h2]
  · rintro w ⟨-, hw⟩
    have low : w ∈ S' ∪ P' → ∀ᶠ w' in 𝓝 w, C.le ⊤ w' w → w' ∈ S ∪ F → w' ∈ (S ∪ F) ∩ ((S' ∪ P') ∪ closure Q) :=
      fun h => Eventually.of_forall fun w' hle hw' => ⟨hw', Or.inl (hs'.le_mem_past hle h)⟩
    rcases hw with hw | hw
    · exact low hw
    by_cases hwQ : w ∈ Q
    · filter_upwards [hQo.mem_nhds hwQ] with w' h _ hw'
      exact ⟨hw', Or.inr (subset_closure h)⟩
    have hwf : w ∈ Sm ∪ Sp := hfr ▸ hQo.frontier_eq ▸ ⟨hw, hwQ⟩
    rcases hwf with hwm | hwp
    · exact low (Or.inr (hSm hwm))
    · filter_upwards [hΩ.mem_nhds (hSpΩ hwp)] with w' h hle hw'
      refine ⟨hw', ?_⟩
      rcases h with (h | h) | ⟨s, hs1, hs2⟩
      · obtain ⟨s, hs1, hs2⟩ := h
        exact Or.inl (Or.inr (hs'.mem_past_of_lt hs2 (Or.inl hs1)))
      · exact Or.inl (Or.inl h)
      · rcases hsp.le_mem_past hle (Or.inl hwp) with h | h
        · exact Or.inr (hSpQ h)
        · obtain ⟨m, hm, hms⟩ := hmid hs1
          exact Or.inr (subset_closure ⟨⟨m, hm, C.lt_trans hms hs2⟩, h⟩)

variable {W : Opens M}

/-- **A time-like relation of `M` between points of `W` holds in `W`**: `E` a future set of `M`, `x ∈ E`; `y` in a set
`B ⊆ W` closed in `M` such that a causal curve in `E` that ends in `B` was in it just before. -/
theorem lt_sub_of_lt (hC : C.CausallyArcConnected) {E : Set M} (hE : ∀ a b, C.le ⊤ a b → a ∈ E → b ∈ E)
    {B : Set W} (hBc : IsClosed ((Subtype.val : W → M) '' B))
    (hB : ∀ w ∈ B, ∀ᶠ w' in 𝓝 w, (sub C W).le ⊤ w' w → (w' : M) ∈ E → w' ∈ B) {x y : W} (hx : (x : M) ∈ E)
    (hy : y ∈ B) (hxy : C.lt ⊤ x y) : (sub C W).lt ⊤ x y := by
  obtain ⟨c, hc, hc0, hc1⟩ := (hC ⊤ le_rfl (x : M) y).2.1 hxy
  have hcl := hc.causalCurveOn
  have hcc : ContinuousOn c (Icc 0 1) := Causal.CurveOn.continuousOn C.isRelFamily_le hcl
  have hcE : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ E := fun t ht => hE _ _ (hc0 ▸ hcl.le_of_le le_rfl ht.1 ht.2) hx
  have key : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ (Subtype.val : W → M) '' B := by
    by_contra hno
    push Not at hno
    obtain ⟨t₀, ht₀, hn₀⟩ := hno
    set D : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ c t ∉ (Subtype.val : W → M) '' B} with hD
    have hbdd : BddAbove D := ⟨1, fun t ht => ht.1.2⟩
    have hD0 : D.Nonempty := ⟨t₀, ht₀, hn₀⟩
    set s := sSup D with hs
    have hs01 : s ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans (le_csSup hbdd ⟨ht₀, hn₀⟩), csSup_le hD0 fun t ht => ht.1.2⟩
    have hafter : ∀ t ∈ Ioc s 1, c t ∈ (Subtype.val : W → M) '' B := fun t ht => by
      by_contra h
      exact not_le.2 ht.1 (le_csSup hbdd ⟨⟨hs01.1.trans ht.1.le, ht.2⟩, h⟩)
    have hsB : c s ∈ (Subtype.val : W → M) '' B := by
      rcases hs01.2.eq_or_lt with e | e
      · rw [e, hc1]; exact ⟨y, hy, rfl⟩
      · have : ContinuousWithinAt c (Ioc s 1) s := (hcc s hs01).mono fun t ht =>
          ⟨hs01.1.trans ht.1.le, ht.2⟩
        exact hBc.closure_eq ▸ this.mem_closure (by rw [closure_Ioc e.ne]; exact ⟨le_rfl, e.le⟩) hafter
    obtain ⟨w, hw, hws⟩ := hsB
    have hn := hB w hw
    rw [nhds_subtype_eq_comap, eventually_comap] at hn
    have hnW : ∀ᶠ z in 𝓝 (c s), z ∈ W ∧ ∀ a : W, (a : M) = z → (sub C W).le ⊤ a w → (a : M) ∈ E → a ∈ B := by
      have h1 : ∀ᶠ z in 𝓝 (w : M), z ∈ W := W.isOpen.mem_nhds w.2
      rw [← hws]; exact h1.and hn
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcc s hs01 hnW)
    obtain ⟨t, htD, hts⟩ := exists_lt_of_lt_csSup hD0 (show s - δ < s by linarith)
    have htle : t ≤ s := le_csSup hbdd htD
    have hmem : ∀ u ∈ Icc t s, c u ∈ W ∧ ∀ a : W, (a : M) = c u → (sub C W).le ⊤ a w → (a : M) ∈ E → a ∈ B :=
      fun u hu => hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hu.1, hu.2],
        htD.1.1.trans hu.1, hu.2.trans hs01.2⟩
    obtain ⟨htW, hta⟩ := hmem t ⟨le_rfl, htle⟩
    refine htD.2 ⟨⟨c t, htW⟩, hta _ rfl ?_ (hcE t htD.1), rfl⟩
    rw [sub_le_iff, hws]
    have hr : C.CausalCurveOn W c t s := hcl.restrict htD.1.1 hs01.2 le_top fun u hu => (hmem u hu).1
    exact hr.le_of_le le_rfl htle le_rfl
  have hr : C.ChronalCurveOn W c 0 1 := hc.restrict le_rfl le_rfl le_top fun t ht => by
    obtain ⟨w, -, hw⟩ := key t ht; rw [← hw]; exact w.2
  have := hr.lt_of_lt le_rfl zero_lt_one le_rfl
  rw [hc0, hc1] at this
  exact sub_lt_iff.2 this

/-- **What of `W` is on or above `S₀` in `M` is so in `W`**: `S₀` acausal in `M`, without isolated points. -/
theorem mem_of_mem_Jplus {S₀ : Set M} (hac : C.IsAcausal S₀)
    (hiso : ∀ x ∈ S₀, ∀ N ∈ 𝓝 x, ∃ s ∈ S₀, s ∈ N ∧ s ≠ x)
    (hu : (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) =
      univ) {w : W} (hw : (w : M) ∈ C.Jplus ⊤ S₀) :
    w ∈ Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) := by
  rcases (hu ▸ mem_univ w : w ∈ (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪ _) with (h | h) | h
  · obtain ⟨s, hs, hsw⟩ := hw
    obtain ⟨s₁, hs₁, h₁⟩ := h
    have h₁' : C.lt ⊤ w s₁ := C.lt_mono le_top (sub_lt_iff.1 h₁)
    obtain ⟨s₂, hs₂, h₂, hne⟩ := hiso s₁ hs₁ _ ((C.isOpen_lt_right ⊤ (w : M)).mem_nhds h₁')
    exact absurd ((hac s hs s₂ hs₂ (C.le_trans hsw (C.le_of_lt h₂))).symm.trans
      (hac s hs s₁ hs₁ (C.le_trans hsw (C.le_of_lt h₁')))) hne
  · exact Or.inl h
  · exact Or.inr h

end Region

/-! ## 4. The slab and the cylindrical neighbourhood, when the sides fill `M` -/

section Core

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {S P F S' P' F' Sm Sp O N : Set M} {p : M}

/-- `Q` and what is between it and the part of `E` below it is in a closed set `B ⊆ O`: a causal curve that stays
in `E` and ends in `B` was in `B` just before. -/
def HasRegion (C : Causal.Causality M) (E Q O : Set M) : Prop :=
  ∃ B : Set M, IsClosed B ∧ B ⊆ O ∧ E ∩ closure Q ⊆ B ∧ ∀ w ∈ B, ∀ᶠ w' in 𝓝 w, C.le ⊤ w' w → w' ∈ E → w' ∈ B

/-- The two regions of a slab about a surface `S'` close to `S`. -/
theorem hasRegion_of_slab (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hs' : IsSided C S' P' F')
    (hu' : P' ∪ S' ∪ F' = univ) (h₀ : (S ∪ F) ∩ (S' ∪ P') ⊆ O) (h₁ : (S ∪ P) ∩ (S' ∪ F') ⊆ O)
    (h : IsSmoothSlab A C S' O Sm Sp) :
    HasRegion C (S ∪ F) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      HasRegion C.dual (S ∪ P) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O := by
  have sw : ∀ {X Y Z : Set M}, X ∪ Y ∪ Z = Z ∪ Y ∪ X := fun {X Y Z} => by
    ext; simp only [mem_union]; tauto
  have hmid : ∀ s ∈ S', s ∈ C.Iplus ⊤ Sm ∧ s ∈ C.Iminus ⊤ Sp := fun s hs => h.mid_subset hs
  have hΩm : Sm ⊆ C.Iminus ⊤ S' ∪ S' ∪ C.Iplus ⊤ S' := h.union_past ▸ fun z hz => Or.inl (Or.inr hz)
  have hΩp : Sp ⊆ C.Iminus ⊤ S' ∪ S' ∪ C.Iplus ⊤ S' := h.union_future ▸ fun z hz => Or.inl (Or.inr hz)
  have hΩo : IsOpen (C.Iminus ⊤ S' ∪ S' ∪ C.Iplus ⊤ S') := h.union_past ▸ h.sided_past.isOpen_union
  have hm : Sm ⊆ P' := fun z hz => by
    rcases hΩm hz with (⟨s, hs1, hs2⟩ | h') | ⟨s, hs1, hs2⟩
    · exact hs'.mem_past_of_lt hs2 (Or.inl hs1)
    · obtain ⟨m, hm, hmz⟩ := (hmid z h').1
      exact absurd hmz (h.sided_past.isAchronal m hm z hz)
    · obtain ⟨m, hm, hms⟩ := (hmid s hs1).1
      exact absurd (C.lt_trans hms hs2) (h.sided_past.isAchronal m hm z hz)
  have hp : Sp ⊆ F' := fun z hz => by
    rcases hΩp hz with (⟨s, hs1, hs2⟩ | h') | ⟨s, hs1, hs2⟩
    · obtain ⟨m, hm, hms⟩ := (hmid s hs1).2
      exact absurd (C.lt_trans hs2 hms) (h.sided_future.isAchronal z hz m hm)
    · obtain ⟨m, hm, hmz⟩ := (hmid z h').2
      exact absurd hmz (h.sided_future.isAchronal z hz m hm)
    · exact hs'.mem_future_of_lt hs2 (Or.inl hs1)
  refine ⟨region_spec hs hu hs' hu' h₀ h.sided_future hΩo hΩp hm (fun s hs => (hmid s hs).1) h.closure_subset
    h.frontier_eq, ?_⟩
  have hQ : C.dual.Iplus ⊤ Sp ∩ C.dual.Iminus ⊤ Sm = C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp := inter_comm _ _
  have := region_spec (C := C.dual) (Sm := Sp) (Sp := Sm) (O := O) hs.dual (sw.trans hu) hs'.dual (sw.trans hu')
    h₁ h.sided_past.dual (by convert hΩo using 1; exact sw) (hΩm.trans sw.subset) hp (fun s hs => (hmid s hs).2)
    (by rw [hQ]; exact h.closure_subset) (by rw [hQ, h.frontier_eq, union_comm])
  rwa [hQ] at this

/-- The chart tube is in the slab between its two slices. -/
theorem chartTube_subset_slab {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {f : X → ℝ} {ρ r ε : ℝ}
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) (hpe : p ∈ e.source) (hp : p ∈ S)
    (hg : IsGraphAt e S p f ρ) (hSS : IsSlicePair A C T e p f ρ ε Sm Sp) (hsz : IsTubeSize f (e p).2 ρ r ε) :
    chartTube e f (e p).2 r ε ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp := by
  rintro z ⟨hz, hzt⟩
  have hε : 0 < ε := hsz.pos'
  have hsub' := closedTube_subset_ball' hg hpe hp hsz.pos hε.le (by linarith [hsz.room])
  have m : ∀ t : ℝ, |t - f (e z).2| ≤ ε → (t, (e z).2) ∈ ball (e p) ρ := fun t ht =>
    hsub' ⟨hzt.1.le, ht⟩
  have hzb := abs_lt.1 hzt.2
  have e0 : e.symm ((e z).1, (e z).2) = z := e.left_inv hz
  constructor
  · refine ⟨e.symm (f (e z).2 - ε, (e z).2),
      (hSS.graph_past _ (m _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]))).2 rfl, ?_⟩
    have := lt_vertical hiso (e z).2 (t₀ := f (e z).2 - ε) (t₁ := (e z).1)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this
  · refine ⟨e.symm (f (e z).2 + ε, (e z).2),
      (hSS.graph_future _ (m _ (by rw [add_sub_cancel_left, abs_of_pos hε]))).2 rfl, ?_⟩
    have := lt_vertical hiso (e z).2 (t₀ := (e z).1) (t₁ := f (e z).2 + ε)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this

/-- The clauses of `IsSlabFor` from those of a smooth slab, of a pair of slices and of a tube. -/
theorem isSlabFor_of_slab {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {f : X → ℝ}
    {ρ ε : ℝ} {U : Set M} (h : IsSmoothSlab A C S' O Sm Sp) (hSS : IsSlicePair A C T e p f ρ ε Sm Sp)
    (hT : Nonempty (S' ≃ₜ T)) (hU : A.IsCylindrical C T p U)
    (h1 : C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p})
    (h2 : C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}) (hUQ : U ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) :
    IsSlabFor A C T p U (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp := by
  refine ⟨hU, hSS.spacelike_past, hSS.spacelike_future, hSS.disjoint, hSS.homeo_past, hSS.homeo_future,
    hSS.past_subset, h1, h2, hUQ, C.isOpen_Iplus.inter C.isOpen_Iminus, ?_, h.frontier_eq⟩
  obtain ⟨Ψ⟩ := h.homeo
  obtain ⟨t⟩ := hT
  exact ⟨Ψ.symm.trans (t.prodCongr (Homeomorph.refl ℝ))⟩

/-- **The slab and the cylindrical neighbourhood**, `S` closed with sides `P`, `F` that fill `M`, rough or not. -/
theorem exists_slab_of_isSided [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hs : IsSided C S P F) (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S)
    (hT : Nonempty (S ≃ₜ T)) (hp : p ∈ S) (hO : IsOpen O) (hSO : S ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧
      IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧
      closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧ HasRegion C (S ∪ F) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      HasRegion C.dual (S ∪ P) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨X, _, _, _, e, ν, w₀, ρc, hpe, hchart, hρc, hcap⟩ := exists_chart_capCentre hA p
  obtain ⟨H, -, h1, h2, h3, h4, h5, h6, -, -⟩ :=
    exists_smooth_flat_of_isSided hA hC hs hu hcl hp hpe hchart hρc hcap hO hSO
  have hS'O : H '' S ⊆ O := fun z hz => by
    rcases (hu ▸ mem_univ z : z ∈ P ∪ S ∪ F) with (h | h) | h
    exacts [h5 ⟨Or.inr h, Or.inl hz⟩, hSO h, h4 ⟨Or.inr h, Or.inl hz⟩]
  have hT' : Nonempty (H '' S ≃ₜ T) := hT.map (H.image S).symm.trans
  have hSs := (isSmoothSpacelikeSurface_iff.1 h1).1
  have hs' := isSided_of_isAcausal hA hC hSs h2.isAcausal h2.isAchronal
  have hO'o : IsOpen (O ∩ (C.Iminus ⊤ (H '' S) ∪ H '' S ∪ C.Iplus ⊤ (H '' S))) := hO.inter hs'.isOpen_union
  have hSO' : H '' S ⊆ O ∩ (C.Iminus ⊤ (H '' S) ∪ H '' S ∪ C.Iplus ⊤ (H '' S)) :=
    fun z hz => ⟨hS'O hz, Or.inl (Or.inr hz)⟩
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs h6 (hO'o.mem_nhds (hSO' h6))
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOffSeq_smooth hA hC h1 h2.isAcausal
    h2.isAchronal hO'o hSO' inter_subset_right b₀ h6 hpV hSK
  have HB := b₀.isPushBox
  have hpe' := HB.core_subset (HB.nhd_subset hpV).1
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, -, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe' h6 hg hN
  obtain ⟨hsz, hsub⟩ := hsize _ (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨s, s', J, J', -, -, -, hP, hsm, hgr⟩ := hall _ (lt_min hε₀ hε₁) (min_le_left _ _) (fun _ => 1)
    fun _ => one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ (min ε₀ ε₁) (J' '' (H '' S)) (J '' (H '' S)) :=
    isSlicePair_of_isPushOffSeq hA hC hT' hP hgr
  have hiso := HB.isStaticChart.iso C hC
  obtain ⟨k1, k2, k3⟩ := isCylindrical_chartTube (causallyArcConnected hC) hiso hpe' hpol h6 hs' hg hSS hsz
  have hsl := (isSmoothSlab_of_isPushOffSeq hA hC hSO' hP hsm).mono (inter_subset_left (s := O))
  exact ⟨_, _, _, hsub, isSlabFor_of_slab hsl hSS hT' k1 (k2.1.trans k2.2.symm) (k3.1.trans k3.2.symm)
    (chartTube_subset_slab hiso hpe' h6 hg hSS hsz), hsm.2, hsm.1, hsl.closure_subset,
    hasRegion_of_slab hs hu h2 h3 h4 h5 hsl⟩

open GX.SurgeryKey GX.ParticleChart GX.SphHemiCone GX.SliceFlat in
/-- **The same with a tube flat in a chart into `𝒫_θ`**, at a point of a particle, for all sizes. -/
theorem exists_flat_slab_of_isSided [T2Space M] [SecondCountableTopology M] {θ : ℝ} [Fact (0 < θ)]
    {g : OpenPartialHomeomorph M (ParticleSpace θ)} {t₀ : ℝ} (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) (hs : IsSided C S P F)
    (hu : P ∪ S ∪ F = univ) (hcl : IsClosed S) (hT : Nonempty (S ≃ₜ T)) (hp : p ∈ S) (hpg : p ∈ g.source)
    (h0 : g p = (t₀, apex)) (hO : IsOpen O) (hSO : S ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧ ∃ Sm Sp : Set M,
      IsSlabFor A C T p (particleTube g t₀ δ r) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧
      g '' (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p})) =
        {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2} ∧
      IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧
      closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O ∧ HasRegion C (S ∪ F) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O ∧
      HasRegion C.dual (S ∪ P) (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) O := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨hchart, hcap⟩ := isCapCentre_of_isIso hg h0
  obtain ⟨H, ρ₁, h1, h2, h3, h4, h5, h6, -, h8⟩ :=
    exists_smooth_flat_of_isSided hA hC hs hu hcl hp hpg hchart one_pos hcap hO hSO
  have hS'O : H '' S ⊆ O := fun z hz => by
    rcases (hu ▸ mem_univ z : z ∈ P ∪ S ∪ F) with (h | h) | h
    exacts [h5 ⟨Or.inr h, Or.inl hz⟩, hSO h, h4 ⟨Or.inr h, Or.inl hz⟩]
  have hT' : Nonempty (H '' S ≃ₜ T) := hT.map (H.image S).symm.trans
  rw [h0] at h8
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := exists_cylinders_of_flat hA hC hg h1 h2.isAcausal h2.isAchronal hT' h6 hpg h0
    h8 hO hS'O hN
  refine ⟨r₀, k2, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨j1, Sm, Sp, j2, j3⟩ := k4 δ r hδ hδr hr
  have hsz : IsTubeSize (fun _ => t₀) (g p).2 ρ r δ := by
    rw [h0]; exact isTubeSize_flat hδ hδr j3.room (hr.trans_lt k3)
  have hUQ := chartTube_subset_slab (T := T) (hchart.iso C hC) hpg h6 k1 j3.slices hsz
  rw [show (g p).2 = apex by rw [h0], particleTube_eq] at hUQ
  exact ⟨j1, Sm, Sp, isSlabFor_of_slab j2 j3.slices hT' j3.isCylindrical j3.frontier_future j3.frontier_past hUQ,
    j3.image_diff, j2.smooth_past, j2.smooth_future, j2.closure_subset, hasRegion_of_slab hs hu h2 h3 h4 h5 j2⟩

end Core

/-! ## 5. From an open set about the slice to `M` -/

section Transfer

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {S₀ O : Set M}

/-- An open set of points regular or on particles has a particle structure. -/
theorem isParticleStructure_restrictOpens_of_subset {W : Opens M} (h : W ≤ particleLocus A) :
    (A.restrictOpens W).IsParticleStructure := by
  rw [isParticleStructure_iff_hasTimelikeLines]
  intro x hx
  obtain ⟨L, tL, D, Δ, φ, hxφ, hφ, hp⟩ := h x.2 hx
  have hne : Nonempty W := ⟨x⟩
  refine ⟨L, tL, D, Δ, (W.openPartialHomeomorphSubtypeCoe hne).trans φ, ?_,
    (A.isIso_restrictOpens_incl _ hne).trans hφ, hp⟩
  rw [OpenPartialHomeomorph.trans_source]
  refine ⟨by rw [Opens.openPartialHomeomorphSubtypeCoe_source]; trivial, ?_⟩
  show W.openPartialHomeomorphSubtypeCoe hne x ∈ φ.source
  rw [Opens.openPartialHomeomorphSubtypeCoe_coe]; exact hxφ

/-- **An acausal edgeless set whose points are regular or on particles has no isolated point and is achronal**,
whatever the other points of `M` are. -/
theorem exists_ne_mem_of_regularOrParticle (hC : C.toPrecausality = A.precausality) (hS : A.IsEdgeless S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) {x : M} (hx : x ∈ S₀) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ s ∈ S₀, s ∈ N ∧ s ≠ x := by
  have hSL : S₀ ⊆ particleLocus A := fun x hx => (hreg x hx).mem
  obtain ⟨s, h1, h2, h3⟩ := exists_ne_mem_of_isEdgeless (x := (⟨x, hSL hx⟩ : particleLocus A))
    isParticleStructure_particleLocus (toPrecausality_restrict_toSubtype hC)
    (isEdgeless_restrict hSL hS ⟨⟨x, hSL hx⟩⟩) hx (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN))
  exact ⟨s, h1, h2, fun e => h3 (Subtype.ext e)⟩

/-- **An open set about the slice that its sides fill**, made of points regular or on particles. -/
theorem exists_opens_sided [T1Space M] (hC : C.toPrecausality = A.precausality) (hS : A.IsEdgeless S₀)
    (hac : C.IsAcausal S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hne : S₀.Nonempty) :
    ∃ W : Opens M, S₀ ⊆ W ∧ (A.restrictOpens W).IsParticleStructure ∧
      IsSided (sub C W) (Subtype.val ⁻¹' S₀) ((sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀))
        ((sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀)) ∧
      (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) =
        univ := by
  have harc := causallyArcConnected hC
  have hside : ∀ V : Opens M, S₀ ⊆ V → V ≤ particleLocus A →
      IsSided (sub C V) (Subtype.val ⁻¹' S₀) ((sub C V).Iminus ⊤ (Subtype.val ⁻¹' S₀))
        ((sub C V).Iplus ⊤ (Subtype.val ⁻¹' S₀)) := fun V hSV hV =>
    isSided_of_isEdgeless (isParticleStructure_restrictOpens_of_subset hV) (toPrecausality_restrict_toSubtype hC)
      (isEdgeless_restrict hSV hS (let ⟨x, hx⟩ := hne; ⟨⟨x, hSV hx⟩⟩))
      fun x hx y hy h => Subtype.ext (hac x hx y hy (C.le_mono le_top (sub_le_iff.1 h)))
  set L := particleLocus A with hL
  have hSL : S₀ ⊆ L := fun x hx => (hreg x hx).mem
  have hs := hside L hSL le_rfl
  set Ω : Set L := (sub C L).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪
    (sub C L).Iplus ⊤ (Subtype.val ⁻¹' S₀) with hΩ
  let W : Opens M := ⟨Subtype.val '' Ω, L.isOpen.isOpenMap_subtype_val _ hs.isOpen_union⟩
  have hSW : S₀ ⊆ W := fun x hx => ⟨⟨x, hSL hx⟩, Or.inl (Or.inr hx), rfl⟩
  have hWL : W ≤ L := by rintro _ ⟨w, -, rfl⟩; exact w.2
  refine ⟨W, hSW, isParticleStructure_restrictOpens_of_subset hWL, hside W hSW hWL, eq_univ_of_forall ?_⟩
  -- a time-like curve of `L` from a point of the past to the slice stays in `W`
  have key : ∀ {D : Causal.Causality M}, D.CausallyArcConnected → ∀ {P F : Set L},
      IsSided (sub D L) (Subtype.val ⁻¹' S₀) P F → Subtype.val '' P ⊆ (W : Set M) → ∀ w s : M,
      s ∈ S₀ → D.lt L w s → D.lt W w s := by
    intro D hD P F hPF hPW w s hsS h
    obtain ⟨c, hc, hc0, hc1⟩ := (hD L le_top w s).2.1 h
    have hcl := hc.causalCurveOn
    have hm : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ W := fun t ht => ?_
    · have hr : D.ChronalCurveOn W c 0 1 := hc.restrict le_rfl le_rfl hWL hm
      have := hr.lt_of_lt le_rfl zero_lt_one le_rfl
      rwa [hc0, hc1] at this
    have h1 : D.le L (c t) s := hc1 ▸ hcl.le_of_le ht.1 ht.2 le_rfl
    have h2 := hPF.le_mem_past (a := ⟨c t, D.le_mem_left h1⟩) (b := ⟨s, hSL hsS⟩) (sub_le_iff.2 h1) (Or.inl hsS)
    rcases h2 with h2 | h2
    · exact hSW h2
    · exact hPW ⟨_, h2, rfl⟩
  rintro ⟨_, ⟨w, (⟨s, hsS, h⟩ | h) | ⟨s, hsS, h⟩, rfl⟩⟩
  · exact Or.inl (Or.inl ⟨⟨s, hSW hsS⟩, hsS, sub_lt_iff.2 (key harc hs
      (image_mono fun z hz => Or.inl (Or.inl hz)) _ _ hsS (sub_lt_iff.1 h))⟩)
  · exact Or.inl (Or.inr h)
  · exact Or.inr ⟨⟨s, hSW hsS⟩, hsS, sub_lt_iff.2 (key (D := C.dual)
      (Causal.Causality.dual_causallyArcConnectedOn.2 harc) hs.dual
      (image_mono fun z hz => Or.inr hz) _ _ hsS (sub_lt_iff.1 h))⟩

/-- **The relations with `p ∈ S₀`, read in `W`**, for the points of the closure of the slab. -/
theorem lt_iff_of_hasRegion (hC : C.CausallyArcConnected) (hac : C.IsAcausal S₀)
    (hiso : ∀ x ∈ S₀, ∀ N ∈ 𝓝 x, ∃ s ∈ S₀, s ∈ N ∧ s ≠ x) {W : Opens M}
    (hu : (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) =
      univ) (hOW : closure O ⊆ W) {Q : Set W}
    (hR : HasRegion (sub C W) (Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀)) Q (Subtype.val ⁻¹' O))
    {p w : W} (hp : (p : M) ∈ S₀) (hw : w ∈ closure Q) : C.lt ⊤ p w ↔ (sub C W).lt ⊤ p w := by
  refine ⟨fun h => ?_, fun h => C.lt_mono le_top (sub_lt_iff.1 h)⟩
  obtain ⟨B, hBc, hBO, hEB, hB⟩ := hR
  have hwE : (w : M) ∈ C.Jplus ⊤ S₀ := ⟨p, hp, C.le_of_lt h⟩
  refine lt_sub_of_lt hC (E := C.Jplus ⊤ S₀) (fun a b hab ⟨s, hs, hsa⟩ => ⟨s, hs, C.le_trans hsa hab⟩)
    (isClosed_image_val hOW hBc hBO) (fun w hw => ?_) ⟨p, hp, C.le_refl trivial⟩
    (hEB ⟨mem_of_mem_Jplus hac hiso hu hwE, hw⟩) h
  filter_upwards [hB w hw] with w' h1 h2 h3
  exact h1 h2 (mem_of_mem_Jplus hac hiso hu h3)

/-- A smooth space-like surface of the restriction to `W`, closed in `M`, is one of `M`. -/
theorem isSmoothSpacelikeSurface_image_val {W : Opens M} {S : Set W}
    (hS : IsSmoothSpacelikeSurface (A.restrictOpens W) S) (hcl : IsClosed ((Subtype.val : W → M) '' S))
    (hne : Nonempty W) : IsSmoothSpacelikeSurface A (Subtype.val '' S) := by
  obtain ⟨h1, h2⟩ := isSmoothSpacelikeSurface_iff.1 hS
  refine isSmoothSpacelikeSurface_iff.2 ⟨isSpacelikeSurface_image_val h1 hcl hne, ?_⟩
  have := isSpacelikeSmooth_image (A.isIso_restrictOpens_incl W hne) (T := S ∩ (A.restrictOpens W).singᶜ)
    (by rw [W.openPartialHomeomorphSubtypeCoe_source]; exact subset_univ _) inter_subset_right h2
  convert this using 1
  ext z
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hz⟩; exact ⟨w, ⟨hw, hz⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hz⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, hz⟩

/-- **The clauses of the slab go from `W` to `M`**, when its closure is in an `O` of closure in `W` and the
relations with `p` on this closure are the same in `W` and in `M`. -/
theorem isSlabFor_image_val {W : Opens M} (hOW : closure O ⊆ W) {p : W} {U Q Sm Sp : Set W}
    (h : IsSlabFor (A.restrictOpens W) (sub C W) T p U Q Sm Sp) (hQO : closure Q ⊆ Subtype.val ⁻¹' O)
    (hf : ∀ w ∈ closure Q, (C.lt ⊤ (p : M) w ↔ (sub C W).lt ⊤ p w))
    (hpa : ∀ w ∈ closure Q, (C.lt ⊤ (w : M) p ↔ (sub C W).lt ⊤ w p)) :
    IsSlabFor A C T (p : M) (Subtype.val '' U) (Subtype.val '' Q) (Subtype.val '' Sm) (Subtype.val '' Sp) := by
  have hne : Nonempty W := ⟨p⟩
  have hVo : IsOpenMap (Subtype.val : W → M) := W.isOpen.isOpenMap_subtype_val
  have hfQ : Sm ∪ Sp ⊆ closure Q := h.frontier_eq ▸ frontier_subset_closure
  have hclos : ∀ B : Set W, IsClosed B → B ⊆ closure Q → IsClosed ((Subtype.val : W → M) '' B) :=
    fun B hB hBQ => isClosed_image_val hOW hB (hBQ.trans hQO)
  have hfront : ∀ B : Set W, IsOpen B → B ⊆ Q → frontier ((Subtype.val : W → M) '' B) =
      Subtype.val '' frontier B := fun B hB hBQ => by
    have hcl : closure (Subtype.val '' B) = (Subtype.val : W → M) '' closure B :=
      Subset.antisymm (closure_minimal (image_mono subset_closure)
        (hclos _ isClosed_closure (closure_mono hBQ)))
        (image_closure_subset_closure_image continuous_subtype_val)
    rw [(hVo _ hB).frontier_eq, hcl, hB.frontier_eq, image_sdiff Subtype.val_injective]
  have e1 : ∀ B ⊆ closure Q, (Subtype.val : W → M) '' B ∩ C.Iplus ⊤ {(p : M)} =
      Subtype.val '' (B ∩ (sub C W).Iplus ⊤ {p}) := fun B hB => by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, _, rfl, hz⟩
      exact ⟨w, ⟨hw, p, rfl, (hf w (hB hw)).1 hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, _, rfl, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, _, rfl, (hf w (hB hw)).2 hz⟩
  have e2 : ∀ B ⊆ closure Q, (Subtype.val : W → M) '' B ∩ C.Iminus ⊤ {(p : M)} =
      Subtype.val '' (B ∩ (sub C W).Iminus ⊤ {p}) := fun B hB => by
    ext z
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, _, rfl, hz⟩
      exact ⟨w, ⟨hw, p, rfl, (hpa w (hB hw)).1 hz⟩, rfl⟩
    · rintro ⟨w, ⟨hw, _, rfl, hz⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, _, rfl, (hpa w (hB hw)).2 hz⟩
  have hUo : IsOpen U := h.cyl.1
  have hfU : frontier U ⊆ closure Q := frontier_subset_closure.trans (closure_mono h.subset)
  obtain ⟨-, hpU, ⟨u⟩, ⟨d1⟩, ⟨d2⟩, -⟩ := h.cyl
  have c1 : C.Iplus ⊤ {(p : M)} ∩ Subtype.val '' Sp =
      frontier (Subtype.val '' U) ∩ C.Iplus ⊤ {(p : M)} := by
    rw [hfront U hUo h.subset, inter_comm, e1 _ (subset_union_right.trans hfQ), e1 _ hfU, ← h.cap_future, inter_comm]
  have c2 : C.Iminus ⊤ {(p : M)} ∩ Subtype.val '' Sm =
      frontier (Subtype.val '' U) ∩ C.Iminus ⊤ {(p : M)} := by
    rw [hfront U hUo h.subset, inter_comm, e2 _ (subset_union_left.trans hfQ), e2 _ hfU, ← h.cap_past, inter_comm]
  have s1 := isSpacelikeSurface_image_val h.spacelike_past
    (hclos _ h.spacelike_past.1 (subset_union_left.trans hfQ)) hne
  have s2 := isSpacelikeSurface_image_val h.spacelike_future
    (hclos _ h.spacelike_future.1 (subset_union_right.trans hfQ)) hne
  have s3 : Disjoint ((Subtype.val : W → M) '' Sm) (Subtype.val '' Sp) :=
    (disjoint_image_iff Subtype.val_injective).2 h.disjoint
  have s4 : Nonempty ((Subtype.val : W → M) '' Sm ≃ₜ T) := h.homeo_past.map (imageHomeo Sm).symm.trans
  have s5 : Nonempty ((Subtype.val : W → M) '' Sp ≃ₜ T) := h.homeo_future.map (imageHomeo Sp).symm.trans
  have s6 : (Subtype.val : W → M) '' Sm ⊆ C.Iminus ⊤ (Subtype.val '' Sp) := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨s, hs, h⟩ := h.lt hw
    exact ⟨s, ⟨s, hs, rfl⟩, C.lt_mono le_top (sub_lt_iff.1 h)⟩
  refine ⟨⟨hVo _ hUo, ⟨p, hpU, rfl⟩, ⟨(imageHomeo U).symm.trans u⟩, ⟨((Homeomorph.setCongr ?_).trans
    (imageHomeo _).symm).trans d1⟩, ⟨((Homeomorph.setCongr ?_).trans (imageHomeo _).symm).trans d2⟩, _, _, s1, s2, s3,
    s4, s5, s6, c1, c2⟩, s1, s2, s3, s4, s5, s6, c1, c2, image_mono h.subset, hVo _ h.isOpen,
    h.homeo.map (imageHomeo Q).symm.trans, by rw [hfront Q h.isOpen subset_rfl, h.frontier_eq, image_union]⟩
  · rw [hfront U hUo h.subset, e1 _ hfU]
  · rw [hfront U hUo h.subset, e2 _ hfU]

end Transfer

/-! ## 6. The first sentence of the remark, for an acausal slice -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {S₀ O : Set M} {p : M}

/-- What is common to the two theorems below: `W`, and an open set about the slice with closure in `W ∩ O`. -/
theorem exists_reduction [T3Space M] [SecondCountableTopology M] (hC : C.toPrecausality = A.precausality)
    (hcl : IsClosed S₀) (hS : A.IsEdgeless S₀) (hac : C.IsAcausal S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x)
    (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O) (hSO : S₀ ⊆ O) :
    ∃ (W : Opens M) (hpW : p ∈ W) (O₁ : Set M), IsOpen O₁ ∧ S₀ ⊆ O₁ ∧ closure O₁ ⊆ W ∧ closure O₁ ⊆ O ∧
      (A.restrictOpens W).IsParticleStructure ∧ (sub C W).toPrecausality = (A.restrictOpens W).precausality ∧
      IsSided (sub C W) (Subtype.val ⁻¹' S₀) ((sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀))
        ((sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀)) ∧
      (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀) ∪ Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀) =
        univ ∧ Nonempty ((Subtype.val ⁻¹' S₀ : Set W) ≃ₜ T) ∧
      ∀ {U Q Sm Sp : Set W}, IsSlabFor (A.restrictOpens W) (sub C W) T ⟨p, hpW⟩ U Q Sm Sp →
        IsSmoothSpacelikeSurface (A.restrictOpens W) Sm → IsSmoothSpacelikeSurface (A.restrictOpens W) Sp →
        closure Q ⊆ Subtype.val ⁻¹' O₁ →
        HasRegion (sub C W) (Subtype.val ⁻¹' S₀ ∪ (sub C W).Iplus ⊤ (Subtype.val ⁻¹' S₀)) Q (Subtype.val ⁻¹' O₁) →
        HasRegion (sub C W).dual (Subtype.val ⁻¹' S₀ ∪ (sub C W).Iminus ⊤ (Subtype.val ⁻¹' S₀)) Q
          (Subtype.val ⁻¹' O₁) →
        IsSlabFor A C T p (Subtype.val '' U) (Subtype.val '' Q) (Subtype.val '' Sm) (Subtype.val '' Sp) ∧
          IsSmoothSpacelikeSurface A (Subtype.val '' Sm) ∧ IsSmoothSpacelikeSurface A (Subtype.val '' Sp) ∧
          closure (Subtype.val '' Q) ⊆ O ∧ ∀ w ∈ closure Q, (C.lt ⊤ p w ↔ (sub C W).lt ⊤ ⟨p, hpW⟩ w) ∧
            (C.lt ⊤ w p ↔ (sub C W).lt ⊤ w ⟨p, hpW⟩) := by
  have harc := causallyArcConnected hC
  obtain ⟨W, hSW, hA', hs, hu⟩ := exists_opens_sided hC hS hac hreg ⟨p, hp⟩
  obtain ⟨O₁, hO₁, hSO₁, hOW⟩ := normal_exists_closure_subset hcl (W.isOpen.inter hO) (subset_inter hSW hSO)
  have hiso := fun x hx N hN => exists_ne_mem_of_regularOrParticle hC hS hreg (x := x) hx (N := N) hN
  have hOW' := hOW.trans inter_subset_left
  refine ⟨W, hSW hp, O₁, hO₁, hSO₁, hOW', hOW.trans inter_subset_right, hA', toPrecausality_restrict_toSubtype hC,
    hs, hu, ?_, fun {U Q Sm Sp} h h1 h2 hQ hR hR' => ?_⟩
  · obtain ⟨t⟩ := hT
    refine ⟨((imageHomeo _).trans (Homeomorph.setCongr ?_)).trans t⟩
    ext z
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, hSW hz⟩, hz, rfl⟩⟩
  have r1 := fun w (hw : w ∈ closure Q) => lt_iff_of_hasRegion harc hac hiso hu hOW' hR
    (p := ⟨p, hSW hp⟩) hp hw
  have r2 := fun w (hw : w ∈ closure Q) => lt_iff_of_hasRegion (C := C.dual)
    (Causal.Causality.dual_causallyArcConnectedOn.2 harc) (fun x hx y hy h => (hac y hy x hx h).symm) hiso
    (by rw [← hu]; ext; simp only [mem_union]; exact ⟨fun h => h.elim (fun h => h.elim Or.inr fun h =>
      Or.inl (Or.inr h)) fun h => Or.inl (Or.inl h), fun h => h.elim (fun h => h.elim Or.inr fun h =>
      Or.inl (Or.inr h)) fun h => Or.inl (Or.inl h)⟩) hOW' hR' (p := ⟨p, hSW hp⟩) hp hw
  have hfQ : Sm ∪ Sp ⊆ closure Q := h.frontier_eq ▸ frontier_subset_closure
  have hne : Nonempty W := ⟨⟨p, hSW hp⟩⟩
  refine ⟨isSlabFor_image_val hOW' h hQ r1 r2, isSmoothSpacelikeSurface_image_val h1
    (isClosed_image_val hOW' h1.1 ((subset_union_left.trans hfQ).trans hQ)) hne, isSmoothSpacelikeSurface_image_val h2
    (isClosed_image_val hOW' h2.1 ((subset_union_right.trans hfQ).trans hQ)) hne, ?_, fun w hw => ⟨r1 w hw, r2 w hw⟩⟩
  exact (closure_mono (image_subset_iff.2 (subset_closure.trans hQ))).trans (hOW.trans inter_subset_right)

/-- **A slab and a cylindrical neighbourhood about an acausal slice**, in given neighbourhoods. `M` a regular
Hausdorff, second countable space, `A` any singular structure at κ = −1, `C` its Causality of record; `S₀ ≃ₜ T` closed,
edgeless and acausal, not asked to be smooth nor Cauchy, its points regular or on particles; `p ∈ S₀`, `O ⊇ S₀`
open. `S₋`, `S₊` are `C^∞` off the lines. -/
theorem exists_isSlabFor_of_isAcausal [T3Space M] [SecondCountableTopology M]
    (hC : C.toPrecausality = A.precausality) (hcl : IsClosed S₀) (hS : A.IsEdgeless S₀) (hac : C.IsAcausal S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O)
    (hSO : S₀ ⊆ O) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧ IsSmoothSpacelikeSurface A Sm ∧
      IsSmoothSpacelikeSurface A Sp ∧ closure M' ⊆ O := by
  obtain ⟨W, hpW, O₁, hO₁, hSO₁, -, -, hA', hC', hs, hu, hT', key⟩ := exists_reduction hC hcl hS hac hreg hT hp hO hSO
  obtain ⟨U, Sm, Sp, h1, h2, h3, h4, h5, h6, h7⟩ := exists_slab_of_isSided hA' hC' hs hu
    (hcl.preimage continuous_subtype_val) hT' (p := ⟨p, hpW⟩) hp (hO₁.preimage continuous_subtype_val)
    (fun z hz => hSO₁ hz) (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN))
  obtain ⟨k1, k2, k3, k4, -⟩ := key h2 h3 h4 h5 h6 h7
  exact ⟨_, _, _, _, image_subset_iff.2 h1, k1, k2, k3, k4⟩

/-- **The first sentence of the remark** (l.3035–3036), the slice acausal and not asked to be a Cauchy surface, the
lines of `M` off the slice being any that a Causality of record allows: the cylindrical neighbourhoods of `p`, with slices `C^∞` off the lines, form a
fundamental family. -/
theorem nhds_hasBasis_isSmoothCylindrical [T3Space M] [SecondCountableTopology M]
    (hC : C.toPrecausality = A.precausality) (hcl : IsClosed S₀) (hS : A.IsEdgeless S₀) (hac : C.IsAcausal S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id := by
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨U, hU, hUN⟩ => mem_of_superset hU.isCylindrical.mem_nhds hUN⟩⟩
  obtain ⟨U, _, _, _, h1, h2, h3, h4, -⟩ :=
    exists_isSlabFor_of_isAcausal hC hcl hS hac hreg hT hp isOpen_univ (subset_univ _) hN
  exact ⟨U, isSmoothCylindrical_of_isSlabFor h2 h3 h4, h1⟩

/-- **The same for a particle structure**: `M` Hausdorff and second countable. -/
theorem nhds_hasBasis_isSmoothCylindrical_of_isParticleStructure [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hcl : IsClosed S₀) (hS : A.IsEdgeless S₀)
    (hac : C.IsAcausal S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact nhds_hasBasis_isSmoothCylindrical hC hcl hS hac (fun x _ => hA x) hT hp

/-! ### With the printed notions, and for Cauchy surfaces -/

/-- **The first sentence with the notions of l.2320 and l.2368**: `S₀` a space-like surface of record, `C¹` off the
lines, acausal for the curves of record. -/
theorem nhds_hasBasis_isSmoothCylindrical_of_isSpacelikeSurface [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hS : A.IsSpacelikeSurface S₀)
    (hac : A.IsAcausal S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id :=
  nhds_hasBasis_isSmoothCylindrical_of_isParticleStructure hA hC hS.1 hS.2.1 (isAcausal_of_record hC hac) hT hp

/-- **A Cauchy surface, rough or not, is such a slice**, `A` a particle structure. -/
theorem isEdgeless_of_isTopCauchySurfaceFor [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hS : IsTopCauchySurfaceFor A C S₀) : IsClosed S₀ ∧ A.IsEdgeless S₀ ∧ C.IsAcausal S₀ := by
  obtain ⟨-, h1, -, h2, h3⟩ := sides_and_graph hA hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2
  exact ⟨h2, isEdgeless_of_isSided hS.1 h1, h3⟩

/-- The first sentence for a Cauchy surface, rough or not: the first conclusion of
`GX.SmoothSlices.itemize_spacelike_slice_through_of_isTopCauchySurfaceFor`. -/
theorem nhds_hasBasis_isSmoothCylindrical_of_isTopCauchySurfaceFor [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hS : IsTopCauchySurfaceFor A C S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id := by
  obtain ⟨h1, h2, h3⟩ := isEdgeless_of_isTopCauchySurfaceFor hA hS
  exact nhds_hasBasis_isSmoothCylindrical_of_isParticleStructure hA hS.1 h1 h2 h3 hT hp

/-- The first sentence for a Cauchy surface of record, any lines off it:
`GX.CylindricalRetract.nhds_hasBasis_isCylindrical_of_regularOrParticle` with slices `C^∞` off the lines. -/
theorem nhds_hasBasis_isSmoothCylindrical_of_isCauchySurfaceFor [T3Space M] [SecondCountableTopology M]
    (hS : A.IsCauchySurfaceFor C S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hT : Nonempty (S₀ ≃ₜ T))
    (hp : p ∈ S₀) : (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id :=
  nhds_hasBasis_isSmoothCylindrical hS.1 hS.2.1.1 hS.2.1.2.1 hS.2.2.2.1 hreg hT hp

open GX.SurgeryKey GX.ParticleChart GX.SphHemiCone GX.SliceFlat in
/-- **Flat tubes at a point of a particle**, for the same `M` and the same slice: in a chart `g` into `𝒫_θ` with
`g p = (t₀, apex)`, the tubes `{|t − t₀| < δ, σ < r}`, `0 < δ < r` small, are cylindrical at `p`, with
`g(C ∖ (I⁺(p) ∪ I⁻(p))) = {|t − t₀| < δ, σ < r, |t − t₀| ≤ σ}`, `I^±(p)` taken in all of `M`. -/
theorem exists_flat_isSlabFor_of_isAcausal [T3Space M] [SecondCountableTopology M] {θ : ℝ} [Fact (0 < θ)]
    (hC : C.toPrecausality = A.precausality) (hcl : IsClosed S₀) (hS : A.IsEdgeless S₀) (hac : C.IsAcausal S₀)
    (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O)
    (hSO : S₀ ⊆ O) {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData}
    (hv : A.IsSingLinePointVia p Δ) (hq : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hΓ : Γ.coneAngle = θ)
    (t₀ : ℝ) :
    ∃ g : OpenPartialHomeomorph M (ParticleSpace θ), p ∈ g.source ∧ g p = (t₀, apex) ∧
      A.IsIso (particleStructure θ) g ∧ ∀ N ∈ 𝓝 p, ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ →
        particleTube g t₀ δ r ⊆ N ∧ ∃ M' Sm Sp : Set M, IsSlabFor A C T p (particleTube g t₀ δ r) M' Sm Sp ∧
          IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧ closure M' ⊆ O ∧
          g '' (particleTube g t₀ δ r \ (C.Iplus ⊤ {p} ∪ C.Iminus ⊤ {p})) =
            {w | |w.1 - t₀| < δ ∧ rad w.2 < r ∧ |w.1 - t₀| ≤ rad w.2} := by
  obtain ⟨W, hpW, O₁, hO₁, hSO₁, -, -, hA', hC', hs, hu, hT', key⟩ := exists_reduction hC hcl hS hac hreg hT hp hO hSO
  obtain ⟨g, g1, g4, g2, g3⟩ := exists_isIso_particle hv hq hΓ (W.isOpen.mem_nhds hpW) t₀
  have hne : Nonempty W := ⟨⟨p, hpW⟩⟩
  set gW := (W.openPartialHomeomorphSubtypeCoe hne).trans g with hgW
  have e0 : ∀ w : W, gW w = g w := fun w => rfl
  have hsrc : ∀ w : W, w ∈ gW.source ↔ (w : M) ∈ g.source := fun w => by
    rw [hgW, OpenPartialHomeomorph.trans_source, Opens.openPartialHomeomorphSubtypeCoe_source, univ_inter]; rfl
  have htube : ∀ δ r, (Subtype.val : W → M) '' particleTube gW t₀ δ r = particleTube g t₀ δ r := fun δ r => by
    ext z
    constructor
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩; exact ⟨(hsrc w).1 h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨z, g4 h1⟩, ⟨(hsrc _).2 h1, h2⟩, rfl⟩
  refine ⟨g, g1, g2, g3, fun N hN => ?_⟩
  obtain ⟨r₀, hr₀, hall⟩ := exists_flat_slab_of_isSided (g := gW) (t₀ := t₀) hA' hC'
    ((A.isIso_restrictOpens_incl W hne).trans g3) hs hu (hcl.preimage continuous_subtype_val) hT' (p := ⟨p, hpW⟩) hp
    ((hsrc _).2 g1) (show gW ⟨p, hpW⟩ = _ from g2) (hO₁.preimage continuous_subtype_val) (fun z hz => hSO₁ hz)
    (preimage_coe_mem_nhds_subtype.2 (mem_nhdsWithin_of_mem_nhds hN))
  refine ⟨r₀, hr₀, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨h1, Sm, Sp, h2, hi, h3, h4, h5, h6, h7⟩ := hall δ r hδ hδr hr
  obtain ⟨k1, k2, k3, k4, k5⟩ := key h2 h3 h4 h5 h6 h7
  rw [htube] at k1
  refine ⟨htube δ r ▸ image_subset_iff.2 h1, _, _, _, k1, k2, k3, k4, ?_⟩
  rw [← hi, ← htube]
  have hc : ∀ w ∈ particleTube gW t₀ δ r, w ∈ closure ((sub C W).Iplus ⊤ Sm ∩ (sub C W).Iminus ⊤ Sp) :=
    fun w hw => subset_closure (h2.subset hw)
  ext v
  constructor
  · rintro ⟨_, ⟨⟨w, hw, rfl⟩, hn⟩, rfl⟩
    refine ⟨w, ⟨hw, fun h => hn ?_⟩, rfl⟩
    rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
    · exact Or.inl ⟨_, rfl, (k5 w (hc w hw)).1.2 h⟩
    · exact Or.inr ⟨_, rfl, (k5 w (hc w hw)).2.2 h⟩
  · rintro ⟨w, ⟨hw, hn⟩, rfl⟩
    refine ⟨w, ⟨⟨w, hw, rfl⟩, fun h => hn ?_⟩, rfl⟩
    rcases h with ⟨_, rfl, h⟩ | ⟨_, rfl, h⟩
    · exact Or.inl ⟨_, rfl, (k5 w (hc w hw)).1.1 h⟩
    · exact Or.inr ⟨_, rfl, (k5 w (hc w hw)).2.1 h⟩

end Main

/-! ## 7. The corollary, for an acausal slice -/

section Corollary

open GX.AnnulusIso GX.EndsProjective GX.SurgeryKey GX.SphHemiCone GX.SliceFlat GX.ParticleChart GX.ConeSlice
open GX.SurgeryCorollary

/-- **The corollary** (l.3042–3050) for an acausal slice, the lines of `M` off the slice being any that `C` allows. `Σ = (S, A₀)`
as in `GX.SurgeryCorollary.surgery_corollary_smooth`. `M` regular Hausdorff and second countable, `A` any singular
structure at κ = −1, `C` its Causality of record; `S₀ ≃ₜ T` closed, edgeless, acausal, rough or not, its points
regular or on particles; `p ∈ S₀` on a particle of cone angle `θ`. -/
theorem surgery_corollary_of_isAcausal {S : Type*} [TopologicalSpace S] {θ : ℝ} {A₀ : SingularHSStructure S}
    {T₀ Hm Hp Cm Cp : Set S} {f : GTilde} (hA₀ : IsRegularSphere A₀) (hP : Thierry.RegularPicture A₀ T₀ Hm Hp Cm Cp)
    (hf : HasHolonomy A₀ Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ)
    {M : Type*} [TopologicalSpace M] [T3Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M}
    {C : Causal.Causality M} (hC : C.toPrecausality = A.precausality) {S₀ : Set M} (hcl : IsClosed S₀)
    (hS : A.IsEdgeless S₀) (hac : C.IsAcausal S₀) (hreg : ∀ x ∈ S₀, IsRegularOrParticle A x)
    {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) {p : M} (hpS : p ∈ S₀)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia p Δ)
    (hq : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hΓ : Γ.coneAngle = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A₀ ∧ IsLiftedSingularHSSurface S B) ∧
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A₀ → IsLiftedSingularHSSurface S B →
        ∀ x ∈ (Susp.O : Set (Susp S)), ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x,
          ∃ (U : Set M) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧
            IsSurgeryPair (IsSmoothSpacelikeSurface A) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C T p B x
              U C₀ := by
  obtain ⟨h1, h0, h2⟩ := ConeSliceSmooth.cone_slice_smooth hA₀ hP hf he hθ
  refine ⟨h1, fun B hB hB' x hx O hO O₀ hO₀ => ?_⟩
  haveI : Fact (0 < θ) := ⟨h0⟩
  obtain ⟨N, Ψ, -, -, -, -, h3⟩ := h2 B hB hB' x hx 0
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_flat_isSlabFor_of_isAcausal hC hcl hS hac hreg hT hpS isOpen_univ
    (subset_univ _) hv hq hΓ 0
  obtain ⟨r₁, m1, m2⟩ := g4 O hO
  obtain ⟨r₀, k1, -, k2⟩ := h3 O₀ hO₀
  have hr : 0 < min r₀ r₁ := lt_min k1 m1
  obtain ⟨Sm₀, Sp₀, C₀, c1, c2⟩ := k2 (min r₀ r₁ / 2) (min r₀ r₁) (half_pos hr) (half_lt_self hr) (min_le_left _ _)
  obtain ⟨n1, M', Sm, Sp, n2, n3, n4, -, n5⟩ :=
    m2 (min r₀ r₁ / 2) (min r₀ r₁) (half_pos hr) (half_lt_self hr) (min_le_right _ _)
  obtain ⟨hsub, hxx, e1, e2, e3⟩ := c1.toIsConeSlice.emb
  obtain ⟨Θ, f1, f2, f3⟩ := exists_homeo_of_embedding_of_isIso e1 g3 (fun _ hz => hz.1.1) (n5.trans e2.symm)
  refine ⟨_, C₀, n1, c2, isSmoothCylindricalFor_lt_iff.2 (isSmoothCylindrical_of_isSlabFor n2 n3 n4),
    isCylindricalWith_of_isConeSlice c1.toIsConeSlice c1.smooth_past c1.smooth_future, Θ, f2, f3, hxx, ?_⟩
  have := f1 ⟨x, hxx⟩
  rw [e3, ← g2] at this
  exact g.injOn (Θ ⟨x, hxx⟩).2.1.1 g1 this

/-- **The corollary with the printed notions**, for a particle structure: `M` Hausdorff and second countable, `S₀` a
space-like surface of record, `C¹` off the lines, acausal for the curves of record. The hypotheses on `S₀` hold for a
Cauchy surface of record; for a rough one see `isEdgeless_of_isTopCauchySurfaceFor`. -/
theorem surgery_corollary_of_isSpacelikeSurface {S : Type*} [TopologicalSpace S] {θ : ℝ} {A₀ : SingularHSStructure S}
    {T₀ Hm Hp Cm Cp : Set S} {f : GTilde} (hA₀ : IsRegularSphere A₀) (hP : Thierry.RegularPicture A₀ T₀ Hm Hp Cm Cp)
    (hf : HasHolonomy A₀ Cp f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) (hθ : GTilde.angle f = θ)
    {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] {A : SingularKStructure (-1) M}
    {C : Causal.Causality M} (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) {S₀ : Set M}
    (hS : A.IsSpacelikeSurface S₀) (hac : A.IsAcausal S₀)
    {T : Type*} [TopologicalSpace T] (hT : Nonempty (S₀ ≃ₜ T)) {p : M} (hpS : p ∈ S₀)
    {L : Type} [TopologicalSpace L] {Γ : GammaLinkCircle L} {Δ : Γ.DevData} (hv : A.IsSingLinePointVia p Δ)
    (hq : Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0) (hΓ : Γ.coneAngle = θ) :
    (∃ B : LiftedSingularHSStructure S, B.toSingular = A₀ ∧ IsLiftedSingularHSSurface S B) ∧
      ∀ B : LiftedSingularHSStructure S, B.toSingular = A₀ → IsLiftedSingularHSSurface S B →
        ∀ x ∈ (Susp.O : Set (Susp S)), ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x,
          ∃ (U : Set M) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧
            IsSurgeryPair (IsSmoothSpacelikeSurface A) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C T p B x
              U C₀ := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  exact surgery_corollary_of_isAcausal hA₀ hP hf he hθ hC hS.1 hS.2.1 (isAcausal_of_record hC hac) (fun x _ => hA x)
    hT hpS hv hq hΓ

end Corollary

/-! ## 8. A slice that is only closed and space-like: the first sentence is false in `AdS₃` -/

section ClosedCurves

/-- **If `p ≪ y ≪ p` for every `y`, no neighbourhood of `p` is cylindrical**, for any class of surfaces and any
relation: the two slices would both be `∂U`. -/
theorem isCylindricalWith_false {M : Type*} [TopologicalSpace M] {P : Set M → Prop} {R : M → M → Prop}
    {T : Type*} [TopologicalSpace T] {p : M} {U : Set M} (h : ∀ y, R p y ∧ R y p)
    (hU : IsCylindricalWith P R T p U) : False := by
  obtain ⟨-, -, -, ⟨d⟩, -, Sm, Sp, -, -, hd, -, -, -, h1, h2⟩ := hU
  have e1 : {y | R p y} = univ := eq_univ_of_forall fun y => (h y).1
  have e2 : {y | R y p} = univ := eq_univ_of_forall fun y => (h y).2
  rw [e1, univ_inter, inter_univ] at h1
  rw [e2, univ_inter, inter_univ] at h2
  have hz := (d.symm 0).2.1
  exact disjoint_left.1 hd (by rw [h2]; exact hz) (by rw [h1]; exact hz)

theorem isCylindrical_false {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
    {C : Causal.Causality M} {T : Type*} [TopologicalSpace T] {p : M} {U : Set M}
    (h : ∀ y, C.lt ⊤ p y ∧ C.lt ⊤ y p) (hU : A.IsCylindrical C T p U) : False :=
  isCylindricalWith_false h (isCylindricalFor_lt_iff.2 hU)

/-- At such a point the conclusion of the corollary fails too. -/
theorem isSurgeryPair_false {M : Type*} [TopologicalSpace M] {S : Type*} [TopologicalSpace S]
    {P : Set M → Prop} {P₀ : Set (Susp S) → Prop} {A : SingularKStructure (-1) M} {C : Causal.Causality M}
    {T : Type*} [TopologicalSpace T] {p : M} {B : LiftedSingularHSStructure S} {x : Susp S} {U : Set M}
    {C₀ : Set (Susp S)} (h : ∀ y, C.lt ⊤ p y ∧ C.lt ⊤ y p)
    (hU : SurgeryCorollary.IsSurgeryPair P P₀ A C T p B x U C₀) : False :=
  isCylindricalWith_false h hU.cylindrical

/-- **`AdS₃` itself**, the quadric `X₋₁`, with the identity chart and no singular line. -/
def adsQuadricStructure : SingularKStructure (-1) (kModel (-1) 2) where
  sing := ∅
  atlas := {OpenPartialHomeomorph.refl _}
  compatible := by
    intro e he e' he'
    rw [mem_singleton_iff] at he he'
    subst he he'
    rw [OpenPartialHomeomorph.refl_symm, OpenPartialHomeomorph.refl_trans]
    exact StructureGroupoid.id_mem _
  support_eq := by
    ext x
    simp only [compl_empty, mem_univ, iff_true]
    exact mem_support.2 ⟨_, mem_singleton _, by simp⟩

/-- A time-like curve of `ũAdS₃` goes to one of `AdS₃`. -/
theorem isCurve_adsCover {γ : ℝ → AdSCover 2} (h : adsCoverStructure.IsCurve (KLt (-1)) γ) :
    adsQuadricStructure.IsCurve (KLt (-1)) fun s => adsCover (γ s) := by
  obtain ⟨hc, hloc⟩ := (adsCoverStructure_isCurve_iff (isKInvariant_klt (-1))).1 h
  refine ⟨continuous_adsCover.comp_continuousOn hc, fun s hs _ => ?_, fun s _ hl => absurd hl.1 (notMem_empty _)⟩
  obtain ⟨ε, hε, hw⟩ := hloc s hs
  exact ⟨_, mem_singleton _, ε, hε, fun t ht => ⟨trivial, fun t' ht' h => hw t ht t' ht' h⟩⟩

/-- **In `AdS₃` every point is in the chronological future of every point.** -/
theorem lt_adsQuadric {C : Causal.Causality (kModel (-1) 2)}
    (hC : C.toPrecausality = adsQuadricStructure.precausality) (p q : kModel (-1) 2) : C.lt ⊤ p q := by
  obtain ⟨z, rfl⟩ := surjective_adsCover p
  obtain ⟨w, rfl⟩ := surjective_adsCover q
  obtain ⟨n, hn⟩ := exists_nat_gt ((adsStaticHomeo z).1 - (adsStaticHomeo w).1 +
    dist (adsStaticHomeo z).2 (adsStaticHomeo w).2)
  have hlt : adsCoverCausality.lt ⊤ z (adsDeck n w) := by
    refine isCausalIso_adsStaticHomeo.lt_top_iff.2 ?_
    rw [Causal.staticCausality.lt_top_iff]
    have h1 : (adsStaticHomeo (adsDeck n w)).2 = (adsStaticHomeo w).2 := rfl
    have h2 : (adsStaticHomeo (adsDeck n w)).1 = (adsStaticHomeo w).1 + 2 * Real.pi * (n : ℤ) := angle_adsDeck n w
    rw [h1, h2]
    have h3 : (n : ℝ) ≤ 2 * Real.pi * (n : ℤ) := by
      push_cast
      nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  obtain ⟨γ, hγ, -, h0, h1⟩ := curveJoin_of_lt (A := adsCoverStructure) rfl hlt
  refine (lt_iff_of_toPrecausality hC ⊤ _ _).2 (.single ⟨_, isCurve_adsCover hγ, fun _ _ => trivial, ?_, ?_⟩)
  · simp only [h0]
  · simp only [h1]; exact adsCover_adsDeck n w

/-- The covering map over `{|angle| < π/2}`, an isometry of record onto `{x₀ > 0}`. -/
def adsCoverChart : OpenPartialHomeomorph (AdSCover 2) (kModel (-1) 2) where
  toFun := adsCover
  invFun := adsChartInv 0
  source := adsChart 0
  target := kAffineHalf 0
  map_source' _ hz := mem_kAffineHalf_adsCover hz
  map_target' q _ := adsChartInv_mem 0 q
  left_inv' _ hz := adsChartInv_adsCover hz
  right_inv' _ hq := adsCover_adsChartInv hq
  open_source := isOpen_adsChart 0
  open_target := by
    unfold kAffineHalf
    exact isOpen_lt continuous_const (continuous_const.mul (continuous_fst.comp continuous_subtype_val))
  continuousOn_toFun := continuous_adsCover.continuousOn
  continuousOn_invFun := continuousOn_adsChartInv 0

theorem isIso_adsCoverChart : adsCoverStructure.IsIso adsQuadricStructure adsCoverChart := by
  refine ⟨fun _ _ => Iff.rfl, fun x _ _ e he hxe e' he' _ => ?_⟩
  rw [mem_singleton_iff.1 he']
  have he2 : e ∈ (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2) := he
  rw [maximalAtlas_adsCover] at he2
  obtain ⟨g, hg⟩ := he2 x hxe
  refine ⟨g, hg.mono fun y hy => ?_⟩
  have h : adsCover y = g • e y := by simpa [chartAt_self_eq] using hy
  exact h

/-- The slice `{t = 0, x₀ > 0}` of `AdS₃`. -/
def adsQuadricSlice : Set (kModel (-1) 2) := {q | (q : KAmb 2).2.1 = 0 ∧ 0 ≤ (q : KAmb 2).1}

theorem image_adsSlice : adsCoverChart '' adsSlice 0 = adsQuadricSlice := by
  ext q
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz' : z.angle = 0 := hz
    show (adsCoverMap z).2.1 = 0 ∧ 0 ≤ (adsCoverMap z).1
    simp only [adsCoverMap, hz', Real.sin_zero, mul_zero, Real.cos_zero, mul_one, true_and]
    exact (adsRad_pos _).le
  · rintro ⟨h1, h2⟩
    refine ⟨AdSCover.mk 0 (q : KAmb 2).2.2, rfl, Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))⟩
    · have := fst_sq_add_sq_of_mem q.2
      rw [h1] at this
      show adsRad (q : KAmb 2).2.2 * Real.cos 0 = (q : KAmb 2).1
      rw [Real.cos_zero, mul_one]
      nlinarith [adsRad_pos (q : KAmb 2).2.2]
    · show adsRad (q : KAmb 2).2.2 * Real.sin 0 = (q : KAmb 2).2.1
      rw [Real.sin_zero, mul_zero, h1]

/-- **The first sentence of the remark is false for a slice that is only closed and space-like**: `AdS₃` is a
regular AdS spacetime, homeomorphic to `(𝕊¹ × ℝ) × ℝ`; the disc `Σ = {t = 0, x₀ > 0}` is a closed space-like
surface, `C^∞`; and no point of `AdS₃` has a cylindrical neighbourhood, of any type `T`. -/
theorem adsQuadric_instance :
    adsQuadricStructure.IsParticleStructure ∧ T2Space (kModel (-1) 2) ∧ SecondCountableTopology (kModel (-1) 2) ∧
      Nonempty (kModel (-1) 2 ≃ₜ (Circle × ℝ) × ℝ) ∧ IsSmoothSpacelikeSurface adsQuadricStructure adsQuadricSlice ∧
      adsQuadricSlice.Nonempty ∧ Nonempty (adsQuadricSlice ≃ₜ ℂ) ∧
      ∃ C : Causal.Causality (kModel (-1) 2), C.toPrecausality = adsQuadricStructure.precausality ∧
        ∀ (p : kModel (-1) 2) (T : Type) (_ : TopologicalSpace T),
          (∀ U, ¬ adsQuadricStructure.IsCylindrical C T p U) ∧
            ¬ (𝓝 p).HasBasis (adsQuadricStructure.IsCylindrical C T p) id := by
  have hA : adsQuadricStructure.IsParticleStructure := fun x hx => absurd hx (notMem_empty x)
  have hsrc : adsSlice 0 ⊆ adsCoverChart.source := fun z hz => by
    have hz' : z.angle = 0 := hz
    show _ < z.angle ∧ z.angle < _
    rw [hz']; push_cast; constructor <;> nlinarith [Real.pi_pos]
  have hcl : IsClosed adsQuadricSlice :=
    (isClosed_eq ((continuous_fst.comp continuous_snd).comp continuous_subtype_val) continuous_const).inter
      (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val))
  have L : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ := ContinuousLinearEquiv.ofFinrankEq (by simp)
  have L' : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Complex.finrank_real_complex])
  refine ⟨hA, inferInstance, inferInstance, ⟨kCircleHomeo.symm.trans (((Homeomorph.refl Circle).prodCongr
    L.toHomeomorph).trans (Homeomorph.prodAssoc _ _ _).symm)⟩, isSmoothSpacelikeSurface_iff.2 ⟨?_, ?_⟩, ?_, ?_, _,
    adsQuadricStructure.adsParticleCausality_toPrecausality hA, fun p T _ => ?_⟩
  · rw [← image_adsSlice]
    exact isIso_adsCoverChart.isSpacelikeSurface_image hsrc (adsCoverStructure_isSpacelikeSurface_adsSlice 0)
      (by rw [image_adsSlice]; exact hcl)
  · have := isSpacelikeSmooth_image isIso_adsCoverChart hsrc (fun _ _ h => h.elim) (isSpacelikeSmooth_adsSlice 0)
    rw [image_adsSlice] at this
    convert this using 1
    exact inter_eq_left.2 fun _ _ h => h.elim
  · rw [← image_adsSlice]; exact (adsSlice_nonempty 0).image _
  · let E : adsQuadricSlice ≃ₜ EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun q => (q : KAmb 2).2.2
        invFun := fun y => ⟨adsCover (AdSCover.mk 0 y), image_adsSlice ▸ ⟨_, rfl, rfl⟩⟩
        left_inv := fun q => by
          obtain ⟨z, hz, hq⟩ := image_adsSlice.symm.subset q.2
          have hz' : z = AdSCover.mk 0 z.space := AdSCover.ext_iff'.2 ⟨hz, rfl⟩
          have hq' : adsCover z = q := hq
          have hs : (q : KAmb 2).2.2 = z.space := by rw [← hq']; rfl
          refine Subtype.ext ?_
          show adsCover (AdSCover.mk 0 (q : KAmb 2).2.2) = q
          rw [hs, ← hz', hq']
        right_inv := fun y => rfl
        continuous_toFun := continuous_snd.comp (continuous_snd.comp (continuous_subtype_val.comp
          continuous_subtype_val))
        continuous_invFun := (continuous_adsCover.comp (AdSCover.continuous_mk.comp
          (continuous_const.prodMk continuous_id))).subtype_mk _ }
    exact ⟨E.trans L'.toHomeomorph⟩
  · have hU : ∀ U, ¬ adsQuadricStructure.IsCylindrical (adsQuadricStructure.adsParticleCausality hA) T p U :=
      fun U hU => isCylindrical_false (fun y => ⟨lt_adsQuadric rfl p y, lt_adsQuadric rfl y p⟩) hU
    refine ⟨hU, fun hb => ?_⟩
    obtain ⟨U, h, -⟩ := hb.mem_iff.1 (univ_mem : univ ∈ 𝓝 p)
    exact hU U h

end ClosedCurves

/-! ## 9. A spacetime homeomorphic to `S × ℝ` with a particle and no Cauchy surface -/

section Cut

/-- **A causal curve without limit in `W` at either end is inextensible**, for any Causality. -/
theorem inextensible_of_no_limit {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {W : Opens M}
    {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn W I c)
    (hup : ∀ q ∈ W, ∃ N ∈ 𝓝 q, ∀ s₀ ∈ I, ∃ s ∈ I, s₀ ≤ s ∧ c s ∉ N)
    (hdn : ∀ q ∈ W, ∃ N ∈ 𝓝 q, ∀ s₀ ∈ I, ∃ s ∈ I, s ≤ s₀ ∧ c s ∉ N) : C.Inextensible W I c := by
  refine ⟨hc, ?_⟩
  rintro ⟨I', c', hc', ⟨φ, hφ, hφm, hφo, hφe⟩, t', ht', hg⟩
  have hcont : ContinuousOn c' I' := fun t ht => by
    by_contra hn
    rw [ContinuousWithinAt, tendsto_def] at hn
    push Not at hn
    obtain ⟨N, hN, hn⟩ := hn
    obtain ⟨O, hON, hO, htO⟩ := mem_nhds_iff.1 hN
    refine hn ?_
    -- near `t`, `c'` is a curve on a segment of `I'` that is a neighbourhood of `t` in `I'`
    have key : ∃ a ∈ I', ∃ b ∈ I', a ≤ t ∧ t ≤ b ∧ Icc a b ∈ 𝓝[I'] t := by
      have h1 : ∃ a ∈ I', a ≤ t ∧ Ici a ∈ 𝓝[I'] t := by
        by_cases h : ∃ a ∈ I', a < t
        · obtain ⟨a, ha, hat⟩ := h
          exact ⟨a, ha, hat.le, mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds hat)⟩
        · push Not at h
          exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin h⟩
      have h2 : ∃ b ∈ I', t ≤ b ∧ Iic b ∈ 𝓝[I'] t := by
        by_cases h : ∃ b ∈ I', t < b
        · obtain ⟨b, hb, htb⟩ := h
          exact ⟨b, hb, htb.le, mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds htb)⟩
        · push Not at h
          exact ⟨t, ht, le_rfl, mem_of_superset self_mem_nhdsWithin h⟩
      obtain ⟨a, ha, hat, h1⟩ := h1
      obtain ⟨b, hb, htb, h2⟩ := h2
      exact ⟨a, ha, b, hb, hat, htb, inter_mem h1 h2⟩
    obtain ⟨a, ha, b, hb, hat, htb, hab⟩ := key
    have h3 := (Causal.CurveOn.continuousOn C.isRelFamily_le (hc'.curve a ha b hb)) t ⟨hat, htb⟩
    have h4 := h3 hN
    rw [mem_map, mem_nhdsWithin] at h4
    obtain ⟨V, hV, htV, hVs⟩ := h4
    filter_upwards [hab, mem_nhdsWithin_of_mem_nhds (hV.mem_nhds htV)] with s h5 h6 using hVs ⟨h6, h5⟩
  obtain ⟨s₁, hs₁⟩ := hc.nonempty
  have hside : (∀ s ∈ I, φ s < t') ∨ ∀ s ∈ I, t' < φ s := by
    by_contra hn
    push Not at hn
    obtain ⟨⟨a, ha, h1⟩, b, hb, h2⟩ := hn
    obtain ⟨s, hs, hst⟩ := hφo.out ⟨b, hb, rfl⟩ ⟨a, ha, rfl⟩ ⟨h2, h1⟩
    exact hg s hs (by rw [← hst, hφe s hs])
  have hne : (φ '' I).Nonempty := ⟨_, s₁, hs₁, rfl⟩
  rcases hside with hside | hside
  · have hbd : BddAbove (φ '' I) := ⟨t', by rintro _ ⟨s, hs, rfl⟩; exact (hside s hs).le⟩
    set σ := sSup (φ '' I) with hσ
    have hle : ∀ s ∈ I, φ s ≤ σ := fun s hs => le_csSup hbd ⟨s, hs, rfl⟩
    have hσI : σ ∈ I' := hc'.ordConnected.out (hφm hs₁) ht'
      ⟨hle _ hs₁, csSup_le hne (by rintro _ ⟨s, hs, rfl⟩; exact (hside s hs).le)⟩
    obtain ⟨N, hN, hnl⟩ := hup _ (hc'.mem hσI)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont σ hσI hN)
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (show σ - δ < σ by linarith)
    obtain ⟨s, hs, hss, hsN⟩ := hnl s₀ hs₀
    have h1 := hφ.monotoneOn hs₀ hs hss
    refine hsN ?_
    rw [← hφe s hs]
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hle s hs], hφm hs⟩
  · have hbd : BddBelow (φ '' I) := ⟨t', by rintro _ ⟨s, hs, rfl⟩; exact (hside s hs).le⟩
    set σ := sInf (φ '' I) with hσ
    have hle : ∀ s ∈ I, σ ≤ φ s := fun s hs => csInf_le hbd ⟨s, hs, rfl⟩
    have hσI : σ ∈ I' := hc'.ordConnected.out ht' (hφm hs₁)
      ⟨le_csInf hne (by rintro _ ⟨s, hs, rfl⟩; exact (hside s hs).le), hle _ hs₁⟩
    obtain ⟨N, hN, hnl⟩ := hdn _ (hc'.mem hσI)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhdsWithin_iff.1 (hcont σ hσI hN)
    obtain ⟨_, ⟨s₀, hs₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (show σ < σ + δ by linarith)
    obtain ⟨s, hs, hss, hsN⟩ := hnl s₀ hs₀
    have h1 := hφ.monotoneOn hs hs₀ hss
    refine hsN ?_
    rw [← hφe s hs]
    exact hsub ⟨by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hle s hs], hφm hs⟩

variable {X : Type} [MetricSpace X]

/-- `ℝ × X` less the vertical half-line `{(s, b) | 1 ≤ s}`. -/
def cutOpens (b : X) : Opens (ℝ × X) where
  carrier := {z | z.1 < 1 ∨ z.2 ≠ b}
  is_open' := (isOpen_lt continuous_fst continuous_const).union (isOpen_ne_fun continuous_snd continuous_const)

theorem mem_cutOpens {b : X} {z : ℝ × X} : z ∈ cutOpens b ↔ z.1 < 1 ∨ z.2 ≠ b := Iff.rfl

/-- The path that waits at `g 0` until `s₁` and follows `g` in a time `ℓ`. -/
def wait (g : ℝ → X) (s₁ ℓ s : ℝ) : X := g (max 0 (min 1 ((s - s₁) / ℓ)))

theorem clamp_mem (u : ℝ) : max 0 (min 1 u) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem dist_wait {g : ℝ → X} {x y : X} (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    dist (g s) (g s') = |s - s'| * dist x y) {s₁ ℓ : ℝ} (hℓ : 0 < ℓ) (hd : dist x y ≤ ℓ) (s s' : ℝ) :
    dist (wait g s₁ ℓ s) (wait g s₁ ℓ s') ≤ 1 * |s - s'| := by
  rw [wait, wait, hg _ (clamp_mem _) _ (clamp_mem _), one_mul]
  have h1 : |max 0 (min 1 ((s - s₁) / ℓ)) - max 0 (min 1 ((s' - s₁) / ℓ))| ≤ |(s - s₁) / ℓ - (s' - s₁) / ℓ| := by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simp) ?_)
    exact (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simp) le_rfl)
  have h2 : (s - s₁) / ℓ - (s' - s₁) / ℓ = (s - s') / ℓ := by ring
  rw [h2, abs_div, abs_of_pos hℓ] at h1
  calc _ ≤ |s - s'| / ℓ * ℓ := mul_le_mul h1 hd dist_nonneg (by positivity)
    _ = |s - s'| := by field_simp

/-- It is away from `x` after `s₁`. -/
theorem wait_ne {g : ℝ → X} {x y : X} (hg : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
    dist (g s) (g s') = |s - s'| * dist x y) (h0 : g 0 = x) (hxy : x ≠ y) {s₁ ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s₁ < s) :
    wait g s₁ ℓ s ≠ x := fun h => by
  have h1 := hg _ (clamp_mem ((s - s₁) / ℓ)) 0 ⟨le_rfl, zero_le_one⟩
  have h2 : 0 < (s - s₁) / ℓ := div_pos (by linarith) hℓ
  have h3 : 0 < max 0 (min 1 ((s - s₁) / ℓ)) := lt_max_of_lt_right (lt_min one_pos h2)
  rw [show g (max 0 (min 1 ((s - s₁) / ℓ))) = x from h, h0, dist_self, sub_zero, abs_of_pos h3] at h1
  exact (mul_pos h3 (dist_pos.2 hxy)).ne h1

omit [MetricSpace X] in
theorem wait_of_le {g : ℝ → X} {s₁ ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s ≤ s₁) : wait g s₁ ℓ s = g 0 := by
  rw [wait, max_eq_left ((min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hℓ.le))]

omit [MetricSpace X] in
theorem wait_of_ge {g : ℝ → X} {s₁ ℓ s : ℝ} (hℓ : 0 < ℓ) (hs : s₁ + ℓ ≤ s) : wait g s₁ ℓ s = g 1 := by
  rw [wait, min_eq_left (by rw [le_div_iff₀ hℓ]; linarith), max_eq_right zero_le_one]

variable [Causal.GeodesicSpace X]

/-- A `1`-Lipschitz graph in the cut spacetime, over an interval, is a causal curve. -/
theorem causalCurveIn_graph {b : X} {I : Set ℝ} (hI : I.Nonempty) (hIo : I.OrdConnected) {γ : ℝ → X}
    (hγ : ∀ s s', dist (γ s) (γ s') ≤ 1 * |s - s'|) (hm : ∀ s ∈ I, ((s, γ s) : ℝ × X) ∈ cutOpens b) :
    (Causal.staticCausality X).CausalCurveIn (cutOpens b) I fun s => (s, γ s) :=
  ⟨hI, hIo, fun _ ha _ hb => Causal.staticCausality.causalCurveOn_graph
    ⟨fun s _ s' _ => hγ s s', fun s hs => hm s (hIo.out ha hb hs)⟩⟩

omit [Causal.GeodesicSpace X] in
/-- No limit where the time is unbounded. -/
theorem no_limit_up {I : Set ℝ} {γ : ℝ → X} (h : ∀ B, ∀ s₀ ∈ I, ∃ s ∈ I, s₀ ≤ s ∧ B < s) (q : ℝ × X) :
    ∃ N ∈ 𝓝 q, ∀ s₀ ∈ I, ∃ s ∈ I, s₀ ≤ s ∧ ((s, γ s) : ℝ × X) ∉ N := by
  refine ⟨{z | z.1 < q.1 + 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds (by simp), fun s₀ hs₀ => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := h (q.1 + 1) s₀ hs₀
  exact ⟨s, hs, h1, not_lt.2 h2.le⟩

omit [Causal.GeodesicSpace X] in
theorem no_limit_down {I : Set ℝ} {γ : ℝ → X} (h : ∀ B, ∀ s₀ ∈ I, ∃ s ∈ I, s ≤ s₀ ∧ s < B) (q : ℝ × X) :
    ∃ N ∈ 𝓝 q, ∀ s₀ ∈ I, ∃ s ∈ I, s ≤ s₀ ∧ ((s, γ s) : ℝ × X) ∉ N := by
  refine ⟨{z | q.1 - 1 < z.1}, (isOpen_lt continuous_const continuous_fst).mem_nhds (by simp), fun s₀ hs₀ => ?_⟩
  obtain ⟨s, hs, h1, h2⟩ := h (q.1 - 1) s₀ hs₀
  exact ⟨s, hs, h1, not_lt.2 h2.le⟩

/-- **The cut spacetime has no Cauchy surface**, smooth or not: one would meet the line under the cut at `(s₁, b)`,
and a light ray that comes out of the end `(1, b)` of the cut at `(s₂, y)`; an inextensible causal curve goes through
both. -/
theorem isCauchySurfaceOn_cutOpens_false {b b' : X} (hb : b' ≠ b) (S : Set (ℝ × X)) :
    ¬ (Causal.staticCausality X).IsCauchySurfaceOn (cutOpens b) S := by
  intro hS
  obtain ⟨g, g0, g1, hg⟩ := Causal.GeodesicSpace.exists_geodesic b b'
  have hd : 0 < dist b b' := dist_pos.2 hb.symm
  -- the line under the cut
  have k1 : (Causal.staticCausality X).Inextensible (cutOpens b) (Iio 1) fun s => (s, b) := by
    refine inextensible_of_no_limit (causalCurveIn_graph (γ := fun _ => b) ⟨0, mem_Iio.2 zero_lt_one⟩ ordConnected_Iio
      (fun s s' => by simp) fun s hs => Or.inl hs) (fun q hq => ?_) fun q _ => no_limit_down (I := Iio 1)
        (γ := fun _ => b) (fun B s₀ hs₀ => ⟨min s₀ (B - 1), (min_le_left _ _).trans_lt (mem_Iio.1 hs₀), min_le_left _ _,
          (min_le_right _ _).trans_lt (by linarith)⟩) q
    rcases hq with hq | hq
    · refine ⟨{z | z.1 < (q.1 + 1) / 2}, (isOpen_lt continuous_fst continuous_const).mem_nhds
        (by simp only [mem_setOf_eq]; linarith), fun s₀ hs₀ => ⟨max s₀ ((q.1 + 1) / 2), max_lt (mem_Iio.1 hs₀) (by linarith),
          le_max_left _ _, fun h => absurd (mem_setOf_eq ▸ h) (not_lt.2 (le_max_right _ _))⟩⟩
    · exact ⟨{z | z.2 ≠ b}, (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq,
        fun s₀ hs₀ => ⟨s₀, hs₀, le_rfl, fun h => h rfl⟩⟩
  -- the ray out of the end of the cut
  have hw := dist_wait hg (s₁ := 1) hd le_rfl
  have k2 : (Causal.staticCausality X).Inextensible (cutOpens b) (Ioi 1) fun s => (s, wait g 1 (dist b b') s) := by
    refine inextensible_of_no_limit (causalCurveIn_graph ⟨2, by norm_num⟩ ordConnected_Ioi hw
      fun s hs => Or.inr (wait_ne hg g0 hb.symm hd hs)) (fun q _ => no_limit_up (I := Ioi 1) (fun B s₀ hs₀ =>
        ⟨max s₀ (B + 1), lt_max_of_lt_left (mem_Ioi.1 hs₀), le_max_left _ _, lt_max_of_lt_right (by linarith)⟩) q) fun q hq => ?_
    rcases hq with hq | hq
    · exact ⟨{z | z.1 < 1}, (isOpen_lt continuous_fst continuous_const).mem_nhds hq,
        fun s₀ hs₀ => ⟨s₀, hs₀, le_rfl, fun h => lt_asymm h (mem_Ioi.1 hs₀)⟩⟩
    · have hqb : 0 < dist q.2 b := dist_pos.2 hq
      refine ⟨{z | dist q.2 b / 2 < dist z.2 b}, (isOpen_lt continuous_const (by fun_prop)).mem_nhds
        (by simp only [mem_setOf_eq]; linarith), fun s₀ hs₀ => ⟨min s₀ (1 + dist q.2 b / 2), lt_min (mem_Ioi.1 hs₀)
          (by linarith), min_le_left _ _, fun hc => absurd (mem_setOf_eq ▸ hc) (not_lt.2 ?_)⟩⟩
      have h1 := hw (min s₀ (1 + dist q.2 b / 2)) 1
      rw [wait_of_le hd (s := 1) le_rfl, g0, one_mul, abs_of_pos (by
        have : (1 : ℝ) < min s₀ (1 + dist q.2 b / 2) := lt_min (mem_Ioi.1 hs₀) (by linarith)
        linarith)] at h1
      exact h1.trans (by linarith [min_le_right s₀ (1 + dist q.2 b / 2)])
  obtain ⟨_, ⟨⟨s₁, hs₁, rfl⟩, m1⟩, -⟩ := hS _ _ k1
  obtain ⟨_, ⟨⟨s₂, hs₂, rfl⟩, m2⟩, -⟩ := hS _ _ k2
  simp only [mem_Iio, mem_Ioi] at hs₁ hs₂
  set y := wait g 1 (dist b b') s₂ with hy
  have hyb : b ≠ y := (wait_ne hg g0 hb.symm hd hs₂).symm
  have hyd : dist b y ≤ s₂ - s₁ := by
    have h1 := hw 1 s₂
    rw [wait_of_le hd (s := 1) le_rfl, g0, one_mul, abs_sub_comm, abs_of_pos (by linarith)] at h1
    linarith
  -- the curve through the two points
  obtain ⟨h, h0, h1, hh⟩ := Causal.GeodesicSpace.exists_geodesic b y
  have hℓ : 0 < s₂ - s₁ := by linarith
  have k3 : (Causal.staticCausality X).Inextensible (cutOpens b) univ fun s => (s, wait h s₁ (s₂ - s₁) s) := by
    refine inextensible_of_no_limit (causalCurveIn_graph (I := univ) ⟨0, trivial⟩ ordConnected_univ (dist_wait hh hℓ hyd)
      fun s _ => ?_) (fun q _ => no_limit_up (I := univ) (fun B s₀ _ => ⟨max s₀ (B + 1), trivial, le_max_left _ _,
        lt_max_of_lt_right (by linarith)⟩) q) fun q _ => no_limit_down (I := univ) (fun B s₀ _ => ⟨min s₀ (B - 1), trivial,
          min_le_left _ _, (min_le_right _ _).trans_lt (by linarith)⟩) q
    rcases le_or_gt s s₁ with hs | hs
    · exact Or.inl (hs.trans_lt hs₁)
    · exact Or.inr (wait_ne hh h0 hyb hℓ hs)
  have e := (hS _ _ k3).unique ⟨⟨s₁, trivial, by simp only [wait_of_le hℓ le_rfl, h0]⟩, m1⟩
    ⟨⟨s₂, trivial, by simp only [wait_of_ge hℓ (show s₁ + (s₂ - s₁) ≤ s₂ by linarith), h1]; rfl⟩, m2⟩
  have := congrArg Prod.fst e
  simp only at this
  linarith

omit [Causal.GeodesicSpace X] in
/-- **The cut spacetime is homeomorphic to `ℝ × X`**, by a homeomorphism of each vertical. -/
theorem nonempty_cutOpens_homeo (b : X) : Nonempty (cutOpens b ≃ₜ ℝ × X) := by
  set D : ℝ × X → ℝ := fun z => max (1 - z.1) (dist z.2 b) with hD
  have hDc : Continuous D := by fun_prop
  have hDpos : ∀ z ∈ cutOpens b, 0 < D z := fun z hz => hz.elim (fun h => lt_max_of_lt_left (by linarith))
    fun h => lt_max_of_lt_right (dist_pos.2 h)
  set G : ℝ × X → ℝ := fun z => z.1 + (D z)⁻¹ with hG
  have hGc : ∀ z ∈ cutOpens b, ContinuousAt G z := fun z hz =>
    continuousAt_fst.add (hDc.continuousAt.inv₀ (hDpos z hz).ne')
  have hmono : ∀ {s s' : ℝ} {x : X}, ((s', x) : ℝ × X) ∈ cutOpens b → s < s' → G (s, x) < G (s', x) := by
    intro s s' x h' hss
    have h1 : D (s', x) ≤ D (s, x) := max_le_max (by simp only; linarith) le_rfl
    have h2 := inv_anti₀ (hDpos _ h') h1
    simp only [hG]; linarith
  have hdown : ∀ {s s' : ℝ} {x : X}, ((s', x) : ℝ × X) ∈ cutOpens b → s ≤ s' → ((s, x) : ℝ × X) ∈ cutOpens b :=
    fun h' hss => h'.imp (fun h => lt_of_le_of_lt hss h) id
  have hex : ∀ (u : ℝ) (x : X), ∃ s, ((s, x) : ℝ × X) ∈ cutOpens b ∧ G (s, x) = u := by
    intro u x
    obtain ⟨s', h1, h2⟩ : ∃ s', ((s', x) : ℝ × X) ∈ cutOpens b ∧ u ≤ G (s', x) := by
      by_cases hx : x = b
      · have h0 : (0 : ℝ) < (|u| + 2)⁻¹ := by positivity
        have h3 : (|u| + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [abs_nonneg u])
        refine ⟨1 - (|u| + 2)⁻¹, Or.inl (by simp only; linarith), ?_⟩
        have h4 : D (1 - (|u| + 2)⁻¹, x) = (|u| + 2)⁻¹ := by
          simp only [hD, hx, dist_self, sub_sub_cancel]; exact max_eq_left h0.le
        simp only [hG, h4, inv_inv]
        linarith [le_abs_self u]
      · refine ⟨u, Or.inr hx, ?_⟩
        have := inv_pos.2 (hDpos (u, x) (Or.inr hx))
        simp only [hG]; linarith
    have hs : min (min (u - 1) 0) s' ≤ s' := min_le_right _ _
    have h3 : G (min (min (u - 1) 0) s', x) ≤ u := by
      have a1 : min (min (u - 1) 0) s' ≤ u - 1 := (min_le_left _ _).trans (min_le_left _ _)
      have a2 : min (min (u - 1) 0) s' ≤ 0 := (min_le_left _ _).trans (min_le_right _ _)
      have a3 : 1 ≤ D (min (min (u - 1) 0) s', x) := (by simp only; linarith : (1 : ℝ) ≤ 1 - _).trans (le_max_left _ _)
      have a4 := inv_le_one_of_one_le₀ a3
      simp only [hG]; linarith
    obtain ⟨s, hs1, hs2⟩ := intermediate_value_Icc hs (f := fun s => G (s, x)) (fun s hs => by
      have := hGc (s, x) (hdown h1 hs.2)
      exact (ContinuousAt.comp (f := fun s : ℝ => ((s, x) : ℝ × X)) this (by fun_prop)).continuousWithinAt) ⟨h3, h2⟩
    exact ⟨s, hdown h1 hs1.2, hs2⟩
  choose σ hσ hσG using hex
  have huniq : ∀ {s : ℝ} {u : ℝ} {x : X}, ((s, x) : ℝ × X) ∈ cutOpens b → G (s, x) = u → σ u x = s := by
    intro s u x hs hu
    rcases lt_trichotomy (σ u x) s with h | h | h
    · have := hmono hs h; rw [hσG, hu] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := hmono (hσ u x) h; rw [hσG, hu] at this; exact absurd this (lt_irrefl _)
  have hcont : Continuous fun z : ℝ × X => σ z.1 z.2 := by
    rw [continuous_iff_continuousAt]
    rintro ⟨u₀, x₀⟩
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    set s₀ := σ u₀ x₀ with hs₀
    have hO : ∀ᶠ t in 𝓝 s₀, ((t, x₀) : ℝ × X) ∈ cutOpens b :=
      (show Continuous fun t : ℝ => ((t, x₀) : ℝ × X) by fun_prop).continuousAt.preimage_mem_nhds
        ((cutOpens b).isOpen.mem_nhds (hσ u₀ x₀))
    obtain ⟨η, hη, hηO⟩ := Metric.eventually_nhds_iff.1 hO
    set d := min (ε / 2) (η / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdε : d ≤ ε / 2 := min_le_left _ _
    have hdη : d ≤ η / 2 := min_le_right _ _
    have m2 : ((s₀ + d, x₀) : ℝ × X) ∈ cutOpens b := hηO (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; linarith)
    have m1 : ((s₀ - d, x₀) : ℝ × X) ∈ cutOpens b := hdown m2 (by linarith)
    have l1 : G (s₀ - d, x₀) < u₀ := by
      have := hmono (hσ u₀ x₀) (show s₀ - d < σ u₀ x₀ by linarith); rwa [hσG] at this
    have l2 : u₀ < G (s₀ + d, x₀) := by
      have := hmono m2 (show σ u₀ x₀ < s₀ + d by linarith); rwa [hσG] at this
    have c1 : ContinuousAt (fun z : ℝ × X => G (s₀ - d, z.2)) (u₀, x₀) :=
      ContinuousAt.comp (g := G) (f := fun z : ℝ × X => ((s₀ - d, z.2) : ℝ × X)) (hGc _ m1) (by fun_prop)
    have c2 : ContinuousAt (fun z : ℝ × X => G (s₀ + d, z.2)) (u₀, x₀) :=
      ContinuousAt.comp (g := G) (f := fun z : ℝ × X => ((s₀ + d, z.2) : ℝ × X)) (hGc _ m2) (by fun_prop)
    have c3 : ∀ᶠ z : ℝ × X in 𝓝 (u₀, x₀), ((s₀ + d, z.2) : ℝ × X) ∈ cutOpens b :=
      (show Continuous fun z : ℝ × X => ((s₀ + d, z.2) : ℝ × X) by fun_prop).continuousAt.preimage_mem_nhds
        ((cutOpens b).isOpen.mem_nhds m2)
    filter_upwards [c1.eventually_lt continuousAt_fst l1, continuousAt_fst.eventually_lt c2 l2, c3] with z h1 h2 h3
    have k1 : s₀ - d < σ z.1 z.2 := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h | h
      · rw [← h, hσG] at h1; exact lt_irrefl _ h1
      · have := hmono (hdown h3 (by linarith)) h; rw [hσG] at this; linarith
    have k2 : σ z.1 z.2 < s₀ + d := by
      by_contra hn
      rcases (not_lt.1 hn).eq_or_lt with h | h
      · rw [h, hσG] at h2; exact lt_irrefl _ h2
      · have := hmono (hσ z.1 z.2) h; rw [hσG] at this; linarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  refine ⟨{ toFun := fun z => (G z, (z : ℝ × X).2)
            invFun := fun z => ⟨(σ z.1 z.2, z.2), hσ _ _⟩
            left_inv := fun z => Subtype.ext (Prod.ext (huniq z.2 rfl) rfl)
            right_inv := fun z => Prod.ext (hσG _ _) rfl
            continuous_toFun := ?_
            continuous_invFun := (hcont.prodMk continuous_snd).subtype_mk _ }⟩
  refine Continuous.prodMk ?_ (continuous_snd.comp continuous_subtype_val)
  exact continuous_iff_continuousAt.2 fun z => (hGc z z.2).comp continuous_subtype_val.continuousAt

end Cut

/-! ## 10. Instances: a slice through a particle, smooth or rough, in a spacetime without Cauchy surface -/

section Instance

open GX.AnnulusIso GX.EndsProjective GX.SurgeryKey GX.SphHemiCone GX.SliceFlat GX.ParticleChart GX.ConeSlice
open GX.SurgeryCorollary GX.HypPlaneCone

/-- A smooth space-like surface inside an open `W` is one of the restriction. -/
theorem isSmoothSpacelikeSurface_restrict {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
    {W : Opens M} {S : Set M} (hSW : S ⊆ W) (hS : IsSmoothSpacelikeSurface A S) (hne : Nonempty W) :
    IsSmoothSpacelikeSurface (A.restrictOpens W) (Subtype.val ⁻¹' S) := by
  obtain ⟨h1, h2⟩ := isSmoothSpacelikeSurface_iff.1 hS
  refine isSmoothSpacelikeSurface_iff.2 ⟨isSpacelikeSurface_restrict hSW h1 hne, ?_⟩
  set ψ := W.openPartialHomeomorphSubtypeCoe hne
  have htgt : ψ.symm.source = W := W.openPartialHomeomorphSubtypeCoe_target hne
  have := isSpacelikeSmooth_image (A.isIso_restrictOpens_incl W hne).symm (T := S ∩ A.singᶜ)
    (by show _ ⊆ ψ.symm.source; rw [htgt]; exact inter_subset_left.trans hSW) inter_subset_right h2
  convert this using 1
  ext z
  constructor
  · rintro ⟨hz, hs⟩
    exact ⟨z, ⟨hz, hs⟩, ψ.left_inv (by rw [W.openPartialHomeomorphSubtypeCoe_source]; trivial)⟩
  · rintro ⟨q, ⟨hq, hs⟩, rfl⟩
    have e : (ψ (ψ.symm q) : M) = q := ψ.right_inv (show q ∈ ψ.symm.source by rw [htgt]; exact hSW hq)
    exact ⟨show (ψ (ψ.symm q) : M) ∈ S by rw [e]; exact hq, show (ψ (ψ.symm q) : M) ∉ A.sing by rw [e]; exact hs⟩

/-- **Instance**, every `θ > 0`: `M = ℝ × HypPlaneCone θ` less the half-line `{(s, b) | 1 ≤ s}`, `b` off the apex,
with the static Causality; `S₀` the graph of a function `u` of Lipschitz constant `k < 1`, `u(b) < 1`;
`p = (u(apex), apex)` on the particle, of cone angle `θ`; `Σ` as in
`GX.SurgeryCorollary.surgery_corollary_smooth_instance`. `M ≃ₜ S₀ × ℝ`, **`M` has no Cauchy surface**, all the
hypotheses of `nhds_hasBasis_isSmoothCylindrical`, `nhds_hasBasis_isSmoothCylindrical_of_isParticleStructure` and
`surgery_corollary_of_isAcausal` hold at once, with their conclusions. `S₀` may be smooth or not:
`cut_instance_smooth`, `cut_instance_rough`. -/
theorem cut_instance (θ : ℝ) (hθ : 0 < θ) : haveI : Fact (0 < θ) := ⟨hθ⟩
    ∀ (b : HypPlaneCone θ) (_ : b ≠ HypPlaneCone.apex) (u : HypPlaneCone θ → ℝ) (k : ℝ) (_ : k < 1)
      (_ : ∀ x y, |u x - u y| ≤ k * dist x y) (_ : u b < 1),
    let A := (selfConeStructure θ).fuchsK.restrictOpens (cutOpens b)
    let C := sub (Causal.staticCausality (HypPlaneCone θ)) (cutOpens b)
    let S₀ : Set (cutOpens b) := {w | (w : ℝ × HypPlaneCone θ).1 = u (w : ℝ × HypPlaneCone θ).2}
    (T3Space (cutOpens b) ∧ SecondCountableTopology (cutOpens b) ∧ A.IsParticleStructure ∧
      C.toPrecausality = A.precausality ∧ (∀ S, ¬ C.IsCauchySurface S) ∧ Nonempty (cutOpens b ≃ₜ S₀ × ℝ) ∧
      IsClosed S₀ ∧ A.IsEdgeless S₀ ∧ C.IsAcausal S₀ ∧ ∀ x ∈ S₀, IsRegularOrParticle A x) ∧
    ∃ p ∈ S₀, p ∈ A.sing ∧ (𝓝 p).HasBasis (IsSmoothCylindrical A C S₀ p) id ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (Γ : GammaLinkCircle L) (Δ : Γ.DevData), A.IsSingLinePointVia p Δ ∧
        Causal.Flat.minkQ (Γ.pt : Causal.Minkowski 2) < 0 ∧ Γ.coneAngle = θ) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (B : LiftedSingularHSStructure S) (T Hm Hp Cm Cp : Set S) (f : GTilde)
        (x : Susp S), IsLiftedSingularHSSurface S B ∧ IsRegularSphere B.toSingular ∧
        Thierry.RegularPicture B.toSingular T Hm Hp Cm Cp ∧ HasHolonomy B.toSingular Cp f ∧
        (GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) ∧ GTilde.angle f = θ ∧ x ∈ (Susp.O : Set (Susp S)) ∧
        (B.kSuspStructure (-1)).IsInteraction x ∧
        ∀ O ∈ 𝓝 p, ∀ O₀ ∈ 𝓝 x, ∃ (U : Set (cutOpens b)) (C₀ : Set (Susp S)), U ⊆ O ∧ closure C₀ ⊆ O₀ ∧
          IsSurgeryPair (IsSmoothSpacelikeSurface A) (IsSmoothSpacelikeSurface (B.kSuspStructure (-1))) A C S₀ p B x
            U C₀ := by
  haveI : Fact (0 < θ) := ⟨hθ⟩
  intro b hb u k hk hu hub A C S₀
  have hM := isConeMetric_self θ
  have hA : A.IsParticleStructure := (selfConeStructure θ).fuchsK_isParticleStructure.restrictOpens
  have hC0 : (Causal.staticCausality (HypPlaneCone θ)).toPrecausality = (selfConeStructure θ).fuchsK.precausality :=
    (selfConeStructure θ).toPrecausality_staticCausality hM
  have hC : C.toPrecausality = A.precausality := toPrecausality_restrict_toSubtype hC0
  have huc : Continuous u := (LipschitzWith.of_dist_le_mul (K := (max k 0).toNNReal) fun x y => by
    rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right _ _)]
    exact (hu x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).continuous
  have hmem : ∀ x, ((u x, x) : ℝ × HypPlaneCone θ) ∈ cutOpens b := fun x => by
    by_cases hx : x = b
    · exact Or.inl (by rw [hx]; exact hub)
    · exact Or.inr hx
  have hs := isSided_graph hk hu
  have hSW : {p : ℝ × HypPlaneCone θ | p.1 = u p.2} ⊆ cutOpens b := fun z hz => by
    have := hmem z.2; rwa [← show z.1 = u z.2 from hz] at this
  have hcl : IsClosed S₀ := isClosed_eq (by fun_prop) (by fun_prop)
  have hed : A.IsEdgeless S₀ := isEdgeless_restrict hSW (isEdgeless_of_isSided hC0 hs) ⟨⟨_, hmem b⟩⟩
  have hac : C.IsAcausal S₀ := fun x hx y hy h => Subtype.ext
    (hs.isAcausal x hx y hy (Causal.Precausality.le_mono _ le_top (sub_le_iff.1 h)))
  let E : S₀ ≃ₜ HypPlaneCone θ :=
    { toFun := fun w => (w : ℝ × HypPlaneCone θ).2
      invFun := fun x => ⟨⟨(u x, x), hmem x⟩, rfl⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (Prod.ext (Eq.symm w.2) rfl))
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := ((huc.prodMk continuous_id).subtype_mk _).subtype_mk _ }
  obtain ⟨Φ⟩ := nonempty_cutOpens_homeo b
  let p : cutOpens b := ⟨(u HypPlaneCone.apex, HypPlaneCone.apex), hmem HypPlaneCone.apex⟩
  have hreg : ∀ x ∈ S₀, IsRegularOrParticle A x := fun x _ => hA x
  have hT : Nonempty (S₀ ≃ₜ S₀) := ⟨Homeomorph.refl _⟩
  obtain ⟨-, -, -, -, -, -, -, h7, -⟩ := HypPlaneCone.spacetime_particle_corresponding_singular_self θ
  obtain ⟨L, _, Γ, Δ, a1, a2, a3⟩ := h7 (u HypPlaneCone.apex)
  have hv : A.IsSingLinePointVia p Δ := IsSingLinePointVia.restrictOpens a3
  obtain ⟨S, _, B, T, Hm, Hp, Cm, Cp, f, x, hB, hA₀, hP, hf, he, ha, hx, -, hI, -⟩ := GX.AnnulusCollar.instance_collar hθ
  refine ⟨⟨inferInstance, inferInstance, hA, hC, fun S hS => ?_, ⟨(Φ.trans (Homeomorph.prodComm _ _)).trans
    (E.symm.prodCongr (Homeomorph.refl ℝ))⟩, hcl, hed, hac, hreg⟩, p, rfl, ⟨trivial, rfl⟩,
    nhds_hasBasis_isSmoothCylindrical hC hcl hed hac hreg hT rfl, ⟨L, _, Γ, Δ, hv, a2, a1⟩, S, _, B, T, Hm, Hp, Cm, Cp,
    f, x, hB, hA₀, hP, hf, he, ha, hx, hI, (surgery_corollary_of_isAcausal hA₀ hP hf he ha hC hcl hed hac hreg hT
      (p := p) rfl hv a2 a1).2 B rfl hB x hx⟩
  exact isCauchySurfaceOn_cutOpens_false hb.symm _ ((isCauchySurface_restrict_toSubtype_iff _ _ S).1 hS)

/-- **The slice of `cut_instance` may be smooth**: the level `u = 0`. -/
theorem cut_instance_smooth (θ : ℝ) [Fact (0 < θ)] (b : HypPlaneCone θ) :
    IsSmoothSpacelikeSurface ((selfConeStructure θ).fuchsK.restrictOpens (cutOpens b))
      {w | (w : ℝ × HypPlaneCone θ).1 = 0} := by
  have h := isSmoothCauchySurfaceFor_level _ (isConeMetric_self θ)
    ((selfConeStructure θ).toPrecausality_staticCausality (isConeMetric_self θ)) 0
  exact isSmoothSpacelikeSurface_restrict (S := {p : ℝ × HypPlaneCone θ | p.1 = 0})
    (fun z hz => Or.inl (by rw [show z.1 = 0 from hz]; exact one_pos))
    (isSmoothSpacelikeSurface_iff.2 ⟨h.1.2.1, h.2⟩) ⟨⟨(0, b), Or.inl one_pos⟩⟩

/-- **It may be rough**: `u = min(d(·, b), 1)/2`, a graph with a cone point at `(0, b)`, not a space-like surface of
record. -/
theorem cut_instance_rough (θ : ℝ) [Fact (0 < θ)] {b : HypPlaneCone θ} (hb : b ≠ HypPlaneCone.apex) :
    (∀ x y : HypPlaneCone θ, |min (dist x b) 1 / 2 - min (dist y b) 1 / 2| ≤ 1 / 2 * dist x y) ∧
      ¬ ((selfConeStructure θ).fuchsK.restrictOpens (cutOpens b)).IsSpacelikeSurface
        {w | (w : ℝ × HypPlaneCone θ).1 = min (dist (w : ℝ × HypPlaneCone θ).2 b) 1 / 2} := by
  refine ⟨fun x y => ?_, fun h => rough_graph θ hb ?_⟩
  · have h1 := abs_min_sub_min_le_max (dist x b) 1 (dist y b) 1
    rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)] at h1
    have h2 := h1.trans (abs_dist_sub_le x y b)
    rw [show min (dist x b) 1 / 2 - min (dist y b) 1 / 2 =
      1 / 2 * (min (dist x b) 1 - min (dist y b) 1) by ring, abs_mul, abs_of_pos (by norm_num)]
    linarith
  · have e : (Subtype.val : cutOpens b → ℝ × HypPlaneCone θ) ''
        {w | (w : ℝ × HypPlaneCone θ).1 = min (dist (w : ℝ × HypPlaneCone θ).2 b) 1 / 2} =
        {p | p.1 = min (dist p.2 b) 1 / 2} := by
      ext z
      refine ⟨fun ⟨w, hw, e⟩ => e ▸ hw, fun hz => ⟨⟨z, Or.inl ?_⟩, hz, rfl⟩⟩
      have hz' : z.1 = min (dist z.2 b) 1 / 2 := hz
      linarith [min_le_right (dist z.2 b) 1]
    have := isSpacelikeSurface_image_val h (by rw [e]; exact isClosed_eq (by fun_prop) (by fun_prop))
      ⟨⟨(0, b), Or.inl one_pos⟩⟩
    rwa [e] at this

end Instance

end GX.AcausalSlice
