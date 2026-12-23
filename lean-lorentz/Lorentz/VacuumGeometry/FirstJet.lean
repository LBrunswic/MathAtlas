import Lorentz.VacuumRestart
import Lorentz.Hypersurface
import Lorentz.VacuumGeometry.SlabsIn

/-!
# Developments with the same first jet along a hypersurface; the morphism near it

Target T-loc-vacuum-geometry (`programme/roadmap.toml`; layer 3, model `smooth-vacuum`). No label is marked.

* `TimeOrientation.SameFirstJet τM τN ι ι'`: the hypersurfaces `ι : Sig → M` and `ι' : Sig → N` carry the same data to
  first order: a diffeomorphism `φ` from a neighbourhood of `ι(Sig)` onto an open set of `N`, `φ ∘ ι = ι'`, identifies the
  metrics and their first derivatives along `ι(Sig)`, and the time orientations.
* `SameFirstJet.comp_isMorOn`: this relation passes along an injective isometry defined near `ι'(Sig)`.
* `SameFirstJet.val_mfderiv_eq`: it gives the same first fundamental form.
* `SameFirstJet.exists_isMorOn_nhds`: **local uniqueness along the whole hypersurface.** `M` and `N` are globally hyperbolic
  with Cauchy surfaces `ι(Sig)` and `ι'(Sig)`, of a class with `LocalUniqueness`. Then a causally convex neighbourhood
  of `ι(Sig)` has one morphism `f` to `N` with `f ∘ ι = ι'`.

`LocalUniqueness` gives a morphism near each point of `ι(Sig)`. These are glued on the set of the points whose causal
slabs over `ι(Sig)` lie in one of the domains (`Causal.Causality.slabsIn`): a point of two domains is joined to `ι(Sig)`
inside both, and rigidity (Sbierski's Cor 3.2) applies along the way.

## Hypothesis checklist

| Theorem 2.6, second half (`Maximal_GHD2.tex:403–408`) | here |
|---|---|
| two GHDs of the same `(ḡ, k̄)` | two globally hyperbolic spacetimes with Cauchy surfaces that carry the same first jet |
| `M̄` connected | carried, asked by `LocalUniqueness` |
| Hausdorff, second countable | carried: both spaces Hausdorff, `M` second countable |
| `ι(M̄)` a Cauchy surface | ✓ ETT's, for the causal curves; for a spacelike hypersurface it is the notion of the paper's proofs (`CauchyNotions`) |
| a CGHD exists | the neighbourhood `W` and the morphism `f`; that `W` is a development is in `VacuumGeometry/JetData` |
| `Ric = 0` | the class `P` with `LocalUniqueness` |

## SCOPE (disclosed)

* **`(ḡ, k̄)` is not used here.** For smooth embedded spacelike hypersurfaces, `Sig` connected, `SameFirstJet` says that `ḡ` and `k̄` are
  the same: `sameData_iff_exists_firstJetAgree` (`Lorentz/SecondFundamentalForm/Converse.lean`), by Gaussian normal coordinates.
* `φ` is one map, defined near all of `ι(Sig)`, as `LocalUniqueness` asks. By hand this is no restriction compared with one
  `φ` near each point: the 2-jet of `φ` along `ι(Sig)` is determined by `ι'` and the two metrics, so the local maps can be glued
  by a partition of unity, and the result is injective near `ι(Sig)`, `ι(Sig)` and `ι'(Sig)` being closed and embedded.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

open Bundle Set Topology TopologicalSpace Filter Function Module
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Lorentz

universe u v w v' u'

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type v} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M]
  {N : Type v} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) 1 N]
  {Q : Type v} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) 1 Q]
  {gM : Metric E M} {gN : Metric E N} {gQ : Metric E Q}
  {τM : TimeOrientation gM} {τN : TimeOrientation gN} {τQ : TimeOrientation gQ}

private theorem infty_ne_zero : (∞ : ℕ∞ω) ≠ 0 := by simp

private theorem two_le_infty : (2 : ℕ∞ω) ≤ ∞ := show ((2 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

private theorem three_le_infty : (3 : ℕ∞ω) ≤ ∞ := show ((3 : ℕ∞) : ℕ∞ω) ≤ ∞ by exact_mod_cast le_top

/-- An injective smooth morphism on an open set `W` is a diffeomorphism of `W` onto an open set. -/
theorem TimeOrientation.IsMorOn.exists_openPartialHomeomorph [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ N]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [Nonempty N] {W : Opens N} {f : N → Q} (hf : τN.IsMorOn τQ ∞ W f) (hinj : InjOn f W) :
    ∃ χ : OpenPartialHomeomorph N Q, χ.source = W ∧ ⇑χ = f ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ χ.symm χ.target := by
  have h := (hf.inv rfl infty_ne_zero hinj).contMDiffOn
  have ho : IsOpen (f '' W) := ((hf.isEMorphismOn rfl infty_ne_zero).imageOpens W le_rfl).isOpen
  refine ⟨{ toFun := f, invFun := invFunOn f W, source := W, target := f '' W
            map_source' := fun x hx ↦ mem_image_of_mem f hx
            map_target' := fun y hy ↦ invFunOn_mem hy
            left_inv' := hinj.leftInvOn_invFunOn
            right_inv' := fun y hy ↦ invFunOn_eq hy
            open_source := W.isOpen
            open_target := ho
            continuousOn_toFun := hf.contMDiffOn.continuousOn
            continuousOn_invFun := h.continuousOn }, rfl, rfl, hf.contMDiffOn, h⟩

/-- **The first jets agree after an isometry.** `φ` identifies `gM` and `gN` to first order along `S`, and `f` is a morphism
near `φ(S)`; then `f ∘ φ` identifies `gM` and the metric of the target of `f`. -/
theorem FirstJetAgree.comp_isMorOn [IsManifold 𝓘(ℝ, E) ∞ M] {φ : OpenPartialHomeomorph M N}
    (hφ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source) {S : Set M} (hSφ : S ⊆ φ.source)
    (h : FirstJetAgree τM τN φ S) {W : Opens N} {f : N → Q} (hf : τN.IsMorOn τQ ∞ W f) (hSW : ∀ x ∈ S, φ x ∈ W) :
    FirstJetAgree τM τQ (f ∘ φ) S := by
  have hφd : ∀ x ∈ φ.source, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) φ x := fun x hx ↦
    ((hφ x hx).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt infty_ne_zero
  have hd : ∀ x ∈ φ.source, φ x ∈ W → ∀ v : E, (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ φ) x v : E) =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f (φ x) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) φ x v : E) := fun x hx hxW v ↦
    congrArg (fun L : E →L[ℝ] E ↦ L v) (mfderiv_comp x (hf.mdifferentiableAt infty_ne_zero hxW) (hφd x hx))
  have key : ∀ x ∈ S, ∀ e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M, x ∈ e.source →
      gQ.pullCoordIn (f ∘ φ) e =ᶠ[𝓝 (e x)] gN.pullCoordIn φ e := fun x hx e _ hxe ↦ by
    have hc : ContinuousAt e.symm (e x) := e.continuousAt_symm (e.map_source hxe)
    have h1 : φ.source ∩ φ ⁻¹' W ∈ 𝓝 (e.symm (e x)) := by
      rw [e.left_inv hxe]
      exact (φ.isOpen_inter_preimage W.isOpen).mem_nhds ⟨hSφ hx, hSW x hx⟩
    filter_upwards [hc.preimage_mem_nhds h1] with y hy
    ext a b
    rw [Metric.pullCoordIn_apply, Metric.pullCoordIn_apply]
    change gQ.form (f (φ (e.symm y))) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ φ) (e.symm y) (Metric.dsymm e y a) : E)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (f ∘ φ) (e.symm y) (Metric.dsymm e y b) : E) = _
    rw [hd _ hy.1 hy.2, hd _ hy.1 hy.2]
    exact hf.val_mfderiv _ hy.2 _ _
  refine ⟨fun x hx e he hxe ↦ ((key x hx e he hxe).self_of_nhds).trans (h.coordIn_eq x hx e he hxe),
    fun x hx e he hxe ↦ (key x hx e he hxe).fderiv_eq.trans (h.fderiv_eq x hx e he hxe), fun x hx ↦ ?_⟩
  have h1 := (hf.isFutureTimelike_iff infty_ne_zero (hSW x hx)).2 (h.isFutureTimelike x hx)
  exact (iff_of_eq (congrArg (fun a : E ↦ τQ.IsFutureTimelike (x := f (φ x)) a) (hd x (hSφ hx) (hSW x hx) _))).2 h1

/-- **The same data to first order along two hypersurfaces** `ι : Sig → M` and `ι' : Sig → N`: a diffeomorphism `φ` from
a neighbourhood of `ι(Sig)` onto an open subset of `N`, with `φ ∘ ι = ι'`, such that at the points of `ι(Sig)` the metrics `gM`
and `φ^* gN` have the same coefficients with the same first derivatives, in every chart, and `dφ` preserves the time
orientation. Along spacelike hypersurfaces: the same first fundamental form `ḡ`, and the same second fundamental form `k̄` for
the future normals. -/
def TimeOrientation.SameFirstJet (τM : TimeOrientation gM) (τN : TimeOrientation gN) {Sig : Type u'} (ι : Sig → M)
    (ι' : Sig → N) : Prop :=
  ∃ φ : OpenPartialHomeomorph M N, ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ φ.source ∧
    ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ.symm φ.target ∧ range ι ⊆ φ.source ∧ φ ∘ ι = ι' ∧ FirstJetAgree τM τN φ (range ι)

namespace TimeOrientation.SameFirstJet

variable {Sig : Type u'} {ι : Sig → M} {ι' : Sig → N}

theorem refl (τM : TimeOrientation gM) (ι : Sig → M) : τM.SameFirstJet τM ι ι := by
  have h := TimeOrientation.IsMorOn.id τM ∞ ⊤
  have key : ∀ e : OpenPartialHomeomorph M E, gM.pullCoordIn id e = gM.coordIn e := fun e ↦
    funext fun y ↦ h.toIsIsometricOn.pullCoordIn_eq (e := e) (y := y) trivial
  refine ⟨.refl M, contMDiffOn_id, contMDiffOn_id, subset_univ _, rfl, ?_⟩
  change FirstJetAgree τM τM id (range ι)
  refine ⟨fun x _ e _ _ ↦ by rw [key], fun x _ e _ _ ↦ by rw [key], fun x _ ↦ ?_⟩
  rw [mfderiv_id]
  exact τM.isFutureTimelike_field x

/-- **The same first jet, after an injective morphism `f`** defined near the second hypersurface. -/
theorem comp_isMorOn [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [Nonempty N] (h : τM.SameFirstJet τN ι ι') {W : Opens N} {f : N → Q}
    (hf : τN.IsMorOn τQ ∞ W f) (hinj : InjOn f W) (hW : range ι' ⊆ W) : τM.SameFirstJet τQ ι (f ∘ ι') := by
  obtain ⟨φ, h1, h2, h3, rfl, h5⟩ := h
  obtain ⟨χ, hχs, rfl, h6, h7⟩ := hf.exists_openPartialHomeomorph hinj
  have h8 : ∀ x ∈ range ι, φ x ∈ W := by rintro _ ⟨x, rfl⟩; exact hW (mem_range_self x)
  refine ⟨φ.trans χ, ?_, ?_, fun x hx ↦ ?_, rfl, h5.comp_isMorOn h1 h3 hf h8⟩
  · exact h6.comp (h1.mono fun x hx ↦ (φ.trans_source χ ▸ hx).1) fun x hx ↦ (φ.trans_source χ ▸ hx).2
  · rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm]
    exact h2.comp (h7.mono fun x hx ↦ (φ.trans_target χ ▸ hx).1) fun x hx ↦ (φ.trans_target χ ▸ hx).2
  · rw [φ.trans_source χ]
    exact ⟨h3 hx, by rw [mem_preimage, hχs]; exact h8 x hx⟩

/-- **The same first jet gives the same first fundamental form**: `ι^* gM = ι'^* gN` on `Sig`. -/
theorem val_mfderiv_eq [IsManifold 𝓘(ℝ, E) ∞ M] {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
    [TopologicalSpace Sig] [ChartedSpace K Sig] (h : τM.SameFirstJet τN ι ι') {x : Sig}
    (hι : MDifferentiableAt 𝓘(ℝ, K) 𝓘(ℝ, E) ι x) (v w : TangentSpace 𝓘(ℝ, K) x) :
    gN.val (ι' x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι' x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι' x w) =
      gM.val (ι x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x w) := by
  obtain ⟨φ, h1, -, h3, rfl, h5⟩ := h
  have hx := h3 (mem_range_self x)
  rw [mfderiv_comp x (((h1 _ hx).contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt infty_ne_zero) hι]
  exact h5.val_mfderiv (mem_range_self x) _ _

end TimeOrientation.SameFirstJet

/-! ### The morphism near the hypersurface -/

section Near

variable {K : Type w} [NormedAddCommGroup K] [NormedSpace ℝ K]
  {P : ∀ (M : Type v) [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) 1 M], Metric E M → Prop}
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  {Sig : Type v} [TopologicalSpace Sig] [ChartedSpace K Sig] [IsManifold 𝓘(ℝ, K) ∞ Sig] [ConnectedSpace Sig]
  {ι : Sig → M} {ι' : Sig → N}
  (huniq : LocalUniqueness.{u, v, w} E K P) (hgM : gM.IsCkMetric ∞) (hgN : gN.IsCkMetric ∞) (hPM : P M gM) (hPN : P N gN)
  (hι : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ ι) (hιe : IsEmbedding ι) (hιs : gM.IsSpacelikeHypersurface K ι)
  (hι'e : IsEmbedding ι') (hGM : τM.causality.GloballyHyperbolic) (hGN : τN.causality.GloballyHyperbolic)
  (hSM : τM.causality.IsCauchySurface (range ι)) (hSN : τN.causality.IsCauchySurface (range ι'))
include huniq hgM hgN hPM hPN hι hιe hιs hι'e hGM hGN hSM hSN

/-- `LocalUniqueness` for two globally hyperbolic spacetimes whose Cauchy surfaces carry the same first jet: a morphism near
each point. -/
theorem TimeOrientation.SameFirstJet.exists_isMorOn_near (h : τM.SameFirstJet τN ι ι') (x : Sig) :
    ∃ (O : Opens M) (f : M → N), ι x ∈ O ∧ τM.IsMorOn τN ∞ O f ∧ ∀ y : Sig, ι y ∈ O → f (ι y) = ι' y := by
  obtain ⟨φ, h1, h2, h3, rfl, h5⟩ := h
  have h6 : ∀ x : Sig, ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ φ (ι x) := fun x ↦
    (h1 _ (h3 (mem_range_self x))).contMDiffAt (φ.open_source.mem_nhds (h3 (mem_range_self x)))
  have h7 : ContMDiff 𝓘(ℝ, K) 𝓘(ℝ, E) ∞ (φ ∘ ι) := fun x ↦ (h6 x).comp x (hι x)
  have hdM : τM.IsDevelopmentOf K ⊤ ι := ⟨hι, hιe, hιs, fun _ _ ↦ trivial, Causal.Causality.globallyHyperbolicOn_top.2 hGM,
    TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn infty_ne_zero hSM⟩
  have hdN : τN.IsDevelopmentOf K ⊤ (φ ∘ ι) := by
    refine ⟨h7, hι'e, ⟨h7.of_le (by simp), hι'e.injective, hιs.finrank_add_one, fun x v hv ↦ ?_⟩, fun _ _ ↦ trivial,
      Causal.Causality.globallyHyperbolicOn_top.2 hGN,
      TimeOrientation.isTimelikeCauchyOn_of_isCauchySurfaceOn infty_ne_zero hSN⟩
    have h8 := mfderiv_comp x ((h6 x).mdifferentiableAt infty_ne_zero) (hι.mdifferentiable infty_ne_zero x)
    have h9 := h5.val_mfderiv (mem_range_self x) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v) (mfderiv 𝓘(ℝ, K) 𝓘(ℝ, E) ι x v)
    have h10 := hιs.val_pos x v hv
    rw [← h9] at h10
    rw [h8]
    exact h10
  exact huniq hgM hgN hPM hPN τM τN ⊤ ⊤ ι φ h1 h2 h3 h5 hdM hdN x

variable [FiniteDimensional ℝ E] [SecondCountableTopology M]

/-- **Local uniqueness along the whole hypersurface** (Theorem 2.6, second half, from the named hypothesis
`LocalUniqueness`): two globally hyperbolic spacetimes of the class, whose Cauchy surfaces `ι(Sig)`, `ι'(Sig)` carry the same first
jet, have a morphism `f` with `f ∘ ι = ι'` on a causally convex neighbourhood `W` of `ι(Sig)`. -/
theorem TimeOrientation.SameFirstJet.exists_isMorOn_nhds (h : τM.SameFirstJet τN ι ι') :
    ∃ (W : Opens M) (f : M → N), range ι ⊆ W ∧ τM.causality.CausallyConvexIn (W : Set M) ⊤ ∧ τM.IsMorOn τN ∞ W f ∧
      f ∘ ι = ι' := by
  classical
  haveI : IsManifold 𝓘(ℝ, E) 2 M := .of_le (n := ∞) two_le_infty
  haveI : IsManifold 𝓘(ℝ, E) 3 M := .of_le (n := ∞) three_le_infty
  haveI : IsManifold 𝓘(ℝ, E) 3 N := .of_le (n := ∞) three_le_infty
  haveI : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  choose O f hxO hf hfι using
    h.exists_isMorOn_near huniq hgM hgN hPM hPN hι hιe hιs hι'e hGM hGN hSM hSN
  have hA := hgM.a2Facts (τ := τM) (by simp) hGM
  have hac := hSM.isAcausal_of_t1_secondCountable hA.causallyArcConnected
  have hcov : ∀ y, y ∈ τM.causality.Jplus ⊤ (range ι) ∪ τM.causality.Jminus ⊤ (range ι) := fun y ↦
    hSM.mem_Jplus_union_Jminus (W := ⊤) trivial
  let D : Sig → Set M := fun x ↦ τM.causality.slabsIn (range ι) (O x)
  have hDo : ∀ x, IsOpen (D x) := fun x ↦ Causal.Causality.isOpen_slabsIn
    (TimeOrientation.isClosed_le_of_globallyHyperbolic hGM).1 hA.tarentin
    (hA.isCompact_Jplus_inter_Jminus _ hSM) (hA.isCompact_Jminus_inter_Jplus _ hSM) (O x).isOpen
  have hDO : ∀ x, D x ⊆ O x := fun x ↦ Causal.Causality.slabsIn_subset hcov
  have hxD : ∀ x, ι x ∈ D x := fun x ↦ Causal.Causality.mem_slabsIn hGM.1 hac (mem_range_self x) (hxO x)
  -- two of the morphisms agree where both are defined
  have hagree : ∀ x z, ∀ y ∈ D x, y ∈ D z → f x y = f z y := fun x z y hy hy' ↦ by
    obtain ⟨_, ⟨q, rfl⟩, A, hAc, hqA, hyA, hAO⟩ :=
      Causal.Causality.exists_isPreconnected_of_mem_slabsIn hA.causallyArcConnected hcov hy hy'
    let V : Opens M := ⟨connectedComponentIn ((O x : Set M) ∩ O z) (ι q),
      ((O x).isOpen.inter (O z).isOpen).connectedComponentIn⟩
    have hV := connectedComponentIn_subset ((O x : Set M) ∩ O z) (ι q)
    have hqV : ι q ∈ V := mem_connectedComponentIn (hAO hqA)
    refine hιs.eqOn_of_eventuallyEq rfl (hgM.of_le two_le_infty) (hgN.of_le two_le_infty) (n := ∞) two_le_infty (V := V)
      isPreconnected_connectedComponentIn ((hf x).mono fun a ha ↦ (hV ha).1) ((hf z).mono fun a ha ↦ (hV ha).2) hqV ?_
      (hAc.subset_connectedComponentIn hqA hAO hyA)
    filter_upwards [hιe.continuous.continuousAt.preimage_mem_nhds (V.isOpen.mem_nhds hqV)] with a ha
    rw [hfι x a (hV ha).1, hfι z a (hV ha).2]
  let F : M → N := fun y ↦ if hy : ∃ x, y ∈ D x then f hy.choose y else f (Classical.arbitrary Sig) y
  have hF : ∀ x, EqOn (f x) F (D x) := fun x y hy ↦ by
    have h1 : ∃ x, y ∈ D x := ⟨x, hy⟩
    simp only [F, dif_pos h1]
    exact hagree x _ y hy h1.choose_spec
  refine ⟨⟨⋃ x, D x, isOpen_iUnion hDo⟩, F, ?_, Causal.Causality.causallyConvexIn_iUnion_slabsIn hGM.1 hac hcov _,
    .of_locally fun y hy ↦ ?_, funext fun x ↦ ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact mem_iUnion.2 ⟨x, hxD x⟩
  · obtain ⟨x, hx⟩ := mem_iUnion.1 hy
    exact ⟨⟨D x, hDo x⟩, fun a ha ↦ mem_iUnion.2 ⟨x, ha⟩, hx,
      ((hf x).mono (W' := ⟨D x, hDo x⟩) (hDO x)).congr (hF x)⟩
  · exact (hF x (hxD x)).symm.trans (hfι x x (hxO x))

end Near

end Lorentz
