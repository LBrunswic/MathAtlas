import GX.BTZ.SmoothCauchy
import GX.BTZ.CommonRegPrinted
import GX.BTZ.EGeZeroSpearFamily

/-!
# btz l.1083: the regular part of a Cauchy-maximal Cauchy-compact `𝔼₀`-manifold, connected or not

Target `T-btz-abs-max-e0-printed` (`roadmap/roadmap.toml`). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard axioms, no hypothesis stands for a
theorem.

* **`btzcor:abs_max`** — l.1083–1086: `abs_max_e0_printed`; « globally hyperbolic » as in DEC-358, « absolutely maximal » for `M` not connected as in DEC-368.

> Let $M$ be a globally hyperbolic Cauchy-compact $\mass{0}$-manifold. If $M$ is Cauchy-maximal then $\Reg(M)$ is globally hyperbolic Cauchy-complete and
> absolutely maximal in the sense of Barbot. (l.1084–1085)
>
> We say that a flat Cauchy-complete GH spacetime $M$ is absolutely maximal (abbreviation AMGH) if any isometric embedding into another Cauchy-complete flat
> GH spacetime is surjective. (Barbot, arXiv math/0402257, Remark 2.3)

**« Absolutely maximal » and components.** Barbot does not say « connected ». If the target may have a component that `P` does not meet, no `P` that is not
empty is absolutely maximal, connected or not, because of `P → P ⊔ P` (`false_of_isAbsolutelyMaximalLetter`). So his spacetimes are connected, as the author has
ruled for that paper, DEC-105 (« `M` connected is implicit in ‘spacetime’ »). For `P` not connected the notion is `IsAbsolutelyMaximal`: each component of the target meets the image, the condition of DEC-364 for l.1044. For `P` connected it is Barbot's, the targets
being connected (`isAbsolutelyMaximal_iff_connected`); for `P` globally hyperbolic and Cauchy-complete it says that each component of `P` is absolutely
maximal in the sense of Barbot (`isAbsolutelyMaximal_iff_cpt`). « `M` connected » is not needed at l.1084. With the connected targets only, `reg(M)` connected or
not, the corollary holds too, by `connectedComponent_subset_range`, `M` not empty; it is then empty of content for `M` not connected.

**The proof.** Cauchy-complete: `GX.EGeZeroSpearFamily.exists_star`. Maximal: a component of `M` is Cauchy-compact and Cauchy-maximal, so its regular part is
absolutely maximal (`GX.E0Class.abs_max_of_isEManifold`); an embedding `φ : reg(M) → N` sends it in one component of `N`, and onto it.

## Main declarations

* `abs_max_e0_printed`: the corollary. `isEAMaximalOver_reg`: more, `reg(M)` is `𝔼_∅`-maximal (l.1044, DEC-364), the targets not being asked Cauchy-complete.
  `connectedComponent_subset_range`: with no condition on the components of `N`, the image of `reg(M)` is a union of components of `N`.
* `IsAbsolutelyMaximal`, `IsAbsolutelyMaximalLetter`; `isAbsolutelyMaximal_iff_cpt`, `isAbsolutelyMaximal_iff_connected`, `false_of_isAbsolutelyMaximalLetter`.
* `absMax_cpt`, `amgh_regFlat`: the same in the words of `Causal.Flat`, for each component of `M`, and for `M` connected.
* `isCauchyComplete_of_pieces`, `isCauchyComplete_piece`: l.227 is read piece by piece, finitely many pieces or not.
* `exists_instance`, connected; `exists_instance_components`, not connected; `exists_instance_false`: `ℤ²∖{0 < t < 1}` is flat, globally hyperbolic and
  Cauchy-compact, and is not absolutely maximal.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼₀`-manifold: Hausdorff, second countable, of type `0` at each singular point (l.261–273) | ✓ `IsSpacetime C`, `IsEManifold M {0}`; ⚠ reading: « embeds » is « as an open subset » (DEC-350) |
| `M` connected | ✓ not asked, as in l.1084 |
| globally hyperbolic (l.224) | ⚠ reading: causal with compact diamonds (DEC-358), for `M`, `reg(M)` and the targets |
| Cauchy-compact (l.227) | ⚠ weakened: `CuspCauchy.IsCauchyCompact`, a compact Cauchy surface, smooth and space-like at its regular points; nothing at the BTZ points (DEC-365 (b)) |
| Cauchy-maximal (l.233–234) | ✓ `IsCauchyMaximal C A`, for any `A` that contains `0`; for `A = {0}`, among the `𝔼₀`-manifolds; they are equivalent |
| conclusion: globally hyperbolic | ✓ |
| conclusion: Cauchy-complete (l.227) | ✓ `SmoothCauchy.IsSmoothCauchyComplete`: a smooth space-like Cauchy surface of `reg(M)`, metrically complete |
| conclusion: absolutely maximal in the sense of Barbot | ✓ `IsAbsolutelyMaximal`; for `M` connected, Barbot's words; ⚠ reading for `M` not connected, above (DEC-368); the corollary holds too with the targets connected, or with « onto a union of components » for conclusion |
| « isometric embedding » | ✓ a morphism of `𝕄`-manifolds that is an embedding: it keeps the orientation and the time orientation, as Barbot's isometries do, whose linear parts are in `SO₀(1, n − 1)` (his § 2.2) |

## SCOPE (disclosed)

* `M` and the targets are in `Type`, as in `IsCauchyMaximal`; by hand, a second countable Hausdorff space has a copy in `Type`.
* The instances here have no singular point, so `reg(M) = M` there, and the corollary says for them only that Cauchy-maximal gives absolutely maximal. An instance with six
  BTZ lines is `GX.LevelFour.exists_level_four_maximal` (`GX/BTZ/LevelFourInstance.lean`, which imports this file).
* `btzprop:abs_max` (l.1078), with massive particles, is not here.
* The empty manifold satisfies the corollary and `IsAbsolutelyMaximal`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff ENNReal

namespace AbsMaxPrinted

open EGeZeroBridge EGeZeroCausality IsomFamily SingSubmanifold E0Class
open EGeZeroTube (isSpacetime_open)
open EGeZeroExtensions (isEManifold_opens)
open Causal.Flat (localDensity localLength LocLipAt LocalLengthSpace)
open CuspCauchy (Len IsMetricallyComplete IsSpacelikeSurface IsSpacelikeAt IsSmoothCauchySurface flatAt)
open Causal.SingularComponents (Pieces comp pieces_components isConnected_comp)

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2

/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

universe u v w

attribute [local instance] causalStr

/-! ## 1. Cauchy-complete, piece by piece -/

section Glue

variable {N : Type u} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {Y : Type v} [TopologicalSpace Y] [SingularGXStructure 𝐆 𝐗 Y]
  {g : Y → N} {S : Set N}

/-- The image of a space-like surface by an open embedding that is a morphism is a space-like surface. -/
theorem isSpacelikeAt_map {n : ℕ∞} (hn : 1 ≤ n) (hg : IsAEMorphism 𝐆 𝐗 g) (ho : IsOpenEmbedding g) {y : Y} (h : IsSpacelikeAt n (g ⁻¹' S) y) :
    IsSpacelikeAt n S (g y) := by
  have hy := h.mem_reg
  obtain ⟨c₁, hc₁, h1, F, hF, hF', hS⟩ := h
  obtain ⟨c, hc, c', hc', h2, h3, a, ha⟩ := exists_charts hg ho hy
  obtain ⟨b, hb⟩ := EGeZeroSpears.eventually_chart_eq hc hc₁ h2 h1
  set k : 𝐆 := b * a⁻¹
  have hev : ∀ᶠ z in 𝓝 y, c₁ z = k • c' (g z) := by
    filter_upwards [ha, hb] with z e1 e2
    rw [e1, e2, mul_smul, inv_smul_smul]
  have hk := diffeoAt_smul k (c' (g y))
  have hp : k • c' (g y) = c₁ y := hev.self_of_nhds.symm
  rw [← hp] at hF hF'
  have hF1 : HasFDerivAt (fun p => F (k • p)) _ (c' (g y)) :=
    ((hF.differentiableAt (CuspCauchy.ne_zero_of_one_le hn)).hasFDerivAt).comp (c' (g y)) (hk.1.differentiableAt (by simp)).hasFDerivAt
  refine ⟨c', hc', h3, fun p => F (k • p), hF.comp (c' (g y)) (hk.1.of_le (by simp)), fun w hw hw0 => ?_, ?_⟩
  · rw [hF1.fderiv] at hw0
    rw [← CuspCauchy.minkQ_fderiv_smul k (c' (g y)) w]
    refine hF' _ (fun h => hw ?_) hw0
    obtain ⟨-, L, hL⟩ := hk
    rw [hL.fderiv] at h
    exact L.injective (h.trans (map_zero _).symm)
  · rw [← ho.map_nhds_eq, eventually_map]
    filter_upwards [hev, hS] with z e1 e2
    rw [show (g z ∈ S) = (z ∈ g ⁻¹' S) from rfl, e2, e1]

/-- An open and closed piece carries the length of `S`. -/
theorem edist_map (hg : IsAEMorphism 𝐆 𝐗 g) (ho : IsOpenEmbedding g) (x y : (g ⁻¹' S : Set Y)) :
    edist (Len.mk (⟨g x, x.2⟩ : S)) (Len.mk ⟨g y, y.2⟩) ≤ edist (Len.mk x) (Len.mk y) := by
  refine le_of_forall_gt fun ε hε => ?_
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve hε
  refine lt_of_le_of_lt (CuspCauchy.edist_le_of_curve (g := fun t => g (c t)) (ho.continuous.comp h1) h2
    (fun t => (CuspCauchy.localDensity_comp hg ho h1 t).2.2 (h3 t)) (congrArg g h4) (congrArg g h5)) ?_
  rwa [show localLength flatAt (fun t => g (c t)) 0 1 = localLength flatAt c 0 1 from
    MeasureTheory.lintegral_congr fun t => (CuspCauchy.localDensity_comp hg ho h1 t).1]

/-- A curve of `S` that starts in an open and closed piece stays in it. -/
theorem exists_lift (hg : IsAEMorphism 𝐆 𝐗 g) (ho : IsOpenEmbedding g) (hc : IsClosed (range g)) {x : (g ⁻¹' S : Set Y)} {z : S} {ε : ℝ≥0∞}
    (h : edist (Len.mk (⟨g x, x.2⟩ : S)) (Len.mk z) < ε) : ∃ y : (g ⁻¹' S : Set Y), g y = z ∧ edist (Len.mk x) (Len.mk y) < ε := by
  obtain ⟨c, h1, h2, h3, h4, h5, h6⟩ := CuspCauchy.exists_curve h
  have hr : ∀ t, c t ∈ range g := by
    have h7 : IsClopen (c ⁻¹' range g) := ⟨hc.preimage h1, ho.isOpen_range.preimage h1⟩
    have h8 : c ⁻¹' range g = univ := h7.eq_univ ⟨0, by rw [mem_preimage, h4]; exact mem_range_self _⟩
    intro t; exact h8.ge (mem_univ t)
  choose d hd using hr
  have hd' : (fun t => g (d t)) = c := funext hd
  have hdc : Continuous d := ho.isInducing.continuous_iff.2 (by show Continuous (fun t => g (d t)); rw [hd']; exact h1)
  refine ⟨⟨d 1, by show g (d 1) ∈ S; rw [hd]; exact h2 1⟩, (hd 1).trans h5, ?_⟩
  refine lt_of_le_of_lt (CuspCauchy.edist_le_of_curve hdc (fun t => by show g (d t) ∈ S; rw [hd]; exact h2 t)
    (fun t => (CuspCauchy.localDensity_comp hg ho hdc t).2.1 (by rw [hd']; exact h3 t)) (ho.injective ((hd 0).trans h4)) rfl) ?_
  rwa [← show localLength flatAt (fun t => g (d t)) 0 1 = localLength flatAt d 0 1 from
    MeasureTheory.lintegral_congr fun t => (CuspCauchy.localDensity_comp hg ho hdc t).1, hd']

/-- **« Metrically complete » is read piece by piece**: open and closed pieces that cover `N`, finitely many or not. -/
theorem isMetricallyComplete_of_cover {J : Type w} {X : J → Type v} [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure 𝐆 𝐗 (X j)]
    {e : ∀ j, X j → N} (hg : ∀ j, IsAEMorphism 𝐆 𝐗 (e j)) (ho : ∀ j, IsOpenEmbedding (e j)) (hc : ∀ j, IsClosed (range (e j)))
    (hcov : ∀ y ∈ S, ∃ j, y ∈ range (e j)) (h : ∀ j, IsMetricallyComplete (e j ⁻¹' S)) : IsMetricallyComplete S := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u₀ hu => ?_
  let u : ℕ → S := fun k => LocalLengthSpace.toSpace (u₀ k)
  have hu' : ∀ ε > (0 : ℝ≥0∞), ∃ K, ∀ m, K ≤ m → ∀ n, K ≤ n → edist (Len.mk (u m)) (Len.mk (u n)) < ε := EMetric.cauchySeq_iff.1 hu
  obtain ⟨K, hK⟩ := hu' 1 one_pos
  obtain ⟨j, x, hx⟩ := hcov _ (u K).2
  let x₀ : (e j ⁻¹' S : Set (X j)) := ⟨x, by show e j x ∈ S; rw [hx]; exact (u K).2⟩
  have hx₀ : (⟨e j x₀, x₀.2⟩ : S) = u K := Subtype.ext hx
  choose y hy _ using fun k : ℕ => exists_lift (hg j) (ho j) (hc j) (x := x₀) (z := u (K + k)) (ε := 1)
    (by rw [hx₀]; exact hK _ le_rfl _ (Nat.le_add_right _ _))
  have hy' : ∀ k, (⟨e j (y k), (y k).2⟩ : S) = u (K + k) := fun k => Subtype.ext (hy k)
  have hcy : CauchySeq fun k => Len.mk (y k) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨L, hL⟩ := hu' ε hε
    refine ⟨L, fun m hm n hn => ?_⟩
    obtain ⟨y', h1, h2⟩ := exists_lift (hg j) (ho j) (hc j) (x := y m) (z := u (K + n)) (ε := ε)
      (by rw [hy']; exact hL _ (by omega) _ (by omega))
    rwa [show y' = y n from Subtype.ext ((ho j).injective (h1.trans (hy n).symm))] at h2
  haveI : CompleteSpace (Len (e j ⁻¹' S)) := h j
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcy
  let z' : (e j ⁻¹' S : Set (X j)) := LocalLengthSpace.toSpace z
  refine ⟨Len.mk ⟨e j z', z'.2⟩, ?_⟩
  rw [← tendsto_add_atTop_iff_nat K, EMetric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, hL⟩ := EMetric.tendsto_atTop.1 hz ε hε
  refine ⟨L, fun n hn => ?_⟩
  have h1 : u₀ (n + K) = Len.mk (⟨e j (y n), (y n).2⟩ : S) := by rw [hy', Nat.add_comm]; rfl
  rw [h1]
  exact (edist_map (hg j) (ho j) (y n) z').trans_lt (hL n hn)

/-- An open and closed piece of a complete surface is complete. -/
theorem isMetricallyComplete_preimage (hg : IsAEMorphism 𝐆 𝐗 g) (ho : IsOpenEmbedding g) (hc : IsClosed (range g)) (h : IsMetricallyComplete S) :
    IsMetricallyComplete (g ⁻¹' S) := by
  refine EMetric.complete_of_cauchySeq_tendsto fun u₀ hu => ?_
  let u : ℕ → (g ⁻¹' S : Set Y) := fun k => LocalLengthSpace.toSpace (u₀ k)
  have h1 : CauchySeq fun k => Len.mk (⟨g (u k), (u k).2⟩ : S) := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨L, hL⟩ := EMetric.cauchySeq_iff.1 hu ε hε
    exact ⟨L, fun m hm n hn => (edist_map hg ho (u m) (u n)).trans_lt (hL m hm n hn)⟩
  haveI : CompleteSpace (Len S) := h
  obtain ⟨z₀, hz⟩ := cauchySeq_tendsto_of_complete h1
  let z : S := LocalLengthSpace.toSpace z₀
  obtain ⟨L, hL⟩ := EMetric.tendsto_atTop.1 hz 1 one_pos
  obtain ⟨y, hy, -⟩ := exists_lift hg ho hc (x := u L) (z := z) (hL L le_rfl)
  refine ⟨Len.mk y, EMetric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨L', hL'⟩ := EMetric.tendsto_atTop.1 hz ε hε
  refine ⟨L', fun n hn => ?_⟩
  obtain ⟨y', hy', h2⟩ := exists_lift hg ho hc (x := u n) (z := z) (hL' n hn)
  rwa [show y' = y from Subtype.ext (ho.injective (hy'.trans hy.symm))] at h2

/-- **Cauchy-complete, piece by piece** (l.227): a spacetime cut in pieces, finitely many or not, each Cauchy-complete, is Cauchy-complete. -/
theorem isCauchyComplete_of_pieces {D : Causal.Causality N} {J : Type w} {X : J → Type v} [∀ j, TopologicalSpace (X j)]
    [∀ j, SingularGXStructure 𝐆 𝐗 (X j)] {DX : ∀ j, Causal.Causality (X j)} {e : ∀ j, X j → N} (hP : Pieces D DX e)
    (h : ∀ j, CuspCauchy.IsCauchyComplete (DX j)) : CuspCauchy.IsCauchyComplete D := by
  choose S hS hc using h
  have hg : ∀ j, IsAEMorphism 𝐆 𝐗 (e j) := fun j => isAEMorphism_iff_causal.2 (hP.mor j)
  have hpre : ∀ j, e j ⁻¹' (⋃ i, e i '' S i) = S j := fun j => by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image]
    constructor
    · rintro ⟨i, y, hy, hyx⟩
      obtain rfl := hP.disj _ _ _ _ hyx
      rwa [← hP.inj _ hyx]
    · exact fun hx => ⟨j, x, hx, rfl⟩
  refine ⟨⋃ j, e j '' S j, ⟨hP.isCauchySurface_iff.2 fun j => by rw [hpre]; exact (hS j).cauchy, fun y hy hr => ?_⟩,
    isMetricallyComplete_of_cover hg hP.isOpenEmbedding hP.isClosed_im (fun y _ => ?_) fun j => by rw [hpre]; exact hc j⟩
  · obtain ⟨j, x, rfl⟩ := hP.cover y
    have hx : x ∈ S j := by rw [← hpre j]; exact hy
    refine isSpacelikeAt_map (n := ⊤) le_top (hg j) (hP.isOpenEmbedding j) ?_
    rw [hpre]
    exact (hS j).spacelike x hx ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding (hP.isOpenEmbedding j) (hg j) x).1 hr)
  · obtain ⟨j, x, rfl⟩ := hP.cover y
    exact ⟨j, x, rfl⟩

/-- Each piece of a Cauchy-complete spacetime is Cauchy-complete. -/
theorem isCauchyComplete_piece {D : Causal.Causality N} {J : Type w} {X : J → Type v} [∀ j, TopologicalSpace (X j)]
    [∀ j, SingularGXStructure 𝐆 𝐗 (X j)] {DX : ∀ j, Causal.Causality (X j)} {e : ∀ j, X j → N} (hP : Pieces D DX e)
    (h : CuspCauchy.IsCauchyComplete D) (j : J) : CuspCauchy.IsCauchyComplete (DX j) := by
  obtain ⟨S, hS, hc⟩ := h
  have hg : IsAEMorphism 𝐆 𝐗 (e j) := isAEMorphism_iff_causal.2 (hP.mor j)
  exact ⟨e j ⁻¹' S, ⟨hP.isCauchySurface_iff.1 hS.cauchy j, hS.spacelike.comap le_top hg (hP.isOpenEmbedding j)⟩,
    isMetricallyComplete_preimage hg (hP.isOpenEmbedding j) (hP.isClosed_im j) hc⟩

end Glue

/-! ## 2. The components of `M`, and of `reg(M)` -/

section Components

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **The component `c` of `M`**, as an open set. -/
noncomputable def cpt (hC : IsSpacetime C) (c : ConnectedComponents M) : Opens M := comp (isSpacetime_iff_isMassManifold.1 hC) c

theorem mem_cpt {hC : IsSpacetime C} {c : ConnectedComponents M} {x : M} : x ∈ cpt hC c ↔ ConnectedComponents.mk x = c := Iff.rfl

theorem cpt_eq (hC : IsSpacetime C) (x : M) : (cpt hC (ConnectedComponents.mk x) : Set M) = connectedComponent x := by
  ext y; exact ConnectedComponents.coe_eq_coe'

instance connectedSpace_cpt (hC : IsSpacetime C) (c : ConnectedComponents M) : ConnectedSpace (cpt hC c) :=
  isConnected_iff_connectedSpace.1 (isConnected_comp _ c)

instance t2Space_cpt (hC : IsSpacetime C) (c : ConnectedComponents M) : T2Space (cpt hC c) := by
  haveI := hC.t2; infer_instance

/-- The components are pieces. -/
theorem pieces_cpt (hC : IsSpacetime C) : Pieces C (fun c => openCausality C (cpt hC c)) fun c => (Subtype.val : cpt hC c → M) where
  manifold := isSpacetime_iff_isMassManifold.1 hC
  space _ := (isSpacetime_iff_isMassManifold.1 (isSpacetime_open hC _)).space
  mor _ := isAEMorphism_iff_causal.1 (isAEMorphism_opensSingular_val _)
  inj _ := Subtype.val_injective
  disj _ _ x y hxy := x.2.symm.trans ((congrArg ConnectedComponents.mk hxy).trans y.2)
  cover m := ⟨ConnectedComponents.mk m, ⟨m, rfl⟩, rfl⟩

theorem isClosed_cpt (hC : IsSpacetime C) (c : ConnectedComponents M) : IsClosed (cpt hC c : Set M) := by
  have h := (pieces_cpt hC).isClosed_im c
  rwa [show ((pieces_cpt hC).im c : Set M) = cpt hC c from Subtype.range_coe] at h

/-- **A component of a Cauchy-maximal manifold is Cauchy-maximal.** -/
theorem isCauchyMaximal_cpt {A : Set ℝ} (hC : IsSpacetime C) (hM : BTZType.IsEManifold M A) (hG : C.GloballyHyperbolic) (h : IsCauchyMaximal C A)
    (c : ConnectedComponents M) : IsCauchyMaximal (openCausality C (cpt hC c)) A := by
  intro Y _ _ B ψ hB _ hψ
  haveI := hψ.connectedSpace hB
  have h1 := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding (isSpacetime_open hC _) hB).1 hψ
  rw [causalStr_opens] at h1
  exact EGeZeroAbsMax.surjective_of_comp (isSpacetime_iff_isMassManifold.1 hC) hG ((EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hM).1 h) c
    (isSpacetime_iff_isMassManifold.1 hB).space h1

/-- A component of a Cauchy-compact manifold is Cauchy-compact, by the trace of the surface. -/
theorem isCauchyCompact_cpt (hC : IsSpacetime C) (h : CuspCauchy.IsCauchyCompact C) (c : ConnectedComponents M) :
    CuspCauchy.IsCauchyCompact (openCausality C (cpt hC c)) := by
  obtain ⟨S, hS, hK⟩ := h
  have ho := (cpt hC c).isOpen.isOpenEmbedding_subtypeVal
  exact ⟨Subtype.val ⁻¹' S, ⟨(pieces_cpt hC).isCauchySurface_iff.1 hS.cauchy c, hS.spacelike.comap le_top (isAEMorphism_opensSingular_val _) ho⟩,
    (isClosed_cpt hC c).isClosedEmbedding_subtypeVal.isCompact_preimage hK⟩

/-- `reg(M)` has no singular point. -/
theorem sing_regOpens (M : Type) [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] : Sing 𝐆 𝐗 (regOpens M) = ∅ := by
  rw [sing_opensSingular]; ext y; exact ⟨fun h => h y.2, fun h => h.elim⟩

/-- `reg` of a component, in `reg(M)`. -/
def regIncl (W : Opens M) (x : regOpens W) : regOpens M := ⟨(x : W), by
  have h : (x : W) ∈ Reg 𝐆 𝐗 W := x.2
  rwa [reg_opensSingular] at h⟩

theorem isAEMorphism_regIncl (W : Opens M) : IsAEMorphism 𝐆 𝐗 (regIncl W) := by
  haveI : LocallyConnectedSpace (regOpens W) := (BTZType.isEManifold_of_sing_eq_empty (M := regOpens W) (sing_regOpens W) ∅).locallyConnectedSpace
  exact isAEMorphism_of_val_comp _ ((isAEMorphism_opensSingular_val W).comp (isAEMorphism_opensSingular_val _))

theorem regIncl_injective (W : Opens M) : Injective (regIncl W) := fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z : regOpens M => (z : M)) h))

/-- For an `𝔼₀`-manifold `reg(M)` is `reg_{>0}(M)`. -/
theorem coe_regOpens (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) : ((regOpens M : Opens M) : Set M) = regType M {β | 0 < β} := by
  rw [regType_pos_eq hC.isEManifold]
  ext x
  refine ⟨fun h1 h2 => h2.1 h1, fun h1 => by_contra fun h2 => ?_⟩
  obtain ⟨β, rfl, h3⟩ := hM x h2
  exact h1 ⟨h2, h3⟩

end Components

/-! ## 3. An embedding of `reg(M)` in a flat spacetime, component by component -/

section Maximal

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- The causality of a flat manifold is the flat one of its charts. -/
theorem eq_flatCausality_of_charted {N : Type u} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [ChartedSpace 𝐗 N] [HasGroupoid N (Causal.gxGroupoid 𝐆 𝐗)]
    (hA : ∀ e ∈ atlas 𝐗 N, e ∈ aeAtlas 𝐆 𝐗 N) {D : Causal.Causality N} (hO : IsSpacetime D) : D = Causal.Flat.flatCausality 2 N := by
  obtain ⟨D', hD', huniq, -⟩ := Causal.EModelsBPrime.massA_singular_all (isEManifold_nonneg_iff.1 hO.isEManifold)
  have hDD : D = D' := huniq D hO.absolutelyMinimal (isNatural_iff.1 hO.isNatural)
  have hchart : ∀ e ∈ atlas 𝐗 N, Causal.ChartIso D (Causal.minkowski 2) e := fun e he => by
    rw [hDD]; exact hD'.1 e (hA e he)
  exact Causal.Flat.eq_flatCausality D (fun e he => Causal.chartIso_of_mem_maximalAtlas Causal.minkowski_causallyArcConnected
    Causal.Flat.isom_strongMorphism hchart hO.absolutelyMinimal he) hO.absolutelyMinimal

/-- The causality induced on `reg(M)` is the flat one. -/
theorem eq_flatCausality [T2Space M] [ConnectedSpace M] (hO : IsSpacetime (openCausality C (regOpens M))) :
    openCausality C (regOpens M) = Causal.Flat.flatCausality 2 (regFlat M) := by
  letI := E0Class.regChartedSpace (regOpens M) subset_rfl
  haveI := E0Class.hasGroupoid_regChartedSpace (regOpens M) subset_rfl
  exact eq_flatCausality_of_charted (N := regOpens M) (fun e he => CuspCauchy.mem_aeAtlas_of_regChartedSpace he) hO

/-- An injective a.e. morphism `reg(M) → reg(N)` is an isometric embedding in the sense of `Causal.Flat`. -/
theorem isIsometricEmbedding_of_isAEMorphism {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [T2Space M] [ConnectedSpace M]
    [T2Space N] [ConnectedSpace N] {f : regOpens M → regOpens N} (hf : IsAEMorphism 𝐆 𝐗 f) (hi : Injective f) :
    Causal.Flat.IsIsometricEmbedding 2 (show regFlat M → regFlat N from f) := by
  haveI : LocallyConnectedSpace (regOpens M) := (BTZType.isEManifold_of_sing_eq_empty (sing_regOpens M) ∅).locallyConnectedSpace
  have hvM : IsAEMorphism 𝐆 𝐗 (Subtype.val : regOpens M → M) := isAEMorphism_opensSingular_val _
  have hvN : IsAEMorphism 𝐆 𝐗 (Subtype.val : regOpens N → N) := isAEMorphism_opensSingular_val _
  let vM : regFlat M → M := (Subtype.val : regOpens M → M)
  let vN : regFlat N → N := (Subtype.val : regOpens N → N)
  refine ⟨Causal.Flat.isLocalIsometry_iff_eventually.2 ⟨hf.continuous, fun x => ?_⟩, hi⟩
  have hx : x ∈ Reg 𝐆 𝐗 (regOpens M) := by_contra fun h => (sing_regOpens M).le h
  obtain ⟨e, he, hxe⟩ := mem_support.1 hx
  obtain ⟨c, hc, hxc, hcM⟩ : ∃ c ∈ aeAtlas 𝐆 𝐗 M, vM x ∈ c.source ∧ ∀ y : regFlat M, chartAt 𝐗 x y = c (vM y) :=
    ⟨_, (mem_support.1 (Subtype.property (p := (· ∈ regOpens M)) x)).choose_spec.1,
      (mem_support.1 (Subtype.property (p := (· ∈ regOpens M)) x)).choose_spec.2, fun _ => rfl⟩
  obtain ⟨d, hd, hxd, hdN⟩ : ∃ d ∈ aeAtlas 𝐆 𝐗 N, vN (f x) ∈ d.source ∧ ∀ y : regFlat N, chartAt 𝐗 (show regFlat N from f x) y = d (vN y) :=
    ⟨_, (mem_support.1 (Subtype.property (p := (· ∈ regOpens N)) (f x))).choose_spec.1,
      (mem_support.1 (Subtype.property (p := (· ∈ regOpens N)) (f x))).choose_spec.2, fun _ => rfl⟩
  obtain ⟨a, ha⟩ := EGeZeroExtensions.CommonReg.exists_smul_eq hvM he hc hxe hxc
  obtain ⟨b, hb⟩ := EGeZeroExtensions.CommonReg.exists_smul_eq (hvN.comp hf) he hd hxe hxd
  refine ⟨b * a⁻¹, ?_⟩
  filter_upwards [ha, hb] with y h1 h2
  have h3 : c (vM y) = a • e y := h1
  have h4 : d (vN (f y)) = b • e y := h2
  rw [hcM, hdN, h3, h4, mul_smul, inv_smul_smul]

/-- `reg(M)` globally hyperbolic, `M` connected, is `GH` in the sense of `Causal.Flat`. -/
theorem gh_regFlat [T2Space M] [ConnectedSpace M] (hO : IsSpacetime (openCausality C (regOpens M)))
    (hG : (openCausality C (regOpens M)).GloballyHyperbolic) : Causal.Flat.GH (regFlat M) := by
  rw [eq_flatCausality hO] at hG; exact hG

/-- `reg(N) = N` for a flat `N`, and it is globally hyperbolic with `N`. -/
theorem globallyHyperbolic_open_of_flat {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} (hD : IsSpacetime D)
    (hG : D.GloballyHyperbolic) (h0 : Sing 𝐆 𝐗 N = ∅) : (openCausality D (regOpens N)).GloballyHyperbolic := by
  refine (btzrem_reg_GH hD hG (coe_regOpens hD (BTZType.isEManifold_of_sing_eq_empty h0 _))).1

/-- The regular part of each component of `M` is absolutely maximal among all the globally hyperbolic flat spacetimes, in the sense of `Causal.Flat`. -/
theorem absMax_cpt (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hc : CuspCauchy.IsCauchyCompact C) {A : Set ℝ}
    (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) (c : ConnectedComponents M) :
    Causal.Flat.GH (regFlat (cpt hC c)) ∧ Causal.Flat.IsCauchyComplete 2 (regFlat (cpt hC c)) ∧
      Causal.Flat.AbsMax (fun _ => True) (regFlat (cpt hC c)) := by
  have h1 := isSpacetime_open hC (cpt hC c)
  have h2 := isEManifold_opens hM (cpt hC c)
  have h3 := (pieces_cpt hC).globallyHyperbolic_iff.1 hG c
  obtain ⟨S, hS, hK⟩ := isCauchyCompact_cpt hC hc c
  have h4 := isCauchyMaximal_cpt hC (A := A) (fun x hx => (hM x hx).imp fun α ⟨h, h'⟩ => ⟨by rw [mem_singleton_iff.1 h]; exact hA, h'⟩) hG hmax c
  exact abs_max_of_isEManifold h1 h2 h3 (hS.isC1SpacelikeCauchy h1 h2 hK) hA h4

/-- The step for one component: `W` open in `M`, `V` open in `N`, both connected, `reg(W)` absolutely maximal, `V` globally hyperbolic and flat, and
`φ` sends `reg(W)` into `V`. Then `V` is in the image of `φ`. -/
theorem subset_range_of_absMax [T2Space M] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [T2Space N] {W : Opens M} [ConnectedSpace W] {V : Opens N}
    [ConnectedSpace V] (hW : Causal.Flat.AbsMax (fun _ => True) (regFlat W)) {E : Causal.Causality V} (hE : IsSpacetime E) (hGE : E.GloballyHyperbolic)
    (h0 : Sing 𝐆 𝐗 V = ∅) {φ : regOpens M → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) (h : ∀ x, φ (regIncl W x) ∈ V) : (V : Set N) ⊆ range φ := by
  haveI : LocallyConnectedSpace (regOpens W) := (BTZType.isEManifold_of_sing_eq_empty (sing_regOpens W) ∅).locallyConnectedSpace
  have hf1 : IsAEMorphism 𝐆 𝐗 (φ ∘ regIncl W) := hφ.comp (isAEMorphism_regIncl W)
  have h0V : ∀ y : V, y ∈ Reg 𝐆 𝐗 V := fun y => by_contra fun h => h0.le h
  let f₁ : regOpens W → V := fun x => ⟨φ (regIncl W x), h x⟩
  have hf₁ : IsAEMorphism 𝐆 𝐗 f₁ := isAEMorphism_of_val_comp V hf1
  let f : regOpens W → regOpens V := fun x => ⟨f₁ x, h0V _⟩
  have hf : IsAEMorphism 𝐆 𝐗 f := isAEMorphism_of_val_comp _ hf₁
  have hfi : Injective f := fun x y h => regIncl_injective W (hi (congrArg (fun z : regOpens V => ((z : V) : N)) h))
  have hGV : Causal.Flat.GH (regFlat V) := gh_regFlat (isSpacetime_open hE _) (globallyHyperbolic_open_of_flat hE hGE h0)
  have hs := hW (regFlat V) hGV trivial _ (isIsometricEmbedding_of_isAEMorphism hf hfi)
  intro y hy
  obtain ⟨x, hx⟩ := hs (⟨⟨y, hy⟩, h0V _⟩ : regOpens V)
  exact ⟨regIncl W x, congrArg (fun z : regOpens V => ((z : V) : N)) hx⟩

/-- **The core.** `φ : reg(M) → N` an embedding in a globally hyperbolic flat manifold, `M` and `N` connected or not: the image of `φ` contains each
component of `N` that it meets. Nothing else is asked of `N`. -/
theorem connectedComponent_subset_range (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hc : CuspCauchy.IsCauchyCompact C) {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) {N : Type} [TopologicalSpace N]
    [SingularGXStructure 𝐆 𝐗 N] {D : Causal.Causality N} {φ : regOpens M → N} (hD : IsSpacetime D) (hGN : D.GloballyHyperbolic)
    (h0 : Sing 𝐆 𝐗 N = ∅) (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ) (m : regOpens M) : connectedComponent (φ m) ⊆ range φ := by
  haveI := hC.t2; haveI := hD.t2
  rw [← cpt_eq hD]
  have h1 : Sing 𝐆 𝐗 (cpt hD (ConnectedComponents.mk (φ m))) = ∅ := by rw [sing_opensSingular, h0, preimage_empty]
  refine subset_range_of_absMax (absMax_cpt hC hM hG hc hA hmax (ConnectedComponents.mk (m : M))).2.2 (isSpacetime_open hD _)
    ((pieces_cpt hD).globallyHyperbolic_iff.1 hGN _) h1 hφ hi fun x => ?_
  have h2 : ((m : M)) ∈ cpt hC (ConnectedComponents.mk (m : M)) := rfl
  let m₀ : regOpens (cpt hC (ConnectedComponents.mk (m : M))) := ⟨⟨m, h2⟩, by show _ ∈ Reg 𝐆 𝐗 _; rw [reg_opensSingular]; exact m.2⟩
  have h3 : IsPreconnected (range (φ ∘ regIncl (cpt hC (ConnectedComponents.mk (m : M))))) :=
    isPreconnected_range (hφ.continuous.comp (isAEMorphism_regIncl _).continuous)
  exact mem_cpt.2 (ConnectedComponents.coe_eq_coe'.2 (h3.subset_connectedComponent (x := φ m) ⟨m₀, rfl⟩ ⟨x, rfl⟩))

end Maximal

/-! ## 4. « Absolutely maximal », for a flat manifold connected or not -/

section Defs

variable (P : Type) [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P]

/-- **« absolutely maximal in the sense of Barbot »** (l.1085; Barbot, Remark 2.3: « any isometric embedding into another Cauchy-complete flat GH spacetime
is surjective »), for a flat `P` connected or not: each embedding of `P` in a flat, globally hyperbolic, Cauchy-complete manifold `N`, each component of which
meets the image, is onto. For `P` connected these `N` are the connected ones (`isAbsolutelyMaximal_iff_connected`), the spacetimes of Barbot. -/
def IsAbsolutelyMaximal : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : P → N), IsSpacetime D → D.GloballyHyperbolic →
    Sing 𝐆 𝐗 N = ∅ → CuspCauchy.IsCauchyComplete D → (∀ y : N, (connectedComponent y ∩ range φ).Nonempty) → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ →
      Surjective φ

/-- The same with no condition on the components of `N`. No flat, globally hyperbolic, Cauchy-complete `P`, not empty, satisfies
it (`false_of_isAbsolutelyMaximalLetter`). -/
def IsAbsolutelyMaximalLetter : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : P → N), IsSpacetime D → D.GloballyHyperbolic →
    Sing 𝐆 𝐗 N = ∅ → CuspCauchy.IsCauchyComplete D → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ → Surjective φ

end Defs

section Notion

variable {P : Type} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {C : Causal.Causality P}

omit [SingularGXStructure 𝐆 𝐗 P] in
/-- For `φ : P → N` with `P` connected, « each component of `N` meets the image » is « `N` is connected ». -/
theorem meets_iff_connected [ConnectedSpace P] {N : Type u} [TopologicalSpace N] {φ : P → N} (hφ : Continuous φ) :
    (∀ y : N, (connectedComponent y ∩ range φ).Nonempty) ↔ ConnectedSpace N := by
  obtain ⟨x₀⟩ : Nonempty P := inferInstance
  constructor
  · intro h
    refine connectedSpace_iff_connectedComponent.2 ⟨φ x₀, eq_univ_of_forall fun y => ?_⟩
    obtain ⟨z, hz, hzr⟩ := h y
    rw [connectedComponent_eq ((isPreconnected_range hφ).subset_connectedComponent (mem_range_self x₀) hzr), ← connectedComponent_eq hz]
    exact mem_connectedComponent
  · intro _ y
    exact ⟨φ x₀, by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial, x₀, rfl⟩

/-- **For `P` connected the targets are the connected `N`.** -/
theorem isAbsolutelyMaximal_iff_connected [ConnectedSpace P] : IsAbsolutelyMaximal P ↔
    ∀ (N : Type) [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] (D : Causal.Causality N) (φ : P → N), IsSpacetime D → D.GloballyHyperbolic →
      Sing 𝐆 𝐗 N = ∅ → CuspCauchy.IsCauchyComplete D → ConnectedSpace N → IsAEMorphism 𝐆 𝐗 φ → IsEmbedding φ → Surjective φ :=
  ⟨fun h N _ _ D φ h1 h2 h3 h4 h5 h6 h7 => h N D φ h1 h2 h3 h4 ((meets_iff_connected h6.continuous).2 h5) h6 h7,
    fun h N _ _ D φ h1 h2 h3 h4 h5 h6 h7 => h N D φ h1 h2 h3 h4 ((meets_iff_connected h6.continuous).1 h5) h6 h7⟩

/-- The step for one component `W` of `P` and one component `V` of `N`. -/
theorem subset_range_of_isAbsolutelyMaximal [T2Space P] {N : Type} [TopologicalSpace N] [SingularGXStructure 𝐆 𝐗 N] [T2Space N] {W : Opens P} [ConnectedSpace W]
    {V : Opens N} [ConnectedSpace V] (hW : IsAbsolutelyMaximal W) {B : Causal.Causality W} (hB : IsSpacetime B) {E : Causal.Causality V} (hE : IsSpacetime E)
    (hGE : E.GloballyHyperbolic) (h0 : Sing 𝐆 𝐗 V = ∅) (hc : CuspCauchy.IsCauchyComplete E) {φ : P → N} (hφ : IsAEMorphism 𝐆 𝐗 φ) (hi : Injective φ)
    (h : ∀ x : W, φ x ∈ V) : (V : Set N) ⊆ range φ := by
  haveI : LocallyConnectedSpace W := hB.isEManifold.locallyConnectedSpace
  have hf1 : IsAEMorphism 𝐆 𝐗 (φ ∘ (Subtype.val : W → P)) := hφ.comp (isAEMorphism_opensSingular_val _)
  let f : W → V := fun z => ⟨φ z, h z⟩
  have hf : IsAEMorphism 𝐆 𝐗 f := isAEMorphism_of_val_comp V hf1
  have hfi : Injective f := fun a b hab => Subtype.ext (hi (congrArg (fun v : V => (v : N)) hab))
  intro y hy
  obtain ⟨z, hz⟩ := hW V E f hE hGE h0 hc ((meets_iff_connected hf.continuous).2 inferInstance) hf
    ((EGeZeroExtensions.isEmbedding_iff_injective hB.isEManifold hE.isEManifold hf).1.2 hfi) ⟨y, hy⟩
  exact ⟨z, congrArg (fun v : V => (v : N)) hz⟩

/-- `P` in pieces `X j`, absolutely maximal, and embeddings `ψ j : X j → Y j` in flat, globally hyperbolic, Cauchy-complete connected manifolds: each `ψ j` is
onto, for the union of the `ψ j` is an embedding of `P` in the disjoint union of the `Y j`. -/
theorem surjective_of_pieces (hC : IsSpacetime C) {J : Type} [Countable J] {X : J → Type} [∀ j, TopologicalSpace (X j)] [∀ j, SingularGXStructure 𝐆 𝐗 (X j)]
    {CX : ∀ j, Causal.Causality (X j)} {e : ∀ j, X j → P} (hP : Pieces C CX e) (h : IsAbsolutelyMaximal P) {Y : J → Type}
    [∀ j, TopologicalSpace (Y j)] [∀ j, SingularGXStructure 𝐆 𝐗 (Y j)] [∀ j, ConnectedSpace (Y j)] {B : ∀ j, Causal.Causality (Y j)} {ψ : ∀ j, X j → Y j}
    (h1 : ∀ j, IsSpacetime (B j)) (h3 : ∀ j, (B j).GloballyHyperbolic) (h4 : ∀ j, Sing 𝐆 𝐗 (Y j) = ∅)
    (h5 : ∀ j, CuspCauchy.IsCauchyComplete (B j)) (h6 : ∀ j, IsAEMorphism 𝐆 𝐗 (ψ j)) (h7 : ∀ j, Injective (ψ j)) (c : J) : Surjective (ψ c) := by
  haveI := hC.t2
  have h6' : ∀ j, Causal.IsAEMorphism 𝐆 𝐗 (ψ j) ∧ Injective (ψ j) := fun j => ⟨isAEMorphism_iff_causal.1 (h6 j), h7 j⟩
  obtain ⟨Q, _, _, E, e', Φ, hQ', hΦ, hΦ2, hΦ1⟩ : ∃ (Q : Type) (_ : TopologicalSpace Q) (_ : SingularGXStructure 𝐆 𝐗 Q) (E : Causal.Causality Q)
      (e' : ∀ j, Y j → Q) (Φ : P → Q), Pieces E B e' ∧ (∀ j x, Φ (e j x) = e' j (ψ j x)) ∧ IsAEMorphism 𝐆 𝐗 Φ ∧ Injective Φ := by
    obtain ⟨Q, t, s, E, e', Φ, hQ, hΦ⟩ := Causal.SingularComponents.exists_sum_map hP (fun j => (isSpacetime_iff_isMassManifold.1 (h1 j)).space) h6'
    obtain ⟨h8, h9⟩ := (hP.mor_iff hQ hΦ).2 h6'
    obtain ⟨s', rfl⟩ := (strEquiv 𝐆 𝐗 Q).surjective s
    exact ⟨Q, t, s', E, e', Φ, hQ, hΦ, isAEMorphism_iff_causal.2 h8, h9⟩
  have hE : IsSpacetime E := isSpacetime_iff_isMassManifold.2 hQ'.manifold
  haveI := hE.t2
  have h0 : Sing 𝐆 𝐗 Q = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    obtain ⟨j, x, rfl⟩ := hQ'.cover y
    refine hy ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding (hQ'.isOpenEmbedding j) (isAEMorphism_iff_causal.2 (hQ'.mor j)) x).2 ?_)
    exact by_contra fun h => (h4 j).le h
  have hm : ∀ y : Q, (connectedComponent y ∩ range Φ).Nonempty := fun y => by
    obtain ⟨j, x, rfl⟩ := hQ'.cover y
    obtain ⟨z⟩ := (hP.space j).connected.toNonempty
    exact ⟨Φ (e j z), (isPreconnected_range (hQ'.isOpenEmbedding j).continuous).subset_connectedComponent (mem_range_self x)
      ⟨ψ j z, (hΦ j z).symm⟩, _, rfl⟩
  have hs := h Q E Φ hE (hQ'.globallyHyperbolic_iff.2 h3) h0 (isCauchyComplete_of_pieces hQ' h5) hm hΦ2
      ((EGeZeroExtensions.isEmbedding_iff_injective hC.isEManifold hE.isEManifold hΦ2).1.2 hΦ1)
  intro y
  obtain ⟨p, hx⟩ := hs (e' c y)
  obtain ⟨j, x, rfl⟩ := hP.cover p
  rw [hΦ] at hx
  obtain rfl := hQ'.disj _ _ _ _ hx
  exact ⟨x, hQ'.inj _ hx⟩

/-- If each component of `P` is absolutely maximal, `P` is. -/
theorem isAbsolutelyMaximal_of_cpt (hC : IsSpacetime C) (h : ∀ c, IsAbsolutelyMaximal (cpt hC c)) : IsAbsolutelyMaximal P := by
  haveI := hC.t2
  intro N _ _ D φ hD hGN h0N hcN hm hφ he y
  haveI := hD.t2
  obtain ⟨_, hy, x, rfl⟩ := hm y
  have h2 : IsPreconnected (range fun z : cpt hC (ConnectedComponents.mk x) => φ z) := isPreconnected_range (hφ.continuous.comp continuous_subtype_val)
  have h4 : connectedComponent y = connectedComponent (φ x) := connectedComponent_eq hy
  have h3 : ∀ z : cpt hC (ConnectedComponents.mk x), φ z ∈ cpt hD (ConnectedComponents.mk y) := fun z =>
    mem_cpt.2 (ConnectedComponents.coe_eq_coe'.2 (h4 ▸ h2.subset_connectedComponent (x := φ x) ⟨⟨x, mem_cpt.2 rfl⟩, rfl⟩ ⟨z, rfl⟩))
  have h5 := (pieces_cpt hD).globallyHyperbolic_iff.1 hGN (ConnectedComponents.mk y)
  have h6 := isCauchyComplete_piece (pieces_cpt hD) hcN (ConnectedComponents.mk y)
  have h7 : Sing 𝐆 𝐗 (cpt hD (ConnectedComponents.mk y)) = ∅ := by rw [sing_opensSingular, h0N, preimage_empty]
  exact subset_range_of_isAbsolutelyMaximal (h (ConnectedComponents.mk x)) (isSpacetime_open hC _) (isSpacetime_open hD _) h5 h7 h6 hφ he.injective h3
    (mem_cpt.2 rfl)

/-- If `P`, flat, globally hyperbolic and Cauchy-complete, is absolutely maximal, each of its components is. -/
theorem IsAbsolutelyMaximal.cpt (h : IsAbsolutelyMaximal P) (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (h0 : Sing 𝐆 𝐗 P = ∅)
    (hc : CuspCauchy.IsCauchyComplete C) (c : ConnectedComponents P) : IsAbsolutelyMaximal (cpt hC c) := by
  classical
  haveI := Causal.SingularComponents.countable_components (isSpacetime_iff_isMassManifold.1 hC)
  intro N _ _ D φ hD hGN h0N hcN hm hφ he
  by_contra hs
  haveI : ConnectedSpace N := (meets_iff_connected hφ.continuous).1 hm
  have key : ∀ j : ConnectedComponents P, ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : SingularGXStructure 𝐆 𝐗 Y) (B : Causal.Causality Y)
      (ψ : AbsMaxPrinted.cpt hC j → Y), IsSpacetime B ∧ ConnectedSpace Y ∧ B.GloballyHyperbolic ∧ Sing 𝐆 𝐗 Y = ∅ ∧ CuspCauchy.IsCauchyComplete B ∧
        IsAEMorphism 𝐆 𝐗 ψ ∧ Injective ψ ∧ (j = c → ¬ Surjective ψ) := fun j => by
    by_cases hj : j = c
    · subst hj
      exact ⟨N, _, _, D, φ, hD, inferInstance, hGN, h0N, hcN, hφ, he.injective, fun _ => hs⟩
    · refine ⟨AbsMaxPrinted.cpt hC j, _, _, _, id, isSpacetime_open hC _, inferInstance, (pieces_cpt hC).globallyHyperbolic_iff.1 hG j,
        by rw [sing_opensSingular, h0, preimage_empty], isCauchyComplete_piece (pieces_cpt hC) hc j, ?_, injective_id, fun h => (hj h).elim⟩
      haveI := (isSpacetime_open hC (AbsMaxPrinted.cpt hC j)).isEManifold.locallyConnectedSpace
      exact isAEMorphism_id
  choose Y tY sY B ψ h1 h2 h3 h4 h5 h6 h7 h8 using key
  exact h8 c rfl (surjective_of_pieces hC (pieces_cpt hC) h h1 h3 h4 h5 h6 h7 c)

/-- **`P` is absolutely maximal if and only if each of its components is**, `P` flat, globally hyperbolic and Cauchy-complete. -/
theorem isAbsolutelyMaximal_iff_cpt (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (h0 : Sing 𝐆 𝐗 P = ∅) (hc : CuspCauchy.IsCauchyComplete C) :
    IsAbsolutelyMaximal P ↔ ∀ c, IsAbsolutelyMaximal (cpt hC c) :=
  ⟨fun h => h.cpt hC hG h0 hc, isAbsolutelyMaximal_of_cpt hC⟩

end Notion

/-! ## 5. The condition on the components is needed -/

section Letter

attribute [local instance] sumStructure

variable {P : Type} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P] {C : Causal.Causality P}

/-- The components of `P ⊔ P` are pieces of it. -/
theorem pieces_double (hC : IsSpacetime C) : Pieces (E0.sumCausality C C) (X := fun j : ConnectedComponents P × Bool => cpt hC j.1)
    (fun j => openCausality C (cpt hC j.1)) (fun j x => if j.2 then Sum.inl (x : P) else Sum.inr (x : P)) where
  manifold := isSpacetime_iff_isMassManifold.1 (isSpacetime_sum hC hC (absolutelyMinimal_sum hC.4 hC.4))
  space _ := (isSpacetime_iff_isMassManifold.1 (isSpacetime_open hC _)).space
  mor j := by
    haveI := (isSpacetime_open hC (cpt hC j.1)).isEManifold.locallyConnectedSpace
    rcases j with ⟨c, _ | _⟩
    · exact isAEMorphism_iff_causal.1 (isAEMorphism_inr.comp (isAEMorphism_opensSingular_val (cpt hC c)))
    · exact isAEMorphism_iff_causal.1 (isAEMorphism_inl.comp (isAEMorphism_opensSingular_val (cpt hC c)))
  inj j x y h := by
    rcases j with ⟨c, _ | _⟩
    · exact Subtype.ext (Sum.inr.inj h)
    · exact Subtype.ext (Sum.inl.inj h)
  disj i j x y h := by
    rcases i with ⟨c, _ | _⟩ <;> rcases j with ⟨c', _ | _⟩ <;> simp only [Bool.false_eq_true, if_true, if_false, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
    · rw [show c = c' from (mem_cpt.1 x.2).symm.trans ((congrArg _ h).trans (mem_cpt.1 y.2))]
    · rw [show c = c' from (mem_cpt.1 x.2).symm.trans ((congrArg _ h).trans (mem_cpt.1 y.2))]
  cover m := by
    rcases m with m | m
    · exact ⟨(ConnectedComponents.mk m, true), ⟨m, mem_cpt.2 rfl⟩, by simp⟩
    · exact ⟨(ConnectedComponents.mk m, false), ⟨m, mem_cpt.2 rfl⟩, by simp⟩

/-- **With no condition on the components of `N`, no flat, globally hyperbolic, Cauchy-complete `P`, connected or not, is absolutely maximal**, `P` not empty:
`P → P ⊔ P` is an embedding in such a manifold, and is not onto. So « spacetime » in Barbot's definition has to mean « connected ». -/
theorem false_of_isAbsolutelyMaximalLetter [Nonempty P] (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (h0 : Sing 𝐆 𝐗 P = ∅)
    (hc : CuspCauchy.IsCauchyComplete C) (h : IsAbsolutelyMaximalLetter P) : False := by
  have h1 : Sing 𝐆 𝐗 (P ⊕ P) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro (y | y) hy
    · exact h0.le ((Set.ext_iff.1 (isAEMorphism_inl.preimage_reg_sing IsOpenEmbedding.inl.isLocalHomeomorph).2 y).1 hy)
    · exact h0.le ((Set.ext_iff.1 (isAEMorphism_inr.preimage_reg_sing IsOpenEmbedding.inr.isLocalHomeomorph).2 y).1 hy)
  obtain ⟨x⟩ := (inferInstance : Nonempty P)
  obtain ⟨m, hm⟩ := h (P ⊕ P) _ Sum.inl (isSpacetime_sum hC hC (absolutelyMinimal_sum hC.4 hC.4)) (globallyHyperbolic_sum hG hG) h1
    (isCauchyComplete_of_pieces (pieces_double hC) fun j => isCauchyComplete_piece (pieces_cpt hC) hc j.1) isAEMorphism_inl IsOpenEmbedding.inl.isEmbedding
    (Sum.inr x)
  cases hm

end Letter

/-! ## 6. The corollary -/

section Main

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- `reg(M)` is maximal: an embedding in a globally hyperbolic flat manifold `N`, each component of which it meets, is an isomorphism. This is
« `𝔼_∅`-maximal », l.1044 with DEC-364, which is more than Barbot's notion: `N` is not asked Cauchy-complete. -/
theorem isEAMaximalOver_reg (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hc : CuspCauchy.IsCauchyCompact C) {A : Set ℝ}
    (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) : EGeZeroAbsMax.IsEAMaximalOver.{0, 0} (regOpens M) ∅ := by
  intro N _ _ D φ hD hGN hN hm hφ he
  have h0 : Sing 𝐆 𝐗 N = ∅ := eq_empty_of_forall_notMem fun y hy => by obtain ⟨α, hα, -⟩ := hN y hy; exact hα
  refine EGeZeroAbsMax.isIsom_of_surjective (isSpacetime_open hC _) hD hφ he.injective fun y => ?_
  obtain ⟨_, hy, m, rfl⟩ := hm y
  exact connectedComponent_subset_range hC hM hG hc hA hmax hD hGN h0 hφ he.injective m (connectedComponent_eq hy ▸ mem_connectedComponent)

/-- `𝔼_∅`-maximal gives absolutely maximal in the sense of Barbot (« a slightly stronger notion », l.1044). -/
theorem isAbsolutelyMaximal_of_isEAMaximalOver {P : Type} [TopologicalSpace P] [SingularGXStructure 𝐆 𝐗 P]
    (h : EGeZeroAbsMax.IsEAMaximalOver.{0, 0} P ∅) : IsAbsolutelyMaximal P :=
  fun N _ _ D φ hD hGN h0 _ hm hφ he => (h N D φ hD hGN (BTZType.isEManifold_of_sing_eq_empty h0 ∅) hm hφ he).surjective

/-- **The corollary, l.1083–1086**, `M` connected or not. `M` is a globally hyperbolic Cauchy-compact (l.227) `𝔼₀`-manifold. If `M` is Cauchy-maximal then
`reg(M)`, a flat manifold, is globally hyperbolic, Cauchy-complete by a smooth space-like surface (l.227), and absolutely maximal in the sense of Barbot. -/
theorem abs_max_e0_printed (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic) (hc : CuspCauchy.IsCauchyCompact C)
    {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) :
    (openCausality C (regOpens M)).GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyComplete (openCausality C (regOpens M)) ∧
      IsAbsolutelyMaximal (regOpens M) := by
  have hO := coe_regOpens hC hM
  have hmax' : IsCauchyMaximal C {α | 0 ≤ α} :=
    (isCauchyMaximal_iff_of_subset hM (singleton_subset_iff.2 (le_refl (0 : ℝ)))).2 ((isCauchyMaximal_iff_of_subset hM (singleton_subset_iff.2 hA)).1 hmax)
  refine ⟨(btzrem_reg_GH hC hG hO).1, (SmoothCauchy.isSmoothCauchyComplete_iff_of_sing_eq_empty (sing_regOpens M)).2 ?_,
    isAbsolutelyMaximal_of_isEAMaximalOver (isEAMaximalOver_reg hC hM hG hc hA hmax)⟩
  obtain ⟨S, hS, hK⟩ := hc
  obtain ⟨S', h1, h2, -⟩ := EGeZeroSpearFamily.exists_star hC hG hmax' hS (Or.inr hK) hO
  exact ⟨S', h1, h2⟩

/-- **For `M` connected, in the words of `Causal.Flat`**: `reg(M)` is `AMGH` for the Cauchy-complete targets, and absolutely maximal among all the globally
hyperbolic flat spacetimes. -/
theorem amgh_regFlat [T2Space M] [ConnectedSpace M] (hC : IsSpacetime C) (hM : BTZType.IsEManifold M {0}) (hG : C.GloballyHyperbolic)
    (hc : CuspCauchy.IsCauchyCompact C) {A : Set ℝ} (hA : (0 : ℝ) ∈ A) (hmax : IsCauchyMaximal C A) :
    Causal.Flat.AMGH (Causal.Flat.IsCauchyComplete 2 ·) (regFlat M) ∧ Causal.Flat.AbsMax (fun _ => True) (regFlat M) := by
  obtain ⟨S, hS, hK⟩ := hc
  obtain ⟨h5, h6, h7⟩ := abs_max_of_isEManifold hC hM hG (hS.isC1SpacelikeCauchy hC hM hK) hA hmax
  exact ⟨⟨h5, h6, h7.mono fun _ _ => trivial⟩, h7⟩

end Main

/-! ## 7. Instances: flat tori times an interval -/

section Instances

open Causal.Flat (FlatSpacetime FlatQuotient torusGroup minkQ)
open Causal.Flat.FlatQuotient (Invariant proj toFlatSpacetime)
open E0AbsMax (FlatE0)

attribute [local instance] e0YStr

/-- A flat spacetime as a singular `𝕄`-manifold. -/
noncomputable local instance flatStr (P : FlatSpacetime.{0} 2) : SingularGXStructure 𝐆 𝐗 (FlatE0 P) := E0Bridge.e0SingularGXStructure (FlatE0 P)

/-- Its flat charts are charts of the almost everywhere atlas. -/
theorem exists_chart (P : FlatSpacetime.{0} 2) (x : FlatE0 P) : ∃ c ∈ aeAtlas 𝐆 𝐗 (FlatE0 P), x ∈ c.source ∧
    ∀ y : FlatE0 P, c y = chartAt (H := 𝐗) (M := P) x y := by
  refine ⟨(chartAt E0Y x).trans e0Inl.symm,
    ((isSame_e0SingularGXStructure (FlatE0 P)).isAEChart_chartAt x).trans_chart_mem_aeAtlas (e0Atlas_subset e0Inl_symm_mem_e0Atlas), ?_, fun y => ?_⟩
  · rw [OpenPartialHomeomorph.trans_source]
    refine ⟨mem_chart_source E0Y x, ?_⟩
    show e0Inl (chartAt (H := 𝐗) (M := P) x x) ∈ e0Inl.symm.source
    rw [e0Inl_symm_source]; exact ⟨_, rfl⟩
  · show e0Inl.symm (e0Inl (chartAt (H := 𝐗) (M := P) x y)) = _
    rw [e0Inl_apply, e0Inl_symm_inl]

theorem sing_flatE0 (P : FlatSpacetime.{0} 2) : Sing 𝐆 𝐗 (FlatE0 P) = ∅ := eq_empty_of_forall_notMem fun x hx => by
  obtain ⟨c, hc, hxc, -⟩ := exists_chart P x
  exact hx (mem_support.2 ⟨c, hc, hxc⟩)

theorem flatE0_eq (P : FlatSpacetime.{0} 2) : (E0CBG.CE (FlatE0 P) : Causal.Causality P) = Causal.Flat.flatCausality 2 P := Causal.Causality.ext
  (funext fun V => funext fun x => funext fun y => propext (E0AbsMax.flatE0_rel_iff P V x y).1)
  (funext fun V => funext fun x => funext fun y => propext (E0AbsMax.flatE0_rel_iff P V x y).2)

theorem isSpacetime_flatE0 (P : FlatSpacetime.{0} 2) : IsSpacetime (E0CBG.CE (FlatE0 P)) :=
  (isSame_e0SingularGXStructure (FlatE0 P)).isSpacetime_iff.2 ⟨inferInstance, inferInstance, rfl⟩

theorem globallyHyperbolic_flatE0 {P : FlatSpacetime.{0} 2} (h : Causal.Flat.GH P) : (E0CBG.CE (FlatE0 P)).GloballyHyperbolic := by
  have h1 : (Causal.Flat.flatCausality 2 P).GloballyHyperbolic := h
  rw [← flatE0_eq] at h1; exact h1

/-- An isometric embedding of flat spacetimes is an a.e. morphism. -/
theorem isAEMorphism_flatE0 {P Q : FlatSpacetime.{0} 2} {f : P → Q} (hf : Causal.Flat.IsIsometricEmbedding 2 f) :
    IsAEMorphism 𝐆 𝐗 (show FlatE0 P → FlatE0 Q from f) := by
  obtain ⟨h1, h2⟩ := Causal.Flat.isLocalIsometry_iff_eventually.1 hf.1
  refine isAEMorphismOf_of_charts (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (FlatE0 P)).1 (isMaximalAEAtlas_aeAtlas 𝐆 𝐗 (FlatE0 Q)).1 h1 (isPortly_reg 𝐆 𝐗 _) fun x _ => ?_
  obtain ⟨c, hc, hxc, hcP⟩ := exists_chart P x
  obtain ⟨d, hd, hxd, hdQ⟩ := exists_chart Q (f x)
  obtain ⟨g, hg⟩ := h2 x
  exact ⟨c, hc, d, hd, hxc, hxd, g, by filter_upwards [hg] with y hy; rw [hcP]; exact (hdQ _).trans hy⟩

/-- **The torus `ℤ²∖{t = c}` is a smooth space-like compact Cauchy surface** of `ℤ²∖Ω`, `Ω ⊆ 𝐌³` open and invariant. -/
theorem isCauchyCompact_torus {Ω : Opens 𝐗} [Invariant (torusGroup 2) Ω] (hΩ : IsConnected (Ω : Set 𝐗)) {c : ℝ}
    (hcΩ : ∀ v : EuclideanSpace ℝ (Fin 2), ((c, v) : 𝐗) ∈ Ω)
    (hS : (Causal.Flat.flatCausality 2 Ω).IsCauchySurface (Subtype.val ⁻¹' {q : 𝐗 | q.1 = c})) :
    CuspCauchy.IsCauchyCompact (E0CBG.CE (FlatE0 (toFlatSpacetime (torusGroup 2) Ω hΩ))) := by
  set S : Set Ω := Subtype.val ⁻¹' {q : 𝐗 | q.1 = c} with hSd
  have hinv := Causal.Flat.slice_invariant (Ω := Ω) (Causal.Flat.intLattice 2) c
  have h1 : (Causal.Flat.flatCausality 2 (toFlatSpacetime (torusGroup 2) Ω hΩ)).IsCauchySurface (proj (torusGroup 2) Ω '' S) :=
    FlatQuotient.isCauchySurface_image _ _ (Causal.Flat.actsAcausally_horiz (Ω := Ω) _) hinv hS
  rw [← flatE0_eq] at h1
  have hat : ∀ x : toFlatSpacetime (torusGroup 2) Ω hΩ, chartAt 𝐗 x ∈ atlas 𝐗 (toFlatSpacetime (torusGroup 2) Ω hΩ) := fun x => chart_mem_atlas 𝐗 x
  have hsr : ∀ x : toFlatSpacetime (torusGroup 2) Ω hΩ, x ∈ (chartAt 𝐗 x).source := fun x => mem_chart_source 𝐗 x
  refine ⟨proj (torusGroup 2) Ω '' S, ⟨h1, ?_⟩, ?_⟩
  · rintro x hx -
    obtain ⟨e, he, hxe, heq⟩ := exists_chart (toFlatSpacetime (torusGroup 2) Ω hΩ) x
    refine ⟨e, he, hxe, fun p => p.1 - c, (contDiff_fst.sub contDiff_const).contDiffAt, fun w hw hw0 => ?_, ?_⟩
    · have h2 : HasFDerivAt (fun p : 𝐗 => p.1 - c) (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2))) (e x) := hasFDerivAt_fst.sub_const c
      rw [h2.fderiv] at hw0
      have h3 : w.1 = 0 := hw0
      have h4 : w.2 ≠ 0 := fun h => hw (Prod.ext h3 h)
      show 0 < -w.1 ^ 2 + ‖w.2‖ ^ 2
      rw [h3]; have := norm_pos_iff.2 h4; positivity
    · filter_upwards [(chartAt (H := 𝐗) (M := toFlatSpacetime (torusGroup 2) Ω hΩ) x).open_source.mem_nhds (hsr x)] with y hy
      obtain ⟨h2, h3⟩ := FlatQuotient.apply_of_mem_source (torusGroup 2) Ω (hat x) hy
      rw [heq, sub_eq_zero]
      constructor
      · rintro ⟨p, hp, hpy⟩
        obtain ⟨γ, hγ⟩ := FlatQuotient.proj_eq_proj_iff.1 (h3.trans hpy.symm)
        have h4 := hinv γ p hp
        rw [hγ] at h4; exact h4
      · intro h; exact ⟨_, h, h3⟩
  · set κ : (Fin 2 → ℝ) → 𝐗 := fun x => (c, WithLp.toLp 2 x)
    have hκ : Continuous κ := continuous_const.prodMk (PiLp.continuous_toLp 2 _)
    have hK : IsCompact (Subtype.val ⁻¹' (κ '' Icc 0 1) : Set Ω) := by
      rw [Subtype.isCompact_iff, image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.2 (by rintro _ ⟨x, -, rfl⟩; exact hcΩ _)]
      exact isCompact_Icc.image hκ
    have heq : proj (torusGroup 2) Ω '' S = proj (torusGroup 2) Ω '' (Subtype.val ⁻¹' (κ '' Icc 0 1)) := by
      apply Subset.antisymm
      · rintro _ ⟨p, hp, rfl⟩
        set n : Fin 2 → ℤ := fun i => ⌊(p : 𝐗).2 i⌋
        set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i => -((n i : ℤ) : ℝ)
        have hw : w ∈ Causal.Flat.intLattice 2 := fun i => ⟨-n i, by simp [w]⟩
        set γ : torusGroup 2 := ⟨Causal.Flat.horizTranslation 2 (Multiplicative.ofAdd w), Causal.Flat.mem_horizGroup.2 ⟨w, hw, rfl⟩⟩
        refine ⟨γ • p, ⟨fun i => (p : 𝐗).2 i - n i, ⟨fun i => ?_, fun i => ?_⟩, ?_⟩, ?_⟩
        · simp only [Pi.zero_apply, sub_nonneg, n]; exact Int.floor_le _
        · simp only [Pi.one_apply, n]; linarith [Int.lt_floor_add_one ((p : 𝐗).2 i)]
        · simp only [κ, FlatQuotient.coe_smul, γ, Causal.Flat.horizTranslation_smul, toAdd_ofAdd]
          refine Prod.ext ?_ ?_
          · simp only [Prod.fst_add, zero_add]; exact hp.symm
          · ext i; simp [w, sub_eq_neg_add]
        · exact FlatQuotient.proj_eq_proj_iff.2 ⟨γ, rfl⟩
      · rintro _ ⟨p, ⟨x, -, hx⟩, rfl⟩
        exact ⟨p, show (p : 𝐗).1 = c by rw [← hx], rfl⟩
    have : IsCompact (proj (torusGroup 2) Ω '' S) := heq ▸ hK.image (FlatQuotient.continuous_proj _ _)
    exact this

/-- **`GH` and Cauchy-compact do not give absolutely maximal**, so « Cauchy-maximal » cannot be left out of l.1083, nor is `IsAbsolutelyMaximal` empty of
content: `ℤ²∖{0 < t < 1}`, an `𝔼₀`-manifold with no singular point, embeds in `ℤ²∖𝐌³`, not onto. -/
theorem exists_instance_false : ∃ (P : Type) (_ : TopologicalSpace P) (_ : SingularGXStructure 𝐆 𝐗 P) (C : Causal.Causality P), IsSpacetime C ∧
    ConnectedSpace P ∧ C.GloballyHyperbolic ∧ CuspCauchy.IsCauchyCompact C ∧ Sing 𝐆 𝐗 P = ∅ ∧ ¬ IsAbsolutelyMaximal P := by
  have hc : ∀ v : EuclideanSpace ℝ (Fin 2), (((1 / 2 : ℝ), v) : 𝐗) ∈ Causal.Flat.timeSlab 2 0 1 := fun v => ⟨by norm_num, by norm_num⟩
  have hsub : {q : 𝐗 | q.1 = 1 / 2} ⊆ Causal.Flat.timeSlab 2 0 1 := fun q hq => ⟨by rw [hq]; norm_num, by rw [hq]; norm_num⟩
  have h1 := isCauchyCompact_torus (Causal.Flat.isConnected_timeSlab one_pos) hc
    ((FlatQuotient.isCauchySurfaceOn_iff _ hsub).1 (Causal.Flat.isCauchySurfaceOn_timeSlab (by norm_num) (by norm_num)))
  have h2 : CuspCauchy.IsCauchyCompact (E0CBG.CE (FlatE0 (Causal.Flat.torusSpace 2))) :=
    isCauchyCompact_torus FlatQuotient.isConnected_top (c := 0) (fun _ => trivial) Causal.Flat.isCauchySurface_slice_top'
  have hG := globallyHyperbolic_flatE0 (Causal.Flat.gh_torusSpace (d := 2))
  have hT := isSpacetime_flatE0 (Causal.Flat.torusSpace 2)
  have hP := isSpacetime_flatE0 (Causal.Flat.slabSpace 2)
  obtain ⟨f, h3, h4⟩ : ∃ f : Causal.Flat.slabSpace 2 → Causal.Flat.torusSpace 2, Causal.Flat.IsIsometricEmbedding 2 f ∧ ¬ Surjective f :=
    ⟨_, Causal.Flat.slab_embedding⟩
  have hf := isAEMorphism_flatE0 h3
  refine ⟨FlatE0 (Causal.Flat.slabSpace 2), _, _, _, hP, inferInstance, globallyHyperbolic_flatE0 Causal.Flat.gh_slabSpace, h1, sing_flatE0 _, fun h => ?_⟩
  exact h4 (h (FlatE0 (Causal.Flat.torusSpace 2)) _ (show FlatE0 (Causal.Flat.slabSpace 2) → FlatE0 (Causal.Flat.torusSpace 2) from f) hT hG (sing_flatE0 _)
    (h2.isCauchyComplete hT hG) ((meets_iff_connected hf.continuous).2 inferInstance) hf
    ((EGeZeroExtensions.isEmbedding_iff_injective hP.isEManifold hT.isEManifold hf).1.2 h3.2))

/-- **An instance of the hypotheses of `abs_max_e0_printed` and `amgh_regFlat`**, `M` connected: a maximal Cauchy extension of `ℤ²∖𝐌³`. It has no singular point. -/
theorem exists_instance : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ConnectedSpace M ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ CuspCauchy.IsCauchyCompact C ∧ IsCauchyMaximal C {0} := by
  have hG := globallyHyperbolic_flatE0 (Causal.Flat.gh_torusSpace (d := 2))
  have hT := isSpacetime_flatE0 (Causal.Flat.torusSpace 2)
  obtain ⟨S, hS, hK⟩ : CuspCauchy.IsCauchyCompact (E0CBG.CE (FlatE0 (Causal.Flat.torusSpace 2))) :=
    isCauchyCompact_torus FlatQuotient.isConnected_top (c := 0) (fun _ => trivial) Causal.Flat.isCauchySurface_slice_top'
  obtain ⟨M, _, s, C, φ, h1, h2, h3, -⟩ := Causal.SingularComponents.exists_cauchyMax.{0, 0, 0} (isSpacetime_iff_isMassManifold.1 hT) hG
  letI : SingularGXStructure 𝐆 𝐗 M := (strEquiv 𝐆 𝐗 M).symm s
  have hC : IsSpacetime C := isSpacetime_iff_isMassManifold.2 h1
  have hφ : IsCauchyEmb (E0CBG.CE (FlatE0 (Causal.Flat.torusSpace 2))) C φ := (EGeZeroAbsMax.isCauchyEmb_iff_isMassCauchyEmbedding hT hC).2 h2
  haveI := hφ.connectedSpace hC
  have hMA := hφ.isEManifold hC (BTZType.isEManifold_of_sing_eq_empty (sing_flatE0 _) {0})
  refine ⟨M, _, _, C, hC, inferInstance, hMA, hφ.2, ⟨φ '' S, ⟨EGeZeroAbsMax.isCauchySurface_image hT hC hG hφ.2 hφ.3 hφ.4.injective hS.cauchy hK, ?_⟩,
    hK.image hφ.4.continuous⟩, (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hMA).2 h3⟩
  rintro _ ⟨x, hx, rfl⟩ -
  refine isSpacelikeAt_map (n := ⊤) le_top hφ.3 hφ.4 ?_
  rw [preimage_image_eq _ hφ.4.injective]
  exact hS.spacelike x hx (by_contra fun h => (sing_flatE0 _).le h)

/-- **An instance that is not connected** of the hypotheses of `abs_max_e0_printed`: two copies of the first. -/
theorem exists_instance_components : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M), IsSpacetime C ∧
    ¬ ConnectedSpace M ∧ BTZType.IsEManifold M {0} ∧ C.GloballyHyperbolic ∧ CuspCauchy.IsCauchyCompact C ∧ IsCauchyMaximal C {0} := by
  obtain ⟨M, _, _, C, hC, hMc, hA, hG, ⟨S, hS, hSc⟩, hm⟩ := exists_instance
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨s, D, hP⟩ := Causal.SingularComponents.exists_sum (J := Bool) (X := fun _ => M) (CX := fun _ => C)
    fun _ => (isSpacetime_iff_isMassManifold.1 hC).space
  letI : SingularGXStructure 𝐆 𝐗 (Σ _ : Bool, M) := (strEquiv 𝐆 𝐗 _).symm s
  have hD : IsSpacetime D := isSpacetime_iff_isMassManifold.2 hP.manifold
  have hmor : ∀ j : Bool, IsAEMorphism 𝐆 𝐗 (@Sigma.mk Bool (fun _ => M) j) := fun j =>
    (isAEMorphism_iff_causal (f := (@Sigma.mk Bool (fun _ => M) j))).2 (hP.mor j)
  have hAD : BTZType.IsEManifold (Σ _ : Bool, M) {0} := by
    rintro ⟨j, y⟩ hy
    obtain ⟨α, hα, h2⟩ := hA y ((Set.ext_iff.1 ((hmor j).preimage_reg_sing (IsOpenEmbedding.sigmaMk).isLocalHomeomorph).2 y).1 hy)
    exact ⟨α, hα, hasType_image (hmor j) IsOpenEmbedding.sigmaMk h2⟩
  have hpre : ∀ j : Bool, (@Sigma.mk Bool (fun _ => M) j) ⁻¹' (⋃ i : Bool, Sigma.mk i '' S) = S := fun j => by ext y; simp
  have hc : CuspCauchy.IsCauchyCompact D := by
    refine ⟨⋃ j : Bool, Sigma.mk j '' S, ⟨hP.isCauchySurface_iff.2 fun j => by rw [hpre]; exact hS.cauchy, ?_⟩,
      isCompact_iUnion fun j => hSc.image continuous_sigmaMk⟩
    rintro ⟨j, y⟩ hy hr
    refine isSpacelikeAt_map (g := @Sigma.mk Bool (fun _ => M) j) (n := ⊤) le_top (hmor j) IsOpenEmbedding.sigmaMk (y := y) ?_
    rw [hpre]
    exact hS.spacelike y (by rw [← hpre j]; exact hy) ((EGeZeroExtensions.mem_reg_iff_of_isOpenEmbedding (k := @Sigma.mk Bool (fun _ => M) j) IsOpenEmbedding.sigmaMk (hmor j) y).1 hr)
  have hm' : IsCauchyMaximal D {0} := (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hD hAD).2 (Causal.SingularComponents.cauchyMax_of_pieces hP
    fun j Y _ _ B ψ hY hψ => (EGeZeroAbsMax.isCauchyMaximal_iff_isCauchyMax hC hA).1 hm Y B ψ hY.manifold hψ)
  refine ⟨_, _, _, D, hD, fun h => ?_, hAD, hP.globallyHyperbolic_iff.2 fun _ => hG, hc, hm'⟩
  rcases isClopen_iff.1 (isClopen_range_sigmaMk (i := true) (X := fun _ : Bool => M)) with h2 | h2
  · exact (range_eq_empty_iff.1 h2).false x
  · obtain ⟨y, hy⟩ : (⟨false, x⟩ : Σ _ : Bool, M) ∈ range (Sigma.mk true) := by rw [h2]; trivial
    cases hy

end Instances

end AbsMaxPrinted

end GX
