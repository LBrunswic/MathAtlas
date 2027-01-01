import GX.Lorentz.CauchySmoothing
import GX.Lorentz.SliceFlat

/-!
# BBS § 7.2: the slices of the cylindrical neighbourhoods `C^∞` off the lines, from any Cauchy surface through the point, rough or not

* **`bbsrem:itemize_spacelike_slice_through`** — `colI_v1.tex:3031` — `itemize_spacelike_slice_through_smooth`.

In the readings of record DEC-291, DEC-292, DEC-389, which SCOPE (f) lists; the printed « open retract » is impossible
and is replaced by the open slab (DEC-291). Targets `T-bbs-s7-smooth-slices`, `T-bbs-s7-cylindrical-mark`
(`roadmap/roadmap.toml`, paper `bbs`). **0 `sorry`**, standard axioms only.

> a smooth embedded space-like surface (l.2369); there are two disjoint closed spacelike slices `S₋`, `S₊` […]
> (l.3025); If a spacelike slice through `p` exists then cylindrical neighborhoods form a fundamental family of
> neighborhoods. There is an open retract `M'` of `M` whose boundary is `S₋ ∪ S₊`. (l.3035–3038)

« Smooth » is here `C^∞` at the regular points (`GX.SmoothGraph.IsSpacelikeSmooth`); of record it is `C¹`.

## Main declarations

* **`GX.SmoothSlices.itemize_spacelike_slice_through_smooth`**: both bullets, under the hypotheses of
  `GX.CylindricalRetract.itemize_spacelike_slice_through` and no more, `S₋` and `S₊` being smooth Cauchy surfaces.
  `S₀` is of record, `C¹`; it is not asked to be `C^∞`.
  `itemize_spacelike_slice_through_of_isTopCauchySurfaceFor`: the same for `S₀` a Cauchy surface smooth or not.
  `IsSmoothCylindrical`: the definition with `C^∞` slices; it implies the one of record.
* **`exists_isSmoothCauchySurfaceFor_through`**: through each point `p` of a Cauchy surface `S`, rough or not, there is
  a smooth one, in any open `O ⊇ S`, the image of `S` by a homeomorphism of `M` that keeps the singular set.
  `exists_smooth_flat_through`: it can be `{t = t(p)}` near `p` in a given static chart.
* `exists_smooth_slab`: at a smooth `S₀`, in any open `O ⊇ S₀`, a slab about `S₀` itself, with both bullets.
* **`exists_smooth_flat_cylinders_of_isSmoothCauchySurfaceFor`** (point (2)): `S₀` smooth, `p` on a particle: the flat slice
  `S₀′ = h(S₀)`, `h` the identity off a small compact set, `S₋` and `S₊` are smooth Cauchy surfaces, with the clauses
  `GX.SliceFlat.IsFlatCylinder`. `exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor`: `S₀` rough or not, `S₀′ = H(S₀)`,
  no compact support is claimed for `H`. `exists_smooth_flat_cylinders`: `S₀` acausal and achronal, not asked to be Cauchy,
  `M` σ-compact.
* `exists_smooth_flat`: a smooth slice made flat near any `p`, regular or on a particle.
* The push-offs: `isSmoothSpacelikeSurface_push` (one box), `isSmoothSpacelikeSurface_of_isPushOffSeq` (the infinite composition),
  `exists_isPushOffSeq_smooth`.
* `isCauchySurface_of_change`: a surface with sides that fill `M`, equal, sides included, to a Cauchy surface off a
  compact ball of a static chart, is a Cauchy surface; it may cross the first one.
* Instances: `smooth_slices_instance` (`ℝ × HypPlaneCone θ`, `{t = 0}`, not compact, `p` on the particle),
  `rough_slice_instance` (a surface with a cone point), `isSmoothCauchySurfaceFor_level`.

## The proof

*Push-offs.* Over the core of a box the pushed surface is the graph of `f + rβ`, `β` a `C^∞` function of the gnomonic
coordinate in each sector (`IsPushBox.bump_eq`). That its slope is `< 1` is known from the `C¹` clause
(`hasSmoothSlope_of_hasSlopeLT`). The amplitudes are taken below those for which the formula holds.

*The same point `p`.* `GX.CauchySmoothing.exists_smoothing` moves every point of `S` to its future, so its surface misses
`p`. The closed set `Z` that it keeps in the future side is given the graph of `f + ε` over a compact ball: the smoothed
surface is there the graph of some `F`, `f < F < f + ε`. The function `flatS`, of `GX.SliceFlat.flatFun` with the
`C^∞` maximum and minimum, replaces `F` by the constant `f(a)`, not `F(a)`, near the centre `a`, and leaves it
near the edge (`exists_params`, with room `ε`).

## Hypothesis checklist

| the target | here |
|---|---|
| `A` a Hausdorff particle structure at κ = −1, `C` its Causality of record | ✓ |
| `S₀` a Cauchy surface of record with countably many components | ✓; ⚠ weakened: a rough Cauchy surface, with `SecondCountableTopology M`, which countably many components give for `S₀` of record |
| `S₀` `C^∞` off the lines | ⚠ dropped, except where `S₀` itself is kept: `exists_smooth_slab`, `h` with compact support |
| (1) both bullets with `S±` `C^∞`, basis, slab, retraction | ✓ for every `p ∈ S₀`, regular or on a particle |
| (2) flat slice and `S±` `C^∞` | ✓ for every `0 < δ < r ≤ r₀`, `p` on a particle |

## SCOPE (disclosed)

* **(a) Particle structures only**, the class of DEC-389 (c). `GX.CylindricalRetract` has the same with other singular lines off `S₀`
  (`nhds_hasBasis_isCylindrical_of_regularOrParticle`, `itemize_spacelike_slice_through_of_isPushable`), with `C¹` slices; the
  `C^∞` form of these two is not here.
* **(b) At the points of the lines** the surfaces have the clauses of l.2368 only; no tangent cone is described.
* **(c) The slab about a rough `S₀`** is one about the smooth surface through `p`; it need not contain `S₀`.
* **(d) `H` for a rough `S₀`.** Not claimed: that `H` is the identity off a compact set, nor that `H p = p`; only `p ∈ H(S₀)`.
* **(e) Not here**: the cylinder about the vertex of `e(Σ)`, and the corollary l.3042–3050.
* **(f) The readings of the row** (DEC-389). « Singular spacetime » (l.3020): a Hausdorff particle structure at κ = −1.
  « Homeomorphic to `S × ℝ` »: `S₀ ≃ₜ T`, `T` being the printed `S`; `M ≃ₜ T × ℝ` is neither assumed nor claimed. « A
  spacelike slice through `p` »: a Cauchy surface (the author, OQ-211), of record, with countably many components. The
  second sentence: for arbitrarily small `U`, each with its own `S₋`, `S₊`. « Open retract »: the open slab `M'` of frontier
  `S₋ ∪ S₊`, `closure M'` a strong deformation retract of `M`, `M'` a weak one; an open set with a non-empty frontier is a
  retract of no Hausdorff space (`GX.not_isRetract_of_isOpen_of_frontier_nonempty`).

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at lean-gx's pin,
through the strict imports (DEC-33).
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open GX.SingularChartStructure GX.SlicePush GX.SlicePushOff GX.SlicePushOffSeq GX.SmoothGraph
open GX.CauchySmoothing GX.CauchyTrap GX.CylindricalCaps GX.CylindricalBasis GX.CylindricalRetract
open GX.RadialGraph GX.GraphReplace
open scoped ContDiff

namespace GX.SmoothSlices

/-- `ℝ²`, the gnomonic coordinate plane of the hemisphere. -/
local notation "𝔼" => EuclideanSpace ℝ (Fin 2)

/-! ## 1. A push of a smooth surface is smooth as soon as it is space-like of record -/

section Push

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}
  {X : Type} [MetricSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼}
  {Γ : OpenPartialHomeomorph M (AdSCover 2)} {U : Set X} {i : X → AdSHemi 2}

/-- **The gnomonic coordinate of a sector is open** at the foot of each point of the chart. -/
theorem image_coord_mem_nhds (hsec : IsSector A e ν w₀ Γ U i) {z : M} (hz : z ∈ e.source)
    (hzU : (e z).2 ∈ U) {V : Set X} (hV : V ∈ 𝓝 (e z).2) :
    (fun x => (i x).coord) '' V ∈ 𝓝 (i (e z).2).coord := by
  obtain ⟨V', hV', hVo, hzV⟩ := _root_.mem_nhds_iff.1 (inter_mem hV (hsec.isOpen.mem_nhds hzU))
  set O : Set M := e.source ∩ e ⁻¹' (Prod.snd ⁻¹' V') with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage (hVo.preimage continuous_snd)
  have hOs : O ⊆ Γ.source := fun w hw => (hsec.chart w hw.1 (hV' hw.2).2).1
  have hΓO : IsOpen (Γ '' O) := Γ.isOpen_image_of_subset_source hOo hOs
  have hc : Continuous fun w : 𝔼 => (AdSCover.mk (e z).1 w : AdSCover 2) :=
    AdSCover.continuous_mk.comp (continuous_const.prodMk continuous_id)
  have hin : (AdSCover.mk (e z).1 (i (e z).2).coord : AdSCover 2) ∈ Γ '' O :=
    ⟨z, ⟨hz, hzV⟩, (hsec.chart z hz hzU).2⟩
  filter_upwards [hc.continuousAt.preimage_mem_nhds (hΓO.mem_nhds hin)] with w hw
  obtain ⟨z', hz', he⟩ := hw
  rw [(hsec.chart z' hz'.1 (hV' hz'.2).2).2] at he
  exact ⟨(e z').2, (hV' hz'.2).1, congrArg AdSCover.space he⟩

/-- **A function of slope `< 1`, `C^∞` in one sector, is `C^∞` of slope `< 1`**: the `C¹` function and the
`C^∞` one agree near the coordinate of the point, which is an interior point of the sector. -/
theorem hasSmoothSlope_of_hasSlopeLT {z : M} (hz : z ∈ e.source) (hsec : IsSector A e ν w₀ Γ U i)
    (hzU : (e z).2 ∈ U) {g : X → ℝ} (h : HasSlopeLT A e ν w₀ g (e z).2) {u : 𝔼 → ℝ}
    (hu : ∀ᶠ w in 𝓝 (i (e z).2).coord, ContDiffAt ℝ ∞ u w)
    (hg : ∀ᶠ x in 𝓝 (e z).2, g x = u (i x).coord) : HasSmoothSlope A e ν w₀ g (e z).2 := by
  obtain ⟨u₁, -, h2, h3⟩ := HasSlopeLT.read h hz hsec hzU
  have he : u =ᶠ[𝓝 (i (e z).2).coord] u₁ := by
    filter_upwards [image_coord_mem_nhds hsec hz hzU (hg.and h3)] with w hw
    obtain ⟨x, ⟨hx1, hx2⟩, rfl⟩ := hw
    exact hx1.symm.trans hx2
  exact hasSmoothSlope_of_sector hsec hzU hu (by rw [he.fderiv_eq]; exact h2) hg

/-- A smooth space-like surface has the clauses at each of its points. -/
theorem smoothClausesAt_of_smooth {S : Set M} (h : IsSmoothSpacelikeSurface A S) {z : M} (hz : z ∈ S) :
    SmoothClausesAt A S z :=
  have h' := isSmoothSpacelikeSurface_iff.1 h
  ⟨clausesAt_of_isSpacelikeSurface h'.1 hz, fun _ => ⟨univ, isOpen_univ, trivial, _, h'.2,
    inter_subset_left, inter_subset_left⟩⟩

/-- Off a set off which `h` is the identity, `h(S)` is `S`. -/
theorem mem_image_iff_of_notMem {h : M ≃ₜ M} {K : Set M} (hself : ∀ z ∉ K, h z = z) {z : M} (hz : z ∉ K)
    (S : Set M) : z ∈ h '' S ↔ z ∈ S := by
  constructor
  · rintro ⟨s, hs, hsz⟩
    have : h s = h z := by rw [hsz, hself z hz]
    rwa [← h.injective this]
  · exact fun hs => ⟨z, hs, hself z hz⟩

/-- **The push of a smooth surface by a push box is smooth**, for every `|r| ≤ δ₀` for which it is
space-like of record: over the core it is the graph of `f + rβ`, `β` being `C^∞` in each sector. -/
theorem isSmoothSpacelikeSurface_push [T2Space M] [Causal.GeodesicSpace X] (hA : A.IsParticleStructure)
    {O : Set M} {a : X} {β : X → ℝ} {K G V : Set M} {δ₀ : ℝ} {h : ℝ → M ≃ₜ M}
    (H : IsPushBox A O e a ν w₀ β K G V δ₀ h) {S : Set M} (hS : IsSmoothSpacelikeSurface A S)
    (hSG : S ∩ K ⊆ G) {r : ℝ} (hr : |r| ≤ δ₀) (hS' : A.IsSpacelikeSurface (h r '' S)) :
    IsSmoothSpacelikeSurface A (h r '' S) := by
  have hC := A.adsParticleCausality_toPrecausality hA
  refine isSmoothSpacelikeSurface_of_clausesAt hS'.1 ?_
  rintro _ ⟨z, hzS, rfl⟩
  by_cases hzK : z ∈ K
  swap
  · rw [H.eq_self r z hzK]
    exact smoothClausesAt_congr (T := S) H.isCompact.isClosed.isOpen_compl hzK
      (fun w hw => mem_image_iff_of_notMem (H.eq_self r) hw S) (smoothClausesAt_of_smooth hS hzS)
  refine ⟨clausesAt_of_isSpacelikeSurface hS' ⟨z, hzS, rfl⟩, fun hreg => ?_⟩
  have hzG := hSG ⟨hzS, hzK⟩
  have hze := H.core_subset hzG
  obtain ⟨k1, k2⟩ := H.core r hr z hzG
  have hzr : z ∉ A.sing := fun hs => hreg ((H.mem_sing_iff r z).2 hs)
  obtain ⟨Γ, U, i, hsec, hzU⟩ := H.isStaticChart.sector z hze hzr
  obtain ⟨u, N, P, hN, hu, hP, hzP, hPt, hPS⟩ :=
    exists_sector_graph_smooth hsec (isSmoothSpacelikeSurface_iff.1 hS).2 hze hzU hzS
  have hw2 : (e (h r z)).2 = (e z).2 := by rw [k2]
  set g : X → ℝ := fun x => u (i x).coord + r * β x with hg
  set ψ : ℝ × X → ℝ × X := fun q => (q.1 - r * β q.2, q.2) with hψ
  have hψc : Continuous ψ := (continuous_fst.sub (continuous_const.mul
    (H.continuous_bump.comp continuous_snd))).prodMk continuous_snd
  set W : Set (ℝ × X) := ψ ⁻¹' (P ∩ (e.target ∩ e.symm ⁻¹' G)) ∩ e.target with hW
  have hWo : IsOpen W := ((hP.inter (e.isOpen_inter_preimage_symm H.isOpen_core)).preimage hψc).inter
    e.open_target
  have hWS : ∀ q ∈ W, e.symm q ∈ h r '' S ↔ q.1 = g q.2 := by
    rintro q ⟨⟨hq1, hq2, hq3⟩, hqt⟩
    obtain ⟨j1, j2⟩ := H.core r hr _ hq3
    have j3 : h r (e.symm (ψ q)) = e.symm q := by
      rw [← e.left_inv j1, j2, e.right_inv hq2]; congr 1; exact Prod.ext (by simp [hψ]) rfl
    rw [← j3, (h r).injective.mem_set_image, (hPS _ hq1).2.2]
    simp only [hψ, hg]
    constructor <;> intro h <;> linarith
  have hewW : e (h r z) ∈ W := by
    have : ψ (e (h r z)) = e z := by rw [k2]; exact Prod.ext (by simp [hψ]) rfl
    refine ⟨?_, e.map_source k1⟩
    rw [mem_preimage, this]
    exact ⟨hzP, e.map_source hze, by rw [mem_preimage, e.left_inv hze]; exact hzG⟩
  have hgw : (g (e (h r z)).2, (e (h r z)).2) = e (h r z) :=
    Prod.ext ((hWS _ hewW).1 (by rw [e.left_inv k1]; exact ⟨z, hzS, rfl⟩)).symm rfl
  have hzS' : h r z ∈ h r '' S := ⟨z, hzS, rfl⟩
  have hs1 := hasSlopeLT_of_graph H.isStaticChart k1 hreg hzS'
    ((clausesAt_of_isSpacelikeSurface hS' hzS').2 hreg) (hWo.mem_nhds hewW) hWS
  obtain ⟨η, hη, hβ⟩ := H.bump_eq
  have hs2 : HasSmoothSlope A e ν w₀ g (e (h r z)).2 := by
    refine hasSmoothSlope_of_hasSlopeLT k1 hsec (by rw [hw2]; exact hzU) hs1
      (u := fun w => u w + r * Real.smoothTransition (2 - ‖w - w₀‖ ^ 2 / η ^ 2)) ?_ ?_
    · rw [hw2]
      filter_upwards [hN.mem_nhds (hPS _ hzP).2.1] with w hw
      have h1 : ContDiff ℝ ∞ fun w : 𝔼 => ‖w - w₀‖ ^ 2 := (contDiff_id.sub contDiff_const).norm_sq ℝ
      have h2 : ContDiff ℝ ∞ fun w : 𝔼 => Real.smoothTransition (2 - ‖w - w₀‖ ^ 2 / η ^ 2) :=
        Real.smoothTransition.contDiff.comp (contDiff_const.sub (h1.div_const _))
      exact (hu w hw).1.add (contDiffAt_const.mul h2.contDiffAt)
    · rw [hw2]
      filter_upwards [hsec.isOpen.mem_nhds hzU] with x hx
      simp only [hg, hβ, baseBump, hsec.norm_eq x hx]
  have := smoothClausesAt_of_hasSmoothSlope H.isStaticChart hC hWo (fun q hq => hq.2) hWS
    (by rw [hgw]; exact hewW) hs2
  rw [hgw, e.left_inv k1] at this
  exact this.2 hreg

end Push

/-! ## 2. The push-offs of a smooth surface are smooth -/

section PushOff

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {O S : Set M}

/-- The finite stages. -/
theorem isSmoothSpacelikeSurface_stack [T2Space M] (hA : A.IsParticleStructure) {b : ℕ → PushBox A O}
    {σ : ℝ} (hσ : |σ| = 1) {r : ℕ → ℝ} (hr0 : ∀ k, 0 ≤ r k) (hr : ∀ k, r k ≤ (b k).δ₀)
    (hS : IsSmoothSpacelikeSurface A S) (hadm : ∀ k, AdmissibleAll A b (stack (pushes b σ) r k '' S)) :
    ∀ k, IsSmoothSpacelikeSurface A (stack (pushes b σ) r k '' S) := by
  intro k
  induction k with
  | zero => rwa [image_stack_zero]
  | succ k ih =>
    have h1 := (hadm (k + 1)).1
    rw [image_stack_succ] at h1 ⊢
    exact isSmoothSpacelikeSurface_push hA (b k).isPushBox ih ((hadm k).2 k)
      (by rw [abs_mul, hσ, one_mul, abs_of_nonneg (hr0 k)]; exact hr k) h1

/-- The limit. -/
theorem isSmoothSpacelikeSurface_limit_of_stack {P F : Set M} {K : ℕ → Set M} {r : ℕ → ℝ}
    {g : ℕ → ℝ → M ≃ₜ M} {ℓ : ℕ → M → ℝ} {φ : M → ℝ} {H : M ≃ₜ M} (h : IsPushSeq C S P F K r g ℓ φ H)
    (hS : IsClosed S) (hst : ∀ k, IsSmoothSpacelikeSurface A (stack g r k '' S)) :
    IsSmoothSpacelikeSurface A (H '' S) :=
  isSmoothSpacelikeSurface_limit h hS fun z hz => by
    obtain ⟨n, -, hn, -⟩ := exists_index φ z z 0
    exact ⟨n, by linarith, smoothClausesAt_of_smooth (hst n) ((h.mem_image_iff S (by linarith)).1 hz)⟩

/-- **The push-offs of a smooth surface are smooth**, when every amplitude is one for which the formula of its
box holds. -/
theorem isSmoothSpacelikeSurface_of_isPushOffSeq [T2Space M] (hA : A.IsParticleStructure)
    {b : ℕ → PushBox A O} {r r' : ℕ → ℝ} {φ : M → ℝ} {H H' : M ≃ₜ M}
    (h : IsPushOffSeq A C S b r r' φ H H') (hS : IsSmoothSpacelikeSurface A S)
    (hr : ∀ k, r k ≤ (b k).δ₀) (hr' : ∀ k, r' k ≤ (b k).δ₀) :
    IsSmoothSpacelikeSurface A (H '' S) ∧ IsSmoothSpacelikeSurface A (H' '' S) :=
  ⟨isSmoothSpacelikeSurface_limit_of_stack h.future h.isClosed
      (isSmoothSpacelikeSurface_stack hA (by simp) (fun k => (h.future.mem_time k).1) hr hS h.admissible),
    isSmoothSpacelikeSurface_limit_of_stack h.past h.isClosed
      (isSmoothSpacelikeSurface_stack hA (by simp) (fun k => (h.past.mem_time k).1) hr' hS h.admissible')⟩

/-- **The two push-offs of a smooth surface, from a given box at `p`**: `GX.SlicePushOffSeq.exists_isPushOffSeq`
for `S` smooth, with `S₊ = H(S)` and `S₋ = H'(S)` smooth. The boxes, `φ`, `f` and the ball are fixed before `ε`. -/
theorem exists_isPushOffSeq_smooth [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hS : IsSmoothSpacelikeSurface A S)
    (hac : C.IsAcausal S) (hach : C.IsAchronal S) (hO : IsOpen O) (hSO : S ⊆ O)
    (hOW : O ⊆ C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) (b₀ : PushBox A O) {p : M} (hpS : p ∈ S)
    (hp : p ∈ b₀.V) (h₀ : S ∩ b₀.K ⊆ b₀.G) :
    ∃ (b : ℕ → PushBox A O) (φ : M → ℝ) (f : b₀.X → ℝ) (ρ ε₀ : ℝ), b 0 = b₀ ∧
      (LocallyFinite fun k => (b k).K) ∧ 0 < ε₀ ∧ ε₀ < ρ ∧ IsGraphAt b₀.e S p f ρ ∧
      ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ δ : ℕ → ℝ, (∀ k, 0 < δ k) →
        ∃ (r r' : ℕ → ℝ) (H H' : M ≃ₜ M), r 0 = ε ∧ r' 0 = ε ∧
          (∀ k, 0 < k → r k ≤ δ k ∧ r' k ≤ δ k) ∧ IsPushOffSeq A C S b r r' φ H H' ∧
          (IsSmoothSpacelikeSurface A (H '' S) ∧ IsSmoothSpacelikeSurface A (H' '' S)) ∧
          ∀ q ∈ ball (b₀.e p) ρ, (b₀.e.symm q ∈ H '' S ↔ q.1 = f q.2 + ε) ∧
            (b₀.e.symm q ∈ H' '' S ↔ q.1 = f q.2 - ε) := by
  obtain ⟨b, φ, f, ρ, ε₀, hb0, hlf, hε₀, hε₀ρ, hg, hall⟩ := exists_isPushOffSeq hA hC
    (isSmoothSpacelikeSurface_iff.1 hS).1 hac hach hO hSO hOW b₀ hpS hp h₀
  refine ⟨b, φ, f, ρ, min ε₀ b₀.δ₀, hb0, hlf, lt_min hε₀ b₀.isPushBox.pos, (min_le_left _ _).trans_lt hε₀ρ,
    hg, fun ε hε hεle δ hδ => ?_⟩
  obtain ⟨r, r', H, H', hr0, hr0', hrk, hP, hgr⟩ := hall ε hε (hεle.trans (min_le_left _ _))
    (fun k => min (δ k) (b k).δ₀) fun k => lt_min (hδ k) (b k).isPushBox.pos
  have hεb : ε ≤ (b 0).δ₀ := by rw [hb0]; exact hεle.trans (min_le_right _ _)
  refine ⟨r, r', H, H', hr0, hr0', fun k hk => ⟨(hrk k hk).1.trans (min_le_left _ _),
    (hrk k hk).2.trans (min_le_left _ _)⟩, hP, isSmoothSpacelikeSurface_of_isPushOffSeq hA hP hS
      (fun k => ?_) fun k => ?_, hgr⟩
  · rcases k.eq_zero_or_pos with rfl | hk
    · rw [hr0]; exact hεb
    · exact (hrk k hk).1.trans (min_le_right _ _)
  · rcases k.eq_zero_or_pos with rfl | hk
    · rw [hr0']; exact hεb
    · exact (hrk k hk).2.trans (min_le_right _ _)

end PushOff

/-! ## 3. The function, flat near the centre, `C^∞` -/

section Fun

variable {X : Type} [MetricSpace X] {τ k b : ℝ}

/-- The barrier `b + k · smoothPos τ (s − 2τ)`: `b` for `s ≤ τ`, of slope `k` for `s ≥ 3τ`. It is
`GX.SliceFlat.lid` with the `C^∞` positive part. -/
def lidS (τ k b s : ℝ) : ℝ := b + k * smoothPos τ (s - 2 * τ)

/-- **The flattened function**: `GX.SliceFlat.flatFun` with the `C^∞` maximum and minimum. -/
def flatS (τ k b : ℝ) (F : X → ℝ) (a y : X) : ℝ :=
  smin τ (smax τ (F y) (lidS τ (-k) (b + 2 * τ) (dist y a))) (lidS τ k b (dist y a))

theorem contDiff_lidS (τ k b : ℝ) : ContDiff ℝ ∞ (lidS τ k b) :=
  contDiff_const.add (contDiff_const.mul ((contDiff_smoothPos τ).comp (contDiff_id.sub contDiff_const)))

theorem abs_deriv_lidS_lt (hk : |k| < 1) (τ b s : ℝ) : |deriv (lidS τ k b) s| < 1 := by
  have h : HasDerivAt (lidS τ k b) (k * (smoothWeight τ (s - 2 * τ) * 1)) s := by
    have h1 := (hasDerivAt_smoothPos τ (s - 2 * τ)).comp s ((hasDerivAt_id s).sub_const (2 * τ))
    exact (h1.const_mul k).const_add b
  rw [h.deriv, mul_one, abs_mul]
  obtain ⟨h0, h1⟩ := smoothWeight_mem τ (s - 2 * τ)
  rw [abs_of_nonneg h0]
  nlinarith [abs_nonneg k]

theorem lidS_of_le (hτ : 0 < τ) (k b : ℝ) {s : ℝ} (h : s ≤ τ) : lidS τ k b s = b := by
  rw [lidS, smoothPos_of_le hτ (by linarith), mul_zero, add_zero]

theorem lidS_eventually_const (hτ : 0 < τ) (k b : ℝ) : ∀ᶠ s in 𝓝 0, lidS τ k b s = lidS τ k b 0 := by
  filter_upwards [gt_mem_nhds hτ] with s hs
  rw [lidS_of_le hτ k b (le_of_lt hs), lidS_of_le hτ k b hτ.le]

theorem lidS_strict (hk : |k| < 1) (τ b : ℝ) {a y y' : X} (h : y ≠ y') :
    |lidS τ k b (dist y a) - lidS τ k b (dist y' a)| < dist y y' :=
  abs_comp_dist_sub_lt (R := max (dist y a) (dist y' a) + 1)
    (contDiff_lidS τ k b).continuous.continuousOn
    (fun s _ => ⟨(contDiff_lidS τ k b).differentiable infty_ne s, abs_deriv_lidS_lt hk τ b s⟩)
    (by rw [mem_ball]; linarith [le_max_left (dist y a) (dist y' a)])
    (by rw [mem_ball]; linarith [le_max_right (dist y a) (dist y' a)]) h

/-- **The flattened function is strict where `F` is.** -/
theorem flatS_strict (hk : |k| < 1) (τ b : ℝ) {F : X → ℝ} {a y y' : X}
    (h : |F y - F y'| < dist y y') (hne : y ≠ y') :
    |flatS τ k b F a y - flatS τ k b F a y'| < dist y y' :=
  abs_smin_sub_lt (f := fun y => smax τ (F y) (lidS τ (-k) (b + 2 * τ) (dist y a)))
    (g := fun y => lidS τ k b (dist y a))
    (abs_smax_sub_lt (g := fun y => lidS τ (-k) (b + 2 * τ) (dist y a)) h
      (lidS_strict (by rwa [abs_neg]) τ _ hne)) (lidS_strict hk τ _ hne)

/-- **It is flat on the ball of radius `τ`.** -/
theorem flatS_of_le (hτ : 0 < τ) {F : X → ℝ} {a y : X} (h : dist y a ≤ τ) (hF : F y ≤ b + τ) :
    flatS τ k b F a y = b := by
  have h1 : smax τ (F y) (b + 2 * τ) = b + 2 * τ := by
    rw [smax_eq_max hτ (by rw [abs_sub_comm]; exact (by linarith : τ ≤ _).trans (le_abs_self _)),
      max_eq_right (by linarith)]
  rw [flatS, lidS_of_le hτ _ _ h, lidS_of_le hτ _ _ h, h1,
    smin_eq_min hτ (by rw [add_sub_cancel_left, abs_of_pos (by linarith)]; linarith),
    min_eq_right (by linarith)]

/-- **It is `F` where the two barriers are at distance `τ` from `F`.** -/
theorem flatS_eq_self (hτ : 0 < τ) {F : X → ℝ} {a y : X}
    (h1 : lidS τ (-k) (b + 2 * τ) (dist y a) + τ ≤ F y) (h2 : F y + τ ≤ lidS τ k b (dist y a)) :
    flatS τ k b F a y = F y := by
  rw [flatS, smax_eq_max hτ ((by linarith : τ ≤ _).trans (le_abs_self _)),
    max_eq_left (by linarith),
    smin_eq_min hτ (by rw [abs_sub_comm]; exact (by linarith : τ ≤ _).trans (le_abs_self _)),
    min_eq_left (by linarith)]

/-- **The choice of `τ`, `k` and `ε`, with room**: `f` strict on a ball of centre `a` that contains the compact
`closedBall a R`. The flattened function of every `F` with `f ≤ F ≤ f + ε` is `F` for `R/2 ≤ d(y, a) < R`, and
the constant `f a`, not `F a`, on the ball of radius `τ/2`. -/
theorem exists_params {f : X → ℝ} {a : X} {ρ R : ℝ} (hR : 0 < R) (hRρ : R < ρ)
    (hK : IsCompact (closedBall a R))
    (hf : ∀ y ∈ ball a ρ, ∀ y' ∈ ball a ρ, y ≠ y' → |f y - f y'| < dist y y') :
    ∃ τ k ε : ℝ, 0 < τ ∧ τ < R / 2 ∧ |k| < 1 ∧ 0 < ε ∧ (∀ y ∈ closedBall a R, |f y - f a| + ε < R) ∧
      ∀ F : X → ℝ, (∀ y ∈ ball a R, f y ≤ F y ∧ F y ≤ f y + ε) →
        (∀ y ∈ ball a R, R / 2 ≤ dist y a → flatS τ k (f a) F a y = F y) ∧
        ∀ y, dist y a ≤ τ / 2 → flatS τ k (f a) F a y = f a := by
  have hsub : closedBall a R ⊆ ball a ρ := closedBall_subset_ball hRρ
  have hfc : ContinuousOn f (ball a ρ) := lipschitz_of_strict hf
  have haρ : a ∈ ball a ρ := hsub (mem_closedBall_self hR.le)
  have hfa : ∀ y ∈ closedBall a R, |f y - f a| ≤ dist y a := fun y hy => by
    by_cases hya : y = a
    · rw [hya, sub_self, abs_zero, dist_self]
    · exact (hf y (hsub hy) a haρ hya).le
  obtain ⟨μ, hμ, hμR, hann⟩ : ∃ μ > 0, μ ≤ R ∧ ∀ y, R / 2 ≤ dist y a → dist y a ≤ R →
      |f y - f a| ≤ dist y a - μ := by
    set N : Set X := closedBall a R ∩ {y | R / 2 ≤ dist y a} with hN
    have hNc : IsCompact N := hK.inter_right (isClosed_le continuous_const (by fun_prop))
    have hc : ContinuousOn (fun y => dist y a - |f y - f a|) N :=
      (by fun_prop : Continuous fun y : X => dist y a).continuousOn.sub
        ((hfc.mono (inter_subset_left.trans hsub)).sub continuousOn_const).abs
    rcases N.eq_empty_or_nonempty with he | hne
    · exact ⟨R, hR, le_rfl, fun y h1 h2 => by
        have h3 : y ∈ N := ⟨h2, h1⟩
        rw [he] at h3
        exact absurd h3 (notMem_empty y)⟩
    · obtain ⟨y₀, ⟨h1, h2⟩, hmin⟩ := hNc.exists_isMinOn hne hc
      have hy₀ : y₀ ≠ a := fun h => by
        rw [h, mem_setOf_eq, dist_self] at h2; linarith
      have hpos := hf y₀ (hsub h1) a haρ hy₀
      refine ⟨min R (dist y₀ a - |f y₀ - f a|), lt_min hR (by linarith), min_le_left _ _,
        fun y h3 h4 => ?_⟩
      have := hmin (⟨h4, h3⟩ : y ∈ N)
      simp only [mem_setOf_eq] at this
      linarith [min_le_right R (dist y₀ a - |f y₀ - f a|)]
  have hq : μ / (2 * R) ≤ 1 / 2 := by rw [div_le_iff₀ (by positivity)]; linarith
  have hq0 : 0 < μ / (2 * R) := by positivity
  refine ⟨μ / 10, 1 - μ / (2 * R), μ / 40, by positivity, by linarith,
    by rw [abs_lt]; constructor <;> linarith, by positivity, fun y hy => ?_,
    fun F hF => ⟨fun y hy h1 => ?_, fun y hy => ?_⟩⟩
  · rcases le_or_gt (R / 2) (dist y a) with h | h
    · linarith [hann y h hy, mem_closedBall.1 hy]
    · linarith [hfa y hy]
  · have h2 : dist y a ≤ R := (mem_ball.1 hy).le
    obtain ⟨hF1, hF2⟩ := hF y hy
    have h3 := abs_le.1 (hann y h1 h2)
    have hs := (smoothPos_mem (by positivity : 0 < μ / 10) (dist y a - 2 * (μ / 10))).1
    have hs' := (le_max_left _ _).trans hs
    have hkR : μ / (2 * R) * dist y a ≤ μ / 2 := by
      calc μ / (2 * R) * dist y a ≤ μ / (2 * R) * R := by gcongr
        _ = μ / 2 := by field_simp
    have hm : (1 - μ / (2 * R)) * (dist y a - 2 * (μ / 10)) ≤
        (1 - μ / (2 * R)) * smoothPos (μ / 10) (dist y a - 2 * (μ / 10)) :=
      mul_le_mul_of_nonneg_left hs' (by linarith)
    have hm' : dist y a - μ / 2 - 2 * (μ / 10) ≤ (1 - μ / (2 * R)) * (dist y a - 2 * (μ / 10)) := by
      nlinarith
    exact flatS_eq_self (by positivity) (by rw [lidS]; linarith [h3.1]) (by rw [lidS]; linarith [h3.2])
  · have hyR : y ∈ ball a R := by rw [mem_ball]; linarith
    refine flatS_of_le (by positivity) (by linarith) ?_
    linarith [(hF y hyR).2, (abs_le.1 (hfa y (ball_subset_closedBall hyR))).2]

end Fun

/-! ## 4. A smooth sided surface, a graph near `p`, made to pass through `p` and flat there -/

section Flat

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {ν : X → ℝ} {w₀ : 𝔼} {S P F : Set M} {p : M} {f : X → ℝ}

/-- **The replacement of the graph of `f` by its flattened function**, any static chart `e` at `p` whose centre is
a centre of caps (`GX.CauchySmoothing.IsCapCentre`), `p` on `S` or not. -/
theorem exists_flat_of_graph [T2Space M] (hC : C.toPrecausality = A.precausality)
    (hchart : IsStaticChart A e (e p).2 ν w₀) (hs : IsSided C S P F) (hSs : IsSmoothSpacelikeSurface A S)
    (hpe : p ∈ e.source) {R τ k : ℝ} (hcap : IsCapCentre A e ν w₀ (e p).2 R)
    (htar : ball (e p) R ⊆ e.target) (hgr : ∀ q ∈ ball (e p) R, e.symm q ∈ S ↔ q.1 = f q.2)
    (hstr : ∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |f y - f y'| < dist y y')
    (hK : IsCompact (closedBall (e p).2 (R / 2))) (hτ : 0 < τ) (hτR : τ < R / 2) (hk : |k| < 1)
    (hfR : ∀ y ∈ closedBall (e p).2 (R / 2), |f y - (e p).1| < R)
    (hoff : ∀ y ∈ ball (e p).2 R, R / 2 ≤ dist y (e p).2 → flatS τ k (e p).1 f (e p).2 y = f y)
    (hflat : ∀ y, dist y (e p).2 ≤ τ / 2 → flatS τ k (e p).1 f (e p).2 y = (e p).1) :
    ∃ (h : M ≃ₜ M) (K : Set M), IsCompact K ∧ K ⊆ e.source ∩ e ⁻¹' ball (e p) R ∧
      (∀ z ∉ K, h z = z) ∧ (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ (f (e p).2 = (e p).1 → h p = p) ∧
      IsSmoothSpacelikeSurface A (h '' S) ∧ IsSided C (h '' S) (h '' P) (h '' F) ∧
      h '' P ∪ h '' S ∪ h '' F = P ∪ S ∪ F ∧ p ∈ h '' S ∧
      IsGraphAt e (h '' S) p (fun _ => (e p).1) (τ / 2) := by
  have hR : 0 < R := by linarith
  set g : X → ℝ := flatS τ k (e p).1 f (e p).2 with hgdef
  have hgstr : ∀ y ∈ ball (e p).2 R, ∀ y' ∈ ball (e p).2 R, y ≠ y' → |g y - g y'| < dist y y' :=
    fun y hy y' hy' hne => flatS_strict hk τ _ (hstr y hy y' hy' hne) hne
  have hga : g (e p).2 = (e p).1 := hflat _ (by rw [dist_self]; linarith)
  have hNR : closedBall (e p).2 (R / 2) ⊆ ball (e p).2 R := closedBall_subset_ball (by linarith)
  have hfN : ∀ y ∈ closedBall (e p).2 (R / 2), (f y, y) ∈ ball (e p) R := fun y hy =>
    mem_ball_iff.2 ⟨by rw [mem_ball, Real.dist_eq]; exact hfR y hy, hNR hy⟩
  have hgN : ∀ y ∈ closedBall (e p).2 (R / 2), (g y, y) ∈ ball (e p) R := fun y hy => by
    refine mem_ball_iff.2 ⟨?_, hNR hy⟩
    rw [mem_ball, Real.dist_eq]
    by_cases hya : y = (e p).2
    · rw [hya, hga, sub_self, abs_zero]; exact hR
    · rw [← hga]; exact (hgstr y (hNR hy) _ (mem_ball_self hR) hya).trans (hNR hy)
  obtain ⟨h, K, hKc, hKs, hKN, hKid, hvert, -, hsing, hgraph, hsided, hunion, -⟩ :=
    exists_graph_replace (N := closedBall (e p).2 (R / 2)) hC hchart hs htar hgr hstr hgstr hK hNR
      (fun y hy hyN => hoff y hy (not_le.1 hyN).le) hfN hgN
  have hballs : ball (e p) (τ / 2) ⊆ ball (e p) R := ball_subset_ball (by linarith)
  have hG : ∀ q ∈ ball (e p) (τ / 2), e.symm q ∈ h '' S ↔ q.1 = (e p).1 := fun q hq => by
    rw [hgraph q (hballs hq), hflat q.2 (mem_ball.1 (mem_ball_iff.1 hq).2).le]
  refine ⟨h, K, hKc, hKs, hKid, hsing, fun hfa => ?_, ?_, hsided, hunion, ?_, by linarith,
    hballs.trans htar, hG, fun y _ y' _ hne => by simpa using dist_pos.2 hne⟩
  · obtain ⟨v1, v2, v3⟩ := hvert p hpe
    rw [hga, hfa, sub_self, abs_zero] at v3
    exact e.injOn v1 hpe (Prod.ext (by linarith [abs_nonpos_iff.1 v3]) v2)
  · refine isSmoothSpacelikeSurface_of_clausesAt (h.isClosed_image.2 hSs.1) fun z hz => ?_
    by_cases hzK : z ∈ K
    swap
    · exact smoothClausesAt_congr (T := S) hKc.isClosed.isOpen_compl hzK
        (fun w hw => mem_image_iff_of_notMem hKid hw S)
        (smoothClausesAt_of_smooth hSs ((mem_image_iff_of_notMem hKid hzK S).1 hz))
    obtain ⟨hze, hzb⟩ := hKs hzK
    have hyN := hKN z hzK
    have hzg : (g (e z).2, (e z).2) = e z :=
      Prod.ext ((hgraph _ hzb).1 (by rwa [e.left_inv hze])).symm rfl
    have hzb' : (g (e z).2, (e z).2) ∈ ball (e p) R := by rw [hzg]; exact hzb
    have hez : e.symm (g (e z).2, (e z).2) = z := by rw [hzg, e.left_inv hze]
    by_cases hzs : z ∈ A.sing
    · have := clausesAt_of_strict hchart hC htar hgstr hgraph hzb' fun hreg => by
        rw [hez] at hreg; exact absurd hzs hreg
      rw [hez] at this
      exact ⟨this, fun hreg => absurd hzs hreg⟩
    · have hft := htar (hfN _ hyN)
      have hfe := e.map_target hft
      have hfr : e.symm (f (e z).2, (e z).2) ∉ A.sing := fun hsg =>
        hzs (hchart.mem_sing _ hfe z hze (by rw [e.right_inv hft]) hsg)
      have hfS : e.symm (f (e z).2, (e z).2) ∈ S := (hgr _ (hfN _ hyN)).2 rfl
      have hf1 := hasSmoothSlope_of_graph hchart hfe hfr hfS
        ((smoothClausesAt_of_smooth hSs hfS).2 hfr) (W := ball (e p) R)
        (by rw [e.right_inv hft]; exact isOpen_ball.mem_nhds (hfN _ hyN)) hgr
      rw [e.right_inv hft] at hf1
      have hl : ∀ k' b', |k'| < 1 →
          HasSmoothSlope A e ν w₀ (fun x => lidS τ k' b' (dist x (e p).2)) (e z).2 := fun k' b' hk' =>
        hcap _ (contDiff_lidS τ k' b') (lidS_eventually_const hτ k' b') (abs_deriv_lidS_lt hk' τ b') _
          (mem_ball.1 (hNR hyN)) ⟨z, hze, hzs, rfl⟩
      have hall := HasSmoothSlope.smin (η := τ) hze (HasSmoothSlope.smax (η := τ) hze hf1
        (hl (-k) ((e p).1 + 2 * τ) (by rwa [abs_neg]))) (hl k (e p).1 hk)
      have := smoothClausesAt_of_hasSmoothSlope hchart hC isOpen_ball htar hgraph hzb' hall
      rwa [hez] at this
  · have := (hG (e p) (mem_ball_self (by linarith))).2 rfl
    rwa [e.left_inv hpe] at this

end Flat

/-! ## 5. A Cauchy surface changed in a compact part of a chart is a Cauchy surface -/

section Cauchy

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M} {S P F S' P' F' K : Set M}

/-- One half: the curve is below `S'` when it meets `S`. `K` traps the causal curves that stay in it. -/
theorem exists_mem_of_past (hs : IsSided C S P F) (hs' : IsSided C S' P' F')
    (hu' : P' ∪ S' ∪ F' = univ) (hP : ∀ z ∉ K, z ∈ P' → z ∈ P)
    (htrap : ∀ (I : Set ℝ) (c : ℝ → M), C.CausalCurveIn ⊤ I c → ∀ s₁ ∈ I,
      (∀ s ∈ I, s₁ ≤ s → c s ∈ K) → C.Extensible ⊤ I c)
    {I : Set ℝ} {c : ℝ → M} (hc : C.Inextensible ⊤ I c) {s₀ : ℝ} (hs₀ : s₀ ∈ I) (h0 : c s₀ ∈ S)
    (hP0 : c s₀ ∈ P') : ∃ s ∈ I, c s ∈ S' := by
  by_contra hno
  push Not at hno
  refine hc.2 (htrap I c hc.1 s₀ hs₀ fun s hsI hss => ?_)
  have hSF : c s ∈ S ∪ F := hs.le_mem (hc.1.le_of_le hs₀ hsI hss) (Or.inl h0)
  have hsP : c s ∈ P' := by
    by_contra hsP
    have hsF : c s ∈ F' := by
      rcases (hu' ▸ mem_univ (c s) : c s ∈ P' ∪ S' ∪ F') with (h | h) | h
      exacts [absurd h hsP, absurd h (hno s hsI), h]
    obtain ⟨_, ⟨u, -, rfl⟩, h1, h2⟩ := (isPreconnected_Icc.image c (Causal.CurveOn.continuousOn
      C.isRelFamily_le (hc.1.curve s₀ hs₀ s hsI))) P' F' hs'.isOpen_past hs'.isOpen_future (by
        rintro _ ⟨u, hu, rfl⟩
        rcases (hu' ▸ mem_univ (c u) : c u ∈ P' ∪ S' ∪ F') with (h | h) | h
        exacts [Or.inl h, absurd h (hno u (hc.1.ordConnected.out hs₀ hsI hu)), Or.inr h])
      ⟨_, ⟨s₀, ⟨le_rfl, hss⟩, rfl⟩, hP0⟩ ⟨_, ⟨s, ⟨hss, le_rfl⟩, rfl⟩, hsF⟩
    exact disjoint_left.1 hs'.disjoint h1 h2
  by_contra hsK
  have := hP _ hsK hsP
  exact hSF.elim (disjoint_left.1 hs.disjoint_past this) (disjoint_left.1 hs.disjoint this)

/-- **A surface with sides that fill `M`, whose sides are those of a Cauchy surface off a compact ball of a
static chart, is a Cauchy surface.** It may cross the first one, and need not be close to it
(`GX.CauchyTrap.exists_nhds_isCauchySurface` asks both). -/
theorem isCauchySurface_of_change [T2Space M] {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    {e : OpenPartialHomeomorph M (ℝ × X)} {q : M} (hC : C.CausallyArcConnected)
    (hiso : Causal.ChartIso C (Causal.staticCausality X) e) {R R' : ℝ} (hRR : R < R')
    (hcpt : IsCompact (closedBall (e q) R)) (ht : ball (e q) R' ⊆ e.target)
    (hs : IsSided C S P F) (hS : C.IsCauchySurface S) (hs' : IsSided C S' P' F')
    (hu' : P' ∪ S' ∪ F' = univ) (hK : ∀ z ∈ K, z ∈ e.source ∧ e z ∈ closedBall (e q) R)
    (hP : ∀ z ∉ K, z ∈ P' → z ∈ P) (hF : ∀ z ∉ K, z ∈ F' → z ∈ F) : C.IsCauchySurface S' := by
  have hcaus := isCausal_of_isSided hC hS hs
  refine isCauchySurface_of_meets hs' fun I c hc => ?_
  obtain ⟨_, ⟨⟨s₀, hs₀, rfl⟩, h0⟩, -⟩ := hS I c hc
  rcases (hu' ▸ mem_univ (c s₀) : c s₀ ∈ P' ∪ S' ∪ F') with (h | h) | h
  · exact exists_mem_of_past hs hs' hu' hP (fun J d hd s₁ hs₁ hm =>
      extensible_of_mem_closedBall hC hcaus hiso hRR hcpt ht hd hs₁ fun s hs hss => hK _ (hm s hs hss))
      hc hs₀ h0 h
  · exact ⟨s₀, hs₀, h⟩
  · have hcl : ∀ z' : ℝ × X, z' ∈ closedBall (flipChart e q) R ↔ (-z'.1, z'.2) ∈ closedBall (e q) R :=
      fun z' => by
        simp only [mem_closedBall, Prod.dist_eq, flipChart_apply, Real.dist_eq]
        rw [show z'.1 - -(e q).1 = -(-z'.1 - (e q).1) by ring, abs_neg]
    have hcpt' : IsCompact (closedBall (flipChart e q) R) := by
      have : closedBall (flipChart e q) R = flipHomeo X ⁻¹' closedBall (e q) R := by
        ext z'; exact hcl z'
      rw [this]; exact (flipHomeo X).isCompact_preimage.2 hcpt
    have hCd : C.dual.CausallyArcConnected := Causal.Causality.dual_causallyArcConnectedOn.2 hC
    obtain ⟨s, hs1, hs2⟩ := exists_mem_of_past (C := C.dual) hs.dual hs'.dual
      (by rw [← hu']; ext; simp only [mem_union]; tauto) hF (fun J d hd s₁ hs₁ hm =>
        extensible_of_mem_closedBall (e := flipChart e) (c₀ := flipChart e q) hCd
          (Causal.Causality.dual_isCausal.2 hcaus) (chartIso_flipChart hiso) hRR hcpt'
          (fun z' hz' => mem_flipChart_target.2 (ht (mem_ball_flip.1 hz'))) hd hs₁ fun s hs hss => by
            obtain ⟨j1, j2⟩ := hK _ (hm s hs hss)
            refine ⟨by rwa [flipChart_source], (hcl _).2 ?_⟩
            rw [flipChart_apply]; simpa using j2)
      hc.dual_reverse (s₀ := -s₀) (by simpa using hs₀) (by simpa using h0) (by simpa using h)
    exact ⟨-s, by simpa using hs1, hs2⟩

end Cauchy

/-! ## 6. From a rough Cauchy surface through `p` to a smooth one through the same `p`, flat there -/

section Through

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {X : Type} [MetricSpace X] [Causal.GeodesicSpace X] {e : OpenPartialHomeomorph M (ℝ × X)}
  {ν : X → ℝ} {w₀ : 𝔼} {S O : Set M} {p : M}

/-- **A smooth Cauchy surface through the same point, flat near it, in a given chart.** `M` Hausdorff and second
countable, `A` a particle structure at κ = −1, `C` its Causality of record; `S` achronal and met exactly once by
every inextensible causal curve, rough or not, compact or not; `p ∈ S`, `e` a static chart at `p` whose centre is
a centre of caps; `O ⊇ S` open. A homeomorphism `H` of `M` that keeps the singular set such that `H(S) ⊆ O` is a
smooth Cauchy surface, contains `p`, and is `{t = t(p)}` in `e` on a ball about `e p`. -/
theorem exists_smooth_flat_through [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace X]
    (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality) (hach : C.IsAchronal S)
    (hS : C.IsCauchySurface S) (hpS : p ∈ S) (hpe : p ∈ e.source)
    (hchart : IsStaticChart A e (e p).2 ν w₀) {ρc : ℝ} (hρc : 0 < ρc)
    (hcap : IsCapCentre A e ν w₀ (e p).2 ρc) (hO : IsOpen O) (hSO : S ⊆ O) :
    ∃ (H : M ≃ₜ M) (ρ : ℝ), IsSmoothCauchySurfaceFor A C (H '' S) ∧ H '' S ⊆ O ∧ p ∈ H '' S ∧
      (∀ z, H z ∈ A.sing ↔ z ∈ A.sing) ∧ IsGraphAt e (H '' S) p (fun _ => (e p).1) ρ := by
  have harc := causallyArcConnected hC
  have hiso := hchart.iso C hC
  obtain ⟨hu, hs, hgraph, hcl, -⟩ := sides_and_graph hA hC hach hS
  obtain ⟨f, ρ₀, hg⟩ := hgraph X e _ ν w₀ hchart p hpe hpS
  have hfa : (e p).1 = f (e p).2 := fst_eq hg hpe hpS
  -- the radius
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
  -- the graph of `f + ε` stays above the smoothed surface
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
  have hLF : L ⊆ C.Iplus ⊤ S := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨_, hfS y hy, lt_vertical hiso y (by linarith) fun t ht => ht3 (hcolumn y hy t ht)⟩
  -- the smoothing
  obtain ⟨Z, hZ, hZF, hend⟩ := exists_obstacle hA hC hach hS hO hSO
  obtain ⟨K₁, γ, ℓ, φ, H₁, hH, hsp, hZH, hlt, hsing⟩ := exists_smoothing hA hC hs hu hcl ⟨p, hpS⟩
    (hZ.union hLc.isClosed) (union_subset hZF hLF)
  obtain ⟨hcs, hS₂O⟩ := hend hH (isSmoothSpacelikeSurface_iff.1 hsp).1 (subset_union_left.trans hZH)
  have hs₂ := hH.sided
  have hu₂ : H₁ '' C.Iminus ⊤ S ∪ H₁ '' S ∪ H₁ '' C.Iplus ⊤ S = univ := by rw [hH.image_union, hu]
  obtain ⟨F, hF1, hF2, hF3⟩ := exists_graph_of_isSided hs₂ hchart hC (c := e p) (r := R) ht3
    (fun q _ => hu₂ ▸ mem_univ _) (lo := f) (hi := fun y => f y + ε)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.1], hs₂.mem_past_of_lt (hlt _ (hfS y (ball_subset_closedBall hy)))
          (Or.inl ⟨_, hfS y (ball_subset_closedBall hy), rfl⟩)⟩)
    (fun y hy => ⟨by
        have := abs_lt.1 (show |f y - (e p).1| < R - ε by linarith [hfε y (ball_subset_closedBall hy)])
        linarith [this.2], hZH (Or.inr ⟨_, ⟨y, ball_subset_closedBall hy, rfl⟩, rfl⟩)⟩)
    (fun y _ => by linarith)
  obtain ⟨hoff, hflat⟩ := hF F fun y hy => ⟨(hF2 y hy).1.le, (hF2 y hy).2.le⟩
  have hNR : closedBall (e p).2 (R / 2) ⊆ ball (e p).2 R := closedBall_subset_ball (by linarith)
  obtain ⟨h, K, hKc, hKs, hKid, hhs, -, hsm, hsd, hun, hpm, hG⟩ := exists_flat_of_graph hC hchart hs₂ hsp
    hpe (R := R) (fun G g1 g2 g3 y hy hr => hcap G g1 g2 g3 y (hy.trans_le h4) hr) htar hF1 hF3
    (hKR.of_isClosed_subset isClosed_closedBall (closedBall_subset_closedBall (by linarith))) hτ hτR hk
    (fun y hy => by
      have := abs_lt.1 (show |f y - (e p).1| < R - ε by
        linarith [hfε y (ball_subset_closedBall (hNR hy))])
      have := hF2 y (hNR hy)
      rw [abs_lt]; constructor <;> linarith [this.1, this.2]) hoff hflat
  -- it is a Cauchy surface
  have hcpt2 : IsCompact (closedBall (e p) R) := by
    rw [← closedBall_prod_same]; exact (isCompact_closedBall _ _).prod hKR
  have hcau : C.IsCauchySurface (h '' (H₁ '' S)) := isCauchySurface_of_change harc hiso
    (show R < 3 * R by linarith) hcpt2 ht3 hs₂ hcs.2.2.2.2.2 hsd (by rw [hun, hu₂])
    (fun z hz => ⟨(hKs hz).1, ball_subset_closedBall (hKs hz).2⟩)
    (fun z hz hz' => (mem_image_iff_of_notMem hKid hz _).1 hz')
    fun z hz hz' => (mem_image_iff_of_notMem hKid hz _).1 hz'
  have himg : H₁.trans h '' S = h '' (H₁ '' S) := by rw [image_image]; rfl
  obtain ⟨j1, j2⟩ := isSmoothSpacelikeSurface_iff.1 hsm
  refine ⟨H₁.trans h, τ / 2, ?_⟩
  rw [himg]
  refine ⟨⟨isCauchySurfaceFor_of_isSided hC j1 hsd hcau, j2⟩, fun z hz => ?_, hpm,
    fun z => (hhs _).trans (hsing z), hG⟩
  by_cases hzK : z ∈ K
  · have := (hσO (ball_subset_ball (by linarith : R ≤ σ) (hKs hzK).2)).2
    rwa [mem_preimage, e.left_inv (hKs hzK).1] at this
  · exact hS₂O ((mem_image_iff_of_notMem hKid hzK _).1 hz)

/-- **A static chart at any point, whose centre is a centre of caps.** -/
theorem exists_chart_capCentre (hA : A.IsParticleStructure) (p : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)) (ν : X → ℝ) (w₀ : 𝔼) (ρ : ℝ), p ∈ e.source ∧
      IsStaticChart A e (e p).2 ν w₀ ∧ 0 < ρ ∧ IsCapCentre A e ν w₀ (e p).2 ρ := by
  by_cases hp : p ∈ A.sing
  · obtain ⟨α, hα, e, hpe, hex, hchart, hsing, -⟩ := exists_isStaticChart_singular hA hp
    have ha : (e p).2 = SphHemiCone.apex := by rw [hex]
    exact ⟨SphHemiCone α, inferInstance, inferInstance, SphHemiCone.locallyCompactSpace, e, _, 0, 1, hpe,
      by rw [ha]; exact hchart, one_pos, by rw [ha]; exact isCapCentre_apex hchart hsing 1⟩
  · obtain ⟨e, ν, w₀, hpe, hchart, -⟩ := exists_isStaticChart_regular hp
    obtain ⟨ρ, hρ, -, hcap⟩ := exists_isCapCentre_regular hchart (b := (e p).2) ⟨p, hpe, hp, rfl⟩ univ_mem
    exact ⟨_, inferInstance, inferInstance, inferInstance, e, ν, w₀, ρ, hpe, hchart, hρ, hcap⟩

/-- **Through each point of a Cauchy surface, rough or not, there is a smooth one**: `M` Hausdorff and second
countable, `A` a particle structure at κ = −1, `S` a Cauchy surface, smooth or not
(`GX.CauchySmoothing.IsTopCauchySurfaceFor`), `p ∈ S`, regular or on a particle, `O ⊇ S` open. So « a slice
through `p` exists » is the same with slices that are `C^∞`, `C¹` or rough. -/
theorem exists_isSmoothCauchySurfaceFor_through [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hS : IsTopCauchySurfaceFor A C S) (hpS : p ∈ S) (hO : IsOpen O)
    (hSO : S ⊆ O) :
    ∃ H : M ≃ₜ M, IsSmoothCauchySurfaceFor A C (H '' S) ∧ H '' S ⊆ O ∧ p ∈ H '' S ∧
      ∀ z, H z ∈ A.sing ↔ z ∈ A.sing := by
  obtain ⟨X, _, _, _, e, ν, w₀, ρ, hpe, hchart, hρ, hcap⟩ := exists_chart_capCentre hA p
  obtain ⟨H, -, h1, h2, h3, h4, -⟩ := exists_smooth_flat_through hA hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2 hpS hpe
    hchart hρ hcap hO hSO
  exact ⟨H, h1, h2, h3, h4⟩

end Through

/-! ## 7. The slab between two smooth push-offs, and both bullets of the remark -/

section Slab

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}
  {T : Type*} [TopologicalSpace T] {p : M} {S S₀ O : Set M}

/-- **A cylindrical neighbourhood with `C^∞` slices**: `GX.SingularChartStructure.IsCylindrical` with
`IsSmoothSpacelikeSurface` in the place of `IsSpacelikeSurface`, for `S₋` and `S₊`; the caps `∂±U` are in them. -/
def IsSmoothCylindrical (A : SingularKStructure (-1) M) (C : Causal.Causality M) (T : Type*)
    [TopologicalSpace T] (p : M) (U : Set M) : Prop :=
  IsOpen U ∧ p ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin 3)) ∧
    Nonempty (↥(frontier U ∩ C.Iplus ⊤ {p}) ≃ₜ ℂ) ∧
    Nonempty (↥(frontier U ∩ C.Iminus ⊤ {p}) ≃ₜ ℂ) ∧
    ∃ Sm Sp : Set M, IsSmoothSpacelikeSurface A Sm ∧ IsSmoothSpacelikeSurface A Sp ∧ Disjoint Sm Sp ∧
      Nonempty (Sm ≃ₜ T) ∧ Nonempty (Sp ≃ₜ T) ∧ Sm ⊆ C.Iminus ⊤ Sp ∧
      C.Iplus ⊤ {p} ∩ Sp = frontier U ∩ C.Iplus ⊤ {p} ∧
      C.Iminus ⊤ {p} ∩ Sm = frontier U ∩ C.Iminus ⊤ {p}

/-- It is one of record. -/
theorem IsSmoothCylindrical.isCylindrical {U : Set M} (h : IsSmoothCylindrical A C T p U) :
    A.IsCylindrical C T p U := by
  obtain ⟨h1, h2, h3, h4, h5, Sm, Sp, h6, h7, h8⟩ := h
  exact ⟨h1, h2, h3, h4, h5, Sm, Sp, (isSmoothSpacelikeSurface_iff.1 h6).1,
    (isSmoothSpacelikeSurface_iff.1 h7).1, h8⟩

/-- The clauses of `GX.CylindricalRetract.IsSlabFor` with `S₋`, `S₊` smooth. -/
theorem isSmoothCylindrical_of_isSlabFor {U M' Sm Sp : Set M} (h : IsSlabFor A C T p U M' Sm Sp)
    (hm : IsSmoothSpacelikeSurface A Sm) (hp : IsSmoothSpacelikeSurface A Sp) :
    IsSmoothCylindrical A C T p U :=
  ⟨h.cyl.1, h.cyl.2.1, h.cyl.2.2.1, h.cyl.2.2.2.1, h.cyl.2.2.2.2.1, Sm, Sp, hm, hp, h.disjoint,
    h.homeo_past, h.homeo_future, h.lt, h.cap_future, h.cap_past⟩

/-- **`S₋` and `S₊` are smooth and bound an open slab about `S`**, `I⁺(S₋) ∩ I⁻(S₊) ≃ₜ S × ℝ`, of closure in
`O` and frontier `S₋ ∪ S₊`; each is sided by its past and its future, which with it fill the same open set as
those of `S`. -/
structure IsSmoothSlab (A : SingularKStructure (-1) M) (C : Causal.Causality M) (S O Sm Sp : Set M) :
    Prop where
  smooth_past : IsSmoothSpacelikeSurface A Sm
  smooth_future : IsSmoothSpacelikeSurface A Sp
  sided_past : IsSided C Sm (C.Iminus ⊤ Sm) (C.Iplus ⊤ Sm)
  sided_future : IsSided C Sp (C.Iminus ⊤ Sp) (C.Iplus ⊤ Sp)
  union_past : C.Iminus ⊤ Sm ∪ Sm ∪ C.Iplus ⊤ Sm = C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S
  union_future : C.Iminus ⊤ Sp ∪ Sp ∪ C.Iplus ⊤ Sp = C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S
  mid_subset : S ⊆ C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp
  closure_subset : closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) ⊆ O
  frontier_eq : frontier (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) = Sm ∪ Sp
  homeo : Nonempty (S × ℝ ≃ₜ (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp : Set M))

theorem IsSmoothSlab.mono {Sm Sp O' : Set M} (h : IsSmoothSlab A C S O Sm Sp) (hO : O ⊆ O') :
    IsSmoothSlab A C S O' Sm Sp := { h with closure_subset := h.closure_subset.trans hO }

theorem IsSmoothSlab.subset {Sm Sp : Set M} (h : IsSmoothSlab A C S O Sm Sp) : Sm ⊆ O ∧ Sp ⊆ O :=
  union_subset_iff.1 (h.frontier_eq ▸ frontier_subset_closure.trans h.closure_subset)

/-- The two push-offs bound such a slab. -/
theorem isSmoothSlab_of_isPushOffSeq [T2Space M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hSO : S ⊆ O) {b : ℕ → PushBox A O} {r r' : ℕ → ℝ}
    {φ : M → ℝ} {H H' : M ≃ₜ M} (h : IsPushOffSeq A C S b r r' φ H H')
    (hsm : IsSmoothSpacelikeSurface A (H '' S) ∧ IsSmoothSpacelikeSurface A (H' '' S)) :
    IsSmoothSlab A C S O (H' '' S) (H '' S) := by
  obtain ⟨⟨Ψ, -⟩, -, hfr⟩ := h.slab hA hC
  obtain ⟨t1, t2, t3⟩ := h.sided_top hA hC
  obtain ⟨u1, u2, u3⟩ := h.sided_bot hA hC
  have t4 := h.future.image_union
  have u4 := h.past.image_union
  rw [t2, t3] at t4
  rw [u2, u3] at u4
  exact ⟨hsm.2, hsm.1, u1, t1, by
    ext z; have := Set.ext_iff.1 u4 z; simp only [mem_union] at this ⊢; tauto, t4,
    fun z hz => ⟨h.subset_Iplus_bot hz, h.subset_Iminus_top hz⟩, h.closure_slab_subset hA hC hSO, hfr, ⟨Ψ⟩⟩

/-- **Close to a Cauchy surface of record the faces of such a slab are smooth Cauchy surfaces.** -/
theorem exists_nhds_isSmoothSlab [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S₀) : ∃ O₀, IsOpen O₀ ∧ S₀ ⊆ O₀ ∧ ∀ Sm Sp : Set M,
      IsSmoothSlab A C S₀ O₀ Sm Sp → IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp := by
  obtain ⟨O₀, h1, h2, h3⟩ := exists_nhds_slab hA hS
  refine ⟨O₀, h1, h2, fun Sm Sp h => ?_⟩
  obtain ⟨a1, a2⟩ := isSmoothSpacelikeSurface_iff.1 h.smooth_past
  obtain ⟨b1, b2⟩ := isSmoothSpacelikeSurface_iff.1 h.smooth_future
  obtain ⟨k1, k2⟩ := h3 Sm Sp a1 b1 h.sided_past h.sided_future h.mid_subset h.closure_subset h.frontier_eq
  exact ⟨⟨k1, a2⟩, k2, b2⟩

/-- **Both bullets of the remark at a smooth slice, with smooth slices and in any open set** (BBS § 7.2,
l.3031–3040). `M` Hausdorff and second countable, `A` a particle structure at κ = −1, `S₀ ≃ₜ T` a smooth Cauchy
surface, `p ∈ S₀`, regular or on a particle, `O ⊇ S₀` open, `N` a neighbourhood of `p`. There are a cylindrical
`U ⊆ N` and slices `S₋`, `S₊`, smooth Cauchy surfaces in `O`, such that `M' = I⁺(S₋) ∩ I⁻(S₊)` has all the clauses
of `GX.CylindricalRetract.IsSlabFor` and of `IsSmoothSlab`; its closure is a strong deformation retract of `M`, and
it is itself a weak one. -/
theorem exists_smooth_slab [T2Space M] [SecondCountableTopology M] (hA : A.IsParticleStructure)
    (hS : IsSmoothCauchySurfaceFor A C S₀) (hT : Nonempty (S₀ ≃ₜ T)) (hp : p ∈ S₀) (hO : IsOpen O)
    (hSO : S₀ ⊆ O) {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ U Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) Sm Sp ∧
      IsSmoothSlab A C S₀ O Sm Sp ∧ IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
      IsStrongDeformationRetract (closure (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp)) ∧
      IsWeakDeformationRetract (C.Iplus ⊤ Sm ∩ C.Iminus ⊤ Sp) := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  obtain ⟨O₀, hO₀, hSO₀, hcau⟩ := exists_nhds_isSmoothSlab hA hS.1
  have hSm : IsSmoothSpacelikeSurface A S₀ := isSmoothSpacelikeSurface_iff.2 ⟨hS.1.2.1, hS.2⟩
  obtain ⟨⟨hC, hSs, -, hac, hach, hCS⟩, -⟩ := hS
  obtain ⟨u0, hs, -⟩ := sides_and_graph hA hC hach hCS
  have hO'o : IsOpen (O ∩ O₀) := hO.inter hO₀
  have hSO' : S₀ ⊆ O ∩ O₀ := subset_inter hSO hSO₀
  obtain ⟨b₀, hpV, hSK, hpol⟩ := exists_pushBox_isPolarAt hA hSs hp (hO'o.mem_nhds (hSO' hp))
  obtain ⟨b, φ, f, ρ, ε₀, -, -, hε₀, -, hg, hall⟩ := exists_isPushOffSeq_smooth hA hC hSm hac hach hO'o
    hSO' (by rw [u0]; exact subset_univ _) b₀ hp hpV hSK
  have H := b₀.isPushBox
  have hpe := H.core_subset (H.nhd_subset hpV).1
  haveI := hpol.locallyCompactSpace
  obtain ⟨r, -, ε₁, hε₁, hsize⟩ := exists_chartTube_subset hpe hp hg hN
  obtain ⟨hsz, hsub⟩ := hsize _ (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨s, s', J, J', -, -, -, hP, hsm, hgr⟩ := hall _ (lt_min hε₀ hε₁) (min_le_left _ _) (fun _ => 1)
    fun _ => one_pos
  have hSS : IsSlicePair A C T b₀.e p f ρ (min ε₀ ε₁) (J' '' S₀) (J '' S₀) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP hgr
  have hiso := H.isStaticChart.iso C hC
  obtain ⟨h1, h2, h3⟩ := isCylindrical_chartTube (causallyArcConnected hC) hiso hpe hpol hp hs hg hSS hsz
  have hsl := isSmoothSlab_of_isPushOffSeq hA hC hSO' hP hsm
  obtain ⟨c1, c2⟩ := hcau _ _ (hsl.mono inter_subset_right)
  obtain ⟨⟨Ψ, k⟩, Φ, k'⟩ := exists_clocks (locStatic_of_particle hA hC).isPushable hs hCS
  obtain ⟨-, -, r1, r2⟩ := slab_retracts hs hsl.sided_past hsl.sided_future u0 (hsl.union_past.trans u0)
    (hsl.union_future.trans u0)
    (union_subset (fun z hz => (hsl.mid_subset hz).1) fun z ⟨w, hw, hwz⟩ => by
      obtain ⟨v, hv, hvw⟩ := (hsl.mid_subset hw).1
      exact ⟨v, hv, C.lt_trans hvw hwz⟩)
    (union_subset (fun z ⟨w, hw, hwz⟩ => by
      obtain ⟨v, hv, hvw⟩ := (hsl.mid_subset hw).2
      exact ⟨v, hv, C.lt_trans hwz hvw⟩) fun z hz => (hsl.mid_subset hz).2) k k'
  refine ⟨_, _, _, hsub, ⟨h1, hSS.spacelike_past, hSS.spacelike_future, hSS.disjoint,
    hSS.homeo_past, hSS.homeo_future, hSS.past_subset, h2.1.trans h2.2.symm, h3.1.trans h3.2.symm, ?_,
    C.isOpen_Iplus.inter C.isOpen_Iminus, ?_, hsl.frontier_eq⟩, hsl.mono inter_subset_left, c1, c2, r1, r2⟩
  swap
  · obtain ⟨Ψ'⟩ := hsl.homeo
    obtain ⟨t⟩ := hT
    exact ⟨Ψ'.symm.trans (t.prodCongr (Homeomorph.refl ℝ))⟩
  -- the tube is between the two graphs
  rintro z ⟨hz, hzt⟩
  set ε := min ε₀ ε₁
  have hε : 0 < ε := hsz.pos'
  have hsub' := closedTube_subset_ball' hg hpe hp hsz.pos hε.le (by linarith [hsz.room])
  have m : ∀ t : ℝ, |t - f (b₀.e z).2| ≤ ε → (t, (b₀.e z).2) ∈ ball (b₀.e p) ρ := fun t ht =>
    hsub' ⟨hzt.1.le, ht⟩
  have hzb := abs_lt.1 hzt.2
  have e0 : b₀.e.symm ((b₀.e z).1, (b₀.e z).2) = z := b₀.e.left_inv hz
  constructor
  · refine ⟨b₀.e.symm (f (b₀.e z).2 - ε, (b₀.e z).2),
      (hgr _ (m _ (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]))).2.2 rfl, ?_⟩
    have := lt_vertical hiso (b₀.e z).2 (t₀ := f (b₀.e z).2 - ε) (t₁ := (b₀.e z).1)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this
  · refine ⟨b₀.e.symm (f (b₀.e z).2 + ε, (b₀.e z).2),
      (hgr _ (m _ (by rw [add_sub_cancel_left, abs_of_pos hε]))).1.2 rfl, ?_⟩
    have := lt_vertical hiso (b₀.e z).2 (t₀ := (b₀.e z).1) (t₁ := f (b₀.e z).2 + ε)
      (by linarith) fun τ hτ => hg.2.1 (m τ (abs_le.2 ⟨by linarith [hτ.1], by linarith [hτ.2]⟩))
    rwa [e0] at this

/-- **Both bullets, the slice being rough, the slices `S₋`, `S₊` smooth**: `S₀ ≃ₜ T` a Cauchy surface, smooth or not
(`GX.CauchySmoothing.IsTopCauchySurfaceFor`), `M` second countable. -/
theorem itemize_spacelike_slice_through_of_isTopCauchySurfaceFor [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) (hS : IsTopCauchySurfaceFor A C S₀) (hT : Nonempty (S₀ ≃ₜ T))
    (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧
        IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  obtain ⟨H, hH, -, hpH, -⟩ := exists_isSmoothCauchySurfaceFor_through hA hS hp isOpen_univ (subset_univ _)
  obtain ⟨t⟩ := hT
  have key : ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧
      IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
      IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := fun N hN => by
    obtain ⟨U, Sm, Sp, h1, h2, -, h3⟩ := exists_smooth_slab hA hH ⟨(H.image S₀).symm.trans t⟩ hpH isOpen_univ
      (subset_univ _) hN
    exact ⟨U, _, Sm, Sp, h1, h2, h3⟩
  refine ⟨⟨fun N => ⟨fun hN => ?_, fun ⟨U, hU, hUN⟩ => mem_of_superset hU.isCylindrical.mem_nhds hUN⟩⟩, key⟩
  obtain ⟨U, _, _, _, h1, h2, ⟨h3, h3'⟩, ⟨h4, h4'⟩, -⟩ := key N hN
  exact ⟨U, isSmoothCylindrical_of_isSlabFor h2 (isSmoothSpacelikeSurface_iff.2 ⟨h3.2.1, h3'⟩)
    (isSmoothSpacelikeSurface_iff.2 ⟨h4.2.1, h4'⟩), h1⟩

/-- **Both bullets for particle structures with `C^∞` slices** (BBS § 7.2, l.3031–3040, in the form of DEC-291,
DEC-292): `GX.CylindricalRetract.itemize_spacelike_slice_through`, the same hypotheses, with `S₋` and `S₊` smooth
Cauchy surfaces in both bullets. `S₀` is a Cauchy surface of record with countably many components; it is not asked
to be `C^∞`. -/
theorem itemize_spacelike_slice_through_smooth [T2Space M] (hA : A.IsParticleStructure)
    (hS : A.IsCauchySurfaceFor C S₀) [Countable (ConnectedComponents S₀)] (hT : Nonempty (S₀ ≃ₜ T))
    (hp : p ∈ S₀) :
    (𝓝 p).HasBasis (IsSmoothCylindrical A C T p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set M, U ⊆ N ∧ IsSlabFor A C T p U M' Sm Sp ∧
        IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  haveI := secondCountableTopology_of_isCauchySurfaceFor hA hS
  exact itemize_spacelike_slice_through_of_isTopCauchySurfaceFor hA (isTopCauchySurfaceFor_of_record hS) hT hp

end Slab

/-! ## 8. The flat slice and its cylindrical tubes, smooth -/

section Cylinders

open GX.SurgeryKey GX.ParticleChart GX.SphHemiCone GX.SliceFlat

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M} {C : Causal.Causality M}

/-- **A smooth slice made flat near `p`, by a homeomorphism with a small compact support.** `M` Hausdorff, `C` the
Causality of record of a particle structure `A`; `S` a smooth space-like surface, acausal and achronal, `p ∈ S`, in a
static chart `e` at `p` whose centre is a centre of caps a strict graph; `O` a neighbourhood of `p`. As
`GX.SliceFlat.exists_slice_flat`, for a regular `p` too, with `h(S)` smooth, and Cauchy if `S` is. -/
theorem exists_smooth_flat [T2Space M] {X : Type} [MetricSpace X] [Causal.GeodesicSpace X]
    [LocallyCompactSpace X] {e : OpenPartialHomeomorph M (ℝ × X)} {ν : X → ℝ} {w₀ : 𝔼} {S O : Set M} {p : M}
    {f : X → ℝ} {ρ₀ ρc : ℝ} (hA : A.IsParticleStructure) (hC : C.toPrecausality = A.precausality)
    (hS : IsSmoothSpacelikeSurface A S) (hac : C.IsAcausal S) (hach : C.IsAchronal S) (hpS : p ∈ S)
    (hpe : p ∈ e.source) (hchart : IsStaticChart A e (e p).2 ν w₀) (hρc : 0 < ρc)
    (hcap : IsCapCentre A e ν w₀ (e p).2 ρc) (hg : IsGraphAt e S p f ρ₀) (hO : O ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ : ℝ), IsCompact K ∧ K ⊆ O ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ IsSmoothSpacelikeSurface A (h '' S) ∧
      C.IsAcausal (h '' S) ∧ C.IsAchronal (h '' S) ∧ p ∈ h '' S ∧
      IsGraphAt e (h '' S) p (fun _ => (e p).1) ρ ∧
      (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S = univ → C.IsCauchySurface S → C.IsCauchySurface (h '' S)) := by
  have hfa : (e p).1 = f (e p).2 := fst_eq hg hpe hpS
  have hs := isSided_of_isAcausal hA hC (isSmoothSpacelikeSurface_iff.1 hS).1 hac hach
  have hO' : e.symm ⁻¹' O ∈ 𝓝 (e p) := by
    have hc := e.continuousAt_symm (e.map_source hpe)
    rw [ContinuousAt, e.left_inv hpe] at hc
    exact hc hO
  obtain ⟨σ, hσ, hσO⟩ := Metric.mem_nhds_iff.1 hO'
  obtain ⟨rc, hrc, hcpt⟩ := Metric.exists_isCompact_closedBall (e p).2
  obtain ⟨R, hR, h1, h2, h3, h4⟩ : ∃ R > 0, R < ρ₀ ∧ R ≤ σ ∧ R ≤ rc ∧ R ≤ ρc := by
    have hm : 0 < min (min ρ₀ σ) (min rc ρc) := lt_min (lt_min hg.1 hσ) (lt_min hrc hρc)
    refine ⟨min (min ρ₀ σ) (min rc ρc) / 2, by linarith, ?_, ?_, ?_, ?_⟩
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_left (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_left _ _)]
    · linarith [(min_le_right (min ρ₀ σ) (min rc ρc)).trans (min_le_right _ _)]
  have hKR : IsCompact (closedBall (e p).2 R) := hcpt.of_isClosed_subset isClosed_closedBall
    (closedBall_subset_closedBall h3)
  have hsub : ball (e p) R ⊆ ball (e p) ρ₀ := ball_subset_ball h1.le
  have hsub2 : ball (e p).2 R ⊆ ball (e p).2 ρ₀ := ball_subset_ball h1.le
  obtain ⟨τ, k, ε, hτ, hτR, hk, hε, hfε, hF⟩ := GX.SmoothSlices.exists_params hR h1 hKR hg.2.2.2
  rw [← hfa] at hfε hF
  obtain ⟨hoff, hflat⟩ := hF f fun y _ => ⟨le_rfl, by linarith⟩
  have hNR : closedBall (e p).2 (R / 2) ⊆ closedBall (e p).2 R :=
    closedBall_subset_closedBall (by linarith)
  obtain ⟨h, K, hKc, hKs, hKid, hhs, hhp, hsm, hsd, hun, hpm, hG⟩ := exists_flat_of_graph hC hchart hs hS
    hpe (R := R) (fun G g1 g2 g3 y hy hr => hcap G g1 g2 g3 y (hy.trans_le h4) hr) (hsub.trans hg.2.1)
    (fun q hq => hg.2.2.1 q (hsub hq)) (fun y hy y' hy' => hg.2.2.2 y (hsub2 hy) y' (hsub2 hy'))
    (hKR.of_isClosed_subset isClosed_closedBall hNR) hτ hτR hk
    (fun y hy => by linarith [hfε y (hNR hy)]) hoff hflat
  refine ⟨h, K, τ / 2, hKc, fun z hz => ?_, hKid, hhs, hhp hfa.symm, hsm, hsd.isAcausal, hsd.isAchronal, hpm,
    hG, fun hu hCS => ?_⟩
  · have := hσO (ball_subset_ball h2 (hKs hz).2)
    rwa [mem_preimage, e.left_inv (hKs hz).1] at this
  · have hcpt2 : IsCompact (closedBall (e p) R) := by
      rw [← closedBall_prod_same]; exact (isCompact_closedBall _ _).prod hKR
    exact isCauchySurface_of_change (causallyArcConnected hC) (hchart.iso C hC) h1 hcpt2 hg.2.1 hs hCS hsd
      (by rw [hun, hu]) (fun z hz => ⟨(hKs hz).1, ball_subset_closedBall (hKs hz).2⟩)
      (fun z hz hz' => (mem_image_iff_of_notMem hKid hz _).1 hz')
      fun z hz hz' => (mem_image_iff_of_notMem hKid hz _).1 hz'

variable {T : Type*} [TopologicalSpace T] {θ : ℝ} [Fact (0 < θ)]
  {g : OpenPartialHomeomorph M (ParticleSpace θ)} {p : M} {t₀ : ℝ} {O N : Set M}

/-- **The cylindrical tubes of a smooth slice flat near `p`**, in a chart `g` into `𝒫_θ` with
`g p = (t₀, apex)`: `GX.SliceFlat.exists_flat_cylinders` from the flat slice on, with `S₋`, `S₊` smooth and the
clauses of the slab (`IsSmoothSlab`). -/
theorem exists_cylinders_of_flat [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) {S : Set M}
    (hS : IsSmoothSpacelikeSurface A S) (hac : C.IsAcausal S) (hach : C.IsAchronal S)
    (hT : Nonempty (S ≃ₜ T)) (hpS : p ∈ S) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex)) {ρ₁ : ℝ}
    (hG₁ : IsGraphAt g S p (fun _ => t₀) ρ₁) (hO : IsOpen O) (hSO : S ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ ρ r₀ : ℝ, IsGraphAt g S p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, IsSmoothSlab A C S O Sm Sp ∧ IsFlatCylinder A C T g p t₀ ρ δ r S Sm Sp := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  have hps : p ∈ A.sing := (mem_sing_iff_of_isIso hg hpg).1 (by rw [h0])
  have hSs := (isSmoothSpacelikeSurface_iff.1 hS).1
  have hs := isSided_of_isAcausal hA hC hSs hac hach
  set O' : Set M := O ∩ (C.Iminus ⊤ S ∪ S ∪ C.Iplus ⊤ S) with hO'
  have hO'o : IsOpen O' := hO.inter hs.isOpen_union
  have hSO' : S ⊆ O' := fun z hz => ⟨hSO hz, Or.inl (Or.inr hz)⟩
  obtain ⟨-, β, K', G, V, δ₀, h', H, hpV, hSK⟩ :=
    exists_isPushBox_of_isIso hA hg hSs (hO'o.mem_nhds (hSO' hpS)) hpg hps hpS
  let b₀ : PushBox A O' := ⟨SphHemiCone θ, g, _, _, _, β, K', G, V, δ₀, h', H⟩
  obtain ⟨b, φ, f, ρ₂, ε₀, -, -, hε₀, hε₀ρ, hgf, hall⟩ := exists_isPushOffSeq_smooth hA hC hS hac hach hO'o hSO'
    inter_subset_right b₀ hpS hpV hSK
  -- the function of the push box is the constant `t₀` near the apex
  change IsGraphAt g S p f ρ₂ at hgf
  have hρ : 0 < min ρ₁ ρ₂ := lt_min hG₁.1 hgf.1
  have hft : ∀ y ∈ ball (g p).2 (min ρ₁ ρ₂), f y = t₀ := fun y hy => by
    have hq : (t₀, y) ∈ ball (g p) (min ρ₁ ρ₂) :=
      mem_ball_iff.2 ⟨by rw [h0]; exact mem_ball_self hρ, hy⟩
    exact ((hgf.2.2.1 _ (ball_subset_ball (min_le_right _ _) hq)).1
      ((hG₁.2.2.1 _ (ball_subset_ball (min_le_left _ _) hq)).2 rfl)).symm
  obtain ⟨r₁, hr₁, hsubN⟩ := exists_particleTube_subset hpg h0 hN
  have hπ := Real.pi_pos
  have hr₀ : 0 < min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)) := by positivity
  have hG : IsGraphAt g S p (fun _ => t₀) (min ρ₁ ρ₂) :=
    ⟨hρ, (ball_subset_ball (min_le_left _ _)).trans hG₁.2.1,
      fun q hq => hG₁.2.2.1 q (ball_subset_ball (min_le_left _ _) hq),
      fun y _ y' _ hne => by simpa using dist_pos.2 hne⟩
  refine ⟨min ρ₁ ρ₂, min (min (min ρ₁ ρ₂ / 4) ε₀) (min r₁ (Real.pi / 4)), hG, hr₀,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith), fun δ r hδ hδr hr => ?_⟩
  have e1 := hr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 := hr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 := hr.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 := hr.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨s, s', J, J', -, -, -, hP, hsm, hgr⟩ := hall δ hδ (hδr.le.trans e2) (fun _ => 1) fun _ => one_pos
  have hSS : IsSlicePair A C T g p (fun _ => t₀) (min ρ₁ ρ₂) δ (J' '' S) (J '' S) :=
    isSlicePair_of_isPushOffSeq hA hC hT hP fun q hq => by
      have := hgr q (ball_subset_ball (min_le_right _ _) hq)
      rwa [hft q.2 (mem_ball_iff.1 hq).2] at this
  exact ⟨hsubN δ r hδr e3, J' '' S, J '' S,
    (isSmoothSlab_of_isPushOffSeq hA hC hSO' hP hsm).mono inter_subset_left,
    isFlatCylinder_of_isSlicePair hC hg hpg h0 hpS hs hG hSS hδ hδr (by linarith) (by linarith)
      hP.bot_subset_Iminus hP.subset_Iminus_top⟩

/-- The centre of a chart into `𝒫_θ` at a point of the particle is a centre of caps. -/
theorem isCapCentre_of_isIso (hg : A.IsIso (particleStructure θ) g) (h0 : g p = (t₀, apex)) :
    IsStaticChart A g (g p).2 (tanRad θ) 0 ∧ IsCapCentre A g (tanRad θ) 0 (g p).2 1 := by
  rw [h0]
  exact ⟨isStaticChart_of_isIso hg, isCapCentre_apex (isStaticChart_of_isIso hg)
    (fun _ hy => mem_sing_iff_of_isIso hg hy) 1⟩

/-- **A flat smooth slice and its smooth cylindrical tubes**: `GX.SliceFlat.exists_flat_cylinders` for `S₀` a smooth
space-like surface, acausal and achronal, `M` σ-compact, with `S₀′ = h(S₀)`, `S₋` and `S₊` smooth. `h` is still the
identity off a compact part of `O ∩ N`. -/
theorem exists_smooth_flat_cylinders [T2Space M] [SigmaCompactSpace M] (hA : A.IsParticleStructure)
    (hC : C.toPrecausality = A.precausality) (hg : A.IsIso (particleStructure θ) g) {S₀ : Set M}
    (hS : IsSmoothSpacelikeSurface A S₀) (hac : C.IsAcausal S₀) (hach : C.IsAchronal S₀)
    (hT : Nonempty (S₀ ≃ₜ T)) (hpS : p ∈ S₀) (hpg : p ∈ g.source) (h0 : g p = (t₀, apex))
    (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ r₀ : ℝ), IsCompact K ∧ K ⊆ O ∩ N ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ p ∈ h '' S₀ ∧ h '' S₀ ⊆ O ∧
      IsSmoothSpacelikeSurface A (h '' S₀) ∧ C.IsAcausal (h '' S₀) ∧ C.IsAchronal (h '' S₀) ∧
      IsGraphAt g (h '' S₀) p (fun _ => t₀) ρ ∧ 0 < r₀ ∧ r₀ < Real.pi / 2 ∧
      ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, IsSmoothSlab A C (h '' S₀) O Sm Sp ∧
          IsFlatCylinder A C T g p t₀ ρ δ r (h '' S₀) Sm Sp := by
  obtain ⟨f, ρ₀, hgr⟩ := exists_isGraphAt_of_isIso hg (isSmoothSpacelikeSurface_iff.1 hS).1 hpS hpg
  obtain ⟨hchart, hcap⟩ := isCapCentre_of_isIso hg h0
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨h, K, ρ₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, -⟩ := exists_smooth_flat hA hC hS hac hach hpS hpg
    hchart one_pos hcap hgr (inter_mem (hO.mem_nhds (hSO hpS)) hN)
  have hS'O : h '' S₀ ⊆ O := fun z hz => by
    by_cases hzK : z ∈ K
    · exact (h2 hzK).1
    · exact hSO ((mem_image_iff_of_notMem h3 hzK _).1 hz)
  rw [h0] at h10
  obtain ⟨t⟩ := hT
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := exists_cylinders_of_flat hA hC hg h6 h7 h8 ⟨(h.image S₀).symm.trans t⟩ h9 hpg h0
    h10 hO hS'O hN
  exact ⟨h, K, ρ, r₀, h1, h2, h3, h4, h5, h9, hS'O, h6, h7, h8, k1, k2, k3, k4⟩

/-- **The side of `M` of `bbscor:hs_sphere_lemma_surgery_key_spacetime` with smooth slices, `S₀` rough or not.** `M`
Hausdorff and second countable, `S₀ ≃ₜ T` a Cauchy surface, smooth or not, through the point `p` of a particle; `g`,
`O`, `N` as in `GX.SliceFlat.exists_flat_cylinders`. There are a homeomorphism `H` of `M` that keeps the singular set,
with `S₀′ = H(S₀) ⊆ O` a smooth Cauchy surface through `p`, equal to `{t = t₀}` in `g` on the ball of radius `ρ`, and
`r₀ > 0` such that for all `0 < δ < r ≤ r₀` the tube `C = g⁻¹{|t − t₀| < δ, σ < r}` is in `N` and there are smooth
Cauchy surfaces `S₋`, `S₊` in `O` with the clauses `IsSmoothSlab` and `IsFlatCylinder`. -/
theorem exists_smooth_flat_cylinders_of_isTopCauchySurfaceFor [T2Space M] [SecondCountableTopology M]
    (hA : A.IsParticleStructure) {S₀ : Set M} (hS : IsTopCauchySurfaceFor A C S₀)
    (hg : A.IsIso (particleStructure θ) g) (hT : Nonempty (S₀ ≃ₜ T)) (hpS : p ∈ S₀) (hpg : p ∈ g.source)
    (h0 : g p = (t₀, apex)) (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (H : M ≃ₜ M) (ρ r₀ : ℝ), (∀ z, H z ∈ A.sing ↔ z ∈ A.sing) ∧ p ∈ H '' S₀ ∧ H '' S₀ ⊆ O ∧
      IsSmoothCauchySurfaceFor A C (H '' S₀) ∧ IsGraphAt g (H '' S₀) p (fun _ => t₀) ρ ∧ 0 < r₀ ∧
      r₀ < Real.pi / 2 ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
          IsSmoothSlab A C (H '' S₀) O Sm Sp ∧ IsFlatCylinder A C T g p t₀ ρ δ r (H '' S₀) Sm Sp := by
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  obtain ⟨hchart, hcap⟩ := isCapCentre_of_isIso hg h0
  obtain ⟨H, ρ₁, h1, h2, h3, h4, h5⟩ := exists_smooth_flat_through hA hS.1 hS.2.2.2.2.1 hS.2.2.2.2.2 hpS hpg
    hchart one_pos hcap hO hSO
  rw [h0] at h5
  obtain ⟨O₀, hO₀, hSO₀, hcau⟩ := exists_nhds_isSmoothSlab hA h1.1
  obtain ⟨t⟩ := hT
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := exists_cylinders_of_flat hA hS.1 hg
    (isSmoothSpacelikeSurface_iff.2 ⟨h1.1.2.1, h1.2⟩) h1.1.2.2.2.1 h1.1.2.2.2.2.1 ⟨(H.image S₀).symm.trans t⟩ h3 hpg
    h0 h5 (hO.inter hO₀) (subset_inter h2 hSO₀) hN
  refine ⟨H, ρ, r₀, h4, h3, h2, h1, k1, k2, k3, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨j1, Sm, Sp, j2, j3⟩ := k4 δ r hδ hδr hr
  obtain ⟨c1, c2⟩ := hcau _ _ (j2.mono inter_subset_right)
  exact ⟨j1, Sm, Sp, c1, c2, j2.mono inter_subset_left, j3⟩

/-- **`GX.SliceFlat.exists_flat_cylinders_of_isCauchySurfaceFor` with a smooth `S₀`**, a Cauchy surface with
countably many components: `h` is the identity off a compact part of `O ∩ N`, and `S₀′ = h(S₀)`, `S₋`, `S₊` are
smooth Cauchy surfaces. -/
theorem exists_smooth_flat_cylinders_of_isSmoothCauchySurfaceFor [T2Space M] (hA : A.IsParticleStructure)
    {S₀ : Set M} (hS : IsSmoothCauchySurfaceFor A C S₀) [Countable (ConnectedComponents S₀)]
    (hg : A.IsIso (particleStructure θ) g) (hT : Nonempty (S₀ ≃ₜ T)) (hpS : p ∈ S₀) (hpg : p ∈ g.source)
    (h0 : g p = (t₀, apex)) (hO : IsOpen O) (hSO : S₀ ⊆ O) (hN : N ∈ 𝓝 p) :
    ∃ (h : M ≃ₜ M) (K : Set M) (ρ r₀ : ℝ), IsCompact K ∧ K ⊆ O ∩ N ∧ (∀ z ∉ K, h z = z) ∧
      (∀ z, h z ∈ A.sing ↔ z ∈ A.sing) ∧ h p = p ∧ p ∈ h '' S₀ ∧ h '' S₀ ⊆ O ∧
      IsSmoothCauchySurfaceFor A C (h '' S₀) ∧ IsGraphAt g (h '' S₀) p (fun _ => t₀) ρ ∧ 0 < r₀ ∧
      r₀ < Real.pi / 2 ∧ ∀ δ r, 0 < δ → δ < r → r ≤ r₀ → particleTube g t₀ δ r ⊆ N ∧
        ∃ Sm Sp : Set M, IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
          IsSmoothSlab A C (h '' S₀) O Sm Sp ∧ IsFlatCylinder A C T g p t₀ ρ δ r (h '' S₀) Sm Sp := by
  haveI := secondCountableTopology_of_isCauchySurfaceFor hA hS.1
  haveI := locallyCompactSpace_of_isParticleStructure hA
  haveI := SphHemiCone.locallyCompactSpace (α := θ)
  have hSm : IsSmoothSpacelikeSurface A S₀ := isSmoothSpacelikeSurface_iff.2 ⟨hS.1.2.1, hS.2⟩
  obtain ⟨⟨hC, hSs, -, hac, hach, hCS⟩, -⟩ := hS
  obtain ⟨u0, -⟩ := sides_and_graph hA hC hach hCS
  obtain ⟨f, ρ₀, hgr⟩ := exists_isGraphAt_of_isIso hg hSs hpS hpg
  obtain ⟨hchart, hcap⟩ := isCapCentre_of_isIso hg h0
  obtain ⟨h, K, ρ₁, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := exists_smooth_flat hA hC hSm hac hach hpS hpg
    hchart one_pos hcap hgr (inter_mem (hO.mem_nhds (hSO hpS)) hN)
  have hS'O : h '' S₀ ⊆ O := fun z hz => by
    by_cases hzK : z ∈ K
    · exact (h2 hzK).1
    · exact hSO ((mem_image_iff_of_notMem h3 hzK _).1 hz)
  rw [h0] at h10
  obtain ⟨j1, j2⟩ := isSmoothSpacelikeSurface_iff.1 h6
  have hcs : IsSmoothCauchySurfaceFor A C (h '' S₀) :=
    ⟨isCauchySurfaceFor_of_isSided hC j1 (isSided_of_isAcausal hA hC j1 h7 h8) (h11 u0 hCS), j2⟩
  obtain ⟨O₀, hO₀, hSO₀, hcau⟩ := exists_nhds_isSmoothSlab hA hcs.1
  obtain ⟨t⟩ := hT
  obtain ⟨ρ, r₀, k1, k2, k3, k4⟩ := exists_cylinders_of_flat hA hC hg h6 h7 h8 ⟨(h.image S₀).symm.trans t⟩ h9 hpg h0
    h10 (hO.inter hO₀) (subset_inter hS'O hSO₀) hN
  refine ⟨h, K, ρ, r₀, h1, h2, h3, h4, h5, h9, hS'O, hcs, k1, k2, k3, fun δ r hδ hδr hr => ?_⟩
  obtain ⟨i1, Sm, Sp, i2, i3⟩ := k4 δ r hδ hδr hr
  obtain ⟨c1, c2⟩ := hcau _ _ (i2.mono inter_subset_right)
  exact ⟨i1, Sm, Sp, c1, c2, i2.mono inter_subset_left, i3⟩

end Cylinders

/-! ## 9. Instances -/

section Level

/-- **The levels of a Fuchsian particle spacetime are `C^∞` off the lines.** The proof is that of
`GX.UnorientedHypConeStructure.fuchsK_isSpacelikeC1_level`, with the order changed. -/
theorem isSpacelikeSmooth_level {S : Type*} [TopologicalSpace S] (A : UnorientedHypConeStructure S) (c : ℝ) :
    IsSpacelikeSmooth A.fuchsK ({p : ℝ × S | p.1 = c} ∩ A.fuchsK.singᶜ) := by
  rintro x ⟨hxc, -⟩ _ ⟨e, he, rfl⟩ hxe
  have hxc' : x.1 = c := hxc
  rw [fuchsKChart_source] at hxe
  have hz0 : ((e x.2 : HypSn) : KAmb 2).1 ≠ 0 := by
    have h1 := (mem_hypSnSet_iff.1 (e x.2).2).2
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg ‖((e x.2 : HypSn) : KAmb 2).2.2‖]
  obtain ⟨c', hcos, hsin, hzσ⟩ : ∃ c' : ℝ, (Real.cos c' = 1 ∨ Real.cos c' = -1) ∧
      Real.sin c' = 0 ∧ 0 < Real.cos c' * ((e x.2 : HypSn) : KAmb 2).1 := by
    rcases hz0.lt_or_gt with hn | hp
    · exact ⟨Real.pi, Or.inr Real.cos_pi, Real.sin_pi, by rw [Real.cos_pi]; linarith⟩
    · exact ⟨0, Or.inl Real.cos_zero, Real.sin_zero, by rw [Real.cos_zero]; linarith⟩
  set k := hypSnSheetChart (Real.cos c') hcos with hk
  have hks : ∀ u, ((k.symm u : HypSn) : KAmb 2) = adsCoverMap (AdSCover.mk c' u) := by
    intro u
    show ((Real.cos c' * √(1 + ‖u‖ ^ 2), ((0 : ℝ), u)) : KAmb 2) = _
    simp only [adsCoverMap, adsRad, AdSCover.angle_mk, AdSCover.space_mk, hsin, mul_zero,
      mul_comm (Real.cos c')]
  have hkc : Continuous k.symm := continuousOn_univ.1 k.continuousOn_invFun
  set f : EuclideanSpace ℝ (Fin 2) → KAmb 2 :=
    fun u => normalEvolPt c (adsCoverMap (AdSCover.mk c' u)) with hf
  have hfd : ∀ u, HasFDerivAt f ((Real.cosh c)⁻¹ • adsSliceDeriv c' u) u := fun u =>
    ((hasFDerivAt_adsCoverMap_mk c' u).add_const (Real.sinh c • adsNormalVec)).const_smul (Real.cosh c)⁻¹
  have hfc : ContDiff ℝ ∞ f := by
    have h1 : ContDiff ℝ ∞ (graphMap fun _ : 𝔼 => c') :=
      contDiff_iff_contDiffAt.2 fun y => contDiffAt_graphMap_infty contDiffAt_const
    exact (h1.add contDiff_const).const_smul (Real.cosh c)⁻¹
  set V : Set (ℝ × S) := univ ×ˢ (e.source ∩ e ⁻¹' k.source) with hV
  have hVo : IsOpen V := isOpen_univ.prod (e.isOpen_inter_preimage k.open_source)
  have hxV : x ∈ V := ⟨trivial, hxe.2, hzσ⟩
  have hsrc : ∀ q ∈ e.source, q ∉ A.sing := fun q hq hqs => by
    have h : q ∈ support A.atlas := mem_support.2 ⟨e, he, hq⟩
    rw [A.support_eq] at h
    exact h hqs
  refine ⟨V, hVo.mem_nhds hxV, ?_, k.symm ⁻¹' e.target, e.open_target.preimage hkc, f,
    hfc.contDiffOn, ?_, ?_, ?_⟩
  · rw [fuchsKChart_source]
    exact prod_mono subset_rfl inter_subset_left
  · -- the inverse `q ↦ Real.cosh c • q.2.2`
    have hinv : Function.LeftInverse (fun q : KAmb 2 => Real.cosh c • q.2.2) f := by
      intro u
      simp only [hf, normalEvolPt_snd_snd, smul_smul, mul_inv_cancel₀ (Real.cosh_pos c).ne', one_smul]
      rfl
    exact (Function.LeftInverse.isEmbedding hinv
      (continuous_const.smul (continuous_snd.comp continuous_snd)) hfc.continuous).comp
      Topology.IsEmbedding.subtypeVal
  · ext q
    constructor
    · rintro ⟨u, hu, rfl⟩
      have hu' : (k.symm u : HypSn) ∈ e.target := hu
      refine ⟨(c, e.symm (k.symm u)), ⟨⟨rfl, ?_⟩, trivial, e.map_target hu', ?_⟩, ?_⟩
      · rintro ⟨-, hs⟩
        exact hsrc _ (e.map_target hu') hs
      · show e (e.symm (k.symm u)) ∈ k.source
        rw [e.right_inv hu']
        exact k.map_target (mem_univ u)
      · show ((normalEvol (c, e (e.symm (k.symm u))) : kModel (-1) 2) : KAmb 2) = _
        rw [e.right_inv hu']
        show normalEvolPt c _ = _
        rw [hks]
    · rintro ⟨y, ⟨⟨hyc, -⟩, -, hy, hyk⟩, rfl⟩
      have hyc' : y.1 = c := hyc
      refine ⟨k (e y.2), ?_, ?_⟩
      · show (k.symm (k (e y.2)) : HypSn) ∈ e.target
        rw [k.left_inv hyk]
        exact e.map_source hy
      · show normalEvolPt c (adsCoverMap (AdSCover.mk c' (k (e y.2)))) =
          ((normalEvol (y.1, e y.2) : kModel (-1) 2) : KAmb 2)
        rw [← hks, k.left_inv hyk, hyc']
        rfl
  · intro u _ v hv
    rw [(hfd u).fderiv, smul_apply, kMetric_neg_one_smul]
    exact mul_pos (pow_pos (inv_pos.2 (Real.cosh_pos c)) 2) (kMetric_adsSliceDeriv_pos c' u hv)

/-- **The levels are smooth Cauchy surfaces**, if `S` is complete. -/
theorem isSmoothCauchySurfaceFor_level {S : Type*} [MetricSpace S] [Causal.GeodesicSpace S] [CompleteSpace S]
    (A : HypConeStructure S) (hM : A.IsConeMetric) {C : Causal.Causality (ℝ × S)}
    (hC : C.toPrecausality = A.fuchsK.precausality) (c : ℝ) :
    IsSmoothCauchySurfaceFor A.fuchsK C {p : ℝ × S | p.1 = c} :=
  ⟨A.isCauchySurfaceFor_level hM hC c, isSpacelikeSmooth_level A.toUnorientedHypConeStructure c⟩

end Level

section Instances

open HypPlaneCone GX.SurgeryKey GX.ParticleChart GX.SliceFlat

variable (θ : ℝ) [Fact (0 < θ)]

/-- **Instance, a smooth slice, not compact, `p` on the particle**: `ℝ × HypPlaneCone θ`, any `θ > 0`,
`S₀ = {t = 0}`, `p = (0, apex)`: all the hypotheses of `exists_smooth_slab`,
`itemize_spacelike_slice_through_smooth` and, with a chart `g` into some `𝒫_{θ'}`, any `t₀`, of
`exists_smooth_flat_cylinders_of_isSmoothCauchySurfaceFor`; and both bullets. -/
theorem smooth_slices_instance (t₀ : ℝ) :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    let S₀ : Set (ℝ × HypPlaneCone θ) := {x | x.1 = 0}
    let p : ℝ × HypPlaneCone θ := (0, HypPlaneCone.apex)
    (T2Space (ℝ × HypPlaneCone θ) ∧ SecondCountableTopology (ℝ × HypPlaneCone θ) ∧ A.IsParticleStructure ∧
      IsSmoothCauchySurfaceFor A C S₀ ∧ Countable (ConnectedComponents S₀) ∧ ¬ IsCompact S₀ ∧ p ∈ S₀ ∧
      p ∈ A.sing ∧ ∃ (θ' : ℝ) (_ : Fact (0 < θ')) (g : OpenPartialHomeomorph (ℝ × HypPlaneCone θ)
        (ParticleSpace θ')), A.IsIso (particleStructure θ') g ∧ p ∈ g.source ∧ g p = (t₀, SphHemiCone.apex)) ∧
    (𝓝 p).HasBasis (IsSmoothCylindrical A C S₀ p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set (ℝ × HypPlaneCone θ), U ⊆ N ∧ IsSlabFor A C S₀ p U M' Sm Sp ∧
        IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  intro A C S₀ p
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := exists_flat_cylinders_instance (θ := θ) t₀
  haveI := h1
  haveI := h4
  have hM := isConeMetric_self θ
  exact ⟨⟨h1, secondCountableTopology_of_isCauchySurfaceFor h2 h3, h2, isSmoothCauchySurfaceFor_level _ hM
    ((selfConeStructure θ).toPrecausality_staticCausality hM) 0, h4, h5, h6, ⟨trivial, rfl⟩, h7⟩,
    itemize_spacelike_slice_through_smooth h2 h3 ⟨Homeomorph.refl _⟩ h6⟩

/-- **Instance, a rough slice**: `ℝ × HypPlaneCone θ` and the surface `S₀` of
`GX.CauchyTrap.exists_rough_instance`, the graph of `min(d(·, b), 1)/2`, `b` off the apex: a Cauchy surface, not a
space-like surface of record, not compact, through a point `p` of the particle. In every open `O ⊇ S₀` a smooth
Cauchy surface through `p`, not equal to `S₀`; and both bullets at `p`, with smooth slices homeomorphic to `S₀`. -/
theorem rough_slice_instance :
    let A := (selfConeStructure θ).fuchsK
    let C := Causal.staticCausality (HypPlaneCone θ)
    ∃ (S₀ : Set (ℝ × HypPlaneCone θ)) (p : ℝ × HypPlaneCone θ),
      (IsTopCauchySurfaceFor A C S₀ ∧ ¬ A.IsSpacelikeSurface S₀ ∧ ¬ IsCompact S₀ ∧ p ∈ S₀ ∧ p ∈ A.sing) ∧
      (∀ O, IsOpen O → S₀ ⊆ O → ∃ H : (ℝ × HypPlaneCone θ) ≃ₜ (ℝ × HypPlaneCone θ),
        IsSmoothCauchySurfaceFor A C (H '' S₀) ∧ H '' S₀ ⊆ O ∧ p ∈ H '' S₀ ∧ H '' S₀ ≠ S₀) ∧
      (𝓝 p).HasBasis (IsSmoothCylindrical A C S₀ p) id ∧
      ∀ N ∈ 𝓝 p, ∃ U M' Sm Sp : Set (ℝ × HypPlaneCone θ), U ⊆ N ∧ IsSlabFor A C S₀ p U M' Sm Sp ∧
        IsSmoothCauchySurfaceFor A C Sm ∧ IsSmoothCauchySurfaceFor A C Sp ∧
        IsStrongDeformationRetract (closure M') ∧ IsWeakDeformationRetract M' := by
  intro A C
  obtain ⟨S₀, h1, h2, hA, hC, hach, hS, hr, hc, ⟨p, hp, hps⟩, -⟩ := exists_rough_instance θ
  have ht : IsTopCauchySurfaceFor A C S₀ := (isTopCauchySurfaceFor_iff hA hC).2 ⟨hach, hS⟩
  refine ⟨S₀, p, ⟨ht, hr, hc, hp, hps⟩, fun O hO hSO => ?_,
    itemize_spacelike_slice_through_of_isTopCauchySurfaceFor hA ht ⟨Homeomorph.refl _⟩ hp⟩
  obtain ⟨H, k1, k2, k3, -⟩ := exists_isSmoothCauchySurfaceFor_through hA ht hp hO hSO
  exact ⟨H, k1, k2, k3, fun h => hr (h ▸ k1.1.2.1)⟩

end Instances

end GX.SmoothSlices
