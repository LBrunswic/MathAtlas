import GX.BBS.HSHypDegreeHyperbolic

/-!
# A circle of photons beside a hyperbolic region whose completion is not a disc is hyperbolic of degree `0`, light-like points included

Research target `T-bbs-hypdegree0-lightlike` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N66 § 1): `bbsprop:hypdegree0` (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944) for **every** circle of photons.
0 `sorry`, standard axioms only.

* **`bbsprop:hypdegree0`** — `colI_v1.tex:1938` — `GX.HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle`, in the readings of record DEC-321 (a)–(c) and DEC-322: the `ℝP¹`-structure from the hyperbolic side is given by its developing pairs; one exists, and the statement is for every one;
  « positive » is taken in either convention, so the statement does not depend on OQ-179.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$.
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)
>
> Let $C$ be a circle of photons. It admits two natural $\R\PP^1$-structures, which may not coincide if
> $C$ contains light-like singularities. (l.1895–1896)
>
> and if $g$ is hyperbolic, $x_1$ is the unique $g$-fixed point in $] x_0, \delta x_0 [$.
> Then the action of $g$ on $]x_0, x_1[$ is free and properly discontinuous, the quotient space
> is a \textit{parabolic} or \textit{hyperbolic circle of degree $0$.} (l.708–710)

## Main declarations

`A` is the HS-structure on `Σ = M`; `b` a sign, `true` future, `false` past; `H ∈ A.hypRegions b`; `H̄ = GX.HyphypNonPositive.hypCompletion A H`; `ℝP̃¹ = ℝ`, `δ y = y + 1`, `G̃ = GTilde`. The `ℝP¹`-structure from the hyperbolic side is given by its developing
pairs `(E, D)`, `GX.HypExpDisc.IsHypSidePair A Z H b E D` (DEC-321 (a)). « No photon of degree `≥ 4` » is `∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x`.

* **The proposition** `hyperbolicOfDegreeZero_of_photonCircle`: `A` a closed connected causal singular HS-surface, positive in either convention, `Z ⊆ A.photonPart` homeomorphic to `Circle`, `H ∈ A.hypRegions b`, `Z ⊆ closure H`, `H̄` not homeomorphic to the plane. Then `Z` has a
  hyperbolic-side pair, and for each one there is exactly one `f ∈ G̃` with `D (s + 1) = f (D s)`; `f` has a fixed point and is hyperbolic, and `D` has for image `]x₀, x₁[`, where `x₀ < x₁ < x₀ + 1` are fixed points of `f` with none between them.
* `hyperbolicOfDegreeZero_of_anglesLe`: the same conclusion for a singular HS-surface no photon of which has degree `≥ 4`, `Z ⊆ A.photonPart` homeomorphic to `Circle`, `H ∈ A.hypRegions b` with `Z ∩ closure H` non-empty, `closure H` compact, the cone angles of the singular points of
  `H` `≤ 2π` and `H̄` not homeomorphic to the plane. Not asked: compact, connected, no closed causal curve, a sign of the light-like and space-like points.
* **Existence of a pair** `exists_isHypSidePair`: for a singular HS-surface no photon of which has degree `≥ 4`, `Z ∈ nonisolatedComponents A.photonPart` homeomorphic to `Circle`, `H ∈ A.hypRegions b` with `Z ∩ closure H` non-empty, there is a pair along every periodic covering `E` of `Z`.
  No hypothesis on the de Sitter region on the other side, no compactness: compare `GX.LightlikeSides.TwoSides.exists_isHypSidePair`. `exists_pair_of_labels` is the gluing step, `exists_labels` the local one, for `b = true`.
* **« The hyperbolic region adjacent to `C` »** `exists_adjacent_region`: for a singular HS-surface no photon of which has degree `≥ 4` and `Z ⊆ A.photonPart` homeomorphic to `Circle`, one hyperbolic region, over both signs, has `Z` in its closure, and it is the only one whose closure meets `Z`.
* **« A circle of photons »** `photonCircle_eq_component`: under the same hypotheses `Z` is a connected component of `A.photonPart`, and of its part without isolated points. `eq_component_of_circle` is the topological statement.
* **The choice of the pair** `holonomy_conj`: for a singular HS-surface, two hyperbolic-side pairs of the same `Z`, `H`, `b` have holonomies `f` and `f'` with `f' = Γ f Γ⁻¹` or `f' = Γ f⁻¹ Γ⁻¹`, `Γ ∈ G̃`.
* `range_eq_Ioo`: the image of `D` for a hyperbolic-side pair, `D (s + 1) = f (D s)`, `f` hyperbolic with a fixed point.
* **Instances.** `instance_btz`, both signs: the suspension of a BTZ-like circle, all the hypotheses of the proposition, positive in both conventions. `instance_lightlike`: the completed double `S̄₂`, all the hypotheses of the proposition, with a singular point on `Z`.
  `instance_deSitter_declared`, both signs: `HS²` with a point of `dS²` declared singular, all the hypotheses of `exists_isHypSidePair`, while `GX.LightlikeSides.TwoSides` holds for no `T`, `H`, `Z`, `b`. `instance_torus`, both signs, every `ζ > 0`: the regular HS-torus, all the hypotheses of
  `hyperbolicOfDegreeZero_of_anglesLe`, while `GX.LightlikeSides.TwoSides A T H Z b` holds for no `T`.

## The proof

A pair is local at `Z`. Near a photon of `Z` a chart, or at a light-like point of degree `2` the map `[cos t p + sin t w] ↦` its point of the suspension, takes a piece of the closed disc to `H ∪ Z` (`GX.LightlikeSides.exists_label_regular`, `exists_label_apex`). These need that the point is a photon of
degree `2` or regular, which `GX.PhotonSides.component_sides` and `GX.LeafEndsNoTachyon.photon_types` give, and nothing of the de Sitter region. The readings are glued along `E` (`GX.LightlikeSides.exists_development`). That the holonomy is hyperbolic with a fixed point is
`GX.HypDegreeHyperbolic.isHyperbolic_of_pair`. This is not the printed proof (l.1946–2016): no shortest loop, no closed geodesic. No error of the printed proof is claimed.

## Hypothesis checklist

`hyperbolicOfDegreeZero_of_photonCircle`, word by word.

| BBS | here |
|---|---|
| « closed (compact without boundary) connected » (l.1862) | ✓ `GX.HyphypNonPositive.IsClosedCausalHSSurface`; connected is not used, compact is used for `closure H` only |
| « causal » (l.1862; l.1116: « no singularity of degree $\geq 4$ and no CCC ») | ✓ the same predicate. Its first clause excludes the photons of degree `≥ 4`; the second is not used |
| « positive » (l.1862; l.1509–1511) | ✓ `A.IsPositive ∨ A.IsPositiveGlue`, either convention, whatever the answer to OQ-179. Used only through « cone angle `≤ 2π` » at the singular points of `H` |
| « a circle of photons in $\Sigma$ » (l.1940; l.1866–1873) | ✓ `Z ⊆ A.photonPart`, `IsCircle Z`: any subset homeomorphic to `Circle`; that it is a whole component is proved. Singular points allowed, any number (l.1895–1896) |
| « the hyperbolic region adjacent to $C$ » (l.1940) | ✓ `H ∈ A.hypRegions b`, `Z ⊆ closure H`, either sign `b`; it exists and is unique, `exists_adjacent_region` |
| « $\bar{H}$ […] comprising $H$ and all cuspidal singularities contained in the closure of $H$ » (l.1941–1942) | ✓ `hypCompletion A H` (DEC-314 (b)); open by `GX.PhotonSides.isOpen_hypCompletion` |
| « not homeomorphic to the disk » (l.1942) | ✓ `¬ Nonempty (H̄ ≃ₜ EuclideanSpace ℝ (Fin 2))`; `H` in place of `H̄` is not enough, `GX.HypDegreeHyperbolic.completion_needed` |
| « as a $\R\PP^1$-circle defined by the hyperbolic side » (l.1943; l.1898–1905) | ✓ every pair `IsHypSidePair A Z H b E D`, and one exists (DEC-321 (a)) |
| « hyperbolic of degree 0 » (l.1943; l.705–710) | ✓ `f` has a fixed point, `GTilde.IsHyperbolic f`, `range D = ]x₀, x₁[` |

No hypothesis is added to the printed ones.

## SCOPE (disclosed)

* **(a) The structure from the hyperbolic side** is given by its developing pairs, not as an atlas on `Z`. That these pairs are the structure of l.1898–1905 is the reading of record (DEC-321 (a)), not a theorem. For a given `E`, `D` is unique up to `G̃` (`GX.ConeRecutCircle.exists_eq_comp`).
* **(b) « The quotient space »** (l.709). The image of `D`, the injectivity of `D` (`GX.ConeRecutCircle.strictMono_or_strictAnti`) and `D (s + 1) = f (D s)` are what is proved; the homeomorphism of `Z` with `]x₀, x₁[/⟨f⟩` is not written as a map. That `x₁` is the only fixed point of `f` in `]x₀, x₀ + 1[`
  is `GX.GTilde.IsHyperbolic.fixed_structure`.
* **(c) Orientation.** No orientation of `Z` is chosen: `f` is the holonomy of `γ₀` (l.733–737) if `D` is increasing, of `γ₀⁻¹` if `D` is decreasing. The statement is for both.
* **(d) A point declared singular.** A regular photon in `A.sing` is allowed on `Z`; so is a singular point of `H` of cone angle `2π`.
* **(e) The degrees.** That « no photon of degree `≥ 4` » is needed in `exists_isHypSidePair` is not claimed.
* **(f) The instances.** The surface of `instance_lightlike` is `IsPositive` and not `IsPositiveGlue`: no instance is given with a light-like point of non-trivial holonomy on `Z`, `IsPositiveGlue` and `H̄` not a disc. (Argued, not formalized: such surfaces exist. Take `g ∈ G̃` hyperbolic with a fixed point, `H = ℍ²₊/⟨g⟩`, `z ∈ ]x₀, x₁[`, and `h` parabolic, close to `1`, with `h (g z) = g z`. Then `h g` is hyperbolic with a fixed
  point and sends `z` to `g z`. Close one end of `H` with the de Sitter region of a BTZ-like suspension of holonomy `h g`, glued along `[z, g z]`, the other end with one of holonomy `g`. The surface is a sphere without closed causal curve, `H̄ = H` is an annulus, and the class of `z` is light-like of
  degree `2` with holonomy conjugate to `h`: positive in one convention for `h`, in the other for `h⁻¹`.) No instance has a cone point of angle `< 2π` in an `H` such that `H̄` is not a disc. None has all the
  hypotheses of the proposition beside a de Sitter region with a singular point that is not BTZ-like.
* **(g) « An oriented surface »** (l.949) is not a clause of `IsSingularHSSurface`; as in `GX.BBS.HSHyphypNonPositive` it is argued and not formalized, for the instances too.
* **(h)** Nothing is said of the structure from the de Sitter side (l.1907–1926), nor of the converse.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSHypDegreeHyperbolic` (and through it `HSLightlikeSides`, `HSHypDegreeZero`, `HSConeRecutCircle`, `HSHypExpDisc`, `HSPhotonSides`, `HSPhotonGlobal`, `HSLeafExtended`); `exists_pair_of_labels` is the first half
of the proof of `GX.LightlikeSides.exists_pair_of_local`, without the de Sitter side, and `exists_labels` is a shorter `GX.LightlikeSides.TwoSides.localSides`; the first lines of `exists_reparam` follow `GX.HasLiftedHolonomy.conj`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.HypExpDisc (IsSideMap IsHypSidePair bdPt)
open GX.ConeRecutCircle (lor)
open GX.LightlikeSides (IsLabel)
open GX.AnnulusFullTurn (signed)
open GX.SingularHSStructure (isoBasePt isoBasePt_mem)

namespace GX.HypDegreeLightlike

/-! ## 1. A circle in a set of photons is a component -/

section Circle

variable {X : Type*} [TopologicalSpace X] {P Z : Set X}

/-- No point of a circle contained in `P` is isolated in `P`. -/
theorem nonisolated_of_circle (hZP : Z ⊆ P) (hZ : IsCircle Z) {z : X} (hz : z ∈ Z) : ¬ IsIsolatedPt P z := by
  rintro ⟨U, hU, hUP⟩
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZ
  obtain ⟨a, ha⟩ := hE.surjective ⟨z, hz⟩
  have hc : Continuous fun s => (E s : X) := continuous_subtype_val.comp hE.isCoveringMap.continuous
  have h1 : (fun s => (E s : X)) ⁻¹' U ∈ 𝓝 a := hc.continuousAt.preimage_mem_nhds (by rw [ha]; exact hU)
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 h1
  have hm : a + min (ε / 2) (1 / 2) ∈ Metric.ball a ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith)
  have h2 : (E (a + min (ε / 2) (1 / 2)) : X) ∈ U ∩ P := ⟨hb hm, hZP (E _).2⟩
  rw [hUP] at h2
  obtain ⟨n, hn⟩ := hE.fiber a _ (ha.trans (Subtype.ext (mem_singleton_iff.1 h2).symm))
  have h3 : (n : ℝ) = min (ε / 2) (1 / 2) := by linarith
  have h4 : (0 : ℝ) < n := by rw [h3]; positivity
  have h5 : (n : ℝ) < 1 := by rw [h3]; exact (min_le_right _ _).trans_lt (by norm_num)
  have h6 : (0 : ℤ) < n := by exact_mod_cast h4
  have h7 : n < (1 : ℤ) := by exact_mod_cast h5
  omega

/-- **A circle contained in `P` is a neighbourhood in `P` of each of its points at which `P` is locally a line**: a continuous injective map between intervals is open. -/
theorem exists_open_of_circle (hZP : Z ⊆ P) (hZ : IsCircle Z) {z : X} (hz : z ∈ Z) (h : HasRealLineChart P z) :
    ∃ V, IsOpen V ∧ z ∈ V ∧ V ∩ P ⊆ Z := by
  obtain ⟨U, hU, hzU, f, hf, hr⟩ := h
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZ
  obtain ⟨a, ha⟩ := hE.surjective ⟨z, hz⟩
  have ha' : (E a : X) = z := congrArg Subtype.val ha
  have hc : Continuous fun s => (E s : X) := continuous_subtype_val.comp hE.isCoveringMap.continuous
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (show U ∈ 𝓝 (E a : X) by rw [ha']; exact hU.mem_nhds hzU))
  set r := min (ε / 2) (1 / 4) with hr'
  have hr0 : 0 < r := by positivity
  have hrε : r < ε := (min_le_left _ _).trans_lt (by linarith)
  have hr4 : r ≤ 1 / 4 := min_le_right _ _
  have hU' : ∀ s ∈ Icc (a - r) (a + r), (E s : X) ∈ range f := fun s hs => by
    rw [hr]
    refine ⟨hb ?_, hZP (E s).2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  choose! g hg using hU'
  have hgc : ContinuousOn g (Icc (a - r) (a + r)) := by
    rw [hf.isInducing.continuousOn_iff]
    exact hc.continuousOn.congr hg
  have hgi : InjOn g (Icc (a - r) (a + r)) := fun s hs t ht hst => by
    obtain ⟨n, hn⟩ := hE.fiber s t (Subtype.ext (by rw [← hg s hs, ← hg t ht, hst]))
    have h1 : (n : ℝ) < 1 := by linarith [hs.1, ht.2]
    have h2 : (-1 : ℝ) < n := by linarith [hs.2, ht.1]
    have h3 : n < (1 : ℤ) := by exact_mod_cast h1
    have h4 : (-1 : ℤ) < n := by exact_mod_cast h2
    obtain rfl : n = 0 := by omega
    rw [hn, Int.cast_zero, add_zero]
  have hle : a - r ≤ a + r := by linarith
  have haI : a ∈ Icc (a - r) (a + r) := ⟨by linarith, by linarith⟩
  have hlI : a - r ∈ Icc (a - r) (a + r) := ⟨le_rfl, hle⟩
  have hrI : a + r ∈ Icc (a - r) (a + r) := ⟨hle, le_rfl⟩
  have hn : g '' Icc (a - r) (a + r) ∈ 𝓝 (g a) := by
    rcases hgc.strictMonoOn_of_injOn_Icc' hle hgi with hm | hm
    · exact mem_of_superset (Ioo_mem_nhds (hm hlI haI (by linarith)) (hm haI hrI (by linarith)))
        (Ioo_subset_Icc_self.trans (intermediate_value_Icc hle hgc))
    · exact mem_of_superset (Ioo_mem_nhds (hm haI hrI (by linarith)) (hm hlI haI (by linarith)))
        (Ioo_subset_Icc_self.trans (intermediate_value_Icc' hle hgc))
  obtain ⟨W, hW, hWs⟩ := (hf.isInducing.nhds_eq_comap (g a) ▸ hn :
    g '' Icc (a - r) (a + r) ∈ comap f (𝓝 (f (g a))))
  rw [hg a haI, ha'] at hW
  obtain ⟨V, hVW, hV, hzV⟩ := mem_nhds_iff.1 (inter_mem hW (hU.mem_nhds hzU))
  refine ⟨V, hV, hzV, fun x hx => ?_⟩
  obtain ⟨t, rfl⟩ : x ∈ range f := by rw [hr]; exact ⟨(hVW hx.1).2, hx.2⟩
  obtain ⟨s, hs, hst⟩ := hWs (show t ∈ f ⁻¹' W from (hVW hx.1).1)
  rw [← hst, hg s hs]
  exact (E s).2

/-- **A circle contained in `P` is a component of `P`**, and of `P` without its isolated points, if every point of `P` is isolated in `P` or has a line chart in `P`. -/
theorem eq_component_of_circle [T2Space X] (H : ∀ x ∈ P, IsIsolatedPt P x ∨ HasRealLineChart P x) (hZP : Z ⊆ P) (hZ : IsCircle Z) {z : X} (hz : z ∈ Z) :
    Z = connectedComponentIn P z ∧ Z ∈ nonisolatedComponents P := by
  obtain ⟨φ⟩ := id hZ
  haveI : CompactSpace Z := φ.symm.compactSpace
  have hcl : IsClosed Z := (isCompact_iff_compactSpace.2 inferInstance).isClosed
  haveI : ConnectedSpace Z := φ.symm.surjective.connectedSpace φ.symm.continuous
  have hpre : IsPreconnected Z := (isConnected_iff_connectedSpace.2 inferInstance).isPreconnected
  have hni : ∀ x ∈ Z, ¬ IsIsolatedPt P x := fun x hx => nonisolated_of_circle hZP hZ hx
  have h1 : Z = connectedComponentIn P z := by
    refine (hpre.subset_connectedComponentIn hz hZP).antisymm fun y hy => ?_
    by_contra hyZ
    choose! V hVo hxV hVZ using fun x (hx : x ∈ Z) => exists_open_of_circle hZP hZ hx ((H x (hZP hx)).resolve_left (hni x hx))
    obtain ⟨w, hwK, hwV, hwZ⟩ := isPreconnected_connectedComponentIn (F := P) (x := z) (⋃ x ∈ Z, V x) Zᶜ
      (isOpen_biUnion hVo) hcl.isOpen_compl (fun w _ => (em (w ∈ Z)).imp (fun h => mem_biUnion h (hxV w h)) id)
      ⟨z, mem_connectedComponentIn (hZP hz), mem_biUnion hz (hxV z hz)⟩ ⟨y, hy, hyZ⟩
    obtain ⟨x, hx, hwx⟩ := mem_iUnion₂.1 hwV
    exact hwZ (hVZ x hx ⟨hwx, connectedComponentIn_subset _ _ hwK⟩)
  have hsub : Z ⊆ P \ isolatedPts P := fun x hx => ⟨hZP hx, fun h => hni x hx h.2⟩
  exact ⟨h1, z, hsub hz, (hpre.subset_connectedComponentIn hz hsub).antisymm
    ((connectedComponentIn_mono z sdiff_subset).trans h1.symm.subset)⟩

end Circle

/-! ## 2. The hyperbolic-side pair -/

section Pair

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H T Z : Set M} {b : Bool}

/-- The singular set is discrete: near `x` there is no other singular point. -/
theorem exists_nhds_inter_sing (hA : IsSingularHSSurface M A) (x : M) : ∃ W ∈ 𝓝 x, W ∩ A.sing ⊆ {x} := by
  haveI := hA.2.1
  by_cases hx : x ∈ A.sing
  · obtain ⟨W, hW, h⟩ := (mem_nhds_subtype _ _ _).1 ((isOpen_discrete ({⟨x, hx⟩} : Set A.sing)).mem_nhds rfl)
    exact ⟨W, hW, fun y hy => congrArg Subtype.val (h (show (⟨y, hy.2⟩ : A.sing) ∈ _ from hy.1))⟩
  · exact ⟨_, A.isOpen_compl_sing.mem_nhds hx, fun y hy => absurd hy.2 hy.1⟩

/-- **From labels at the points of `Z` to a hyperbolic-side pair**, for `∂ℍ²₊`: `A` a singular HS-surface, `Z` a circle, at every `z ∈ Z` a label `lab z` of the photons near `z` from the side of `H` (`GX.LightlikeSides.IsLabel`), singular points of `Z` allowed. Along every periodic covering `E` of `Z` there is `D`
with `(E, D)` a hyperbolic-side pair, and `D` reads the label at `E a` near every `a`, up to `Γ ∈ G̃`. -/
theorem exists_pair_of_labels (hA : IsSingularHSSurface M A) (hZ : IsCircle Z) {lab : Z → Z → HS 2} {N : Z → Set (HS 2)} {k : Z → HS 2 → M}
    (hlab : ∀ z, IsLabel A H z (lab z) (N z) (k z)) {E : ℝ → Z} (hE : IsPeriodicCover E) :
    ∃ D, IsHypSidePair A Z H true (fun s => (E s : M)) D ∧ ∀ a, ∃ Γ : GTilde, ∀ᶠ s in 𝓝 a, bdPt true (Γ⁻¹ (D s)) = lab (E a) (E s) := by
  haveI := hA.1.t2Space
  have hreg : ∀ z : Z, ∀ᶠ z' : Z in 𝓝 z, z' = z ∨ (z' : M) ∉ A.sing := fun z => by
    obtain ⟨W, hW, h⟩ := exists_nhds_inter_sing hA (z : M)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds hW] with z' h1
    exact (em ((z' : M) ∈ A.sing)).imp (fun h2 => Subtype.ext (h ⟨h1, h2⟩)) id
  have hch : ∀ z, ∀ᶠ z' in 𝓝 z, ∃ G : Causal.Flat.lorentz 2, ∀ᶠ z'' in 𝓝 z', lab z z'' = G • lab z' z'' := fun z => by
    filter_upwards [hreg z, (hlab z).eventually] with z' h2 h3
    rcases h2 with rfl | h2
    · exact ⟨1, Eventually.of_forall fun _ => (one_smul _ _).symm⟩
    · obtain ⟨e, he, hze⟩ := A.exists_chart h2
      obtain ⟨G, hG⟩ := h3.exists_chart_eq he hze
      obtain ⟨G', hG'⟩ := (hlab z').exists_chart_eq he hze
      exact ⟨G⁻¹ * G', by filter_upwards [hG, hG'] with z'' h4 h5; rw [mul_smul, ← h5, h4, inv_smul_smul]⟩
  obtain ⟨D, hDc, hD⟩ := LightlikeSides.exists_development hZ hch (fun z => (hlab z).near.mono fun z' h => ⟨h.1, h.2.1⟩)
    (fun z => ⟨_, (hlab z).near, fun z₁ h₁ z₂ h₂ he => Subtype.ext (by rw [← (mem_setOf.1 h₁).2.2, ← (mem_setOf.1 h₂).2.2, he])⟩) hE
  have hEc : Continuous E := hE.isCoveringMap.continuous
  have hnorm : ∀ a, ∃ Γ : GTilde, ∀ᶠ s in 𝓝 a, bdPt true (Γ⁻¹ (D s)) = lab (E a) (E s) := fun a => by
    obtain ⟨G, hG⟩ := hD a
    obtain ⟨Γ, rfl⟩ := ConeRecutCircle.lor_surjective G
    exact ⟨Γ, hG.mono fun s hs => by rw [ConeRecutCircle.bdPt_apply, hs, ConeRecutCircle.lor_inv, inv_smul_smul]⟩
  refine ⟨D, ⟨continuous_subtype_val.comp hEc, ?_, fun s t => ⟨fun h => ?_, ?_⟩, hDc, fun a => ?_⟩, hnorm⟩
  · rw [show (fun s => (E s : M)) = Subtype.val ∘ E from rfl, hE.surjective.range_comp, Subtype.range_coe]
  · obtain ⟨n, hn⟩ := hE.fiber s t (Subtype.ext h)
    exact ⟨-n, by push_cast; linarith⟩
  · rintro ⟨n, hn⟩
    show (E s : M) = E t
    rw [show s = t + n by linarith, hE.add_int]
  · obtain ⟨Γ, hΓ⟩ := hnorm a
    have hk := hlab (E a)
    have h4 : IsSideMap A H true (fun s => (E s : M)) (fun s => Γ⁻¹ (D s)) a (N (E a)) (k (E a)) := by
      refine ⟨hk.isOpen, ?_, hk.cont, hk.inj, hk.hs, hk.maps, ?_⟩
      · show bdPt true (Γ⁻¹ (D a)) ∈ _
        rw [hΓ.self_of_nhds]; exact hk.mem
      · filter_upwards [hΓ, hEc.continuousAt.eventually hk.near] with s h5 h6
        show k (E a) (bdPt true (Γ⁻¹ (D s))) = _
        rw [h5]; exact h6.2.2
    exact ⟨_, _, ConeRecutCircle.isSideMap_smul h4 Γ (Eventually.of_forall fun s => (GTilde.apply_inv_apply Γ (D s)).symm)⟩

/-- **A label at every point of `Z`**, `b = true`: a singular HS-surface no photon of which has degree `≥ 4`, `Z` a component of the non-isolated photons, `H` a hyperbolic region of `ℍ²₊(Σ)` whose closure meets `Z`. Nothing is asked of the de Sitter region on the other side. -/
theorem exists_labels (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hH : H ∈ A.hypRegions true) (hm : (Z ∩ closure H).Nonempty) (z : Z) :
    ∃ ℓ N k, IsLabel A H z ℓ N k := by
  obtain ⟨b, T, H', hS⟩ := PhotonSides.component_sides hA hhd hZ
  obtain ⟨rfl, rfl⟩ := hS.hyp_unique true H hH hm
  obtain ⟨W, hWo, hZW, -, hWH⟩ := hS.collar
  have hWH' : W ∩ A.hypPart true ⊆ H := (inter_subset_inter_right W (PhotonSides.hypPart_subset_hypAll _)).trans hWH
  have hzP := HyphypRegular.subset_photonPart_of_mem hZ z.2
  rcases LeafEndsNoTachyon.photon_types hS.mem_ds (hS.closure_ds z.2) (hS.sign z.2) with h1 | ⟨L, _, C, hC, hp, h1 | ⟨k, -, -, hk, hk2, -⟩⟩
  · obtain ⟨ℓ, N, k, h, -⟩ := LightlikeSides.exists_label_regular ((A.mem_regPiece_iff.1 h1).1) hS.sign hWo (hZW z.2) hWH'
    exact ⟨ℓ, N, k, h⟩
  · refine absurd (hC.photon_isolated_of_cuspExtreme ⟨true, Or.inr rfl⟩ h1) fun hi => ?_
    obtain ⟨x, -, rfl⟩ := hZ
    exact (connectedComponentIn_subset _ _ z.2).2 ⟨IsIsolatedPt.mem hi, hi⟩
  · obtain ⟨ℓ, N, k, h, -⟩ := LightlikeSides.exists_label_apex hS.sign hC hp (by rw [hk, hk2 (hhd z hC.mem_sing hzP)])
      (exists_nhds_inter_sing hA _) (hWo.mem_nhds (hZW z.2)) hWH'
    exact ⟨ℓ, N, k, h⟩

/-- **A hyperbolic-side pair exists, light-like points included**: a singular HS-surface no photon of which has degree `≥ 4`, `Z` a component of the non-isolated photons, homeomorphic to `Circle`, `H` a hyperbolic region of sign `b` whose closure meets `Z`. Along every periodic covering `E` of `Z`
there is `D` with `(E, D)` a hyperbolic-side pair. No hypothesis on the de Sitter region on the other side, no compactness. -/
theorem exists_isHypSidePair (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZ : Z ∈ nonisolatedComponents A.photonPart) (hZc : IsCircle Z) (hH : H ∈ A.hypRegions b) (hm : (Z ∩ closure H).Nonempty)
    {E : ℝ → Z} (hE : IsPeriodicCover E) : ∃ D, IsHypSidePair A Z H b (fun s => (E s : M)) D := by
  haveI := hA.1.t2Space
  suffices h : ∃ D, IsHypSidePair (signed A b) Z H true (fun s => (E s : M)) D from h.imp fun D h => LightlikeSides.isHypSidePair_of_signed h
  have key : ∀ {B : SingularHSStructure M}, IsSingularHSSurface M B → (∀ x ∈ B.sing, x ∈ B.photonPart → ¬ B.HasHighDegreeAt x) →
      Z ∈ nonisolatedComponents B.photonPart → H ∈ B.hypRegions true → ∃ D, IsHypSidePair B Z H true (fun s => (E s : M)) D := fun h1 h2 h3 h4 => by
    choose lab N k hlab using exists_labels h1 h2 h3 h4 hm
    exact (exists_pair_of_labels h1 hZc hlab hE).imp fun D h => h.1
  cases b
  · exact key (B := A.neg) hA.neg (RegionAnnulus.hhd_neg hhd) (by rw [RegionAnnulus.photonPart_neg]; exact hZ) (by rw [SingularHSStructure.hypRegions_neg]; exact hH)
  · exact key (B := A) hA hhd hZ hH

end Pair

/-! ## 3. The holonomy, and the circle of degree `0` -/

section Holonomy

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E E' : ℝ → M} {D D' : ℝ → ℝ} {f f' : GTilde}

/-- **Two periodic coverings of one space** differ by a continuous `ψ` with `ψ (s + 1) = ψ s ± 1`, one sign for all `s`. -/
theorem exists_reparam {Z : Type*} [TopologicalSpace Z] {E E' : ℝ → Z} (hE : IsPeriodicCover E) (hE' : IsPeriodicCover E') :
    ∃ (ψ : ℝ → ℝ) (ε : ℤ), Continuous ψ ∧ (∀ s, E (ψ s) = E' s) ∧ (∀ s, ψ (s + 1) = ψ s + ε) ∧ (ε = 1 ∨ ε = -1) := by
  have key : ∀ {E E' : ℝ → Z}, IsPeriodicCover E → IsPeriodicCover E' →
      ∃ (ψ : ℝ → ℝ) (ε : ℤ), Continuous ψ ∧ (∀ s, E (ψ s) = E' s) ∧ ∀ s, ψ (s + 1) = ψ s + ε := fun {E E'} hE hE' => by
    obtain ⟨e₀, he₀⟩ := hE.surjective (E' 0)
    obtain ⟨ψ, ⟨-, hψ0⟩, -⟩ := hE.isCoveringMap.existsUnique_continuousMap_lifts ⟨E', hE'.isCoveringMap.continuous⟩ 0 e₀ he₀
    have hψ : ∀ s, E (ψ s) = E' s := fun s => congrFun hψ0 s
    obtain ⟨ε, hε⟩ := hE.fiber (ψ 0) (ψ (0 + 1)) (by rw [hψ, hψ, hE'.add_one])
    exact ⟨ψ, ε, ψ.continuous, hψ, congrFun (hE.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (s + 1)) (g₂ := fun s => ψ s + ε)
      (ψ.continuous.comp (continuous_add_const 1)) (ψ.continuous.add continuous_const) (funext fun s => by
        simp only [Function.comp_apply]; rw [hψ, hE.add_int, hψ, hE'.add_one]) 0 hε)⟩
  obtain ⟨ψ, ε, hψc, hψ, hψ1⟩ := key hE hE'
  obtain ⟨χ, η, hχc, hχ, hχ1⟩ := key hE' hE
  refine ⟨ψ, ε, hψc, hψ, hψ1, ?_⟩
  have hψn : ∀ s (n : ℤ), ψ (s + n) = ψ s + n * ε := fun s n => by
    induction n using Int.induction_on generalizing s with
    | zero => simp
    | succ m ih => have := hψ1 (s + m); push_cast at ih ⊢; rw [← add_assoc, this, ih]; ring
    | pred m ih =>
      have h1 := hψ1 (s + (-(m : ℝ) - 1)); have h2 := ih s; push_cast at h2 ⊢
      rw [show s + (-(m : ℝ) - 1) + 1 = s + -(m : ℝ) by ring, h2] at h1; linarith
  obtain ⟨m, hm⟩ := hE.fiber 0 (ψ (χ 0)) (by rw [hψ, hχ])
  have h1 : ∀ s, ψ (χ s) = s + m := congrFun (hE.isCoveringMap.eq_of_comp_eq (g₁ := fun s => ψ (χ s)) (g₂ := fun s => s + m)
    (hψc.comp hχc) (continuous_id.add continuous_const) (funext fun s => by
      simp only [Function.comp_apply]; rw [hψ, hχ, hE.add_int]) 0 hm)
  have h2 := h1 (0 + 1)
  rw [hχ1, hψn, h1] at h2
  have h3 : η * ε = 1 := by exact_mod_cast (by linarith : (η : ℝ) * ε = 1)
  exact Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right η h3)

/-- **The holonomy does not depend on the pair**, up to conjugacy in `G̃` and inverse: two hyperbolic-side pairs `(E, D)`, `(E', D')` of the same `Z`, `H`, `b` in a singular HS-surface. The inverse occurs when `E` and `E'` run `Z` in opposite senses. -/
theorem holonomy_conj (hA : IsSingularHSSurface M A) (hP : IsHypSidePair A Z H b E D) (hP' : IsHypSidePair A Z H b E' D')
    (hf : ∀ s, D (s + 1) = f (D s)) (hf' : ∀ s, D' (s + 1) = f' (D' s)) : ∃ Γ : GTilde, f' = Γ * f * Γ⁻¹ ∨ f' = Γ * f⁻¹ * Γ⁻¹ := by
  haveI := hA.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := LightlikeSides.isPeriodicCover_of_pair hP
  obtain ⟨E₂, hE₂, rfl⟩ := LightlikeSides.isPeriodicCover_of_pair hP'
  obtain ⟨ψ, ε, hψc, hψ, hψ1, hε⟩ := exists_reparam hE₁ hE₂
  have hP₂ : IsHypSidePair A Z H b (fun s => (E₂ s : M)) fun s => D (ψ s) := ⟨hP'.contE, hP'.range, hP'.fiber, hP.contD.comp hψc, fun a => by
    obtain ⟨N, k, hk⟩ := hP.side (ψ a)
    exact ⟨N, k, ConeRecutCircle.isSideMap_reparam hψc.continuousAt hk (Eventually.of_forall fun s => by rw [hψ]) (Eventually.of_forall fun _ => rfl)⟩⟩
  obtain ⟨Γ, hΓ⟩ := ConeRecutCircle.exists_eq_comp hA hP₂ hP'
  have hu : ∀ g : GTilde, (∀ s, D' (s + 1) = g (D' s)) → f' = g := fun g hg => (ConeRecutCircle.existsUnique_holonomy hA hP').unique hf' hg
  refine ⟨Γ, hε.imp ?_ ?_⟩ <;> rintro rfl <;> refine hu _ fun s => ?_ <;> rw [hΓ, hψ1, hΓ] <;> simp only [GTilde.coe_mul_apply, GTilde.inv_apply_apply]
  · rw [Int.cast_one, hf]
  · rw [show D (ψ s) = f (D (ψ s + ((-1 : ℤ) : ℝ))) by rw [← hf]; congr 1; push_cast; ring, GTilde.inv_apply_apply]

/-- **The image of `D`** (l.705–710), for a hyperbolic-side pair whose holonomy `f`, `D (s + 1) = f (D s)`, is hyperbolic with a fixed point: an open interval `]x₀, x₁[`, `x₀ < x₁ < x₀ + 1`, between two fixed points of `f` with none between them. -/
theorem range_eq_Ioo (hP : IsHypSidePair A Z H b E D) (hf : ∀ s, D (s + 1) = f (D s)) (hfix : ∃ y, f y = y) (hh : GTilde.IsHyperbolic f) :
    ∃ x₀ x₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ f x₀ = x₀ ∧ f x₁ = x₁ ∧ (∀ y ∈ Ioo x₀ x₁, f y ≠ y) ∧ range D = Ioo x₀ x₁ := by
  have hinj : Function.Injective D := (ConeRecutCircle.strictMono_or_strictAnti hP).elim StrictMono.injective StrictAnti.injective
  have hne : ∀ s, f (D s) ≠ D s := fun s h => by have := hinj ((hf s).trans h); linarith
  obtain ⟨x₀, x₁, h0, h1, h2, h3, h4, h5⟩ := hh.exists_consecutive hfix (hne 0)
  have hno : ∀ y ∈ Ioo x₀ x₁, f y ≠ y := fun y hy h => by
    obtain ⟨i, rfl | rfl⟩ := h5 y h
    · have a1 : (0 : ℝ) < i := by linarith [hy.1]
      have a2 : (i : ℝ) < 1 := by linarith [hy.2]
      have a3 : (0 : ℤ) < i := by exact_mod_cast a1
      have a4 : i < (1 : ℤ) := by exact_mod_cast a2
      omega
    · have a1 : (-1 : ℝ) < i := by linarith [hy.1]
      have a2 : (i : ℝ) < 0 := by linarith [hy.2]
      have a3 : (-1 : ℤ) < i := by exact_mod_cast a1
      have a4 : i < (0 : ℤ) := by exact_mod_cast a2
      omega
  have hoc : OrdConnected (range D) := (isPreconnected_range hP.contD).ordConnected
  have hsub : range D ⊆ Ioo x₀ x₁ := by
    rintro _ ⟨s, rfl⟩
    refine ⟨lt_of_not_ge fun h => ?_, lt_of_not_ge fun h => ?_⟩
    · obtain ⟨t, ht⟩ := hoc.out (mem_range_self s) (mem_range_self 0) ⟨h, h0.le⟩
      exact hne t (by rw [ht, h3])
    · obtain ⟨t, ht⟩ := hoc.out (mem_range_self 0) (mem_range_self s) ⟨h1.le, h⟩
      exact hne t (by rw [ht, h4])
  have hstep : ∀ s, D s = f (D (s - 1)) := fun s => by rw [← hf, sub_add_cancel]
  have hmono := (GTilde.strictMono f).monotone
  have hsup : sSup (range D) = x₁ := by
    have hb : BddAbove (range D) := ⟨x₁, fun y hy => (hsub hy).2.le⟩
    have hu0 : D 0 ≤ sSup (range D) := le_csSup hb (mem_range_self 0)
    have hu1 : sSup (range D) ≤ x₁ := csSup_le (range_nonempty D) fun y hy => (hsub hy).2.le
    have e1 : sSup (range D) ≤ f (sSup (range D)) := csSup_le (range_nonempty D) (by
      rintro _ ⟨s, rfl⟩; rw [hstep s]; exact hmono (le_csSup hb (mem_range_self _)))
    have e2 : f (sSup (range D)) ≤ sSup (range D) := by
      have : sSup (range D) ≤ f⁻¹ (sSup (range D)) := csSup_le (range_nonempty D) (by
        rintro _ ⟨s, rfl⟩
        rw [show D s = f⁻¹ (D (s + 1)) by rw [hf, GTilde.inv_apply_apply]]
        exact (GTilde.strictMono f⁻¹).monotone (le_csSup hb (mem_range_self _)))
      have h := hmono this
      rwa [GTilde.apply_inv_apply] at h
    by_contra hn
    exact hno _ ⟨h0.trans_le hu0, lt_of_le_of_ne hu1 hn⟩ (le_antisymm e2 e1)
  have hinf : sInf (range D) = x₀ := by
    have hb : BddBelow (range D) := ⟨x₀, fun y hy => (hsub hy).1.le⟩
    have hu0 : sInf (range D) ≤ D 0 := csInf_le hb (mem_range_self 0)
    have hu1 : x₀ ≤ sInf (range D) := le_csInf (range_nonempty D) fun y hy => (hsub hy).1.le
    have e1 : f (sInf (range D)) ≤ sInf (range D) := le_csInf (range_nonempty D) (by
      rintro _ ⟨s, rfl⟩; rw [hstep s]; exact hmono (csInf_le hb (mem_range_self _)))
    have e2 : sInf (range D) ≤ f (sInf (range D)) := by
      have : f⁻¹ (sInf (range D)) ≤ sInf (range D) := le_csInf (range_nonempty D) (by
        rintro _ ⟨s, rfl⟩
        rw [show D s = f⁻¹ (D (s + 1)) by rw [hf, GTilde.inv_apply_apply]]
        exact (GTilde.strictMono f⁻¹).monotone (csInf_le hb (mem_range_self _)))
      have h := hmono this
      rwa [GTilde.apply_inv_apply] at h
    by_contra hn
    exact hno _ ⟨lt_of_le_of_ne hu1 (Ne.symm hn), hu0.trans_lt h1⟩ (le_antisymm e1 e2)
  refine ⟨x₀, x₁, h0.trans h1, h2, h3, h4, hno, hsub.antisymm fun y hy => ?_⟩
  obtain ⟨u, hu, huy⟩ := exists_lt_of_csInf_lt (range_nonempty D) (hinf.trans_lt hy.1)
  obtain ⟨v, hv, hyv⟩ := exists_lt_of_lt_csSup (range_nonempty D) (hy.2.trans_eq hsup.symm)
  exact hoc.out hu hv ⟨huy.le, hyv.le⟩

end Holonomy

/-! ## 4. The proposition -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}

/-- **A circle of photons is a component of the photons** (l.1866–1873), and of the non-isolated photons: a singular HS-surface no photon of which has degree `≥ 4`, `Z ⊆ A.photonPart` homeomorphic to `Circle`, `z ∈ Z`. -/
theorem photonCircle_eq_component (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZP : Z ⊆ A.photonPart) (hZ : IsCircle Z) {z : M} (hz : z ∈ Z) :
    Z = connectedComponentIn A.photonPart z ∧ Z ∈ nonisolatedComponents A.photonPart := by
  haveI := hA.1.t2Space
  exact eq_component_of_circle (hA.photonPart_isolated_or_line hhd) hZP hZ hz

/-- **« The hyperbolic region adjacent to `C` »** (l.1940): in a singular HS-surface no photon of which has degree `≥ 4`, for `Z ⊆ A.photonPart` homeomorphic to `Circle`, there is a hyperbolic region `H`, of one sign `b`, with `Z ⊆ closure H`, and no other hyperbolic region, of either sign, has a point of `Z` in its
closure. -/
theorem exists_adjacent_region (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZP : Z ⊆ A.photonPart) (hZ : IsCircle Z) :
    ∃ b, ∃ H ∈ A.hypRegions b, Z ⊆ closure H ∧ ∀ b', ∀ H' ∈ A.hypRegions b', (Z ∩ closure H').Nonempty → b' = b ∧ H' = H := by
  obtain ⟨φ⟩ := id hZ
  obtain ⟨b, T, H, hS⟩ := PhotonSides.component_sides hA hhd (photonCircle_eq_component hA hhd hZP hZ (φ.symm 1).2).2
  exact ⟨b, H, hS.mem_hyp, hS.closure_hyp, hS.hyp_unique⟩

/-- **The proposition with weaker hypotheses**: a singular HS-surface no photon of which has degree `≥ 4`; `Z ⊆ A.photonPart` homeomorphic to `Circle`, singular points allowed; `H` a hyperbolic region of sign `b` whose closure meets `Z`; `closure H` compact; cone angles `≤ 2π` at the singular points of `H`; `H̄` not homeomorphic to
the plane. A hyperbolic-side pair exists, and the holonomy of each is hyperbolic with a fixed point, `D` having for image the interval between two consecutive fixed points. -/
theorem hyperbolicOfDegreeZero_of_anglesLe (hA : IsSingularHSSurface M A) (hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x)
    (hZP : Z ⊆ A.photonPart) (hZ : IsCircle Z) (hH : H ∈ A.hypRegions b) (hm : (Z ∩ closure H).Nonempty) (hcpt : IsCompact (closure H))
    (hang : HypDegreeZero.AnglesLe A H) (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    (∃ E D, IsHypSidePair A Z H b E D) ∧ ∀ E D, IsHypSidePair A Z H b E D →
      (∃! f : GTilde, ∀ s, D (s + 1) = f (D s)) ∧ ∀ f : GTilde, (∀ s, D (s + 1) = f (D s)) → (∃ y, f y = y) ∧ GTilde.IsHyperbolic f ∧
        ∃ x₀ x₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ f x₀ = x₀ ∧ f x₁ = x₁ ∧ (∀ y ∈ Ioo x₀ x₁, f y ≠ y) ∧ range D = Ioo x₀ x₁ := by
  obtain ⟨E, hE⟩ := exists_isPeriodicCover hZ
  obtain ⟨z, hz, -⟩ := id hm
  obtain ⟨D, hD⟩ := exists_isHypSidePair hA hhd (photonCircle_eq_component hA hhd hZP hZ hz).2 hZ hH hm hE
  refine ⟨⟨_, D, hD⟩, fun E D hP => ?_⟩
  refine ⟨ConeRecutCircle.existsUnique_holonomy hA hP, fun f hf => ?_⟩
  obtain ⟨h1, h2⟩ := HypDegreeHyperbolic.isHyperbolic_of_pair hA hH hcpt hang hP hnd hf
  exact ⟨h1, h2, range_eq_Ioo hP hf h1 h2⟩

/-- **A circle of photons beside a hyperbolic region whose completion is not a disc is hyperbolic of degree `0`** (`bbsprop:hypdegree0`, l.1938–1944), light-like points on the circle included. `Σ = M` is a closed connected causal singular HS-surface, positive in either convention; `Z` is a circle of photons; `H` is a hyperbolic region, of
sign `b`, with `Z ⊆ closure H`, the only one by `exists_adjacent_region`; `H̄` is not homeomorphic to the plane. Then the `ℝP¹`-structure of `Z` from the side of `H` exists, as a developing pair `(E, D)`, and for every such pair the lifted holonomy `f ∈ G̃`, which is unique, has a fixed point and is hyperbolic, and `D` has for image the interval
`]x₀, x₁[` between two consecutive fixed points of `f` (l.705–710). -/
theorem hyperbolicOfDegreeZero_of_photonCircle (hS : HyphypNonPositive.IsClosedCausalHSSurface A) (hpos : A.IsPositive ∨ A.IsPositiveGlue)
    (hZP : Z ⊆ A.photonPart) (hZ : IsCircle Z) (hH : H ∈ A.hypRegions b) (hZH : Z ⊆ closure H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    (∃ E D, IsHypSidePair A Z H b E D) ∧ ∀ E D, IsHypSidePair A Z H b E D →
      (∃! f : GTilde, ∀ s, D (s + 1) = f (D s)) ∧ ∀ f : GTilde, (∀ s, D (s + 1) = f (D s)) → (∃ y, f y = y) ∧ GTilde.IsHyperbolic f ∧
        ∃ x₀ x₁, x₀ < x₁ ∧ x₁ < x₀ + 1 ∧ f x₀ = x₀ ∧ f x₁ = x₁ ∧ (∀ y ∈ Ioo x₀ x₁, f y ≠ y) ∧ range D = Ioo x₀ x₁ := by
  haveI := hS.compactSpace
  obtain ⟨φ⟩ := id hZ
  exact hyperbolicOfDegreeZero_of_anglesLe hS.isSingularHSSurface (PhotonSides.not_highDegree_of_isCausal hS.isCausal) hZP hZ hH
    ⟨_, (φ.symm 1).2, hZH (φ.symm 1).2⟩ isClosed_closure.isCompact (HypDegreeZero.anglesLe_of_isPositive hH hpos) hnd

end Main

/-! ## 5. Instances -/

section Instances

/-- **Instance of the proposition**, both signs: the suspension of a BTZ-like circle. All the hypotheses of `hyperbolicOfDegreeZero_of_photonCircle` at once, in both conventions of « positive », and the conclusion. `Z` has no singular point: this is in `GX.HypDegreeHyperbolic.instance_btz` and not in the statement. -/
theorem instance_btz (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (H Z : Set (BiSusp L)),
      C.HasType (GammaLinkCircle.btzType ε) ∧ HyphypNonPositive.IsClosedCausalHSSurface Δ.suspStructure ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ Z ⊆ Δ.suspStructure.photonPart ∧ IsCircle Z ∧ H ∈ Δ.suspStructure.hypRegions ε ∧ Z ⊆ closure H ∧
      ¬ Nonempty (HyphypNonPositive.hypCompletion Δ.suspStructure H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      ∃ E D f, IsHypSidePair Δ.suspStructure Z H ε E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  obtain ⟨L, _, C, Δ, H, Z, h1, h2, h3, h4, h5, -, ⟨z₀, -, h7⟩, h8, -, h10, h11, -⟩ := HypDegreeHyperbolic.instance_btz ε
  have hZP : Z ⊆ Δ.suspStructure.photonPart := by rw [h7]; exact connectedComponentIn_subset _ _
  obtain ⟨⟨E, D, hP⟩, hall⟩ := hyperbolicOfDegreeZero_of_photonCircle h2 (Or.inl h3) hZP h8 h5 h10 h11
  obtain ⟨⟨f, h, -⟩, hf⟩ := hall E D hP
  obtain ⟨h', h'', -⟩ := hf f h
  exact ⟨L, inferInstance, C, Δ, H, Z, h1, h2, h3, h4, hZP, h8, h5, h10, h11, E, D, f, hP, h, h', h''⟩

/-- **Instance of the proposition with a singular point on the circle**: the completed double `S̄₂` of `GX.HypDegreeHyperbolic.instance_lightlike`, closed, connected, causal, `IsPositive` and not `IsPositiveGlue`. There are hyperbolic regions of both signs; for every hyperbolic region `H`, `H̄` is not homeomorphic to the plane and there is a circle of photons
`Z ⊆ closure H` that contains a singular point: all the hypotheses of `hyperbolicOfDegreeZero_of_photonCircle` at once, and the conclusion. That the singular points are light-like of degree `2` and of non-trivial holonomy is by construction and is not in the statement. -/
theorem instance_lightlike : ∃ (M : Type) (_ : TopologicalSpace M) (A : SingularHSStructure M),
    HyphypNonPositive.IsClosedCausalHSSurface A ∧ A.IsPositive ∧ ¬ A.IsPositiveGlue ∧ (∀ b, (A.hypRegions b).Nonempty) ∧
      ∀ b, ∀ H ∈ A.hypRegions b, ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
        ∃ Z ⊆ A.photonPart, IsCircle Z ∧ Z ⊆ closure H ∧ (Z ∩ A.sing).Nonempty ∧
          ∃ E D f, IsHypSidePair A Z H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  obtain ⟨M, _, A, h1, h2, h3, ⟨T, hT⟩, h5, h6⟩ := HypDegreeHyperbolic.instance_lightlike
  refine ⟨M, inferInstance, A, h1, h2, h3, h5, fun b H hH => ?_⟩
  obtain ⟨⟨Z, hZ⟩, h7⟩ := h6 T hT b H hH
  obtain ⟨-, -, hnd, hs, -⟩ := h7 Z hZ
  have hZP : Z ⊆ A.photonPart := by obtain ⟨x, -, hx⟩ := hZ.component; rw [hx]; exact connectedComponentIn_subset _ _
  have hZH : Z ⊆ closure H := fun z hz => (hZ.subset hz).2
  obtain ⟨⟨E, D, hP⟩, hall⟩ := hyperbolicOfDegreeZero_of_photonCircle h1 (Or.inl h2) hZP hZ.circle hH hZH hnd
  obtain ⟨⟨f, h, -⟩, hf⟩ := hall E D hP
  obtain ⟨h', h'', -⟩ := hf f h
  exact ⟨hnd, Z, hZP, hZ.circle, hZH, hs, E, D, f, hP, h, h', h''⟩

/-- **Instance of `exists_isHypSidePair` where `GX.LightlikeSides.TwoSides` fails**, both signs: `HS²` with one point of `dS²` declared singular, `Z = ∂ℍ²_b`, `H = ℍ²_b`. All the hypotheses at once; the singular point is not BTZ-like, so `TwoSides` holds for no choice of regions, circle and sign. -/
theorem instance_deSitter_declared (b : Bool) :
    let A := LeafExtended.hsPt
    let Z := HS.piece 2 (bdPiece b)
    let H := HS.piece 2 (hypPiece b)
    IsSingularHSSurface (HS 2) A ∧ A.sing = {isoBasePt} ∧ isoBasePt ∈ HS.piece 2 .deSitter ∧
      (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧ Z ∈ nonisolatedComponents A.photonPart ∧ IsCircle Z ∧ H ∈ A.hypRegions b ∧
      Z ⊆ closure H ∧ (∀ T H' Z' b', ¬ LightlikeSides.TwoSides A T H' Z' b') ∧
      ∀ E : ℝ → Z, IsPeriodicCover E → ∃ D, IsHypSidePair A Z H b (fun s => (E s : HS 2)) D := by
  intro A Z H
  obtain ⟨-, -, h3, hS⟩ := PhotonSides.hs2_sides b
  obtain ⟨p1, p2, p3⟩ := HyphypRegular.parts_declareAt (A := SingularHSStructure.ofHSSurface (HS 2)) rfl isoBasePt
  have hA : IsSingularHSSurface (HS 2) A := LeafExtended.isSingularHSSurface_declareAt rfl LeafExtended.base_mem_reg
  have hsing : A.sing = {isoBasePt} := empty_union _
  have hds : A.dsRegions = {HS.piece 2 .deSitter} := by
    rw [← SingularHSStructure.dsRegions_ofHSSurface_hs2]
    show {U | ∃ x ∈ A.dsPart, U = connectedComponentIn A.dsPart x} = _
    rw [show A.dsPart = _ from p2]; rfl
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := fun x hx hx' => by
    rw [hsing, mem_singleton_iff] at hx
    subst hx
    refine absurd ?_ hx'
    rw [show A.dsPart = _ from p2, SingularHSStructure.dsPart_ofHSSurface_hs2]
    exact Or.inr isoBasePt_mem
  have hZ : Z ∈ nonisolatedComponents A.photonPart := by rw [show A.photonPart = _ from p3]; exact h3
  have hH : H ∈ A.hypRegions b := by
    show H ∈ {U | ∃ x ∈ A.hypPart b, U = connectedComponentIn (A.hypPart b) x}
    rw [show A.hypPart b = _ from p1 b]; exact hS.mem_hyp
  have hZc : IsCircle Z := photonPart_global_hs2.2.2.2.2.2.2 Z h3
  have hne : (Z ∩ closure H).Nonempty := by
    obtain ⟨φ⟩ := id hZc
    exact ⟨_, (φ.symm 1).2, hS.closure_hyp (φ.symm 1).2⟩
  refine ⟨hA, hsing, isoBasePt_mem, hhd, hZ, hZc, hH, hS.closure_hyp, fun T H' Z' b' h => ?_, fun E hE => exists_isHypSidePair hA hhd hZ hZc hH hne hE⟩
  have hT := h.hyps.region
  rw [hds, mem_singleton_iff] at hT
  obtain ⟨L, _, C, hC, hty⟩ := h.hyps.btz isoBasePt ⟨by rw [hT]; exact isoBasePt_mem, by rw [hsing]; rfl⟩
  obtain ⟨p, -, hl, hp⟩ := LeafExtended.exists_isApexLink_declareAt LeafExtended.base_mem_reg
  have h1 := hl.linkType_eq hC
  rw [GammaLinkCircle.hasType_iff.1 hp] at h1
  rcases hty with h2 | h2 <;> rw [GammaLinkCircle.hasType_iff.1 h2] at h1 <;> exact absurd h1 (by decide)

/-- **Instance of `hyperbolicOfDegreeZero_of_anglesLe` where `GX.LightlikeSides.TwoSides` fails**, both signs, every `ζ > 0`: the regular HS-torus. All the hypotheses at once, and the conclusion; the de Sitter region beside `Z` contains a closed causal curve (`GX.AnnulusFullTurn.no_ccc_needed_torus`), so `TwoSides A T H Z b` holds for no `T`. The surface has no singular point and is not causal
(`GX.hsTorusQuotient_not_isCausal`): neither is in the statement. -/
theorem instance_torus {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let H := A.hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    IsSingularHSSurface _ A ∧ (∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x) ∧ Z ⊆ A.photonPart ∧ IsCircle Z ∧ H ∈ A.hypRegions b ∧
      Z ⊆ closure H ∧ IsCompact (closure H) ∧ HypDegreeZero.AnglesLe A H ∧
      ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧ (∀ T, ¬ LightlikeSides.TwoSides A T H Z b) ∧
      ∃ E D f, IsHypSidePair A Z H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ (∃ y, f y = y) ∧ GTilde.IsHyperbolic f := by
  intro A H Z
  obtain ⟨h, hnd, -⟩ := HypDegreeZero.instance_torus hζ b
  obtain ⟨-, -, hT, -, hc, ⟨z₀, hz₀, hz₀', hZ⟩, -⟩ := AnnulusFullTurn.no_ccc_needed_torus hζ b
  have hhd : ∀ x ∈ A.sing, x ∈ A.photonPart → ¬ A.HasHighDegreeAt x := fun x hx => by
    rw [hsTorusQuotient_sing] at hx; exact absurd hx (notMem_empty x)
  have hz₀Z : z₀ ∈ Z := by
    rw [show Z = _ from hZ]; exact mem_connectedComponentIn (AnnulusFullTurn.mem_photonPart_of_regPiece hz₀')
  have hZP : Z ⊆ A.photonPart := by rw [show Z = _ from hZ]; exact connectedComponentIn_subset _ _
  obtain ⟨⟨E, D, hP⟩, hall⟩ := hyperbolicOfDegreeZero_of_anglesLe h.surface hhd hZP h.circle h.region ⟨z₀, hz₀Z, h.subset hz₀Z⟩ h.compact h.angles hnd
  obtain ⟨⟨f, h1, -⟩, hf⟩ := hall E D hP
  obtain ⟨h2, h3, -⟩ := hf f h1
  refine ⟨h.surface, hhd, hZP, h.circle, h.region, h.subset, h.compact, h.angles, hnd, fun T hTS => ?_, E, D, f, hP, h1, h2, h3⟩
  obtain ⟨z, ⟨hz, hzT⟩, -⟩ := hTS.hyps.adjacent
  obtain ⟨b', T', H', hS⟩ := PhotonSides.component_sides h.surface hhd hTS.hyps.component
  refine hTS.hyps.no_ccc ?_
  rw [hS.ds_unique T hTS.hyps.region ⟨z, hz, hzT⟩, ← hS.ds_unique _ hT ⟨z₀, hz₀Z, frontier_subset_closure hz₀⟩]
  exact hc

end Instances

end GX.HypDegreeLightlike
