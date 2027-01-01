import GX.BBS.HSConeRecutCircle
import GX.BBS.HSHypFirstCone
import GX.BBS.HSLeafExtended

/-!
# Cone angles `≤ 2π`: if a circle of photons develops onto `ℝP̃¹` from the hyperbolic side, the hyperbolic region is a disc; so the circle is of degree `0` when it is not

**What of `bbsprop:hypdegree0` is proved here, and what is not** (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944). Proved: for a circle of photons `C` **without singular point**, « `H̄` is not
homeomorphic to the disk » implies that `C` is **of degree `0`** (`circleOfDegreeZero_of_isPositive`, under hypotheses which l.1862 contains). Not proved:
* that `C` is « **hyperbolic** » (l.1943), and not parabolic, of degree `0`: for a `C` without singular point it is proved in `GX.BBS.HSHypDegreeHyperbolic` (`GX.HypDegreeHyperbolic.circleHyperbolicOfDegreeZero_of_isPositive`);
* the statement for a `C` **with light-like points**, which the paper allows (l.1895–1896): there only `exists_fixed_of_pair`, about a development from the side of `H` that is supposed given; `GX.HypDegreeLightlike.exists_isHypSidePair` gives one on a singular HS-surface no photon of which has degree `≥ 4`, and the whole proposition is `GX.HypDegreeLightlike.hyperbolicOfDegreeZero_of_photonCircle`.

**The proof is not the printed one** (l.1946–2016): no shortest loop, no closed geodesic, no annulus. **No error of the printed proof is claimed here.** **No label is marked.** 0 `sorry`, standard axioms
only. Research target `T-bbs-hypdegree0` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 2), the assembly of `GX.BBS.HSHypComplete`, `HSHypFirstCone`, `HSConeRecut`,
`HSConeRecutCircle` and `HSHypExpDisc`.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$.
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)
>
> In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected positive causal HS-surface. (l.1862)
>
> Then the action of $g$ on $]x_0, x_1[$ is free and properly discontinuous, the quotient space
> is a \textit{parabolic} or \textit{hyperbolic circle of degree $0$.} (l.709–710)

## The proof

Let `D : ℝ → ℝP̃¹ = ℝ` develop the circle `Z` from the side of `H`, and suppose that `D` is onto. Take a regular photon `z ∈ Z` and a chart at `z`, and continue its inverse along the geodesics of `ℍ²_b`
that end at `z`. If no cone point is met, this gives a map from all of `ℍ²_b`; because `D` is onto, it is a homeomorphism onto `H`, and `frontier H = Z` (`GX.HypExpDisc.exp_disc`). Otherwise there is a first cone point `x`, of angle
`θ ≤ 2π`. The charts of `H` are changed in a thin sector at `x`, which adds the angle `2π − θ`: `x` becomes a regular point, `H` and `Z` do not change as sets, and `D` is still onto because the added
rotation pushes forward (`GX.ConeRecutCircle.IsCircleRecut.exists_surjective`; `θ ≤ 2π` is used here, and in the change of the charts). `H` has finitely many cone points, so after finitely many steps the first case applies.

## Main declarations

`A` is the HS-structure on `M`, `𝒮 = A.sing`; `b` a sign, `false` past, `true` future; `H ∈ A.hypRegions b`; `H̄ = GX.HyphypNonPositive.hypCompletion A H`.
A *hyperbolic-side pair* `(E, D)` for `Z`, `H`, `b` (`GX.HypExpDisc.IsHypSidePair`): `E : ℝ → M` runs `Z` with period `1`, `D : ℝ → ℝP̃¹ = ℝ` is continuous, and near each `a` some map from the closed disc,
an HS-map with values in `H` inside, takes the point of `∂ℍ²_b` over `D a′` to `E a′`.

* **Cone angles.** `AnglesLe A H`: every singular point of `H` has some link of cone angle `≤ 2π`. `anglesLe_iff`: the same with « every link ». `anglesLe_of_isPositive`: it holds if `A` is positive, in either
  convention (`GX.SingularHSStructure.IsPositive`, `IsPositiveGlue`).
* **(1)** `isOpenDisk_of_surjective`: `closure H` compact, `AnglesLe A H`, `(E, D)` a hyperbolic-side pair for `Z`, `H`, `b`, `D` onto. Then `H` is an open disc, `frontier H = Z` and `H̄ = H`.
  Light-like points on `Z` are allowed. `roadmap_one`: the same in the words of the roadmap, with two more hypotheses, which a pair implies (`clauses_of_pair`).
* **« Of degree `0` » read on a pair** `exists_fixed_of_pair`: if `H` or `H̄` is not homeomorphic to the plane, then for every hyperbolic-side pair, light-like points allowed, `D` is not onto and
  the holonomy `f ∈ G̃`, `D (s + 1) = f (D s)`, has a fixed point.
* **(2)** `circleOfDegreeZero`: `Z` a component of the photons, homeomorphic to `Circle`, without singular point, `Z ⊆ closure H`, `closure H` compact, `AnglesLe A H`; if `H` or `H̄` is not homeomorphic to
  the plane, `Z` is of degree `0` (`GX.AnnulusFullTurn.CircleOfDegreeZero`).
  `isDev_iff_isHypSidePair`: for such a `Z` the developing pairs read in the charts are the hyperbolic-side pairs.
  `roadmap_two`: the same in the words of the roadmap. `isOpenDisk_of_not_degreeZero`: the direct form, with the three
  conclusions of (1). `circleOfDegreeZero_of_isPositive`: `M` compact, `A` positive in either convention; closest to the printed form.
* **For `bbsprop:hyphyp`** `isOpenDisk_of_adjacent`: `M` compact, `T ∈ A.dsRegions` adjacent to `H` along `Z`, `closure T` without singular point and no closed causal curve in `T`, `AnglesLe A H`. Then `H` is an open
  disc, `frontier H = Z` and `H̄ = H`.
* **Instances**, each with all the hypotheses at once, for both signs. (1): `instance_hs2`, `HS²`; `instance_cone`, the suspension of an elliptic circle, every cone angle `θ ∈ ]0, 2π]`, one singular
  point in `H`. The adjacent form: `instance_hs2_adjacent`; `instance_cone_adjacent`, the same suspensions, a singular point in `H`. (2): **`instance_btz`**, the suspension of a BTZ-like circle, which has every
  printed hypothesis (closed, connected, causal, positive in both conventions, `H̄` not a disc) and no singular point in `H`;
  `instance_torus`, the regular HS-torus, every `ζ > 0`, which is not causal;
  `instance_torus_declared`, the same with one regular point of `H` declared singular, so with a singular point of cone angle `2π` in `H`.

## Hypothesis checklist

| BBS / roadmap (T-bbs-hypdegree0) | here |
|---|---|
| « closed (compact without boundary) » (l.1862) | ⚠ weakened to `closure H` compact in (1) and (2); without boundary in `IsSingularHSSurface`; `CompactSpace M` in `circleOfDegreeZero_of_isPositive` and `isOpenDisk_of_adjacent` |
| « connected », « causal » (l.1862) | ⚠ weakened: not used; `isOpenDisk_of_adjacent` asks that `T` contain no closed causal curve |
| « positive » (l.1862) | ⚠ weakened to its clause on time-like singularities (l.1510–1511), at the singular points of `H` and with `≤ 2π`, which the regular links need: `AnglesLe`; so OQ-179 does not matter |
| « $C$ a circle of photons » | ✓ `Z` a component of `A.photonPart` homeomorphic to `Circle` ⚠ **added in (2)**: without singular point. In (1), `Z` is the range of `E` |
| « $H$ the hyperbolic region adjacent to $C$ » | ✓ `H ∈ A.hypRegions b`, `Z ⊆ closure H`, either sign |
| « $\bar{H}$ » | ✓ `GX.HyphypNonPositive.hypCompletion` (DEC-314 (b)) |
| « not homeomorphic to the disk » | ✓ `¬ Nonempty (H̄ ≃ₜ EuclideanSpace ℝ (Fin 2))`; `H` not homeomorphic to the plane is enough |
| « as a $\R\PP^1$-circle defined by the hyperbolic side » | ✓ (2): the structure read in the charts of `A` along `Z` (SCOPE (c)); (1): the pair |
| « of degree 0 » | ✓ `CircleOfDegreeZero`: a lifted holonomy has a fixed point (`GX.AnnulusFullTurn.IsDegreeZero`), equivalently `D` is not onto |
| « hyperbolic » | ✗ not proved here (SCOPE (a)) |

## SCOPE (disclosed)

* **(a) « Hyperbolic » is not proved here.** `CircleOfDegreeZero` covers the parabolic and the hyperbolic circles of degree `0` (l.710). That a parabolic one does not occur when `H̄` is not a disc is
  `GX.HypDegreeHyperbolic.circleHyperbolicOfDegreeZero`; it can occur when only `H` is not a disc (`GX.HypDegreeHyperbolic.completion_needed`).
* **(b) Light-like points on `C`.** In (2) `Z` has no singular point; `CircleOfDegreeZero` is false for a circle through one (`GX.AnnulusFullTurn.not_circleOfDegreeZero_of_sing`). So a regular photon declared singular is excluded
  too. (1) and `exists_fixed_of_pair` allow singular photons, but suppose the pair: that one exists for a circle through a light-like point is not proved here (see `GX.HypDegreeLightlike.exists_isHypSidePair`), and no instance with a singular photon is given.
* **(c) Which structure.** For `Z` without singular point the structure is the one of the charts of `A` at the points of `Z` (`GX.AnnulusFullTurn.IsDev`), and its developing pairs are exactly the hyperbolic-side pairs
  (`isDev_iff_isHypSidePair`; one direction is `GX.HypExpDisc.isHypSidePair_of_isDev`): this is the reading of l.1903–1905 used here.
* **(d) The converse is not claimed**: that `D` is onto when `H` is a disc.
* **(e) `≤ 2π` is used by the proof.** That the theorems fail for a cone angle `> 2π` is not claimed.
* **(f) The circle.** « Homeomorphic to `Circle` » is a hypothesis, as in « a circle of photons » (`GX.BBS.HSAnnulusFullTurn`, SCOPE (b)).
* **(g) Instances of (2).** None has a singular point of cone angle `< 2π` in `H`; the link of the singular point of `instance_torus_declared` is regular. The HS-torus
  contains closed causal curves (`GX.AnnulusFullTurn.no_ccc_needed_torus`), so it is
  not a surface of l.1862; the one of `instance_btz` is, and has no singular point in `H`. « Oriented » (l.949) is not a clause of
  `GX.IsSingularHSSurface`: here as in `GX.BBS.HSHyphypNonPositive` (checklist) it is argued, not formalized. The instances of (1) and of the adjacent form have every cone angle `θ ∈ ]0, 2π]`.
* **(h) `bbsprop:hyphyp`** is not proved here: `isOpenDisk_of_adjacent` treats a `T` without singular point in its closure, `HyphypHolds` is not stated here. For a circle without singular point, and
  `T` with BTZ-like points only: `GX.HyphypRegular.disc_or_concl`, `hyphypHolds_of_regular_circles`; for the same `T` and a circle with light-like points, positive in the convention of record:
  `GX.HyphypNoTachyon.disc_or_concl`; with tachyons in `T`, on a closed connected causal surface, `IsPositiveGlue`, the points of `T` over `dS²` of degree `2` of non-trivial holonomy: `GX.HyphypTachyon.hyphypConcl_of_hyps`.
* **(i)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSConeRecutCircle` and `GX.BBS.HSHypFirstCone`, and on `GX.BBS.HSLeafExtended` for
`declareAt` (last instance only); §§ 2–3 come from a source compiled in the audit of T-bbs-cone-recut-circle; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX
open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt continuous_bdPt bdPt_mem bdPt_mem_closure isOpen_hyp)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle GX.HypFirstCone GX.PosposBothAssembly

namespace GX.HypDegreeZero

universe u

/-! ## 1. Cone angles `≤ 2π`: the two readings -/

section Angles

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H : Set M} {b : Bool}

/-- **Every singular point of `H` has a link at `p̄` of cone angle `≤ 2π`** (« some link »; `anglesLe_iff`: the same as « every link »). -/
def AnglesLe (A : SingularHSStructure M) (H : Set M) : Prop :=
  ∀ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧ C.coneAngle ≤ 2 * Real.pi

/-- **The two readings agree**: for the singular points of a hyperbolic region, « some link has cone angle `≤ 2π` » and « every link has cone angle `≤ 2π` » are
equivalent. -/
theorem anglesLe_iff (hH : H ∈ A.hypRegions b) :
    AnglesLe A H ↔ ∀ x ∈ H ∩ A.sing, ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
      C.coneAngle ≤ 2 * Real.pi := by
  refine ⟨fun h x hx L _ C hC => ?_, fun h x hx => ?_⟩
  · obtain ⟨L', _, C', hC', hθ⟩ := h x hx
    rwa [hC.coneAngle_eq hC' (minkQ_lt_zero_of_mem_hypPiece ((exists_link hH hx).2 L' C' hC'))]
  · obtain ⟨⟨L, _, C, hC, -⟩, -⟩ := exists_link hH hx
    exact ⟨L, inferInstance, C, hC, h x hx L C hC⟩

/-- **A positive singular HS-surface has cone angles `≤ 2π`**, in both conventions for the sign of the space-like and light-like points: `< 2π` when the link is not
regular, `2π` when it is. -/
theorem anglesLe_of_isPositive (hH : H ∈ A.hypRegions b) (h : A.IsPositive ∨ A.IsPositiveGlue) : AnglesLe A H := fun x hx => by
  have key : ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C →
      (Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 → ¬ C.IsRegular → C.coneAngle < 2 * Real.pi) → C.coneAngle ≤ 2 * Real.pi :=
    fun L _ C hC h1 => by
      by_cases hr : C.IsRegular
      · exact hr.coneAngle_eq.le
      · exact (h1 (minkQ_lt_zero_of_mem_hypPiece ((exists_link hH hx).2 L C hC)) hr).le
  rcases h with h | h
  · obtain ⟨L, _, C, hC, hp⟩ := h x hx.2
    exact ⟨L, inferInstance, C, hC, key L C hC hp.timelike⟩
  · obtain ⟨L, _, C, hC, hp⟩ := h x hx.2
    exact ⟨L, inferInstance, C, hC, key L C hC hp.timelike⟩

end Angles

/-! ## 2. Three steps -/

section Steps

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ}

/-- `H ∩ 𝒮` is finite: `closure H` is compact, `𝒮` closed and discrete. -/
theorem finite_sing (hA : IsSingularHSSurface M A) (hcpt : IsCompact (closure H)) : (H ∩ A.sing).Finite := by
  haveI := hA.2.1
  have h1 : IsCompact (closure H ∩ A.sing) := hcpt.inter_right A.isClosed_sing
  have h2 : DiscreteTopology ↥(closure H ∩ A.sing) := DiscreteTopology.of_subset (s := A.sing) inferInstance inter_subset_right
  exact (h1.finite (isDiscrete_iff_discreteTopology.2 h2)).subset (inter_subset_inter_left _ subset_closure)

/-- The clause « ⊆ Z » through a regular photon `E a`: a map equal to `e.symm` near `e (E a)` sends the points of `∂ℍ²_b` near `e (E a)` into `Z`. -/
theorem eventually_mem_Z (hP : IsHypSidePair A Z H b E D) {a : ℝ} {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hae : E a ∈ e.source) {j : HS 2 → M} (hj : j =ᶠ[𝓝 (e (E a))] e.symm) :
    ∀ᶠ τ in 𝓝 (e (E a)), τ ∈ HS.piece 2 (bdPiece b) → j τ ∈ Z := by
  obtain ⟨N, k, hk⟩ := hP.side a
  obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hae univ_mem
  have hGa : e (E a) = G • bdPt b (D a) := by rw [← hk.apply]; exact (hG _ ⟨hwW, bdPt_mem_closure b _⟩).2
  have hU : {s | k (bdPt b (D s)) = E s ∧ bdPt b (D s) ∈ W} ∈ 𝓝 a :=
    inter_mem hk.eq (((continuous_bdPt b).comp hP.contD).continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW))
  have h1 := HypExpDisc.eventually_exists_bdPt (b := b) (hP.isOpenMap.image_mem_nhds hU)
  have hc : Tendsto (fun τ : HS 2 => G⁻¹ • τ) (𝓝 (e (E a))) (𝓝 (bdPt b (D a))) := by
    have := (continuous_const_smul G⁻¹ : Continuous fun τ : HS 2 => G⁻¹ • τ).tendsto (e (E a))
    rwa [hGa, inv_smul_smul, ← hGa] at this
  filter_upwards [hj, hc.eventually h1] with τ h2 h3 h4
  obtain ⟨_, ⟨s, ⟨hs1, hs2⟩, rfl⟩, hs⟩ := h3 ((HS.smul_mem_piece_iff _).2 h4)
  obtain ⟨h5, h6⟩ := hG _ ⟨hs2, bdPt_mem_closure b _⟩
  have h7 : e (E s) = τ := by rw [← hs1, h6, hs, smul_inv_smul]
  rw [h2, ← h7, e.left_inv (by rw [← hs1]; exact h5), ← hP.range]
  exact mem_range_self s

/-- One width of arc that is good for every angle of `p`. -/
theorem exists_width {X p : HS 2} (F : TFrame X) {P : HS 2 → Prop} (h : ∀ᶠ τ in 𝓝 p, P τ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ φ₀ φ : ℝ, pol F (Real.pi / 4, φ₀) = p → |φ - φ₀| < ε → P (pol F (Real.pi / 4, φ)) := by
  have hπ := Real.pi_pos
  by_cases hp : ∃ φ₁, pol F (Real.pi / 4, φ₁) = p
  · obtain ⟨φ₁, rfl⟩ := hp
    have hc : Continuous fun φ : ℝ => pol F (Real.pi / 4, φ) :=
      (ConeRecut.continuous_pol F).comp (continuous_const.prodMk continuous_id)
    obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 (hc.continuousAt.eventually h)
    refine ⟨ε, hε, fun φ₀ φ h2 h3 => ?_⟩
    obtain ⟨-, n, hn⟩ := (ConeRecut.pol_eq_pol_iff F (v := (Real.pi / 4, φ₀)) (v' := (Real.pi / 4, φ₁))
      ⟨by positivity, by show Real.pi / 4 < Real.pi; linarith⟩ ⟨by positivity, by show Real.pi / 4 ≤ Real.pi; linarith⟩).1 h2
    simp only at hn
    have h4 := @h1 (φ - n * (2 * Real.pi)) (by
      rw [Real.dist_eq]; rwa [show φ - n * (2 * Real.pi) - φ₁ = φ - φ₀ by rw [hn]; ring])
    rwa [← ConeRecut.pol_add_int F _ _ n, sub_add_cancel] at h4
  · exact ⟨1, one_pos, fun φ₀ φ h2 => absurd ⟨φ₀, h2⟩ hp⟩

end Steps

/-! ## 3. The induction on the number of singular points of `H` -/

/-- **The induction**, over all `(M, A)`, on the number `n` of points of `H ∩ 𝒮`. Fix a regular photon `E a ∈ Z`. By `GX.HypFirstCone.first_cone` either the chart at
`E a` continues to an HS-map on all of `ℍ²_b`, and `GX.HypExpDisc.exp_disc` concludes; or there is a first cone point `x`. Then `A` is re-cut at `x` on an open
set `U ⊇ closure H` (`GX.HypFirstCone.IsFirstCone.exists_isConeRecut`), which keeps `D` onto (`GX.ConeRecutCircle.IsCircleRecut.exists_surjective`); `H` and `Z` are
the same sets and `x` is no longer singular. -/
theorem disc_aux (b : Bool) (n : ℕ) : ∀ {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M}
    {E : ℝ → M} {D : ℝ → ℝ}, IsSingularHSSurface M A → H ∈ A.hypRegions b → IsCompact (closure H) →
    AnglesLe A H → IsHypSidePair A Z H b E D → Function.Surjective D → (H ∩ A.sing).ncard = n →
    IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ A H Z E D hA hH hcpt hang hP hD hn
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨a, ha, -⟩ : ∃ a, E a ∉ A.sing ∧ E a ≠ E 0 := (hP.eventually_regular hA 0).exists
  have hz : E a ∈ closure H := IsCircleRecut.mem_closure_of_pair hP a
  obtain ⟨N, k, hk⟩ := hP.side a
  have hzp : E a ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha)
  obtain ⟨e, he, hae⟩ := A.exists_chart ha
  rcases first_cone hA hH hcpt hz hzp ha he hae with ⟨j, hj, -, hnear⟩ | ⟨c, j, X, x, h⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨-, -, -, h1, h2, h3⟩ := HypExpDisc.exp_disc hA hH hP hD hG ⟨a, W, k, hW, hWj⟩
    exact ⟨h1, h2, h3⟩
  obtain ⟨L, _, C, hC, hθ⟩ := hang x h.mem_sing
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece h.mem_hyp)
  obtain ⟨ε, hε, hwid⟩ := exists_width F (eventually_mem_Z hP he hae h.near)
  obtain ⟨φ₀, a', a₁, b₁, b', t₁, t₂, hφ, h1, h2, h3, h4, h5, h6, h7, h8, hj, hi, U, A', η, hR⟩ :=
    h.exists_isConeRecut hA hH hC hθ F hε
  have S : IsCircleRecut A Z H b x F C.coneAngle a' a₁ b₁ b' t₁ t₂ j U A' η :=
    ⟨hA, h.mem_hyp, hH, h.mem_sing.1, hθ, h1, h2.1.trans h2.2, h3, h5, h6, by linarith, h7, by linarith, hj, hi,
      fun φ hφ' => hwid φ₀ φ hφ (by rw [abs_lt]; constructor <;> linarith [hφ'.1, hφ'.2, h2.1, h2.2])
        ((ConeRecut.pol_mem_bdPiece_iff F h.mem_hyp (by positivity) (by linarith) φ).2 rfl), hR⟩
  obtain ⟨hHU, hH', E', D', -, hP', hD'⟩ := S.exists_surjective hP
  have hHU' : H ⊆ U := subset_closure.trans hHU
  have hoe : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have hcl : closure (Subtype.val ⁻¹' H : Set U) = Subtype.val ⁻¹' closure H :=
    (hoe.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val H).symm
  have himg : ∀ {T : Set M}, T ⊆ U → (Subtype.val '' (Subtype.val ⁻¹' T : Set U) : Set M) = T := fun {T} hT => by
    rw [image_preimage_eq_iff, Subtype.range_coe]; exact hT
  have hlinks : ∀ (z : U), z ∈ A'.sing → ∀ {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L),
      A.IsApexLink (z : M) C ↔ A'.IsApexLink z C := fun z hz L _ C => by
    obtain ⟨ψ, hs, hψ, hiso⟩ := hR.outside
    have hz' := hz
    rw [hR.sing_eq] at hz'
    have hzs : z ∈ ψ.source := by
      rw [hs]
      rintro (h1' | ⟨_, ⟨v, hv, rfl⟩, h1'⟩)
      · exact hz'.2 h1'
      · exact (hj.2 _ ⟨v, ⟨⟨hv.1.1, hv.1.2.trans h7⟩, Icc_subset_Ioo h1 h3 hv.2⟩, rfl⟩).1 (h1' ▸ hz'.1)
    have := ConeRecut.isApexLink_iff_of_isIso hiso hzs C
    rwa [hψ] at this
  have hsing : (Subtype.val '' ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing) : Set M) = (H ∩ A.sing) \ {x} := by
    rw [hR.sing_eq, ← preimage_inter, himg (inter_subset_left.trans hHU')]
    ext y; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  have hlt : ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing).ncard < n := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, hsing, ← hn]
    exact ncard_sdiff_singleton_lt_of_mem h.mem_sing (finite_sing hA hcpt)
  obtain ⟨⟨-, ⟨g⟩⟩, hfr, hcomp⟩ := ih _ hlt hR.isSingularHSSurface hH'
    (by rw [hcl]; exact hoe.isInducing.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hHU) |>.2 hcpt)
    (fun z hz => by
      have h9 : (z : M) ∈ H ∩ A.sing := ⟨hz.1, by have := hz.2; rw [hR.sing_eq] at this; exact this.1⟩
      obtain ⟨L, i, C, hC, hθ⟩ := hang z h9
      exact ⟨L, i, C, (hlinks z hz.2 C).1 hC, hθ⟩) hP' (hD' hD) rfl
  have hHo := hA.isOpen_of_mem_hypRegions hH
  refine ⟨⟨hHo, ⟨?_⟩⟩, ?_, ?_⟩
  · have g' : (Subtype.val ⁻¹' H : Set U) ≃ₜ (Subtype.val '' (Subtype.val ⁻¹' H : Set U) : Set M) :=
      hoe.toIsEmbedding.homeomorphImage _
    exact ((Homeomorph.setCongr (himg hHU')).symm.trans g'.symm).trans g
  · have h9 : (Subtype.val ⁻¹' frontier H : Set U) = Subtype.val ⁻¹' Z := by
      rw [← hfr, frontier, frontier, hcl, hHo.interior_eq, (hHo.preimage continuous_subtype_val).interior_eq]; rfl
    have hZ : Z ⊆ U := by
      rw [← hP.range]; rintro _ ⟨s, rfl⟩; exact hHU (IsCircleRecut.mem_closure_of_pair hP s)
    rw [← himg (frontier_subset_closure.trans hHU), h9, himg hZ]
  · refine (HyphypNonPositive.subset_hypCompletion H).antisymm' ?_
    rintro y (hy | ⟨hy, L, _, C, hC, hb⟩)
    · exact hy
    by_cases hyx : y = x
    · exact hyx ▸ h.mem_sing.1
    have hyU : y ∈ U := hHU hy
    have hys : (⟨y, hyU⟩ : U) ∈ A'.sing := by rw [hR.sing_eq]; exact ⟨hC.mem_sing, hyx⟩
    have : (⟨y, hyU⟩ : U) ∈ HyphypNonPositive.hypCompletion A' (Subtype.val ⁻¹' H) :=
      Or.inr ⟨by rw [hcl]; exact hy, L, inferInstance, C, (hlinks _ hys C).1 hC, hb⟩
    rw [hcomp] at this
    exact this

/-! ## 4. The theorems -/

section Main

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ}

/-- **(1) If the circle develops onto `ℝP̃¹` from the side of `H`, then `H` is an open disc, its frontier is the circle, and `H̄ = H`.** `A` a singular HS-surface
on `M`, `H` a hyperbolic region of sign `b` with compact closure, whose singular points have cone angles `≤ 2π`; `(E, D)` a hyperbolic-side pair for `Z`, `H`, `b`,
with `D` onto. Light-like points on `Z` are allowed. -/
theorem isOpenDisk_of_surjective (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : AnglesLe A H) (hP : IsHypSidePair A Z H b E D) (hD : Function.Surjective D) :
    IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H :=
  disc_aux b _ hA hH hcpt hang hP hD rfl

/-- **Two clauses that a hyperbolic-side pair implies**: `Z ⊆ closure H`, and `Z` contains a regular photon. -/
theorem clauses_of_pair (hA : IsSingularHSSurface M A) (hP : IsHypSidePair A Z H b E D) :
    Z ⊆ closure H ∧ ∃ z ∈ Z, z ∈ A.photonPart ∧ z ∉ A.sing := by
  refine ⟨?_, ?_⟩
  · rw [← hP.range]; rintro _ ⟨s, rfl⟩; exact IsCircleRecut.mem_closure_of_pair hP s
  · obtain ⟨a, ha, -⟩ := (hP.eventually_regular hA 0).exists
    obtain ⟨N, k, hk⟩ := hP.side a
    exact ⟨E a, hP.range ▸ mem_range_self a, AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha), ha⟩

/-- **(1) in the words of the roadmap**: with « `Z ⊆ closure H` contains a regular photon », two clauses which are not used (`clauses_of_pair`), and the cone angles
written out. -/
theorem roadmap_one (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : ∀ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.coneAngle ≤ 2 * Real.pi)
    (_ : Z ⊆ closure H) (_ : ∃ z ∈ Z, z ∈ A.photonPart ∧ z ∉ A.sing)
    (hP : IsHypSidePair A Z H b E D) (hD : Function.Surjective D) :
    IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H :=
  isOpenDisk_of_surjective hA hH hcpt hang hP hD

/-- **« Of degree `0` » from the side of `H`, light-like points on `Z` allowed.** If `H` or `H̄` is not homeomorphic to the plane, then for **every** hyperbolic-side
pair `(E, D)` for `Z`, `H`, `b`, `D` is not onto, and its holonomy, the `f ∈ G̃` with `D (s + 1) = f (D s)`, has a fixed point. That a pair exists is not claimed when
`Z` has a singular point. -/
theorem exists_fixed_of_pair (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : AnglesLe A H) (hP : IsHypSidePair A Z H b E D)
    (hnd : ¬ Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    ¬ Function.Surjective D ∧ ∃! f : GTilde, (∀ s, D (s + 1) = f (D s)) ∧ ∃ y, f y = y := by
  have hs : ¬ Function.Surjective D := fun hs => by
    obtain ⟨⟨-, h1⟩, -, h2⟩ := isOpenDisk_of_surjective hA hH hcpt hang hP hs
    rcases hnd with h | h
    · exact h h1
    · rw [h2] at h; exact h h1
  obtain ⟨f, hf, huniq⟩ := ConeRecutCircle.existsUnique_holonomy hA hP
  refine ⟨hs, f, ⟨hf, ?_⟩, fun f' hf' => huniq f' hf'.1⟩
  by_contra h
  exact hs ((surjective_iff_ne hP.contD (strictMono_or_strictAnti hP) hf).2 fun y hy => h ⟨y, hy⟩)

/-- **(2), the direct form.** `Z` a component of the photons, homeomorphic to the circle, without singular point, contained in `closure H`. If `Z` is not of degree `0`,
then `H` is an open disc, its frontier is `Z`, and `H̄ = H`. -/
theorem isOpenDisk_of_not_degreeZero (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : AnglesLe A H) {z₀ : M} (hz₀ : z₀ ∈ A.photonPart) (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing)
    (hZH : connectedComponentIn A.photonPart z₀ ⊆ closure H)
    (hdeg : ¬ AnnulusFullTurn.CircleOfDegreeZero A (connectedComponentIn A.photonPart z₀)) :
    IsOpenDisk H ∧ frontier H = connectedComponentIn A.photonPart z₀ ∧ HyphypNonPositive.hypCompletion A H = H := by
  obtain ⟨E, D, hdev⟩ := AnnulusFullTurn.exists_isDev (AnnulusFullTurn.isPhotonCircle hZ hns)
  rw [AnnulusFullTurn.circleOfDegreeZero_iff hdev, not_not] at hdeg
  exact isOpenDisk_of_surjective hA hH hcpt hang (HypExpDisc.isHypSidePair_of_isDev hA hH hz₀ hZ hns hZH hdev) hdeg

/-- **(2)** `Z` as in `isOpenDisk_of_not_degreeZero`. If `H` or `H̄` is not homeomorphic to the plane, then `Z` is of degree `0`. -/
theorem circleOfDegreeZero (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : AnglesLe A H) {z₀ : M} (hz₀ : z₀ ∈ A.photonPart) (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing)
    (hZH : connectedComponentIn A.photonPart z₀ ⊆ closure H)
    (hnd : ¬ Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    AnnulusFullTurn.CircleOfDegreeZero A (connectedComponentIn A.photonPart z₀) := by
  by_contra hdeg
  obtain ⟨⟨-, h1⟩, -, h2⟩ := isOpenDisk_of_not_degreeZero hA hH hcpt hang hz₀ hZ hns hZH hdeg
  rcases hnd with h | h
  · exact h h1
  · rw [h2] at h; exact h h1

/-- **(2) in the words of the roadmap**: `Z` a set, « a component of `A.photonPart` homeomorphic to `Circle`, without singular point, `Z ⊆ closure H` », and the
cone angles written out. -/
theorem roadmap_two (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H))
    (hang : ∀ x ∈ H ∩ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), A.IsApexLink x C ∧
      C.coneAngle ≤ 2 * Real.pi)
    (hZc : ∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀) (hZ : IsCircle Z) (hns : ∀ z ∈ Z, z ∉ A.sing)
    (hZH : Z ⊆ closure H)
    (hnd : ¬ Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∨
      ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    AnnulusFullTurn.CircleOfDegreeZero A Z := by
  obtain ⟨z₀, hz₀, rfl⟩ := hZc
  exact circleOfDegreeZero hA hH hcpt hang hz₀ hZ hns hZH hnd

/-- **(2) on a compact positive singular HS-surface**, in either convention: no hypothesis on the cone angles nor on `closure H` is left. The hypotheses are those of
l.1862 and l.1940–1942, « connected » and « causal » not used, and « `C` has no singular point » added. -/
theorem circleOfDegreeZero_of_isPositive [CompactSpace M] (hA : IsSingularHSSurface M A) (hpos : A.IsPositive ∨ A.IsPositiveGlue)
    (hH : H ∈ A.hypRegions b) (hZc : ∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀) (hZ : IsCircle Z)
    (hns : ∀ z ∈ Z, z ∉ A.sing) (hZH : Z ⊆ closure H)
    (hnd : ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2))) :
    AnnulusFullTurn.CircleOfDegreeZero A Z :=
  roadmap_two hA hH isClosed_closure.isCompact (anglesLe_of_isPositive hH hpos) hZc hZ hns hZH (Or.inr hnd)

/-- The `E` of a hyperbolic-side pair is a periodic covering of `Z`, if it has regular values. -/
theorem cover_of_pair [T2Space M] {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} (hP : IsHypSidePair A Z H b E D)
    (E' : ℝ → AnnulusFullTurn.regSet A Z) (hE' : ∀ s, ((E' s : A.regOpens) : M) = E s) : IsPeriodicCover E' := by
  have hc : Continuous E' := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (f := E) hP.contE fun s => ?_) (fun s => ?_) |>.congr fun s => ?_
    · rw [← hE']; exact (E' s).1.2
    · show E s ∈ Z; rw [← hP.range]; exact mem_range_self s
    · exact Subtype.ext (Subtype.ext (hE' s).symm)
  have hf : ∀ s t, E' s = E' t ↔ ∃ n : ℤ, s - t = n := fun s t => by
    rw [← hP.fiber, ← hE', ← hE']; exact ⟨fun h => by rw [h], fun h => Subtype.ext (Subtype.ext h)⟩
  have hq := RP1.isCoveringMap_proj.isQuotientMap RP1.proj_surjective
  have hp : ∀ s t, RP1.proj s = RP1.proj t ↔ E' s = E' t := fun s t => by
    rw [hf, RP1.proj_eq_proj_iff]
    exact ⟨fun ⟨n, h⟩ => ⟨n, by linarith⟩, fun ⟨n, h⟩ => ⟨n, by linarith⟩⟩
  let ψ : RP1 → AnnulusFullTurn.regSet A Z := fun x => E' (Function.surjInv RP1.proj_surjective x)
  have hψ : ∀ s, ψ (RP1.proj s) = E' s := fun s => (hp _ _).1 (Function.surjInv_eq RP1.proj_surjective _)
  have hψc : Continuous ψ := hq.continuous_iff.2 (hc.congr fun s => (hψ s).symm)
  have hψb : Function.Bijective ψ := by
    refine ⟨fun x y h => ?_, fun z => ?_⟩
    · obtain ⟨s, rfl⟩ := RP1.proj_surjective x
      obtain ⟨t, rfl⟩ := RP1.proj_surjective y
      rw [hψ, hψ] at h; exact (hp _ _).2 h
    · have : ((z : A.regOpens) : M) ∈ range E := hP.range ▸ z.2
      obtain ⟨s, hs⟩ := this
      exact ⟨RP1.proj s, (hψ s).trans (Subtype.ext (Subtype.ext ((hE' s).trans hs)))⟩
  let φ := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hψb) hψc
  have := isPeriodicCover_of_homeomorph φ.symm
  convert this using 1
  funext s; exact (hψ s).symm

/-- A hyperbolic-side pair of a circle of regular photons is a developing pair of the structure given by the charts of `A`. -/
theorem isDev_of_pair {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ}
    (hC : letI := A.regChartedSpace; haveI := A.hasGroupoid_reg; IsPhotonCircle (AnnulusFullTurn.regSet A Z))
    (hb : Z ⊆ A.regPiece (bdPiece b)) (hP : IsHypSidePair A Z H b E D)
    (E' : ℝ → AnnulusFullTurn.regSet A Z) (hE' : ∀ s, ((E' s : A.regOpens) : M) = E s)
    (hcov : IsPeriodicCover E') : AnnulusFullTurn.IsDev A Z E' D := by
  refine (AnnulusFullTurn.isDev_iff hC hb).2 ⟨hcov, hP.contD, fun e he a hae => ?_⟩
  rw [hE'] at hae
  obtain ⟨N, k, hk⟩ := hP.side a
  obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hae univ_mem
  refine ⟨G, ?_⟩
  filter_upwards [hk.eq, ((continuous_bdPt b).comp hP.contD).continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW)] with s h1 h2
  rw [hE', ← h1]
  exact (hG _ ⟨h2, bdPt_mem_closure b _⟩).2

/-- **For `Z` without singular point the two kinds of pairs are the same**: a pair is a developing pair of the `ℝP¹`-structure given by the charts of `A` along `Z`
(`GX.AnnulusFullTurn.IsDev`, l.1903–1905) if and only if it is a hyperbolic-side pair for `Z`, `H`, `b`. -/
theorem isDev_iff_isHypSidePair {H : Set M} {b : Bool} (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    {z₀ : M} (hz₀ : z₀ ∈ A.photonPart) (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing) (hZH : connectedComponentIn A.photonPart z₀ ⊆ closure H)
    {E : ℝ → AnnulusFullTurn.regSet A (connectedComponentIn A.photonPart z₀)} {D : ℝ → ℝ} :
    AnnulusFullTurn.IsDev A _ E D ↔
      IsHypSidePair A (connectedComponentIn A.photonPart z₀) H b (fun s => ((E s : A.regOpens) : M)) D := by
  haveI := hA.1.t2Space
  refine ⟨fun h => HypExpDisc.isHypSidePair_of_isDev hA hH hz₀ hZ hns hZH h, fun hP => ?_⟩
  refine isDev_of_pair (AnnulusFullTurn.isPhotonCircle hZ hns) (fun z hz => ?_) hP E (fun _ => rfl) (cover_of_pair hP E fun _ => rfl)
  obtain ⟨a, rfl⟩ : z ∈ range fun s => ((E s : A.regOpens) : M) := by rw [hP.range]; exact hz
  obtain ⟨N, k, hk⟩ := hP.side a
  exact hk.mem_regPiece (hns _ hz)

/-- **For a de Sitter region `T` adjacent to `H` along `Z`** (`GX.PosposBothAssembly.IsAdjacentAlong`), `M` compact, `closure T` without singular point, no closed causal
curve in `T`, cone angles of `H` `≤ 2π`: `H` is an open disc, its frontier is `Z`, and `H̄ = H`. -/
theorem isOpenDisk_of_adjacent [CompactSpace M] {T : Set M} (hA : IsSingularHSSurface M A) (hT : T ∈ A.dsRegions)
    (hTs : closure T ∩ A.sing = ∅) (hc : ¬ ∃ γ : ℝ → M, A.IsClosedCausalCurve γ ∧ range γ ⊆ T) (hH : H ∈ A.hypRegions b)
    (hang : AnglesLe A H) (hZ : IsAdjacentAlong A T H Z) :
    IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H := by
  have hdeg := (AnnulusFullTurn.not_degreeZero_of_adjacent hA hT hTs hc hZ).2
  obtain ⟨⟨z₀, hz₀, rfl⟩, hcirc, hsub⟩ := hZ
  exact isOpenDisk_of_not_degreeZero hA hH isClosed_closure.isCompact hang hz₀ hcirc
    (fun z hz hs => (hTs ▸ (⟨(hsub hz).1, hs⟩ : z ∈ closure T ∩ A.sing) : z ∈ (∅ : Set M))) (hsub.trans inter_subset_right) hdeg

end Main

/-! ## 5. Instances of (1): `HS²`, and the suspension of an elliptic circle -/

section InstancesOne

/-- **Instance `HS²` of (1)**, both signs: all the hypotheses at once, and the conclusion. -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let H := HS.piece 2 (hypPiece b)
    let Z := HS.piece 2 (bdPiece b)
    ∃ (E : ℝ → HS 2) (D : ℝ → ℝ), IsSingularHSSurface (HS 2) A ∧ H ∈ A.hypRegions b ∧ IsCompact (closure H) ∧ AnglesLe A H ∧
      IsHypSidePair A Z H b E D ∧ Function.Surjective D ∧
      IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H := by
  intro A H Z
  obtain ⟨hA, hH, hP, hD, -⟩ := HypExpDisc.instance_hs2 b
  have hang : AnglesLe A H := fun x hx => absurd hx.2 (notMem_empty x)
  exact ⟨_, _, hA, hH, isClosed_closure.isCompact, hang, hP, hD, isOpenDisk_of_surjective hA hH isClosed_closure.isCompact hang hP hD⟩

/-- `−X` is not in `ℍ²_b` for `X ∈ ℍ²_b`. -/
theorem neg_notMem {b : Bool} {X : HS 2} (hX : X ∈ HS.piece 2 (hypPiece b)) : -X ∉ HS.piece 2 (hypPiece b) := fun h => by
  cases b
  · have h3 := (show Causal.Flat.IsFutureTimelike _ from h).1
    have h4 := (show Causal.Flat.IsFutureTimelike _ from hX).1
    rw [coe_neg_sphere, neg_neg] at h3
    simp only [Prod.fst_neg] at h4
    linarith
  · have h3 := (show Causal.Flat.IsFutureTimelike _ from h).1
    have h4 := (show Causal.Flat.IsFutureTimelike _ from hX).1
    rw [coe_neg_sphere] at h3
    simp only [Prod.fst_neg] at h3
    linarith

/-- On the suspension of a circle over a time-like point, of cone angle `≤ 2π`, every region has cone angles `≤ 2π`. -/
theorem anglesLe_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) (hθ : C.coneAngle ≤ 2 * Real.pi)
    (H : Set (BiSusp L)) : AnglesLe Δ.suspStructure H := fun x hx => by
  haveI := C.nonempty
  have h1 : x ∈ BiSusp.poles L := hx.2
  rw [BiSusp.poles_eq] at h1
  rcases h1 with rfl | rfl
  · exact ⟨L, inferInstance, C, Δ.isApexLink_north, hθ⟩
  · exact ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, by rwa [C.coneAngle_antipode]⟩

/-- **Instance of (1) with a cone point**: the suspension of an elliptic circle, every cone angle `θ ∈ ]0, 2π]`, both signs. All the hypotheses at once, `H ∩ 𝒮` is
the one point `p̄`, and the conclusion. The induction makes one re-cut here. -/
theorem instance_cone (b : Bool) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 2 * Real.pi) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      haveI := C.nonempty
      C.coneAngle = θ ∧ ∃ (Z H : Set (BiSusp L)) (E : ℝ → BiSusp L) (D : ℝ → ℝ),
        IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ H ∈ Δ.suspStructure.hypRegions b ∧ IsCompact (closure H) ∧
        H ∩ Δ.suspStructure.sing = {BiSusp.north L} ∧ Δ.suspStructure.IsApexLink (BiSusp.north L) C ∧ AnglesLe Δ.suspStructure H ∧
        IsHypSidePair Δ.suspStructure Z H b E D ∧ Function.Surjective D ∧
        IsOpenDisk H ∧ frontier H = Z ∧ HyphypNonPositive.hypCompletion Δ.suspStructure H = H := by
  obtain ⟨X, hX⟩ := HS.piece_nonempty (d := 2) (by norm_num) (hypPiece b)
  obtain ⟨L, _, C, Δ, hpt, hca, F, j, Z, H, E, D, U, A', h, S, -, hc, hP, -, hD, -⟩ := instance_elliptic b hX hθ0 hθ
  haveI := C.nonempty
  have hang := anglesLe_susp Δ (hca.trans_le hθ) H
  have hs : H ∩ Δ.suspStructure.sing = {BiSusp.north L} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 ⟨S.mem_H, Δ.isApexLink_north.mem_sing⟩)
    have h1 : x ∈ BiSusp.poles L := hx.2
    rw [BiSusp.poles_eq] at h1
    refine h1.resolve_right ?_
    rintro rfl
    exact neg_notMem (hpt ▸ hX) ((exists_link S.mem_regions hx).2 L C.antipode Δ.isApexLink_south)
  exact ⟨L, inferInstance, C, Δ, hca, Z, H, E, D, S.isSurface, S.mem_regions, hc, hs, Δ.isApexLink_north, hang, hP, hD,
    isOpenDisk_of_surjective S.isSurface S.mem_regions hc hang hP hD⟩

end InstancesOne

/-! ## 6. Instances of the adjacent form -/

section InstancesAdjacent

/-- On a suspension over a time-like point, `ℍ²_b(𝔢(L))` is connected (in the proof: it is the set `GX.GammaLinkCircle.DevData.hypPart`). -/
theorem isConnected_hypPart_susp {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0) (b : Bool) : IsConnected (Δ.suspStructure.hypPart b) := by
  haveI := C.nonempty
  have hpole : ∀ {x : BiSusp L} {C' : GammaLinkCircle L}, Δ.suspStructure.IsApexLink x C' →
      Causal.Flat.minkQ (C'.pt : Causal.Minkowski 2) < 0 → (x ∈ Δ.suspStructure.hypPart b ↔ C'.pt ∈ HS.piece 2 (hypPiece b)) :=
    fun {x C'} hC' hq => by
      refine ⟨fun h => ?_, fun h => Or.inr ⟨L, inferInstance, C', hC', h⟩⟩
      obtain ⟨L', _, C'', h1, h2⟩ := h.resolve_left fun h => Δ.suspStructure.regPiece_subset_compl_sing _ h hC'.mem_sing
      rw [HS.mem_piece_iff_region] at h2 ⊢
      rw [← h2, hC'.region_eq h1 hq]
  have hq' : Causal.Flat.minkQ (C.antipode.pt : Causal.Minkowski 2) < 0 := by
    show Causal.Flat.minkQ ((-C.pt : HS 2) : Causal.Minkowski 2) < 0
    rwa [coe_neg_sphere, Causal.Flat.minkQ_neg]
  convert Δ.isConnected_hypPart_of_timelike hp b using 1
  ext x
  by_cases hx : x ∈ Δ.suspStructure.sing
  · have h1 : x ∈ BiSusp.poles L := hx
    rw [BiSusp.poles_eq] at h1
    rcases h1 with rfl | rfl
    · rw [hpole Δ.isApexLink_north hp, Δ.north_mem_hypPart_iff]
    · rw [hpole Δ.isApexLink_south hq', Δ.south_mem_hypPart_iff]; rfl
  · obtain ⟨χ, hχ, hxχ⟩ := Δ.suspStructure.exists_chart hx
    rw [Δ.mem_hypPart_iff_chart hχ hxχ]
    constructor
    · intro h
      exact (Δ.suspStructure.mem_regPiece_iff.1 (h.resolve_right fun h => hx (Δ.suspStructure.singPiece_subset_sing _ h))).2 χ hχ hxχ
    · exact fun h => Or.inl ⟨χ, hχ, hxχ, h⟩

/-- **Instance `HS²` of `isOpenDisk_of_adjacent`**, both signs: `T = dS²`, all the hypotheses at once. -/
theorem instance_hs2_adjacent (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    CompactSpace (HS 2) ∧ IsSingularHSSurface (HS 2) A ∧ HS.piece 2 .deSitter ∈ A.dsRegions ∧
      closure (HS.piece 2 .deSitter) ∩ A.sing = ∅ ∧
      (¬ ∃ γ : ℝ → HS 2, A.IsClosedCausalCurve γ ∧ range γ ⊆ HS.piece 2 .deSitter) ∧ HS.piece 2 (hypPiece b) ∈ A.hypRegions b ∧
      AnglesLe A (HS.piece 2 (hypPiece b)) ∧
      IsAdjacentAlong A (HS.piece 2 .deSitter) (HS.piece 2 (hypPiece b)) (HS.piece 2 (bdPiece b)) := by
  intro A
  obtain ⟨hK, hA, hT, hTs, hc, ⟨z₀, -, hz₀, hZ⟩, hcirc, -⟩ := AnnulusFullTurn.instance_hs2 b
  obtain ⟨-, -, -, hS⟩ := PhotonSides.hs2_sides b
  exact ⟨hK, hA, hT, hTs, hc, hS.mem_hyp, fun x hx => absurd hx.2 (notMem_empty x),
    ⟨z₀, AnnulusFullTurn.mem_photonPart_of_regPiece hz₀, hZ⟩, hcirc, subset_inter hS.closure_ds hS.closure_hyp⟩

/-- **Instance of `isOpenDisk_of_adjacent` with a cone point in `H`**: the suspension of an elliptic circle, every cone angle `θ ∈ ]0, 2π]`, both signs, all the
hypotheses at once. -/
theorem instance_cone_adjacent (b : Bool) {θ : ℝ} (hθ0 : 0 < θ) (hθ : θ ≤ 2 * Real.pi) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (T H Z : Set (BiSusp L)), C.coneAngle = θ ∧
      CompactSpace (BiSusp L) ∧ IsSingularHSSurface (BiSusp L) Δ.suspStructure ∧ T ∈ Δ.suspStructure.dsRegions ∧
      closure T ∩ Δ.suspStructure.sing = ∅ ∧
      (¬ ∃ γ : ℝ → BiSusp L, Δ.suspStructure.IsClosedCausalCurve γ ∧ range γ ⊆ T) ∧ H ∈ Δ.suspStructure.hypRegions b ∧
      (H ∩ Δ.suspStructure.sing).Nonempty ∧ AnglesLe Δ.suspStructure H ∧ IsAdjacentAlong Δ.suspStructure T H Z := by
  obtain ⟨L, _, C, Δ, hpt, hang, hA, hcpt, hsing, ⟨T, hT⟩, h⟩ := LeafEndsRegular.leaf_ends_elliptic hθ0
  haveI := hA.1.t2Space
  haveI := hcpt
  haveI := C.nonempty
  have hp : Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) < 0 := minkQ_lt_zero_of_mem_hypPiece (b := true) hpt
  have hq' : Causal.Flat.minkQ (C.antipode.pt : Causal.Minkowski 2) < 0 := by
    show Causal.Flat.minkQ ((-C.pt : HS 2) : Causal.Minkowski 2) < 0
    rwa [coe_neg_sphere, Causal.Flat.minkQ_neg]
  -- the singular points are not photons
  have hns : ∀ x ∈ Δ.suspStructure.photonPart, x ∉ Δ.suspStructure.sing := fun x hx hs => by
    have h1 := (SingularHSStructure.mem_photonPart_iff_of_mem_sing hs).1 hx
    rw [hsing] at hs
    rcases hs with rfl | rfl
    · exact hp.ne ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h1 L inferInstance C Δ.isApexLink_north))
    · exact hq'.ne ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h1 L inferInstance C.antipode Δ.isApexLink_south))
  obtain ⟨hTs, hc, -, h3⟩ := h T hT
  obtain ⟨p, hpT⟩ := (SingularHSStructure.isConnected_of_mem_dsRegions hT).nonempty
  obtain ⟨⟨z, hz, -⟩, z', hz', -⟩ := h3 1 (one_pow 2) p hpT
  obtain ⟨z₀, hz₀, hz₀b⟩ : ∃ z₀ ∈ frontier T, z₀ ∈ Δ.suspStructure.regPiece (bdPiece b) := by
    cases b
    · exact ⟨z', hz'.1, hz'.2⟩
    · exact ⟨z, hz.1, hz.2⟩
  have hP := AnnulusFullTurn.mem_photonPart_of_regPiece hz₀b
  have hcirc := AnnulusFullTurn.isCircle_component Δ hp hP hns
  obtain ⟨b', H, hS⟩ := AnnulusFullTurn.component_sides_regular hA hT hTs (frontier_subset_closure hz₀) hP
  obtain rfl := PhotonSides.bdPart_sign_unique hP (hS.sign (mem_connectedComponentIn hP)) (Or.inl hz₀b)
  -- `H` is the whole of `ℍ²_b`, so it contains the apex of its sign
  have hHe : H = Δ.suspStructure.hypPart b' := by
    obtain ⟨y, hy, rfl⟩ := hS.mem_hyp
    exact (isConnected_hypPart_susp Δ hp b').isPreconnected.connectedComponentIn hy
  have hne : (H ∩ Δ.suspStructure.sing).Nonempty := by
    rw [hHe]
    cases b'
    · refine ⟨BiSusp.south L, Or.inr ⟨L, inferInstance, C.antipode, Δ.isApexLink_south, ?_⟩, Δ.isApexLink_south.mem_sing⟩
      show C.antipode.pt ∈ HS.piece 2 .hypMinus
      rw [GammaLinkCircle.antipode_pt, HS.neg_mem_hypMinus_iff]; exact hpt
    · exact ⟨BiSusp.north L, Or.inr ⟨L, inferInstance, C, Δ.isApexLink_north, hpt⟩, Δ.isApexLink_north.mem_sing⟩
  exact ⟨L, inferInstance, C, Δ, T, H, _, hang, hcpt, hA, hT, hTs, hc, hS.mem_hyp, hne, anglesLe_susp Δ (hang.trans_le hθ) H,
    ⟨z₀, hP, rfl⟩, hcirc, subset_inter hS.closure_ds hS.closure_hyp⟩

end InstancesAdjacent

/-! ## 7. Instances of (2): the regular HS-torus, and the same with a regular point of `H` declared singular -/

section InstancesTwo

/-- **All the hypotheses of (2)**, for `Z` and `H`, with « `H` is not homeomorphic to the plane ». -/
structure HypothesesTwo {M : Type*} [TopologicalSpace M] (A : SingularHSStructure M) (H Z : Set M) (b : Bool) : Prop where
  surface : IsSingularHSSurface M A
  region : H ∈ A.hypRegions b
  compact : IsCompact (closure H)
  angles : AnglesLe A H
  component : ∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀
  circle : IsCircle Z
  regular : ∀ z ∈ Z, z ∉ A.sing
  subset : Z ⊆ closure H
  no_disc : ¬ Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin 2))

/-- **Instance of (2)**: the regular HS-torus, every `ζ > 0`, both signs: all the hypotheses at once, `H̄` is not homeomorphic to the plane either (the printed
hypothesis, l.1942), and the conclusion. There is no singular point. -/
theorem instance_torus {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let H := A.hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    HypothesesTwo A H Z b ∧ ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      AnnulusFullTurn.CircleOfDegreeZero A Z := by
  intro A H Z
  obtain ⟨hK, hA, -, -, -, ⟨z₀, -, hz₀, hZ⟩, hcirc, -⟩ := AnnulusFullTurn.no_ccc_needed_torus hζ b
  obtain ⟨-, hH, E, D, j, hP, -, -, -, -, -, hnd, -⟩ := HypExpDisc.onto_needed_torus hζ b
  haveI := hK
  have hs : ∀ x, x ∉ A.sing := fun x h => by rw [hsTorusQuotient_sing] at h; exact h
  have hnd' : ¬ Nonempty (H ≃ₜ EuclideanSpace ℝ (Fin 2)) := fun h => hnd ⟨hA.isOpen_of_mem_hypRegions hH, h⟩
  have h : HypothesesTwo A H Z b := ⟨hA, hH, isClosed_closure.isCompact, fun x hx => absurd hx.2 (hs x),
    ⟨z₀, AnnulusFullTurn.mem_photonPart_of_regPiece hz₀, hZ⟩, hcirc, fun z _ => hs z, (clauses_of_pair hA hP).1, hnd'⟩
  have hbar : HyphypNonPositive.hypCompletion A H = H :=
    HyphypNonPositive.hypCompletion_eq_self fun x _ L _ C hC => absurd hC.mem_sing (hs x)
  exact ⟨h, by rw [hbar]; exact hnd',
    roadmap_two h.surface h.region h.compact h.angles h.component h.circle h.regular h.subset (Or.inl h.no_disc)⟩

/-- **Instance of (2) with every printed hypothesis** (l.1862, l.1940–1942): the suspension of a BTZ-like circle, both signs. It is a closed connected causal singular HS-surface,
positive in both conventions; `H` is one of its hyperbolic regions, `Z` a circle of photons beside `H`, without singular point; `H̄` is not homeomorphic to the plane; and the
conclusion. No singular point is in `H`. -/
theorem instance_btz (ε : Bool) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData) (H Z : Set (BiSusp L)),
      C.HasType (GammaLinkCircle.btzType ε) ∧ HyphypNonPositive.IsClosedCausalHSSurface Δ.suspStructure ∧ Δ.suspStructure.IsPositive ∧
      Δ.suspStructure.IsPositiveGlue ∧ H ∈ Δ.suspStructure.hypRegions ε ∧ H ∩ Δ.suspStructure.sing = ∅ ∧
      (∃ z₀ ∈ Δ.suspStructure.photonPart, Z = connectedComponentIn Δ.suspStructure.photonPart z₀) ∧ IsCircle Z ∧
      (∀ z ∈ Z, z ∉ Δ.suspStructure.sing) ∧ Z ⊆ closure H ∧
      ¬ Nonempty (HyphypNonPositive.hypCompletion Δ.suspStructure H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      AnnulusFullTurn.CircleOfDegreeZero Δ.suspStructure Z := by
  obtain ⟨L, _, C, Δ, hC, -⟩ := HyphypNonPositive.exists_btz_hyphyp ε
  haveI := C.nonempty
  obtain ⟨h1, h2, T, H, Z, h, ⟨hreg, -⟩, -⟩ := HyphypNonPositive.btz_hyphyp Δ hC
  haveI := h.surface.compactSpace
  have hH : H ∈ Δ.suspStructure.hypRegions ε := by rw [hreg]; exact mem_singleton _
  have hty : C.HasType .btzPast ∨ C.HasType .btzFuture := GammaLinkCircle.hasType_btzType_or hC
  have hq : 0 < Causal.Flat.minkQ (C.pt : Causal.Minkowski 2) := (GammaLinkCircle.btz_data hty).1
  have hq' : 0 < Causal.Flat.minkQ (C.antipode.pt : Causal.Minkowski 2) := by
    show 0 < Causal.Flat.minkQ ((-C.pt : HS 2) : Causal.Minkowski 2)
    rwa [coe_neg_sphere, Causal.Flat.minkQ_neg]
  have hns : ∀ z ∈ Z, z ∉ Δ.suspStructure.sing := fun z hz hs => by
    obtain ⟨z₀, -, rfl⟩ := h.adjacent.component
    have h3 := (SingularHSStructure.mem_photonPart_iff_of_mem_sing hs).1 (connectedComponentIn_subset _ _ hz)
    have h4 : z ∈ BiSusp.poles L := hs
    rw [BiSusp.poles_eq] at h4
    rcases h4 with rfl | rfl
    · exact hq.ne' ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h3 L inferInstance C Δ.isApexLink_north))
    · exact hq'.ne' ((HS.minkQ_eq_zero_iff_mem_bd _).2 (h3 L inferInstance C.antipode Δ.isApexLink_south))
  have hHs : H ∩ Δ.suspStructure.sing = ∅ := subset_empty_iff.1 fun x hx => by
    have h3 := (exists_link hH hx).2
    have h4 : x ∈ BiSusp.poles L := hx.2
    rw [BiSusp.poles_eq] at h4
    rcases h4 with rfl | rfl
    · exact (hq.trans (minkQ_lt_zero_of_mem_hypPiece (h3 L C Δ.isApexLink_north))).false
    · exact (hq'.trans (minkQ_lt_zero_of_mem_hypPiece (h3 L C.antipode Δ.isApexLink_south))).false
  have hZH := h.adjacent.subset.trans inter_subset_right
  exact ⟨L, inferInstance, C, Δ, H, Z, hC, h.surface, h1, h2, hH, hHs, h.adjacent.component, h.adjacent.circle, hns, hZH,
    h.completion_not_disk, circleOfDegreeZero_of_isPositive h.surface.isSingularHSSurface (Or.inl h1) hH h.adjacent.component
      h.adjacent.circle hns hZH h.completion_not_disk⟩

/-! ### A regular point of `H` declared singular -/

section Declare

open GX.LeafExtended (declareAt declareAt_sing mem_atlas_declareAt)

variable {M : Type*} [TopologicalSpace M] [T1Space M] {A : SingularHSStructure M} {x : M}

/-- **A regular point declared singular has a regular link** (`GX.LeafExtended.exists_isApexLink_declareAt` is the case of a de Sitter point; the proof is the same). -/
theorem isApexLink_declareAt {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas) (hxe : x ∈ e.source) :
    (declareAt A x).IsApexLink x (GammaLinkCircle.regular (e x)) := by
  set p := e x with hp
  obtain ⟨Δ⟩ := (GammaLinkCircle.regular p).nonempty_devData
  haveI := (GammaLinkCircle.regular p).nonempty
  obtain ⟨F, hFn, hFs, hF⟩ := Δ.regular_susp
  set φ : OpenPartialHomeomorph M (BiSusp (Link p)) := (e.trans F.symm.toOpenPartialHomeomorph) with hφ
  have hφy : ∀ y, φ y = F.symm (e y) := fun _ => rfl
  have hφs : φ.source = e.source := by simp [φ]
  set O : Set M := e.source ∩ e ⁻¹' {-p}ᶜ with hO
  have hOo : IsOpen O := e.isOpen_inter_preimage isOpen_compl_singleton
  have hxO : x ∈ O := ⟨hxe, fun h => neg_ne_self_hs p (h.symm)⟩
  refine ⟨Δ, φ.restrOpen O hOo, ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source, hφs]; exact ⟨hxe, hxO⟩
  · intro y hy
    rw [OpenPartialHomeomorph.restrOpen_source, hφs] at hy
    show φ y ∈ BiSusp.poles (Link p) ↔ y ∈ A.sing ∪ {x}
    have hys : y ∉ A.sing := by
      have : y ∈ support A.atlas := mem_support.2 ⟨e, he, hy.1⟩
      rwa [A.support_eq] at this
    rw [BiSusp.poles_eq, hφy, mem_insert_iff, mem_singleton_iff, Homeomorph.symm_apply_eq, Homeomorph.symm_apply_eq, hFn, hFs]
    constructor
    · rintro (h | h)
      · exact Or.inr (e.injOn hy.1 hxe h)
      · exact absurd h hy.2.2
    · rintro (h | h)
      · exact absurd h hys
      · rw [mem_singleton_iff.1 h]; exact Or.inl rfl
  · intro y hy hys e₁ he₁ hye₁ χ hχ hyχ
    rw [OpenPartialHomeomorph.restrOpen_source, hφs] at hy
    obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he₁
    have hye₀ : y ∈ e₀.source := by rw [hes] at hye₁; exact hye₁.1
    obtain ⟨g₁, hg₁⟩ := hF χ hχ _ hyχ
    obtain ⟨g₂, hg₂⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e₀ he₀ e he) hye₀ hy.1
    have hc : ContinuousAt φ y := φ.continuousAt (by rw [hφs]; exact hy.1)
    refine ⟨g₁⁻¹ * g₂, ?_⟩
    filter_upwards [hc.eventually hg₁, hg₂] with u h1 h2
    show χ (φ u) = _
    rw [mul_smul, hee, ← h2, eq_inv_smul_iff, ← h1, hφy, Homeomorph.apply_symm_apply]
  · show BiSusp.ht (φ x) = 0
    have h : F.symm p = BiSusp.north (Link p) := (Homeomorph.symm_apply_eq F).2 hFn.symm
    rw [hφy, ← hp, h]
    exact BiSusp.ht_mk _ _

/-- **The parts do not change** when a regular point of `ℍ²±(Σ)` is declared singular. -/
theorem parts_declareAt (hs : A.sing = ∅) {c : Bool} (hx : x ∈ A.regPiece (hypPiece c)) :
    (∀ b, (declareAt A x).hypPart b = A.hypPart b) ∧ (declareAt A x).photonPart = A.photonPart := by
  have key : ∀ P, (declareAt A x).regPiece P ∪ (declareAt A x).singPiece P = A.regPiece P ∪ A.singPiece P := fun P => by
    obtain ⟨e, he, hxe, hc⟩ := id hx
    have hl := isApexLink_declareAt he hxe
    have h0 : A.singPiece P = ∅ := subset_empty_iff.1 (hs ▸ A.singPiece_subset_sing P)
    rw [h0, union_empty]
    ext y
    constructor
    · rintro (⟨e₁, he₁, hy, hd⟩ | ⟨L, _, C, hC, hd⟩)
      · obtain ⟨e₀, he₀, hee, hes⟩ := mem_atlas_declareAt he₁
        rw [hes] at hy
        exact ⟨e₀, he₀, hy.1, by rwa [← hee]⟩
      · have hy := hC.mem_sing
        rw [declareAt_sing, hs, empty_union, mem_singleton_iff] at hy
        subst hy
        refine ⟨e, he, hxe, ?_⟩
        rw [HS.mem_piece_iff_region] at hd ⊢
        rw [← hd, hl.region_eq hC (minkQ_lt_zero_of_mem_hypPiece hc)]; rfl
    · rintro ⟨e₀, he₀, hy, hd⟩
      by_cases hyx : y = x
      · subst hyx
        exact Or.inr ⟨_, inferInstance, _, isApexLink_declareAt he₀ hy, hd⟩
      · exact Or.inl ⟨_, ⟨e₀, he₀, rfl⟩, by
          rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨hy, hyx⟩, hd⟩
  have h1 : ∀ b, (declareAt A x).hypPart b = A.hypPart b := fun b => key _
  have h2 : (declareAt A x).dsPart = A.dsPart := key .deSitter
  exact ⟨h1, by rw [SingularHSStructure.photonPart, SingularHSStructure.photonPart, h1, h1, h2]⟩

/-- **The hypotheses of (2) are kept** when a regular point of `H` is declared singular; its link is regular, of cone angle `2π`. -/
theorem HypothesesTwo.declareAt {H Z : Set M} {b : Bool} (h : HypothesesTwo A H Z b) (hs : A.sing = ∅) (hx : x ∈ H) :
    HypothesesTwo (declareAt A x) H Z b := by
  haveI := h.surface.1.t2Space
  have hxr : x ∈ A.regPiece (hypPiece b) := (PhotonSides.hypRegions_subset h.region hx).resolve_right
    fun h' => notMem_empty x (hs ▸ A.singPiece_subset_sing _ h')
  obtain ⟨h1, h2⟩ := parts_declareAt hs hxr
  have hsing : (LeafExtended.declareAt A x).sing = {x} := by rw [declareAt_sing, hs, empty_union]
  obtain ⟨e, he, hxe, -⟩ := id hxr
  have hl := isApexLink_declareAt he hxe
  refine ⟨⟨h.surface.1, ?_, fun y hy => ?_⟩, ?_, h.compact, fun y hy => ?_, ?_, h.circle, fun z hz hzs => ?_, h.subset, h.no_disc⟩
  · rw [hsing]; infer_instance
  · rw [hsing, mem_singleton_iff] at hy
    subst hy
    obtain ⟨Δ, φ, h3, h4, -⟩ := hl
    exact ⟨_, inferInstance, _, Δ, φ, h3, h4⟩
  · obtain ⟨y, hy, rfl⟩ := h.region
    exact ⟨y, by rw [h1]; exact hy, by rw [h1]⟩
  · have hy' := hy.2
    rw [hsing, mem_singleton_iff] at hy'
    subst hy'
    exact ⟨_, inferInstance, _, hl, (GammaLinkCircle.coneAngle_regular _).le⟩
  · rw [h2]; exact h.component
  · rw [hsing, mem_singleton_iff] at hzs
    subst hzs
    obtain ⟨z₀, -, rfl⟩ := h.component
    exact (connectedComponentIn_subset _ _ hz) (by
      cases b
      · exact Or.inl (Or.inr (Or.inl hxr))
      · exact Or.inl (Or.inl (Or.inl hxr)))

end Declare

/-- **Instance of (2) with a singular point in `H`**: the regular HS-torus with any one point `x` of `H` declared singular, every `ζ > 0`, both signs. All the hypotheses
at once, `H ∩ 𝒮 = {x}`, `H̄` is not homeomorphic to the plane, and the conclusion. The link of `x` is regular, so its cone angle is `2π`: this is not a
cone point in the usual sense. -/
theorem instance_torus_declared {ζ : ℝ} (hζ : 0 < ζ) (b : Bool) {x : Orbits (Multiplicative ℤ) (HSTorus ζ)} (hx : x ∈ (hsTorusQuotient hζ).hypPart b) :
    haveI := t2Space_hsTorusOrbits hζ
    let A := LeafExtended.declareAt (hsTorusQuotient hζ) x
    let H := (hsTorusQuotient hζ).hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    HypothesesTwo A H Z b ∧ H ∩ A.sing = {x} ∧ ¬ Nonempty (HyphypNonPositive.hypCompletion A H ≃ₜ EuclideanSpace ℝ (Fin 2)) ∧
      AnnulusFullTurn.CircleOfDegreeZero A Z := by
  haveI := t2Space_hsTorusOrbits hζ
  intro A H Z
  have h := (instance_torus hζ b).1.declareAt (hsTorusQuotient_sing hζ) hx
  have hsing : A.sing = {x} := by
    show (hsTorusQuotient hζ).sing ∪ {x} = {x}
    rw [hsTorusQuotient_sing, empty_union]
  have hbar : HyphypNonPositive.hypCompletion A H = H := by
    refine (HyphypNonPositive.subset_hypCompletion H).antisymm' ?_
    rintro y (hy | ⟨-, L, _, C, hC, -⟩)
    · exact hy
    · have := hC.mem_sing
      rw [hsing, mem_singleton_iff] at this
      exact this ▸ hx
  exact ⟨h, by rw [hsing]; exact inter_eq_right.2 (singleton_subset_iff.2 hx), by rw [hbar]; exact h.no_disc,
    roadmap_two h.surface h.region h.compact h.angles h.component h.circle h.regular h.subset (Or.inl h.no_disc)⟩

end InstancesTwo

end GX.HypDegreeZero
