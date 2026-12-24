import GX.BBS.HSRegionFrontier
import GX.BBS.HSTorusSwap
import GX.BBS.HSPosposClosedLeaves

/-!
# The regular HS-torus of `bbsrem:pospos`: four circles of photons, two de Sitter regions isometric to `T′ = W/⟨γ₀⟩`, and the leaf of `𝓕₁` from a photon of the past circle to one of the future circle

Research target `T-bbs-pospos-single-completed`, part (A) (`roadmap/roadmap.toml`;
`papers/bbs/NOTES-3+1.md` N63 § 2), on `GX.hsTorusQuotient hζ` (`GX.BBS.HSTorusModel`), the surface
of record for the first sentences of `bbsrem:pospos` (`papers/bbs/legacy/labeled/colI_v1.tex`
l.2160–2172).
**No label is marked**: the remark goes on with the surgery (l.2167–2171), which is not here.
0 `sorry`, standard axioms only.

> consider a regular HS-surface made of one annular past hyperbolic region connected to one annular
> future hyperbolic region by two de Sitter regions isometric to the region
> $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}.
> Pick up a photon $x$ in the past boundary of one of these de Sitter components $T$, and let $L$ be
> the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in the future to a
> point $y$ in the future boundary component. (l.2162–2166)
>
> the open domain $W$ in $\R\PP^1 \times \R\PP^1 \setminus \kD$ comprising points with first
> component in the interval $I$, \textit{i.e.} the region in $\dS^2$ bounded by two
> $\gamma_{0}$-invariant isotropic geodesics. Hence $T'$ is isometric to the quotient of $W$ by
> $\gamma_{0}$ (l.2110–2112)

## Main declarations (namespace `GX.TorusAdjacent`)

Signs: `i = true` is `X > 0` (`D_I = dsReg ζ true`), `i = false` is `X < 0` (`D_J`), `X = hsTorusX`;
`b = true` is `∂ℍ²₊` (future), `b = false` is `∂ℍ²₋` (past).

* **(1) The photons.** `photonCircle ζ i b`: the classes of the photons of `∂ℍ²_b` with `X` of sign
  `i`. The photon part is their union (`mem_photonPart_iff`); each is homeomorphic to `Circle`
  (`nonempty_circleHomeo`: `ℝ/2ζℤ` wound by `GX.PosposBothRegions.photonPt`, and the involution
  `GX.TorusSwap.swap`); they are the connected components, exactly four (`components_eq`).
* **(2) Adjacency** (`isAdjacentAlong`): each de Sitter region is adjacent (DEC-314 (a)) to the
  hyperbolic region of each sign `b` along `photonCircle ζ i b`; `frontier_dsReg`: the frontier of
  `dsReg ζ i` is exactly the union of its past and its future circle. `connectedSpace_torus`.
* **(3) `T′ = W/⟨γ₀⟩`.** `γ₀ = B_ζ = HS.boost 1 ζ`; its fixed points on `∂ℍ²₊ ≅ ℝP¹` are `n₊`,
  `n₋` (`boost_fixed_iff`); `arcI` is the component of `[1 : 0]` in the complement of these two
  points; `domW` is the set of the points of `dS² ≅ ℝP¹ × ℝP¹ ∖ 𝔇` (`GX.dsLabelHomeo`) with first
  component in `arcI`; `mem_domW`: `domW = {σ ∈ dS² | 0 < X(σ)}`; `domW_eq_component`: `domW` is a
  component of `dS²` minus the two `γ₀`-invariant leaves over `n₊`, `n₋`. `tPrime hζ` is the
  quotient of record (DEC-281) of `domW` by the powers of `γ₀`. `isIso_tPrimeHomeo`: `[σ] ↦ [σ]`
  is an HS-isomorphism of `tPrime hζ` onto `D_I` with the restricted structure;
  `isIso_tPrimeHomeoJ`: the same onto `D_J`, after the involution.
* **(4) The leaf** (l.2165–2166). `closure_leafT`: for `X(u₀) ≠ 0` the closure of the image `leafT
  ζ u₀` of `leafOver 1 u₀` is `leafT ζ u₀ ∪ {[−u₀], [u₀]}`; `leafT_eq_isoFolLeaf`: `leafT ζ u₀` is
  a leaf of the `(−1)`-isotropic foliation. `leaf_from_past_photon`: from every photon `x` of the
  past circle of a region starts a leaf `L` of that region, with `closure L = L ∪ {x, y}`, `y` on
  the future circle of the same region; it is the only leaf of `𝓕₁` which accumulates at `x`
  (`eq_leafT_of_mem_closure`), and it is run by a future curve tending to `x` in the past and to
  `y` in the future.
  `closure_leafT_eq_K`: `closure (leafT ζ u₀)` is the closed leaf `GX.PosposGlue.K ζ u₀` along which
  the surgery cuts (« Cut along $L$ », l.2167).
* **(5) The closed leaves of `𝓕₂` before the surgery** (l.2127–2128, l.2168–2170).
  `isoFolLeaf_loops`: the closed curves of `GX.hsTorusQuotient_spec`, `loopE ζ i` and `loopE' ζ i`
  in the region of sign `i`, are leaves of the `1`-isotropic foliation; `compactLeaves_torus`,
  `encard_compactLeaves_torus`: they are the compact leaves of that region, exactly two, disjoint.
* **General**: `frontier_eq`, `connectedSpace_of_circles`, `mem_photonPart_iff_regPiece`.
* **Assembly** `RegularTorus`, `regularTorus` (every `ζ > 0`); **instance** `torus_one_instance`.

## Hypothesis checklist

| l.2162–2166 / roadmap (A) | here |
|---|---|
| « a regular HS-surface » | ✓ `sing = ∅`, compact, Hausdorff, connected |
| « one annular past […] one annular future hyperbolic region » | ✓ fields `hypRegions_eq`, `hypAnnulus` (from `GX.BBS.HSTorusAnnuli`) |
| « connected to […] by two de Sitter regions » | ✓ `dsRegions_eq`, `isAdjacentAlong` for each region and each sign |
| four components of the photon part, each `≃ₜ Circle` | ✓ `components_eq`, `nonempty_circleHomeo` |
| « isometric to the region `T′ = W/⟨γ₀⟩` » | ✓ `isIso_tPrimeHomeo`, `isIso_tPrimeHomeoJ`, for `γ₀ = B_ζ` (SCOPE (a)) |
| « Pick up a photon `x` in the past boundary of one of these de Sitter components » | ✓ every `x ∈ photonCircle ζ i false`, either region |
| « the leaf of `𝓕₁` accumulating in the past to `x` […] in the future to a point `y` in the future boundary component » | ✓ `leaf_from_past_photon` |
| « Cut along `L` » (l.2167) | ✓ `closure_leafT_eq_K`: the set `K` of the gluing of record is `closure L` |
| « still admits two CCC, leaves of the foliation `𝓕₂` », « the closed leaves of `𝓕₂` in `T` » (l.2169–2170) | ✓ before the surgery: `compactLeaves_torus`, two in each region (after it: `PosposSingleAssembly`) |
| `ζ` | ✓ every `ζ > 0`; instance `ζ = 1` |

## SCOPE (disclosed)

* **(a) `γ₀` and `I`.** In the proof of `bbsprop:hyphyp`, `γ₀` is a hyperbolic element and `I` an
  interval of `ℝP¹` without fixed point of `γ₀` (l.2099–2100). Here `γ₀` is the boost `B_ζ`, `ζ >
  0`, and `I` the arc between its two fixed points which contains `[1 : 0]`; `D_J` is `W` over the
  other arc, and is isometric to the same `T′` by `GX.TorusSwap.isIso_swapRegion`. That a
  hyperbolic element of `SO₀(1,2)` is conjugate to some `B_ζ` is not stated here; every
  hyperbolic `γ₀` and both intervals are treated in `GX.BBS.HSModelGamma` (`GX.ModelGamma.model_gamma`);
  `GX.PSL2.IsHyperbolic.exists_conj_slDiag` is the normal form in `PSL(2,ℝ)`.
* **(b) Readings.** As `GX.BBS.HSTorusModel` SCOPE (a): `𝓕₁` is the foliation whose leaves are the
  fibres of `ι₁` (`GX.leafOver 1`), those which « accumulate[…] at a unique point in $C$ »
  (l.2103–2104); in the library's `isoFolLeaf ε` it is `ε = −1`. « Isometric » is « HS-isomorphic »
  (`IsIso`): the charts correspond up to `SO₀(1,2)`. « Consider a regular HS-surface » (l.2162) is
  read as the choice of one, `hsTorusQuotient hζ`. That every surface made of such regions is
  isomorphic to it is not claimed: composing one gluing along a circle of photons with a boost
  `B_a` should give others. « Closed leaf » (l.2170) is read « compact leaf », as in l.2127–2128,
  and `𝓕₂` is `ε = 1`.
* **(c)** The « boundary » of a de Sitter region is its frontier in the surface.
* **(d) Not here.** The surgery (l.2167–2171).
* **(e) Nothing printed is asserted or refuted.**

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`;
`AddCircle.homeomorphCircle`, `Equiv.toHomeomorphOfContinuousOpen`; builds on the strict
`GX.BBS.HSRegionFrontier`, `GX.BBS.HSTorusSwap`, `GX.BBS.HSPosposClosedLeaves` (and through
them `GX.BBS.HSPosposBothAssembly`,
`GX.BBS.HSTorusAnnuli`, `GX.BBS.HSTorusModel`, `GX.BBS.HSQuotient`, `GX.BBS.HSLabelPair`);
lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology TopologicalSpace

namespace GX


namespace TorusAdjacent

open GX.PosposBothAssembly GX.PosposGlue GX.TorusSwap
open GX.PosposLeaf (bdPlus_mem_closedDS)
open GX.PosposBothRegions (photonPt photonPt_true_mem photonPt_mem_closedDS hsTorusX_photonPt_pos
  hsTorusF_photonPt photonPt_mem_omega)

/-! ## 1. Three facts on regions bounded by circles of photons -/

section General

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M}

/-- **The frontier of a de Sitter region** `T i` is `Z i false ∪ Z i true`, when the de Sitter part
is the disjoint union of two open sets `T true`, `T false`, the photon part is the union of the four
sets `Z i b`, `Z i b ⊆ closure (T i) ∩ W i`, and `W i` is an open set disjoint from `T (!i)`. -/
theorem frontier_eq {T : Bool → Set M} {Z : Bool → Bool → Set M} {W : Bool → Set M}
    (hds : ∀ i, A.dsPart = T i ∪ T (!i)) (ho : ∀ i, IsOpen (T i)) (hd : ∀ i, Disjoint (T i) (T !i))
    (hW : ∀ i, IsOpen (W i)) (hWT : ∀ i, Disjoint (T i) (W !i))
    (hZW : ∀ i b, Z i b ⊆ W i) (hZT : ∀ i b, Z i b ⊆ closure (T i))
    (hP : ∀ x, x ∈ A.photonPart ↔ ∃ i b, x ∈ Z i b) (i : Bool) :
    frontier (T i) = Z i false ∪ Z i true := by
  have hTds : ∀ i, T i ⊆ A.dsPart := fun i => by rw [hds i]; exact subset_union_left
  have hTP : ∀ i x, x ∈ A.photonPart → x ∉ T i := fun i x hx h => hx (Or.inr (hTds i h))
  rw [(ho i).frontier_eq]
  apply subset_antisymm
  · rintro x ⟨hx, hxT⟩
    have hxP : x ∈ A.photonPart := by
      rcases A.mem_parts x with h | h | h | h
      · exact (Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart true).symm.mono_left
          (hTds i)).closure_left (A.isOpen_hypPart true)) hx h).elim
      · exact (Set.disjoint_left.1 (((A.disjoint_hypPart_dsPart false).symm.mono_left
          (hTds i)).closure_left (A.isOpen_hypPart false)) hx h).elim
      · rw [hds i] at h
        exact (h.elim hxT fun h => Set.disjoint_left.1 ((hd i).closure_left (ho _)) hx h).elim
      · exact h
    obtain ⟨j, b, hz⟩ := (hP x).1 hxP
    by_cases hj : j = i
    · subst hj
      cases b
      · exact Or.inl hz
      · exact Or.inr hz
    · rw [Bool.eq_not_of_ne hj] at hz
      exact (Set.disjoint_left.1 ((hWT i).closure_left (hW _)) hx (hZW _ b hz)).elim
  · rintro x (h | h)
    · exact ⟨hZT i _ h, hTP i x ((hP x).2 ⟨_, _, h⟩)⟩
    · exact ⟨hZT i _ h, hTP i x ((hP x).2 ⟨_, _, h⟩)⟩

/-- **Connectedness**: two connected de Sitter pieces `T i` and a connected hyperbolic part of each
sign, with `Z i b ≠ ∅` in the closures of `T i` and of `ℍ²_b`, and the photons in the `Z i b`. -/
theorem connectedSpace_of_circles {T : Bool → Set M} {Z : Bool → Bool → Set M}
    (hds : A.dsPart = T true ∪ T false) (hT : ∀ i, IsPreconnected (T i))
    (hH : ∀ b, IsPreconnected (A.hypPart b)) (hne : ∀ i b, (Z i b).Nonempty)
    (hZ : ∀ i b, Z i b ⊆ closure (T i) ∩ closure (A.hypPart b))
    (hP : ∀ x, x ∈ A.photonPart ↔ ∃ i b, x ∈ Z i b) : ConnectedSpace M := by
  choose z hz using hne
  have h1 := (hT true).closure.union _ (hZ _ _ (hz true true)).1 (hZ _ _ (hz true true)).2
    (hH true).closure
  have h2 := (hT false).closure.union _ (hZ _ _ (hz false false)).1 (hZ _ _ (hz false false)).2
    (hH false).closure
  have h3 := h1.union (z true false) (mem_union_left _ (hZ _ _ (hz true false)).1)
    (mem_union_right _ (hZ _ _ (hz true false)).2) h2
  have hu : closure (T true) ∪ closure (A.hypPart true) ∪
      (closure (T false) ∪ closure (A.hypPart false)) = univ := by
    refine eq_univ_of_forall fun x => ?_
    rcases A.mem_parts x with h | h | h | h
    · exact Or.inl (Or.inr (subset_closure h))
    · exact Or.inr (Or.inr (subset_closure h))
    · rw [hds] at h
      exact h.imp (fun h => Or.inl (subset_closure h)) fun h => Or.inl (subset_closure h)
    · obtain ⟨i, b, h⟩ := (hP x).1 h
      cases i
      · exact Or.inr (Or.inl (hZ _ _ h).1)
      · exact Or.inl (Or.inl (hZ _ _ h).1)
  rw [hu] at h3
  exact connectedSpace_iff_univ.2 ⟨⟨z true true, trivial⟩, h3⟩

/-- On a structure without singular point the photon part is the union of the two photon pieces. -/
theorem mem_photonPart_iff_regPiece {x : M} (hx : x ∉ A.sing) :
    x ∈ A.photonPart ↔ ∃ b, x ∈ A.regPiece (bdPiece b) := by
  constructor
  · intro h
    obtain ⟨e, he, hxe⟩ := A.exists_chart hx
    rcases (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hx).1 h e he hxe with h | h
    · exact ⟨true, e, he, hxe, h⟩
    · exact ⟨false, e, he, hxe, h⟩
  · rintro ⟨b, h⟩
    refine (SingularHSStructure.mem_photonPart_iff_of_notMem_sing hx).2 fun e he hxe => ?_
    have := (SingularHSStructure.mem_regPiece_iff.1 h).2 e he hxe
    cases b
    · exact Or.inr this
    · exact Or.inl this

end General

/-! ## 2. The four circles of photons of the torus -/

section Circles

variable {ζ : ℝ}

/-- **The photons of the torus over the sign `i` of `X` and the sign `b` of `∂ℍ²_b`.** -/
def photonCircle (ζ : ℝ) (i b : Bool) : Set (Tor ζ) :=
  orbitMk (Multiplicative ℤ) ''
    {x : HSTorus ζ | x.val ∈ HS.piece 2 (bdPiece b) ∧ 0 < hsTorusSgn i * hsTorusX x.val}

/-- The de Sitter region of the torus over the sign `i` of `X`: `D_I` (`true`), `D_J` (`false`). -/
def dsReg (ζ : ℝ) (i : Bool) : Set (Tor ζ) := orbitMk (Multiplicative ℤ) '' hsTorusDS ζ i

theorem dsReg_true : dsReg ζ true = orbitMk (Multiplicative ℤ) '' hsTorusWI ζ := by
  rw [dsReg, hsTorusDS_true]

theorem dsReg_false : dsReg ζ false = orbitMk (Multiplicative ℤ) '' hsTorusWJ ζ := by
  rw [dsReg, hsTorusDS_false]

/-- The classes of the points with `X` of sign `i`. -/
def sideX (ζ : ℝ) (i : Bool) : Set (Tor ζ) :=
  orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | 0 < hsTorusSgn i * hsTorusX x.val}

theorem isOpen_sideX (i : Bool) : IsOpen (sideX ζ i) :=
  isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _
    (isOpen_lt continuous_const
      (continuous_const.mul (continuous_hsTorusX.comp HSTorus.continuous_val)))

theorem hsTorusSgn_not (i : Bool) : hsTorusSgn (!i) = -hsTorusSgn i := by
  cases i <;> simp [hsTorusSgn]

/-- A class with a representative in `dS² ∪ ∂ℍ²±` is not on both sides of `X = 0`. -/
theorem notMem_sideX {i : Bool} {x : HSTorus ζ} (hx : x.val ∈ HS.closedDS)
    (hX : 0 < hsTorusSgn i * hsTorusX x.val) :
    orbitMk (Multiplicative ℤ) x ∉ sideX ζ (!i) := by
  rintro ⟨y, hy, hyx⟩
  obtain ⟨c, hc, hcX⟩ := PosposCausal.hsTorusX_of_orbitMk_eq hyx.symm hx
  have hy' : 0 < hsTorusSgn (!i) * hsTorusX y.val := hy
  rw [hcX, hsTorusSgn_not] at hy'
  nlinarith

theorem mem_closedDS_of_bdPiece {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (bdPiece b)) :
    σ ∈ HS.closedDS := HS.mem_closedDS_iff.2 (by
  cases b
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h))

/-- `B_ζ` moves `photonPt s b` to `photonPt (s + 2ζ) b`. -/
theorem smul_photonPt (a s : ℝ) (b : Bool) :
    HS.boost (1 : Fin 2) a • photonPt s b = photonPt (s + 2 * a) b := by
  have h : HS.boost (1 : Fin 2) a • photonPt s true = photonPt (s + 2 * a) true := by
    show HS.boost (1 : Fin 2) a • HS.boost (1 : Fin 2) (s / 2) • (baseU : HS 2) =
      HS.boost (1 : Fin 2) ((s + 2 * a) / 2) • (baseU : HS 2)
    rw [← mul_smul, ← boost_one_add]
    congr 2; ring
  cases b
  · show HS.boost (1 : Fin 2) a • (-photonPt s true) = -photonPt (s + 2 * a) true
    rw [hs_smul_neg, h]
  · exact h

/-- The arc of photons of sign `b`, `X > 0`, wound on `ℝ/2ζℤ`. -/
def circMap (ζ : ℝ) (b : Bool) : AddCircle (2 * ζ) → Tor ζ :=
  Function.Periodic.lift (f := fun s : ℝ => orbitMk (Multiplicative ℤ) (phT ζ s b)) fun s => by
    have h : phT ζ (s + 2 * ζ) b = Multiplicative.ofAdd (1 : ℤ) • phT ζ s b := by
      refine HSTorus.ext ?_
      rw [HSTorus.val_smul, toAdd_ofAdd, Int.cast_one, one_mul]
      exact (smul_photonPt ζ s b).symm
    show orbitMk _ (phT ζ (s + 2 * ζ) b) = _
    rw [h, orbitMk_smul]

theorem circMap_coe (b : Bool) (s : ℝ) :
    circMap ζ b (s : AddCircle (2 * ζ)) = orbitMk (Multiplicative ℤ) (phT ζ s b) := rfl

theorem continuous_circMap (b : Bool) : Continuous (circMap ζ b) :=
  continuous_quot_lift _ (continuous_quot_mk.comp (isEmbedding_phT b).continuous)

theorem injective_circMap (b : Bool) : Function.Injective (circMap ζ b) := by
  intro x y
  induction x using QuotientAddGroup.induction_on with | _ s =>
  induction y using QuotientAddGroup.induction_on with | _ t =>
  intro h
  obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq
    (show orbitMk (Multiplicative ℤ) (phT ζ s b) = orbitMk _ (phT ζ t b) from h)
  have h1 := HSTorus.logF_smul n (phT ζ s b)
  rw [hn, logF_phT, logF_phT] at h1
  have h2 : t - s = n.toAdd • (2 * ζ) := by rw [zsmul_eq_mul]; linarith
  have h3 : ((t - s : ℝ) : AddCircle (2 * ζ)) = 0 :=
    (AddCircle.coe_eq_zero_iff _).2 ⟨n.toAdd, h2.symm⟩
  rw [AddCircle.coe_sub, sub_eq_zero] at h3
  exact h3.symm

theorem range_circMap (b : Bool) : range (circMap ζ b) = photonCircle ζ true b := by
  apply subset_antisymm
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with | _ s =>
    refine ⟨phT ζ s b, ⟨photonPt_mem' s b, ?_⟩, rfl⟩
    show 0 < hsTorusSgn true * hsTorusX (photonPt s b)
    simpa [hsTorusSgn] using hsTorusX_photonPt_pos s b
  · rintro _ ⟨x, ⟨hx, hX⟩, rfl⟩
    refine ⟨(HSTorus.logF x : AddCircle (2 * ζ)), ?_⟩
    rw [circMap_coe]
    exact congrArg _ (HSTorus.ext (eq_photonPt hx (by simpa [hsTorusSgn] using hX)).symm)

theorem swap_image_photonCircle (i b : Bool) :
    swap '' photonCircle ζ i b = photonCircle ζ (!i) b :=
  swap_image_orbitMk fun x => by
    show ((swapT x).val ∈ _ ∧ _) ↔ _
    rw [hsTorusX_swapT, hsTorusSgn_not, neg_mul_neg, swapT_val, rotPi_smul_mem_piece_iff]
    rfl

/-- **Each circle of photons of the torus is homeomorphic to `Circle`.** -/
theorem nonempty_circleHomeo (hζ : 0 < ζ) (i b : Bool) :
    Nonempty (photonCircle ζ i b ≃ₜ Circle) := by
  haveI := t2Space_hsTorusOrbits hζ
  haveI : Fact (0 < 2 * ζ) := ⟨by linarith⟩
  have h2 : (2 * ζ) ≠ 0 := by linarith
  have he : IsEmbedding (circMap ζ b) :=
    ((continuous_circMap b).isClosedEmbedding (injective_circMap b)).isEmbedding
  have e : photonCircle ζ true b ≃ₜ Circle :=
    ((Homeomorph.setCongr (range_circMap b)).symm.trans he.toHomeomorph.symm).trans
      (AddCircle.homeomorphCircle h2)
  cases i
  · rw [← Bool.not_true, ← swap_image_photonCircle]
    exact ⟨((swapHomeo ζ).image (photonCircle ζ true b)).symm.trans e⟩
  · exact ⟨e⟩

theorem isConnected_photonCircle (hζ : 0 < ζ) (i b : Bool) : IsConnected (photonCircle ζ i b) := by
  obtain ⟨e⟩ := nonempty_circleHomeo hζ i b
  exact isConnected_iff_connectedSpace.2 (e.symm.surjective.connectedSpace e.symm.continuous)

theorem photonCircle_subset_sideX (i b : Bool) : photonCircle ζ i b ⊆ sideX ζ i :=
  image_mono fun _ hx => hx.2

theorem photonCircle_subset_regPiece (hζ : 0 < ζ) (i b : Bool) :
    photonCircle ζ i b ⊆ (hsTorusQuotient hζ).regPiece (bdPiece b) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ x _).2 hx.1

/-- **The photon part of the torus is the union of the four circles.** -/
theorem mem_photonPart_iff (hζ : 0 < ζ) (p : Tor ζ) :
    p ∈ (hsTorusQuotient hζ).photonPart ↔ ∃ i b, p ∈ photonCircle ζ i b := by
  rw [mem_photonPart_iff_regPiece (by simp)]
  constructor
  · rintro ⟨b, h⟩
    rw [hsTorusQuotient_regPiece] at h
    obtain ⟨x, hx, rfl⟩ := h
    rcases lt_or_gt_of_ne ((mem_hsTorusOmega_iff_of_mem_closedDS
      (mem_closedDS_of_bdPiece hx)).1 x.val_mem) with h | h
    · exact ⟨false, b, x, ⟨hx, by simpa [hsTorusSgn] using h⟩, rfl⟩
    · exact ⟨true, b, x, ⟨hx, by simpa [hsTorusSgn] using h⟩, rfl⟩
  · rintro ⟨i, b, h⟩
    exact ⟨b, photonCircle_subset_regPiece hζ i b h⟩

/-- **Closures in the torus are read in `HS²`.** -/
theorem orbitMk_mem_closure {S : Set (HS 2)} {x : HSTorus ζ} (hx : x.val ∈ closure S) :
    orbitMk (Multiplicative ℤ) x ∈ closure (orbitMk (Multiplicative ℤ) '' {y | y.val ∈ S}) := by
  have hv : IsOpenEmbedding (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenEmbedding_subtypeVal
  have h : x ∈ closure (HSTorus.val ⁻¹' S) := by
    rw [← hv.isOpenMap.preimage_closure_eq_closure_preimage hv.continuous]
    exact hx
  exact image_closure_subset_closure_image continuous_quot_mk ⟨x, h, rfl⟩

theorem mem_closure_deSitter {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (bdPiece b)) :
    σ ∈ closure (HS.piece 2 .deSitter) := by
  refine HS.mem_closure_deSitter_of_norm_snd ?_
  exact norm_snd_of_mem_closedDS (mem_closedDS_of_bdPiece h)

theorem mem_closure_hypPiece {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (bdPiece b)) :
    σ ∈ closure (HS.piece 2 (hypPiece b)) := by
  cases b
  · show σ ∈ closure (HS.piece 2 .hypMinus)
    rw [HS.closure_hypMinus]; exact Or.inr h
  · show σ ∈ closure (HS.piece 2 .hypPlus)
    rw [HS.closure_hypPlus]; exact Or.inr h

theorem photonCircle_subset_closure (hζ : 0 < ζ) (i b : Bool) :
    photonCircle ζ i b ⊆ closure (dsReg ζ i) ∩ closure ((hsTorusQuotient hζ).hypPart b) := by
  rintro _ ⟨x, ⟨hx, hX⟩, rfl⟩
  constructor
  · have hO : IsOpen {σ : HS 2 | 0 < hsTorusSgn i * hsTorusX σ} :=
      isOpen_lt continuous_const (continuous_const.mul continuous_hsTorusX)
    exact orbitMk_mem_closure (S := HS.piece 2 .deSitter ∩ {σ | 0 < hsTorusSgn i * hsTorusX σ})
      (hO.closure_inter ⟨mem_closure_deSitter hx, hX⟩)
  · rw [hsTorusQuotient_hypPart]
    exact orbitMk_mem_closure (mem_closure_hypPiece hx)

theorem dsPart_eq_union (hζ : 0 < ζ) (i : Bool) :
    (hsTorusQuotient hζ).dsPart = dsReg ζ i ∪ dsReg ζ (!i) := by
  have h : (hsTorusQuotient hζ).dsPart = dsReg ζ true ∪ dsReg ζ false := by
    rw [dsReg_true, dsReg_false]; exact hsTorusQuotient_dsPart_eq hζ
  cases i
  · rw [h, union_comm]; rfl
  · exact h

theorem isOpen_dsReg (i : Bool) : IsOpen (dsReg ζ i) :=
  isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _ (isOpen_hsTorusDS ζ i)

theorem disjoint_dsReg_sideX (i : Bool) : Disjoint (dsReg ζ i) (sideX ζ (!i)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  exact notMem_sideX (mem_closedDS_of_mem_deSitter hx.1) hx.2

theorem dsReg_subset_sideX (i : Bool) : dsReg ζ i ⊆ sideX ζ i := image_mono fun _ hx => hx.2

theorem disjoint_dsReg (i : Bool) : Disjoint (dsReg ζ i) (dsReg ζ (!i)) :=
  (disjoint_dsReg_sideX i).mono_right (dsReg_subset_sideX _)

theorem isPreconnected_dsReg (i : Bool) : IsPreconnected (dsReg ζ i) := by
  cases i
  · rw [dsReg_false]
    exact isPreconnected_hsTorusWJ.image _ continuous_quot_mk.continuousOn
  · rw [dsReg_true]
    exact isPreconnected_hsTorusWI.image _ continuous_quot_mk.continuousOn

/-- **Each of the four circles is a connected component of the photon part.** -/
theorem connectedComponentIn_photonPart (hζ : 0 < ζ) (i b : Bool) {p : Tor ζ}
    (hp : p ∈ photonCircle ζ i b) :
    connectedComponentIn (hsTorusQuotient hζ).photonPart p = photonCircle ζ i b := by
  refine (component_eq (P := (hsTorusQuotient hζ).photonPart) (Z := photonCircle ζ)
    (W := sideX ζ) (V := fun b => readIn (hsTorusQuotient hζ) (signSet b)) isOpen_sideX
    (fun b => isOpen_readIn_signSet b) (mem_photonPart_iff hζ) (fun i b z hz =>
      ⟨photonCircle_subset_sideX i b hz,
        mem_readIn_of_regPiece (photonCircle_subset_regPiece hζ i b hz)⟩)
    (fun z hz h1 h2 => ?_) (fun z hz => not_mem_readIn_both hz) i b).2
    (isConnected_photonCircle hζ i b).isPreconnected p hp
  obtain ⟨i, b, x, ⟨hx, hX⟩, rfl⟩ := (mem_photonPart_iff hζ z).1 hz
  have := notMem_sideX (mem_closedDS_of_bdPiece hx) hX
  cases i
  · exact this h1
  · exact this h2

/-- The four circles are pairwise disjoint. -/
theorem disjoint_photonCircle (hζ : 0 < ζ) {i b i' b' : Bool} (h : (i, b) ≠ (i', b')) :
    Disjoint (photonCircle ζ i b) (photonCircle ζ i' b') := by
  refine Set.disjoint_left.2 fun p hp hp' => ?_
  by_cases hi : i' = i
  · subst hi
    have hb : bdPiece b ≠ bdPiece b' := by
      intro hb
      apply h
      cases b <;> cases b' <;> first | rfl | exact absurd hb (by decide)
    exact Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece hb)
      (photonCircle_subset_regPiece hζ _ _ hp) (photonCircle_subset_regPiece hζ _ _ hp')
  · obtain ⟨x, ⟨hx, hX⟩, rfl⟩ := hp
    have h1 := photonCircle_subset_sideX _ _ hp'
    rw [Bool.eq_not_of_ne hi] at h1
    exact notMem_sideX (mem_closedDS_of_bdPiece hx) hX h1

theorem injective_photonCircle (hζ : 0 < ζ) :
    Function.Injective fun q : Bool × Bool => photonCircle ζ q.1 q.2 := by
  rintro ⟨i, b⟩ ⟨i', b'⟩ h
  by_contra hne
  obtain ⟨p, hp⟩ := (isConnected_photonCircle hζ i b).nonempty
  exact Set.disjoint_left.1 (disjoint_photonCircle hζ hne) hp
    ((show photonCircle ζ i b = photonCircle ζ i' b' from h) ▸ hp)

/-- **The photon part has exactly four components.** -/
theorem components_eq (hζ : 0 < ζ) :
    {Z | ∃ p ∈ (hsTorusQuotient hζ).photonPart,
        Z = connectedComponentIn (hsTorusQuotient hζ).photonPart p} =
      range (fun q : Bool × Bool => photonCircle ζ q.1 q.2) ∧
    {Z | ∃ p ∈ (hsTorusQuotient hζ).photonPart,
        Z = connectedComponentIn (hsTorusQuotient hζ).photonPart p}.ncard = 4 := by
  have h : {Z | ∃ p ∈ (hsTorusQuotient hζ).photonPart,
      Z = connectedComponentIn (hsTorusQuotient hζ).photonPart p} =
        range (fun q : Bool × Bool => photonCircle ζ q.1 q.2) := by
    ext Z
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, b, hz⟩ := (mem_photonPart_iff hζ p).1 hp
      exact ⟨(i, b), (connectedComponentIn_photonPart hζ i b hz).symm⟩
    · rintro ⟨⟨i, b⟩, rfl⟩
      obtain ⟨p, hp⟩ := (isConnected_photonCircle hζ i b).nonempty
      exact ⟨p, (mem_photonPart_iff hζ p).2 ⟨i, b, hp⟩,
        (connectedComponentIn_photonPart hζ i b hp).symm⟩
  refine ⟨h, ?_⟩
  rw [h, ← image_univ, ncard_image_of_injective _ (injective_photonCircle hζ), ncard_univ]
  simp

/-- **Each de Sitter region of the torus is adjacent to each hyperbolic region** along a circle. -/
theorem isAdjacentAlong (hζ : 0 < ζ) (i b : Bool) :
    IsAdjacentAlong (hsTorusQuotient hζ) (dsReg ζ i) ((hsTorusQuotient hζ).hypPart b)
      (photonCircle ζ i b) := by
  obtain ⟨p, hp⟩ := (isConnected_photonCircle hζ i b).nonempty
  exact ⟨⟨p, (mem_photonPart_iff hζ p).2 ⟨i, b, hp⟩,
    (connectedComponentIn_photonPart hζ i b hp).symm⟩, nonempty_circleHomeo hζ i b,
    photonCircle_subset_closure hζ i b⟩

/-- **The frontier of each de Sitter region** is the union of its past and its future circle. -/
theorem frontier_dsReg (hζ : 0 < ζ) (i : Bool) :
    frontier (dsReg ζ i) = photonCircle ζ i false ∪ photonCircle ζ i true :=
  frontier_eq (A := hsTorusQuotient hζ) (dsPart_eq_union hζ) isOpen_dsReg disjoint_dsReg
    isOpen_sideX
    disjoint_dsReg_sideX photonCircle_subset_sideX
    (fun i b _ h => (photonCircle_subset_closure hζ i b h).1) (mem_photonPart_iff hζ) i

theorem connectedSpace_torus (hζ : 0 < ζ) : ConnectedSpace (Tor ζ) :=
  connectedSpace_of_circles (A := hsTorusQuotient hζ) (T := dsReg ζ) (Z := photonCircle ζ)
    (dsPart_eq_union hζ true) isPreconnected_dsReg
    (fun b => ((hsTorusQuotient hζ).isConnected_of_mem_hypRegions
      (by rw [(hsTorusQuotient_hypRegions hζ b).1]; rfl)).isPreconnected)
    (fun i b => (isConnected_photonCircle hζ i b).nonempty) (photonCircle_subset_closure hζ)
    (mem_photonPart_iff hζ)

end Circles

/-! ## 3. The leaf of `𝓕₁` from a photon of the past circle to one of the future circle -/

section Leaf

variable {ζ : ℝ}

/-- `leafCurve 1 u₀ t` lies in `dS² ∪ ∂ℍ²±`, with `ι₁ = u₀`. -/
theorem iota_leafCurve (u₀ : HS.piece 2 .bdPlus) (t : ℝ) :
    ∃ h : leafCurve 1 (one_pow 2) u₀ t ∈ HS.closedDS,
      iota 1 (one_pow 2) ⟨leafCurve 1 (one_pow 2) u₀ t, h⟩ = u₀ :=
  ⟨(leafPtHS 1 (one_pow 2) u₀ _).2, iota_leafPtHS (one_pow 2) u₀ _⟩

theorem hsTorusX_leafCurve (u₀ : HS.piece 2 .bdPlus) (t : ℝ) :
    hsTorusX (leafCurve 1 (one_pow 2) u₀ t) = hsTorusX (u₀ : HS 2) := by
  obtain ⟨h, hι⟩ := iota_leafCurve u₀ t
  rw [← hsTorusX_iota h, hι]

theorem leafCurve_mem_omega {u₀ : HS.piece 2 .bdPlus} (hu : hsTorusX (u₀ : HS 2) ≠ 0) (t : ℝ) :
    leafCurve 1 (one_pow 2) u₀ t ∈ hsTorusOmega :=
  (mem_hsTorusOmega_iff_of_mem_closedDS (iota_leafCurve u₀ t).1).2 (by rwa [hsTorusX_leafCurve])

theorem leafCurve_one (u₀ : HS.piece 2 .bdPlus) : leafCurve 1 (one_pow 2) u₀ 1 = u₀ := by
  rw [leafCurve_of_mem (one_pow 2) u₀ ⟨by norm_num, le_rfl⟩]; exact leafPtHS_one (one_pow 2) u₀

theorem leafCurve_neg_one (u₀ : HS.piece 2 .bdPlus) :
    leafCurve 1 (one_pow 2) u₀ (-1) = -(u₀ : HS 2) := by
  rw [leafCurve_of_mem (one_pow 2) u₀ ⟨le_rfl, by norm_num⟩]
  exact leafPtHS_neg_one (one_pow 2) u₀

/-- **The leaf of the torus over `u₀`**: the classes of the points of `leafOver 1 u₀`. -/
def leafT (ζ : ℝ) (u₀ : HS.piece 2 .bdPlus) : Set (Tor ζ) :=
  orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | x.val ∈ leafOver 1 (one_pow 2) u₀}

/-- The curve `t ↦ [leafCurve 1 u₀ t]`. -/
def leafC (ζ : ℝ) {u₀ : HS.piece 2 .bdPlus} (hu : hsTorusX (u₀ : HS 2) ≠ 0) (t : ℝ) : Tor ζ :=
  orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (leafCurve_mem_omega hu t))

variable {u₀ : HS.piece 2 .bdPlus} (hu : hsTorusX (u₀ : HS 2) ≠ 0)

theorem continuous_leafC : Continuous (leafC ζ hu) :=
  continuous_quot_mk.comp (Continuous.subtype_mk (continuous_leafCurve (one_pow 2) u₀) _)

include hu in
theorem u₀_mem_omega : (u₀ : HS 2) ∈ hsTorusOmega := by
  have := leafCurve_mem_omega hu 1; rwa [leafCurve_one] at this

include hu in
theorem neg_u₀_mem_omega : -(u₀ : HS 2) ∈ hsTorusOmega := by
  have := leafCurve_mem_omega hu (-1); rwa [leafCurve_neg_one] at this

theorem leafC_one : leafC ζ hu 1 = orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (u₀_mem_omega hu)) :=
  congrArg _ (Subtype.ext (leafCurve_one u₀))

theorem leafC_neg_one :
    leafC ζ hu (-1) = orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)) :=
  congrArg _ (Subtype.ext (leafCurve_neg_one u₀))

theorem leafT_eq_image : leafT ζ u₀ = leafC ζ hu '' Ioo (-1) 1 := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' : x.val ∈ leafOver 1 (one_pow 2) u₀ := hx
    rw [leafOver_eq_image] at hx'
    obtain ⟨t, ht, h⟩ := hx'
    exact ⟨t, ht, congrArg _ (Subtype.ext h)⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨_, ?_, rfl⟩
    show leafCurve 1 (one_pow 2) u₀ t ∈ leafOver 1 (one_pow 2) u₀
    rw [leafOver_eq_image]
    exact ⟨t, ht, rfl⟩

theorem image_Icc_eq : leafC ζ hu '' Icc (-1) 1 =
    leafT ζ u₀ ∪ {orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)),
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (u₀_mem_omega hu))} := by
  rw [leafT_eq_image hu, ← leafC_one hu, ← leafC_neg_one hu, ← image_pair, ← image_union]
  congr 1
  rw [Ioo_union_both (by norm_num)]

/-- **The closure of the leaf** adds the classes of `−u₀` and of `u₀` (l.2165–2166). -/
theorem closure_leafT (hζ : 0 < ζ) : closure (leafT ζ u₀) =
    leafT ζ u₀ ∪ {orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)),
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (u₀_mem_omega hu))} := by
  haveI := t2Space_hsTorusOrbits hζ
  rw [← image_Icc_eq hu]
  apply subset_antisymm
  · refine closure_minimal ?_ ((isCompact_Icc.image (continuous_leafC hu)).isClosed)
    rw [leafT_eq_image hu]
    exact image_mono Ioo_subset_Icc_self
  · rw [leafT_eq_image hu, ← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact image_closure_subset_closure_image (continuous_leafC hu)

/-- **The closed leaf `K` along which the surgery cuts** (« Cut along $L$ », l.2167;
`GX.PosposGlue.K`) **is the leaf with its two photons**, `closure (leafT ζ u₀)`. -/
theorem closure_leafT_eq_K (hζ : 0 < ζ) (hu : hsTorusX (u₀ : HS 2) ≠ 0) :
    closure (leafT ζ u₀) = K ζ u₀ := by
  rw [closure_leafT hu hζ]
  ext p
  constructor
  · rintro (⟨x, hx, rfl⟩ | rfl | rfl)
    · exact ⟨x, subset_closure hx, rfl⟩
    · refine ⟨_, ?_, rfl⟩
      show -(u₀ : HS 2) ∈ closure (leafOver 1 (one_pow 2) u₀)
      rw [closure_leafOver]; exact Or.inr (Or.inr rfl)
    · refine ⟨_, ?_, rfl⟩
      show (u₀ : HS 2) ∈ closure (leafOver 1 (one_pow 2) u₀)
      rw [closure_leafOver]; exact Or.inr (Or.inl rfl)
  · rintro ⟨x, hx, rfl⟩
    have hx' : x.val ∈ closure (leafOver 1 (one_pow 2) u₀) := hx
    rw [closure_leafOver] at hx'
    rcases hx' with h | h | h
    · exact Or.inl ⟨x, h, rfl⟩
    · exact Or.inr (Or.inr (congrArg _ (Subtype.ext h)))
    · exact Or.inr (Or.inl (congrArg _ (Subtype.ext h)))

/-- Near a point `[x]` every chart of the torus reads `[y]` as `g • y`. -/
theorem chart_reading (hζ : 0 < ζ) {e : OpenPartialHomeomorph (Tor ζ) (HS 2)}
    (he : e ∈ (hsTorusQuotient hζ).atlas) (x : HSTorus ζ)
    (hx : orbitMk (Multiplicative ℤ) x ∈ e.source) :
    ∃ g : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 x, e (orbitMk (Multiplicative ℤ) y) = g • y.val := by
  obtain ⟨ψ, hxψ, hψ, hI⟩ := exists_isIso_hsTorusQuotient hζ x
  obtain ⟨g, hg⟩ := hI.2 x hxψ (by simp) _ (hsTorusChart_mem ζ x)
    (by rw [hsTorusChart_source]; trivial) e he (by rw [hψ]; exact hx)
  rw [hψ] at hg
  exact ⟨g, hg⟩

/-- A property true of `[y]` for `y` near `x` is true near `[x]`. -/
theorem eventually_orbitMk {P : Tor ζ → Prop} {x : HSTorus ζ}
    (h : ∀ᶠ y in 𝓝 x, P (orbitMk (Multiplicative ℤ) y)) :
    ∀ᶠ p in 𝓝 (orbitMk (Multiplicative ℤ) x), P p := by
  have h1 : IsOpenMap (orbitMk (Multiplicative ℤ) : HSTorus ζ → Tor ζ) :=
    isOpenMap_quotient_mk'_mul
  exact h1.nhds_le x h

theorem mem_leafOver_iff_isoLeaf {σ τ : HS 2} (hσ : σ ∈ leafOver 1 (one_pow 2) u₀) :
    τ ∈ isoLeaf (-1) σ ↔ τ ∈ leafOver 1 (one_pow 2) u₀ := by
  obtain ⟨hc, hd, hι⟩ := hσ
  rw [isoLeaf_eq_leafOver neg_one_sq ⟨σ, hc⟩ hd]
  have h : ∀ (ε : ℝ) (hε : ε ^ 2 = 1) (h1 : ε = 1),
      leafOver ε hε (iota ε hε ⟨σ, hc⟩) = leafOver 1 (one_pow 2) u₀ := by
    rintro _ _ rfl; rw [hι]
  rw [h _ _ (neg_neg 1)]

/-- The curve `leafC` is future along `𝓕₁` (the `(−1)`-isotropic foliation). -/
theorem isoFutLeafRel_leafC (hζ : 0 < ζ) {s t : ℝ} (hs : s ∈ Ioo (-1 : ℝ) 1)
    (ht : t ∈ Ioo (-1 : ℝ) 1) (hst : s ≤ t) :
    (hsTorusQuotient hζ).IsoFutLeafRel (-1) (leafC ζ hu s) (leafC ζ hu t) := by
  have hI : ∀ r ∈ Icc s t, r ∈ Ioo (-1 : ℝ) 1 := fun r hr =>
    ⟨hs.1.trans_le hr.1, hr.2.trans_lt ht.2⟩
  have hL : ∀ r ∈ Icc s t, leafCurve 1 (one_pow 2) u₀ r ∈ leafOver 1 (one_pow 2) u₀ := by
    intro r hr; rw [leafOver_eq_image]; exact ⟨r, hI r hr, rfl⟩
  have hsL := hL s ⟨le_rfl, hst⟩
  have hsd := leafOver_subset_deSitter _ _ hsL
  have hm : ∀ r ∈ Icc s t, leafCurve 1 (one_pow 2) u₀ r ∈
      isoLeaf (-1) (leafCurve 1 (one_pow 2) u₀ s) := fun r hr =>
    (mem_leafOver_iff_isoLeaf hsL).2 (hL r hr)
  have h1 : (hsTorusStructure ζ).IsoFutArc (-1) (HSTorus.mk ζ _ (leafCurve_mem_omega hu s))
      (HSTorus.mk ζ _ (leafCurve_mem_omega hu t)) := by
    refine ⟨hsTorusChart ζ (HSTorus.mk ζ _ (leafCurve_mem_omega hu s)), hsTorusChart_mem ζ _, hsd,
      fun r => HSTorus.mk ζ _ (leafCurve_mem_omega hu r), s, t, hst,
      (Continuous.subtype_mk (continuous_leafCurve (one_pow 2) u₀) _).continuousOn, rfl, rfl,
      fun r hr => ⟨by rw [hsTorusChart_source]; trivial, hm r hr⟩, fun r hr r' hr' hrr => ?_⟩
    show DSLe (leafCurve 1 (one_pow 2) u₀ r) (leafCurve 1 (one_pow 2) u₀ r')
    rw [dsLe_iff_isoParam_le neg_one_sq hsd (hm r hr) (hm r' hr')]
    have hd : ∀ r ∈ Icc s t, (dsHat (leafCurve 1 (one_pow 2) u₀ r)).1 = r / √(1 - r ^ 2) := by
      intro r hr
      have hr1 := Ioo_subset_Icc_self (hI r hr)
      have hv : ((leafCurve 1 (one_pow 2) u₀ r : HS 2) : Causal.Minkowski 2) =
          GX.leafPt 1 ((u₀ : HS 2) : Causal.Minkowski 2) r := by
        rw [leafCurve_of_mem (one_pow 2) u₀ hr1]; exact coe_leafPtHS (one_pow 2) u₀ ⟨r, hr1⟩
      rw [dsHat, hv, minkQ_leafPt (one_pow 2) (bdPlus_coord u₀.2).2 (sq_le_one_of_mem_Icc hr1)]
      show (√(1 - r ^ 2))⁻¹ * r = _
      rw [div_eq_inv_mul]
    unfold isoParam
    rw [hd r hr, hd r' hr']
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (strictMonoOn_div_sqrt_one_sub.monotoneOn (hI r hr) (hI r' hr') hrr) (Real.sqrt_nonneg _)) _
  exact SingularHSStructure.IsoFutLeafRel.quotient (isQuotientAction_hsTorus hζ) neg_one_sq
    (Relation.TransGen.single h1)

include hu in
/-- **The leaf of the torus over `u₀` is a leaf of `𝓕₁`**: the `(−1)`-leaf of each of its points. -/
theorem leafT_eq_isoFolLeaf (hζ : 0 < ζ) {p : Tor ζ} (hp : p ∈ leafT ζ u₀) :
    leafT ζ u₀ = (hsTorusQuotient hζ).isoFolLeaf (-1) p := by
  have hp' := hp
  rw [leafT_eq_image hu] at hp'
  obtain ⟨s, hs, rfl⟩ := hp'
  apply subset_antisymm
  · rw [leafT_eq_image hu]
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total s t with h | h
    · exact (isoFutLeafRel_leafC hu hζ hs ht h).isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm neg_one_sq
        (isoFutLeafRel_leafC hu hζ ht hs h).isoLeafRel
  · haveI := t2Space_hsTorusOrbits hζ
    set S := leafC ζ hu '' Icc (-1) 1 with hSdef
    have hS : IsClosed S := (isCompact_Icc.image (continuous_leafC hu)).isClosed
    -- a point of `S` read in `dS²` is on the leaf
    have hSd : ∀ q ∈ S, ∀ e ∈ (hsTorusQuotient hζ).atlas, q ∈ e.source →
        e q ∈ HS.piece 2 .deSitter → q ∈ leafT ζ u₀ := by
      intro q hq e he hqe hqd
      rw [hSdef, image_Icc_eq hu] at hq
      have hph : ∀ (b : Bool) (σ : HS 2) (h : σ ∈ hsTorusOmega), σ ∈ HS.piece 2 (bdPiece b) →
          q ≠ orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ h) := by
        rintro b σ h hσ rfl
        have h1 := (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ (HSTorus.mk ζ σ h) (bdPiece b)).2 hσ
        refine Set.disjoint_left.1 (HS.pairwise_disjoint_piece
          (by cases b <;> decide : bdPiece b ≠ .deSitter)) ?_ hqd
        exact (SingularHSStructure.mem_regPiece_iff.1 h1).2 e he hqe
      rcases hq with hq | hq | hq
      · exact hq
      · exact (hph false _ _ (HS.neg_mem_bdMinus_iff.2 u₀.2) hq).elim
      · exact (hph true _ _ u₀.2 hq).elim
    -- `S` is stable under short plaque steps
    have hloc : ∀ q ∈ S, ∀ e ∈ (hsTorusQuotient hζ).atlas, q ∈ e.source →
        e q ∈ HS.piece 2 .deSitter → ∀ᶠ z in 𝓝 q, e z ∈ isoLeaf (-1) (e q) → z ∈ S := by
      intro q hq e he hqe hqd
      obtain ⟨x, hx, rfl⟩ := hSd q hq e he hqe hqd
      obtain ⟨g, hg⟩ := chart_reading hζ he x hqe
      refine eventually_orbitMk (hg.mono fun y hy hz => ?_)
      rw [hg.self_of_nhds, hy, ← smul_isoLeaf neg_one_sq g (leafOver_subset_deSitter _ _ hx)] at hz
      obtain ⟨ρ, hρ, h⟩ := hz
      rw [smul_left_cancel g h] at hρ
      rw [hSdef, image_Icc_eq hu]
      exact Or.inl ⟨y, (mem_leafOver_iff_isoLeaf hx).1 hρ, rfl⟩
    have step : ∀ q z, (hsTorusQuotient hζ).IsoArc (-1) q z → q ∈ S → z ∈ S := by
      rintro q z ⟨e, he, hd, c, a, b, hc, rfl, rfl, hl⟩ hq
      have hdt : ∀ t ∈ uIcc a b, e (c t) ∈ HS.piece 2 .deSitter := fun t h =>
        isoLeaf_subset_deSitter neg_one_sq hd (hl t h).2
      have key := isPreconnected_uIcc.induction₂ (fun t u => c t ∈ S ↔ c u ∈ S)
        (fun t₀ ht₀ => ?_) (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂)
        (fun _ _ _ _ h => h.symm) (left_mem_uIcc (a := a) (b := b)) right_mem_uIcc
      · exact key.1 hq
      by_cases h0 : c t₀ ∈ S
      · have h1 := (hc t₀ ht₀).eventually (hloc _ h0 e he (hl t₀ ht₀).1 (hdt t₀ ht₀))
        filter_upwards [h1, self_mem_nhdsWithin] with u hu' hu''
        refine ⟨fun _ => hu' ?_, fun _ => h0⟩
        rw [isoLeaf_eq_of_mem neg_one_sq hd (hl t₀ ht₀).2]
        exact (hl u hu'').2
      · have h1 := (hc t₀ ht₀).eventually (hS.isOpen_compl.mem_nhds h0)
        filter_upwards [h1] with u hu'
        exact ⟨fun h => absurd h h0, fun h => absurd h hu'⟩
    intro z hz
    have hzS : z ∈ S := by
      have hsS : leafC ζ hu s ∈ S := ⟨s, Ioo_subset_Icc_self hs, rfl⟩
      induction hz with
      | single h => exact step _ _ h hsS
      | tail _ h ih => exact step _ _ h ih
    obtain ⟨e, he, hze, hzd⟩ := SingularHSStructure.isoFolLeaf_subset_regDeSitter neg_one_sq hz
    exact hSd z hzS e he hze hzd

/-- Every photon of the past circle of the region of sign `i` is `[−u₀]`, `u₀ ∈ ∂ℍ²₊` with
`X(u₀)` of sign `i`; and then `[u₀]` is on the future circle of the same region. -/
theorem exists_u₀_of_past_photon {i : Bool} {x : Tor ζ} (hx : x ∈ photonCircle ζ i false) :
    ∃ (u₀ : HS.piece 2 .bdPlus) (hu : hsTorusX (u₀ : HS 2) ≠ 0),
      0 < hsTorusSgn i * hsTorusX (u₀ : HS 2) ∧
      x = orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)) ∧
      orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (u₀_mem_omega hu)) ∈ photonCircle ζ i true := by
  obtain ⟨y, ⟨hy, hX⟩, rfl⟩ := hx
  have hc := mem_closedDS_of_bdPiece hy
  have hι := iota_of_mem_bdMinus (one_pow 2) (σ := ⟨y.val, hc⟩) hy
  set u₀ := iota 1 (one_pow 2) ⟨y.val, hc⟩
  have hXu : hsTorusX (u₀ : HS 2) = hsTorusX y.val := hsTorusX_iota hc
  have hX' : 0 < hsTorusSgn i * hsTorusX (u₀ : HS 2) := by rw [hXu]; exact hX
  refine ⟨u₀, fun h => by rw [h, mul_zero] at hX'; exact lt_irrefl _ hX', hX',
    congrArg _ (Subtype.ext ?_), HSTorus.mk ζ (u₀ : HS 2) _, ⟨u₀.2, hX'⟩, rfl⟩
  show y.val = -(u₀ : HS 2)
  rw [hι]; exact (neg_neg _).symm

/-- **Only one leaf of `𝓕₁` accumulates at the photon `[−u₀]`**: `leafT ζ u₀`. -/
theorem eq_leafT_of_mem_closure (hζ : 0 < ζ) (hu : hsTorusX (u₀ : HS 2) ≠ 0) {p : Tor ζ}
    (hp : p ∈ (hsTorusQuotient hζ).regDeSitter)
    (hx : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)) ∈
      closure ((hsTorusQuotient hζ).isoFolLeaf (-1) p)) :
    (hsTorusQuotient hζ).isoFolLeaf (-1) p = leafT ζ u₀ := by
  rw [← SingularHSStructure.regPiece_deSitter, hsTorusQuotient_regPiece] at hp
  obtain ⟨z, hz, rfl⟩ := hp
  have hzd : z.val ∈ HS.piece 2 .deSitter := hz
  have hc := mem_closedDS_of_mem_deSitter hzd
  set u' := iota 1 (one_pow 2) ⟨z.val, hc⟩ with hu'
  have hX' : hsTorusX (u' : HS 2) ≠ 0 := by
    rw [hu', hsTorusX_iota hc]; exact (mem_hsTorusOmega_iff_of_mem_closedDS hc).1 z.val_mem
  have hzL : orbitMk (Multiplicative ℤ) z ∈ leafT ζ u' := ⟨z, ⟨hc, hzd, rfl⟩, rfl⟩
  rw [← leafT_eq_isoFolLeaf hX' hζ hzL] at hx ⊢
  set x := orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (neg_u₀_mem_omega hu)) with hxdef
  have hxr : x ∈ (hsTorusQuotient hζ).regPiece .bdMinus :=
    (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ _ _).2 (HS.neg_mem_bdMinus_iff.2 u₀.2)
  rw [closure_leafT hX' hζ] at hx
  rcases hx with ⟨y, hy, hyx⟩ | hx | hx
  · have h1 : x ∈ (hsTorusQuotient hζ).regPiece .deSitter := by
      rw [← hyx]
      exact (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ _ _).2 (leafOver_subset_deSitter _ _ hy)
    exact (Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (by decide)) hxr h1).elim
  · obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq (hxdef.symm.trans hx)
    have hn' : HS.boost (1 : Fin 2) (n.toAdd * ζ) • (-(u₀ : HS 2)) = -(u' : HS 2) :=
      congrArg HSTorus.val hn
    rw [hs_smul_neg] at hn'
    have hn2 : HS.boost (1 : Fin 2) (n.toAdd * ζ) • u₀ = u' := Subtype.ext (neg_injective hn')
    -- a point of `leafT ζ u₀` in `leafT ζ u'`
    obtain ⟨hc₀, hd₀, hι₀⟩ := (show PosposGlue.leafPt0 u₀ ∈ leafOver 1 (one_pow 2) u₀ from
      leafPt0_mem u₀)
    have hΩ : PosposGlue.leafPt0 u₀ ∈ hsTorusOmega := (mem_hsTorusOmega_iff_of_mem_closedDS hc₀).2
      (by rw [← hsTorusX_iota hc₀, hι₀]; exact hu)
    have m₀ : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ hΩ) ∈ leafT ζ u₀ :=
      ⟨HSTorus.mk ζ (PosposGlue.leafPt0 u₀) hΩ, ⟨hc₀, hd₀, hι₀⟩, rfl⟩
    have m' : orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ hΩ) ∈ leafT ζ u' := by
      refine ⟨n • HSTorus.mk ζ _ hΩ, ⟨(HS.smul_mem_closedDS_iff _).2 hc₀,
        (HS.smul_mem_piece_iff _).2 hd₀, ?_⟩, orbitMk_smul _ _⟩
      have h := iota_smul (one_pow 2) (HS.boost (1 : Fin 2) (n.toAdd * ζ))
        (⟨PosposGlue.leafPt0 u₀, hc₀⟩ : HS.closedDS)
      rw [hι₀, hn2] at h
      exact h
    rw [leafT_eq_isoFolLeaf hu hζ m₀, leafT_eq_isoFolLeaf hX' hζ m']
  · have h1 : x ∈ (hsTorusQuotient hζ).regPiece .bdPlus := by
      rw [hx]; exact (orbitMk_mem_regPiece_hsTorusQuotient_iff hζ _ _).2 u'.2
    exact (Set.disjoint_left.1 (SingularHSStructure.disjoint_regPiece (by decide)) hxr h1).elim

/-- **l.2165–2166 on the regular torus**: from every photon `x` of the past circle of a de Sitter
region starts a leaf `L` of `𝓕₁` contained in that region, and there is a photon `y` of the future
circle of the same region with `closure L = L ∪ {x, y}`; no other leaf of `𝓕₁` accumulates at `x`;
and `L` is the image of a curve on `]−1, 1[`, future along `𝓕₁`, which tends to `x` in the past and
to `y` in the future. -/
theorem leaf_from_past_photon (hζ : 0 < ζ) {i : Bool} {x : Tor ζ}
    (hx : x ∈ photonCircle ζ i false) :
    ∃ y ∈ photonCircle ζ i true, ∃ L ⊆ dsReg ζ i,
      (∀ p ∈ L, L = (hsTorusQuotient hζ).isoFolLeaf (-1) p) ∧ closure L = L ∪ {x, y} ∧
      (∀ p ∈ (hsTorusQuotient hζ).regDeSitter,
        x ∈ closure ((hsTorusQuotient hζ).isoFolLeaf (-1) p) →
          (hsTorusQuotient hζ).isoFolLeaf (-1) p = L) ∧
      ∃ c : ℝ → Tor ζ, Continuous c ∧ L = c '' Ioo (-1) 1 ∧
        (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, s ≤ t →
          (hsTorusQuotient hζ).IsoFutLeafRel (-1) (c s) (c t)) ∧
        Tendsto c (𝓝[>] (-1)) (𝓝 x) ∧ Tendsto c (𝓝[<] 1) (𝓝 y) := by
  obtain ⟨u₀, hu, hX, rfl, hy⟩ := exists_u₀_of_past_photon hx
  refine ⟨_, hy, leafT ζ u₀, ?_, fun p hp => leafT_eq_isoFolLeaf hu hζ hp, closure_leafT hu hζ,
    fun p hp hx => eq_leafT_of_mem_closure hζ hu hp hx, leafC ζ hu, continuous_leafC hu,
    leafT_eq_image hu,
    fun s hs t ht h => isoFutLeafRel_leafC hu hζ hs ht h, ?_, ?_⟩
  · refine image_mono fun y hy => ⟨leafOver_subset_deSitter _ _ hy, ?_⟩
    obtain ⟨hc, -, hι⟩ := hy
    rw [← hsTorusX_iota hc, hι]
    exact hX
  · rw [← leafC_neg_one hu]
    exact (continuous_leafC hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · rw [← leafC_one hu]
    exact (continuous_leafC hu).continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end Leaf

/-! ## 4. The model `T′ = W/⟨γ₀⟩` of l.2099–2112, and the isometry -/

section Model

theorem hsTorusX_eq_zero_iff (u : HS.piece 2 .bdPlus) :
    hsTorusX (u : HS 2) = 0 ↔ u = hsTorusNPlus ∨ u = hsTorusNMinus := by
  have hc := bdPlus_mem_closedDS u
  have hι : iota 1 (one_pow 2) ⟨(u : HS 2), hc⟩ = u :=
    Subtype.ext (iota_of_mem_bdPlus (one_pow 2) (σ := ⟨(u : HS 2), hc⟩) u.2)
  have h1 := iota_eq_hsTorusNPlus_iff hc
  have h2 := iota_eq_hsTorusNMinus_iff hc
  rw [hι] at h1 h2
  constructor
  · intro hX
    have hs := hsTorusX_sq_add_Y_sq hc
    rw [hX] at hs
    have hY : (hsTorusY (u : HS 2) - 1) * (hsTorusY (u : HS 2) + 1) = 0 := by linear_combination hs
    rcases mul_eq_zero.1 hY with hY | hY
    · exact Or.inl (h1.2 ⟨hX, by linarith⟩)
    · exact Or.inr (h2.2 ⟨hX, by linarith⟩)
  · rintro (h | h)
    · exact (h1.1 h).1
    · exact (h2.1 h).1

/-- **The fixed points of `γ₀ = B_ζ` on `∂ℍ²₊ ≅ ℝP¹` are `n₊` and `n₋`** (`ζ ≠ 0`). -/
theorem boost_fixed_iff {ζ : ℝ} (hζ : ζ ≠ 0) (u : HS.piece 2 .bdPlus) :
    HS.boost (1 : Fin 2) ζ • u = u ↔ u = hsTorusNPlus ∨ u = hsTorusNMinus := by
  have hY : ∀ v : HS.piece 2 .bdPlus, (v = hsTorusNPlus ↔ hsTorusM (v : HS 2) = 0) ∧
      (v = hsTorusNMinus ↔ hsTorusP (v : HS 2) = 0) := by
    intro v
    have hc := bdPlus_mem_closedDS v
    have hι : iota 1 (one_pow 2) ⟨(v : HS 2), hc⟩ = v :=
      Subtype.ext (iota_of_mem_bdPlus (one_pow 2) (σ := ⟨(v : HS 2), hc⟩) v.2)
    have h1 := iota_eq_hsTorusNPlus_iff hc
    have h2 := iota_eq_hsTorusNMinus_iff hc
    rw [hι] at h1 h2
    have hs := hsTorusX_sq_add_Y_sq hc
    rw [h1, h2, hsTorusM_of_mem_closedDS hc, hsTorusP_of_mem_closedDS hc]
    constructor
    · refine ⟨fun h => by rw [h.2, sub_self], fun h => ?_⟩
      have hy : hsTorusY (v : HS 2) = 1 := by linarith
      refine ⟨?_, hy⟩
      rw [hy] at hs
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    · refine ⟨fun h => by rw [h.2]; norm_num, fun h => ?_⟩
      have hy : hsTorusY (v : HS 2) = -1 := by linarith
      refine ⟨?_, hy⟩
      rw [hy] at hs
      exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  constructor
  · intro h
    rw [← hsTorusX_eq_zero_iff]
    by_contra hX
    have hΩ := (mem_hsTorusOmega_iff_of_mem_closedDS (bdPlus_mem_closedDS u)).2 hX
    have hF := hsTorusF_boost ζ hΩ
    rw [show HS.boost (1 : Fin 2) ζ • (u : HS 2) = u from congrArg Subtype.val h] at hF
    exact hζ (by linarith)
  · obtain ⟨c, -, hP, hM⟩ := hsTorusPM_boost ζ (u : HS 2)
    rintro (h | h)
    · rw [(hY u).1.1 h, mul_zero] at hM
      exact ((hY (HS.boost (1 : Fin 2) ζ • u)).1.2 hM).trans h.symm
    · rw [(hY u).2.1 h, mul_zero] at hP
      exact ((hY (HS.boost (1 : Fin 2) ζ • u)).2.2 hP).trans h.symm

/-- **The interval `I` of `ℝP¹ ≅ ∂ℍ²₊`** (l.2099): the component of `u₀ = [1 : 0]` in the complement
of the two fixed points of `γ₀` (`boost_fixed_iff`). -/
def arcI : Set (HS.piece 2 .bdPlus) := connectedComponentIn {hsTorusNPlus, hsTorusNMinus}ᶜ baseU

/-- **`I = {X > 0}`.** -/
theorem mem_arcI {u : HS.piece 2 .bdPlus} : u ∈ arcI ↔ 0 < hsTorusX (u : HS 2) := by
  have hX : Continuous fun u : HS.piece 2 .bdPlus => hsTorusX (u : HS 2) :=
    continuous_hsTorusX.comp continuous_subtype_val
  have hc : ({hsTorusNPlus, hsTorusNMinus}ᶜ : Set (HS.piece 2 .bdPlus)) =
      {u : HS.piece 2 .bdPlus | 0 < hsTorusX (u : HS 2)} ∪
        {u : HS.piece 2 .bdPlus | hsTorusX (u : HS 2) < 0} := by
    ext v
    have h := hsTorusX_eq_zero_iff v
    simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, ← h, mem_union, mem_setOf_eq]
    exact ⟨fun h => (lt_or_gt_of_ne h).symm, fun h => h.elim ne_of_gt ne_of_lt⟩
  have hp : IsPreconnected {u : HS.piece 2 .bdPlus | 0 < hsTorusX (u : HS 2)} := by
    have : {u : HS.piece 2 .bdPlus | 0 < hsTorusX (u : HS 2)} =
        range fun s : ℝ => (⟨photonPt s true, photonPt_true_mem s⟩ : HS.piece 2 .bdPlus) := by
      ext v
      constructor
      · intro hv
        exact ⟨hsTorusF (v : HS 2), Subtype.ext (eq_photonPt (b := true) v.2 hv).symm⟩
      · rintro ⟨s, rfl⟩
        exact hsTorusX_photonPt_pos s true
    rw [this]
    exact isPreconnected_range ((continuous_photonPt true).subtype_mk _)
  rw [arcI, hc, connectedComponentIn_union_open_left (isOpen_lt continuous_const hX)
    (isOpen_lt hX continuous_const)
    (Set.disjoint_left.2 fun v h h' => lt_asymm (show 0 < hsTorusX (v : HS 2) from h) h')
    (show baseU ∈ {u : HS.piece 2 .bdPlus | 0 < hsTorusX (u : HS 2)} from hsTorusX_baseU),
    hp.connectedComponentIn (show baseU ∈ _ from hsTorusX_baseU)]
  rfl

theorem label_mem_arcI {σ : HS 2} (h : σ ∈ HS.piece 2 .deSitter) :
    (dsLabelHomeo ⟨σ, h⟩).1.1 ∈ arcI ↔ 0 < hsTorusX σ := by
  rw [mem_arcI]
  show 0 < hsTorusX ((iota 1 (one_pow 2) ⟨σ, _⟩ : HS.piece 2 .bdPlus) : HS 2) ↔ _
  rw [hsTorusX_iota]

/-- **The domain `W`** (l.2110–2112): the points of `dS² ≅ ℝP¹ × ℝP¹ ∖ 𝔇` (`GX.dsLabelHomeo`,
l.2106) « with first component in the interval `I` ». -/
def domW : Opens (HS 2) :=
  ⟨{σ | ∃ h : σ ∈ HS.piece 2 .deSitter, (dsLabelHomeo ⟨σ, h⟩).1.1 ∈ arcI}, by
    have : {σ | ∃ h : σ ∈ HS.piece 2 .deSitter, (dsLabelHomeo ⟨σ, h⟩).1.1 ∈ arcI} =
        HS.piece 2 .deSitter ∩ {σ | 0 < hsTorusX σ} := by
      ext σ
      exact ⟨fun ⟨h, h'⟩ => ⟨h, (label_mem_arcI h).1 h'⟩,
        fun h => ⟨h.1, (label_mem_arcI h.1).2 h.2⟩⟩
    rw [this]
    exact HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)⟩

theorem mem_domW {σ : HS 2} : σ ∈ domW ↔ σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ :=
  ⟨fun ⟨h, h'⟩ => ⟨h, (label_mem_arcI h).1 h'⟩, fun h => ⟨h.1, (label_mem_arcI h.1).2 h.2⟩⟩

/-- **`W` is « the region in `dS²` bounded by two `γ₀`-invariant isotropic geodesics »**
(l.2111–2112): the two leaves `leafOver 1 n₊`, `leafOver 1 n₋` are invariant under `γ₀ = B_ζ`, and
`W` is the component of each of its points in `dS²` minus these two leaves. -/
theorem domW_eq_component (ζ : ℝ) :
    (∀ n ∈ ({hsTorusNPlus, hsTorusNMinus} : Set (HS.piece 2 .bdPlus)), ∀ σ : HS 2,
      HS.boost (1 : Fin 2) ζ • σ ∈ leafOver 1 (one_pow 2) n ↔ σ ∈ leafOver 1 (one_pow 2) n) ∧
    (domW : Set (HS 2)).Nonempty ∧ ∀ σ ∈ domW, (domW : Set (HS 2)) =
      connectedComponentIn (HS.piece 2 .deSitter \ (leafOver 1 (one_pow 2) hsTorusNPlus ∪
        leafOver 1 (one_pow 2) hsTorusNMinus)) σ := by
  have hB : ∀ n ∈ ({hsTorusNPlus, hsTorusNMinus} : Set (HS.piece 2 .bdPlus)),
      HS.boost (1 : Fin 2) ζ • n = n := fun n hn => by
    rcases eq_or_ne ζ 0 with rfl | hζ
    · rw [boost_one_zero, one_smul]
    · exact (boost_fixed_iff hζ n).2 hn
  have hl : ∀ (n : HS.piece 2 .bdPlus) (σ : HS 2), σ ∈ leafOver 1 (one_pow 2) n ↔
      σ ∈ HS.piece 2 .deSitter ∧ σ ∈ closure (leafOver 1 (one_pow 2) n) := by
    intro n σ
    rw [mem_closure_leafOver_iff]
    exact ⟨fun ⟨h, hd, hι⟩ => ⟨hd, h, hι⟩, fun ⟨hd, h, hι⟩ => ⟨h, hd, hι⟩⟩
  refine ⟨fun n hn σ => ?_, ⟨_, mem_domW.2 ⟨hsDSPt_mem_deSitter true (0, 0), by
    simpa [hsTorusSgn] using sgn_mul_hsTorusX_hsDSPt true (0, 0)⟩⟩,
    fun σ hσ => ?_⟩
  · have h := smul_mem_closure_leafOver_iff (HS.boost (1 : Fin 2) ζ) n (σ := σ)
    rw [hB n hn] at h
    rw [hl, hl, h, HS.smul_mem_piece_iff]
  · have hset : HS.piece 2 .deSitter \ (leafOver 1 (one_pow 2) hsTorusNPlus ∪
        leafOver 1 (one_pow 2) hsTorusNMinus) =
        {σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} ∪
          {σ | σ ∈ HS.piece 2 .deSitter ∧ hsTorusX σ < 0} := by
      ext τ
      have hΩ : τ ∈ (hsTorusOmega : Set (HS 2)) ↔ τ ∈ (closure (leafOver 1 (one_pow 2)
          hsTorusNPlus) ∪ closure (leafOver 1 (one_pow 2) hsTorusNMinus))ᶜ := by
        rw [hsTorusOmega_eq_compl]
      constructor
      · rintro ⟨hd, hn⟩
        have : τ ∈ (hsTorusOmega : Set (HS 2)) := hΩ.2 fun h => hn
          (h.imp (fun h => (hl _ _).2 ⟨hd, h⟩) fun h => (hl _ _).2 ⟨hd, h⟩)
        exact (lt_or_gt_of_ne ((mem_hsTorusOmega_iff_of_mem_closedDS
          (mem_closedDS_of_mem_deSitter hd)).1 this)).symm.imp (fun h => ⟨hd, h⟩) fun h => ⟨hd, h⟩
      · intro h
        have hd : τ ∈ HS.piece 2 .deSitter := h.elim (·.1) (·.1)
        refine ⟨hd, fun hn => hΩ.1 ((mem_hsTorusOmega_iff_of_mem_closedDS
          (mem_closedDS_of_mem_deSitter hd)).2 (h.elim (·.2.ne') (·.2.ne))) ?_⟩
        exact hn.imp (fun h => ((hl _ _).1 h).2) fun h => ((hl _ _).1 h).2
    have hW : (domW : Set (HS 2)) = {σ | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} :=
      Set.ext fun _ => mem_domW
    have hp : IsPreconnected {σ : HS 2 | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} := by
      rw [← image_val_hsTorusWI (ζ := ζ)]
      exact isPreconnected_hsTorusWI.image _ HSTorus.continuous_val.continuousOn
    have ho₁ : IsOpen {σ : HS 2 | σ ∈ HS.piece 2 .deSitter ∧ 0 < hsTorusX σ} :=
      HS.isOpen_deSitter.inter (isOpen_lt continuous_const continuous_hsTorusX)
    have ho₂ : IsOpen {σ : HS 2 | σ ∈ HS.piece 2 .deSitter ∧ hsTorusX σ < 0} :=
      HS.isOpen_deSitter.inter (isOpen_lt continuous_hsTorusX continuous_const)
    rw [hset, hW, connectedComponentIn_union_open_left ho₁ ho₂
      (Set.disjoint_left.2 fun v h h' => lt_asymm h.2 h'.2) (mem_domW.1 hσ),
      hp.connectedComponentIn (mem_domW.1 hσ)]

/-- `W` is invariant under the boosts `B_a`. -/
theorem smul_mem_domW (a : ℝ) {σ : HS 2} (h : σ ∈ domW) : HS.boost (1 : Fin 2) a • σ ∈ domW := by
  obtain ⟨hd, hX⟩ := mem_domW.1 h
  obtain ⟨c, hc, hcX⟩ := hsTorusX_boost a (mem_closedDS_of_mem_deSitter hd)
  exact mem_domW.2 ⟨(HS.smul_mem_piece_iff _).2 hd, by rw [hcX]; positivity⟩

/-- **`W` with the action of `⟨γ₀⟩ ≅ ℤ`**, `γ₀ = B_ζ` (a type synonym carrying `ζ`). -/
def WSpace (_ζ : ℝ) : Type := domW

namespace WSpace

variable {ζ : ℝ}

instance : TopologicalSpace (WSpace ζ) := inferInstanceAs (TopologicalSpace domW)

/-- The point of `HS²` under a point of `W`. -/
def val (w : WSpace ζ) : HS 2 := Subtype.val (p := (· ∈ domW)) w

theorem val_mem (w : WSpace ζ) : w.val ∈ domW := Subtype.prop w

theorem ext {v w : WSpace ζ} (h : v.val = w.val) : v = w := Subtype.ext h

theorem continuous_val : Continuous (val : WSpace ζ → HS 2) := continuous_subtype_val

/-- **`ℤ` acting on `W` by `n • σ = B_{nζ} σ = γ₀ⁿ σ`** (`val_smul_eq_zpow`). -/
instance mulAction : MulAction (Multiplicative ℤ) (WSpace ζ) where
  smul n w := (⟨HS.boost (1 : Fin 2) (n.toAdd * ζ) • w.val, smul_mem_domW _ w.val_mem⟩ : domW)
  one_smul w := ext <| by
    change HS.boost (1 : Fin 2) ((1 : Multiplicative ℤ).toAdd * ζ) • w.val = w.val
    rw [toAdd_one, Int.cast_zero, zero_mul, boost_one_zero, one_smul]
  mul_smul a b w := ext <| by
    change HS.boost (1 : Fin 2) ((a * b).toAdd * ζ) • w.val =
      HS.boost (1 : Fin 2) (a.toAdd * ζ) • HS.boost (1 : Fin 2) (b.toAdd * ζ) • w.val
    rw [toAdd_mul, Int.cast_add, add_mul, boost_one_add, mul_smul]

theorem val_smul (n : Multiplicative ℤ) (w : WSpace ζ) :
    (n • w).val = HS.boost (1 : Fin 2) (n.toAdd * ζ) • w.val := rfl

/-- The inclusion `W ⊆ Ω`. -/
def incl (w : WSpace ζ) : HSTorus ζ :=
  HSTorus.mk ζ w.val (mem_hsTorusOmega_of_mem_deSitter (mem_domW.1 w.val_mem).1
    (mem_domW.1 w.val_mem).2.ne')

theorem val_incl (w : WSpace ζ) : w.incl.val = w.val := rfl

theorem incl_smul (n : Multiplicative ℤ) (w : WSpace ζ) : (n • w).incl = n • w.incl := rfl

/-- The action is by the powers of `γ₀ = B_ζ`. -/
theorem val_smul_eq_zpow (n : Multiplicative ℤ) (w : WSpace ζ) :
    (n • w).val = HS.boost (1 : Fin 2) ζ ^ n.toAdd • w.val :=
  HSTorus.val_smul_eq_zpow n w.incl

theorem isOpenEmbedding_incl : IsOpenEmbedding (incl : WSpace ζ → HSTorus ζ) := by
  have hv : IsOpenEmbedding (HSTorus.val : HSTorus ζ → HS 2) :=
    hsTorusOmega.isOpen.isOpenEmbedding_subtypeVal
  exact (IsOpenEmbedding.of_comp_iff incl hv).1 domW.isOpen.isOpenEmbedding_subtypeVal

theorem incl_injective : Function.Injective (incl : WSpace ζ → HSTorus ζ) :=
  isOpenEmbedding_incl.injective

instance : ContinuousConstSMul (Multiplicative ℤ) (WSpace ζ) :=
  ⟨fun _ => Continuous.subtype_mk ((continuous_const_smul _).comp continuous_subtype_val) _⟩

theorem smul_free (hζ : 0 < ζ) (n : Multiplicative ℤ) (w : WSpace ζ) (h : n • w = w) : n = 1 :=
  HSTorus.smul_free hζ n w.incl (by rw [← incl_smul, h])

theorem smul_disc (hζ : 0 < ζ) (w : WSpace ζ) : ∃ U ∈ 𝓝 w, ∀ γ : Multiplicative ℤ,
    ((γ • ·) '' U ∩ U).Nonempty → γ • w = w := by
  obtain ⟨U, hU, h⟩ := HSTorus.smul_disc hζ w.incl
  refine ⟨incl ⁻¹' U, isOpenEmbedding_incl.continuous.continuousAt hU, fun γ hγ => ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hγ
  exact incl_injective ((incl_smul γ w).trans (h γ ⟨_, ⟨z.incl, hz, rfl⟩, hz'⟩))

end WSpace

variable {ζ : ℝ}

/-- The HS-structure of `HS²` restricted to `W`. -/
def wStructure (ζ : ℝ) : SingularHSStructure (WSpace ζ) :=
  (SingularHSStructure.ofHSSurface (HS 2)).restrictTo domW

/-- The identity chart of `W`. -/
def wChart (w : WSpace ζ) : OpenPartialHomeomorph (WSpace ζ) (HS 2) :=
  (OpenPartialHomeomorph.refl (HS 2)).subtypeRestr (s := domW) ⟨w⟩

theorem wChart_mem (w : WSpace ζ) : wChart w ∈ (wStructure ζ).atlas :=
  ⟨_, SingularHSStructure.mem_atlas_ofHSSurface_hs2.2 rfl, ⟨w⟩, rfl⟩

theorem wChart_apply (w v : WSpace ζ) : wChart w v = v.val := rfl

theorem wChart_source (w : WSpace ζ) : (wChart w).source = univ := by
  rw [wChart, OpenPartialHomeomorph.subtypeRestr_source]
  rfl

theorem wStructure_atlas_apply {e : OpenPartialHomeomorph (WSpace ζ) (HS 2)}
    (he : e ∈ (wStructure ζ).atlas) (w : WSpace ζ) : e w = w.val := by
  obtain ⟨e₀, he₀, h, rfl⟩ := he
  rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he₀]
  rfl

theorem isQuotientAction_w (hζ : 0 < ζ) : (wStructure ζ).IsQuotientAction (Multiplicative ℤ) := by
  refine ⟨fun γ => ⟨fun x _ => Iff.rfl, fun x _ _ e he _ e' he' _ => ?_⟩, WSpace.smul_disc hζ,
    fun x _ γ hγ => WSpace.smul_free hζ γ x hγ⟩
  refine ⟨HS.boost (1 : Fin 2) (γ.toAdd * ζ), Eventually.of_forall fun y => ?_⟩
  change e' (γ • y) = _ • e y
  rw [wStructure_atlas_apply he', wStructure_atlas_apply he, WSpace.val_smul]

/-- The space `T′ = W/⟨γ₀⟩` (l.2112, l.2163–2164). -/
abbrev TPrime (ζ : ℝ) : Type := Orbits (Multiplicative ℤ) (WSpace ζ)

/-- **The surface `T′ = W/⟨γ₀⟩`**: the quotient of record (DEC-281) of `W` by `γ₀ = B_ζ`. -/
def tPrime (hζ : 0 < ζ) : SingularHSStructure (TPrime ζ) :=
  (wStructure ζ).quotient (Multiplicative ℤ) (isQuotientAction_w hζ)

@[simp] theorem tPrime_sing (hζ : 0 < ζ) : (tPrime hζ).sing = ∅ := by
  have h : (wStructure ζ).sing = ∅ := rfl
  rw [tPrime, SingularHSStructure.quotient_sing, h, image_empty]

/-- `T′ → D_I`, `[σ] ↦ [σ]`. -/
def tPrimeMap (ζ : ℝ) : TPrime ζ → regionI ζ :=
  Quotient.lift (fun w : WSpace ζ => (⟨orbitMk (Multiplicative ℤ) w.incl,
    ⟨w.incl, mem_domW.1 w.val_mem, rfl⟩⟩ : regionI ζ)) (by
    rintro a b h
    obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 h
    refine Subtype.ext ?_
    have hn' : n • b = a := hn
    show orbitMk (Multiplicative ℤ) a.incl = orbitMk _ b.incl
    rw [← hn', WSpace.incl_smul, orbitMk_smul])

theorem tPrimeMap_mk (w : WSpace ζ) :
    (tPrimeMap ζ (orbitMk (Multiplicative ℤ) w) : Tor ζ) = orbitMk (Multiplicative ℤ) w.incl := rfl

theorem continuous_tPrimeMap : Continuous (tPrimeMap ζ) :=
  continuous_quot_lift _ ((continuous_quot_mk.comp
    WSpace.isOpenEmbedding_incl.continuous).subtype_mk _)

theorem isOpenMap_tPrimeMap : IsOpenMap (tPrimeMap ζ) := by
  intro U hU
  have h1 : IsOpen (orbitMk (Multiplicative ℤ) ⁻¹' U : Set (WSpace ζ)) :=
    hU.preimage continuous_quot_mk
  have h2 : IsOpen (orbitMk (Multiplicative ℤ) ''
      (WSpace.incl '' (orbitMk (Multiplicative ℤ) ⁻¹' U : Set (WSpace ζ))) : Set (Tor ζ)) :=
    isOpenMap_quotient_mk'_mul (Γ := Multiplicative ℤ) (T := HSTorus ζ) _
      (WSpace.isOpenEmbedding_incl.isOpenMap _ h1)
  convert h2.preimage (continuous_subtype_val (p := fun p => p ∈ regionI ζ)) using 1
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    induction q using Quotient.inductionOn with | _ w =>
    exact ⟨_, ⟨w, hq, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, h⟩
    exact ⟨_, hw, Subtype.ext h⟩

theorem bijective_tPrimeMap : Function.Bijective (tPrimeMap ζ) := by
  constructor
  · intro p q
    induction p using Quotient.inductionOn with | _ v =>
    induction q using Quotient.inductionOn with | _ w =>
    intro h
    obtain ⟨n, hn⟩ := exists_smul_eq_of_orbitMk_eq
      (show orbitMk (Multiplicative ℤ) v.incl = orbitMk _ w.incl from congrArg Subtype.val h)
    rw [← WSpace.incl_smul] at hn
    show orbitMk (Multiplicative ℤ) v = orbitMk _ w
    rw [← WSpace.incl_injective hn, orbitMk_smul]
  · rintro ⟨_, ⟨x, hx, rfl⟩⟩
    exact ⟨orbitMk (Multiplicative ℤ) ((⟨x.val, mem_domW.2 hx⟩ : domW) : WSpace ζ), rfl⟩

/-- **`T′ ≃ₜ D_I`**, `[σ] ↦ [σ]`. -/
def tPrimeHomeo (ζ : ℝ) : TPrime ζ ≃ₜ regionI ζ :=
  (Equiv.ofBijective _ bijective_tPrimeMap).toHomeomorphOfContinuousOpen continuous_tPrimeMap
    isOpenMap_tPrimeMap

theorem tPrimeHomeo_mk (w : WSpace ζ) :
    (tPrimeHomeo ζ (orbitMk (Multiplicative ℤ) w) : Tor ζ) =
      orbitMk (Multiplicative ℤ) w.incl := rfl

/-- **`T′` is isometric to `D_I`** (l.2163–2164): `[σ] ↦ [σ]` is an HS-isomorphism of `T′ = W/⟨γ₀⟩`
onto the de Sitter region `D_I` of the torus, with the structure restricted from the torus. -/
theorem isIso_tPrimeHomeo (hζ : 0 < ζ) :
    (tPrime hζ).IsIso ((hsTorusQuotient hζ).restrictTo (regionI ζ))
      (tPrimeHomeo ζ).toOpenPartialHomeomorph := by
  refine ⟨fun x _ => by simp [SingularHSStructure.restrictTo], fun p _ _ e he hpe e' he' hpe' => ?_⟩
  obtain ⟨e₀', he₀', h', rfl⟩ := he'
  rw [OpenPartialHomeomorph.subtypeRestr_source] at hpe'
  induction p using Quotient.inductionOn with | _ w =>
  obtain ⟨ψ, hwψ, hψ, hI⟩ := SingularHSStructure.exists_isIso_quotient_of_free
    (isQuotientAction_w hζ) (WSpace.smul_free hζ) w
  obtain ⟨g₁, hg₁⟩ := hI.2 w hwψ (notMem_empty _) _ (wChart_mem w) (by rw [wChart_source]; trivial)
    e he (by rw [hψ]; exact hpe)
  rw [hψ] at hg₁
  obtain ⟨g₂, hg₂⟩ := chart_reading hζ he₀' w.incl hpe'
  have hg₂' := WSpace.isOpenEmbedding_incl.continuous.continuousAt.eventually hg₂
  refine ⟨g₂ * g₁⁻¹, ?_⟩
  have ho : IsOpenMap (orbitMk (Multiplicative ℤ) : WSpace ζ → TPrime ζ) :=
    isOpenMap_quotient_mk'_mul
  refine ho.nhds_le w (Filter.mem_map.2 ?_)
  filter_upwards [hg₁, hg₂'] with v h1 h2
  show e₀' (orbitMk (Multiplicative ℤ) v.incl) = (g₂ * g₁⁻¹) • e (orbitMk (Multiplicative ℤ) v)
  rw [h1, h2, mul_smul, wChart_apply, inv_smul_smul]
  rfl

/-- `T′ ≃ₜ D_J`, `[σ] ↦ τ [σ]`, `τ` the involution of the torus of `GX.TorusSwap.swap_spec`. -/
def tPrimeHomeoJ (ζ : ℝ) : TPrime ζ ≃ₜ regionJ ζ := (tPrimeHomeo ζ).trans (swapRegionHomeo ζ)

/-- **`T′` is isometric to `D_J`** (l.2163–2164: « two de Sitter regions isometric to the region
`T′` »). -/
theorem isIso_tPrimeHomeoJ (hζ : 0 < ζ) :
    (tPrime hζ).IsIso ((hsTorusQuotient hζ).restrictTo (regionJ ζ))
      (tPrimeHomeoJ ζ).toOpenPartialHomeomorph := by
  have h := (isIso_tPrimeHomeo hζ).trans (isIso_swapRegion hζ)
  have e : (tPrimeHomeoJ ζ).toOpenPartialHomeomorph =
      (tPrimeHomeo ζ).toOpenPartialHomeomorph.trans
        (swapRegionHomeo ζ).toOpenPartialHomeomorph := by
    ext x <;> simp [tPrimeHomeoJ]
  rw [e]
  exact h

end Model

/-! ## 5. The compact leaves of `𝓕₂` on the torus -/

section CompactLeaves

variable {ζ : ℝ}

/-- **An arc of a leaf of `𝓕₂` of `HS²` contained in `Ω`** gives a future arc of the torus. -/
theorem isoFutLeafRel_isoCurve (hζ : 0 < ζ) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {s t : ℝ}
    (hst : s ≤ t) (hU : ∀ r ∈ Icc s t, isoCurve 1 σ r ∈ hsTorusOmega) :
    (hsTorusQuotient hζ).IsoFutLeafRel 1
      (orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (hU s ⟨le_rfl, hst⟩)))
      (orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (hU t ⟨hst, le_rfl⟩))) := by
  have hm := fun r => PosposLeaf.clampI_mem hst r
  have h1 : (hsTorusStructure ζ).IsoFutArc 1 (HSTorus.mk ζ _ (hU s ⟨le_rfl, hst⟩))
      (HSTorus.mk ζ _ (hU t ⟨hst, le_rfl⟩)) := by
    refine ⟨hsTorusChart ζ (HSTorus.mk ζ _ (hU s ⟨le_rfl, hst⟩)), hsTorusChart_mem ζ _,
      isoCurve_mem_deSitter (one_pow 2) hσ s,
      fun r => HSTorus.mk ζ _ (hU _ (hm r)), s, t, hst,
      (Continuous.subtype_mk ((continuous_isoCurve (one_pow 2) hσ).comp
        (PosposLeaf.continuous_clampI s t)) _).continuousOn,
      HSTorus.ext (congrArg (isoCurve 1 σ) (PosposLeaf.clampI_of_mem ⟨le_rfl, hst⟩)),
      HSTorus.ext (congrArg (isoCurve 1 σ) (PosposLeaf.clampI_of_mem ⟨hst, le_rfl⟩)),
      fun r _ => ⟨by rw [hsTorusChart_source]; trivial, ?_⟩, fun r _ r' _ hrr => ?_⟩
    · show isoCurve 1 σ _ ∈ isoLeaf 1 (isoCurve 1 σ s)
      rw [isoLeaf_eq_of_mem (one_pow 2) hσ (isoCurve_mem_isoLeaf 1 σ s)]
      exact isoCurve_mem_isoLeaf 1 σ _
    · exact (dsLe_isoCurve_iff (one_pow 2) hσ).2 (PosposLeaf.monotone_clampI s t hrr)
  exact SingularHSStructure.IsoFutLeafRel.quotient (isQuotientAction_hsTorus hζ) (one_pow 2)
    (Relation.TransGen.single h1)

/-- The classes of the points `isoCurve 1 σ s`, `s ∈ J`. -/
def curveSet (ζ : ℝ) (σ : HS 2) (J : Set ℝ) : Set (Tor ζ) :=
  orbitMk (Multiplicative ℤ) '' {x : HSTorus ζ | ∃ s ∈ J, isoCurve 1 σ s = x.val}

/-- **A closed piece of a leaf is a leaf**: `J` an interval of parameters whose points lie in `Ω`,
each with a neighbourhood which the curve enters only at parameters of `J`; if `curveSet ζ σ J` is
closed, it is the leaf of `𝓕₂` through each of its points. -/
theorem isoFolLeaf_eq_curveSet (hζ : 0 < ζ) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) {J : Set ℝ}
    (hJ : J.OrdConnected) (hJo : ∀ s ∈ J, ∃ N ∈ 𝓝 (isoCurve 1 σ s), ∀ t, isoCurve 1 σ t ∈ N → t ∈ J)
    (hJΩ : ∀ s ∈ J, isoCurve 1 σ s ∈ hsTorusOmega) (hcl : IsClosed (curveSet ζ σ J))
    {p : Tor ζ} (hp : p ∈ curveSet ζ σ J) :
    (hsTorusQuotient hζ).isoFolLeaf 1 p = curveSet ζ σ J := by
  apply subset_antisymm
  · refine PosposClosedLeaves.isoFolLeaf_subset_of_local (one_pow 2) hcl ?_ hp
    rintro _ ⟨x, ⟨s, hs, hsx⟩, rfl⟩ e he hpe
    obtain ⟨g, hg⟩ := chart_reading hζ he x hpe
    obtain ⟨N, hN, hNJ⟩ := hJo s hs
    rw [hsx] at hN
    have hN' : ∀ᶠ y : HSTorus ζ in 𝓝 x, y.val ∈ N :=
      HSTorus.continuous_val.continuousAt.eventually hN
    refine eventually_orbitMk ((hg.and hN').mono fun y hy _ hz => ?_)
    have hxd : x.val ∈ HS.piece 2 .deSitter := hsx ▸ isoCurve_mem_deSitter (one_pow 2) hσ s
    rw [hg.self_of_nhds, hy.1, ← smul_isoLeaf (one_pow 2) g hxd] at hz
    obtain ⟨ρ, hρ, h⟩ := hz
    rw [smul_left_cancel g h, isoLeaf_eq_of_mem (one_pow 2) hσ
      (hsx ▸ isoCurve_mem_isoLeaf 1 σ s : x.val ∈ isoLeaf 1 σ)] at hρ
    obtain ⟨t, ht⟩ := hρ
    have ht' : isoCurve 1 σ t = y.val := ht
    exact ⟨y, ⟨t, hNJ t (by rw [ht']; exact hy.2), ht'⟩, rfl⟩
  · obtain ⟨x, ⟨s, hs, hsx⟩, rfl⟩ := hp
    rintro _ ⟨y, ⟨t, ht, hty⟩, rfl⟩
    have ex : x = HSTorus.mk ζ _ (hJΩ s hs) := HSTorus.ext hsx.symm
    have ey : y = HSTorus.mk ζ _ (hJΩ t ht) := HSTorus.ext hty.symm
    rw [ex, ey]
    rcases le_total s t with h | h
    · exact (isoFutLeafRel_isoCurve hζ hσ h fun r hr => hJΩ r (hJ.out hs ht hr)).isoLeafRel
    · exact SingularHSStructure.isoLeafRel_symm (one_pow 2)
        (isoFutLeafRel_isoCurve hζ hσ h fun r hr => hJΩ r (hJ.out ht hs hr)).isoLeafRel

/-- The range of a closed causal curve of the torus is compact. -/
theorem isCompact_range_loop (hζ : 0 < ζ) {γ : ℝ → Tor ζ}
    (h : (hsTorusQuotient hζ).IsClosedCausalCurve γ) : IsCompact (range γ) := by
  rw [← Function.Periodic.image_Icc h.2.1 one_pos 0]
  exact isCompact_Icc.image h.1.1

theorem ordConnected_sgn (i : Bool) : ({s : ℝ | 0 < hsTorusSgn i * s}).OrdConnected := by
  refine ⟨fun a ha b hb c hc => ?_⟩
  have ha' : 0 < hsTorusSgn i * a := ha
  have hb' : 0 < hsTorusSgn i * b := hb
  show 0 < hsTorusSgn i * c
  cases i
  · simp only [hsTorusSgn, Bool.false_eq_true, if_false] at *; linarith [hc.2]
  · simp only [hsTorusSgn, if_true] at *; linarith [hc.1]

/-- **A closed causal curve which runs over a half-leaf is a leaf**: `X` has sign `i` at the
parameter `s` of the leaf of `σ` exactly when `s` has sign `j`, and `γ` runs over these parameters.
-/
theorem isoFolLeaf_eq_of_X (hζ : 0 < ζ) {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter) (i j : Bool)
    (hX : ∀ s, 0 < hsTorusSgn i * hsTorusX (isoCurve 1 σ s) ↔ 0 < hsTorusSgn j * s)
    {γ : ℝ → Tor ζ} (hγ : (hsTorusQuotient hζ).IsClosedCausalCurve γ)
    (hr : range γ = curveSet ζ σ {s | 0 < hsTorusSgn j * s}) (r : ℝ) :
    (hsTorusQuotient hζ).isoFolLeaf 1 (γ r) = range γ := by
  haveI := t2Space_hsTorusOrbits hζ
  rw [hr]
  refine isoFolLeaf_eq_curveSet hζ hσ (ordConnected_sgn j) (fun s hs => ?_) (fun s hs => ?_)
    (hr ▸ (isCompact_range_loop hζ hγ).isClosed) (hr ▸ ⟨r, rfl⟩)
  · exact ⟨{τ | 0 < hsTorusSgn i * hsTorusX τ}, (isOpen_lt continuous_const
      (continuous_const.mul continuous_hsTorusX)).mem_nhds ((hX s).2 hs), fun t ht => (hX t).1 ht⟩
  · exact mem_hsTorusOmega_of_mem_deSitter (isoCurve_mem_deSitter (one_pow 2) hσ s) fun h => by
      have := (hX s).2 hs
      rw [h, mul_zero] at this
      exact lt_irrefl _ this

/-- **The first closed curve of `D_i`** (`GX.hsTorusLoopI`, `GX.hsTorusLoopJ`), on `[(s, 1, s)]`. -/
def loopE (ζ : ℝ) (i : Bool) : ℝ → Tor ζ := cond i (hsTorusLoopI ζ) (hsTorusLoopJ ζ)

/-- **The second closed curve of `D_i`** (`GX.hsTorusLoopI'`, `GX.hsTorusLoopJ'`), on
`[(s, −1, −s)]`. -/
def loopE' (ζ : ℝ) (i : Bool) : ℝ → Tor ζ := cond i (hsTorusLoopI' ζ) (hsTorusLoopJ' ζ)

theorem exists_exp_eq (hζ : 0 < ζ) {s : ℝ} (hs : 0 < s) : ∃ r, Real.exp (ζ * r) = s :=
  ⟨Real.log s / ζ, by rw [mul_div_cancel₀ _ hζ.ne', Real.exp_log hs]⟩

theorem exists_neg_exp_eq (hζ : 0 < ζ) {s : ℝ} (hs : s < 0) : ∃ r, -Real.exp (-(ζ * r)) = s := by
  obtain ⟨r, hr⟩ := exists_exp_eq hζ (neg_pos.2 hs)
  exact ⟨-r, by rw [mul_neg, neg_neg, hr, neg_neg]⟩

theorem range_loopE (hζ : 0 < ζ) (i : Bool) :
    range (loopE ζ i) = curveSet ζ SingularHSStructure.isoBasePt {s | 0 < hsTorusSgn i * s} := by
  apply subset_antisymm
  · rintro _ ⟨r, rfl⟩
    cases i
    · exact ⟨_, ⟨-Real.exp (-(ζ * r)), by simpa [hsTorusSgn] using Real.exp_pos _, rfl⟩, rfl⟩
    · exact ⟨_, ⟨Real.exp (ζ * r), by simpa [hsTorusSgn] using Real.exp_pos _, rfl⟩, rfl⟩
  · rintro _ ⟨x, ⟨s, hs, hsx⟩, rfl⟩
    have hs' : 0 < hsTorusSgn i * s := hs
    cases i
    · obtain ⟨r, rfl⟩ := exists_neg_exp_eq hζ (s := s) (by simpa [hsTorusSgn] using hs')
      exact ⟨r, congrArg _ (Subtype.ext hsx)⟩
    · obtain ⟨r, rfl⟩ := exists_exp_eq hζ (s := s) (by simpa [hsTorusSgn] using hs')
      exact ⟨r, congrArg _ (Subtype.ext hsx)⟩

theorem range_loopE' (hζ : 0 < ζ) (i : Bool) :
    range (loopE' ζ i) = curveSet ζ hsTorusNegE1 {s | 0 < hsTorusSgn (!i) * s} := by
  apply subset_antisymm
  · rintro _ ⟨r, rfl⟩
    cases i
    · exact ⟨_, ⟨Real.exp (ζ * r), by simpa [hsTorusSgn] using Real.exp_pos _, rfl⟩, rfl⟩
    · exact ⟨_, ⟨-Real.exp (-(ζ * r)), by simpa [hsTorusSgn] using Real.exp_pos _, rfl⟩, rfl⟩
  · rintro _ ⟨x, ⟨s, hs, hsx⟩, rfl⟩
    have hs' : 0 < hsTorusSgn (!i) * s := hs
    cases i
    · obtain ⟨r, rfl⟩ := exists_exp_eq hζ (s := s) (by simpa [hsTorusSgn] using hs')
      exact ⟨r, congrArg _ (Subtype.ext hsx)⟩
    · obtain ⟨r, rfl⟩ := exists_neg_exp_eq hζ (s := s) (by simpa [hsTorusSgn] using hs')
      exact ⟨r, congrArg _ (Subtype.ext hsx)⟩

theorem isClosedCausalCurve_loops (hζ : 0 < ζ) (i : Bool) :
    (hsTorusQuotient hζ).IsClosedCausalCurve (loopE ζ i) ∧
      (hsTorusQuotient hζ).IsClosedCausalCurve (loopE' ζ i) := by
  cases i
  · exact ⟨isClosedCausalCurve_hsTorusLoopJ hζ, isClosedCausalCurve_hsTorusLoopJ' hζ⟩
  · exact ⟨isClosedCausalCurve_hsTorusLoopI hζ, isClosedCausalCurve_hsTorusLoopI' hζ⟩

/-- **The closed curves of `GX.hsTorusQuotient_spec` are leaves of `𝓕₂`** (l.2127–2128: « two
compact leaves. These leaves are CCC »). -/
theorem isoFolLeaf_loops (hζ : 0 < ζ) (i : Bool) (r : ℝ) :
    (hsTorusQuotient hζ).isoFolLeaf 1 (loopE ζ i r) = range (loopE ζ i) ∧
      (hsTorusQuotient hζ).isoFolLeaf 1 (loopE' ζ i r) = range (loopE' ζ i) := by
  constructor
  · refine isoFolLeaf_eq_of_X hζ SingularHSStructure.isoBasePt_mem i i (fun s => ?_)
      (isClosedCausalCurve_loops hζ i).1 (range_loopE hζ i) r
    obtain ⟨c, hc, h⟩ := hsTorusX_dsMisnerLeaf s
    rw [show hsTorusX (isoCurve 1 SingularHSStructure.isoBasePt s) = c * s from h,
      show hsTorusSgn i * (c * s) = c * (hsTorusSgn i * s) by ring]
    exact mul_pos_iff_of_pos_left hc
  · refine isoFolLeaf_eq_of_X hζ hsTorusNegE1_mem i (!i) (fun s => ?_)
      (isClosedCausalCurve_loops hζ i).2 (range_loopE' hζ i) r
    obtain ⟨c, hc, h⟩ := hsTorusX_hsTorusLeaf' s
    rw [show hsTorusX (isoCurve 1 hsTorusNegE1 s) = -(c * s) from h, hsTorusSgn_not,
      show hsTorusSgn i * -(c * s) = c * (-hsTorusSgn i * s) by ring]
    exact mul_pos_iff_of_pos_left hc

/-- `τ` (`GX.hsTorusTau`, invariant under the boosts `B_a`) on the torus. -/
def tauQ (ζ : ℝ) : Tor ζ → ℝ :=
  Quotient.lift (fun x : HSTorus ζ => hsTorusTau x.val) (by
    rintro a b h
    obtain ⟨n, hn⟩ := MulAction.orbitRel_apply.1 h
    have hn' : n • b = a := hn
    rw [← hn', HSTorus.val_smul]
    exact hsTorusTau_boost _ _)

theorem continuousAt_tauQ {x : HSTorus ζ} (hx : x.val ∈ HS.piece 2 .deSitter) :
    ContinuousAt (tauQ ζ) (orbitMk (Multiplicative ℤ) x) := by
  have ho : IsOpen {σ : HS 2 | Causal.Flat.minkQ (σ : Causal.Minkowski 2) ≠ 0} :=
    isOpen_ne_fun (Causal.Flat.continuous_minkQ.comp continuous_subtype_val) continuous_const
  have h1 : ContinuousAt (fun y : HSTorus ζ => hsTorusTau y.val) x :=
    ContinuousAt.comp (g := hsTorusTau) (continuousOn_hsTorusTau.continuousAt
      (ho.mem_nhds (show _ ≠ (0 : ℝ) from (show (0 : ℝ) < _ from hx).ne')))
      HSTorus.continuous_val.continuousAt
  exact fun N hN => eventually_orbitMk (P := fun p => tauQ ζ p ∈ N) (h1 hN)

/-- **A compact leaf of `𝓕₂` of the torus runs along a direction fixed by the boosts**: at a point
where `τ` is maximal on it, `isoDir 1` has no component along the axis `X` (`τ` is affine along the
leaf). -/
theorem exists_fixed_dir (hζ : 0 < ζ) {p : Tor ζ} (hp : p ∈ (hsTorusQuotient hζ).regDeSitter)
    (hK : IsCompact ((hsTorusQuotient hζ).isoFolLeaf 1 p)) :
    ∃ x : HSTorus ζ, x.val ∈ HS.piece 2 .deSitter ∧
      orbitMk (Multiplicative ℤ) x ∈ (hsTorusQuotient hζ).isoFolLeaf 1 p ∧
      (isoDir 1 ((x.val : HS 2) : Causal.Minkowski 2)).2 0 = 0 := by
  have hrep : ∀ q ∈ (hsTorusQuotient hζ).isoFolLeaf 1 p, ∃ x : HSTorus ζ,
      x.val ∈ HS.piece 2 .deSitter ∧ orbitMk (Multiplicative ℤ) x = q := fun q hq => by
    have h := SingularHSStructure.isoFolLeaf_subset_regDeSitter (one_pow 2) hq
    rw [← SingularHSStructure.regPiece_deSitter, hsTorusQuotient_regPiece] at h
    exact h
  obtain ⟨q, hq, hmax⟩ := hK.exists_isMaxOn ⟨p, SingularHSStructure.mem_isoFolLeaf_self hp⟩
    (f := tauQ ζ) fun q hq => by
      obtain ⟨x, hx, rfl⟩ := hrep q hq
      exact (continuousAt_tauQ hx).continuousWithinAt
  obtain ⟨x, hx, rfl⟩ := hrep q hq
  refine ⟨x, hx, hq, ?_⟩
  by_contra hne
  set n := (isoDir 1 ((x.val : HS 2) : Causal.Minkowski 2)).2 0 with hn
  -- the curve stays in `Ω` for small parameters
  have hc := continuous_isoCurve (one_pow 2) hx
  have h0 : isoCurve 1 x.val 0 ∈ hsTorusOmega := by rw [isoCurve_zero]; exact x.val_mem
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
    (hc.continuousAt.eventually (hsTorusOmega.isOpen.mem_nhds h0))
  have hU : ∀ s, |s| < δ → isoCurve 1 x.val s ∈ hsTorusOmega := fun s hs =>
    hball (by rwa [Real.dist_eq, sub_zero])
  have hx0 : ∀ h : isoCurve 1 x.val 0 ∈ hsTorusOmega, HSTorus.mk ζ _ h = x := fun h =>
    HSTorus.ext (isoCurve_zero 1 x.val)
  have hmem : ∀ s (hs : |s| < δ), orbitMk (Multiplicative ℤ) (HSTorus.mk ζ _ (hU s hs)) ∈
      (hsTorusQuotient hζ).isoFolLeaf 1 p := by
    intro s hs
    refine SingularHSStructure.isoLeafRel_trans hq ?_
    obtain ⟨hs1, hs2⟩ := abs_lt.1 hs
    rcases le_total 0 s with h | h
    · have := isoFutLeafRel_isoCurve hζ hx h fun r hr =>
        hU r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      rw [hx0] at this
      exact this.isoLeafRel
    · have := isoFutLeafRel_isoCurve hζ hx h fun r hr =>
        hU r (abs_lt.2 ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      rw [hx0] at this
      exact SingularHSStructure.isoLeafRel_symm (one_pow 2) this.isoLeafRel
  have htau : ∀ s, hsTorusTau (isoCurve 1 x.val s) =
      (√(Causal.Flat.minkQ ((x.val : HS 2) : Causal.Minkowski 2)))⁻¹ *
        (((x.val : HS 2) : Causal.Minkowski 2).2 0 + s * n) := fun s => by
    rw [hsTorusTau_eq_dsHat (isoCurve_mem_deSitter (one_pow 2) hx s),
      dsHat_isoCurve (one_pow 2) hx]
    rfl
  have hk : 0 < (√(Causal.Flat.minkQ ((x.val : HS 2) : Causal.Minkowski 2)))⁻¹ :=
    inv_pos.2 (Real.sqrt_pos.2 hx)
  have hle : ∀ s, |s| < δ → s * n ≤ 0 := fun s hs => by
    have h1 : hsTorusTau (isoCurve 1 x.val s) ≤ hsTorusTau x.val := hmax (hmem s hs)
    have h2 := htau 0
    rw [isoCurve_zero] at h2
    rw [h2, htau s] at h1
    have := le_of_mul_le_mul_left h1 hk
    linarith
  have hd : |δ / 2| < δ := by rw [abs_of_pos (by linarith)]; linarith
  have h1 := hle _ hd
  have h2 := hle (-(δ / 2)) (by rwa [abs_neg])
  exact hne (le_antisymm (by nlinarith) (by nlinarith))

/-- The points of `dS²` with `isoDir 1` along a fixed direction of the boosts are on the leaf of
`e₁` or on that of `−e₁`. -/
theorem mem_isoLeaf_of_dir {σ : HS 2} (hσ : σ ∈ HS.piece 2 .deSitter)
    (h0 : (isoDir 1 (σ : Causal.Minkowski 2)).2 0 = 0) :
    σ ∈ isoLeaf 1 SingularHSStructure.isoBasePt ∨ σ ∈ isoLeaf 1 hsTorusNegE1 := by
  have key : ∀ {τ : HS 2} (hτ : τ ∈ HS.piece 2 .deSitter) (a y : ℝ),
      (∀ s : ℝ, (τ : Causal.Minkowski 2) + s • isoDir 1 (τ : Causal.Minkowski 2) =
        mink3 s a (s * y)) → (isoDir 1 (σ : Causal.Minkowski 2)).2 1 = y → σ ∈ isoLeaf 1 τ := by
    intro τ hτ a y h hy
    have h1 := h 1
    have h2 := h 0
    rw [one_smul, one_mul] at h1
    rw [zero_smul, add_zero, zero_mul] at h2
    rw [h2] at h1
    refine (mem_isoLeaf_iff' (one_pow 2) hτ).2 ⟨hσ, Subtype.ext ?_⟩
    rw [coe_isoField' (one_pow 2) (mem_closedDS_of_mem_deSitter hσ),
      coe_isoField' (one_pow 2) (mem_closedDS_of_mem_deSitter hτ)]
    refine mink3_ext rfl ?_ ?_
    · have := congrArg (fun v : Causal.Minkowski 2 => v.2 0) h1
      simp only [Prod.snd_add, PiLp.add_apply, mink3_snd_zero] at this
      rw [h0, h2]; linarith
    · have := congrArg (fun v : Causal.Minkowski 2 => v.2 1) h1
      simp only [Prod.snd_add, PiLp.add_apply, mink3_snd_one] at this
      rw [hy, h2]; linarith
  have hq := (isIsoNull_isoDir (one_pow 2) (minkQ_pos_of_mem_deSitter hσ)).2.1
  rw [minkQ_coords, h0, isoDir_fst] at hq
  have hy : ((isoDir 1 (σ : Causal.Minkowski 2)).2 1 - 1) *
      ((isoDir 1 (σ : Causal.Minkowski 2)).2 1 + 1) = 0 := by linear_combination hq
  rcases mul_eq_zero.1 hy with h | h
  · exact Or.inl (key SingularHSStructure.isoBasePt_mem 1 1
      (fun s => by rw [mul_one]; exact SingularHSStructure.isoBasePt_add_smul s) (by linarith))
  · exact Or.inr (key hsTorusNegE1_mem (-1) (-1)
      (fun s => by rw [mul_neg_one]; exact hsTorusNegE1_add_smul s) (by linarith))

/-- **The compact leaves of `𝓕₂` in each de Sitter region of the torus are exactly two**: the closed
curves of `GX.hsTorusQuotient_spec`, disjoint. -/
theorem compactLeaves_torus (hζ : 0 < ζ) (i : Bool) :
    {L | ∃ p ∈ dsReg ζ i, (hsTorusQuotient hζ).isoFolLeaf 1 p = L ∧ IsCompact L} =
        {range (loopE ζ i), range (loopE' ζ i)} ∧
      Disjoint (range (loopE ζ i)) (range (loopE' ζ i)) := by
  have hmem : ∀ i r, loopE ζ i r ∈ dsReg ζ i ∧ loopE' ζ i r ∈ dsReg ζ i := by
    rintro (_ | _) r
    · rw [dsReg_false]; exact ⟨hsTorusLoopJ_mem r, hsTorusLoopJ'_mem r⟩
    · rw [dsReg_true]; exact ⟨hsTorusLoopI_mem r, hsTorusLoopI'_mem r⟩
  refine ⟨?_, ?_⟩
  · ext L
    constructor
    · rintro ⟨p, hp, rfl, hK⟩
      have hpd : p ∈ (hsTorusQuotient hζ).regDeSitter := by
        rw [← SingularHSStructure.regPiece_deSitter, hsTorusQuotient_regPiece]
        obtain ⟨x, hx, rfl⟩ := hp
        exact ⟨x, hx.1, rfl⟩
      obtain ⟨x, hxd, hxK, h0⟩ := exists_fixed_dir hζ hpd hK
      have hpK := SingularHSStructure.mem_isoFolLeaf_self (ε := 1) hpd
      have hX := (mem_hsTorusOmega_iff_of_mem_closedDS
        (mem_closedDS_of_mem_deSitter hxd)).1 x.val_mem
      -- the leaf is one of the four closed curves
      have key : ∃ j, (hsTorusQuotient hζ).isoFolLeaf 1 p = range (loopE ζ j) ∨
          (hsTorusQuotient hζ).isoFolLeaf 1 p = range (loopE' ζ j) := by
        rw [← SingularHSStructure.isoFolLeaf_eq_of_mem (one_pow 2) hxK]
        rcases mem_isoLeaf_of_dir hxd h0 with ⟨s, hs⟩ | ⟨s, hs⟩
        · have hs' : dsMisnerLeaf s = x.val := hs
          obtain ⟨c, hc, h⟩ := hsTorusX_dsMisnerLeaf s
          rw [hs'] at h
          have hs0 : s ≠ 0 := fun e => hX (by rw [h, e, mul_zero])
          have hj : ∃ j, 0 < hsTorusSgn j * s := (lt_or_gt_of_ne hs0).elim
            (fun h => ⟨false, by simpa [hsTorusSgn] using h⟩)
            fun h => ⟨true, by simpa [hsTorusSgn] using h⟩
          obtain ⟨j, hj⟩ := hj
          have hm : orbitMk (Multiplicative ℤ) x ∈ range (loopE ζ j) := by
            rw [range_loopE hζ]; exact ⟨x, ⟨s, hj, hs'⟩, rfl⟩
          obtain ⟨r, hr⟩ := hm
          exact ⟨j, Or.inl (by rw [← hr]; exact (isoFolLeaf_loops hζ j r).1)⟩
        · have hs' : hsTorusLeaf' s = x.val := hs
          obtain ⟨c, hc, h⟩ := hsTorusX_hsTorusLeaf' s
          rw [hs'] at h
          have hs0 : s ≠ 0 := fun e => hX (by rw [h, e, mul_zero, neg_zero])
          have hj : ∃ j, 0 < hsTorusSgn (!j) * s := (lt_or_gt_of_ne hs0).elim
            (fun h => ⟨true, by simpa [hsTorusSgn] using h⟩)
            fun h => ⟨false, by simpa [hsTorusSgn] using h⟩
          obtain ⟨j, hj⟩ := hj
          have hm : orbitMk (Multiplicative ℤ) x ∈ range (loopE' ζ j) := by
            rw [range_loopE' hζ]; exact ⟨x, ⟨s, hj, hs'⟩, rfl⟩
          obtain ⟨r, hr⟩ := hm
          exact ⟨j, Or.inr (by rw [← hr]; exact (isoFolLeaf_loops hζ j r).2)⟩
      obtain ⟨j, hj⟩ := key
      have hji : p ∈ dsReg ζ j → j = i := fun h => by
        by_contra hne
        rw [Bool.eq_not_of_ne hne] at h
        exact Set.disjoint_left.1 (disjoint_dsReg i) hp h
      rcases hj with hj | hj
      · have h1 := hpK
        rw [hj] at h1
        obtain ⟨r, hr⟩ := h1
        rw [hj, hji (hr ▸ (hmem j r).1)]
        exact Or.inl rfl
      · have h1 := hpK
        rw [hj] at h1
        obtain ⟨r, hr⟩ := h1
        rw [hj, hji (hr ▸ (hmem j r).2)]
        exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨_, (hmem i 0).1, (isoFolLeaf_loops hζ i 0).1,
          isCompact_range_loop hζ (isClosedCausalCurve_loops hζ i).1⟩
      · exact ⟨_, (hmem i 0).2, (isoFolLeaf_loops hζ i 0).2,
          isCompact_range_loop hζ (isClosedCausalCurve_loops hζ i).2⟩
  · cases i
    · exact disjoint_range_hsTorusLoopJ
    · exact disjoint_range_hsTorusLoopI

/-- Their number is `2`. -/
theorem encard_compactLeaves_torus (hζ : 0 < ζ) (i : Bool) :
    {L | ∃ p ∈ dsReg ζ i, (hsTorusQuotient hζ).isoFolLeaf 1 p = L ∧ IsCompact L}.encard = 2 := by
  obtain ⟨h1, h2⟩ := compactLeaves_torus hζ i
  rw [h1]
  exact Set.encard_pair fun h => Set.disjoint_left.1 h2 ⟨0, rfl⟩ (h ▸ ⟨0, rfl⟩)

end CompactLeaves

/-! ## 6. Assembly and instance -/

section Assembly

variable {ζ : ℝ}

/-- **What is proved of the regular torus** (l.2162–2166), part (A) of the target. -/
structure RegularTorus (hζ : 0 < ζ) : Prop where
  sing_eq : (hsTorusQuotient hζ).sing = ∅
  compactSpace : CompactSpace (Tor ζ)
  t2Space : T2Space (Tor ζ)
  connectedSpace : ConnectedSpace (Tor ζ)
  /-- one hyperbolic region of each sign … -/
  hypRegions_eq : ∀ b, (hsTorusQuotient hζ).hypRegions b = {(hsTorusQuotient hζ).hypPart b}
  /-- … an annulus -/
  hypAnnulus : ∀ b, Nonempty ((hsTorusQuotient hζ).hypPart b ≃ₜ Circle × ℝ)
  /-- two de Sitter regions, `D_I` and `D_J` -/
  dsRegions_eq : (hsTorusQuotient hζ).dsRegions = {dsReg ζ true, dsReg ζ false}
  ds_ne : dsReg ζ true ≠ dsReg ζ false
  /-- the photon part is the union of the four circles … -/
  mem_photonPart : ∀ p, p ∈ (hsTorusQuotient hζ).photonPart ↔ ∃ i b, p ∈ photonCircle ζ i b
  /-- … which are its connected components, exactly four -/
  components : {Z | ∃ p ∈ (hsTorusQuotient hζ).photonPart,
      Z = connectedComponentIn (hsTorusQuotient hζ).photonPart p} =
    range fun q : Bool × Bool => photonCircle ζ q.1 q.2
  components_ncard : {Z | ∃ p ∈ (hsTorusQuotient hζ).photonPart,
      Z = connectedComponentIn (hsTorusQuotient hζ).photonPart p}.ncard = 4
  /-- each de Sitter region is adjacent to the hyperbolic region of each sign, along a circle -/
  adjacent : ∀ i b, IsAdjacentAlong (hsTorusQuotient hζ) (dsReg ζ i)
    ((hsTorusQuotient hζ).hypPart b) (photonCircle ζ i b)
  /-- the boundary of each de Sitter region is its past circle and its future circle -/
  frontier_eq : ∀ i, frontier (dsReg ζ i) = photonCircle ζ i false ∪ photonCircle ζ i true
  /-- `D_I` and `D_J` are isometric to `T′ = W/⟨γ₀⟩` -/
  isometric_I : (tPrime hζ).IsIso ((hsTorusQuotient hζ).restrictTo (regionI ζ))
    (tPrimeHomeo ζ).toOpenPartialHomeomorph
  isometric_J : (tPrime hζ).IsIso ((hsTorusQuotient hζ).restrictTo (regionJ ζ))
    (tPrimeHomeoJ ζ).toOpenPartialHomeomorph
  coe_regions : (regionI ζ : Set (Tor ζ)) = dsReg ζ true ∧ (regionJ ζ : Set (Tor ζ)) = dsReg ζ false
  /-- the leaf of `𝓕₁` from a photon `x` of the past circle of a region to a photon `y` of its
  future circle; it is the only leaf of `𝓕₁` which accumulates at `x` -/
  leaf : ∀ i, ∀ x ∈ photonCircle ζ i false, ∃ y ∈ photonCircle ζ i true, ∃ L ⊆ dsReg ζ i,
    (∀ p ∈ L, L = (hsTorusQuotient hζ).isoFolLeaf (-1) p) ∧ closure L = L ∪ {x, y} ∧
    (∀ p ∈ (hsTorusQuotient hζ).regDeSitter,
      x ∈ closure ((hsTorusQuotient hζ).isoFolLeaf (-1) p) →
        (hsTorusQuotient hζ).isoFolLeaf (-1) p = L) ∧
    ∃ c : ℝ → Tor ζ, Continuous c ∧ L = c '' Ioo (-1) 1 ∧
      (∀ s ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, s ≤ t →
        (hsTorusQuotient hζ).IsoFutLeafRel (-1) (c s) (c t)) ∧
      Tendsto c (𝓝[>] (-1)) (𝓝 x) ∧ Tendsto c (𝓝[<] 1) (𝓝 y)
  /-- the cut of the surgery is a leaf of `𝓕₁` with its two photons -/
  cut_eq : ∀ u₀ : HS.piece 2 .bdPlus, hsTorusX (u₀ : HS 2) ≠ 0 → closure (leafT ζ u₀) = K ζ u₀
  /-- the compact leaves of `𝓕₂` in each de Sitter region are the two closed curves of
  `GX.hsTorusQuotient_spec` -/
  compactLeaves : ∀ i,
    {L | ∃ p ∈ dsReg ζ i, (hsTorusQuotient hζ).isoFolLeaf 1 p = L ∧ IsCompact L} =
        {range (loopE ζ i), range (loopE' ζ i)} ∧
      Disjoint (range (loopE ζ i)) (range (loopE' ζ i))

/-- **Part (A), for every `ζ > 0`.** -/
theorem regularTorus (hζ : 0 < ζ) : RegularTorus hζ where
  sing_eq := hsTorusQuotient_sing hζ
  compactSpace := compactSpace_hsTorusOrbits hζ
  t2Space := t2Space_hsTorusOrbits hζ
  connectedSpace := connectedSpace_torus hζ
  hypRegions_eq := fun b => (hsTorusQuotient_hypRegions hζ b).1
  hypAnnulus := fun b => ⟨hsTorusHypAnnulus hζ b⟩
  dsRegions_eq := by rw [dsReg_true, dsReg_false]; exact (hsTorusQuotient_dsRegions hζ).1
  ds_ne := by rw [dsReg_true, dsReg_false]; exact (hsTorusQuotient_dsRegions hζ).2
  mem_photonPart := mem_photonPart_iff hζ
  components := (components_eq hζ).1
  components_ncard := (components_eq hζ).2
  adjacent := isAdjacentAlong hζ
  frontier_eq := frontier_dsReg hζ
  isometric_I := isIso_tPrimeHomeo hζ
  isometric_J := isIso_tPrimeHomeoJ hζ
  coe_regions := ⟨dsReg_true.symm, dsReg_false.symm⟩
  leaf := fun _ _ hx => leaf_from_past_photon hζ hx
  cut_eq := fun _ hu => closure_leafT_eq_K hζ hu
  compactLeaves := compactLeaves_torus hζ

/-- **Instance** `ζ = 1`: the torus has every clause of `RegularTorus`; `x = [−u₀]`, `y = [u₀]` for
`u₀ = [1 : 0]` are on the past and on the future circle of `D_I`, and the leaf over `u₀` has closure
itself with `x` and `y` added; the same in `D_J` for `u₀′ = r u₀`, `r` the rotation by `π`. -/
theorem torus_one_instance :
    RegularTorus one_pos ∧
      (∃ (h : -(baseU : HS 2) ∈ hsTorusOmega) (h' : (baseU : HS 2) ∈ hsTorusOmega),
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h) ∈ photonCircle 1 true false ∧
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h') ∈ photonCircle 1 true true ∧
        closure (leafT 1 baseU) = leafT 1 baseU ∪ {orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h),
          orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h')}) ∧
      ∃ (h : -((rotPi • baseU : HS.piece 2 .bdPlus) : HS 2) ∈ hsTorusOmega)
        (h' : ((rotPi • baseU : HS.piece 2 .bdPlus) : HS 2) ∈ hsTorusOmega),
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h) ∈ photonCircle 1 false false ∧
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h') ∈ photonCircle 1 false true ∧
        closure (leafT 1 (rotPi • baseU)) = leafT 1 (rotPi • baseU) ∪
          {orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h),
            orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h')} := by
  have key : ∀ (i : Bool) (u₀ : HS.piece 2 .bdPlus) (hX : 0 < hsTorusSgn i * hsTorusX (u₀ : HS 2)),
      ∃ (h : -(u₀ : HS 2) ∈ hsTorusOmega) (h' : (u₀ : HS 2) ∈ hsTorusOmega),
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h) ∈ photonCircle 1 i false ∧
        orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h') ∈ photonCircle 1 i true ∧
        closure (leafT 1 u₀) = leafT 1 u₀ ∪ {orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h),
          orbitMk (Multiplicative ℤ) (HSTorus.mk 1 _ h')} := by
    intro i u₀ hX
    have hu : hsTorusX (u₀ : HS 2) ≠ 0 := fun h => by
      rw [h, mul_zero] at hX; exact lt_irrefl _ hX
    refine ⟨neg_u₀_mem_omega hu, u₀_mem_omega hu, ⟨HSTorus.mk 1 (-(u₀ : HS 2)) _,
      ⟨HS.neg_mem_bdMinus_iff.2 u₀.2, ?_⟩, rfl⟩, ⟨HSTorus.mk 1 (u₀ : HS 2) _, ⟨u₀.2, hX⟩, rfl⟩,
      closure_leafT hu one_pos⟩
    show 0 < hsTorusSgn i * hsTorusX (-(u₀ : HS 2))
    rw [← leafCurve_neg_one, hsTorusX_leafCurve]
    exact hX
  refine ⟨regularTorus one_pos, key true baseU ?_, key false (rotPi • baseU) ?_⟩
  · simpa [hsTorusSgn] using hsTorusX_baseU
  · rw [hsTorusX_rotPi_smul_piece]
    simpa [hsTorusSgn] using hsTorusX_baseU

end Assembly

end TorusAdjacent

end GX
