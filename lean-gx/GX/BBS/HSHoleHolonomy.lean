import GX.BBS.PhotonPairHole
import GX.BBS.HSModelGamma
import GX.BBS.AdSGeneralGeodesic

/-!
# The holonomy of the hole: a de Sitter region beside a circle of photons ends at a BTZ-like point with the holonomy of the circle, or its inverse

Research target `T-3p1-theorem-g-hole` (`roadmap/roadmap.toml`); the holonomy clause of Theorem G, `papers/bbs/NOTES-3+1.md` N5. **No label is marked**: there is no printed statement, no row closes, and the author has not read these notes. 0 `sorry`, standard axioms only.

> T is a disc carrying **one future BTZ-like singularity**, whose holonomy is P_in⁻¹ by Theorem M; or T ends at an extreme BTZ-like singularity. (N5, the hyperbolic row; the parabolic row is « the extreme case »)

## Main declarations (namespace `GX.HoleHolonomy`)

`A` is the HS-structure on `Σ = M`, `T` a de Sitter region, `Z` a circle of photons of sign `b` beside it, `h : GX.DeSitterSide.Hyps A T Z b`: `Σ` compact, no photon of degree `≥ 4`, no closed causal curve in `T`, **the singular points of `T` BTZ-like**; the points of `Z` may be singular.
`f ∈ G̃` is a lifted holonomy of `Z` from the side of `T`, `GX.AnnulusIso.HasSideHolonomy`, `lor f ∈ SO₀(1,2)` its image; `C` a link of a point `x` at its apex, `Δ : C.DevData` **any** developing data, `Δ.hol` the holonomy at `x`.

* **(a) `hole_btz`**: `x ∈ T`, `C` of type `.btzFuture` or `.btzPast`. Then `f` is hyperbolic, `lor f = g Δ.hol g⁻¹` for some `g ∈ SO₀(1,2)`, **and** `lor f = g' Δ.hol⁻¹ g'⁻¹` for another `g'`: a hyperbolic element is conjugate to its inverse (`conj_inv_of_isHyp`), so N5's « P_in⁻¹ », to be read « P_in » (DEC-176), and « P_in » are one class of `SO₀(1,2)`.
* **(b) `hole_extreme`**: `x ∈ frontier T`, `C` of type `.extremeBTZ c`. Then `f` is parabolic, `lor f` is conjugate to `Δ.hol` or to `Δ.hol⁻¹`, and `T` has no singular point.
* **(c) `table`**: the hypotheses of `GX.BlackHole.black_hole`, `T` without point of degree `2` over `dS²`, `Z` without singular point, `f` read **from the side of `H`**, `D` not onto. Then `IsTable A b T H Z f`: `f` is hyperbolic iff `T` is a disc with one BTZ-like point (`DiscHole`), parabolic iff `T` is an annulus that ends at one extreme BTZ-like point (`ExtremeHole`), one of the two holds, and the holonomies are as in (a), (b).
  `DiscHole` and `ExtremeHole` are the two alternatives of `GX.Thierry.HolePicture`. `table_of_hasHolonomy`: the same for the holonomy in the charts of `A` along `Z`, `GX.EndsProjective.HasHolonomy`, with a fixed point.
* **The general form** `hol_conj_of_pair`: `x ∈ 𝒮` with `(T ∖ 𝒮) ∪ {x}` open, whatever the type of its link, and any de Sitter-side pair, of either sense.
* **The types** `isHyp_of_fix`, `isParabolic_of_fix`: an element `≠ 1` of `SO₀(1,2)` that fixes a vector of `dS²` is hyperbolic, one that fixes a light-like vector is parabolic, in the sense of `PSL(2, ℝ)`.
* **Instances.** `instance_gott`: every `GX.GottHole.HoleTriangle`, all the hypotheses of `table`; at `v₀`, for every link and all data, the holonomy is a boost of rapidity `2ℓ` up to conjugation, as `f` and the total momentum `σ₁σ₂` are. `instance_photon`: every `GX.PhotonPair.PhotonTriangle`, `Z` through the two light-like points: the same from the side of `T`,
  while from the side of `H` the holonomy is `δ`, over `1`. `instance_extreme`, both signs `b`: the parabolic row, all the hypotheses of `table`.

## The proof

*The ends give the holonomy* (`conj_of_deck`). Let `c : X → T ∖ 𝒮` be open, `X` connected, `F` develop it, `τ` a deck map, `F ∘ τ = ρ F`, and let the leaf of `c q` end at `E (α q)`, `α` continuous, `α ∘ τ = α + n`. One `K ∈ SO₀(1,2)`, locally constant in `q`, so constant, carries the label `D (α q)` to the end of the leaf of `F q`; so `ρ = K (lor f)ⁿ K⁻¹`.
Used with `X = ℝ × ]0, t₀[`, `c (σ, t) = φ⁻¹ [E_L σ, t]`, `τ (σ, t) = (σ + 1, t)`, `ρ = Δ.hol`. *`n = ±1`.* `T ∖ 𝒮 ≃ₜ Z × ℝ`, and one end of this annulus converges to `x`, uniformly (`exists_level`; `x` is a puncture, and `Z` is at the other end), so a level `{(E a, r)}` is in the punctured neighbourhood. It lifts to `a ↦ (ŝ a, θ a)`, with
`ŝ 1 = ŝ 0 + m`, and `α (ŝ a, θ a) = a + k`; hence `n m = 1`. The planner's proof develops the universal cover of `T ∖ 𝒮` and uses the leaves of the other sign; neither is needed.

## Hypothesis checklist

| the target | here |
|---|---|
| (a) « `h : Hyps A T Z b`, `HasSideHolonomy A T Z b f`, `x ∈ T`, type `.btzFuture` or `.btzPast` » | ✓ |
| (a) « `Δ.hol` or its inverse » | ✓ stronger: both |
| (b) « `T ∩ 𝒮 = ∅`, `x ∉ Z` », « `c = !b` » | ⚠ weakened: none is asked, and nothing is lost: `T ∩ 𝒮 = ∅` is a conclusion; `x ∉ Z` and `c = !b` follow from the hypotheses too (`x` is an isolated photon, and a sink of the half-leaves of sign `c`, while those of sign `b` end on `Z`), but are not stated |
| (c) « the hypotheses of `black_hole`, `T` without point of `sTwo`, `Z` without singular point » | ✓ |
| « positive » | ✓ `A.IsPositiveGlue` (the author, OQ-179, DEC-388), in (c) only |
| « `Δ.hol ≠ 1`: to be drawn from the type » | ✓ `hol_ne_one` |

## SCOPE (disclosed)

* **(a) The sign in the parabolic row** is not decided: by hand, a parabolic element of `SO₀(1,2)` is not conjugate to its inverse there, and which of the two it is needs an orientation of `T` and of the link; `Δ` has none. In `G̃` nothing is said: `f` is compared with `Δ.hol` in `SO₀(1,2)`, where a power of `δ` is lost.
* **(b) Points of degree `2` over `dS²` in `T`** are excluded, by `Hyps.btz` in (a), (b) and by `T ∩ sTwo A = ∅` in (c). With them `GX.BlackHole.black_hole` still gives one of the two forms of the hole, but nothing is said here of its holonomy, nor of which form goes with which type of `f`. No counterexample is given.
* **(c) Light-like points on `Z`** are allowed in (a), (b), not in (c): on the sphere of `instance_photon` the holonomy from the side of `H` is trivial, and the last clause of `table` is false of it.
* **(d)** No relation (N), and no statement on the `GX.TheoremGData` of the 3+1 scaffold: the corollary for its `P_in` is not here. In (c) the elliptic row is not touched, and that `D` is not onto if `f` is hyperbolic (Lemma F) is not used and not proved.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.PhotonPairHole`, `HSModelGamma`, `AdSGeneralGeodesic`; lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology
open GX.LeafEndsRegular GX.RegionAnnulus GX.DeSitterSide GX.AnnulusIso
open GX.AnnulusFullTurn (Reads signed)
open GX.ConeRecutCircle (lor lor_mul lor_inv)
open GX.HypDegreeHyperbolic (lor_zpow)

namespace GX.HoleHolonomy

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The holonomy of a developed family of points of `T`, from its ends on `Z` -/

section Deck

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool} {E : ℝ → Z} {D : ℝ → ℝ} {f : GTilde}

theorem bdAngle_apply (γ : GTilde) (y : ℝ) : (bdAngle (γ y) : HS 2) = lor γ • (bdAngle y : HS 2) := by
  rw [bdAngle, GTilde.proj_apply, bdAngle, smul_rp1ToBdPlus, lor, MulEquiv.symm_apply_apply]

variable {X : Type*} [TopologicalSpace X] {c : X → M} {F : X → HS 2} {α : X → ℝ} {η : ℝ}

/-- `F` develops `c` near `q`. -/
def DevAt (S : SingularHSStructure M) (c : X → M) (F : X → HS 2) (q : X) : Prop :=
  ∃ e ∈ S.atlas, c q ∈ e.source ∧ ∃ g : Causal.Flat.lorentz 2, ∀ᶠ q' in 𝓝 q, e (c q') = g • F q'

/-- `K` carries the label `D` of the end to the end of the leaf in the development `F`, near `q`. -/
def Carries (S : SingularHSStructure M) (T : Set M) (E : ℝ → Z) (D : ℝ → ℝ) (η : ℝ) (c : X → M) (F : X → HS 2) (α : X → ℝ) (q : X) (K : Causal.Flat.lorentz 2) : Prop :=
  ∃ e ∈ S.atlas, c q ∈ e.source ∧ ∃ g : Causal.Flat.lorentz 2, (∀ᶠ q' in 𝓝 q, e (c q') = g • F q') ∧
    Reads S T (fun a => (E a : M)) D η e (c q) (α q) (g * K)

theorem Carries.eventually {S : SingularHSStructure M} {q : X} {K : Causal.Flat.lorentz 2} (hc : Continuous c) (hα : Continuous α)
    (h : Carries S T E D η c F α q K) : ∀ᶠ q' in 𝓝 q, Carries S T E D η c F α q' K := by
  obtain ⟨e, he, hq, g, h1, h2⟩ := h
  have h3 : Tendsto (fun q' => (c q', α q')) (𝓝 q) (𝓝 (c q, α q)) := (hc.prodMk hα).tendsto q
  filter_upwards [hc.continuousAt.eventually (e.open_source.mem_nhds hq), eventually_eventually_nhds.2 h1,
    h3.eventually (eventually_eventually_nhds.2 h2)] with q' k1 k2 k3
  exact ⟨e, he, k1, g, k2, k3⟩

/-- An element of `SO₀(1,2)` is determined by its action on a developed open set. -/
theorem eq_of_dev {q : X} (hc : 𝓝 (c q) = map c (𝓝 q)) {e : OpenPartialHomeomorph M (HS 2)} (hq : c q ∈ e.source)
    {g g₁ g₂ : Causal.Flat.lorentz 2} (h : ∀ᶠ q' in 𝓝 q, e (c q') = g • F q') (h' : ∀ᶠ q' in 𝓝 q, g₁ • F q' = g₂ • F q') : g₁ = g₂ := by
  have h1 : ∀ᶠ σ in 𝓝 (e (c q)), (g₁ * g⁻¹) • σ = (g₂ * g⁻¹) • σ := by
    rw [← e.map_nhds_eq hq, hc, eventually_map, eventually_map]
    filter_upwards [h, h'] with q' h1 h2
    rw [h1, mul_smul, mul_smul, inv_smul_smul, h2]
  obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 h1
  exact mul_right_cancel (eq_of_eqOn hUo ⟨_, hqU⟩ fun σ hσ => hU σ hσ)

theorem Carries.unique (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hη : η ^ 2 = 1) {q : X} {K K' : Causal.Flat.lorentz 2}
    (hc : 𝓝 (c q) = map c (𝓝 q)) (hcT : c q ∈ T) (hE : FutureEnd (signed A b) η (c q) (E (α q)))
    (h1 : Carries (signed A b) T E D η c F α q K) (h2 : Carries (signed A b) T E D η c F α q K') : K = K' := by
  obtain ⟨e, he, hq, g, a1, a2⟩ := h1
  obtain ⟨e', he', hq', g', b1, b2⟩ := h2
  obtain ⟨k, hk⟩ := eventually_smul_eq_of_mem_gxGroupoid ((signed A b).compatible e he e' he') hq hq'
  have hkq : ∀ᶠ q' in 𝓝 q, e' (c q') = k • e (c q') := by rw [hc, eventually_map] at hk; exact hk
  have hg : k * g = g' := by
    refine eq_of_dev hc hq a1 ?_
    filter_upwards [a1, b1, hkq] with q' c1 c2 c3
    rw [← c2, c3, c1, mul_smul]
  have h3 : Reads (signed A b) T (fun a => (E a : M)) D η e' (c q) (α q) (k * (g * K)) := by
    filter_upwards [a2, continuousAt_fst.eventually hk, continuousAt_fst.eventually (e.open_source.mem_nhds hq)] with x c1 c2 c3 c4 c5
    have hd := (((signed A b).mem_regDeSitter_iff).1 (mem_of_futureEnd hη c5)).2 e he c3
    rw [c2, isoField_smul hη k hd, c1 c4 c5]; simp only [mul_smul]
  have := hP.reads_unique h hη hcT hE h3 b2
  rw [← mul_assoc, hg] at this
  exact mul_left_cancel this

/-- **The holonomy, read by the ends.** `c : X → T`, `X` connected, is open, `F` develops it, `τ` is a homeomorphism of `X` with `c ∘ τ = c` and `F ∘ τ = ρ F`; `α : X → ℝ` is continuous, the `η`-leaf of `c q` ends at `E (α q)`, and `α ∘ τ = α + n`.
Then `ρ` is conjugate to `(lor f)ⁿ`. -/
theorem conj_of_deck [PreconnectedSpace X] [Nonempty X] (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) (hη : η ^ 2 = 1)
    (hc : ∀ q, 𝓝 (c q) = map c (𝓝 q)) (hcT : ∀ q, c q ∈ T) (hF : ∀ q, DevAt (signed A b) c F q) (τ : X ≃ₜ X) (hcτ : ∀ q, c (τ q) = c q)
    {ρ : Causal.Flat.lorentz 2} (hFτ : ∀ q, F (τ q) = ρ • F q) (hα : Continuous α) (hE : ∀ q, FutureEnd (signed A b) η (c q) (E (α q)))
    {n : ℤ} (hατ : ∀ q, α (τ q) = α q + n) : ∃ g : Causal.Flat.lorentz 2, ρ = g * lor f ^ n * g⁻¹ := by
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun q => (hc q).ge
  have hex : ∀ q, ∃ K, Carries (signed A b) T E D η c F α q K := fun q => by
    obtain ⟨e, he, hq, g, hg⟩ := hF q
    obtain ⟨G, hG⟩ := hP.reads η hη (α q) (c q) (hcT q) (hE q) e he hq
    exact ⟨g⁻¹ * G, e, he, hq, g, hg, by rwa [mul_inv_cancel_left]⟩
  choose K hK using hex
  have hu : ∀ q K', Carries (signed A b) T E D η c F α q K' → K q = K' := fun q K' h' => (hK q).unique h hP hη (hc q) (hcT q) (hE q) h'
  have hl : IsLocallyConstant K := (IsLocallyConstant.iff_eventually_eq K).2 fun q => by
    filter_upwards [(hK q).eventually hcc hα] with q' h' using hu q' _ h'
  obtain ⟨q⟩ := ‹Nonempty X›
  have h1 : Carries (signed A b) T E D η c F α (τ q) (ρ * K q * (lor f ^ n)⁻¹) := by
    obtain ⟨e, he, hq, g, a1, a2⟩ := hK q
    refine ⟨e, he, by rwa [hcτ], g * ρ⁻¹, ?_, ?_⟩
    · have : Tendsto τ.symm (𝓝 (τ q)) (𝓝 q) := by simpa using τ.symm.continuous.tendsto (τ q)
      filter_upwards [this.eventually a1] with q' h'
      have e1 := hcτ (τ.symm q')
      have e2 := hFτ (τ.symm q')
      rw [τ.apply_symm_apply] at e1 e2
      rw [e1, h', e2, mul_smul, inv_smul_smul]
    · rw [Reads, hcτ, hατ]
      have ht : Tendsto (fun x : M × ℝ => (x.1, x.2 + ((-n : ℤ) : ℝ))) (𝓝 (c q, α q + n)) (𝓝 (c q, α q)) := by
        have := (show Continuous fun x : M × ℝ => (x.1, x.2 + ((-n : ℤ) : ℝ)) by fun_prop).tendsto (c q, α q + n)
        simpa using this
      filter_upwards [ht.eventually a2] with x h2 h3 h4
      rw [h2 h3 (by simp only [hP.cover.add_int]; exact h4), apply_add_int_of_add_one hf, bdAngle_apply, lor_zpow, zpow_neg, ← mul_smul]
      congr 1
      group
  have h2 := hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ (τ q)) (mem_univ q)
  rw [hu _ _ h1] at h2
  exact ⟨K q, by rw [mul_inv_eq_iff_eq_mul] at h2; rw [← h2]; group⟩

end Deck

/-! ## 2. The end of `T ∖ 𝒮` at the hole -/

section End

open GX.EndsFrontier GX.AnnulusFill

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] {U : Set M} {x z : M}

/-- **One end of an annulus converges to a puncture**, uniformly. `U ≃ₜ Circle × ℝ` open, `x ∉ U`, `U ∪ {x}` open, `x ∈ closure U`, and `closure U` has a second point `z` outside `U`. -/
theorem exists_level (hU : IsOpen U) (e : U ≃ₜ Circle × ℝ) (hxU : x ∉ U) (ho : IsOpen (insert x U)) (hxc : x ∈ closure U) (hz : z ∈ closure U) (hzU : z ∉ U) (hzx : z ≠ x)
    {W : Set M} (hW : W ∈ 𝓝 x) : ∃ r : ℝ, ∀ u : Circle, (e.symm (u, r) : M) ∈ W := by
  have hcK : IsCompact (closure U) := isClosed_closure.isCompact
  have hf := frontier_eq_union_annulusEnd hU e
  have hW' : insert x U ∩ frontier U ⊆ {x} := by
    rw [hU.frontier_eq]
    rintro w ⟨hw | hw, hw'⟩
    · exact hw
    · exact (hw'.2 hw).elim
  have hs : ∀ {b}, x ∈ annulusEnd e b → annulusEnd e b = {x} := fun h => annulusEnd_eq_singleton hU hcK e h ho (mem_insert _ _) hW'
  have hzf : z ∈ annulusEnd e true ∪ annulusEnd e false := by rw [← hf, hU.frontier_eq]; exact ⟨hz, hzU⟩
  have hno : ¬ (x ∈ annulusEnd e true ∧ x ∈ annulusEnd e false) := fun ⟨h1, h2⟩ => by
    rw [hs h1, hs h2, union_self] at hzf; exact hzx hzf
  have key : ∃ b, annulusEnd e b = {x} ∧ x ∉ annulusEnd e (!b) := by
    have hxf : x ∈ annulusEnd e true ∪ annulusEnd e false := by rw [← hf, hU.frontier_eq]; exact ⟨hxc, hxU⟩
    rcases hxf with h | h
    · exact ⟨true, hs h, fun h' => hno ⟨h, h'⟩⟩
    · exact ⟨false, hs h, fun h' => hno ⟨h', h⟩⟩
  obtain ⟨b, h1, h2⟩ := key
  obtain ⟨n, hn⟩ := (isGermEnd_of_annulusEnd hcK hxU e h1 h2).tendsto W hW
  refine ⟨sgn b * (n + 1), fun u => hn (u, sgn b * (n + 1)) ?_⟩
  show (n : ℝ) < sgn b * (sgn b * (n + 1))
  rw [← mul_assoc, sgn_mul_self]; linarith

end End

/-! ## 3. A punctured neighbourhood of an apex, on its covering -/

section Apex

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} {t₀ : ℝ} {b : Bool}

/-- The small heights contain a basis of neighbourhoods of `p̄`. -/
theorem exists_ht_lt (C : GammaLinkCircle L) {y : BiSusp L} (hy : BiSusp.ht y = 0) {W : Set (BiSusp L)} (hW : W ∈ 𝓝 y) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < Real.pi ∧ ∀ y', BiSusp.ht y' < t₀ → y' ∈ W := by
  haveI : CompactSpace (BiSusp L) := C.suspHomeomorph.symm.compactSpace
  obtain ⟨V, hVW, hVo, hyV⟩ := mem_nhds_iff.1 hW
  have h0 : ∀ y', BiSusp.ht y' = 0 → y' = y := fun y' h' => by
    obtain ⟨σ, t, rfl⟩ := BiSusp.mk_surjective y
    obtain ⟨σ', t', rfl⟩ := BiSusp.mk_surjective y'
    rw [BiSusp.ht_mk] at hy h'
    exact BiSusp.mk_eq_mk.2 (Or.inr (Or.inl ⟨h', hy⟩))
  rcases (Vᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, by linarith [Real.pi_gt_three], fun y' _ => hVW (by rw [compl_empty_iff] at he; rw [he]; trivial)⟩
  · obtain ⟨y₁, hy₁, hmin⟩ := hVo.isClosed_compl.isCompact.exists_isMinOn hne BiSusp.continuous_ht.continuousOn
    have hpos : 0 < BiSusp.ht y₁ := lt_of_le_of_ne (BiSusp.ht_mem y₁).1 fun h => hy₁ (h0 y₁ h.symm ▸ hyV)
    refine ⟨min (BiSusp.ht y₁) 1, lt_min hpos one_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_gt_three]), fun y' h' => hVW ?_⟩
    by_contra hcon
    exact absurd (hmin hcon) (not_le.2 (h'.trans_le (min_le_left _ _)))

/-- `ℝ × ]0, t₀[`. -/
abbrev Band (t₀ : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Ioo 0 t₀

theorem band_spaces (ht₀ : 0 < t₀) : ContractibleSpace (Band t₀) ∧ LocPathConnectedSpace (Band t₀) :=
  ⟨(convex_univ.prod (convex_Ioo 0 t₀)).contractibleSpace ⟨(0, t₀ / 2), trivial, by constructor <;> linarith⟩,
    (isOpen_univ.prod isOpen_Ioo).locPathConnectedSpace⟩

/-- `(σ, t) ↦ (σ + 1, t)`. -/
def shift (t₀ : ℝ) : Band t₀ ≃ₜ Band t₀ where
  toFun q := ⟨(q.1.1 + 1, q.1.2), trivial, q.2.2⟩
  invFun q := ⟨(q.1.1 - 1, q.1.2), trivial, q.2.2⟩
  left_inv q := Subtype.ext (Prod.ext (by simp) rfl)
  right_inv q := Subtype.ext (Prod.ext (by simp) rfl)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The covering of the punctured neighbourhood: `(σ, t) ↦ φ⁻¹ [E_L σ, t]`. -/
def bandMap (Δ : C.DevData) (φ : OpenPartialHomeomorph M (BiSusp L)) (t₀ : ℝ) (q : Band t₀) : M :=
  φ.symm (BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2))

/-- Its development: `(σ, t) ↦ [cos t p + sin t w(σ)]`, with the sign `b`. -/
def bandDev (Δ : C.DevData) (b : Bool) (t₀ : ℝ) (q : Band t₀) : HS 2 :=
  cond b (arcPt C.pt (Δ.vlift q.1.1) q.1.2) (-(arcPt C.pt (Δ.vlift q.1.1) q.1.2))

variable {Δ : C.DevData} {φ : OpenPartialHomeomorph M (BiSusp L)}

theorem coe_proj (ht₀ : t₀ < Real.pi) (q : Band t₀) : (projIcc 0 Real.pi Real.pi_pos.le q.1.2 : ℝ) = q.1.2 :=
  coe_projIcc_of_mem ⟨q.2.2.1.le, (q.2.2.2.trans ht₀).le⟩

theorem ht_band (ht₀ : t₀ < Real.pi) (q : Band t₀) : BiSusp.ht (BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) = q.1.2 := by
  rw [BiSusp.ht_mk, coe_proj ht₀]

theorem bandMap_shift (q : Band t₀) : bandMap Δ φ t₀ (shift t₀ q) = bandMap Δ φ t₀ q := by
  show φ.symm (BiSusp.mk (Δ.E (q.1.1 + 1)) _) = _
  rw [Δ.periodic.add_one]; rfl

theorem bandDev_shift (q : Band t₀) : bandDev Δ b t₀ (shift t₀ q) = (Δ.hol : Causal.Flat.lorentz 2) • bandDev Δ b t₀ q := by
  have h : arcPt C.pt (Δ.vlift (q.1.1 + 1)) q.1.2 = (Δ.hol : Causal.Flat.lorentz 2) • arcPt C.pt (Δ.vlift q.1.1) q.1.2 := by
    rw [Δ.vlift_add_one]
    exact (smul_arcPt C.pt Δ.hol (Δ.tpMk_vlift_ne q.1.1) q.1.2).symm
  cases b
  · show -(arcPt C.pt (Δ.vlift (q.1.1 + 1)) q.1.2) = _ • -(arcPt C.pt (Δ.vlift q.1.1) q.1.2)
    rw [h, hs_smul_neg]
  · exact h

theorem nhds_bandMap (ht₀ : t₀ < Real.pi) (ht : ∀ y, BiSusp.ht y < t₀ → y ∈ φ.target) (q : Band t₀) : 𝓝 (bandMap Δ φ t₀ q) = map (bandMap Δ φ t₀) (𝓝 q) := by
  have hproj : 𝓝 (projIcc 0 Real.pi Real.pi_pos.le q.1.2) = map (projIcc 0 Real.pi Real.pi_pos.le) (𝓝 q.1.2) := by
    refine le_antisymm ?_ (continuous_projIcc.tendsto _)
    have h1 : map (projIcc 0 Real.pi Real.pi_pos.le ∘ (Subtype.val : Icc 0 Real.pi → ℝ)) (𝓝 (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) = 𝓝 (projIcc 0 Real.pi Real.pi_pos.le q.1.2) := by
      have : projIcc 0 Real.pi Real.pi_pos.le ∘ (Subtype.val : Icc 0 Real.pi → ℝ) = id := funext fun t => projIcc_val _ t
      rw [this, map_id]
    rw [← h1, ← map_map]
    refine map_mono ?_
    have := (continuous_subtype_val (p := fun t : ℝ => t ∈ Icc 0 Real.pi)).tendsto (projIcc 0 Real.pi Real.pi_pos.le q.1.2)
    rwa [coe_proj ht₀] at this
  have hreg : (Δ.E q.1.1, projIcc 0 Real.pi Real.pi_pos.le q.1.2) ∈ BiSusp.regSet (univ : Set L) :=
    ⟨trivial, by rw [coe_proj ht₀]; exact q.2.2.1, by rw [coe_proj ht₀]; exact q.2.2.2.trans ht₀⟩
  have h2 : 𝓝 (BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) =
      map (fun q : Band t₀ => BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) (𝓝 q) := by
    have h3 := (isOpen_univ.prod isOpen_Ioo : IsOpen (Band t₀)).isOpenEmbedding_subtypeVal.map_nhds_eq q
    rw [show (fun q : Band t₀ => BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) =
      (BiSusp.mk' ∘ Prod.map Δ.E (projIcc 0 Real.pi Real.pi_pos.le)) ∘ Subtype.val from rfl, ← map_map, h3, ← map_map, nhds_prod_eq (x := q.1.1) (y := q.1.2) |> fun h => (show 𝓝 q.1 = _ from h),
      ← Filter.prod_map_map_eq', Δ.periodic.isCoveringMap.isLocalHomeomorph.map_nhds_eq, ← hproj, ← nhds_prod_eq]
    exact BiSusp.nhds_mk hreg
  have h4 : BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2) ∈ φ.symm.source := ht _ (by rw [ht_band ht₀]; exact q.2.2.2)
  show 𝓝 (φ.symm _) = _
  rw [← φ.symm.map_nhds_eq h4, h2, map_map]; rfl

theorem devAt_band (hφ : A.IsIso Δ.suspStructure φ) (ht₀ : t₀ < Real.pi) (ht : ∀ y, BiSusp.ht y < t₀ → y ∈ φ.target) (q : Band t₀)
    (hq : bandMap Δ φ t₀ q ∉ A.sing) : DevAt (signed A b) (bandMap Δ φ t₀) (bandDev Δ b t₀) q := by
  have hmem : ∀ q : Band t₀, BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2) ∈ φ.target := fun q => ht _ (by rw [ht_band ht₀]; exact q.2.2.2)
  have hφc : ∀ q, φ (bandMap Δ φ t₀ q) = BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2) := fun q => φ.right_inv (hmem q)
  have hs : bandMap Δ φ t₀ q ∈ φ.source := φ.map_target (hmem q)
  obtain ⟨e, he, hqe⟩ := A.exists_chart hq
  obtain ⟨χ, hχ, hqχ⟩ := Δ.suspStructure.exists_chart (mt (hφ.1 _ hs).1 hq)
  obtain ⟨g, hg⟩ := hφ.2 _ hs hq e he hqe χ hχ hqχ
  have h0 : 0 < (projIcc 0 Real.pi Real.pi_pos.le q.1.2 : ℝ) := by rw [coe_proj ht₀]; exact q.2.2.1
  have hπ : (projIcc 0 Real.pi Real.pi_pos.le q.1.2 : ℝ) < Real.pi := by rw [coe_proj ht₀]; exact q.2.2.2.trans ht₀
  rw [hφc] at hqχ
  obtain ⟨g', hg'⟩ := GammaLinkCircle.DevData.eventually_chart_lift' (Δ := Δ) hχ (X := Band t₀) (ŝ := fun q => q.1.1) (by fun_prop)
    (τ := fun q => projIcc 0 Real.pi Real.pi_pos.le q.1.2) (x₀ := q) h0 hπ hqχ
  rw [nhds_bandMap ht₀ ht, eventually_map] at hg
  have key : ∀ᶠ q' in 𝓝 q, e (bandMap Δ φ t₀ q') = (g⁻¹ * (g' : Causal.Flat.lorentz 2)) • arcPt C.pt (Δ.vlift q'.1.1) q'.1.2 := by
    filter_upwards [hg, hg'] with q' h1 h2
    rw [hφc, h2, coe_proj ht₀] at h1
    rw [mul_smul, h1, inv_smul_smul]
  cases b
  · refine ⟨e.trans (Homeomorph.neg (HS 2)).toOpenPartialHomeomorph, ⟨e, he, rfl⟩, by simpa using hqe, g⁻¹ * (g' : Causal.Flat.lorentz 2), ?_⟩
    filter_upwards [key] with q' h1
    show -(e (bandMap Δ φ t₀ q')) = _ • -(arcPt C.pt (Δ.vlift q'.1.1) q'.1.2)
    rw [h1, hs_smul_neg]
  · exact ⟨e, he, hqe, _, key⟩

end Apex

/-! ## 4. The winding is `±1`, and the holonomy at the hole -/

section Core

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T Z : Set M} {b : Bool} {E : ℝ → Z} {D : ℝ → ℝ} {f : GTilde} {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- Two lifts to `ℝ` of one map differ by an integer. -/
theorem exists_int {X N : Type*} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] [TopologicalSpace N] {E : ℝ → N} (hE : IsPeriodicCover E) {u v : X → ℝ} (hu : Continuous u) (hv : Continuous v)
    (h : ∀ q, E (u q) = E (v q)) : ∃ n : ℤ, ∀ q, v q = u q + n := by
  obtain ⟨q₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := hE.fiber _ _ (h q₀)
  exact ⟨n, fun q => congrFun (hE.isCoveringMap.eq_of_comp_eq (g₁ := v) (g₂ := fun q => u q + n) hv (hu.add continuous_const)
    (funext fun q => by simp only [Function.comp_apply, hE.add_int]; exact (h q).symm) q₀ hn) q⟩

theorem exists_prod (h : Hyps A T Z b) : ∃ Ψ : ↥(T \ A.sing) ≃ₜ Z × ℝ, ∀ p : ↥(T \ A.sing), FutureEnd (signed A b) 1 p (Ψ p).1 := by
  haveI := h.surface.1.t2Space
  obtain ⟨Ψ, h1, -⟩ := h.side.prod 1 (one_pow 2)
  cases b <;> exact ⟨Ψ, h1⟩

/-- The circle is in the closure of `T ∖ 𝒮`, and not in `T`. -/
theorem circle_mem (h : Hyps A T Z b) {z : M} (hz : z ∈ Z) : z ∈ closure (T \ A.sing) ∧ z ∉ T := by
  haveI := h.surface.1.t2Space
  obtain ⟨Ψ, h1⟩ := exists_prod h
  have h2 := h1 (Ψ.symm (⟨z, hz⟩, 0))
  rw [Ψ.apply_symm_apply] at h2
  refine ⟨?_, fun hT => PhotonSides.notMem_dsPart_of_photon ((HyphypRegular.subset_photonPart_of_mem h.component) hz) (PhotonSides.dsRegions_subset h.region hT)⟩
  have h3 : z ∈ closure {w | (signed A b).IsoFutLeafRel 1 (Ψ.symm (⟨z, hz⟩, 0) : M) w} := by
    rw [ConvergesTo.closure_eq h2]; exact mem_insert _ _
  have hs : {w | (signed A b).IsoFutLeafRel 1 (Ψ.symm (⟨z, hz⟩, 0) : M) w} ⊆ T \ A.sing := fun w hw => ⟨h.side.sat 1 (one_pow 2) _ (Ψ.symm (⟨z, hz⟩, 0)).2.1 w hw, ?_⟩
  · exact closure_mono hs h3
  have := (SingularHSStructure.isoLeafRel_regDeSitter (one_pow 2) (show (signed A b).IsoFutLeafRel 1 _ w from hw).isoLeafRel).2
  have := ((signed A b).mem_regDeSitter_iff.1 this).1
  cases b <;> exact this

/-- **The holonomy at a puncture of `T ∖ 𝒮`**, whatever the type of the link. `(E, D)` a de Sitter-side pair of `Z`, `D (a + 1) = f (D a)`; `x ∈ 𝒮` with `(T ∖ 𝒮) ∪ {x}` open; `C` any link of `x`, `Δ` any developing data of `C`. -/
theorem hol_conj_of_pair (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) (ho : IsOpen (insert x (T \ A.sing)))
    (hC : A.IsApexLink x C) (Δ : C.DevData) :
    ∃ g : Causal.Flat.lorentz 2, (Δ.hol : Causal.Flat.lorentz 2) = g * lor f * g⁻¹ ∨ (Δ.hol : Causal.Flat.lorentz 2) = g * (lor f)⁻¹ * g⁻¹ := by
  haveI := h.compact
  haveI := h.surface.1.t2Space
  have hxs := hC.mem_sing
  have hUo : IsOpen (T \ A.sing) := (h.surface.isOpen_of_mem_dsRegions h.region).sdiff A.isClosed_sing
  have hxU : x ∉ T \ A.sing := fun h => h.2 hxs
  obtain ⟨Ψ, hΨ⟩ := exists_prod h
  obtain ⟨ζ⟩ := id h.circle
  -- a second point outside
  obtain ⟨z, hz, hzx⟩ : ∃ z ∈ Z, z ≠ x := by
    by_cases h1 : (ζ.symm 1 : M) = x
    · refine ⟨ζ.symm (-1), (ζ.symm (-1)).2, fun h2 => ?_⟩
      have h3 := congrArg (Subtype.val : Circle → ℂ) (ζ.symm.injective (Subtype.ext (h1.trans h2.symm)))
      norm_num at h3
    · exact ⟨_, (ζ.symm 1).2, h1⟩
  -- the chart of the apex
  obtain ⟨φ, hxφ, hφ, h0⟩ := (A.isApexLink_iff_forall_devData x C).1 hC Δ
  obtain ⟨t₀, ht0, htπ, htW⟩ := exists_ht_lt C h0 (W := φ.target ∩ φ.symm ⁻¹' insert x (T \ A.sing)) (inter_mem (φ.open_target.mem_nhds (φ.map_source hxφ))
    ((φ.continuousAt_symm (φ.map_source hxφ)).preimage_mem_nhds (by rw [φ.left_inv hxφ]; exact ho.mem_nhds (mem_insert _ _))))
  have ht : ∀ y, BiSusp.ht y < t₀ → y ∈ φ.target := fun y hy => (htW y hy).1
  haveI := (band_spaces ht0).1
  haveI := (band_spaces ht0).2
  set c := bandMap Δ φ t₀ with hc
  have hφc : ∀ q, φ (c q) = BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2) := fun q => φ.right_inv (ht _ (by rw [ht_band htπ]; exact q.2.2.2))
  have hcU : ∀ q, c q ∈ T \ A.sing := fun q => by
    have h3 : c q ∈ insert x (T \ A.sing) := (htW (BiSusp.mk (Δ.E q.1.1) (projIcc 0 Real.pi Real.pi_pos.le q.1.2)) (by rw [ht_band htπ]; exact q.2.2.2)).2
    refine h3.resolve_left fun h1 => ?_
    have h2 := hφc q
    rw [h1] at h2
    rw [h2, ht_band htπ] at h0
    exact q.2.2.1.ne' h0
  have hcn : ∀ q, 𝓝 (c q) = map c (𝓝 q) := nhds_bandMap htπ ht
  have hcc : Continuous c := continuous_iff_continuousAt.2 fun q => (hcn q).ge
  -- the ends, lifted
  have hκ : Continuous fun q => (Ψ ⟨c q, hcU q⟩).1 := continuous_fst.comp (Ψ.continuous.comp (hcc.subtype_mk _))
  obtain ⟨q₀⟩ : Nonempty (Band t₀) := inferInstance
  obtain ⟨e₀, he₀⟩ := hP.cover.surjective (Ψ ⟨c q₀, hcU q₀⟩).1
  obtain ⟨α, ⟨-, hα⟩, -⟩ := hP.cover.isCoveringMap.existsUnique_continuousMap_lifts ⟨_, hκ⟩ q₀ e₀ he₀
  replace hα : ∀ q, E (α q) = (Ψ ⟨c q, hcU q⟩).1 := fun q => congrFun hα q
  obtain ⟨n, hn⟩ := exists_int hP.cover α.continuous (α.continuous.comp (shift t₀).continuous) fun q => by
    rw [Function.comp_apply, hα, hα]
    congr 3
    exact (bandMap_shift q).symm
  replace hn : ∀ q, α (shift t₀ q) = α q + n := hn
  obtain ⟨g, hg⟩ := conj_of_deck (X := Band t₀) h hP hf (one_pow 2) hcn (fun q => (hcU q).1) (fun q => devAt_band hφ htπ ht q (hcU q).2) (shift t₀) bandMap_shift
    bandDev_shift α.continuous (fun q => by rw [hα]; exact hΨ ⟨c q, hcU q⟩) hn
  -- a level of the product near `x`
  obtain ⟨r, hr⟩ := exists_level hUo (Ψ.trans (ζ.prodCongr (Homeomorph.refl ℝ))) hxU ho (Thierry.mem_closure_of_insert h.surface hxU ho) (circle_mem h hz).1 (fun h' => (circle_mem h hz).2 h'.1) hzx
    (W := φ.source ∩ φ ⁻¹' {y | BiSusp.ht y < t₀}) (inter_mem (φ.open_source.mem_nhds hxφ)
      ((φ.continuousAt hxφ).preimage_mem_nhds ((isOpen_lt BiSusp.continuous_ht continuous_const).mem_nhds (by rw [mem_setOf_eq, h0]; exact ht0))))
  let p : ℝ → ↥(T \ A.sing) := fun a => Ψ.symm (E a, r)
  have hpc : Continuous p := Ψ.symm.continuous.comp (hP.cover.isCoveringMap.continuous.prodMk continuous_const)
  have hpV : ∀ a, (p a : M) ∈ φ.source ∧ BiSusp.ht (φ (p a)) < t₀ := fun a => by
    have := hr (ζ (E a))
    have e1 : (Ψ.trans (ζ.prodCongr (Homeomorph.refl ℝ))).symm (ζ (E a), r) = p a := by
      show Ψ.symm (ζ.symm (ζ (E a)), r) = _
      rw [ζ.symm_apply_apply]
    rwa [e1] at this
  obtain ⟨ŝ, θ, hŝ, hθ, hθ0, hY⟩ := Δ.exists_lift_sheet (X := ℝ) (Z := fun a => φ (p a))
    (continuous_iff_continuousAt.2 fun a => (φ.continuousAt (hpV a).1).comp (f := fun a => (p a : M)) (continuous_subtype_val.comp hpc).continuousAt)
    fun a h' => (p a).2.2 ((hφ.1 _ (hpV a).1).1 h')
  have hθt : ∀ a, (θ a : ℝ) = BiSusp.ht (φ (p a)) := fun a => by rw [hY, BiSusp.ht_mk]
  let q : ℝ → Band t₀ := fun a => ⟨(ŝ a, θ a), trivial, (hθ0 a).1, by rw [hθt]; exact (hpV a).2⟩
  have hqc : Continuous q := (hŝ.prodMk (continuous_subtype_val.comp hθ)).subtype_mk _
  have hcq : ∀ a, c (q a) = p a := fun a => by
    show φ.symm (BiSusp.mk (Δ.E (ŝ a)) (projIcc 0 Real.pi Real.pi_pos.le (θ a))) = _
    rw [projIcc_val, ← hY, φ.left_inv (hpV a).1]
  obtain ⟨k, hk⟩ := exists_int hP.cover continuous_id (α.continuous.comp hqc) fun a => by
    rw [Function.comp_apply, hα, show (⟨c (q a), hcU (q a)⟩ : ↥(T \ A.sing)) = p a from Subtype.ext (hcq a)]
    show E a = (Ψ (Ψ.symm (E a, r))).1
    rw [Ψ.apply_symm_apply]
  have hp1 : p 1 = p 0 := by show Ψ.symm (E 1, r) = Ψ.symm (E 0, r); rw [show E 1 = E 0 from by simpa using hP.cover.add_one 0]
  have h1 : BiSusp.mk (Δ.E (ŝ 1)) (θ 1) = BiSusp.mk (Δ.E (ŝ 0)) (θ 0) := by rw [← hY, ← hY, hp1]
  have hE1 : Δ.E (ŝ 0) = Δ.E (ŝ 1) := by
    have := congrArg BiSusp.base h1
    rw [BiSusp.base_mk (hθ0 1).1 (hθ0 1).2, BiSusp.base_mk (hθ0 0).1 (hθ0 0).2] at this
    exact this.symm
  have hθ1 : (θ 1 : ℝ) = θ 0 := by rw [hθt, hθt, hp1]
  obtain ⟨m, hm⟩ := Δ.periodic.fiber _ _ hE1
  have hit : ∀ (m : ℤ) (q q' : Band t₀), q'.1 = (q.1.1 + m, q.1.2) → α q' = α q + n * m := fun m => by
    have h2 : ∀ (m : ℕ) (q q' : Band t₀), q'.1 = (q.1.1 + m, q.1.2) → α q' = α q + n * m := fun m => by
      induction m with
      | zero => intro q q' h; rw [show q' = q from Subtype.ext (by rw [h]; simp)]; simp
      | succ m ih =>
        intro q q' h
        let q₁ : Band t₀ := ⟨(q.1.1 + m, q.1.2), trivial, q.2.2⟩
        rw [show q' = shift t₀ q₁ from Subtype.ext (by rw [h]; show _ = (q.1.1 + m + 1, q.1.2); push_cast; rw [add_assoc]), hn, ih q q₁ rfl]
        push_cast; ring
    intro q q' h
    obtain ⟨m, rfl | rfl⟩ := m.eq_nat_or_neg
    · have := h2 m q q' (by simpa using h); simpa using this
    · have := h2 m q' q (Prod.ext (by rw [h]; push_cast; ring) (by rw [h]))
      push_cast; linarith
  have h3 := hit m (q 0) (q 1) (Prod.ext hm hθ1)
  have h4 : α (q 1) = 1 + k := hk 1
  have h5 : α (q 0) = 0 + k := hk 0
  have h6 : n * m = 1 := by
    have : (n : ℝ) * m = 1 := by linarith
    exact_mod_cast this
  rcases Int.eq_one_or_neg_one_of_mul_eq_one h6 with rfl | rfl
  · exact ⟨g, Or.inl (by rw [hg, zpow_one])⟩
  · exact ⟨g, Or.inr (by rw [hg, zpow_neg_one])⟩

end Core

/-! ## 5. The type of an element that fixes a point -/

section Fix

open GX.ModelGamma (IsHyp isHyp_conj_iff isHyp_Bo_iff)
open GX.HypExpDisc (bdPt exists_bdPt bdPt_eq_iff)
open GX.ConeRecutCircle (bdPt_apply lor_surjective)

variable {p : HS 2} {f : GTilde}

/-- An element of `SO₀(1,2)`, not `1`, that fixes a vector of `dS²` is hyperbolic. -/
theorem isHyp_of_fix (hp : p ∈ HS.piece 2 .deSitter) (γ : GammaP p) (h1 : γ ≠ 1) : IsHyp (γ : Causal.Flat.lorentz 2) := by
  have hq : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  have hr := Real.sqrt_pos.2 hq
  obtain ⟨B, hB⟩ := exists_lorentz_spaceUnit (u := (Real.sqrt (Causal.Flat.minkQ (p : 𝕄)))⁻¹ • (p : 𝕄)) (by
    rw [Causal.Flat.minkQ_smul, inv_pow, Real.sq_sqrt hq.le, inv_mul_cancel₀ hq.ne'])
  have hγ : ((γ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := gammaP_coe_apply_pt γ
  have he : ((0 : ℝ), eSp 0) = (mink3 0 1 0 : 𝕄) := by
    refine Prod.ext rfl ?_
    ext i; fin_cases i <;> simp [eSp, mink3]
  rw [he] at hB
  obtain ⟨ζ, hζ⟩ := exists_boost_of_fix (A := B⁻¹ * (γ : Causal.Flat.lorentz 2) * B) (by
    show (B : 𝕄 ≃ₗ[ℝ] 𝕄).symm (((γ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) ((B : 𝕄 ≃ₗ[ℝ] 𝕄) (mink3 0 1 0))) = _
    rw [hB, map_smul, hγ, ← hB, LinearEquiv.symm_apply_apply])
  have h2 : (γ : Causal.Flat.lorentz 2) = B * PosposNormalisation.Bo ζ * B⁻¹ := by
    show _ = B * HS.boost (d := 2) 1 ζ * B⁻¹
    rw [← hζ]; group
  rw [h2, isHyp_conj_iff, isHyp_Bo_iff]
  rintro rfl
  refine h1 (Subtype.ext ?_)
  rw [h2, show PosposNormalisation.Bo 0 = 1 from boost_one_zero]; simp

/-- An element of `SO₀(1,2)`, not `1`, that fixes a light-like vector is parabolic. -/
theorem isParabolic_of_fix (hp : Causal.Flat.minkQ (p : 𝕄) = 0) (γ : GammaP p) (h1 : γ ≠ 1) : PSL2.IsParabolic (pslEquivLorentz.symm (γ : Causal.Flat.lorentz 2)) := by
  have hγ : ((γ : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄) = p := gammaP_coe_apply_pt γ
  have hγ' : (γ : Causal.Flat.lorentz 2) • p = p := by
    rw [hs_smul_def, linRaySmul_eq_iff]
    exact ⟨1, one_pos, by rw [one_smul]; exact hγ⟩
  obtain ⟨b, hb⟩ : ∃ b : Bool, p ∈ HS.piece 2 (bdPiece b) := by
    rcases (HS.minkQ_eq_zero_iff_mem_bd _).1 hp with h | h
    · exact ⟨true, h⟩
    · exact ⟨false, h⟩
  obtain ⟨y, rfl⟩ := exists_bdPt hb
  obtain ⟨f₀, hf₀⟩ := lor_surjective (γ : Causal.Flat.lorentz 2)
  obtain ⟨n, hn⟩ : ∃ n : ℤ, f₀ y - y = n := bdPt_eq_iff.1 (by rw [bdPt_apply, hf₀, hγ'])
  set f := GTilde.delta ^ (-n) * f₀ with hf
  have hl : lor f = (γ : Causal.Flat.lorentz 2) := by rw [hf, lor_mul, LiteralSphere.lor_delta_zpow, one_mul, hf₀]
  have hfix : f y = y := by rw [hf, GTilde.coe_mul_apply, GTilde.delta_zpow_apply]; push_cast; linarith
  have hsymm : pslEquivLorentz.symm (γ : Causal.Flat.lorentz 2) = GTilde.toPSL f := by rw [← hl, lor, MulEquiv.symm_apply_apply]
  have hne : lor f ≠ 1 := by rw [hl]; exact fun h => h1 (Subtype.ext h)
  rw [hsymm]
  rcases PSL2.trichotomy (GTilde.toPSL f) with h | h | h | h
  · exact absurd (by rw [lor, h, map_one]) hne
  · exact absurd hfix (GTilde.IsElliptic.apply_ne h y)
  · exact h
  · exact absurd (HypDegreeHyperbolic.eq_one_of_null hb h ⟨y, hfix⟩ (by rw [hl]; exact hγ)) hne

/-- The type of `f` is that of a conjugate of `lor f`, or of its inverse. -/
theorem isHyperbolic_of_conj {γ g : Causal.Flat.lorentz 2} (h : lor f = g * γ * g⁻¹) (hγ : IsHyp γ) : GTilde.IsHyperbolic f := by
  have h1 : IsHyp (lor f) := by rw [h, isHyp_conj_iff]; exact hγ
  rwa [IsHyp, lor, MulEquiv.symm_apply_apply] at h1

theorem isParabolic_of_conj {γ g : Causal.Flat.lorentz 2} (h : lor f = g * γ * g⁻¹) (hγ : PSL2.IsParabolic (pslEquivLorentz.symm γ)) : GTilde.IsParabolic f := by
  have h1 : PSL2.IsParabolic (pslEquivLorentz.symm (lor f)) := by rw [h, map_mul, map_mul, map_inv, PosposNormalisation.isParabolic_conj_iff]; exact hγ
  rwa [lor, MulEquiv.symm_apply_apply] at h1

theorem conj_swap {a c : Causal.Flat.lorentz 2} (h : ∃ g : Causal.Flat.lorentz 2, a = g * c * g⁻¹ ∨ a = g * c⁻¹ * g⁻¹) :
    ∃ g : Causal.Flat.lorentz 2, c = g * a * g⁻¹ ∨ c = g * a⁻¹ * g⁻¹ := by
  obtain ⟨g, rfl | rfl⟩ := h
  · exact ⟨g⁻¹, Or.inl (by group)⟩
  · exact ⟨g⁻¹, Or.inr (by group)⟩

/-- `γ` is a boost of rapidity `ζ`, up to conjugation. -/
def IsBoost (γ : Causal.Flat.lorentz 2) (ζ : ℝ) : Prop := ∃ g : Causal.Flat.lorentz 2, γ = g * HS.boost (d := 2) 1 ζ * g⁻¹

variable {γ γ' : Causal.Flat.lorentz 2} {ζ : ℝ}

theorem IsBoost.inv (h : IsBoost γ ζ) : IsBoost γ⁻¹ ζ := by
  obtain ⟨g, rfl⟩ := h
  refine ⟨g * FlatHalfCone.halfRot, ?_⟩
  have h1 := GottHole.HoleTriangle.halfRot_boost ζ
  have h2 : (HS.boost (d := 2) 1 ζ)⁻¹ = HS.boost (d := 2) 1 (-ζ) := by
    have := PhotonPair.PhotonTriangle.boost_inv (-ζ)
    rwa [neg_neg] at this
  calc (g * HS.boost (d := 2) 1 ζ * g⁻¹)⁻¹ = g * (HS.boost (d := 2) 1 ζ)⁻¹ * g⁻¹ := by group
    _ = _ := by rw [h2, ← h1]; group

theorem IsBoost.conj (h : IsBoost γ ζ) (h' : ∃ g : Causal.Flat.lorentz 2, γ' = g * γ * g⁻¹ ∨ γ' = g * γ⁻¹ * g⁻¹) : IsBoost γ' ζ := by
  obtain ⟨g, rfl | rfl⟩ := h'
  · obtain ⟨k, rfl⟩ := h; exact ⟨g * k, by group⟩
  · obtain ⟨k, hk⟩ := h.inv; exact ⟨g * k, by rw [hk]; group⟩

/-- A hyperbolic element is conjugate to its inverse in `SO₀(1,2)`. -/
theorem conj_inv_of_isHyp (h : IsHyp γ) : ∃ g : Causal.Flat.lorentz 2, γ⁻¹ = g * γ * g⁻¹ := by
  obtain ⟨ζ, -, B, hB⟩ := ModelGamma.exists_conj_Bo h
  have h1 : IsBoost γ ζ := ⟨B⁻¹, by show γ = B⁻¹ * PosposNormalisation.Bo ζ * B⁻¹⁻¹; rw [← hB]; group⟩
  obtain ⟨g₁, h2⟩ := id h1
  obtain ⟨g₂, h3⟩ := h1.inv
  exact ⟨g₂ * g₁⁻¹, by rw [h3, h2]; group⟩

/-- For a hyperbolic `f` the sign does not matter. -/
theorem both_of_isHyperbolic (hf : GTilde.IsHyperbolic f) (h : ∃ g : Causal.Flat.lorentz 2, lor f = g * γ * g⁻¹ ∨ lor f = g * γ⁻¹ * g⁻¹) :
    (∃ g : Causal.Flat.lorentz 2, lor f = g * γ * g⁻¹) ∧ ∃ g : Causal.Flat.lorentz 2, lor f = g * γ⁻¹ * g⁻¹ := by
  have h1 : IsHyp (lor f) := by rw [IsHyp, lor, MulEquiv.symm_apply_apply]; exact hf
  obtain ⟨k, hk⟩ := conj_inv_of_isHyp h1
  have h2 : lor f = k⁻¹ * (lor f)⁻¹ * k := by rw [hk]; group
  obtain ⟨g, hg | hg⟩ := h
  · refine ⟨⟨g, hg⟩, k⁻¹ * g, ?_⟩
    calc lor f = k⁻¹ * (lor f)⁻¹ * k := h2
      _ = _ := by rw [hg]; group
  · refine ⟨⟨k⁻¹ * g, ?_⟩, g, hg⟩
    calc lor f = k⁻¹ * (lor f)⁻¹ * k := h2
      _ = _ := by rw [hg]; group

end Fix

/-! ## 6. The hole -/

section Hole

universe u

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool} {E : ℝ → Z} {D : ℝ → ℝ} {f : GTilde} {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `x ∈ closure T` **is the hole of `T`**: a BTZ-like point of `T`, or an extreme BTZ-like point of `frontier T`; `C` is a link of `x`. -/
def IsHoleLink (A : SingularHSStructure M) (T : Set M) (x : M) (C : GammaLinkCircle L) : Prop :=
  A.IsApexLink x C ∧ (x ∈ T ∧ (C.HasType .btzFuture ∨ C.HasType .btzPast) ∨ x ∈ frontier T ∧ ∃ c, C.HasType (.extremeBTZ c))

theorem subsingleton_sing (h : Hyps A T Z b) : (T ∩ A.sing).Subsingleton :=
  haveI := h.compact
  (regionOver_of_adjacent h.surface h.degrees h.region h.no_ccc h.btz h.component h.adjacent).subsingleton

/-- The hole is a puncture of `T ∖ 𝒮`. -/
theorem IsHoleLink.isOpen (h : Hyps A T Z b) (hx : IsHoleLink A T x C) : IsOpen (insert x (T \ A.sing)) := by
  haveI := h.surface.1.t2Space
  have hs := subsingleton_sing h
  have hTo := h.surface.isOpen_of_mem_dsRegions h.region
  obtain ⟨hC, ⟨hxT, -⟩ | ⟨hxf, c, hc⟩⟩ := hx
  · have : insert x (T \ A.sing) = T := by
      ext w
      refine ⟨fun hw => hw.elim (fun h => h ▸ hxT) fun h => h.1, fun hw => ?_⟩
      by_cases hws : w ∈ A.sing
      · exact Or.inl (hs ⟨hw, hws⟩ ⟨hxT, hC.mem_sing⟩)
      · exact Or.inr ⟨hw, hws⟩
    rw [this]; exact hTo
  · have hp := HSAnnulusFill.isPuncture_of_extreme h.surface h.region ⟨L, inferInstance, C, hC, c, hc⟩ (frontier_subset_closure hxf)
    have : insert x (T \ A.sing) = insert x T \ (T ∩ A.sing) := by
      ext w
      constructor
      · rintro (rfl | hw)
        · exact ⟨mem_insert _ _, fun h => hp.notMem h.1⟩
        · exact ⟨Or.inr hw.1, fun h => hw.2 h.2⟩
      · rintro ⟨rfl | hw, hw'⟩
        · exact mem_insert _ _
        · exact Or.inr ⟨hw, fun h => hw' ⟨hw, h⟩⟩
    rw [this]
    exact hp.isOpen_insert.sdiff hs.finite.isClosed

theorem hol_ne_one (hC : C.HasType .btzFuture ∨ C.HasType .btzPast ∨ ∃ c, C.HasType (.extremeBTZ c)) (Δ : C.DevData) : Δ.hol ≠ 1 := by
  refine Δ.hol_ne_one_of_degree_eq_zero ?_ (not_lt.2 ?_)
  · rcases hC with hC | hC | ⟨c, hC⟩ <;> rw [GammaLinkCircle.hasType_iff.1 hC] <;> rfl
  · rcases hC with hC | hC | ⟨c, hC⟩
    · exact (minkQ_pos_of_mem_deSitter (GammaLinkCircle.btz_data (Or.inr hC)).1).le
    · exact (minkQ_pos_of_mem_deSitter (GammaLinkCircle.btz_data (Or.inl hC)).1).le
    · exact (GammaLinkCircle.cuspExtreme_data ⟨c, Or.inr rfl⟩ hC).1.ge

/-- **The holonomy of the hole is that of the circle, or its inverse, up to conjugation**, on a de Sitter-side pair of either sense. -/
theorem hole_of_pair (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) (hx : IsHoleLink A T x C) (Δ : C.DevData) :
    ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹ ∨ lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹ :=
  conj_swap (hol_conj_of_pair h hP hf (hx.isOpen h) hx.1 Δ)

/-- **(a), the type**: if `T` has a BTZ-like point, `f` is hyperbolic. -/
theorem isHyperbolic_of_pair (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) (hxT : x ∈ T) (hC : A.IsApexLink x C)
    (ht : C.HasType .btzFuture ∨ C.HasType .btzPast) : GTilde.IsHyperbolic f := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp := (GammaLinkCircle.btz_data ht.symm).1
  have h1 := hol_ne_one (ht.elim Or.inl fun h => Or.inr (Or.inl h)) Δ
  obtain ⟨g, hg | hg⟩ := hole_of_pair h hP hf ⟨hC, Or.inl ⟨hxT, ht⟩⟩ Δ
  · exact isHyperbolic_of_conj hg (isHyp_of_fix hp Δ.hol h1)
  · exact isHyperbolic_of_conj hg (isHyp_of_fix hp Δ.hol⁻¹ (inv_ne_one.2 h1))

/-- **(b), the type**: if `T` ends at an extreme BTZ-like point, `f` is parabolic. -/
theorem isParabolic_of_pair (h : Hyps A T Z b) (hP : IsSidePair A T Z b E D) (hf : ∀ a, D (a + 1) = f (D a)) (hxT : x ∈ frontier T) (hC : A.IsApexLink x C)
    {c : Bool} (ht : C.HasType (.extremeBTZ c)) : GTilde.IsParabolic f := by
  obtain ⟨Δ⟩ := C.nonempty_devData
  have hp := (GammaLinkCircle.cuspExtreme_data ⟨c, Or.inr rfl⟩ ht).1
  have h1 := hol_ne_one (Or.inr (Or.inr ⟨c, ht⟩)) Δ
  obtain ⟨g, hg | hg⟩ := hole_of_pair h hP hf ⟨hC, Or.inr ⟨hxT, c, ht⟩⟩ Δ
  · exact isParabolic_of_conj hg (isParabolic_of_fix hp Δ.hol h1)
  · exact isParabolic_of_conj hg (isParabolic_of_fix hp Δ.hol⁻¹ (inv_ne_one.2 h1))

/-- **(a) The hole in `T`.** `h : Hyps A T Z b`, `f` a lifted holonomy of `Z` from the side of `T`; `x ∈ T` with a link `C` of type `.btzFuture` or `.btzPast`. Then for all developing data `Δ` of `C`, `lor f` is conjugate in `SO₀(1,2)` to `Δ.hol`, and to its inverse, the two being conjugate; and `f` is hyperbolic. -/
theorem hole_btz (h : Hyps A T Z b) (hf : HasSideHolonomy A T Z b f) (hxT : x ∈ T) (hC : A.IsApexLink x C) (ht : C.HasType .btzFuture ∨ C.HasType .btzPast) :
    (∀ Δ : C.DevData, (∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹) ∧ ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹) ∧ GTilde.IsHyperbolic f := by
  obtain ⟨E, D, hP, -, hf⟩ := hf
  have hh := isHyperbolic_of_pair h hP hf hxT hC ht
  exact ⟨fun Δ => both_of_isHyperbolic hh (hole_of_pair h hP hf ⟨hC, Or.inl ⟨hxT, ht⟩⟩ Δ), hh⟩

/-- **(b) The hole at the end of `T`.** The same if `x ∈ frontier T` has a link of type `.extremeBTZ c`; then `f` is parabolic. That `T ∩ 𝒮 = ∅` and `x ∉ Z` are not hypotheses; the first is a conclusion. -/
theorem hole_extreme (h : Hyps A T Z b) (hf : HasSideHolonomy A T Z b f) (hxT : x ∈ frontier T) (hC : A.IsApexLink x C) {c : Bool} (ht : C.HasType (.extremeBTZ c)) :
    (∀ Δ : C.DevData, ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹ ∨ lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹) ∧ GTilde.IsParabolic f ∧ T ∩ A.sing = ∅ := by
  obtain ⟨E, D, hP, -, hf⟩ := hf
  have hpar := isParabolic_of_pair h hP hf hxT hC ht
  refine ⟨hole_of_pair h hP hf ⟨hC, Or.inr ⟨hxT, c, ht⟩⟩, hpar, eq_empty_of_forall_notMem fun y hy => ?_⟩
  obtain ⟨L', _, C', hC', ht'⟩ := h.btz y hy
  exact (isHyperbolic_of_pair h hP hf hy.1 hC' ht'.symm).ne' hpar.1

end Hole

/-! ## 7. The table of N5: the hyperbolic and the parabolic rows -/

section Table

universe u

open GX.PosposBothAssembly (IsAdjacentAlong)
open GX.HypExpDisc (IsHypSidePair)
open GX.LeafExtended (sTwo)
open GX.PhotonSides GX.RegionGraph GX.RegionFrontier GX.AnnulusSides GX.HyphypNonPositive
open GX.Thierry (HolePicture)

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {T H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}

/-- **The first alternative of `GX.Thierry.HolePicture`**: `T` is an open disc with `frontier T = Z` and exactly one BTZ-like point, of the sign `!b`. -/
def DiscHole (A : SingularHSStructure M) (b : Bool) (T Z : Set M) : Prop :=
  IsOpenDisk T ∧ frontier T = Z ∧ (∃! x, x ∈ T ∧ A.IsBTZLikeAt x) ∧ ∀ x ∈ T, A.IsBTZLikeAt x → ExtLeafProduct.IsBTZOfSign A (!b) x

/-- **The second alternative**: `T` is an open annulus without BTZ-like point, that ends at one extreme BTZ-like point, of the sign `!b`. -/
def ExtremeHole (A : SingularHSStructure M) (b : Bool) (T Z : Set M) : Prop :=
  IsOpenAnnulus T ∧ (∀ x ∈ T, ¬ A.IsBTZLikeAt x) ∧ ∃ x, x ∉ T ∧ x ∉ Z ∧ frontier T = insert x Z ∧ IsOpenDisk (insert x T) ∧
    ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L), A.IsApexLink x K ∧ K.HasType (.extremeBTZ (!b))

/-- The de Sitter side of a circle of photons, in a closed causal surface, for a `T` without point of degree `2` over `dS²`. -/
theorem hyps_of_adjacent (hS : IsClosedCausalHSSurface A) (hT : T ∈ A.dsRegions) (hh : T ∩ sTwo A = ∅) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H Z) :
    DeSitterSide.Hyps A T Z b := by
  haveI := hS.compactSpace
  have hA := hS.isSingularHSSurface
  haveI := hA.1.t2Space
  have hhd := not_highDegree_of_isCausal hS.isCausal
  have hs := sides_of_isAdjacentAlong hA hhd hT hH hadj
  obtain ⟨ζ⟩ := id hadj.circle
  exact ⟨inferInstance, hA, hhd, hT, fun ⟨γ, h1, _⟩ => hS.isCausal.2 ⟨γ, h1⟩,
    fun x hx => (MisnerNear.sing_of_isCausal hS.isCausal x hx.2 (dsRegions_subset hT hx.1)).resolve_right fun h => (hh ▸ (⟨hx.1, h⟩ : x ∈ T ∩ sTwo A) : x ∈ (∅ : Set M)),
    mem_nonisolatedComponents_of_sides hA hhd hadj.component hs, ⟨_, ⟨(ζ.symm 1).2, hs.closure_ds (ζ.symm 1).2⟩, hs.sign (ζ.symm 1).2⟩, hadj.circle⟩

/-- Without singular point on `Z`, a pair from the side of `H` is one from the side of `T`. -/
theorem isSidePair_of_hyp (h : DeSitterSide.Hyps A T Z b) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H Z) (hns : ∀ z ∈ Z, z ∉ A.sing)
    (hP : IsHypSidePair A Z H b E D) : ∃ E' : ℝ → Z, (∀ s, (E' s : M) = E s) ∧ IsSidePair A T Z b E' D := by
  haveI := h.surface.1.t2Space
  obtain ⟨E₁, hE₁, rfl⟩ := LightlikeSides.isPeriodicCover_of_pair hP
  have h' : SideLocal.Hyps A T H Z b := ⟨h.surface, h.degrees, h.component, h.circle, sides_of_isAdjacentAlong h.surface h.degrees h.region hH hadj⟩
  exact ⟨E₁, fun _ => rfl, (h'.isSidePair_iff_isHypSidePair hns).2 hP⟩

/-- **The table of N5**, for one `f`: what `T` is, and the holonomy of its hole, by the type of `f`. -/
structure IsTable (A : SingularHSStructure M) (b : Bool) (T H Z : Set M) (f : GTilde) : Prop where
  picture : HolePicture A b T H Z
  hyperbolic_iff : GTilde.IsHyperbolic f ↔ DiscHole A b T Z
  parabolic_iff : GTilde.IsParabolic f ↔ ExtremeHole A b T Z
  type : GTilde.IsHyperbolic f ∨ GTilde.IsParabolic f
  exists_hole : ∃ (x : M) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), IsHoleLink A T x C
  /-- at the hole, for every link and all developing data, the holonomy is that of `Z` or its inverse, up to conjugation -/
  hol : ∀ (x : M) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), IsHoleLink A T x C → ∀ Δ : C.DevData,
    ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹ ∨ lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹
  /-- in the hyperbolic row, both -/
  hol_both : GTilde.IsHyperbolic f → ∀ (x : M) (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), IsHoleLink A T x C → ∀ Δ : C.DevData,
    (∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹) ∧ ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹

/-- **(c) The table.** The hypotheses of `GX.BlackHole.black_hole`; `T` has no point of degree `2` over `dS²`, `Z` no singular point; `D (s + 1) = f (D s)` on a pair of `Z` **from the side of `H`**, not onto. Then `T` is as in `HolePicture`;
`f` is hyperbolic iff `T` is a disc with a BTZ-like point, parabolic iff `T` ends at an extreme BTZ-like point, and one of the two holds; and at the hole `lor f` is conjugate to `Δ.hol` or to its inverse. -/
theorem table (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions) (hh : T ∩ sTwo A = ∅) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H Z)
    (hns : ∀ z ∈ Z, z ∉ A.sing) (hD : IsHypSidePair A Z H b E D) (hf : ∀ s, D (s + 1) = f (D s)) (hno : ¬ Function.Surjective D) : IsTable A b T H Z f := by
  have h := hyps_of_adjacent hS hT hh hH hadj
  obtain ⟨E', -, hP⟩ := isSidePair_of_hyp h hH hadj hns hD
  have hpic := (BlackHole.black_hole hS hp hT (fun x hx => absurd hx (hh ▸ notMem_empty x)) hH hadj hD hno).2.1
  have h1 : DiscHole A b T Z → GTilde.IsHyperbolic f := fun ⟨_, _, ⟨x, ⟨hx, L, _, C, hC, ht⟩, _⟩, _⟩ => isHyperbolic_of_pair h hP hf hx hC ht.symm
  have h2 : ExtremeHole A b T Z → GTilde.IsParabolic f := fun ⟨_, _, x, _, _, hfr, _, L, _, K, hK, ht⟩ => isParabolic_of_pair h hP hf (hfr ▸ mem_insert _ _) hK ht
  have h3 : GTilde.IsHyperbolic f → ¬ GTilde.IsParabolic f := fun a c => a.ne' c.1
  have hor : DiscHole A b T Z ∨ ExtremeHole A b T Z := hpic.hole
  refine ⟨hpic, ⟨fun a => hor.resolve_right fun c => h3 a (h2 c), h1⟩, ⟨fun a => hor.resolve_left fun c => h3 (h1 c) a, h2⟩, hor.imp h1 h2, ?_,
    fun x L _ C hC Δ => hole_of_pair h hP hf hC Δ, fun hh x L _ C hC Δ => both_of_isHyperbolic hh (hole_of_pair h hP hf hC Δ)⟩
  rcases hor with ⟨_, _, ⟨x, ⟨hx, L, _, C, hC, ht⟩, _⟩, _⟩ | ⟨_, _, x, _, _, hfr, _, L, _, K, hK, ht⟩
  · exact ⟨x, L, inferInstance, C, hC, Or.inl ⟨hx, ht.symm⟩⟩
  · exact ⟨x, L, inferInstance, K, hK, Or.inr ⟨hfr ▸ mem_insert _ _, _, ht⟩⟩

/-- **(c), on the charts of `A` along `Z`**: `f` a lifted holonomy of record, `GX.EndsProjective.HasHolonomy`, with a fixed point in `ℝP̃¹`. -/
theorem table_of_hasHolonomy (hS : IsClosedCausalHSSurface A) (hp : A.IsPositiveGlue) (hT : T ∈ A.dsRegions) (hh : T ∩ sTwo A = ∅) (hH : H ∈ A.hypRegions b) (hadj : IsAdjacentAlong A T H Z)
    (hns : ∀ z ∈ Z, z ∉ A.sing) (hf : EndsProjective.HasHolonomy A Z f) (hfix : ∃ y, f y = y) : IsTable A b T H Z f := by
  have h := hyps_of_adjacent hS hT hh hH hadj
  obtain ⟨E, D, hP, -, hf⟩ := (hasSideHolonomy_iff_hasHolonomy h hns).2 hf
  have h' : SideLocal.Hyps A T H Z b := ⟨h.surface, h.degrees, h.component, h.circle, sides_of_isAdjacentAlong h.surface h.degrees h.region hH hadj⟩
  have hD := (h'.isSidePair_iff_isHypSidePair hns).1 hP
  exact table hS hp hT hh hH hadj hns hD hf ((BlackHole.fixed_iff_not_surjective hD hf).1 hfix)

end Table

/-! ## 8. The instances -/

section Instances

open GX.HSTri (Dbl vertex SideTriangle)
open GX.GottHole (HoleTriangle IsNormal)
open GX.PhotonPair (PhotonTriangle)
open GX.HypExpDisc (IsHypSidePair)
open GX.LeafExtended (sTwo sTwo_subset_sing)
open GX.PhotonSides GX.RegionGraph GX.RegionFrontier GX.AnnulusSides GX.HyphypNonPositive

/-- **Two massive particles** (`GX.GottHole`), for every triangle `T`, `ℓ = T.rap`: the hypotheses of `table` hold, `f` is hyperbolic, `D` is the disc; and at `v₀`, for every link and all data, the holonomy is a boost of rapidity `2ℓ`, as the total momentum `σ₁σ₂` is, up to conjugation. -/
theorem instance_gott (T : HoleTriangle) :
    DeSitterSide.Hyps T.double T.D T.photons false ∧ (∀ z ∈ T.photons, z ∉ T.double.sing) ∧ IsBoost (T.chg 2 1) (2 * T.rap) ∧
      (∃ (E : ℝ → Dbl) (D : ℝ → ℝ) (f : GTilde), IsHypSidePair T.double T.photons T.H false E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ ¬ Function.Surjective D ∧
        GTilde.IsHyperbolic f ∧ IsBoost (lor f) (2 * T.rap) ∧ DiscHole T.double false T.D T.photons ∧ IsTable T.double false T.D T.H T.photons f) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.HasType .btzFuture ∧ IsHoleLink T.double T.D (vertex 0) C) ∧
      ∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), T.double.IsApexLink (vertex 0) C → ∀ Δ : C.DevData, IsBoost (Δ.hol : Causal.Flat.lorentz 2) (2 * T.rap) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.picture'
  have hTm : T.D ∈ T.double.dsRegions := by rw [h1]; rfl
  have hHm : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  have hs : T.D ∩ sTwo T.double = ∅ := by rw [T.sTwo_eq, inter_empty]
  have h := hyps_of_adjacent T.surface hTm hs hHm h2.adj
  have hns : ∀ z ∈ T.photons, z ∉ T.double.sing := fun z hz ⟨i, hi⟩ => by
    rw [← T.photonPart_eq, ← hi] at hz; exact T.notMem_photonPart hz
  have hm : IsBoost (T.chg 2 1) (2 * T.rap) := T.momentum_boost
  obtain ⟨E, D, f, g, hP, hf, hno, -, hhy, hg⟩ := T.exists_pair
  have hb : IsBoost (lor f) (2 * T.rap) := hm.conj ⟨g, Or.inl hg⟩
  obtain ⟨E', -, hP'⟩ := isSidePair_of_hyp h hHm h2.adj hns hP
  have ht := table T.surface T.isPositiveGlue hTm hs hHm h2.adj hns hP hf hno
  obtain ⟨L, _, C, hC, hty⟩ := T.btzFuture
  have hhole : IsHoleLink T.double T.D (vertex 0) C := ⟨hC, Or.inl ⟨mem_connectedComponentIn (Or.inr T.vertex_zero_mem), Or.inl hty⟩⟩
  exact ⟨h, hns, hm, ⟨E, D, f, hP, hf, hno, hhy, hb, ht.hyperbolic_iff.1 hhy, ht⟩, ⟨L, inferInstance, C, hty, hhole⟩,
    fun L' _ C' hC' Δ => hb.conj (hol_conj_of_pair h hP' hf (hhole.isOpen h) hC' Δ)⟩

/-- In normal position the link at `v₀` depends on `ℓ` only. -/
theorem exists_common_link {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.HasType .btzFuture ∧
    ∀ (t : SideTriangle) (j j' : Fin 3), IsNormal t j j' ℓ → t.double.IsApexLink (vertex 0) C := by
  obtain ⟨s, s0, s1, s2, s3, s4⟩ := GottHole.exists_dsTriangle hℓ
  obtain ⟨L, _, C, hC, ht⟩ := GottHole.btzFuture_ds s s0 s3 s4
  refine ⟨L, inferInstance, C, ht, fun t j j' h => ?_⟩
  obtain ⟨φ, h1, h2, h3⟩ := GottHole.exists_germ h.hj h.hj' h.hjj' s (h.v₀.trans s0.symm) (h.nj.trans s1.symm) (h.nj'.trans s2.symm)
  exact h2 ▸ (ConeRecut.isApexLink_iff_of_isIso h3 h1 C).2 hC

/-- **Two photons** (`GX.PhotonPair`), for every triangle `T`, `ℓ = T.rap`: the circle goes through the two light-like points; the hypotheses of `hole_btz` hold; from the side of the de Sitter region every lifted holonomy is hyperbolic, a boost of rapidity `2ℓ` up to conjugation, as the total momentum `σ₁σ₂` and the holonomy at `v₀` are.
From the side of `H` the lifted holonomy is `δ : s ↦ s + 1` (`GX.PhotonPair.PhotonTriangle.circ_pair`), over `1`: the last clause of `table` is false of it, and there « `Z` without singular point » and « not onto » both fail. -/
theorem instance_photon (T : PhotonTriangle) :
    DeSitterSide.Hyps T.double T.D T.photons false ∧ IsBoost (T.chg 2 1) (2 * T.rap) ∧
      (∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.HasType .btzFuture ∧ IsHoleLink T.double T.D (vertex 0) C) ∧
      (∀ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), T.double.IsApexLink (vertex 0) C → ∀ Δ : C.DevData, IsBoost (Δ.hol : Causal.Flat.lorentz 2) (2 * T.rap)) ∧
      (∃ f, HasSideHolonomy T.double T.D T.photons false f) ∧
      (∀ f, HasSideHolonomy T.double T.D T.photons false f → GTilde.IsHyperbolic f ∧ IsBoost (lor f) (2 * T.rap)) ∧
      ∃ E : ℝ → Dbl, IsHypSidePair T.double T.photons T.H false E id ∧ (∀ s : ℝ, id (s + 1) = GTilde.delta (id s)) ∧ lor GTilde.delta = 1 ∧ ¬ IsBoost (1 : Causal.Flat.lorentz 2) (2 * T.rap) := by
  obtain ⟨h1, h2, h3, h4⟩ := T.picture
  have hTm : T.D ∈ T.double.dsRegions := by rw [h1]; rfl
  have hHm : T.H ∈ T.double.hypRegions false := by rw [T.hypRegions_eq.1]; rfl
  have hs : T.D ∩ sTwo T.double = ∅ := by rw [T.sTwo_eq, inter_empty]
  have h := hyps_of_adjacent T.surface hTm hs hHm h2.adj
  have hv : vertex 0 ∈ T.D := mem_connectedComponentIn (Or.inr T.vertex_zero_mem)
  obtain ⟨L, _, C, hty, hC⟩ := exists_common_link T.rap_pos
  have hCT : T.double.IsApexLink (vertex 0) C := by
    obtain ⟨g, j, j', hn⟩ := T.exists_isNormal
    exact SingularHSStructure.IsApexLink.of_isIso_refl (T.toSideTriangle.isIso_map g) (hC _ _ _ hn)
  -- the link is that of two massive particles with the same rapidity
  have hbC : ∀ Δ : C.DevData, IsBoost (Δ.hol : Causal.Flat.lorentz 2) (2 * T.rap) := fun Δ => by
    set U := GottHole.gottTriangle T.rap T.rap_pos with hU
    have hr : U.rap = T.rap := (GottHole.gottTriangle_angles T.rap_pos).2.2
    obtain ⟨g, j, j', hn⟩ := U.exists_isNormal
    rw [hr] at hn
    have := (instance_gott U).2.2.2.2.2 L inferInstance C (SingularHSStructure.IsApexLink.of_isIso_refl (U.toSideTriangle.isIso_map g) (hC _ _ _ hn)) Δ
    rwa [hr] at this
  have hhole : IsHoleLink T.double T.D (vertex 0) C := ⟨hCT, Or.inl ⟨hv, Or.inl hty⟩⟩
  have hbf : ∀ f, HasSideHolonomy T.double T.D T.photons false f → GTilde.IsHyperbolic f ∧ IsBoost (lor f) (2 * T.rap) := fun f hf => by
    obtain ⟨h5, h6⟩ := hole_btz h hf hv hCT (Or.inl hty)
    obtain ⟨Δ⟩ := C.nonempty_devData
    exact ⟨h6, (hbC Δ).conj ((h5 Δ).1.imp fun _ => Or.inl)⟩
  obtain ⟨f, hf⟩ := exists_hasSideHolonomy h
  refine ⟨h, T.momentum_boost, ⟨L, inferInstance, C, hty, hhole⟩, fun L' _ C' hC' Δ => ?_, ⟨f, hf⟩, hbf, T.circ, T.circ_pair, fun s => ?_, ?_, ?_⟩
  · obtain ⟨E, D, hP, -, hf'⟩ := id hf
    exact (hbf f hf).2.conj (hol_conj_of_pair h hP hf' (hhole.isOpen h) hC' Δ)
  · rw [GTilde.delta_apply]; rfl
  · rw [lor, GTilde.toPSL_delta, map_one]
  · rintro ⟨g, hg⟩
    have h7 : HS.boost (d := 2) 1 (2 * T.rap) = 1 := by
      have : HS.boost (d := 2) 1 (2 * T.rap) = g⁻¹ * (g * HS.boost (d := 2) 1 (2 * T.rap) * g⁻¹) * g := by group
      rw [this, ← hg]; group
    have h8 := (ModelGamma.isHyp_Bo_iff (a := 2 * T.rap)).2 (by have := T.rap_pos; positivity)
    rw [ModelGamma.IsHyp, show PosposNormalisation.Bo (2 * T.rap) = 1 from h7, map_one, PSL2.IsHyperbolic, PSL2.trSq_one] at h8
    exact lt_irrefl _ h8

/-- **The parabolic row**, both signs `b`: the suspension of an extreme BTZ-like circle `K`. All the hypotheses of `table` hold, and those of `hole_extreme`, for `f` or for `f⁻¹` according to the sense of `D` (`GX.AnnulusIso.hasSideHolonomy_of_pair`); `f` is parabolic, `T` ends at `p̄`, and `lor f` is conjugate to the holonomy of `K` or to its inverse. -/
theorem instance_extreme (b : Bool) : ∃ (L : Type) (_ : TopologicalSpace L) (K : GammaLinkCircle L) (Δ : K.DevData) (T H Z : Set (BiSusp L)) (E : ℝ → BiSusp L) (D : ℝ → ℝ) (f : GTilde),
    K.HasType (.extremeBTZ (!b)) ∧ BlackHole.Example Δ.suspStructure b T H Z f ∧ T ∩ sTwo Δ.suspStructure = ∅ ∧ (∀ z ∈ Z, z ∉ Δ.suspStructure.sing) ∧
      IsHypSidePair Δ.suspStructure Z H b E D ∧ (∀ s, D (s + 1) = f (D s)) ∧ ¬ Function.Surjective D ∧ DeSitterSide.Hyps Δ.suspStructure T Z b ∧
      IsHoleLink Δ.suspStructure T (@BiSusp.north L K.nonempty) K ∧ GTilde.IsParabolic f ∧ ExtremeHole Δ.suspStructure b T Z ∧ IsTable Δ.suspStructure b T H Z f ∧
      ∃ g : Causal.Flat.lorentz 2, lor f = g * (Δ.hol : Causal.Flat.lorentz 2) * g⁻¹ ∨ lor f = g * (Δ.hol : Causal.Flat.lorentz 2)⁻¹ * g⁻¹ := by
  obtain ⟨L, _, K, Δ, T, H, Z, f, hK, hex, hpar, -⟩ := BlackHole.instance_extreme b
  obtain ⟨hreg, T', hT', H', hH', Z', hadj', hone, -, hext, hfr, -⟩ := HyphypRegular.instance_extreme Δ hK
  obtain ⟨E, D, hP, hf, hno⟩ := hex.pair
  have hA := hex.surface.isSingularHSSurface
  haveI := hex.surface.compactSpace
  have hhd := PhotonSides.not_highDegree_of_isCausal hex.surface.isCausal
  have hS := sides_of_isAdjacentAlong hA hhd hex.mem_ds hex.mem_hyp hex.adjacent
  have hZn := mem_nonisolatedComponents_of_sides hA hhd hex.adjacent.component hS
  obtain rfl : Z = Z' := by rw [hone] at hZn; exact hZn
  obtain ⟨ζ⟩ := id hex.adjacent.circle
  obtain rfl : T' = T := hS.ds_unique T' hT' ⟨_, (ζ.symm 1).2, (hadj'.subset (ζ.symm 1).2).1⟩
  have hs : T' ∩ sTwo Δ.suspStructure = ∅ := eq_empty_of_forall_notMem fun x hx =>
    HyphypTachyon.notMem_sTwo_of_btz (hreg.hyps.btz x (sTwo_subset_sing hx.2) (LeafExtended.sTwo_subset_dsPart hx.2)) hx.2
  have hns := hreg.hyps.regular Z hZn
  have hh : IsHoleLink Δ.suspStructure T' (@BiSusp.north L K.nonempty) K := ⟨Δ.isApexLink_north, Or.inr ⟨hfr ▸ mem_insert _ _, _, hK⟩⟩
  have ht := table hex.surface hex.positive hT' hs hex.mem_hyp hex.adjacent hns hP hf hno
  exact ⟨L, inferInstance, K, Δ, T', H, Z, E, D, f, hK, hex, hs, hns, hP, hf, hno, hyps_of_adjacent hex.surface hT' hs hex.mem_hyp hex.adjacent, hh, hpar, ht.parabolic_iff.1 hpar, ht,
    ht.hol _ L inferInstance K hh Δ⟩

end Instances

end GX.HoleHolonomy
