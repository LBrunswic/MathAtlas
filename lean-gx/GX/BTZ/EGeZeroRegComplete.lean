import GX.BTZ.EGeZeroRegMax

/-!
# btz § 5.4, l.1566: `reg_{>0}(M)` is globally hyperbolic, Cauchy-maximal and Cauchy-complete, for every `𝔼_{≥0}`-manifold `M` that is

Target `T-btz-egezero-reg-complete` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md`, N77). `papers/btz/legacy/labeled/BTZ_1.tex`. **0 `sorry`**, standard
axioms, no added hypothesis, no hypothesis stands for a theorem.

* **`btzprop:reg_complete`** — l.1566–1569: `btzprop_reg_complete`, massive particles and BTZ lines, `M` connected or not; « globally hyperbolic » as in DEC-358.

> Let $M$ be a globally hyperbolic Cauchy-complete Cauchy-maximal $\mass{\geq0}$-manifold. Then, the complement of the BTZ-lines $\reg_{>0}(M)$ is globally
> hyperbolic Cauchy-maximal and Cauchy-complete. (l.1567–1568)

## Main declarations

* `btzprop_reg_complete`: the proposition. Its last clause: for each smooth space-like complete Cauchy surface `Σ` of `M` there is one, `Σ*`, of `reg_{>0}(M)`,
  with the same massive points, equal to `Σ` near each of them (DEC-365 (c)).
* `isCauchyMaximal_reg`: the maximality alone; `M` globally hyperbolic and Cauchy-maximal is enough.
* `exists_isCauchyEmb`: l.1571–1575, « `M → M̄` is a Cauchy-extension », and `M̄` is the union of `M` and `N`; every Cauchy surface of `M` is one of `M̄`.
* `isCauchyMaximal_of_nonneg`: the class of the extensions, `𝔼_{≥0}` or `𝔼_{>0}`, has no effect.
* `exists_instance`, `exists_instance_connected`.

**The proof.** « Globally hyperbolic » is `btzrem_reg_GH`; `Σ*` is `GX.EGeZeroSpearFamily.exists_star`, `Σ` changed in a locally finite family of disjoint spears,
where l.1571 takes over an argument written for finitely many of them. For the maximality let `j : reg_{>0}(M) → N` be a Cauchy embedding. `N` has no BTZ point, which l.1571 does not say: a
singular line of `N` meets the Cauchy surface that comes from `reg_{>0}(M)`. By `GX.EGeZeroRegMax.exists_pushout` the push-out `M̄` of `M` and `N` along
`reg_{>0}(M)` is globally hyperbolic (l.1571). L.1574–1575 then says that a Cauchy surface `Σ` of `M` is one of `M̄`, through `Σ*`; it does not say why `Σ` is
acausal in `M̄`. Here `M` is causally convex in `M̄`: let `p ≤ r ≤ q` with `p, q` in `M` and `r` not. Then `r`, so `q`, is not a BTZ point, the past of
a BTZ point being made of such points. If `p` is one, an earlier point `p'` of its line is in `I⁻(r)`, and `M ∩ I⁻(r)`, open, not empty, has a point `s` that
is not a BTZ point; else `s = p`. So `s ≤ r ≤ q` with `s, q` in `reg_{>0}(M)`, which is causally convex in `N`, and `N` in `M̄`: `r` is in `reg_{>0}(M)`, a
contradiction. So `Σ` is acausal in `M̄`, a Cauchy surface of `M`, and a Cauchy surface of `N` lies in `M`: it is one of `M̄ = M ∪ N`
(`Causal.CBG.isCauchySurfaceOn_sup_of_slice`), with no `Σ*`. `M` being Cauchy-maximal, `M̄ = M`, so `N = reg_{>0}(M)`.

## Hypothesis checklist

| paper | here |
|---|---|
| `𝔼_{≥0}`-manifold (l.261–273) | ✓ `IsSpacetime C`; not asked connected; ⚠ reading: « embeds » is « as an open subset » (DEC-350) |
| globally hyperbolic (l.224) | ⚠ reading: causal, with compact diamonds (DEC-358), for `M`, `reg_{>0}(M)` and the extensions |
| Cauchy-complete (l.227) | ✓ `GX.SmoothCauchy.IsSmoothCauchyComplete`, smooth at the singular points too, in the hypothesis and in the conclusion (DEC-365) |
| Cauchy-maximal (l.233–234) | ✓ `GX.E0Class.IsCauchyMaximal`, in the hypothesis and in the conclusion, among all `𝔼_{≥0}`-manifolds |
| `reg_{>0}(M)` (l.273, l.596) | ✓ an open set `O` equal to `regType M {β \| 0 < β}`, with the structure and the causality of `M` |

## SCOPE (disclosed)

* « Space-like » at a massive point of `Σ`: nothing is asked (DEC-365 (c)); the last clause carries any condition there from `Σ` to `Σ*`.
* The carriers of `M` and of the extensions are in `Type`, as in `IsCauchyMaximal`.
* `exists_instance` has a massive point and a BTZ point on `Σ`, and is not connected; `exists_instance_connected` is connected, with a BTZ point, not claimed to have
  a massive one. No instance here has infinitely many BTZ lines: see
  `GX.EGeZeroConservation.exists_instance_infinite`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the `Causal` pin `337f2ca4`.
-/

namespace GX

open Set Filter Topology Function TopologicalSpace
open scoped Real ContDiff

/-- `Isom₀(𝕄)`. -/
local notation "𝐆" => Causal.Flat.isom 2
/-- `𝕄`. -/
local notation "𝐗" => Causal.Minkowski 2

namespace EGeZeroRegComplete

open EGeZeroBridge IsomFamily SingSubmanifold EGeZeroCausality EGeZeroSpears EGeZeroExtensions EGeZeroRegMax

/-! ## 1. `M → M̄` is a Cauchy-extension -/

/-- **`M → M̄` is a Cauchy-extension** (l.1571–1575): `M` globally hyperbolic and Cauchy-maximal, `j : reg_{>0}(M) → N` a Cauchy embedding. There are a globally
hyperbolic `M̄`, a Cauchy embedding `a : M → M̄` and a BTZ-embedding `b : N → M̄` which agree on `reg_{>0}(M)` and nowhere else, and `M̄` is the union of
the two images. The image of every Cauchy surface of `M` is a Cauchy surface of `M̄`. -/
theorem exists_isCauchyEmb {M N : EGeZeroMfd.{0}} {C : Causal.Causality M} (hC : IsSpacetime C) (hG : C.GloballyHyperbolic)
    (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) {n : Causal.Causality N} (hn : IsSpacetime n) {j : M.opens (regPos M) → N}
    (hj : E0Class.IsCauchyEmb (M := M.opens (regPos M)) (openCausality C (regPos M)) n j) :
    ∃ (P : EGeZeroMfd.{0}) (D : Causal.Causality P) (a : M → P) (b : N → P), IsSpacetime D ∧ E0Class.IsCauchyEmb C D a ∧
      (∀ T : Set M, C.IsCauchySurface T → D.IsCauchySurface (a '' T)) ∧ EGeZeroExtensions.IsBTZEmbedding b ∧
      (∀ x : M.opens (regPos M), a (x : M) = b (j x)) ∧ range a ∪ range b = univ ∧
      ∀ x y, a x = b y → ∃ z : M.opens (regPos M), (z : M) = x ∧ j z = y := by
  have hO : ((regPos M : Opens M) : Set M) = regType M {β | 0 < β} := (regType_pos_eq hC.isEManifold).symm
  have hOs := (btzrem_reg_GH hC hG hO).2.1
  have hN : BTZType.IsEManifold N ({α | 0 ≤ α} \ {0}) := hj.isEManifold hn (isEManifold_reg hC hC.isEManifold hO)
  haveI : LocallyConnectedSpace N := N.isEManifold.locallyConnectedSpace
  have hN0 := singType_zero_eq_empty hN
  obtain ⟨P, D, a, b, hD, hGD, -, ha, haa, hb, hab, hcov, hglue⟩ :=
    exists_pushout hC.isEManifold hN hC hG hmax hn hj.2 hj.4.isEmbedding hj.3
  haveI := hD.t2; haveI := hD.secondCountable
  have hP := singularFlatAxioms hD
  have hbc : singType P 0 ⊆ (range b)ᶜ := by
    rintro p hp ⟨y, rfl⟩
    have := (mem_singType_iff_of_isOpenEmbedding hb.isAEMorphism hb.isOpenEmbedding).1 hp
    rw [hN0] at this; exact this.elim
  have hsA : singType P 0 ⊆ range a := fun p hp => ((hcov.symm ▸ mem_univ p : p ∈ range a ∪ range b)).resolve_right (hbc hp)
  have S : ∀ y y', D.le ⊤ (b y) (b y') ↔ n.le ⊤ y y' := by
    have hB : ∀ y y', D.le ⟨range b, hb.isOpenEmbedding.isOpen_range⟩ (b y) (b y') ↔ n.le ⊤ y y' :=
      fun y y' => (EGeZeroGluing.rel_range_iff hn hD hb.isAEMorphism hb.injective rfl y y').1
    have hconv := E0AbsMax.btzExt_causallyConvexIn_of_globallyHyperbolicOn hP hb.compl_range_subset
      (E0AbsMax.globallyHyperbolicOn_of_le_iff hj.2 hb.continuous rfl hB)
    exact fun y y' => ⟨fun h => (hB y y').1 (Causal.Causality.le_of_causallyConvexIn hP.causallyArcConnected hconv subset_rfl ⟨y, rfl⟩ ⟨y', rfl⟩ h),
      fun h => D.le_mono le_top ((hB y y').2 h)⟩
  have hreg : ∀ z ∈ range a, z ∉ singType P 0 → ∃ w, b (j w) = z := by
    rintro z ⟨x, rfl⟩ hz
    obtain ⟨y, hy⟩ : a x ∈ range b := by_contra fun h => hz (hb.compl_range_subset h)
    obtain ⟨w, rfl, -⟩ := hglue x y hy.symm
    exact ⟨w, (hab w).symm⟩
  have hconvN := EGeZeroTube.causallyConvexIn_range hOs hn hj
  -- `a(M)` is causally convex
  have hconv : D.CausallyConvexIn (range a) ⊤ := by
    refine ⟨fun _ _ => trivial, fun p hp q hq r hr => ?_⟩
    obtain ⟨hpr, hrq⟩ := Causal.Causality.mem_diamond.1 hr
    by_contra hrA
    have hr0 : r ∉ singType P 0 := fun h => hrA (hsA h)
    have hq0 : q ∉ singType P 0 := fun h => hr0 (hP.mem_sing_zero_of_le h hrq)
    obtain ⟨s, hsA', hs0, hsr⟩ : ∃ s, s ∈ range a ∧ s ∉ singType P 0 ∧ D.le ⊤ s r := by
      by_cases hp0 : p ∈ singType P 0
      · obtain ⟨γ, hγ0, hγemb, hγi, hγr⟩ := hP.line p hp0
        have hp'p : D.le ⊤ (γ (-1)) p := by
          rw [← hγ0]; exact hγi.1.le_of_le (mem_univ _) (mem_univ _) (by norm_num)
        have hne : γ (-1) ≠ p := by
          rw [← hγ0]; exact fun h => absurd ((hγemb hGD.1).injective h) (by norm_num)
        have hp'0 : γ (-1) ∈ singType P 0 := by
          have : γ (-1) ∈ range γ := mem_range_self _
          rw [hγr] at this
          exact connectedComponentIn_subset _ _ this
        have hlt := hP.lt_of_lt_of_le_of_not_mem hp'0 hp0 hp'p hne hr0 hpr
        have hO' : IsOpen (range a ∩ D.Iminus ⊤ {r}) := ha.isOpen_range.inter D.isOpen_Iminus
        obtain ⟨s, ⟨hsA', hsI⟩, hs0⟩ : ∃ s ∈ range a ∩ D.Iminus ⊤ {r}, s ∉ singType P 0 := by
          by_contra hcon
          push Not at hcon
          have hsub := interior_maximal hcon hO'
          rw [hP.interior_sing 0 le_rfl] at hsub
          exact hsub ⟨hsA hp'0, Causal.Precausality.mem_Iminus_singleton.2 hlt⟩
        exact ⟨s, hsA', hs0, D.le_of_lt (Causal.Precausality.mem_Iminus_singleton.1 hsI)⟩
      · exact ⟨p, hp, hp0, hpr⟩
    obtain ⟨w₁, rfl⟩ := hreg s hsA' hs0
    obtain ⟨w₂, rfl⟩ := hreg q hq hq0
    obtain ⟨y, rfl⟩ : r ∈ range b := by_contra fun h => hr0 (hb.compl_range_subset h)
    obtain ⟨w, hw⟩ := hconvN.2 _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ (Causal.Causality.mem_diamond.2 ⟨(S _ _).1 hsr, (S _ _).1 hrq⟩)
    exact hrA ⟨w, by rw [hab w]; exact congrArg b hw⟩
  -- the image of any Cauchy surface `T` of `M`
  obtain ⟨T₀, -, hT₀⟩ := hj.5
  have himg : ∀ {X : Type} [TopologicalSpace X] [SingularGXStructure 𝐆 𝐗 X] {CX : Causal.Causality X} (_ : IsSpacetime CX) {ι : X → P}
      (_ : IsAEMorphism 𝐆 𝐗 ι) (ho : IsOpenEmbedding ι) {R : Set X} (_ : CX.IsCauchySurface R), D.IsCauchySurfaceOn ⟨range ι, ho.isOpen_range⟩ (ι '' R) :=
    fun hX ι hι ho R hR => (Causal.IsEMorphismOn.isCauchySurfaceOn_image_iff (EGeZeroAbsMax.isEMorphism hX hD hι ho.injective) ho.injective.injOn (V := ⊤) le_rfl
      (by rw [Opens.coe_top, image_univ]; rfl) (subset_univ R)).1 hR
  have key : ∀ T : Set M, C.IsCauchySurface T → D.IsCauchySurface (a '' T) := fun T hT => by
    have hac : D.IsAcausal (a '' T) := by
      rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ hle
      have h1 := Causal.Causality.le_of_causallyConvexIn (N := ⟨range a, ha.isOpen_range⟩) hP.causallyArcConnected hconv subset_rfl ⟨s₁, rfl⟩ ⟨s₂, rfl⟩ hle
      rw [(EGeZeroGluing.rel_range_iff hC hD haa ha.injective rfl _ _).1] at h1
      rw [EGeZeroTube.isAcausal hC hG hT s₁ hs₁ s₂ hs₂ h1]
    have h := Causal.CBG.isCauchySurfaceOn_sup_of_slice hGD.1 hac (himg hC haa ha hT) (himg hn hb.isAEMorphism hb.isOpenEmbedding hT₀) (by
      rintro _ ⟨_, ⟨w, -, rfl⟩, rfl⟩
      exact ⟨w, hab w⟩)
    rw [show (⟨range a, ha.isOpen_range⟩ ⊔ ⟨range b, hb.isOpenEmbedding.isOpen_range⟩ : Opens P) = ⊤ from SetLike.coe_injective hcov] at h
    exact h
  obtain ⟨T, hT⟩ := exists_isCauchySurface hC hG
  exact ⟨P, D, a, b, hD, ⟨hG, hGD, haa, ha, T, hT, key T hT⟩, key, hb, hab, hcov, hglue⟩

/-! ## 2. Cauchy-maximal -/

/-- **The class of the extensions has no effect**: Cauchy-maximal among the `𝔼_{≥0}`-manifolds implies Cauchy-maximal among the `𝔼_A`-manifolds, for every `A`. The
converse, for `M` an `𝔼_A`-manifold and `A` a set of angles `≥ 0`, is `GX.E0Class.isCauchyMaximal_iff_of_subset`. -/
theorem isCauchyMaximal_of_nonneg {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}
    (h : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) (A : Set ℝ) : E0Class.IsCauchyMaximal C A :=
  fun N _ _ D φ hD _ hφ => h N D φ hD hD.isEManifold hφ

variable {M : Type} [TopologicalSpace M] [SingularGXStructure 𝐆 𝐗 M] {C : Causal.Causality M}

/-- **`reg_{>0}(M)` is Cauchy-maximal** (l.1571–1575), `M` globally hyperbolic and Cauchy-maximal; no completeness, no smooth surface. -/
theorem isCauchyMaximal_reg (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α})
    {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) : E0Class.IsCauchyMaximal (openCausality C O) {α | 0 ≤ α} := by
  intro N _ _ n j hn _ hj y
  obtain rfl : O = regPos (.ofSpacetime hC : EGeZeroMfd.{0}) := SetLike.coe_injective (hO.trans (regType_pos_eq hC.isEManifold))
  obtain ⟨P, D, a, b, hD, ha, -, -, -, -, hglue⟩ := exists_isCauchyEmb (M := .ofSpacetime hC) (N := .ofSpacetime hn) hC hG hmax hn hj
  obtain ⟨x, hx⟩ := hmax P D a hD hD.isEManifold ha (b y)
  obtain ⟨z, -, hz⟩ := hglue x y hx
  exact ⟨z, hz⟩

/-! ## 3. The proposition -/

/-- **l.1566–1569**: `M` a globally hyperbolic, Cauchy-complete, Cauchy-maximal `𝔼_{≥0}`-manifold, connected or not. Then `reg_{>0}(M)` is an `𝔼_{>0}`-manifold,
globally hyperbolic, Cauchy-maximal and Cauchy-complete. Last clause: for each smooth space-like complete Cauchy surface `Σ` of `M` there is one, `Σ*`, of
`reg_{>0}(M)`, with the same massive points, which is `Σ` near each of them (DEC-365 (c)). -/
theorem btzprop_reg_complete (hC : IsSpacetime C) (hG : C.GloballyHyperbolic) (hc : SmoothCauchy.IsSmoothCauchyComplete C)
    (hmax : E0Class.IsCauchyMaximal C {α | 0 ≤ α}) {O : Opens M} (hO : (O : Set M) = regType M {β | 0 < β}) :
    (IsSpacetime (openCausality C O) ∧ BTZType.IsEManifold O {α | 0 < α}) ∧
    (openCausality C O).GloballyHyperbolic ∧
    E0Class.IsCauchyMaximal (openCausality C O) {α | 0 ≤ α} ∧
    SmoothCauchy.IsSmoothCauchyComplete (openCausality C O) ∧
    ∀ S : Set M, CuspCauchy.IsSmoothCauchySurface C S → EGeZeroAddParam.IsSurface ∞ S → CuspCauchy.IsMetricallyComplete S →
      ∃ S' : Set O, CuspCauchy.IsSmoothCauchySurface (openCausality C O) S' ∧ EGeZeroAddParam.IsSurface ∞ S' ∧ CuspCauchy.IsMetricallyComplete S' ∧
        ∀ y : O, (y : M) ∈ Sing 𝐆 𝐗 M → (y ∈ S' ↔ (y : M) ∈ S) ∧ (y ∈ S' → ∀ᶠ z : O in 𝓝 y, z ∈ S' ↔ (z : M) ∈ S) := by
  obtain ⟨h1, h2, -, -⟩ := btzrem_reg_GH hC hG hO
  refine ⟨⟨h2, fun x hx => (isEManifold_reg hC hC.isEManifold hO x hx).imp fun α h => ⟨lt_of_le_of_ne h.1.1 (Ne.symm h.1.2), h.2⟩⟩, h1,
    isCauchyMaximal_reg hC hG hmax hO, EGeZeroSpearFamily.isSmoothCauchyComplete_reg hC hG hmax hc hO, fun S hS hS' hSc => ?_⟩
  obtain ⟨S', h3, h4, h5, h6⟩ := EGeZeroSpearFamily.exists_star hC hG hmax hS (Or.inl hSc) hO
  exact ⟨S', h3, h6 hS', h4, h5⟩

/-! ## 4. Instances -/

/-- **An instance of all the hypotheses of `btzprop_reg_complete`**, for every angle `α ≠ 2π`: a massive point of angle `α` and a BTZ point, both on a smooth
space-like complete Cauchy surface `Σ`. So `reg_{>0}(M)` is not `M`, and it has a massive point. `M` is the maximal Cauchy extension of `𝔼_α ⊔ 𝔼₀`, not
connected. -/
theorem exists_instance {α : ℝ} (h0 : 0 < α) (h2 : α ≠ 2 * π) : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M)
    (C : Causal.Causality M) (O : Opens M) (S : Set M), IsSpacetime C ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyComplete C ∧
      E0Class.IsCauchyMaximal C {α | 0 ≤ α} ∧ (O : Set M) = regType M {β | 0 < β} ∧
      (CuspCauchy.IsSmoothCauchySurface C S ∧ EGeZeroAddParam.IsSurface ∞ S ∧ CuspCauchy.IsMetricallyComplete S) ∧
      (∃ y : O, (y : M) ∈ S ∩ singType M α) ∧ ∃ x ∈ S ∩ singType M 0, x ∉ O := by
  obtain ⟨M, _, _, C, S, hC, hG, hmax, h3, h4, h5, ⟨y, hyS, hy⟩, x, hxS, hx⟩ := EGeZeroSpearFamily.exists_instance_massive h0 h2
  have hO : ((regPos (.ofSpacetime hC : EGeZeroMfd.{0}) : Opens M) : Set M) = regType M {β | 0 < β} := (regType_pos_eq hC.isEManifold).symm
  haveI := hC.isEManifold.locallyConnectedSpace
  exact ⟨M, _, _, C, regPos (.ofSpacetime hC : EGeZeroMfd.{0}), S, hC, hG, ⟨S, h3, h4, h5⟩, hmax, hO, ⟨h3, h4, h5⟩,
    ⟨⟨y, fun h => h0.ne' (hy.2.unique hy.1 h.2)⟩, hyS, hy⟩, x, ⟨hxS, hx⟩, fun h => h hx⟩

/-- **The same in a connected `M`**, with a BTZ point on `Σ`: the maximal Cauchy extension of `𝔼₀`. -/
theorem exists_instance_connected : ∃ (M : Type) (_ : TopologicalSpace M) (_ : SingularGXStructure 𝐆 𝐗 M) (C : Causal.Causality M) (O : Opens M) (S : Set M),
    ConnectedSpace M ∧ IsSpacetime C ∧ C.GloballyHyperbolic ∧ SmoothCauchy.IsSmoothCauchyComplete C ∧ E0Class.IsCauchyMaximal C {α | 0 ≤ α} ∧
      (O : Set M) = regType M {β | 0 < β} ∧
      (CuspCauchy.IsSmoothCauchySurface C S ∧ EGeZeroAddParam.IsSurface ∞ S ∧ CuspCauchy.IsMetricallyComplete S) ∧ ∃ x ∈ S ∩ singType M 0, x ∉ O := by
  obtain ⟨M, _, _, C, S, hC, h1, hG, hmax, h3, h4, h5, x, hxS, hx⟩ := EGeZeroSpearFamily.exists_instance
  have hO : ((regPos (.ofSpacetime hC : EGeZeroMfd.{0}) : Opens M) : Set M) = regType M {β | 0 < β} := (regType_pos_eq hC.isEManifold).symm
  exact ⟨M, _, _, C, regPos (.ofSpacetime hC : EGeZeroMfd.{0}), S, h1, hC, hG, ⟨S, h3, h4, h5⟩, hmax, hO, ⟨h3, h4, h5⟩, x, ⟨hxS, hx⟩, fun h => h hx⟩

end EGeZeroRegComplete
end GX
