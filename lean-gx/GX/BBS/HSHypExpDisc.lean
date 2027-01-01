import GX.BBS.HSAnnulusFullTurn

/-!
# A hyperbolic region without cone point, whose circle of photons develops onto `ℝP̃¹`, is a disc

Research target `T-bbs-hyp-exp-disc` (`roadmap/roadmap.toml`; `papers/bbs/NOTES-3+1.md` N65 § 2, step 2), one step of a proof on paper of
`bbsprop:hypdegree0` (`papers/bbs/legacy/labeled/colI_v1.tex` l.1938–1944) which is not the printed one. **No label is marked** (SCOPE (a)).
0 `sorry`, standard axioms only.

> Let $C$ be a circle of photons in $\Sigma$, and $H$ the hyperbolic region adjacent to $C$.
> Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
> contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk.
> Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. (l.1940–1943)
>
> the conformal boundary of $\HH^2$ is naturally $\R\PP^1$ and that hyperbolic isometries are restrictions of real projective transformations,
> $C$ inherits, as conformal boundary of $A_{H}$, a $\R\PP^1$-structure (l.1904–1905)

## Main declarations

`A` is the HS-structure on `M`, `𝒮 = A.sing`; `b` a sign, `false` past, `true` future; `ℍ²_b = HS.piece 2 (hypPiece b)`;
`bdPt b x = rp1ToBd b (RP1.proj x)` is the point of `∂ℍ²_b` over `x ∈ ℝP̃¹ = ℝ`.

* **The notions of N65 § 2**: `IsHSMap A S j` (« HS-map from `S` »); `IsSideMap A H b E D a N k` (the local datum `(N, k)` at `a`);
  `IsHypSidePair A Z H b E D` (« hyperbolic-side pair `(E, D)` for `Z`, `H`, `b` »).
* **The theorem** `exp_disc`: `(E, D)` a hyperbolic-side pair for `Z`, `H`, `b` with `D` onto, `j` an HS-map on all of `ℍ²_b` equal on `N ∩ ℍ²_b` to `k` for
  one `a` and one `(N, k)`. Then `j` is injective on `ℍ²_b`, `j(ℍ²_b) = H`, `H ∩ 𝒮 = ∅`, `H` is an open disc (`GX.IsOpenDisk`), `frontier H = Z` and
  `H̄ = H` (`GX.HyphypNonPositive.hypCompletion`).
* **Developing pairs** `isHypSidePair_of_isDev`: `Z` a component of the photons, homeomorphic to `Circle`, without singular point, contained in `closure H`: every
  developing pair (`GX.AnnulusFullTurn.IsDev A Z E D`) is a hyperbolic-side pair for `Z`, `H`, `b`.
* **The steps.** `IsHypSidePair.isOpenMap`: `D` is open. `IsHSMap.eqOn`: two HS-maps on a connected open set that agree near one point agree. `IsHypSidePair.germ_eq`: two
  side maps at the same `a` agree on `ℍ²_b` near the point of `∂ℍ²_b`, also when `E a` is singular. `IsHypSidePair.germ_all`: `j` agrees near `bdPt b (D s)` with every side map at
  `s`, for **every** `s ∈ ℝ` (a set open and closed in `ℝ`). `IsHypSidePair.eq_of_bdPt_eq`, the closing step: `E s = E t` as soon as `D s − D t ∈ ℤ`, because both are the
  limit of `j` at one point (`D` onto is not used there). `exists_extension`: with `D` onto, `j` extends to `J`, continuous on `closure ℍ²_b`, `J (bdPt b (D s)) = E s`,
  injective near every point of the closed disc. `exists_fixed`: every element of `SO₀(1,2)` has a fixed point in `closure ℍ²_b`.
* **« `D` onto » is used**, `onto_needed_torus`: on the regular HS-torus `GX.hsTorusQuotient`, every `ζ > 0`, both `b`, all the other hypotheses hold, `j` is not injective, `H` is not a disc and
  `frontier H ≠ Z`.
* **Instances.** `instance_hs2`: `HS²`, `H = ℍ²_b`, `Z = ∂ℍ²_b`, both `b`, for `exp_disc`; `instance_hs2_dev`: the same for `isHypSidePair_of_isDev`, with `D` onto for every
  developing pair.

## Hypothesis checklist

| roadmap (T-bbs-hyp-exp-disc) / BBS | here |
|---|---|
| « `A : SingularHSStructure M`, `IsSingularHSSurface M A`, `H ∈ A.hypRegions b` » | ✓ carried |
| « HS-map »: continuous on `S`, `j σ ∉ A.sing`, `e ∘ j = G •` near `σ` in `S` for every chart | ✓ `IsHSMap`, at every point `σ` of `S`; « near `σ` in `S` » is `𝓝[S] σ` |
| « hyperbolic-side pair » | ✓ `IsHypSidePair`, `IsSideMap`, clause by clause; `k` is continuous and injective on `N ∩ closure ℍ²_b`, an HS-map on `N ∩ ℍ²_b` only |
| « with `D` onto » | ✓ carried; not droppable (`onto_needed_torus`) |
| « `j` an HS-map on `ℍ²_b` » | ✓ carried |
| « with values in `H ∖ A.sing` » | ⚠ weakened: not a hypothesis. Off `𝒮` by `IsHSMap`; in `H` by `mapsTo_of_side` |
| « equal on `N ∩ ℍ²_b` to `k` for one `a` and one `(N, k)` » | ✓ carried |
| second part: « `Z` is a component of `A.photonPart` homeomorphic to `Circle`, without singular point, `Z ⊆ closure H` » | ✓ carried, `Z = connectedComponentIn A.photonPart z₀` with `z₀` a photon |
| compact, connected, positive, causal (l.1862), completeness (l.1934), cone angles `< 2π` | not hypotheses |

## SCOPE (disclosed)

* **(a) What is missing from `bbsprop:hypdegree0`.** The existence of `j` is a hypothesis. For `closure H` compact and a regular photon on `Z`, `GX.HypFirstCone.first_cone` gives such a `j`, to be adjusted as in (h), or else a first cone point; the cone points have then to be re-charted, which has also to keep
  « `D` onto » (`GX.ConeRecut.exists_isConeRecut`, `GX.ConeRecutCircle.IsCircleRecut.exists_surjective`); so nothing is said here of an `H` with a cone point, nor is the proposition stated; the assembly is `GX.HypDegreeZero.isOpenDisk_of_surjective`. « Hyperbolic » (l.1943) is not touched here: it is in `GX.BBS.HSHypDegreeHyperbolic`.
* **(b) Light-like points on `Z`.** `exp_disc` allows singular points on `Z`: `IsHypSidePair` does not ask that `E a` be regular. No instance with a singular point on `Z` is given here; that
  such a pair exists for a circle through a light-like point is `GX.HypDegreeLightlike.exists_isHypSidePair`, on a singular HS-surface no photon of which has degree `≥ 4`. That it is the structure « from the hyperbolic side » of l.1898–1905 is the reading of record (DEC-321), not a theorem. `isHypSidePair_of_isDev` is for `Z` without singular point.
* **(c) The pair.** `IsHypSidePair` does not ask that `Z` be a component of the photons, nor a circle; neither is stated as a consequence.
* **(d) The circle.** That a component of the photons without singular point is homeomorphic to `Circle` is a hypothesis of `isHypSidePair_of_isDev`, as in « a circle of photons »
  (`GX.BBS.HSAnnulusFullTurn`, SCOPE (b)).
* **(e) The route.** The roadmap's route runs `s` over `]a, a⁺[`, `D a⁺ = D a + 1`, and uses that `D` is monotone. Here `s` runs over `ℝ`, and `D` is only shown to be open (that it is strictly monotone is `GX.ConeRecutCircle.strictMono_or_strictAnti`). The fixed point is found by
  `Causal.Flat.lorentz.exists_null_eigen_or_fixed_timelike`, not by the classification in `PSL(2,ℝ)`.
* **(f)** Nothing printed is refuted, and OQ-175, OQ-176, OQ-179 and OQ-187, answered since (DEC-340, DEC-388), are not used.
* **(g) The other ends.** `frontier H = Z` and `H̄ = H` leave no second circle of photons and no cuspidal point in `closure H`; an extreme BTZ-like point is not in the closure of a hyperbolic region
  (`GX.BBS.HSPhotonSides`). This is not restated for each kind of point.
* **(h) The interface with the construction of `j`.** `exp_disc` asks that `j` be equal to the `k` of the pair on `N ∩ ℍ²_b`. A `j` equal to `e.symm` near `e (E a)`, `e` a chart at a regular `E a`, has first to be
  composed with an element of `SO₀(1,2)` and `N` to be made smaller: `IsSideMap.exists_smul_eqOn`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on the strict `GX.BBS.HSAnnulusFullTurn` (and through it `GX.BBS.PhotonCircles`,
`GX.BBS.HSPhotonSides`, `GX.BBS.HSRegionFrontier`, `GX.BBS.HSTorusAdjacent`); lean-causal only through them (DEC-33).
-/

noncomputable section

open Set Filter Topology GX

namespace GX.HypExpDisc

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. The model: the closed disc `closure ℍ²_b` of `HS²` -/

section Model

variable {b : Bool}

/-- **The point of `∂ℍ²_b` over `x ∈ ℝP̃¹ = ℝ`.** -/
def bdPt (b : Bool) (x : ℝ) : HS 2 := rp1ToBd b (RP1.proj x)

theorem continuous_bdPt (b : Bool) : Continuous (bdPt b) :=
  continuous_subtype_val.comp ((rp1ToBd b).continuous.comp RP1.continuous_proj)

theorem bdPt_mem (b : Bool) (x : ℝ) : bdPt b x ∈ HS.piece 2 (bdPiece b) := (rp1ToBd b _).2

theorem closure_hyp (b : Bool) :
    closure (HS.piece 2 (hypPiece b)) = HS.piece 2 (hypPiece b) ∪ HS.piece 2 (bdPiece b) := by
  cases b
  · exact HS.closure_hypMinus
  · exact HS.closure_hypPlus

theorem bdPt_mem_closure (b : Bool) (x : ℝ) : bdPt b x ∈ closure (HS.piece 2 (hypPiece b)) := by
  rw [closure_hyp]; exact Or.inr (bdPt_mem b x)

theorem bdPt_notMem (b : Bool) (x : ℝ) : bdPt b x ∉ HS.piece 2 (hypPiece b) := fun h => by
  have h1 := HS.region_eq_of_mem h
  rw [HS.region_eq_of_mem (bdPt_mem b x)] at h1
  cases b <;> exact absurd h1 (by decide)

theorem isOpen_hyp (b : Bool) : IsOpen (HS.piece 2 (hypPiece b)) := by
  cases b
  · exact HS.isOpen_hypMinus
  · exact HS.isOpen_hypPlus

theorem exists_bdPt {σ : HS 2} (h : σ ∈ HS.piece 2 (bdPiece b)) : ∃ x, bdPt b x = σ := by
  obtain ⟨x, hx⟩ := RP1.proj_surjective ((rp1ToBd b).symm ⟨σ, h⟩)
  exact ⟨x, by rw [bdPt, hx, Homeomorph.apply_symm_apply]⟩

/-- The points of `∂ℍ²_b` near `bdPt b x` are over points near `x`. -/
theorem eventually_exists_bdPt {x : ℝ} {U : Set ℝ} (hU : U ∈ 𝓝 x) :
    ∀ᶠ σ in 𝓝 (bdPt b x), σ ∈ HS.piece 2 (bdPiece b) → ∃ y ∈ U, bdPt b y = σ := by
  have h1 : (fun y => rp1ToBd b (RP1.proj y)) '' U ∈ 𝓝 (rp1ToBd b (RP1.proj x)) :=
    ((rp1ToBd b).isOpenMap.comp RP1.isOpenMap_proj).image_mem_nhds hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).1 h1
  filter_upwards [hV] with σ hσ hb
  obtain ⟨y, hy, h⟩ := hVU (show (⟨σ, hb⟩ : HS.piece 2 (bdPiece b)) ∈ _ from hσ)
  exact ⟨y, hy, congrArg Subtype.val h⟩

theorem isConnected_hyp (b : Bool) : IsConnected (HS.piece 2 (hypPiece b)) :=
  hsTorus_isConnected_hypPiece b

/-- The time-like cone over `ℍ²_b` is convex. -/
theorem convex_cone (b : Bool) : ∃ K : Set 𝕄, Convex ℝ K ∧ (∀ v ∈ K, ∀ c : ℝ, 0 < c → c • v ∈ K) ∧
    ∀ σ : HS 2, σ ∈ HS.piece 2 (hypPiece b) ↔ (σ : 𝕄) ∈ K := by
  have hc := Causal.Flat.convex_isFutureTimelike (d := 2)
  cases b
  · refine ⟨{v | Causal.Flat.IsFutureTimelike (-v)}, ?_, fun v hv c hc => ?_, fun σ => Iff.rfl⟩
    · exact hc.neg
    · show Causal.Flat.IsFutureTimelike (-(c • v))
      rw [← smul_neg]; exact (HS.isFutureTimelike_smul_iff hc).2 hv
  · exact ⟨_, hc, fun v hv c hc => (HS.isFutureTimelike_smul_iff hc).2 hv, fun σ => Iff.rfl⟩

/-- **Small neighbourhoods `W` of a point of `HS²` with `W ∩ ℍ²_b` connected.** -/
theorem exists_nhds_isPreconnected (b : Bool) {w : HS 2} {V : Set (HS 2)} (hV : V ∈ 𝓝 w) :
    ∃ W, IsOpen W ∧ w ∈ W ∧ W ⊆ V ∧ IsPreconnected (W ∩ HS.piece 2 (hypPiece b)) := by
  obtain ⟨K, hK, hKs, hKm⟩ := convex_cone b
  have hw0 : (w : 𝕄) ≠ 0 := raySphere_ne_zero w
  have h1 : rayNormalize w ⁻¹' V ∈ 𝓝 (w : 𝕄) :=
    (continuousAt_rayNormalize w hw0).preimage_mem_nhds (by rwa [rayNormalize_raySphere])
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 (isOpen_ne.mem_nhds hw0))
  have hrn : ∀ {σ : HS 2} {c : ℝ}, 0 < c → rayNormalize w (c • (σ : 𝕄)) = σ := fun {σ c} hc => by
    rw [rayNormalize_smul_of_pos w (raySphere_ne_zero σ) hc, rayNormalize_raySphere]
  have hback : ∀ v : 𝕄, v ≠ 0 → ‖v‖ • (rayNormalize w v : 𝕄) = v := fun v hv => by
    rw [coe_rayNormalize w hv, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]
  refine ⟨⋃ c : {c : ℝ // 0 < c}, {σ : HS 2 | (c : ℝ) • (σ : 𝕄) ∈ Metric.ball (w : 𝕄) r},
    isOpen_iUnion fun c => (Metric.isOpen_ball (x := (w : 𝕄)) (ε := r)).preimage
      (continuous_subtype_val.const_smul (c : ℝ) : Continuous fun σ : HS 2 => (c : ℝ) • (σ : 𝕄)),
    mem_iUnion.2 ⟨⟨1, one_pos⟩, by simpa using hr⟩, fun σ hσ => ?_, ?_⟩
  · obtain ⟨⟨c, hc⟩, h⟩ := mem_iUnion.1 hσ
    have := (hball h).1
    rwa [mem_preimage, hrn hc] at this
  · have h2 : IsPreconnected (rayNormalize w '' (Metric.ball (w : 𝕄) r ∩ K)) :=
      ((convex_ball _ _).inter hK).isPreconnected.image _ fun v hv =>
        (continuousAt_rayNormalize w (hball hv.1).2).continuousWithinAt
    convert h2 using 1
    ext σ
    constructor
    · rintro ⟨h, hσ⟩
      obtain ⟨⟨c, hc⟩, h⟩ := mem_iUnion.1 h
      exact ⟨c • (σ : 𝕄), ⟨h, hKs _ ((hKm σ).1 hσ) c hc⟩, hrn hc⟩
    · rintro ⟨v, ⟨hv, hvK⟩, rfl⟩
      have hv0 : v ≠ 0 := (hball hv).2
      refine ⟨mem_iUnion.2 ⟨⟨‖v‖, norm_pos_iff.2 hv0⟩, ?_⟩, (hKm _).2 ?_⟩
      · show ‖v‖ • (rayNormalize w v : 𝕄) ∈ Metric.ball (w : 𝕄) r
        rwa [hback v hv0]
      · rw [coe_rayNormalize w hv0]
        exact hKs v hvK _ (inv_pos.2 (norm_pos_iff.2 hv0))

/-- An element of `SO₀(1,2)` preserves the closed disc. -/
theorem smul_mem_closure_iff (g : Causal.Flat.lorentz 2) {σ : HS 2} :
    g • σ ∈ closure (HS.piece 2 (hypPiece b)) ↔ σ ∈ closure (HS.piece 2 (hypPiece b)) := by
  rw [closure_hyp, mem_union, mem_union, HS.smul_mem_piece_iff, HS.smul_mem_piece_iff]

/-- **Every element of `SO₀(1,2)` has a fixed point in the closed disc `closure ℍ²_b`.** -/
theorem exists_fixed (b : Bool) (g : Causal.Flat.lorentz 2) :
    ∃ w ∈ closure (HS.piece 2 (hypPiece b)), g • w = w := by
  have key : ∃ w : HS 2, (HS.region w = .hypPlus ∨ HS.region w = .hypMinus ∨ HS.region w = .bdPlus ∨
      HS.region w = .bdMinus) ∧ g • w = w := by
    have hv : ∃ v : 𝕄, v ≠ 0 ∧ Causal.Flat.minkQ v ≤ 0 ∧ ∃ c : ℝ, 0 < c ∧ (g : 𝕄 ≃ₗ[ℝ] 𝕄) v = c • v := by
      rcases Causal.Flat.lorentz.exists_null_eigen_or_fixed_timelike g.2 with
        ⟨u, hu0, hq, c, hc⟩ | ⟨v, hv, hgv⟩
      · exact ⟨u, hu0, hq.le, c, Causal.Flat.lorentz.eigen_pos_of_null g.2 hu0 hq hc, hc⟩
      · refine ⟨v, fun h => ?_, hv.le, 1, one_pos, by rw [one_smul, hgv]⟩
        rw [h] at hv; simp [Causal.Flat.minkQ] at hv
    obtain ⟨v, hv0, hq, c, hc, hgv⟩ := hv
    refine ⟨rayNormalize (HS.pole 2) v, ?_, ?_⟩
    · have h1 : ¬ 0 < Causal.Flat.minkQ ((rayNormalize (HS.pole 2) v : HS 2) : 𝕄) := by
        rw [coe_rayNormalize _ hv0, HS.minkQ_smul_pos_iff (inv_pos.2 (norm_pos_iff.2 hv0))]
        exact not_lt.2 hq
      unfold HS.region
      rw [if_neg h1]
      split_ifs <;> simp
    · rw [smul_rayNormalize g hv0, hgv, rayNormalize_smul_of_pos _ hv0 hc]
  -- up to the antipode the point is in the closed disc of sign `b`
  obtain ⟨w, hw, hgw⟩ := key
  have hneg : g • (-w) = -w := by rw [hs_smul_neg, hgw]
  have h2 : w ∈ closure (HS.piece 2 (hypPiece b)) ∨ -w ∈ closure (HS.piece 2 (hypPiece b)) := by
    have hm : ∀ {P}, HS.region w = P → w ∈ HS.piece 2 P := fun h => HS.mem_piece_iff_region.2 h
    have hp : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .hypMinus → -σ ∈ HS.piece 2 .hypPlus := fun {σ} h => by
      rw [← HS.neg_mem_hypMinus_iff, neg_neg]; exact h
    have hb : ∀ {σ : HS 2}, σ ∈ HS.piece 2 .bdMinus → -σ ∈ HS.piece 2 .bdPlus := fun {σ} h => by
      rw [← HS.neg_mem_bdMinus_iff, neg_neg]; exact h
    rw [closure_hyp]
    cases b <;> rcases hw with h | h | h | h
    · exact Or.inr (Or.inl (HS.neg_mem_hypMinus_iff.2 (hm h)))
    · exact Or.inl (Or.inl (hm h))
    · exact Or.inr (Or.inr (HS.neg_mem_bdMinus_iff.2 (hm h)))
    · exact Or.inl (Or.inr (hm h))
    · exact Or.inl (Or.inl (hm h))
    · exact Or.inr (Or.inl (hp (hm h)))
    · exact Or.inl (Or.inr (hm h))
    · exact Or.inr (Or.inr (hb (hm h)))
  rcases h2 with h2 | h2
  · exact ⟨w, h2, hgw⟩
  · exact ⟨-w, h2, hneg⟩

/-- Two elements of `SO₀(1,2)` that agree near one point are equal. -/
theorem lorentz_eq_of_eventually {G G' : Causal.Flat.lorentz 2} {σ : HS 2}
    (h : ∀ᶠ τ in 𝓝 σ, G • τ = G' • τ) : G = G' := by
  obtain ⟨U, hU, hUo, hσ⟩ := eventually_nhds_iff.1 h
  exact hs_eq_of_eqOn hUo ⟨σ, hσ⟩ fun τ hτ => hU τ hτ

/-- Two elements that agree on a developed arc are equal (`GX.AnnulusFullTurn.eq_of_eventually_smul` for both signs). -/
theorem lorentz_eq_of_arc {D : ℝ → ℝ} (hDo : IsOpenMap D) {a : ℝ} {G G' : Causal.Flat.lorentz 2}
    (h : ∀ᶠ a' in 𝓝 a, G • bdPt b (D a') = G' • bdPt b (D a')) : G = G' := by
  obtain ⟨U, hU, hUo, haU⟩ := eventually_nhds_iff.1 h
  have hW : IsOpen (RP1.proj '' (D '' U)) := RP1.isOpenMap_proj _ (hDo _ hUo)
  have := psl_eq_of_eqOn (g := pslEquivLorentz.symm G) (h := pslEquivLorentz.symm G') hW
    ⟨_, mem_image_of_mem _ (mem_image_of_mem _ haU)⟩ (by
      rintro _ ⟨_, ⟨a', ha', rfl⟩, rfl⟩
      have h1 := hU a' ha'
      rw [bdPt, smul_rp1ToBd, smul_rp1ToBd] at h1
      exact (rp1ToBd b).injective (Subtype.ext h1))
  exact pslEquivLorentz.symm.injective this

end Model

/-! ## 2. HS-maps from open sets of `HS²` -/

section HSMap

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {S : Set (HS 2)}
  {j j' : HS 2 → M} {e : OpenPartialHomeomorph M (HS 2)}

/-- **An HS-map** from a set `S ⊆ HS²` to `M` (`papers/bbs/NOTES-3+1.md` N65 § 2): continuous on `S`, and at every point
`σ` of `S`, `j σ ∉ 𝒮` and for every chart `e` of `A` with `j σ ∈ e.source` there is `G ∈ SO₀(1,2)` with `e ∘ j = G •`
near `σ` in `S`. -/
def IsHSMap (A : SingularHSStructure M) (S : Set (HS 2)) (j : HS 2 → M) : Prop :=
  ContinuousOn j S ∧ ∀ σ ∈ S, j σ ∉ A.sing ∧ ∀ e ∈ A.atlas, j σ ∈ e.source →
    ∃ G : Causal.Flat.lorentz 2, ∀ᶠ σ' in 𝓝[S] σ, e (j σ') = G • σ'

theorem IsHSMap.mono (h : IsHSMap A S j) {S' : Set (HS 2)} (hS : S' ⊆ S) : IsHSMap A S' j :=
  ⟨h.1.mono hS, fun σ hσ => ⟨(h.2 σ (hS hσ)).1, fun e he hσe => by
    obtain ⟨G, hG⟩ := (h.2 σ (hS hσ)).2 e he hσe
    exact ⟨G, hG.filter_mono (nhdsWithin_mono _ hS)⟩⟩⟩

theorem IsHSMap.reading (h : IsHSMap A S j) (hS : IsOpen S) {σ : HS 2} (hσ : σ ∈ S) (he : e ∈ A.atlas)
    (hσe : j σ ∈ e.source) : ∃ G : Causal.Flat.lorentz 2, ∀ᶠ σ' in 𝓝 σ, e (j σ') = G • σ' := by
  obtain ⟨G, hG⟩ := (h.2 σ hσ).2 e he hσe
  rw [hS.nhdsWithin_eq hσ] at hG
  exact ⟨G, hG⟩

theorem IsHSMap.continuousAt (h : IsHSMap A S j) (hS : IsOpen S) {σ : HS 2} (hσ : σ ∈ S) : ContinuousAt j σ :=
  h.1.continuousAt (hS.mem_nhds hσ)

/-- **On a connected open set read in one chart, one element serves.** -/
theorem IsHSMap.exists_eqOn (h : IsHSMap A S j) (hS : IsOpen S) (hSc : IsPreconnected S) (hne : S.Nonempty)
    (he : e ∈ A.atlas) (hSe : MapsTo j S e.source) : ∃ G : Causal.Flat.lorentz 2, ∀ σ ∈ S, e (j σ) = G • σ := by
  obtain ⟨σ₀, h₀⟩ := hne
  obtain ⟨G, hG⟩ := h.reading hS h₀ he (hSe h₀)
  set U : Set (HS 2) := {σ | ∀ᶠ σ' in 𝓝 σ, e (j σ') = G • σ'} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun σ hσ => eventually_eventually_nhds.2 hσ
  have hsub : S ⊆ U := hSc.subset_of_closure_inter_subset hUo ⟨σ₀, h₀, hG⟩ (by
    rintro σ ⟨hσU, hσS⟩
    obtain ⟨G', hG'⟩ := h.reading hS hσS he (hSe hσS)
    obtain ⟨τ, h1, h2⟩ := mem_closure_iff_nhds.1 hσU _ (eventually_eventually_nhds.2 hG')
    obtain rfl : G = G' := lorentz_eq_of_eventually (σ := τ) (by
      filter_upwards [show ∀ᶠ σ' in 𝓝 τ, e (j σ') = G • σ' from h2, mem_setOf.1 h1] with σ' h3 h4
      rw [← h3, h4])
    exact hG')
  exact ⟨G, fun σ hσ => (hsub hσ : ∀ᶠ σ' in 𝓝 σ, _).self_of_nhds⟩

/-- **Two HS-maps on a connected open set that agree near one point agree.** -/
theorem IsHSMap.eqOn [T2Space M] (h : IsHSMap A S j) (h' : IsHSMap A S j') (hS : IsOpen S)
    (hSc : IsPreconnected S) {σ₀ : HS 2} (h₀ : σ₀ ∈ S) (heq : j =ᶠ[𝓝 σ₀] j') : EqOn j j' S := by
  set U : Set (HS 2) := {σ | j =ᶠ[𝓝 σ] j'} with hU
  have hUo : IsOpen U := isOpen_iff_mem_nhds.2 fun σ hσ => eventually_eventually_nhds.2 hσ
  have hsub : S ⊆ U := hSc.subset_of_closure_inter_subset hUo ⟨σ₀, h₀, heq⟩ (by
    rintro σ ⟨hσU, hσS⟩
    have hc := h.continuousAt hS hσS
    have hc' := h'.continuousAt hS hσS
    have hval : j σ = j' σ := by
      by_contra hne
      obtain ⟨V, V', hV, hV', h1, h2, hd⟩ := t2_separation hne
      obtain ⟨τ, h3, h4⟩ := mem_closure_iff_nhds.1 hσU _
        (inter_mem (hc.preimage_mem_nhds (hV.mem_nhds h1)) (hc'.preimage_mem_nhds (hV'.mem_nhds h2)))
      have h5 : j τ = j' τ := (show j =ᶠ[𝓝 τ] j' from h4).eq_of_nhds
      exact Set.disjoint_left.1 hd h3.1 (by rw [h5]; exact h3.2)
    obtain ⟨e, he, hσe⟩ := A.exists_chart (h.2 σ hσS).1
    obtain ⟨G, hG⟩ := h.reading hS hσS he hσe
    obtain ⟨G', hG'⟩ := h'.reading hS hσS he (hval ▸ hσe)
    obtain ⟨τ, h1, h2⟩ := mem_closure_iff_nhds.1 hσU _
      (inter_mem (eventually_eventually_nhds.2 hG) (eventually_eventually_nhds.2 hG'))
    obtain rfl : G = G' := lorentz_eq_of_eventually (σ := τ) (by
      filter_upwards [mem_setOf.1 h1.1, mem_setOf.1 h1.2, (h2 : j =ᶠ[𝓝 τ] j')] with σ' h3 h4 h5
      rw [← h3, h5, h4])
    show j =ᶠ[𝓝 σ] j'
    filter_upwards [hG, hG', hc.preimage_mem_nhds (e.open_source.mem_nhds hσe),
      hc'.preimage_mem_nhds (e.open_source.mem_nhds (hval ▸ hσe))] with σ' h3 h4 h5 h6
    exact e.injOn h5 h6 (h3.trans h4.symm))
  exact fun σ hσ => (show j =ᶠ[𝓝 σ] j' from hsub hσ).eq_of_nhds

/-- An HS-map is open. -/
theorem IsHSMap.image_mem_nhds (h : IsHSMap A S j) (hS : IsOpen S) {σ : HS 2} (hσ : σ ∈ S) {O : Set (HS 2)}
    (hO : O ∈ 𝓝 σ) : j '' O ∈ 𝓝 (j σ) := by
  obtain ⟨e, he, hσe⟩ := A.exists_chart (h.2 σ hσ).1
  obtain ⟨G, hG⟩ := h.reading hS hσ he hσe
  have h1 : O ∩ {σ' | e (j σ') = G • σ' ∧ j σ' ∈ e.source} ∈ 𝓝 σ :=
    inter_mem hO (hG.and ((h.continuousAt hS hσ).preimage_mem_nhds (e.open_source.mem_nhds hσe)))
  have hc : ContinuousAt (fun x => G⁻¹ • e x) (j σ) :=
    ContinuousAt.comp (g := fun τ => G⁻¹ • τ) (continuous_const_smul _).continuousAt (e.continuousAt hσe)
  have h2 : G⁻¹ • e (j σ) = σ := by rw [hG.self_of_nhds, inv_smul_smul]
  filter_upwards [e.open_source.mem_nhds hσe, hc.preimage_mem_nhds (by rw [h2]; exact h1)] with x hx hx'
  refine ⟨_, hx'.1, e.injOn hx'.2.2 hx ?_⟩
  rw [hx'.2.1, smul_inv_smul]

/-- An HS-map is locally injective. -/
theorem IsHSMap.exists_injOn (h : IsHSMap A S j) (hS : IsOpen S) {σ : HS 2} (hσ : σ ∈ S) :
    ∃ O ∈ 𝓝 σ, InjOn j O := by
  obtain ⟨e, he, hσe⟩ := A.exists_chart (h.2 σ hσ).1
  obtain ⟨G, hG⟩ := h.reading hS hσ he hσe
  refine ⟨_, hG, fun τ hτ τ' hτ' h' => ?_⟩
  have h1 : G • τ = G • τ' := by rw [← mem_setOf.1 hτ, ← mem_setOf.1 hτ', h']
  exact smul_left_cancel G h1

/-- An HS-map composed with an element of `SO₀(1,2)`. -/
theorem IsHSMap.comp_smul (h : IsHSMap A S j) (hS : IsOpen S) (g : Causal.Flat.lorentz 2)
    (hg : ∀ σ ∈ S, g • σ ∈ S) : IsHSMap A S fun σ => j (g • σ) := by
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  refine ⟨h.1.comp hc.continuousOn hg, fun σ hσ => ⟨(h.2 _ (hg σ hσ)).1, fun e he hσe => ?_⟩⟩
  obtain ⟨G, hG⟩ := h.reading hS (hg σ hσ) he hσe
  refine ⟨G * g, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hc.continuousAt.eventually hG] with σ' h1
  rw [h1, mul_smul]

end HSMap

/-! ## 3. Hyperbolic-side pairs -/

section Pair

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {a : ℝ} {N N' : Set (HS 2)} {k k' j : HS 2 → M}

/-- **The local datum of a hyperbolic-side pair at `a`** (N65 § 2): `N` an open set of `HS²` containing the point
`rp1ToBd b (RP1.proj (D a))` of `∂ℍ²_b`, `k` continuous and injective on `N ∩ closure ℍ²_b`, an HS-map on `N ∩ ℍ²_b` with values
in `H`, with `k (rp1ToBd b (RP1.proj (D a′))) = E a′` for `a′` near `a`. -/
structure IsSideMap (A : SingularHSStructure M) (H : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) (a : ℝ)
    (N : Set (HS 2)) (k : HS 2 → M) : Prop where
  isOpen : IsOpen N
  mem : (rp1ToBd b (RP1.proj (D a)) : HS 2) ∈ N
  cont : ContinuousOn k (N ∩ closure (HS.piece 2 (hypPiece b)))
  inj : InjOn k (N ∩ closure (HS.piece 2 (hypPiece b)))
  hs : IsHSMap A (N ∩ HS.piece 2 (hypPiece b)) k
  maps : MapsTo k (N ∩ HS.piece 2 (hypPiece b)) H
  eq : ∀ᶠ a' in 𝓝 a, k (rp1ToBd b (RP1.proj (D a'))) = E a'

/-- **A hyperbolic-side pair `(E, D)` for `Z`, `H`, `b`** (N65 § 2). No point of `Z` is asked to be regular, and `Z` is not asked to
be a component of the photons. -/
structure IsHypSidePair (A : SingularHSStructure M) (Z H : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) : Prop where
  contE : Continuous E
  range : range E = Z
  fiber : ∀ s t, E s = E t ↔ ∃ n : ℤ, s - t = n
  contD : Continuous D
  side : ∀ a, ∃ N k, IsSideMap A H b E D a N k

theorem IsSideMap.eventually (h : IsSideMap A H b E D a N k) (hD : Continuous D) :
    ∀ᶠ a' in 𝓝 a, IsSideMap A H b E D a' N k := by
  filter_upwards [((continuous_bdPt b).comp hD).continuousAt.preimage_mem_nhds (h.isOpen.mem_nhds h.mem),
    eventually_eventually_nhds.2 h.eq] with a' h1 h2
  exact ⟨h.isOpen, h1, h.cont, h.inj, h.hs, h.maps, h2⟩

/-- `N` can be made smaller. -/
theorem IsSideMap.mono (h : IsSideMap A H b E D a N k) (hN' : IsOpen N') (hm : bdPt b (D a) ∈ N') (hNN : N' ⊆ N) :
    IsSideMap A H b E D a N' k :=
  ⟨hN', hm, h.cont.mono (inter_subset_inter_left _ hNN), h.inj.mono (inter_subset_inter_left _ hNN),
    h.hs.mono (inter_subset_inter_left _ hNN), h.maps.mono_left (inter_subset_inter_left _ hNN), h.eq⟩

theorem IsSideMap.apply (h : IsSideMap A H b E D a N k) : k (bdPt b (D a)) = E a := h.eq.self_of_nhds

/-- `k` tends to `E a` at the point of the boundary, from the closed disc. -/
theorem IsSideMap.tendsto (h : IsSideMap A H b E D a N k) :
    Tendsto k (𝓝[closure (HS.piece 2 (hypPiece b))] bdPt b (D a)) (𝓝 (E a)) := by
  have h1 := h.cont _ ⟨h.mem, bdPt_mem_closure b (D a)⟩
  rw [ContinuousWithinAt, ← bdPt, h.apply, inter_comm, nhdsWithin_inter_of_mem'
    (show N ∈ 𝓝[closure (HS.piece 2 (hypPiece b))] bdPt b (D a) from
      nhdsWithin_le_nhds (h.isOpen.mem_nhds h.mem))] at h1
  exact h1

/-- **`k` read in a chart at `E a`**: near the point, on the closed disc, one element of `SO₀(1,2)`. -/
theorem IsSideMap.exists_chart_eq (h : IsSideMap A H b E D a N k) {e : OpenPartialHomeomorph M (HS 2)}
    (he : e ∈ A.atlas) (hae : E a ∈ e.source) {V : Set (HS 2)} (hV : V ∈ 𝓝 (bdPt b (D a))) :
    ∃ W, IsOpen W ∧ bdPt b (D a) ∈ W ∧ W ⊆ N ∩ V ∧ IsPreconnected (W ∩ HS.piece 2 (hypPiece b)) ∧
      ∃ G : Causal.Flat.lorentz 2, ∀ σ ∈ W ∩ closure (HS.piece 2 (hypPiece b)), k σ ∈ e.source ∧ e (k σ) = G • σ := by
  obtain ⟨V', hV', hVV'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (h.tendsto (e.open_source.mem_nhds hae))
  obtain ⟨W, hWo, hwW, hWV, hWc⟩ := exists_nhds_isPreconnected b
    (inter_mem (inter_mem (h.isOpen.mem_nhds h.mem) hV) hV')
  have hsrc : ∀ σ ∈ W ∩ closure (HS.piece 2 (hypPiece b)), k σ ∈ e.source := fun σ hσ =>
    hVV' ⟨(hWV hσ.1).2, hσ.2⟩
  have hsub : W ∩ HS.piece 2 (hypPiece b) ⊆ N ∩ HS.piece 2 (hypPiece b) :=
    inter_subset_inter_left _ fun σ hσ => (hWV hσ).1.1
  have hne : (W ∩ HS.piece 2 (hypPiece b)).Nonempty :=
    mem_closure_iff.1 (bdPt_mem_closure b (D a)) W hWo hwW
  obtain ⟨G, hG⟩ := (h.hs.mono hsub).exists_eqOn (hWo.inter (isOpen_hyp b)) hWc hne he
    fun σ hσ => hsrc σ ⟨hσ.1, subset_closure hσ.2⟩
  refine ⟨W, hWo, hwW, fun σ hσ => (hWV hσ).1, hWc, G, fun σ hσ => ⟨hsrc σ hσ, ?_⟩⟩
  have h1 : EqOn (fun σ => e (k σ)) (fun σ => G • σ) (W ∩ closure (HS.piece 2 (hypPiece b))) := by
    refine EqOn.of_subset_closure (s := W ∩ HS.piece 2 (hypPiece b)) (fun σ hσ => hG σ hσ)
      (e.continuousOn.comp (h.cont.mono (inter_subset_inter_left _ fun σ hσ => (hWV hσ).1.1)) hsrc)
      (continuous_const_smul G).continuousOn (inter_subset_inter_right _ subset_closure) hWo.inter_closure
  exact h1 hσ

/-- **Matching `j` with the pair**: `j` an HS-map on `ℍ²_b` equal to `e.symm` near `e (E a)` on `ℍ²_b`, `e` a chart at `E a`. For some
`G ∈ SO₀(1,2)`, `σ ↦ j (G • σ)` is an HS-map on `ℍ²_b` equal to `k` on `W ∩ ℍ²_b` for a side map `(W, k)` at `a`, as `exp_disc` asks. -/
theorem IsSideMap.exists_smul_eqOn (h : IsSideMap A H b E D a N k) {e : OpenPartialHomeomorph M (HS 2)} (he : e ∈ A.atlas)
    (hae : E a ∈ e.source) (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (hp : j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] (e (E a))] e.symm) :
    ∃ G : Causal.Flat.lorentz 2, IsHSMap A (HS.piece 2 (hypPiece b)) (fun σ => j (G • σ)) ∧
      ∃ W, IsSideMap A H b E D a W k ∧ EqOn (fun σ => j (G • σ)) k (W ∩ HS.piece 2 (hypPiece b)) := by
  obtain ⟨W, hWo, hwW, hWN, -, G, hG⟩ := h.exists_chart_eq he hae univ_mem
  have h1 : e (E a) = G • bdPt b (D a) := by
    have := (hG _ ⟨hwW, bdPt_mem_closure b _⟩).2
    rwa [h.apply] at this
  have hgH : ∀ σ ∈ HS.piece 2 (hypPiece b), G • σ ∈ HS.piece 2 (hypPiece b) := fun σ hσ =>
    (HS.smul_mem_piece_iff G).2 hσ
  have hc : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
  rw [h1] at hp
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hp
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 hV
  refine ⟨G, hj.comp_smul (isOpen_hyp b) G hgH, W ∩ (fun σ => G • σ) ⁻¹' V',
    h.mono (hWo.inter (hV'o.preimage hc)) ⟨hwW, hwV'⟩ fun σ hσ => (hWN hσ.1).1, ?_⟩
  rintro σ ⟨⟨h2, h3⟩, h4⟩
  have h5 : j (G • σ) = e.symm (G • σ) := hVV ⟨hV'V h3, hgH σ h4⟩
  obtain ⟨h6, h7⟩ := hG σ ⟨h2, subset_closure h4⟩
  show j (G • σ) = k σ
  rw [h5, ← h7, e.left_inv h6]

/-- `E a` is a photon of sign `b`, when it is regular. -/
theorem IsSideMap.mem_regPiece (h : IsSideMap A H b E D a N k) (hs : E a ∉ A.sing) : E a ∈ A.regPiece (bdPiece b) := by
  obtain ⟨e, he, hae⟩ := A.exists_chart hs
  obtain ⟨W, -, hwW, -, -, G, hG⟩ := h.exists_chart_eq he hae univ_mem
  refine ⟨e, he, hae, ?_⟩
  have := (hG _ ⟨hwW, bdPt_mem_closure b _⟩).2
  rw [h.apply] at this
  rw [this, HS.smul_mem_piece_iff]
  exact bdPt_mem b _

/-- **`D` is an open map.** -/
theorem IsHypSidePair.isOpenMap (h : IsHypSidePair A Z H b E D) : IsOpenMap D := by
  rw [isOpenMap_iff_nhds_le]
  intro a U hU
  obtain ⟨N, k, hk⟩ := h.side a
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (mem_map.1 hU) hk.eq)
  set r := min (δ / 2) (1 / 4) with hr
  have hr0 : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ δ / 2 := min_le_left _ _
  have hr2 : r ≤ 1 / 4 := min_le_right _ _
  have hin : ∀ s ∈ Icc (a - r) (a + r), D s ∈ U ∧ k (bdPt b (D s)) = E s := fun s hs =>
    hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2])
  have hinj : InjOn D (Icc (a - r) (a + r)) := fun s hs t ht hst => by
    have h1 : E s = E t := by rw [← (hin s hs).2, ← (hin t ht).2, hst]
    obtain ⟨n, hn⟩ := (h.fiber s t).1 h1
    have : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs
      (by rw [← hn, abs_lt]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2])
    rw [this, Int.cast_zero] at hn; linarith
  have hle : a - r ≤ a + r := by linarith
  have hc : ContinuousOn D (Icc (a - r) (a + r)) := h.contD.continuousOn
  have hl : a - r ∈ Icc (a - r) (a + r) := ⟨le_rfl, hle⟩
  have hu : a + r ∈ Icc (a - r) (a + r) := ⟨hle, le_rfl⟩
  have ha : a ∈ Icc (a - r) (a + r) := ⟨by linarith, by linarith⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hle hinj with hm | hm
  · refine mem_of_superset (Icc_mem_nhds (hm hl ha (by linarith)) (hm ha hu (by linarith))) fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hle hc hy
    exact (hin s hs).1
  · refine mem_of_superset (Icc_mem_nhds (hm ha hu (by linarith)) (hm hl ha (by linarith))) fun y hy => ?_
    obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc' hle hc hy
    exact (hin s hs).1

/-- **Near every `a` the points `E a′`, `a′ ≠ a`, are regular** and different from `E a`. -/
theorem IsHypSidePair.eventually_regular (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D) (a : ℝ) :
    ∀ᶠ a' in 𝓝[≠] a, E a' ∉ A.sing ∧ E a' ≠ E a := by
  have h1 : ∀ᶠ a' in 𝓝[≠] a, E a' ≠ E a := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds a one_pos)] with a' hne hb heq
    obtain ⟨n, hn⟩ := (h.fiber a' a).1 heq
    rw [Metric.mem_ball, Real.dist_eq, hn] at hb
    rw [AnnulusFullTurn.int_eq_zero_of_abs hb, Int.cast_zero, sub_eq_zero] at hn
    exact hne hn
  by_cases hs : E a ∈ A.sing
  · haveI := hA.2.1
    obtain ⟨V, hV, hVs⟩ := (mem_nhds_subtype _ _ _).1 (isOpen_discrete ({⟨E a, hs⟩} : Set A.sing) |>.mem_nhds rfl)
    filter_upwards [h1, nhdsWithin_le_nhds (h.contE.continuousAt.preimage_mem_nhds hV)] with a' h2 h3
    refine ⟨fun h4 => h2 ?_, h2⟩
    exact congrArg Subtype.val (hVs (show (⟨E a', h4⟩ : A.sing) ∈ _ from h3))
  · filter_upwards [h1, nhdsWithin_le_nhds (h.contE.continuousAt.preimage_mem_nhds
      (A.isOpen_compl_sing.mem_nhds hs))] with a' h2 h3
    exact ⟨h3, h2⟩

/-- `Z` is disjoint from `H`, the hyperbolic region of the pair. -/
theorem IsHypSidePair.notMem (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b)
    (h : IsHypSidePair A Z H b E D) (a : ℝ) : E a ∉ H := by
  have hreg : ∀ a, E a ∉ A.sing → E a ∉ H := fun a hs ha => by
    obtain ⟨N, k, hk⟩ := h.side a
    exact Set.disjoint_left.1 (RegionFrontier.disjoint_photonPart_of_mem_hypRegions hH) ha
      (AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece hs))
  intro ha
  obtain ⟨a', h1, h2⟩ := ((h.eventually_regular hA a).and (nhdsWithin_le_nhds
    (h.contE.continuousAt.preimage_mem_nhds ((hA.isOpen_of_mem_hypRegions hH).mem_nhds ha)))).exists
  exact hreg a' h1.1 h2

/-- Two HS-maps on the parts in `ℍ²_b` of two neighbourhoods of a point of `∂ℍ²_b`, that agree near points of `∂ℍ²_b` arbitrarily
close to it, agree near it. -/
theorem germ_of_frequently [T2Space M] {w : HS 2} (hN : N ∈ 𝓝 w) (hN' : N' ∈ 𝓝 w)
    (hj : IsHSMap A (N ∩ HS.piece 2 (hypPiece b)) k) (hj' : IsHSMap A (N' ∩ HS.piece 2 (hypPiece b)) k')
    (h : ∃ᶠ w' in 𝓝 w, w' ∈ closure (HS.piece 2 (hypPiece b)) ∧ k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] w'] k') :
    k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] w] k' := by
  obtain ⟨W, hWo, hwW, hWN, hWc⟩ := exists_nhds_isPreconnected b (inter_mem hN hN')
  obtain ⟨w', ⟨hw'c, hw'⟩, hw'W⟩ := (h.and_eventually (hWo.mem_nhds hwW)).exists
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hw'
  obtain ⟨V', hV'V, hV'o, hwV'⟩ := mem_nhds_iff.1 hV
  obtain ⟨τ, ⟨hτW, hτV⟩, hτ⟩ := mem_closure_iff.1 hw'c _ (hWo.inter hV'o) ⟨hw'W, hwV'⟩
  have heq : k =ᶠ[𝓝 τ] k' := by
    filter_upwards [hV'o.mem_nhds hτV, (isOpen_hyp b).mem_nhds hτ] with σ h1 h2
    exact hVV ⟨hV'V h1, h2⟩
  have hEq := (hj.mono (inter_subset_inter_left _ fun σ hσ => (hWN hσ).1)).eqOn
    (hj'.mono (inter_subset_inter_left _ fun σ hσ => (hWN hσ).2)) (hWo.inter (isOpen_hyp b)) hWc ⟨hτW, hτ⟩ heq
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨W, hWo.mem_nhds hwW, fun σ hσ => hEq hσ⟩

/-- **Two side maps at `a` agree near the point of `∂ℍ²_b`, on `ℍ²_b`.** If `E a` is regular they are read in a chart by two elements of
`SO₀(1,2)` which agree on an arc of `∂ℍ²_b`; if not, `E a′` is regular for `a′ ≠ a` near `a`. -/
theorem IsHypSidePair.germ_eq (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D)
    (hk : IsSideMap A H b E D a N k) (hk' : IsSideMap A H b E D a N' k') :
    k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D a)] k' := by
  haveI := hA.1.t2Space
  have hreg : ∀ {a}, IsSideMap A H b E D a N k → IsSideMap A H b E D a N' k' → E a ∉ A.sing →
      k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D a)] k' := by
    intro a hk hk' hs
    obtain ⟨e, he, hae⟩ := A.exists_chart hs
    obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hae univ_mem
    obtain ⟨W', hWo', hwW', -, -, G', hG'⟩ := hk'.exists_chart_eq he hae univ_mem
    have hc : Continuous fun a' => bdPt b (D a') := (continuous_bdPt b).comp h.contD
    obtain rfl : G = G' := lorentz_eq_of_arc (b := b) (a := a) h.isOpenMap (by
      filter_upwards [hk.eq, hk'.eq, hc.continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW),
        hc.continuousAt.preimage_mem_nhds (hWo'.mem_nhds hwW')] with a' h1 h2 h3 h4
      rw [← (hG _ ⟨h3, bdPt_mem_closure b _⟩).2, ← (hG' _ ⟨h4, bdPt_mem_closure b _⟩).2]
      exact congrArg e (h1.trans h2.symm))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hWo.mem_nhds hwW),
      nhdsWithin_le_nhds (hWo'.mem_nhds hwW')] with σ h1 h2 h3
    obtain ⟨h4, h5⟩ := hG σ ⟨h2, subset_closure h1⟩
    obtain ⟨h6, h7⟩ := hG' σ ⟨h3, subset_closure h1⟩
    exact e.injOn h4 h6 (h5.trans h7.symm)
  refine germ_of_frequently (hk.isOpen.mem_nhds hk.mem) (hk'.isOpen.mem_nhds hk'.mem) hk.hs hk'.hs ?_
  have h1 : ∀ᶠ a' in 𝓝[≠] a, bdPt b (D a') ∈ closure (HS.piece 2 (hypPiece b)) ∧
      k =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D a')] k' := by
    filter_upwards [h.eventually_regular hA a, nhdsWithin_le_nhds (hk.eventually h.contD),
      nhdsWithin_le_nhds (hk'.eventually h.contD)] with a' h2 h3 h4
    exact ⟨bdPt_mem_closure b _, hreg h3 h4 h2.1⟩
  have hc : Tendsto (fun a' => bdPt b (D a')) (𝓝[≠] a) (𝓝 (bdPt b (D a))) :=
    (((continuous_bdPt b).comp h.contD).tendsto a).mono_left nhdsWithin_le_nhds
  exact hc.frequently h1.frequently

/-- **`j` continues every side map** (N65 § 2, step 2, « open and closed »): an HS-map on `ℍ²_b` that agrees near one point of `∂ℍ²_b` with
one side map agrees near every `bdPt b (D s)` with every side map at `s`. -/
theorem IsHypSidePair.germ_all (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D)
    (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) (s : ℝ) {N : Set (HS 2)}
    {k : HS 2 → M} (hk : IsSideMap A H b E D s N k) : j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)] k := by
  haveI := hA.1.t2Space
  have hcb : Continuous fun s => bdPt b (D s) := (continuous_bdPt b).comp h.contD
  set P : Set ℝ := {s | ∀ N k, IsSideMap A H b E D s N k → j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)] k} with hP
  have hopen : IsOpen P := isOpen_iff_mem_nhds.2 fun s hs => by
    obtain ⟨N, k, hk⟩ := h.side s
    obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hs N k hk)
    filter_upwards [hk.eventually h.contD, hcb.continuousAt.eventually (eventually_mem_nhds_iff.2 hV)] with s' h1 h2 N' k' hk'
    exact (show j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s')] k from
      mem_nhdsWithin_iff_exists_mem_nhds_inter.2 ⟨V, h2, hVV⟩).trans (h.germ_eq hA h1 hk')
  have hclosed : IsClosed P := isClosed_iff_frequently.2 fun s hs N k hk => by
    refine germ_of_frequently (N := univ) univ_mem (hk.isOpen.mem_nhds hk.mem) (by rwa [univ_inter]) hk.hs ?_
    refine hcb.continuousAt.tendsto.frequently ?_
    exact (hs.and_eventually (hk.eventually h.contD)).mono fun s' h' => ⟨bdPt_mem_closure b _, h'.1 N k h'.2⟩
  have hne : P.Nonempty := by
    obtain ⟨a, N, k, hk, hjk⟩ := h₀
    refine ⟨a, fun N' k' hk' => EventuallyEq.trans ?_ (h.germ_eq hA hk hk')⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (hk.isOpen.mem_nhds hk.mem)] with σ h1 h2
    exact hjk ⟨h2, h1⟩
  have hu : P = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  exact (hu ▸ mem_univ s : s ∈ P) N k hk

/-- **The loop closes**: `E s = E t` as soon as `D s` and `D t` are over the same point of `ℝP¹`. -/
theorem IsHypSidePair.eq_of_bdPt_eq (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D)
    (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) {s t : ℝ}
    (hst : bdPt b (D s) = bdPt b (D t)) : E s = E t := by
  haveI := hA.1.t2Space
  have key : ∀ s, Tendsto j (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)) (𝓝 (E s)) := fun s => by
    obtain ⟨N, k, hk⟩ := h.side s
    exact (hk.tendsto.mono_left (nhdsWithin_mono _ subset_closure)).congr' (h.germ_all hA hj h₀ s hk).symm
  haveI : (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (bdPt_mem_closure b _)
  exact tendsto_nhds_unique (key s) (hst ▸ key t)

end Pair

/-! ## 4. The theorem -/

section Main

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {j : HS 2 → M}

/-- The values of an HS-map on `ℍ²_b` are regular points of `ℍ²_b(Σ)`. -/
theorem IsHSMap.mem_hypPart (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j) {σ : HS 2}
    (hσ : σ ∈ HS.piece 2 (hypPiece b)) : j σ ∈ A.hypPart b := by
  obtain ⟨e, he, hσe⟩ := A.exists_chart (hj.2 σ hσ).1
  obtain ⟨G, hG⟩ := hj.reading (isOpen_hyp b) hσ he hσe
  exact Or.inl ⟨e, he, hσe, by rw [hG.self_of_nhds, HS.smul_mem_piece_iff]; exact hσ⟩

/-- **The values are in `H`**: an HS-map on `ℍ²_b` that agrees with a side map on `N ∩ ℍ²_b` has its values in `H`, with no further
hypothesis (`ℍ²_b` is connected). -/
theorem mapsTo_of_side (hH : H ∈ A.hypRegions b) (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) :
    MapsTo j (HS.piece 2 (hypPiece b)) H := by
  obtain ⟨a, N, k, hk, hjk⟩ := h₀
  obtain ⟨σ, hσN, hσ⟩ := mem_closure_iff.1 (bdPt_mem_closure b (D a)) N hk.isOpen hk.mem
  have h1 : j σ ∈ H := by rw [hjk ⟨hσN, hσ⟩]; exact hk.maps ⟨hσN, hσ⟩
  obtain ⟨x, hx, rfl⟩ := hH
  rw [connectedComponentIn_eq h1]
  refine mapsTo_iff_image_subset.2 (((isConnected_hyp b).isPreconnected.image j hj.1).subset_connectedComponentIn
    (mem_image_of_mem j hσ) ?_)
  rintro _ ⟨τ, hτ, rfl⟩
  exact hj.mem_hypPart hτ

/-- **The extension to the closed disc**: `J` continuous on `closure ℍ²_b`, equal to `j` on `ℍ²_b`, with `J (bdPt b (D s)) = E s` for every `s`,
and injective near every point of the closed disc. -/
theorem exists_extension (hA : IsSingularHSSurface M A) (h : IsHypSidePair A Z H b E D) (hD : Function.Surjective D)
    (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) :
    ∃ J : HS 2 → M, ContinuousOn J (closure (HS.piece 2 (hypPiece b))) ∧ EqOn J j (HS.piece 2 (hypPiece b)) ∧
      (∀ s, J (bdPt b (D s)) = E s) ∧
      ∀ w ∈ closure (HS.piece 2 (hypPiece b)), ∃ O ∈ 𝓝 w, InjOn J (O ∩ closure (HS.piece 2 (hypPiece b))) := by
  classical
  have hpar : ∀ σ : HS 2, ∃ s, σ ∈ HS.piece 2 (bdPiece b) → bdPt b (D s) = σ := fun σ => by
    by_cases hσ : σ ∈ HS.piece 2 (bdPiece b)
    · obtain ⟨x, hx⟩ := exists_bdPt hσ
      obtain ⟨s, rfl⟩ := hD x
      exact ⟨s, fun _ => hx⟩
    · exact ⟨0, fun h => absurd h hσ⟩
  choose par hpar using hpar
  set J : HS 2 → M := fun σ => if σ ∈ HS.piece 2 (hypPiece b) then j σ else E (par σ) with hJ
  have hJ1 : ∀ σ ∈ HS.piece 2 (hypPiece b), J σ = j σ := fun σ hσ => if_pos hσ
  have hJ2 : ∀ s, J (bdPt b (D s)) = E s := fun s => by
    rw [hJ]; simp only [if_neg (bdPt_notMem b (D s))]
    exact h.eq_of_bdPt_eq hA hj h₀ (hpar _ (bdPt_mem b _))
  -- near a point of the circle `J` is the side map
  have hloc : ∀ s N k, IsSideMap A H b E D s N k →
      ∀ᶠ σ in 𝓝 (bdPt b (D s)), σ ∈ closure (HS.piece 2 (hypPiece b)) → J σ = k σ := fun s N k hk => by
    have h1 := eventually_nhdsWithin_iff.1 (h.germ_all hA hj h₀ s hk)
    have h2 := eventually_exists_bdPt (b := b) (h.isOpenMap.image_mem_nhds hk.eq)
    filter_upwards [h1, h2] with σ h3 h4 hσ
    rw [closure_hyp] at hσ
    rcases hσ with hσ | hσ
    · rw [hJ1 σ hσ]; exact h3 hσ
    · obtain ⟨_, ⟨s', hs', rfl⟩, rfl⟩ := h4 hσ
      rw [hJ2]; exact (mem_setOf.1 hs').symm
  refine ⟨J, fun w hw => ?_, hJ1, hJ2, fun w hw => ?_⟩
  · rw [closure_hyp] at hw
    rcases hw with hw | hw
    · refine ((hj.continuousAt (isOpen_hyp b) hw).congr ?_).continuousWithinAt
      filter_upwards [(isOpen_hyp b).mem_nhds hw] with σ hσ using (hJ1 σ hσ).symm
    · obtain ⟨s, rfl⟩ : ∃ s, bdPt b (D s) = w := ⟨_, hpar w hw⟩
      obtain ⟨N, k, hk⟩ := h.side s
      rw [ContinuousWithinAt, hJ2]
      exact hk.tendsto.congr' (eventually_nhdsWithin_iff.2 ((hloc _ N k hk).mono fun σ h1 h2 => (h1 h2).symm))
  · rw [closure_hyp] at hw
    rcases hw with hw | hw
    · obtain ⟨O, hO, hinj⟩ := hj.exists_injOn (isOpen_hyp b) hw
      refine ⟨O ∩ HS.piece 2 (hypPiece b), inter_mem hO ((isOpen_hyp b).mem_nhds hw), ?_⟩
      rintro σ ⟨⟨h1, h2⟩, -⟩ τ ⟨⟨h3, h4⟩, -⟩ heq
      rw [hJ1 σ h2, hJ1 τ h4] at heq
      exact hinj h1 h3 heq
    · rw [← hpar w hw]
      obtain ⟨N, k, hk⟩ := h.side (par w)
      refine ⟨_, inter_mem (hk.isOpen.mem_nhds hk.mem) (hloc _ N k hk), ?_⟩
      rintro σ ⟨⟨h1, h2⟩, h3⟩ τ ⟨⟨h4, h5⟩, h6⟩ heq
      rw [mem_setOf.1 h2 h3, mem_setOf.1 h5 h6] at heq
      exact hk.inj ⟨h1, h3⟩ ⟨h4, h6⟩ heq

/-- **The region without cone point** (N65 § 2, step 2). `A` a singular HS-surface on `M`, `H` a hyperbolic region of sign `b`, `(E, D)` a
hyperbolic-side pair for `Z`, `H`, `b` with **`D` onto**; `j` an HS-map on all of `ℍ²_b` that is equal, on `N ∩ ℍ²_b`, to `k`, for one
`a` and one side map `(N, k)` at `a`. Then `j` is injective on `ℍ²_b` with image `H`, `H` has no singular point, `H` is an open disc,
its frontier is `Z`, and `H̄ = H`. -/
theorem exp_disc (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (h : IsHypSidePair A Z H b E D)
    (hD : Function.Surjective D) (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) :
    InjOn j (HS.piece 2 (hypPiece b)) ∧ j '' HS.piece 2 (hypPiece b) = H ∧ H ∩ A.sing = ∅ ∧ IsOpenDisk H ∧
      frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H := by
  haveI := hA.1.t2Space
  have hHo := hA.isOpen_of_mem_hypRegions hH
  have hjH := mapsTo_of_side hH hj h₀
  obtain ⟨J, hJc, hJj, hJE, hJi⟩ := exists_extension hA h hD hj h₀
  have hZH : ∀ x ∈ Z, x ∉ H := fun x hx => by
    rw [← h.range] at hx; obtain ⟨a, rfl⟩ := hx; exact h.notMem hA hH a
  -- the image of the closed disc
  have himg : J '' closure (HS.piece 2 (hypPiece b)) = j '' HS.piece 2 (hypPiece b) ∪ Z := by
    apply Subset.antisymm
    · rintro _ ⟨σ, hσ, rfl⟩
      rw [closure_hyp] at hσ
      rcases hσ with hσ | hσ
      · exact Or.inl ⟨σ, hσ, (hJj hσ).symm⟩
      · obtain ⟨x, rfl⟩ := exists_bdPt hσ
        obtain ⟨s, rfl⟩ := hD x
        right; rw [hJE, ← h.range]; exact mem_range_self s
    · rintro x (⟨σ, hσ, rfl⟩ | hx)
      · exact ⟨σ, subset_closure hσ, hJj hσ⟩
      · rw [← h.range] at hx
        obtain ⟨s, rfl⟩ := hx
        exact ⟨_, bdPt_mem_closure b (D s), hJE s⟩
  have hcl : IsClosed (j '' HS.piece 2 (hypPiece b) ∪ Z) := by
    rw [← himg]; exact (isClosed_closure.isCompact.image_of_continuousOn hJc).isClosed
  have hopen : IsOpen (j '' HS.piece 2 (hypPiece b)) := isOpen_iff_mem_nhds.2 (by
    rintro _ ⟨σ, hσ, rfl⟩
    exact hj.image_mem_nhds (isOpen_hyp b) hσ ((isOpen_hyp b).mem_nhds hσ))
  have honto : j '' HS.piece 2 (hypPiece b) = H := by
    apply Subset.antisymm hjH.image_subset
    refine (SingularHSStructure.isConnected_of_mem_hypRegions hH).isPreconnected.subset_of_closure_inter_subset hopen ?_ ?_
    · obtain ⟨σ, hσ⟩ := (isConnected_hyp b).nonempty
      exact ⟨j σ, hjH hσ, σ, hσ, rfl⟩
    · rintro x ⟨hx, hxH⟩
      exact (closure_minimal subset_union_left hcl hx).resolve_right fun hz => hZH x hz hxH
  have hsing : H ∩ A.sing = ∅ := by
    rw [← honto]
    refine Set.eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨σ, hσ, rfl⟩, hs⟩
    exact (hj.2 σ hσ).1 hs
  -- injectivity
  have hinj : InjOn j (HS.piece 2 (hypPiece b)) := by
    intro P₁ hP₁ P₂ hP₂ hP
    obtain ⟨e, he, h1⟩ := A.exists_chart (hj.2 P₁ hP₁).1
    obtain ⟨G₁, hG₁⟩ := hj.reading (isOpen_hyp b) hP₁ he h1
    obtain ⟨G₂, hG₂⟩ := hj.reading (isOpen_hyp b) hP₂ he (hP ▸ h1)
    set g := G₂⁻¹ * G₁ with hg
    have hgP : g • P₁ = P₂ := by
      rw [hg, mul_smul, ← hG₁.self_of_nhds, hP, hG₂.self_of_nhds, inv_smul_smul]
    have hgc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
    have hgH : ∀ σ ∈ HS.piece 2 (hypPiece b), g • σ ∈ HS.piece 2 (hypPiece b) := fun σ hσ =>
      (HS.smul_mem_piece_iff g).2 hσ
    have hnear : (fun σ => j (g • σ)) =ᶠ[𝓝 P₁] j := by
      have hc₁ := (hj.continuousAt (isOpen_hyp b) hP₁).preimage_mem_nhds (e.open_source.mem_nhds h1)
      have hc₂ := (hj.continuousAt (isOpen_hyp b) hP₂).preimage_mem_nhds (e.open_source.mem_nhds (hP ▸ h1))
      have hgt : Tendsto (fun σ => g • σ) (𝓝 P₁) (𝓝 P₂) := by
        have := hgc.tendsto P₁; rwa [hgP] at this
      filter_upwards [hG₁, hgt.eventually hG₂, hc₁, hgt.eventually hc₂] with σ h2 h3 h4 h5
      refine e.injOn h5 h4 ?_
      rw [h3, h2, hg, mul_smul, smul_inv_smul]
    have hEq := (hj.comp_smul (isOpen_hyp b) g hgH).eqOn hj (isOpen_hyp b) (isConnected_hyp b).isPreconnected hP₁ hnear
    have hEqJ : EqOn (fun σ => J (g • σ)) J (closure (HS.piece 2 (hypPiece b))) := by
      refine EqOn.of_subset_closure (s := HS.piece 2 (hypPiece b)) (fun σ hσ => ?_)
        (hJc.comp hgc.continuousOn fun σ hσ => (smul_mem_closure_iff g).2 hσ) hJc subset_closure Subset.rfl
      show J (g • σ) = J σ
      rw [hJj (hgH σ hσ), hJj hσ]; exact hEq hσ
    obtain ⟨w, hw, hgw⟩ := exists_fixed b g
    obtain ⟨O, hO, hOi⟩ := hJi w hw
    have hO' : O ∩ (fun σ => g • σ) ⁻¹' O ∈ 𝓝 w :=
      inter_mem hO (hgc.continuousAt.preimage_mem_nhds (by rwa [hgw]))
    obtain ⟨V, hVO, hVo, hwV⟩ := mem_nhds_iff.1 hO'
    obtain ⟨τ, hτV, hτ⟩ := mem_closure_iff.1 hw V hVo hwV
    have hg1 : g = 1 := lorentz_eq_of_eventually (σ := τ) (by
      filter_upwards [hVo.mem_nhds hτV, (isOpen_hyp b).mem_nhds hτ] with σ h2 h3
      rw [one_smul]
      exact hOi ⟨(hVO h2).2, subset_closure (hgH σ h3)⟩ ⟨(hVO h2).1, subset_closure h3⟩ (hEqJ (subset_closure h3)))
    rw [← hgP, hg1, one_smul]
  -- the frontier
  have hZcl : Z ⊆ closure H := fun x hx => by
    rw [← h.range] at hx
    obtain ⟨s, rfl⟩ := hx
    haveI : (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (bdPt_mem_closure b _)
    have h1 : Tendsto J (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D s)) (𝓝 (E s)) := by
      have := (hJc _ (bdPt_mem_closure b (D s))).mono_left (nhdsWithin_mono _ subset_closure)
      rwa [hJE] at this
    refine mem_closure_of_tendsto h1 ?_
    filter_upwards [self_mem_nhdsWithin] with σ hσ
    rw [hJj hσ]; exact hjH hσ
  have hclH : closure H ⊆ H ∪ Z := by
    have := closure_minimal subset_union_left hcl
    rwa [honto] at this
  have hfr : frontier H = Z := by
    rw [hHo.frontier_eq]
    exact Subset.antisymm (fun x hx => (hclH hx.1).resolve_left hx.2) fun x hx => ⟨hZcl hx, hZH x hx⟩
  refine ⟨hinj, honto, hsing, ⟨hHo, ?_⟩, hfr, ?_⟩
  · -- the homeomorphism
    let f : HS.piece 2 (hypPiece b) → H := fun σ => ⟨j σ, hjH σ.2⟩
    have hfc : Continuous f := (continuousOn_iff_continuous_restrict.1 hj.1).subtype_mk _
    have hfb : Function.Bijective f := ⟨fun σ τ hst => Subtype.ext (hinj σ.2 τ.2 (congrArg Subtype.val hst)), fun x => by
      obtain ⟨σ, hσ, hx⟩ : (x : M) ∈ j '' HS.piece 2 (hypPiece b) := by rw [honto]; exact x.2
      exact ⟨⟨σ, hσ⟩, Subtype.ext hx⟩⟩
    have hfo : IsOpenMap f := fun U hU => by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨σ, hσ, rfl⟩
      have h1 : (Subtype.val '' U : Set (HS 2)) ∈ 𝓝 (σ : HS 2) :=
        ((isOpen_hyp b).isOpenEmbedding_subtypeVal.isOpenMap U hU).mem_nhds ⟨σ, hσ, rfl⟩
      refine mem_of_superset (continuous_subtype_val.continuousAt.preimage_mem_nhds
        (hj.image_mem_nhds (isOpen_hyp b) σ.2 h1)) ?_
      rintro y ⟨_, ⟨τ, hτ, rfl⟩, hy⟩
      exact ⟨τ, hτ, Subtype.ext hy⟩
    have φ : HS.piece 2 (hypPiece b) ≃ₜ H := (Equiv.ofBijective f hfb).toHomeomorphOfContinuousOpen hfc hfo
    cases b
    · exact ⟨φ.symm.trans HS.hypMinusHomeomorphPlane⟩
    · exact ⟨φ.symm.trans HS.hypPlusHomeomorphPlane⟩
  · refine Subset.antisymm ?_ subset_union_left
    rintro x (hx | ⟨hx, L, _, C, hC, b', hT⟩)
    · exact hx
    · by_contra hxH
      obtain ⟨s, rfl⟩ : x ∈ range E := by rw [h.range]; exact (hclH hx).resolve_left hxH
      obtain ⟨-, H', -, hP⟩ := PhotonSides.cuspidal_puncturedIn hC hT
      obtain ⟨V, hV, hxV, -, hVH⟩ := hP.nhds
      rw [← hP.hyp_unique b H hH hx] at hVH
      obtain ⟨s', h1, h2⟩ := ((h.eventually_regular hA s).and
        (nhdsWithin_le_nhds (h.contE.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)))).exists
      exact h.notMem hA hH s' (hVH ⟨h2, h1.2⟩)

end Main

/-! ## 5. A developing pair is a hyperbolic-side pair -/

section Dev

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H : Set M} {b : Bool} {z₀ : M}

open AnnulusFullTurn in
/-- **Every developing pair is a hyperbolic-side pair** (N65 § 2). `Z` the component of the photons through a photon `z₀`, homeomorphic to
`Circle`, without singular point, contained in the closure of a hyperbolic region `H` of sign `b`; `(E, D)` a developing pair of `Z`
(`GX.AnnulusFullTurn.IsDev`). -/
theorem isHypSidePair_of_isDev (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hz₀ : z₀ ∈ A.photonPart)
    (hZ : IsCircle (connectedComponentIn A.photonPart z₀))
    (hns : ∀ z ∈ connectedComponentIn A.photonPart z₀, z ∉ A.sing)
    (hZH : connectedComponentIn A.photonPart z₀ ⊆ closure H)
    {E : ℝ → regSet A (connectedComponentIn A.photonPart z₀)} {D : ℝ → ℝ}
    (h : IsDev A (connectedComponentIn A.photonPart z₀) E D) :
    IsHypSidePair A (connectedComponentIn A.photonPart z₀) H b (fun s => ((E s : A.regOpens) : M)) D := by
  have hsub := connectedComponentIn_subset A.photonPart z₀
  have hz := mem_connectedComponentIn hz₀
  -- the sides of `Z`
  obtain ⟨b', T, H', hS⟩ := PhotonSides.sides_of_isPreconnected hA isPreconnected_connectedComponentIn
    ⟨z₀, hz⟩ hsub (fun y hy => not_highDegree (hns y hy))
    fun y hy => (A.hasRealLineChart_photonPart (hns y hy) (hsub hy)).nonisolated
  obtain ⟨hbb, hHH⟩ := hS.hyp_unique b H hH ⟨z₀, hz, hZH hz⟩
  subst hbb; subst hHH
  have hZb : connectedComponentIn A.photonPart z₀ ⊆ A.regPiece (bdPiece b) := fun y hy =>
    (hS.sign hy).resolve_right fun h' => hns y hy (A.singPiece_subset_sing _ h')
  obtain ⟨hE, hDc, hR⟩ := (isDev_iff (isPhotonCircle hZ hns) hZb).1 h
  have hEc : Continuous fun s => ((E s : A.regOpens) : M) :=
    continuous_subtype_val.comp (continuous_subtype_val.comp hE.isCoveringMap.continuous)
  obtain ⟨W, hWo, hZW, -, hWH⟩ := hS.collar
  refine ⟨hEc, ?_, fun s t => ⟨fun hst => ?_, ?_⟩, hDc, fun a => ?_⟩
  · ext x
    constructor
    · rintro ⟨s, rfl⟩; exact (E s).2
    · intro hx
      obtain ⟨s, hs⟩ := hE.surjective ⟨⟨x, hns x hx⟩, hx⟩
      exact ⟨s, by simp only [hs]⟩
  · obtain ⟨n, hn⟩ := hE.fiber t s (Subtype.ext (Subtype.ext hst.symm))
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    have := hE.add_int t n
    rw [show s = t + n by linarith]
    simp only [this]
  · obtain ⟨e, he, hae⟩ := A.exists_chart (E a).1.2
    obtain ⟨G, hG⟩ := hR e he a hae
    have hGa : e ((E a : A.regOpens) : M) = G • bdPt b (D a) := hG.self_of_nhds
    have hc : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
    have ht : G • bdPt b (D a) ∈ e.target := by rw [← hGa]; exact e.map_source hae
    have hV : e.target ∩ e.symm ⁻¹' W ∈ 𝓝 (G • bdPt b (D a)) := by
      refine inter_mem (e.open_target.mem_nhds ht) ((e.continuousAt_symm ht).preimage_mem_nhds ?_)
      rw [← hGa, e.left_inv hae]; exact hWo.mem_nhds (hZW (E a).2)
    obtain ⟨V, hVs, hVo, haV⟩ := mem_nhds_iff.1 hV
    have hNt : ∀ σ ∈ (fun σ => G • σ) ⁻¹' V, G • σ ∈ e.target := fun σ hσ => (hVs hσ).1
    have hkc : ContinuousOn (fun σ => e.symm (G • σ)) ((fun σ => G • σ) ⁻¹' V) :=
      e.continuousOn_symm.comp hc.continuousOn hNt
    refine ⟨(fun σ => G • σ) ⁻¹' V, fun σ => e.symm (G • σ), hVo.preimage hc, haV, hkc.mono inter_subset_left,
      fun σ hσ τ hτ hst => ?_, ⟨hkc.mono inter_subset_left, fun σ hσ => ⟨fun hs => ?_, fun e' he' hσe' => ?_⟩⟩,
      fun σ hσ => ?_, ?_⟩
    · exact smul_left_cancel G (e.symm.injOn (hNt σ hσ.1) (hNt τ hτ.1) hst)
    · have h1 : e.symm (G • σ) ∈ support A.atlas := mem_support.2 ⟨e, he, e.map_target (hNt σ hσ.1)⟩
      rw [A.support_eq] at h1
      exact h1 hs
    · have hs := e.map_target (hNt σ hσ.1)
      obtain ⟨g, hg⟩ := eventually_smul_eq_of_mem_gxGroupoid (A.compatible e he e' he') hs hσe'
      refine ⟨g * G, nhdsWithin_le_nhds ?_⟩
      filter_upwards [(hkc.continuousAt ((hVo.preimage hc).mem_nhds hσ.1)).eventually hg,
        (hVo.preimage hc).mem_nhds hσ.1] with σ' h1 h2
      rw [h1, e.right_inv (hNt σ' h2), mul_smul]
    · refine hWH ⟨(hVs hσ.1).2, PhotonSides.hypPart_subset_hypAll b (Or.inl ⟨e, he, e.map_target (hNt σ hσ.1), ?_⟩)⟩
      rw [e.right_inv (hNt σ hσ.1), HS.smul_mem_piece_iff]
      exact hσ.2
    · filter_upwards [hG, hEc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hae)] with a' h1 h2
      rw [← h1]; exact e.left_inv h2

end Dev

/-! ## 6. Instances -/

section Instances

theorem bdPt_eq_iff {b : Bool} {s t : ℝ} : bdPt b s = bdPt b t ↔ ∃ n : ℤ, s - t = n := by
  have h1 : bdPt b s = bdPt b t ↔ RP1.proj s = RP1.proj t :=
    ⟨fun h => (rp1ToBd b).injective (Subtype.ext h), fun h => by rw [bdPt, h, bdPt]⟩
  rw [h1, RP1.proj_eq_proj_iff]
  exact exists_congr fun n => ⟨fun h => by linarith, fun h => by linarith⟩

/-- **The instance `HS²`**, both signs `b`: `H = ℍ²_b`, `Z = ∂ℍ²_b`, `E = bdPt b`, `D = id`, `j = id`. All the hypotheses of `exp_disc` at once
(also that the values of `j` are in `H ∖ 𝒮`), and its conclusion. -/
theorem instance_hs2 (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let H := HS.piece 2 (hypPiece b)
    let Z := HS.piece 2 (bdPiece b)
    IsSingularHSSurface (HS 2) A ∧ H ∈ A.hypRegions b ∧ IsHypSidePair A Z H b (bdPt b) id ∧
      Function.Surjective (id : ℝ → ℝ) ∧ IsHSMap A (HS.piece 2 (hypPiece b)) id ∧
      MapsTo id (HS.piece 2 (hypPiece b)) (H \ A.sing) ∧
      (∀ a, IsSideMap A H b (bdPt b) id a univ id) ∧
      (∃ a N k, IsSideMap A H b (bdPt b) id a N k ∧ EqOn id k (N ∩ HS.piece 2 (hypPiece b))) ∧
      InjOn id (HS.piece 2 (hypPiece b)) ∧ id '' HS.piece 2 (hypPiece b) = H ∧ H ∩ A.sing = ∅ ∧ IsOpenDisk H ∧
      frontier H = Z ∧ HyphypNonPositive.hypCompletion A H = H := by
  intro A H Z
  have hA : IsSingularHSSurface (HS 2) A := isSingularHSSurface_ofHSSurface (HS 2)
  have hH : H ∈ A.hypRegions b := by
    rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; exact mem_singleton _
  have hmap : ∀ S, IsHSMap A S id := fun S => ⟨continuousOn_id, fun σ _ => ⟨notMem_empty σ, fun e he _ => by
    rw [SingularHSStructure.mem_atlas_ofHSSurface_hs2.1 he]
    exact ⟨1, Eventually.of_forall fun σ' => (one_smul _ σ').symm⟩⟩⟩
  have hside : ∀ a, IsSideMap A H b (bdPt b) id a univ id := fun a =>
    ⟨isOpen_univ, mem_univ _, continuousOn_id, injOn_id _, hmap _, fun σ hσ => hσ.2, Eventually.of_forall fun _ => rfl⟩
  have hpair : IsHypSidePair A Z H b (bdPt b) id := by
    refine ⟨continuous_bdPt b, ?_, fun s t => bdPt_eq_iff, continuous_id, fun a => ⟨_, _, hside a⟩⟩
    ext σ
    exact ⟨by rintro ⟨x, rfl⟩; exact bdPt_mem b x, fun h => exists_bdPt h⟩
  have h₀ : ∃ a N k, IsSideMap A H b (bdPt b) id a N k ∧ EqOn id k (N ∩ HS.piece 2 (hypPiece b)) :=
    ⟨0, univ, id, hside 0, fun _ _ => rfl⟩
  exact ⟨hA, hH, hpair, Function.surjective_id, hmap _, fun σ hσ => ⟨hσ, notMem_empty σ⟩, hside, h₀,
    exp_disc hA hH hpair Function.surjective_id (hmap _) h₀⟩

open AnnulusFullTurn in
/-- **The instance `HS²` of `isHypSidePair_of_isDev`**, both signs `b`: all its hypotheses at once for `H = ℍ²_b` and `Z = ∂ℍ²_b`, the component of the photons through some
`z₀`; `Z` has a developing pair, and every developing pair of `Z` is a hyperbolic-side pair with `D` onto. -/
theorem instance_hs2_dev (b : Bool) :
    let A := SingularHSStructure.ofHSSurface (HS 2)
    let H := HS.piece 2 (hypPiece b)
    let Z := HS.piece 2 (bdPiece b)
    IsSingularHSSurface (HS 2) A ∧ H ∈ A.hypRegions b ∧
      (∃ z₀ ∈ A.photonPart, Z = connectedComponentIn A.photonPart z₀) ∧ IsCircle Z ∧ (∀ z ∈ Z, z ∉ A.sing) ∧
      Z ⊆ closure H ∧ (∃ E D, IsDev A Z E D) ∧
      ∀ E D, IsDev A Z E D → Function.Surjective D ∧ IsHypSidePair A Z H b (fun s => ((E s : A.regOpens) : HS 2)) D := by
  intro A H Z
  obtain ⟨-, hA, -, -, -, ⟨z₀, -, hz₀, hZ⟩, hcirc, hex, hsurj, -⟩ := AnnulusFullTurn.instance_hs2 b
  have hP := mem_photonPart_of_regPiece hz₀
  have hH : H ∈ A.hypRegions b := by
    rw [SingularHSStructure.hypRegions_ofHSSurface_hs2]; exact mem_singleton _
  have hns : ∀ z ∈ Z, z ∉ A.sing := fun z _ => notMem_empty z
  have hcl : Z ⊆ closure H := fun σ hσ => by rw [closure_hyp]; exact Or.inr hσ
  refine ⟨hA, hH, ⟨z₀, hP, hZ⟩, hcirc, hns, hcl, hex, fun E D h => ⟨hsurj E D h, ?_⟩⟩
  have key : ∀ Z' : Set (HS 2), Z' = connectedComponentIn A.photonPart z₀ → IsCircle Z' → (∀ z ∈ Z', z ∉ A.sing) →
      Z' ⊆ closure H → ∀ (E : ℝ → regSet A Z') (D : ℝ → ℝ), IsDev A Z' E D →
        IsHypSidePair A Z' H b (fun s => ((E s : A.regOpens) : HS 2)) D := by
    rintro _ rfl h1 h2 h3 E D h
    exact isHypSidePair_of_isDev hA hH hP h1 h2 h3 h
  exact key Z hZ hcirc hns hcl E D h

section Torus

open PosposBothAssembly PosposGlue AnnulusFullTurn
open GX.PosposBothRegions (photonPt)

variable {ζ : ℝ}

open Classical in
/-- The projection `Ω → Ω/⟨B_ζ⟩` onto the regular HS-torus, as a function on `HS²` (a constant off `Ω`). -/
def torusProj (ζ : ℝ) (σ : HS 2) : Tor ζ :=
  if h : σ ∈ hsTorusOmega then orbitMk (Multiplicative ℤ) (HSTorus.mk ζ σ h) else orbitMk (Multiplicative ℤ) (phT ζ 0 true)

theorem torusProj_val (x : HSTorus ζ) : torusProj ζ x.val = orbitMk (Multiplicative ℤ) x := by
  rw [torusProj, dif_pos x.val_mem]; rfl

theorem isOpenEmbedding_val : IsOpenEmbedding (HSTorus.val : HSTorus ζ → HS 2) :=
  hsTorusOmega.isOpen.isOpenEmbedding_subtypeVal

theorem continuousAt_torusProj (x : HSTorus ζ) : ContinuousAt (torusProj ζ) x.val := by
  rw [← isOpenEmbedding_val.continuousAt_iff]
  have : torusProj ζ ∘ HSTorus.val = orbitMk (Multiplicative ℤ) := funext torusProj_val
  rw [this]
  exact continuous_quot_mk.continuousAt

theorem hyp_subset_omega {b : Bool} {σ : HS 2} (h : σ ∈ HS.piece 2 (hypPiece b)) : σ ∈ hsTorusOmega :=
  mem_hsTorusOmega_of_minkQ_neg (minkQ_lt_zero_of_mem_hypPiece h)

theorem isHSMap_torusProj (hζ : 0 < ζ) {S : Set (HS 2)} (hS : ∀ σ ∈ S, σ ∈ hsTorusOmega) :
    IsHSMap (hsTorusQuotient hζ) S (torusProj ζ) := by
  refine ⟨fun σ hσ => (continuousAt_torusProj (HSTorus.mk ζ σ (hS σ hσ))).continuousWithinAt,
    fun σ hσ => ⟨fun h => ?_, fun e he hσe => ?_⟩⟩
  · rw [hsTorusQuotient_sing] at h; exact h
  · set x := HSTorus.mk ζ σ (hS σ hσ) with hx
    have h1 : torusProj ζ σ = orbitMk (Multiplicative ℤ) x := torusProj_val x
    obtain ⟨g, hg⟩ := TorusAdjacent.chart_reading hζ he x (h1 ▸ hσe)
    refine ⟨g, nhdsWithin_le_nhds ?_⟩
    show ∀ᶠ σ' in 𝓝 x.val, e (torusProj ζ σ') = g • σ'
    rw [← isOpenEmbedding_val.map_nhds_eq x, eventually_map]
    filter_upwards [hg] with y hy
    rw [torusProj_val, hy]

/-- **« `D` onto » is used.** On the regular HS-torus, for its hyperbolic region `H` of sign `b` (both `b`) and one of the two circles of photons of its frontier: every hypothesis of
`exp_disc` holds but « `D` onto », `j` being the projection of `ℍ²_b`; it agrees with a side map at every `a`; `D` is not onto, `j` is not injective, `H` is not a
disc and `frontier H ≠ Z`. -/
theorem onto_needed_torus (hζ : 0 < ζ) (b : Bool) :
    let A := hsTorusQuotient hζ
    let H := A.hypPart b
    let Z := TorusAdjacent.photonCircle ζ true b
    IsSingularHSSurface (Tor ζ) A ∧ H ∈ A.hypRegions b ∧ ∃ (E : ℝ → Tor ζ) (D : ℝ → ℝ) (j : HS 2 → Tor ζ),
      IsHypSidePair A Z H b E D ∧ IsHSMap A (HS.piece 2 (hypPiece b)) j ∧
      MapsTo j (HS.piece 2 (hypPiece b)) (H \ A.sing) ∧
      (∀ a, ∃ N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) ∧
      ¬ Function.Surjective D ∧ ¬ InjOn j (HS.piece 2 (hypPiece b)) ∧ ¬ IsOpenDisk H ∧ frontier H ≠ Z := by
  intro A H Z
  haveI := t2Space_hsTorusOrbits hζ
  have h2 : (2 * ζ) ≠ 0 := by linarith
  have h2' : 0 < 2 * ζ := by linarith
  have hA : IsSingularHSSurface (Tor ζ) A := TorusPillow.isSingularHSSurface_hsTorusQuotient hζ
  have hH : H ∈ A.hypRegions b := by rw [(hsTorusQuotient_hypRegions hζ b).1]; exact mem_singleton _
  have hs : ∀ x, x ∉ A.sing := fun x h => by rw [hsTorusQuotient_sing] at h; exact h
  set E : ℝ → Tor ζ := fun s => orbitMk (Multiplicative ℤ) (phT ζ (2 * ζ * s) b) with hE
  set D : ℝ → ℝ := fun s => torusAngle (2 * ζ * s) with hD
  have hval : ∀ s, (phT ζ (2 * ζ * s) b).val = bdPt b (D s) := fun s => photonPt_eq _ b
  have hjE : ∀ s, torusProj ζ (bdPt b (D s)) = E s := fun s => by rw [← hval, torusProj_val]
  have hmem : ∀ σ ∈ HS.piece 2 (hypPiece b), torusProj ζ σ ∈ H := fun σ hσ => by
    show _ ∈ (hsTorusQuotient hζ).hypPart b
    rw [hsTorusQuotient_hypPart]
    exact ⟨HSTorus.mk ζ σ (hyp_subset_omega hσ), hσ, (torusProj_val _).symm⟩
  have hDc : Continuous D := by
    simp only [hD]; unfold torusAngle
    exact (Real.continuous_arctan.comp (Real.continuous_sinh.comp (by fun_prop))).div_const _
  have hside : ∀ a, IsSideMap A H b E D a
      (HSTorus.val '' (HSTorus.logF ⁻¹' Ioo (2 * ζ * a - ζ) (2 * ζ * a + ζ) : Set (HSTorus ζ))) (torusProj ζ) := by
    intro a
    refine ⟨isOpenEmbedding_val.isOpenMap _ (isOpen_Ioo.preimage HSTorus.continuous_logF),
      ⟨phT ζ (2 * ζ * a) b, ?_, hval a⟩, ?_, ?_, isHSMap_torusProj hζ ?_, fun σ hσ => hmem σ hσ.2,
      Eventually.of_forall hjE⟩
    · rw [mem_preimage, logF_phT]; constructor <;> linarith
    · rintro _ ⟨⟨x, -, rfl⟩, -⟩
      exact (continuousAt_torusProj x).continuousWithinAt
    · rintro _ ⟨⟨x, hx, rfl⟩, -⟩ _ ⟨⟨y, hy, rfl⟩, -⟩ hxy
      rw [torusProj_val, torusProj_val] at hxy
      obtain ⟨γ, rfl⟩ := exists_smul_eq_of_orbitMk_eq hxy
      rw [mem_preimage, HSTorus.logF_smul] at hy
      rw [mem_preimage] at hx
      rw [DSMisner.eq_one_of_abs_lt (n := γ) h2' (abs_lt.2 ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩), one_smul]
    · rintro _ ⟨⟨x, -, rfl⟩, -⟩; exact x.val_mem
  have hEr : range E = Z := by
    show _ = TorusAdjacent.photonCircle ζ true b
    rw [← TorusAdjacent.range_circMap b]
    apply Subset.antisymm
    · rintro _ ⟨s, rfl⟩; exact ⟨((2 * ζ * s : ℝ) : AddCircle (2 * ζ)), rfl⟩
    · rintro _ ⟨x, rfl⟩
      induction x using QuotientAddGroup.induction_on with | _ r =>
      exact ⟨r / (2 * ζ), by simp only [hE]; rw [mul_div_cancel₀ _ h2]; rfl⟩
  have hfib : ∀ s t, E s = E t ↔ ∃ n : ℤ, s - t = n := fun s t => by
    have h1 : E s = E t ↔ ((2 * ζ * s : ℝ) : AddCircle (2 * ζ)) = ((2 * ζ * t : ℝ) : AddCircle (2 * ζ)) :=
      ⟨fun h => TorusAdjacent.injective_circMap b h, fun h => congrArg (TorusAdjacent.circMap ζ b) h⟩
    rw [h1, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine exists_congr fun n => ?_
    rw [zsmul_eq_mul]
    exact ⟨fun h => mul_left_cancel₀ h2 (by linear_combination -h), fun h => by linear_combination -(2 * ζ) * h⟩
  have hEc : Continuous E := continuous_quot_mk.comp
    ((isEmbedding_phT b).continuous.comp (by fun_prop : Continuous fun s : ℝ => 2 * ζ * s))
  refine ⟨hA, hH, E, D, torusProj ζ, ⟨hEc, hEr, hfib, hDc, fun a => ⟨_, _, hside a⟩⟩,
    isHSMap_torusProj hζ fun σ hσ => hyp_subset_omega hσ, fun σ hσ => ⟨hmem σ hσ, hs _⟩,
    fun a => ⟨_, _, hside a, fun _ _ => rfl⟩, fun hsj => ?_, fun hinj => ?_, ?_, fun hfr => ?_⟩
  · obtain ⟨s, h⟩ := hsj 1
    have := (torusAngle_mem (2 * ζ * s)).2
    simp only [hD] at h
    rw [h] at this; norm_num at this
  · obtain ⟨σ, hσ⟩ := HS.piece_nonempty (d := 2) (by norm_num) (hypPiece b)
    set x := HSTorus.mk ζ σ (hyp_subset_omega hσ) with hx
    have h1 : (Multiplicative.ofAdd (1 : ℤ) • x).val ∈ HS.piece 2 (hypPiece b) := by
      rw [HSTorus.val_smul, HS.smul_mem_piece_iff]; exact hσ
    have h3 := hinj h1 (show x.val ∈ _ from hσ) (by rw [torusProj_val, torusProj_val, orbitMk_smul])
    exact absurd (HSTorus.smul_free hζ _ x (HSTorus.ext h3)) (by decide)
  · exact HyphypNonPositive.not_isOpenDisk_of_isOpenAnnulus
      ⟨hA.isOpen_of_mem_hypRegions hH, (hsTorusQuotient_regions_annuli hζ).1 b H hH⟩
  · obtain ⟨z, hz⟩ := (TorusAdjacent.isConnected_photonCircle hζ false b).nonempty
    have hzP : z ∈ A.photonPart := (TorusAdjacent.mem_photonPart_iff hζ z).2 ⟨false, b, hz⟩
    have h1 : z ∈ frontier H := by
      rw [(hA.isOpen_of_mem_hypRegions hH).frontier_eq]
      exact ⟨(TorusAdjacent.photonCircle_subset_closure hζ false b hz).2,
        fun h => Set.disjoint_left.1 (RegionFrontier.disjoint_photonPart_of_mem_hypRegions hH) h hzP⟩
    rw [hfr] at h1
    obtain ⟨x, ⟨hx, hX⟩, rfl⟩ := hz
    exact TorusAdjacent.notMem_sideX (TorusAdjacent.mem_closedDS_of_bdPiece hx) hX
      (TorusAdjacent.photonCircle_subset_sideX true b h1)

end Torus

end Instances

end GX.HypExpDisc
