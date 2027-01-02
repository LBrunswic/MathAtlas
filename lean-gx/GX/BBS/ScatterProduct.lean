import GX.BBS.ScatterPairAngle
import GX.BBS.HSHypDegreeZero
import GX.BBS.ScatterTwistRigid

/-!
# The momentum of a disc is the product of the momenta of its particles

Research target `T-gx-scatter-product` (`roadmap/roadmap.toml`), for Chapters 7 and 8 of `lectures/particles`. Source:
`papers/bbs/NOTES-3+1.md` N9, relation (N), and `lectures/particles/audit/dossier-5-scattering.md`, S3 and § 10, F8. No ledger label is claimed. 0 `sorry`.

> `f = δ^{1−a} P̃₁ ⋯ P̃_a` for a disc (N), at least for `a = 2`, then by induction on the re-cuts. (dossier 5, F8)

## Main declarations (namespace `GX.ScatterProduct`)

* `holonomy_eq_total`, **the statement**, for any number `a` of particles: `H` a disc with its circle of light, whose lifted holonomy `f` satisfies `x < f x` for every `x`, and whose
  singular points are massive particles of angles at most `2π`. There is an order `x₁, …, x_a` of the particles and for each one a lifted turn `P̃_i` of its angle, around a point of `ℍ²`, such that
  `f = GX.Scatter.total [P̃₁, …, P̃_a] = δ^{1−a} P̃₁ ⋯ P̃_a`. `holonomy_eq_total_of_elliptic`: the same if the circle is elliptic, or if `f` is a power of `δ`.
* `isSlow_of_lt`: if moreover `a ≥ 1` and the angles are less than `2π`, `f` is elliptic of real angle in `]0, 2π[`. So the holonomies `δ^k g`, `k ≥ 1`, `g` a boost or a null turn, do not occur.
* `product_aux`: the same for every hyperbolic-side pair, with light-like points on the circle allowed. `holonomy_eq_delta`: without particle, `f = δ`.
* `isHypSidePair_of_cov`, `exists_pair`: the developing pair of the circle of a disc is a hyperbolic-side pair.

## The proof

By induction on the number of particles. Seen from a photon of the circle there is a first cone point (`GX.HypFirstCone.first_cone`), or none. If there is one, of angle `θ`, the surface is re-cut there, and `f` becomes
`ρ f`, `ρ` a lifted turn of angle `2π − θ` (`GX.ConeRecutCircle`); so `f = δ⁻¹ P̃ f'`. If there is none the disc is `ℍ²` (`GX.HypExpDisc.exp_disc`), and `f = δ`: a side map and its translate by `f` have the same values,
so `f` is over the identity, and the circle is run once.

## Hypothesis checklist

| dossier | here |
|---|---|
| « a disc with `a` massive particles » | ✓ `GX.ScatterGlue.IsLightDisc`, finitely many singular points, each with a link over a point of `ℍ²` |
| angles | ✓ `≤ 2π`, more than the `< 2π` of particles of positive mass. Larger angles are not treated |
| « the lifted holonomy » | ✓ `GX.EndsProjective.HasHolonomy`, `f ∈ G̃`. ⚠ `x < f x` for every `x`, that is an elliptic circle or a power of `δ`: SCOPE (a) |
| `δ^{1−a}` | ✓ also for `a = 0`, where `f = δ` |

## SCOPE (disclosed)

* **(a) The hyperbolic and the parabolic circles** (a black hole behind the circle) are left out: the development is not onto `ℝP̃¹`, and the last step, where the disc becomes `ℍ²`, is not available.
* **(b) The order and the centres exist, and the statement does not give them.** In the proof the order is the one in which the particles are met by the re-cuts, and the centre of `P̃_i` is the position of `x_i` after the
  cuts at the particles before it. That the `P̃_i` are the holonomies of given loops is by hand: a loop around `x_i` which does not cross the sectors inserted before is not changed by them. By `P̃ Q̃ = (P̃ Q̃ P̃⁻¹) P̃` every order occurs, with other centres.
* **(c)** That every system of turns with this product is the one of a disc is not stated.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterPairAngle`, `GX.BBS.ScatterTwistRigid` and the strict `GX.BBS.HSHypDegreeZero`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterProduct

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt)
open GX.ConeRecutCircle (lor IsCircleRecut isSideMap_smul isSideMap_reparam apply_add_int lor_inv)
open GX.HypDegreeZero (AnglesLe)
open GX.ConeRecut (pol sector)
open GX.Scatter (total)

universe u

section Steps

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}

/-- An element of `G̃` over the identity is a power of `δ`. -/
theorem exists_zpow_of_lor_eq_one {f : GTilde} (h : lor f = 1) : ∃ m : ℤ, f = GTilde.delta ^ m := by
  have h1 : GTilde.toPSL f = 1 := pslEquivLorentz.injective (by rw [map_one]; exact h)
  have h2 : RP1.proj (f 0) = RP1.proj 0 := by
    have := GTilde.proj_apply f 0
    rwa [h1, one_smul] at this
  obtain ⟨m, hm⟩ := RP1.proj_eq_proj_iff.1 h2
  refine ⟨m, ?_⟩
  have h3 : GTilde.toPSL (GTilde.delta ^ (-m) * f) = 1 := by
    rw [map_mul, map_zpow, GTilde.toPSL_delta, one_zpow, one_mul, h1]
  have h4 := (GTilde.toPSL_eq_one_iff_of_fixed (g := GTilde.delta ^ (-m) * f) ⟨0, by
    rw [GTilde.coe_mul_apply, GTilde.delta_zpow_apply, hm]; push_cast; ring⟩).1 h3
  rw [zpow_neg, inv_mul_eq_one] at h4
  exact h4.symm

/-- **No cone point: the holonomy is `δ`.** -/
theorem holonomy_eq_delta (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hP : IsHypSidePair A Z H b E D) (hm : StrictMono D) (hD : Function.Surjective D)
    (hf : ∀ s, D (s + 1) = f (D s)) {j : HS 2 → M} (hj : IsHSMap A (HS.piece 2 (hypPiece b)) j)
    (h₀ : ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b))) : f = GTilde.delta := by
  haveI := hA.1.t2Space
  obtain ⟨hi, -⟩ := HypExpDisc.exp_disc hA hH hP hD hj h₀
  have hgH : ∀ σ ∈ HS.piece 2 (hypPiece b), lor f • σ ∈ HS.piece 2 (hypPiece b) := fun σ hσ => (HS.smul_mem_piece_iff _).2 hσ
  obtain ⟨N, k, hk⟩ := hP.side 0
  have g1 := hP.germ_all hA hj h₀ 0 hk
  have hk2 : IsSideMap A H b E D 1 _ _ := isSideMap_reparam (φ := fun u : ℝ => u - 1) (c := 1) (by fun_prop)
    (by rw [sub_self]; exact isSideMap_smul (D₂ := fun u => f (D u)) hk f (Eventually.of_forall fun _ => rfl))
    (Eventually.of_forall fun u => by have := apply_add_int hP u (-1); push_cast at this; exact this.symm)
    (Eventually.of_forall fun u => by show D u = f (D (u - 1)); rw [← hf, sub_add_cancel])
  have g2 := hP.germ_all hA hj h₀ 1 hk2
  have hc : Tendsto (fun σ : HS 2 => lor f • σ) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 1)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall hgH⟩
    have := (continuous_const_smul (lor f) : Continuous fun σ : HS 2 => lor f • σ).tendsto (bdPt b (D 0))
    rw [← ConeRecutCircle.bdPt_apply, ← hf, zero_add] at this
    exact this.mono_left nhdsWithin_le_nhds
  haveI : (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0)).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (bdPt_mem_closure b _)
  have hev : ∀ᶠ σ in 𝓝[HS.piece 2 (hypPiece b)] bdPt b (D 0), j (lor f • σ) = j σ := by
    filter_upwards [g1, hc.eventually g2] with σ h1 h2
    rw [h1, h2, inv_smul_smul]
  obtain ⟨V, hV, hVV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hev
  obtain ⟨V', hV'V, hV'o, hV'm⟩ := mem_nhds_iff.1 hV
  obtain ⟨τ, h1, h2⟩ := mem_closure_iff.1 (bdPt_mem_closure b (D 0)) V' hV'o hV'm
  have hEq := (hj.comp_smul (isOpen_hyp b) (lor f) hgH).eqOn hj (isOpen_hyp b) (HypExpDisc.isConnected_hyp b).isPreconnected h2
    (by filter_upwards [hV'o.mem_nhds h1, (isOpen_hyp b).mem_nhds h2] with σ h3 h4; exact hVV ⟨hV'V h3, h4⟩)
  have h3 : lor f = 1 := HypExpDisc.lorentz_eq_of_eventually (σ := τ) (by
    filter_upwards [(isOpen_hyp b).mem_nhds h2] with σ h4
    rw [one_smul]; exact hi (hgH σ h4) h4 (hEq h4))
  obtain ⟨m, rfl⟩ := exists_zpow_of_lor_eq_one h3
  -- `m = 1`
  have hDm : ∀ s (n : ℤ), D (s + n) = D s + n * m := fun s n => by
    have hp : ∀ s (n : ℕ), D (s + n) = D s + n * m := fun s n => by
      induction n with
      | zero => simp
      | succ n ih => push_cast; rw [← add_assoc, hf, ih, GTilde.delta_zpow_apply]; ring
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · exact_mod_cast hp s n
    · have := hp (s + ((-(n : ℤ) : ℤ) : ℝ)) n
      push_cast at this ⊢
      rw [show s + -(n : ℝ) + n = s by ring] at this
      linarith
  obtain ⟨t, ht⟩ := hD (D 0 + 1)
  have h5 : E t = E 0 := hP.eq_of_bdPt_eq hA hj h₀ (by
    rw [ht, bdPt, bdPt]; congr 2
    exact RP1.proj_eq_proj_iff.2 ⟨1, by push_cast; ring⟩)
  obtain ⟨n, hn⟩ := (hP.fiber t 0).1 h5
  rw [show t = 0 + (n : ℝ) by linarith, hDm] at ht
  have h6 : n * m = 1 := by
    have : (n : ℝ) * m = 1 := by linarith
    exact_mod_cast this
  have h7 : 0 < m := by
    have h8 := hm (show (0 : ℝ) < 0 + 1 by norm_num)
    have h9 := hDm 0 1
    push_cast at h9
    rw [h9] at h8
    have : (0 : ℝ) < m := by linarith
    exact_mod_cast this
  rw [Int.eq_one_of_mul_eq_one_left h7.le h6, zpow_one]

/-- What is used of the re-cut at one cone point, for the induction. -/
theorem recut_facts {x : M} {X : HS 2} {F : TFrame X} {θ a' a b₁ b' t₁ t₂ : ℝ} {j : HS 2 → M} {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {η : ℝ ≃ₜ ℝ}
    (S : IsCircleRecut A Z H b x F θ a' a b₁ b' t₁ t₂ j U A' η) (hcpt : IsCompact (closure H)) (hang : AnglesLe A H) :
    IsCompact (closure (Subtype.val ⁻¹' H : Set U)) ∧ AnglesLe A' (Subtype.val ⁻¹' H) ∧
      (Subtype.val '' ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing) : Set M) = (H ∩ A.sing) \ {x} ∧
      ∀ (z : U), z ∈ A'.sing → ∀ {L : Type} [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink (z : M) C ↔ A'.IsApexLink z C := by
  have hR := S.recut
  have hHU := S.closure_subset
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
      · exact (S.isHSMap.2 _ ⟨v, ⟨⟨hv.1.1, hv.1.2.trans S.t₁_lt_t₂⟩, Icc_subset_Ioo S.lt_a S.lt_b' hv.2⟩, rfl⟩).1 (h1' ▸ hz'.1)
    have := ConeRecut.isApexLink_iff_of_isIso hiso hzs C
    rwa [hψ] at this
  refine ⟨?_, fun z hz => ?_, ?_, hlinks⟩
  · rw [hcl]; exact hoe.isInducing.isCompact_preimage_iff (by rw [Subtype.range_coe]; exact hHU) |>.2 hcpt
  · have h9 : (z : M) ∈ H ∩ A.sing := ⟨hz.1, by have := hz.2; rw [hR.sing_eq] at this; exact this.1⟩
    obtain ⟨L, i, C, hC, hθ⟩ := hang z h9
    exact ⟨L, i, C, (hlinks z hz.2 C).1 hC, hθ⟩
  · rw [hR.sing_eq, ← preimage_inter, himg (inter_subset_left.trans hHU')]
    ext y; exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩

theorem total_cons (P : GTilde) (l : List GTilde) : total (P :: l) = GTilde.delta⁻¹ * P * total l := by
  have hc : ∀ (n : ℤ) g, GTilde.delta ^ n * g = g * GTilde.delta ^ n := fun n g => (Subgroup.mem_center_iff.1 (Subgroup.zpow_mem _ GTilde.delta_mem_center _) g).symm
  rw [total, total, List.prod_cons, List.length_cons, show (1 - ((l.length + 1 : ℕ) : ℤ)) = -1 + (1 - (l.length : ℤ)) by push_cast; ring, zpow_add, zpow_neg_one,
    mul_assoc, mul_assoc, ← mul_assoc _ P, hc, mul_assoc]

/-- Before the re-cut the holonomy is `δ⁻¹ P̃ f'`. -/
theorem eq_of_recut {q f' : GTilde} {θ : ℝ} (h : f' = q * GTilde.rot (2 * Real.pi - θ) * q⁻¹ * f) : f = GTilde.delta⁻¹ * (q * GTilde.rot θ * q⁻¹) * f' := by
  have h1 : GTilde.delta * (GTilde.rot (-θ)) = GTilde.rot (2 * Real.pi - θ) := by rw [← GTilde.rot_two_pi, ← GTilde.rot_add]; congr 1
  have hc : ∀ g, GTilde.delta * g = g * GTilde.delta := fun g => (Subgroup.mem_center_iff.1 GTilde.delta_mem_center g).symm
  have h2 : GTilde.rot θ * GTilde.rot (-θ) = 1 := by rw [← GTilde.rot_add, add_neg_cancel, GTilde.rot_zero]
  rw [h, ← h1, hc (GTilde.rot (-θ))]
  have h3 : GTilde.delta⁻¹ * (q * GTilde.rot θ * q⁻¹) * (q * (GTilde.rot (-θ) * GTilde.delta) * q⁻¹ * f) =
      GTilde.delta⁻¹ * (q * (GTilde.rot θ * GTilde.rot (-θ)) * (GTilde.delta * q⁻¹)) * f := by group
  rw [h3, h2, mul_one, hc q⁻¹]
  group

end Steps

/-- **The induction.** -/
theorem product_aux (b : Bool) (n : ℕ) : ∀ {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M}
    {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde}, IsSingularHSSurface M A → H ∈ A.hypRegions b → IsCompact (closure H) →
    AnglesLe A H → IsHypSidePair A Z H b E D → StrictMono D → Function.Surjective D → (∀ s, D (s + 1) = f (D s)) → (H ∩ A.sing).ncard = n →
    ∃ (l : List M) (P : M → GTilde), l.Nodup ∧ {x | x ∈ l} = H ∩ A.sing ∧
      (∀ x ∈ l, ∀ (L : Type) [TopologicalSpace L] (C : GammaLinkCircle L), A.IsApexLink x C → GTilde.IsRotLift C.coneAngle (P x)) ∧ f = total (l.map P) := by
  classical
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro M _ A H Z E D f hA hH hcpt hang hP hm hD hf hn
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨a, ha, -⟩ : ∃ a, E a ∉ A.sing ∧ E a ≠ E 0 := (hP.eventually_regular hA 0).exists
  have hz : E a ∈ closure H := IsCircleRecut.mem_closure_of_pair hP a
  obtain ⟨N, k, hk⟩ := hP.side a
  have hzp : E a ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece ha)
  obtain ⟨e, he, hae⟩ := A.exists_chart ha
  rcases HypFirstCone.first_cone hA hH hcpt hz hzp ha he hae with ⟨j, hj, hjH, hnear⟩ | ⟨c, j, X, x, h⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨-, -, h0, -⟩ := HypExpDisc.exp_disc hA hH hP hD hG ⟨a, W, k, hW, hWj⟩
    refine ⟨[], fun _ => 1, List.nodup_nil, by rw [h0]; ext; simp, by simp, ?_⟩
    rw [holonomy_eq_delta hA hH hP hm hD hf hG ⟨a, W, k, hW, hWj⟩]; simp [total]
  obtain ⟨L, _, C, hC, hθ⟩ := hang x h.mem_sing
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece h.mem_hyp)
  obtain ⟨ε, hε, hwid⟩ := HypDegreeZero.exists_width F (HypDegreeZero.eventually_mem_Z hP he hae h.near)
  obtain ⟨φ₀, a', a₁, b₁, b', t₁, t₂, hφ, h1, h2, h3, h4, h5, h6, h7, h8, hj, hi, U, A', η, hR⟩ :=
    h.exists_isConeRecut hA hH hC hθ F hε
  have S : IsCircleRecut A Z H b x F C.coneAngle a' a₁ b₁ b' t₁ t₂ j U A' η :=
    ⟨hA, h.mem_hyp, hH, h.mem_sing.1, hθ, h1, h2.1.trans h2.2, h3, h5, h6, by linarith, h7, by linarith, hj, hi,
      fun φ hφ' => hwid φ₀ φ hφ (by rw [abs_lt]; constructor <;> linarith [hφ'.1, hφ'.2, h2.1, h2.2])
        ((ConeRecut.pol_mem_bdPiece_iff F h.mem_hyp (by positivity) (by linarith) φ).2 rfl), hR⟩
  obtain ⟨E', D', q, hE', hP', hm', hf', -⟩ := S.exists_pair_of_strictMono hP hm hf
  have hD' : Function.Surjective D' := S.surjective_of_pair hP hD hE' hP'
  obtain ⟨c1, c2, c3, c4⟩ := recut_facts S hcpt hang
  have hlt : ((Subtype.val ⁻¹' H : Set U) ∩ A'.sing).ncard < n := by
    rw [← ncard_image_of_injective _ Subtype.val_injective, c3, ← hn]
    exact ncard_sdiff_singleton_lt_of_mem h.mem_sing (HypDegreeZero.finite_sing hA hcpt)
  obtain ⟨l, P, k1, k2, k3, k4⟩ := ih _ hlt hR.isSingularHSSurface S.mem_hypRegions c1 c2 hP' hm' hD' hf' rfl
  have hmem : ∀ y : M, y ∈ l.map Subtype.val ↔ y ∈ (H ∩ A.sing) \ {x} := fun y => by
    rw [← c3, ← k2, List.mem_map]; rfl
  refine ⟨x :: l.map Subtype.val, fun y => if h : y ∈ U ∧ y ≠ x then P ⟨y, h.1⟩ else q * GTilde.rot C.coneAngle * q⁻¹, ?_, ?_, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨fun hx => ((hmem x).1 hx).2 rfl, k1.map Subtype.val_injective⟩
  · ext y
    rw [mem_setOf, List.mem_cons, hmem]
    constructor
    · rintro (rfl | hy)
      · exact h.mem_sing
      · exact hy.1
    · intro hy
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy, hyx⟩
  · intro y hy L' _ C' hC'
    rcases List.mem_cons.1 hy with rfl | hy
    · simp only [ne_eq, not_true_eq_false, and_false, dite_false]
      rw [hC.coneAngle_eq hC' (hC.minkQ_lt_zero hC' (minkQ_lt_zero_of_mem_hypPiece ((HypFirstCone.exists_link hH h.mem_sing).2 L C hC)))]
      exact ⟨q, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
      have hzx : (z : M) ≠ x := fun e => ((hmem z).1 hy).2 e
      simp only [dif_pos (show (z : M) ∈ U ∧ (z : M) ≠ x from ⟨z.2, hzx⟩)]
      have hzs : z ∈ A'.sing := ((k2 ▸ hz : z ∈ (Subtype.val ⁻¹' H : Set U) ∩ A'.sing)).2
      exact k3 z hz L' C' ((c4 z hzs C').1 hC')
  · refine (eq_of_recut (f := f) (q := q) (θ := C.coneAngle) rfl).trans ?_
    rw [k4]
    have e1 : (l.map Subtype.val).map (fun y => if h : y ∈ U ∧ y ≠ x then P ⟨y, h.1⟩ else q * GTilde.rot C.coneAngle * q⁻¹) = l.map P := by
      rw [List.map_map]
      refine List.map_congr_left fun z hz => ?_
      have hzx : (z : M) ≠ x := fun e => ((hmem z).1 (List.mem_map_of_mem hz)).2 e
      simp only [Function.comp_apply, dif_pos (show (z : M) ∈ U ∧ (z : M) ≠ x from ⟨z.2, hzx⟩)]
    rw [List.map_cons, e1]
    simp only [ne_eq, not_true_eq_false, and_false, dite_false]
    exact (total_cons _ _).symm

section Disc

open GX.ScatterGlue
open GX.EndsProjective (HasHolonomy)

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {f : GTilde}

/-- The developing pair of the circle of light of a disc is a pair on the side of the disc. -/
theorem isHypSidePair_of_cov (h : IsLightDisc A H Z b) {E : ℝ → Z} {D : ℝ → ℝ} (hE : Cov A Z b E D) : IsHypSidePair A Z H b (fun s => (E s : M)) D := by
  have hc : Continuous fun s => (E s : M) := continuous_subtype_val.comp hE.cover.isCoveringMap.continuous
  refine ⟨hc, ?_, fun s t => ?_, hE.cont, fun a => ?_⟩
  · rw [show (fun s => (E s : M)) = Subtype.val ∘ E from rfl, range_comp, hE.cover.surjective.range_eq, image_univ, Subtype.range_coe]
  · rw [← Subtype.ext_iff]
    refine ⟨fun h => ?_, fun ⟨n, hn⟩ => ?_⟩
    · obtain ⟨n, hn⟩ := hE.cover.fiber s t h
      exact ⟨-n, by push_cast; linarith⟩
    · rw [show s = t + n by linarith]; exact hE.cover.add_int t n
  obtain ⟨W, hW, hZW, hWs, hWH, -⟩ := h.exists_collar
  obtain ⟨e, he, hae⟩ := A.exists_chart (h.regular _ (E a).2)
  obtain ⟨G, hG⟩ := hE.reads e he a hae
  have hcG : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
  have hGa : e (E a) = G • bdPt b (D a) := hG.self_of_nhds
  have ho : IsOpen (e '' (W ∩ e.source)) := e.isOpen_image_of_subset_source (hW.inter e.open_source) inter_subset_right
  set N : Set (HS 2) := (fun σ : HS 2 => G • σ) ⁻¹' (e '' (W ∩ e.source)) with hN
  have hNt : ∀ σ ∈ N, G • σ ∈ e.target ∧ e.symm (G • σ) ∈ W := by
    rintro σ ⟨y, ⟨h1, h2⟩, h3⟩
    have h3 : e y = G • σ := h3
    rw [← h3, e.left_inv h2]
    exact ⟨e.map_source h2, h1⟩
  have hhs : IsHSMap A N fun σ => e.symm (G • σ) := HypFirstCone.isHSMap_symm_smul he G fun σ hσ => (hNt σ hσ).1
  refine ⟨N, fun σ => e.symm (G • σ), ho.preimage hcG, ?_, hhs.1.mono inter_subset_left, fun σ hσ τ hτ hst => ?_, hhs.mono inter_subset_left, fun σ hσ => ?_, ?_⟩
  · show G • bdPt b (D a) ∈ e '' (W ∩ e.source)
    rw [← hGa]; exact mem_image_of_mem _ ⟨hZW (E a).2, hae⟩
  · exact MulAction.injective G (e.symm.injOn (hNt σ hσ.1).1 (hNt τ hτ.1).1 hst)
  · obtain ⟨h1, h2⟩ := hNt σ hσ.1
    refine hWH _ h2 b (Or.inl ⟨e, he, e.map_target h1, ?_⟩)
    rw [e.right_inv h1]; exact (HS.smul_mem_piece_iff G).2 hσ.2
  · filter_upwards [hG, hc.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hae)] with s h1 h2
    show e.symm (G • bdPt b (D s)) = E s
    rw [← h1, e.left_inv h2]

/-- A pair with a given lifted holonomy. -/
theorem exists_pair (h : IsLightDisc A H Z b) (hf : HasHolonomy A Z f) : ∃ (E : ℝ → Z) (D : ℝ → ℝ), Cov A Z b E D ∧ StrictMono D ∧ ∀ s, D (s + 1) = f (D s) := by
  letI := A.regChartedSpace
  haveI := A.hasGroupoid_reg
  obtain ⟨hC, E, D, h1, h2, h3, h4, h5⟩ := hf
  letI := hC.rp1ChartedSpace
  haveI := hC.rp1_hasGroupoid
  exact ⟨AnnulusFullTurn.regSetHomeo h.regular ∘ E, D, (cov_iff_isDev h).2 ⟨hC, h1, h2, h4⟩, h3, h5⟩

/-- **The momentum of a disc is the product of the momenta of its particles** (relation (N)). `H` is a disc with its circle of light `Z`, of lifted holonomy `f` without fixed point, `x < f x`; its
singular points are massive particles of angles `θ x ≤ 2π`. Then there is an order `x₁, …, x_a` of the particles and, for each, a lifted turn `P̃_x` of angle `θ x`, around a point of `ℍ²`, such that
`f = δ^{1−a} P̃_{x₁} ⋯ P̃_{x_a}`. The order and the points exist; the statement does not say which they are, nor that `P̃_x` is the holonomy of a loop around `x`: SCOPE (b). -/
theorem holonomy_eq_total (h : IsLightDisc A H Z b) (hf : HasHolonomy A Z f) (hlt : ∀ x, x < f x) {θ : M → ℝ}
    (hθ : ∀ x ∈ H ∩ A.sing, HasParticle A x (θ x) ∧ θ x ≤ 2 * Real.pi) :
    ∃ (l : List M) (P : M → GTilde) (p : M → Causal.Minkowski 2), l.Nodup ∧ {x | x ∈ l} = H ∩ A.sing ∧ (∀ x ∈ l, GX.Scatter.IsTurnLift (p x) (θ x) (P x)) ∧ f = total (l.map P) := by
  classical
  obtain ⟨E, D, hE, hm, hD⟩ := exists_pair h hf
  have hP := isHypSidePair_of_cov h hE
  have hang : AnglesLe A H := fun x hx => by
    obtain ⟨⟨L, i, C, h1, -, h3⟩, h4⟩ := hθ x hx
    exact ⟨L, i, C, h1, h3 ▸ h4⟩
  obtain ⟨l, P, h1, h2, h3, h4⟩ := product_aux b _ h.surface h.region h.compact hang hP hm (ConeRecutCircle.surjective_of_lt hP.contD hD hlt) hD rfl
  have h5 : ∀ x, ∃ p : Causal.Minkowski 2, x ∈ l → GX.Scatter.IsTurnLift p (θ x) (P x) := fun x => by
    by_cases hx : x ∈ l
    · obtain ⟨⟨L, i, C, k1, -, k3⟩, -⟩ := hθ x (h2 ▸ hx)
      obtain ⟨g, hg⟩ := h3 x hx L C k1
      exact ⟨_, fun _ => ⟨g, rfl, k3 ▸ hg⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose p hp using h5
  exact ⟨l, P, p, h1, h2, hp, h4⟩

/-- The same for an elliptic circle, or one whose holonomy is a power of `δ`. -/
theorem holonomy_eq_total_of_elliptic (h : IsLightDisc A H Z b) (hf : HasHolonomy A Z f) (he : GTilde.IsElliptic f ∨ GTilde.toPSL f = 1) {θ : M → ℝ}
    (hθ : ∀ x ∈ H ∩ A.sing, HasParticle A x (θ x) ∧ θ x ≤ 2 * Real.pi) :
    ∃ (l : List M) (P : M → GTilde) (p : M → Causal.Minkowski 2), l.Nodup ∧ {x | x ∈ l} = H ∩ A.sing ∧ (∀ x ∈ l, GX.Scatter.IsTurnLift (p x) (θ x) (P x)) ∧ f = total (l.map P) := by
  have h0 := angle_pos hf he
  obtain ⟨g, hg⟩ := GTilde.isRotLift_angle he
  refine holonomy_eq_total h hf (fun x => ?_) hθ
  rw [hg, GTilde.coe_mul_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
  conv_lhs => rw [← GTilde.apply_inv_apply g x]
  have : 0 < GTilde.angle f / (2 * Real.pi) := by positivity
  exact GTilde.strictMono g (by linarith)

/-- **A disc of massive particles whose circle has no fixed point is elliptic**: if the holonomy satisfies `x < f x`, there is at least one particle and the angles are in `]0, 2π[`, then `f` is elliptic of real angle in
`]0, 2π[`. So the holonomies `δ^k g`, `k ≥ 1`, `g` with a fixed point, do not occur. -/
theorem isSlow_of_lt (h : IsLightDisc A H Z b) (hf : HasHolonomy A Z f) (hlt : ∀ x, x < f x) (hne : (H ∩ A.sing).Nonempty) {θ : M → ℝ}
    (hθ : ∀ x ∈ H ∩ A.sing, HasParticle A x (θ x) ∧ 0 < θ x ∧ θ x < 2 * Real.pi) : GX.Scatter.IsSlow f := by
  obtain ⟨l, P, p, -, h2, h3, rfl⟩ := holonomy_eq_total h hf hlt fun x hx => ⟨(hθ x hx).1, (hθ x hx).2.2.le⟩
  have h4 : ∀ x ∈ l, x ∈ H ∩ A.sing := fun x hx => h2 ▸ hx
  refine GX.Scatter.isSlow_iff.2 fun y => ⟨hlt y, GX.Scatter.total_lt_delta ?_ (fun Q hQ z => ?_) y⟩
  · obtain ⟨x, hx⟩ := hne
    have : x ∈ l := by have := h2.symm ▸ hx; exact this
    intro h0
    rw [List.map_eq_nil_iff] at h0
    rw [h0] at this; exact List.not_mem_nil this
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hQ
    have h5 := hθ x (h4 x hx)
    exact (GX.Scatter.isSlow_iff.1 ((h3 x hx).isRotLift.isSlow h5.2.1 h5.2.2) z).2

end Disc

end GX.ScatterProduct
