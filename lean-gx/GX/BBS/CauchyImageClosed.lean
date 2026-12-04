import GX.BBS.CauchyConvex
import GX.BBS.ChronalNeighbours
import GX.BBS.AdSCoverStatic

/-!
# BBS § 6.5, the image of a Cauchy surface under a Cauchy embedding is a Cauchy surface of record, with no closedness, acausality or push-up hypothesis: an ordered inextensible extension of causal curves, and the closedness of an achronal Cauchy surface at points with chronal neighbours

Target `T-bbs-s6-image-cauchy` (`roadmap/roadmap.toml`; DEC-213, DEC-214, DEC-274 (a), DEC-278;
`papers/bbs/NOTES-3+1.md` N20 § 5, N21 § 1). Source `papers/bbs/legacy/labeled/colI_v1.tex`,
l.2586–2596. Imports the strict `GX.BBS.CauchyConvex`, `GX.BBS.ChronalNeighbours` and
`GX.BBS.AdSCoverStatic` (lean-causal's `Causal.CurvesExtendSecondCountable` and `Causal.AbstractDev`
through them; DEC-33: no `Causal.*` import). 0 `sorry`, standard axioms only.

* **`bbsrem:cauchy_embedding_image_cauchy`** — `colI_v1.tex:2586` — in the ruled reading DEC-278:
  `GX.SingularChartStructure.IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_isParticleStructure`
  (κ = −1, the target `N` Hausdorff and second countable, a particle structure, its Causality `D`
  causal): the image of every Cauchy surface of record of `M` is a Cauchy surface of record of `N`,
  every clause, with neither of the two hypotheses `GX.BBS.CauchyEmbedding` carried (closedness and
  the relational acausality of the image) and no push-up; for the printed class of targets
  `…_of_particleTargets`; the sentence after it, « we can define Cauchy embeddings without reference
  to the selected Cauchy surface », `…IsCauchyEmbeddingFor.of_isCauchySurfaceFor_of_isParticleStructure`.
  The every-κ form `…isCauchySurfaceFor_image_of_closure_subset` names the hypothesis that the
  points of the closure of the image lie in `D.Zminus ∩ D.Zplus` (DEC-278).

> If $i: M \to M'$ is a Cauchy embedding then the image $i(S')$ of any Cauchy surface $S'$ of $M$ is
> also a Cauchy surface in $M'$. […] It follows that the intersection $l \cap i(S')$ is non-empty and
> reduced to a single point: $i(S')$ is a Cauchy surface. (l.2587–2591)
>
> Therefore, we can define Cauchy embeddings without reference to the selected Cauchy surface $S$.
> (l.2593–2594)

## Main declarations

* § 1 **ordered inextensible extension** (`GX.exists_inextensible_monotone_of_t1_secondCountable`):
  on a T1, second countable space every causal curve `c` over an interval `I` is `γ ∘ φ` on `I`
  for an inextensible causal curve `γ` over `J` and a monotone `φ : I → J` with an order-connected
  image. lean-causal's `Causal.Causality.exists_inextensible_of_t1_secondCountable` gives only the
  image inclusion (lean-causal kb/0212); its proof is replayed keeping the reparametrisation.
* § 2 **closedness at points with chronal neighbours**
  (`GX.mem_of_mem_closure_of_isCauchySurface`,
  `GX.isClosed_of_isCauchySurface_of_chronalNeighbours`): `D` causal and causally arc-connected
  on a T1 second countable space, `S` achronal and a Cauchy surface; a point of
  `closure S ∩ D.Zminus ∩ D.Zplus` lies in `S`. No push-up.
* § 3 the remark, as above.
* § 4 instances: the hypothesis `hZ` at the flat sheet (`GX.sheetCausality_Zminus_inter_Zplus`);
  the every-κ form with neither carried hypothesis at the sheet's identity Cauchy embedding and at
  the slab `|t| < 1` in the sheet, a Cauchy embedding which is not onto
  (`GX.sheetStructure_cauchy_image_closed_instance`); the § 6 Causality of `ũAdS₃` is causal
  (`GX.adsParticleCausality_adsCover_isCausal`), and every hypothesis of the κ = −1 form holds at
  `ũAdS₃` at once (`GX.adsCover_cauchy_image_hypotheses`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `i : M → M'` a Cauchy embedding | ✓ `A.IsCauchyEmbeddingFor B C D i S` (DEC-273 (b)) |
| `S'` a Cauchy surface of `M` | ✓ `A.IsCauchySurfaceFor C S₂` |
| `M'` a singular AdS spacetime of § 6 | ✓ κ = −1, `B.IsParticleStructure` (DEC-278); the every-κ form names `closure (i '' S₂) ⊆ D.Zminus ∩ D.Zplus` |
| `M'` Hausdorff | ✓ `[T2Space N]` (automatic in the printed class, `particleTargets_t2Space`) |
| `M'` second countable | ⚠ strengthened, DEC-274 (a)'s convention, carried: it gives the inextensible extensions |
| `M'` causal (implicit in the paper's globally hyperbolic setting) | ⚠ carried `D.IsCausal`, as in `isCauchySurface_image` |
| conclusion « a Cauchy surface » | ✓ of record, `B.IsCauchySurfaceFor D (i '' S₂)`, every clause |

## SCOPE (disclosed)

* The proof is not the paper's: the clause « met exactly once » is `isCauchySurface_image`
  (lean-causal); closedness is § 2, through chronal neighbours (`IsParticleStructure.mem_Zminus_inter_Zplus`);
  the relational acausality is lean-causal's `IsCauchySurface.isAcausal` with arc-connectedness
  (`GX.SingularChartStructure.causallyArcConnected`) and the extension of curves on a T1 second
  countable space.
* Non-vacuity of the conclusion is shown at κ = 0 (the flat sheet and the slab, through the
  every-κ form). At κ = −1 every hypothesis on the target holds at `ũAdS₃`, but `ũAdS₃` has no
  Cauchy surface and no κ = −1 Cauchy surface of record exists yet in the library, so no κ = −1
  Cauchy embedding instantiates the marked form yet (as in `GX.BBS.CauchyEmbedding`'s SCOPE (b)).
  The follow-up is T-bbs-ads-domain-cauchy (the lean-causal Cauchy form of the slice `θ = 0`), then
  T-bbs-ads-cauchy-record.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `51cbb00`.
-/

noncomputable section

open Set Filter Topology Function

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ## 1. An ordered inextensible extension -/

/-- **Every causal curve lies on an inextensible one, in order** (T1, second countable): `c = γ ∘ φ`
on `I`, `γ` inextensible over `J`, `φ` monotone from `I` into `J` with an order-connected image. -/
theorem exists_inextensible_monotone_of_t1_secondCountable {M : Type*} [TopologicalSpace M]
    [T1Space M] [SecondCountableTopology M] {C : Causal.Causality M}
    {W : TopologicalSpace.Opens M} {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M) (φ : ℝ → ℝ), C.Inextensible W J γ ∧ MonotoneOn φ I ∧
      MapsTo φ I J ∧ (φ '' I).OrdConnected ∧ ∀ t ∈ I, γ (φ t) = c t := by
  obtain ⟨I₀, hI₀I, ρ, hne, ho, htf, hρm, hρmono, hρid, hρc, -⟩ :=
    Causal.exists_tailFree_retraction hc.nonempty hc.ordConnected
      (fun a ha b hb => Causal.CurveOn.continuousOn C.isRelFamily_le (hc.curve a ha b hb))
  let X : C.TailFreeCurve W :=
    ⟨(I₀, c), ⟨hne, ho, fun a ha b hb => hc.curve a (hI₀I ha) b (hI₀I hb)⟩, htf⟩
  obtain ⟨Z, f, hf, hZ⟩ := Causal.AbstractDev.exists_isMaximal_of_chainsInherit
    Causal.Causality.tailFreeMor_morphismsCompose Causal.Causality.tailFreeMor_chainsInherit X
  have hfmono : MonotoneOn (Causal.intervalMap f) I₀ :=
    (Causal.strictMonoOn_intervalMap hf.1).monotoneOn
  refine ⟨Z.1.1, Z.1.2, Causal.intervalMap f ∘ ρ,
    Causal.Causality.tailFreeMor_inextensible_of_isMaximal hZ, ?_, ?_, ?_, ?_⟩
  · intro s hs t ht hst
    exact hfmono (hρm hs) (hρm ht) (hρmono hs ht hst)
  · intro t ht
    exact Causal.mapsTo_intervalMap f (hρm ht)
  · have hρI : ρ '' I = I₀ := by
      refine Subset.antisymm (hρm.image_subset) fun t ht => ⟨t, hI₀I ht, hρid t ht⟩
    rw [image_comp, hρI, Causal.image_intervalMap]
    exact hf.2.1
  · intro t ht
    show Z.1.2 (Causal.intervalMap f (ρ t)) = c t
    rw [Causal.intervalMap_apply f (hρm ht), hf.2.2]
    exact hρc t ht

/-! ## 2. Closedness of an achronal Cauchy surface at points with chronal neighbours -/

section Closed

variable {N : Type*} [TopologicalSpace N] [T1Space N] [SecondCountableTopology N]
  {D : Causal.Causality N} {S : Set N}

/-- **A point of the closure of an achronal Cauchy surface with chronal neighbours lies on it**:
`D` causal and causally arc-connected, `S` achronal and a Cauchy surface, `p ∈ closure S` with
`p ∈ D.Zminus ∩ D.Zplus`. No push-up. -/
theorem mem_of_mem_closure_of_isCauchySurface (hcaus : D.IsCausal)
    (hconn : D.CausallyArcConnected) (hach : D.IsAchronal S) (hS : D.IsCauchySurface S) {p : N}
    (hp : p ∈ closure S) (hZ : p ∈ D.Zminus ∩ D.Zplus) : p ∈ S := by
  have hacaus : D.IsAcausal S := hS.isAcausal_of_t1_secondCountable hconn
  -- a point of `S` in every open set around `p`
  have hmeet : ∀ O : Set N, IsOpen O → p ∈ O → ∃ s ∈ S, s ∈ O := fun O hO hpO => by
    obtain ⟨s, hsO, hsS⟩ := mem_closure_iff.1 hp O hO hpO
    exact ⟨s, hsS, hsO⟩
  obtain ⟨a, ha, -⟩ := hZ.1 univ Filter.univ_mem
  obtain ⟨b, hb, -⟩ := hZ.2 univ Filter.univ_mem
  have hap : D.lt ⊤ a p := by simpa [Causal.Precausality.Iminus] using ha
  have hpb : D.lt ⊤ p b := by simpa [Causal.Precausality.Iplus] using hb
  obtain ⟨c₁, h₁, hc₁0, hc₁1⟩ := (hconn ⊤ le_rfl a p).2.1 hap
  obtain ⟨c₂, h₂, hc₂0, hc₂1⟩ := (hconn ⊤ le_rfl p b).2.1 hpb
  have h₂' : Causal.CurveOn D.lt ⊤ (fun t => c₂ (1 * t + (-1))) 1 2 :=
    Causal.CurveOn.comp_affine one_pos (by norm_num; exact h₂)
  set c : ℝ → N := fun t => if t ≤ 1 then c₁ t else c₂ (1 * t + (-1)) with hcdef
  have hc : Causal.CurveOn D.lt ⊤ c 0 2 :=
    Causal.CurveOn.concat D.isRelFamily_lt h₁ h₂' zero_le_one one_le_two
      (by norm_num; rw [hc₁1, hc₂0])
  have hc0 : c 0 = a := by simp [hcdef, hc₁0]
  have hc1 : c 1 = p := by simp [hcdef, hc₁1]
  have hc2 : c 2 = b := by norm_num [hcdef, hc₂1]
  have hcI : D.CausalCurveIn ⊤ (Icc 0 2) c :=
    (Causal.Causality.ChronalCurveOn.causalCurveOn hc).causalCurveIn_Icc (by norm_num)
  obtain ⟨J, γ, φ, hγ, -, hφm, hφo, hφc⟩ := exists_inextensible_monotone_of_t1_secondCountable hcI
  obtain ⟨_, ⟨⟨τ, hτ, rfl⟩, hqS⟩, -⟩ := hS J γ hγ
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
  have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
  have hγ0 : γ (φ 0) = a := (hφc 0 h0).trans hc0
  have hγ2 : γ (φ 2) = b := (hφc 2 h2).trans hc2
  rcases lt_or_ge τ (φ 0) with hτ0 | hτ0
  · -- `q ≤ a`
    have hqa : D.le ⊤ (γ τ) a := hγ0 ▸ hγ.1.le_of_le hτ (hφm h0) hτ0.le
    obtain ⟨s, hs, has⟩ := hmeet _ (D.isOpen_lt_right ⊤ a) hap
    have has' : D.lt ⊤ a s := has
    have hqs : γ τ = s := hacaus _ hqS _ hs (D.le_trans hqa (D.le_of_lt has'))
    have haq : a = γ τ := hcaus (hqs ▸ D.le_of_lt has') hqa
    rw [haq.trans hqs] at has'
    exact (hach _ hs _ hs has').elim
  rcases lt_or_ge (φ 2) τ with hτ2 | hτ2
  · -- `b ≤ q`
    have hbq : D.le ⊤ b (γ τ) := hγ2 ▸ hγ.1.le_of_le (hφm h2) hτ hτ2.le
    obtain ⟨s, hs, hsb⟩ := hmeet _ (D.isOpen_lt_left ⊤ b) hpb
    have hsb' : D.lt ⊤ s b := hsb
    have hsq : s = γ τ := hacaus _ hs _ hqS (D.le_trans (D.le_of_lt hsb') hbq)
    have hbq' : b = γ τ := hcaus hbq (hsq ▸ D.le_of_lt hsb')
    rw [← hsq.trans hbq'.symm] at hsb'
    exact (hach _ hs _ hs hsb').elim
  -- `q` on the chronal piece
  obtain ⟨t, ht, hφt⟩ : τ ∈ φ '' Icc 0 2 :=
    hφo.out ⟨0, h0, rfl⟩ ⟨2, h2, rfl⟩ ⟨hτ0, hτ2⟩
  have hq : γ τ = c t := hφt ▸ hφc t ht
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hqp : D.lt ⊤ (γ τ) p := by
      rw [hq, ← hc1]; exact Causal.CurveOn.rel_of_lt D.isRelFamily_lt hc ht.1 ht1 (by norm_num)
    obtain ⟨s, hs, hqs⟩ := hmeet _ (D.isOpen_lt_right ⊤ (γ τ)) hqp
    exact absurd hqs (hach _ hqS _ hs)
  · rw [← hc1, ← hq]; exact hqS
  · have hpq : D.lt ⊤ p (γ τ) := by
      rw [hq, ← hc1]; exact Causal.CurveOn.rel_of_lt D.isRelFamily_lt hc (by norm_num) ht1 ht.2
    obtain ⟨s, hs, hsq⟩ := hmeet _ (D.isOpen_lt_left ⊤ (γ τ)) hpq
    exact absurd hsq (hach _ hs _ hqS)

/-- **An achronal Cauchy surface is closed** when the points of its closure have chronal
neighbours. -/
theorem isClosed_of_isCauchySurface_of_chronalNeighbours (hcaus : D.IsCausal)
    (hconn : D.CausallyArcConnected)
    (hach : D.IsAchronal S) (hS : D.IsCauchySurface S)
    (hZ : closure S ⊆ D.Zminus ∩ D.Zplus) : IsClosed S :=
  closure_subset_iff_isClosed.1 fun _ hp =>
    mem_of_mem_closure_of_isCauchySurface hcaus hconn hach hS hp (hZ hp)

end Closed

/-! ## 3. The remark -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} {N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **`bbsrem:cauchy_embedding_image_cauchy`, every κ**: the image of every Cauchy surface of
record is one, when the target is Hausdorff and second countable, `D` causal, and the points of the
closure of the image have chronal neighbours (the hypothesis named by DEC-278). -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_closure_subset [T2Space N]
    [SecondCountableTopology N] {A : SingularKStructure κ M} {B : SingularKStructure κ N}
    {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D i S) (hcaus : D.IsCausal) {S₂ : Set M}
    (h₂ : A.IsCauchySurfaceFor C S₂) (hZ : closure (i '' S₂) ⊆ D.Zminus ∩ D.Zplus) :
    B.IsCauchySurfaceFor D (i '' S₂) := by
  have hcs := h.isCauchySurface_image hcaus h₂
  have hconn : D.CausallyArcConnected := causallyArcConnected h.2.2.1
  have hac : D.IsAcausal (i '' S₂) := hcs.isAcausal_of_t1_secondCountable hconn
  obtain ⟨⟨ψ, hs, hψi, hI⟩, -, hDS⟩ := id h
  have hsub : S₂ ⊆ ψ.source := by rw [hs]; exact subset_univ _
  have hach : D.IsAchronal (i '' S₂) := by
    rw [← hψi] at hac ⊢
    exact hI.isAchronal_image h₂.1 hDS.1 hcaus hsub h₂.2.2.2.2.1 hac
  exact h.isCauchySurfaceFor_image hcaus h₂
    (isClosed_of_isCauchySurface_of_chronalNeighbours hcaus hconn hach hcs hZ) hac

/-- **`bbsrem:cauchy_embedding_image_cauchy`** (DEC-278, marked): for a Cauchy embedding into a
Hausdorff, second countable particle structure at κ = −1 whose Causality is causal, the image of
every Cauchy surface of record of `M` is a Cauchy surface of record of `N`. -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_isParticleStructure [T2Space N]
    [SecondCountableTopology N] {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}
    {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D i S) (hB : B.IsParticleStructure) (hcaus : D.IsCausal)
    {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂) : B.IsCauchySurfaceFor D (i '' S₂) :=
  h.isCauchySurfaceFor_image_of_closure_subset hcaus h₂ fun y _ =>
    hB.mem_Zminus_inter_Zplus h.2.2.1 y

/-- The same for the printed class of targets (`particleTargets`, Hausdorff automatically). -/
theorem IsCauchyEmbeddingFor.isCauchySurfaceFor_image_of_particleTargets
    [SecondCountableTopology N] {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}
    {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D i S) (hP : particleTargets N B D) (hcaus : D.IsCausal)
    {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂) : B.IsCauchySurfaceFor D (i '' S₂) :=
  haveI := particleTargets_t2Space hP
  h.isCauchySurfaceFor_image_of_isParticleStructure hP.2 hcaus h₂

/-- **« We can define Cauchy embeddings without reference to the selected Cauchy surface »**
(l.2593–2594), κ = −1, DEC-278: a Cauchy embedding for `S` is one for every Cauchy surface `S₂`. -/
theorem IsCauchyEmbeddingFor.of_isCauchySurfaceFor_of_isParticleStructure [T2Space N]
    [SecondCountableTopology N] {A : SingularKStructure (-1) M} {B : SingularKStructure (-1) N}
    {C : Causal.Causality M} {D : Causal.Causality N} {i : M → N} {S : Set M}
    (h : A.IsCauchyEmbeddingFor B C D i S) (hB : B.IsParticleStructure) (hcaus : D.IsCausal)
    {S₂ : Set M} (h₂ : A.IsCauchySurfaceFor C S₂) : A.IsCauchyEmbeddingFor B C D i S₂ :=
  ⟨h.1, h₂, h.isCauchySurfaceFor_image_of_isParticleStructure hB hcaus h₂⟩

end SingularChartStructure

/-! ## 4. Instances -/

section Instance

open SingularChartStructure

/-- **The hypothesis `hZ` of the every-κ form at the flat sheet**: every point of `𝕄` has chronal
neighbours (`Causal.minkowski_Zminus`, `Causal.minkowski_Zplus`). -/
theorem sheetCausality_Zminus_inter_Zplus (T : Set 𝕄) :
    closure T ⊆ sheetCausality.Zminus ∩ sheetCausality.Zplus := by
  rw [sheetCausality_eq_minkowski, Causal.minkowski_Zminus, Causal.minkowski_Zplus, inter_univ]
  exact subset_univ _

/-- **Instance of `bbsrem:cauchy_embedding_image_cauchy` with neither hypothesis** (every-κ form,
κ = 0): the identity of the flat sheet marked by `t = 0`, and the inclusion of the slab
`|t| < 1` into the sheet (a Cauchy embedding which is not onto); the image of the slice is a
Cauchy surface of record, with no closedness or acausality supplied. -/
theorem sheetStructure_cauchy_image_closed_instance :
    sheetStructure.IsCauchySurfaceFor sheetCausality ((id : 𝕄 → 𝕄) '' {p : 𝕄 | p.1 = 0}) ∧
      sheetStructure.IsCauchySurfaceFor sheetCausality
        ((Subtype.val : slabOpens → 𝕄) '' slabSlice) := by
  have hcaus : sheetCausality.IsCausal := by
    rw [sheetCausality_eq_minkowski]; exact Causal.minkowski_isCausal
  exact ⟨sheetStructure_isCauchyEmbeddingFor_id.isCauchySurfaceFor_image_of_closure_subset hcaus
      sheetStructure_isCauchySurfaceFor_slice (sheetCausality_Zminus_inter_Zplus _),
    slab_isCauchyEmbeddingFor.isCauchySurfaceFor_image_of_closure_subset hcaus
      slabStructure_isCauchySurfaceFor_slice (sheetCausality_Zminus_inter_Zplus _)⟩

/-- **The § 6 Causality of `ũAdS₃` is causal**: it is `adsCoverCausality`, and `z ≤ w ≤ z` gives
`d(Y_z, Y_w) ≤ θ_w − θ_z` and `≤ θ_z − θ_w` (`adsCoverCausality_le_iff_adsSphDist`), so equal
angles and `d(Y_z, Y_w) = 0`. -/
theorem adsParticleCausality_adsCover_isCausal :
    (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).IsCausal := by
  have he : adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure =
      adsCoverCausality :=
    causality_eq_of_toPrecausality_eq (by rw [adsParticleCausality_toPrecausality]; rfl)
  rw [he]
  intro z w h1 h2
  have ha := (adsCoverCausality_le_iff_adsSphDist (U := ⊤) (fun _ _ _ => trivial)).1 h1
  have hb := (adsCoverCausality_le_iff_adsSphDist (U := ⊤) (fun _ _ _ => trivial)).1 h2
  rw [adsSphDist_comm] at hb
  have hn := adsSphDist_nonneg z w
  have hθ : z.angle = w.angle := by linarith
  have hd : adsSphDist z w = 0 := by linarith
  rw [AdSCover.ext_iff']
  refine ⟨hθ, ?_⟩
  have h0 : adsSphDist (AdSCover.mk 0 z.space : AdSCover 2) (AdSCover.mk 0 w.space) = 0 := hd
  exact (AdSHemi.adsSphDist_eq_zero_iff _ _).1 h0

/-- **The hypotheses of the κ = −1 form at `ũAdS₃`** (`adsCoverStructure`, with its § 6
Causality), all at once: Hausdorff, second countable, a particle structure, the Causality causal,
a member of the printed class of targets, and every point with chronal neighbours. -/
theorem adsCover_cauchy_image_hypotheses :
    T2Space (AdSCover 2) ∧ SecondCountableTopology (AdSCover 2) ∧
      adsCoverStructure.IsParticleStructure ∧
      (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).IsCausal ∧
      particleTargets (AdSCover 2) adsCoverStructure
        (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure) ∧
      ∀ z : AdSCover 2,
        z ∈ (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).Zminus ∩
          (adsCoverStructure.adsParticleCausality adsCoverStructure_isParticleStructure).Zplus :=
  ⟨inferInstance, inferInstanceAs (SecondCountableTopology (ℝ × EuclideanSpace ℝ (Fin 2))),
    adsCoverStructure_isParticleStructure, adsParticleCausality_adsCover_isCausal,
    adsCoverStructure_particleTargets _, adsCover_mem_Zminus_inter_Zplus⟩

end Instance

end GX
