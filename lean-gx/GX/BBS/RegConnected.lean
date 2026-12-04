import GX.BBS.ParticleStructure
import GX.BBS.FutPastLine

/-!
# BBS § 6.5, the connectedness lemma behind `bbslem:coincide`: a singular-line point read at the vertex of some `e(𝔢(L))` has arbitrarily small open neighbourhoods whose regular part is connected and non-empty (every link type, every κ); hence every singular point of a particle structure does

Target `T-bbs-s6-regconnected` (`roadmap/roadmap.toml`; research target, kind `research`, no
label of its own: it serves `bbslem:coincide`; DEC-213, DEC-214; `papers/bbs/NOTES-3+1.md` N18 § 4,
N19 § 3). Source `papers/bbs/legacy/labeled/colI_v1.tex`, the proof of `bbslem:coincide`
(l.2598–2618), whose step at a singular point uses « a finite number of singular lines »
(l.2611). Imports the strict `GX.BBS.ParticleStructure` and `GX.BBS.FutPastLine` only (DEC-33: no
`Causal.*` import). **0 `sorry`**, standard axioms only.

No label is marked: the statement is a topological lemma the printed proof does not state (N18 § 4:
« every singular point of a particle structure has arbitrarily small neighbourhoods with connected
regular part »), which replaces the finiteness of the singular lines in step (b) of the proof.

## Main declarations

* § 1 the regular part of a bi-suspension is connected: `GX.BiSusp.isConnected_compl_poles`
  (`S` connected and non-empty; `(poles S)ᶜ` is the image of `S × ]0, π[`), and
  `GX.GammaLinkCircle.isConnected_compl_poles` (`L` a circle).
* § 2 in the model `e(𝔢(L))`, every κ: `GX.GammaLinkCircle.DevData.ball_diff_sing`
  (`ball ε ∖ sing = suspCone (poles L)ᶜ ∩ ball ε`), `…isConnected_ball_diff_sing`, and the vertex
  basis `…exists_isConnected_reg_subset_of_mem_O`.
* § 3 the transport, every `(G, X)`: `GX.SingularChartStructure.IsIso.exists_isConnected_reg_subset`
  — an isomorphism `φ` of singular `(G, X)`-structures carries the property « arbitrarily small open
  neighbourhoods with connected regular part » from `φ x` back to `x`.
* § 4 the lemma of record, every κ, every link type:
  `GX.SingularChartStructure.IsSingLinePointVia.exists_isConnected_reg_subset`,
  `…IsSingLinePointVia.hasBasis_isConnected_reg`, `…IsSingLinePoint.exists_isConnected_reg_subset`,
  and the corollary `GX.SingularChartStructure.IsParticleStructure.exists_isConnected_reg_nhds`
  (every singular point of a particle structure).
* § 5 instance: `GX.exists_isParticleStructure_isConnected_reg` — the elliptic suspension of cone
  angle `π` (`GX.exists_isMassiveParticleStructure`), every κ: a particle structure with a singular
  point, at which every neighbourhood contains an open one with connected, non-empty regular part.

## Hypothesis checklist

| N18 § 4 / target | here |
|---|---|
| « singular point of a particle structure » | ✓ `IsParticleStructure` (every κ); generalised to every point read at the vertex of some `e(𝔢(L))`, `IsSingLinePointVia x Δ`, of any link type (time-like, light-like, space-like) |
| « arbitrarily small neighbourhoods » | ✓ every neighbourhood `N` of `x` contains an open `V ∋ x`; equivalently a basis of `𝓝 x` (`hasBasis_isConnected_reg`) |
| « with connected regular part » | ✓ `IsConnected (V \ A.sing)`, which includes non-emptiness |

## SCOPE (disclosed)

* **(a)** Only the connectedness lemma; step (b) of `bbslem:coincide` and the lemma itself are
  T-bbs-s6-coincide.
* **(b)** No reading: the statement is topological and holds for every link type and every κ.
-/

noncomputable section

open Set Filter Topology NNReal

namespace GX

/-! ## 1. The regular part of a bi-suspension is connected -/

namespace BiSusp

variable {S : Type*} [TopologicalSpace S]

/-- **The complement of the poles of `BiSusp S` is connected** when `S` is connected and
non-empty: it is the image of `S × ]0, π[`. -/
theorem isConnected_compl_poles [ConnectedSpace S] :
    IsConnected ((poles S)ᶜ : Set (BiSusp S)) := by
  set f : S × ℝ → BiSusp S := fun q => mk q.1 (projIcc 0 Real.pi Real.pi_pos.le q.2) with hf
  have hfc : Continuous f :=
    continuous_mk'.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))
  have hD : IsConnected ((univ : Set S) ×ˢ Ioo 0 Real.pi) :=
    isConnected_univ.prod (isConnected_Ioo Real.pi_pos)
  have e : ((poles S)ᶜ : Set (BiSusp S)) = f '' ((univ : Set S) ×ˢ Ioo 0 Real.pi) := by
    ext x
    obtain ⟨σ, t, rfl⟩ := mk_surjective x
    rw [mem_compl_iff, notMem_poles_iff, ht_mk]
    constructor
    · rintro ⟨h0, hπ⟩
      refine ⟨(σ, t), ⟨mem_univ _, h0, hπ⟩, ?_⟩
      simp only [hf, projIcc_val]
    · rintro ⟨⟨σ', t'⟩, ⟨-, h0, hπ⟩, he⟩
      have := congrArg ht he
      simp only [hf, ht_mk, projIcc_of_mem Real.pi_pos.le (Ioo_subset_Icc_self ⟨h0, hπ⟩)] at this
      rw [← this]
      exact ⟨h0, hπ⟩
  rw [e]
  exact hD.image _ hfc.continuousOn

end BiSusp

/-- **The regular part of `𝔢(L)` is connected** (`L` a circle). -/
theorem GammaLinkCircle.isConnected_compl_poles {L : Type} [TopologicalSpace L]
    (C : GammaLinkCircle L) : IsConnected ((BiSusp.poles L)ᶜ : Set (BiSusp L)) := by
  haveI : ConnectedSpace L :=
    (Classical.choice C.isCircle).symm.surjective.connectedSpace
      (Classical.choice C.isCircle).symm.continuous
  exact BiSusp.isConnected_compl_poles

/-! ## 2. In the model `e(𝔢(L))` -/

namespace GammaLinkCircle.DevData

variable {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData)

/-- **The regular part of a ball around the vertex** is the cone over the regular part of `𝔢(L)`,
cut at radius `ε`. -/
theorem ball_diff_sing (κ : ℝ) (ε : ℝ≥0) :
    Susp.ball ε \ (Δ.liftedSusp.kSuspStructure κ).sing =
      suspCone ((BiSusp.poles L)ᶜ) ∩ Susp.ball ε := by
  ext z
  obtain ⟨⟨y, r⟩, rfl⟩ := Susp.mk_surjective z
  rw [Δ.sing_eq κ]
  rcases eq_zero_or_pos r with hr | hr
  · subst hr
    have hO : Susp.mk (y, (0 : ℝ≥0)) ∈ (Susp.O : Set (Susp (BiSusp L))) := Susp.mk_mem_O.2 rfl
    constructor
    · rintro ⟨-, h⟩
      exact absurd (Or.inl hO) h
    · rintro ⟨h, -⟩
      exact absurd h (notMem_suspCone_of_mem_O hO)
  · have hO : Susp.mk (y, r) ∉ (Susp.O : Set (Susp (BiSusp L))) := fun h =>
      hr.ne' (Susp.mk_mem_O.1 h)
    have hP : Susp.mk (y, r) ∈ Susp.mk '' (BiSusp.poles L ×ˢ (univ : Set ℝ≥0)) ↔
        y ∈ BiSusp.poles L := by
      constructor
      · rintro ⟨q, ⟨hq, -⟩, he⟩
        rw [← Susp.eq_of_mk_eq_of_pos he.symm hr] at hq
        exact hq
      · exact fun h => ⟨(y, r), ⟨h, mem_univ _⟩, rfl⟩
    rw [Set.mem_sdiff, mem_union, mem_inter_iff, mem_suspCone_mk_iff hr, hP, mem_compl_iff]
    tauto

theorem isConnected_ball_diff_sing (κ : ℝ) {ε : ℝ≥0} (hε : 0 < ε) :
    IsConnected (Susp.ball ε \ (Δ.liftedSusp.kSuspStructure κ).sing) := by
  rw [Δ.ball_diff_sing κ ε]
  exact isConnected_suspCone_ball C.isConnected_compl_poles hε

/-- **At the vertex of `e(𝔢(L))`**, every neighbourhood contains an open one whose regular part is
connected (a ball). -/
theorem exists_isConnected_reg_subset_of_mem_O (κ : ℝ) {z : Susp (BiSusp L)}
    (hz : z ∈ (Susp.O : Set (Susp (BiSusp L)))) {W : Set (Susp (BiSusp L))} (hW : W ∈ 𝓝 z) :
    ∃ V ⊆ W, IsOpen V ∧ z ∈ V ∧ IsConnected (V \ (Δ.liftedSusp.kSuspStructure κ).sing) := by
  obtain ⟨ε, hε, hεW⟩ := (Susp.hasBasis_nhds_O hz).mem_iff.1 hW
  exact ⟨Susp.ball ε, hεW, Susp.isOpen_ball ε, Susp.O_subset_ball hε hz,
    Δ.isConnected_ball_diff_sing κ hε⟩

end GammaLinkCircle.DevData

/-! ## 3. Transport through an isomorphism -/

namespace SingularChartStructure

variable {G : Type*} {X : Type*} [Group G] [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]

/-- **Isomorphisms carry « arbitrarily small open neighbourhoods with connected regular part »**
from `φ x` back to `x` (every `(G, X)`): only the clause `φ x ∈ B.sing ↔ x ∈ A.sing` of `IsIso`
is used. -/
theorem IsIso.exists_isConnected_reg_subset {A : SingularChartStructure G X M}
    {B : SingularChartStructure G X N} {φ : OpenPartialHomeomorph M N} (hφ : A.IsIso B φ)
    {x : M} (hx : x ∈ φ.source)
    (hB : ∀ W ∈ 𝓝 (φ x), ∃ V ⊆ W, IsOpen V ∧ φ x ∈ V ∧ IsConnected (V \ B.sing))
    {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  have hxt : φ x ∈ φ.target := φ.map_source hx
  have hW : φ.target ∩ φ.symm ⁻¹' U ∈ 𝓝 (φ x) :=
    inter_mem (φ.open_target.mem_nhds hxt)
      ((φ.continuousAt_symm hxt).preimage_mem_nhds (by rwa [φ.left_inv hx]))
  obtain ⟨V, hVW, hVo, hxV, hVc⟩ := hB _ hW
  refine ⟨φ.source ∩ φ ⁻¹' V, ?_, φ.isOpen_inter_preimage hVo, ⟨hx, hxV⟩, ?_⟩
  · rintro y ⟨hy, hyV⟩
    have := (hVW hyV).2
    rwa [mem_preimage, φ.left_inv hy] at this
  · have e : (φ.source ∩ φ ⁻¹' V) \ A.sing = φ.symm '' (V \ B.sing) := by
      ext y
      constructor
      · rintro ⟨⟨hy, hyV⟩, hys⟩
        exact ⟨φ y, ⟨hyV, fun h => hys ((hφ.1 y hy).1 h)⟩, φ.left_inv hy⟩
      · rintro ⟨z, ⟨hzV, hzs⟩, rfl⟩
        have hzt : z ∈ φ.target := (hVW hzV).1
        refine ⟨⟨φ.map_target hzt, ?_⟩, fun h => hzs ?_⟩
        · rw [mem_preimage, φ.right_inv hzt]
          exact hzV
        · have := (hφ.1 _ (φ.map_target hzt)).2 h
          rwa [φ.right_inv hzt] at this
    rw [e]
    exact hVc.image _ (φ.continuousOn_symm.mono fun z hz => (hVW hz.1).1)

end SingularChartStructure

/-! ## 4. The lemma of record -/

namespace SingularChartStructure

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M} {x : M}

/-- **A point read at the vertex of some `e(𝔢(L))` has arbitrarily small open neighbourhoods with
connected, non-empty regular part** (every κ, every link type; N18 § 4, N19 § 3). -/
theorem IsSingLinePointVia.exists_isConnected_reg_subset {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  obtain ⟨φ, hx, hO, hiso⟩ := h
  exact hiso.exists_isConnected_reg_subset hx
    (fun W hW => Δ.exists_isConnected_reg_subset_of_mem_O κ hO hW) hU

/-- The same as a basis of `𝓝 x`. -/
theorem IsSingLinePointVia.hasBasis_isConnected_reg {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) :
    (𝓝 x).HasBasis (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing)) id := by
  refine ⟨fun t => ⟨fun ht => ?_, fun ⟨V, ⟨hVo, hxV, _⟩, hVt⟩ =>
    mem_of_superset (hVo.mem_nhds hxV) hVt⟩⟩
  obtain ⟨V, hVt, hVo, hxV, hVc⟩ := h.exists_isConnected_reg_subset ht
  exact ⟨V, ⟨hVo, hxV, hVc⟩, hVt⟩

/-- **Every singular-line point** (`bbsdef:singline`) has arbitrarily small open neighbourhoods with
connected regular part. -/
theorem IsSingLinePoint.exists_isConnected_reg_subset (h : A.IsSingLinePoint x) {U : Set M}
    (hU : U ∈ 𝓝 x) : ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  obtain ⟨-, L, _, C, Δ, h⟩ := h
  exact h.exists_isConnected_reg_subset hU

/-- **Every singular point of a particle structure has arbitrarily small open neighbourhoods with
connected, non-empty regular part** (N18 § 4). -/
theorem IsParticleStructure.exists_isConnected_reg_nhds (hA : A.IsParticleStructure)
    (hx : x ∈ A.sing) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by
  exact (hA.isSingLinePoint hx).exists_isConnected_reg_subset hU

end SingularChartStructure

/-! ## 5. Instance -/

/-- **Instance**, every κ: the elliptic suspension of cone angle `π` is a particle structure with a
singular point `x`, and every neighbourhood of `x` contains an open one whose regular part is
connected and non-empty. -/
theorem exists_isParticleStructure_isConnected_reg :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
      ∀ κ : ℝ, (Δ.liftedSusp.kSuspStructure κ).IsParticleStructure ∧
        ∃ x ∈ (Δ.liftedSusp.kSuspStructure κ).sing, ∀ U ∈ 𝓝 x,
          ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧
            IsConnected (V \ (Δ.liftedSusp.kSuspStructure κ).sing) := by
  obtain ⟨L, _, C, Δ, -, h⟩ := exists_isMassiveParticleStructure
  refine ⟨L, inferInstance, C, Δ, fun κ => ⟨(h κ).1.isParticleStructure, ?_⟩⟩
  obtain ⟨x, hx⟩ := (h κ).2
  exact ⟨x, hx, fun U hU => (h κ).1.isParticleStructure.exists_isConnected_reg_nhds hx hU⟩

end GX
