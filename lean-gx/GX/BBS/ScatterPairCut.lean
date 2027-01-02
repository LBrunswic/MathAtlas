import GX.BBS.ScatterProduct

/-!
# Two discs cut in the same way

First of three files for the target `T-gx-scatter-pair-double` (`roadmap/roadmap.toml`): this one, `GX.BBS.ScatterPairLeast`, `GX.BBS.ScatterPairDouble`, which has the theorems and the scope. Source:
`lectures/particles/audit/dossier-5-scattering.md`, § 4.1, § 4.2 and § 10, F7. No ledger label is claimed. 0 `sorry`.

> Every disc with two particles is the double of 4.1. […] by the re-cut at a cone point, `GX.HypDegreeZero`, `HSConeRecutCircle`. (dossier 5, F7)

## Main declarations (namespace `GX.ScatterPair`)

* `IsWidening`, `exists_isConeRecut_widen`, `exists_pair_recut`: the re-cut of `GX.ConeRecut` and its effect on the development of the circle, **with a given widening** and with the values of the new development. The proofs are
  those of `GX.ConeRecut.exists_isConeRecut_of_ray` and `GX.ConeRecutCircle.IsCircleRecut.exists_pair_of_strictMono`, where the widening is chosen inside the proof. Two discs must be cut in the same way.
* `ctr`, `IsPolar`: the point of `ℍ²` under a position `X`, the angles at `X` on the circle of light; `IsPolar.isTurnLift`: the turn made by the cut is the lifted turn around `X`.
* `IsRay A H Z b E D v X x j`: **the particle `x` is seen from the photon `E v`, at the position `X`**. `IsFirst`: it is the first one seen from there. `exists_first`: there is one.
* `IsRay.exists_cut`: the cut along a ray, for all small parameters.
* `IsSame`: a homeomorphism of the closed discs, isomorphism inside, which sends the photon developed at `y` to the photon developed at `y`. `IsSame.up`: if two discs are the same after one and the same cut, they are the same.
* `IsDevDisc`: a disc with the development of its circle, increasing and onto. `same_of_regular`, `same_of_one`, `same_of_two`: two discs without particle; with one particle of the same angle and the same holonomy; with two
  particles of the same angles and the same holonomy, **one of which is seen along the same ray**, are the same.

## SCOPE (disclosed)

* **(a)** Both signs `b`; angles at most `2π` at the particle which is cut, less than `2π` at the last one. The circle is such that its development is onto.
* **(b)** `same_of_two` has the common ray as a hypothesis. It is found in `GX.BBS.ScatterPairLeast`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; builds on `GX.BBS.ScatterProduct` and the strict `GX.BBS.HSConeRecutCircle`, `GX.BBS.HSHypFirstCone`.
-/

noncomputable section

open Set Filter Topology

namespace GX.ScatterPair

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt)
open GX.ConeRecut

/-! ## 1. The re-cut with a given widening -/

section Recut

local notation "𝕄" => Causal.Minkowski 2

variable {M : Type*} [TopologicalSpace M] {X : HS 2} {A : SingularHSStructure M} {x : M} {L : Type} [TopologicalSpace L] {C : GammaLinkCircle L}

/-- `H` widens `[a, b]` by `2π − θ`: what `GX.ConeRecut.exists_widen` gives. -/
structure IsWidening (θ a b : ℝ) (H : ℝ ≃ₜ ℝ) : Prop where
  mono : StrictMono H
  period : ∀ (u : ℝ) (n : ℤ), H (u + n * θ) = H u + n * (2 * Real.pi)
  before : ∀ u ∈ Icc (b - θ) a, H u = u
  after : ∀ u ∈ Icc b (a + θ), H u = u + (2 * Real.pi - θ)

/-- **The re-cut of a cone point with a given widening `H`**. The proof is the one of `GX.ConeRecut.exists_isConeRecut_of_ray`, where the widening is chosen in the proof; here two discs have to be cut in
the same way. -/
theorem exists_isConeRecut_widen (hA : IsSingularHSSurface M A) (hx : A.IsApexLink x C) {b₀ : Bool}
    (hC : C.pt ∈ HS.piece 2 (hypPiece b₀)) (hθ : C.coneAngle ≤ 2 * Real.pi)
    (hX : X ∈ HS.piece 2 (hypPiece b₀)) (F : TFrame X) {a' a b b' : ℝ} (ha : a' < a) (hab : a < b)
    (hb : b < b') (hα : b' - a' < C.coneAngle) {t₁ t₂ : ℝ} (h0 : 0 < t₁) (h12 : t₁ < t₂)
    (h2 : t₂ < Real.pi) {j : HS 2 → M} (hj : IsHSMap A (sector F (Ioo a' b') t₂) j)
    (hinj : InjOn j (sector F (Ioo a' b') t₂)) {φ₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo a' b')
    (hlim : Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x)) {H : ℝ ≃ₜ ℝ} (hW : IsWidening C.coneAngle a b H) :
    ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U),
      IsConeRecut A x F C.coneAngle a' a b b' t₁ j U A' H := by
  haveI := hA.1.t2Space
  obtain ⟨δ, Q, hQ⟩ := exists_conePolar hx hC hX F
  set θ := C.coneAngle with hθdef
  set J : ℝ × ℝ → M := fun v => j (pol F v) with hJdef
  have hSo : IsOpen (sector F (Ioo a' b') t₂) := isOpen_sector F isOpen_Ioo h2.le
  have hJ : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', Reads A F J v := fun v hv =>
    reads_of_isHSMap hj hSo (mem_image_of_mem _ hv)
  have hpi : InjOn (pol F) (Ioo 0 t₂ ×ˢ Ioo a' b') := injOn_pol F h2.le (fun φ h φ' h' => by
    rw [abs_lt]; constructor <;> linarith [h.1, h.2, h'.1, h'.2])
  have hJi : InjOn J (Ioo 0 t₂ ×ˢ Ioo a' b') := fun v hv w hw h =>
    hpi hv hw (hinj (mem_image_of_mem _ hv) (mem_image_of_mem _ hw) h)
  set t₀ := min δ t₁
  have ht₀ : 0 < t₀ := lt_min hQ.δ_pos h0
  have hWs : Ioo 0 t₀ ×ˢ Ioo a' b' ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' :=
    prod_mono (Ioo_subset_Ioo_right ((min_le_right _ _).trans h12.le)) le_rfl
  -- `j` is radial near `X`
  obtain ⟨c, hc⟩ := hQ.radial (W := Ioo 0 t₀ ×ˢ Ioo a' b') (isPreconnected_Ioo.prod isPreconnected_Ioo)
    (fun v hv => ⟨hv.1.1, hv.1.2.trans_le (min_le_left _ _)⟩) (fun v hv => hJ v (hWs hv))
    (w := fun s => ((1 - s) * (t₀ / 2), φ₀)) (by fun_prop)
    (fun s hs => ⟨⟨mul_pos (by linarith [hs.2]) (half_pos ht₀), by nlinarith [hs.1, hs.2]⟩, hφ₀⟩)
    (by
      have : Tendsto (fun s : ℝ => (1 - s) * (t₀ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (t₀ / 2))) :=
        Continuous.tendsto (by fun_prop) 1
      rw [sub_self, zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds)
    (by
      refine hlim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have : Tendsto (fun s : ℝ => (1 - s) * (t₀ / 2)) (𝓝 1) (𝓝 ((1 - 1) * (t₀ / 2))) :=
          Continuous.tendsto (by fun_prop) 1
        rw [sub_self, zero_mul] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact mul_pos (sub_pos.2 hs) (half_pos ht₀))
  obtain ⟨hHm, hHn, hH1, hH2⟩ := hW
  obtain ⟨hF0c, hKc, B, Ψ, Θ, hBs, hBA, hΨB, hΨs, hΨt, hΨ, hΘB, hxΘ, hΘx⟩ :=
    exists_recut hQ ha hab hb hα h0 h12 h2 hJ hJi ht₀ (min_le_right _ _) (min_le_left _ _)
      (fun v hv => (hc v hv).self_of_nhds) hHn hH2
  have him : ∀ S : Set (ℝ × ℝ), J '' S = j '' (pol F '' S) := fun S => by rw [image_image]
  have hD1 : Ioo 0 t₁ ×ˢ Ioo a' b' ⊆ Ioo 0 t₂ ×ˢ Ioo a' b' :=
    prod_mono (Ioo_subset_Ioo_right h12.le) le_rfl
  have hIcc : Icc a b ⊆ Ioo a' b' := Icc_subset_Ioo ha hb
  set K : Set M := J '' ({t₁} ×ˢ Icc a b) with hK
  set F0 : Set M := insert x (J '' (Ioc 0 t₁ ×ˢ Icc a b)) with hF0
  have hKF : K ⊆ F0 := by
    rintro _ ⟨v, hv, rfl⟩
    refine Or.inr ⟨v, ⟨?_, hv.2⟩, rfl⟩
    rw [mem_singleton_iff.1 hv.1]; exact ⟨h0, le_rfl⟩
  have hDK : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', v.1 ≠ t₁ → J v ∉ K := by
    rintro v hv hne ⟨w, hw, h⟩
    have hw1 := mem_singleton_iff.1 hw.1
    exact hne (by rw [← hJi ⟨by rw [hw1]; exact ⟨h0, h12⟩, hIcc hw.2⟩ hv h, hw1])
  have hregJ : ∀ v ∈ Ioo 0 t₂ ×ˢ Ioo a' b', J v ∉ A.sing := fun v hv => (hJ v hv).reg
  have hxK : x ∉ K := by
    rintro ⟨w, hw, h⟩
    refine hregJ w ⟨?_, hIcc hw.2⟩ (h ▸ hQ.mem_sing)
    rw [mem_singleton_iff.1 hw.1]; exact ⟨h0, h12⟩
  let U : TopologicalSpace.Opens M := ⟨Kᶜ, hKc.isClosed.isOpen_compl⟩
  have hU : Nonempty U := ⟨⟨x, hxK⟩⟩
  set A' := B.restrictTo U with hA'
  have hA's : A'.sing = Subtype.val ⁻¹' (A.sing \ {x}) := by
    show Subtype.val ⁻¹' B.sing = _
    rw [hBs]
    ext z
    exact ⟨fun h => h.resolve_right z.2, Or.inl⟩
  -- the identity off the closed sector
  set ι := U.openPartialHomeomorphSubtypeCoe hU
  have hιs : ι.source = univ := U.openPartialHomeomorphSubtypeCoe_source hU
  have hB : B.IsIso A ((OpenPartialHomeomorph.refl M).restrOpen F0ᶜ hF0c.isOpen_compl) := by
    refine ⟨fun m hm => ?_, fun m hm hms e he hme e' he' hme' => ?_⟩
    · have hmF : m ∉ F0 := hm.2
      show m ∈ A.sing ↔ m ∈ B.sing
      rw [hBs]
      exact ⟨fun h => Or.inl ⟨h, fun hx => hmF (Or.inl hx)⟩,
        fun h => h.elim (fun h => h.1) fun h => absurd (hKF h) hmF⟩
    · obtain ⟨g, hg⟩ := hBA m hm.2 e he hme e' he' hme'
      exact ⟨g⁻¹, hg.mono fun y hy => by rw [hy, inv_smul_smul]; rfl⟩
  set ψ := ι.trans ((OpenPartialHomeomorph.refl M).restrOpen F0ᶜ hF0c.isOpen_compl) with hψdef
  have hψ : A'.IsIso A ψ := (B.isIso_restrictTo U hU).trans hB
  have hψs : ∀ z : U, z ∈ ψ.source ↔ (z : M) ∉ F0 := fun z => by
    rw [hψdef, OpenPartialHomeomorph.trans_source, hιs, univ_inter]
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  have hψe : ∀ z : U, ψ z = z := fun _ => rfl
  -- the new charts on `U`
  set Ψ' := Ψ.subtypeRestr hU
  have hΨ'B : Ψ' ∈ A'.atlas := ⟨Ψ, hΨB, hU, rfl⟩
  have hΘ'B : Θ.subtypeRestr hU ∈ A'.atlas := ⟨Θ, hΘB, hU, rfl⟩
  have hΨ's : Ψ'.source = Subtype.val ⁻¹' (J '' (Ioo 0 t₁ ×ˢ Ioo a' b')) := by
    rw [OpenPartialHomeomorph.subtypeRestr_source, hΨs]
  have hhI : H '' Ioo a' b' = Ioo a' (b' + (2 * Real.pi - θ)) := by
    have h1 : H a' = a' := hH1 a' ⟨by linarith, ha.le⟩
    have h3 : H b' = b' + (2 * Real.pi - θ) := hH2 b' ⟨hb.le, by linarith⟩
    rw [← h3]; nth_rw 2 [← h1]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨hHm hu.1, hHm hu.2⟩
    · intro hy
      refine ⟨H.symm y, ⟨?_, ?_⟩, H.apply_symm_apply y⟩
      · rw [← hHm.lt_iff_lt, H.apply_symm_apply]; exact hy.1
      · rw [← hHm.lt_iff_lt, H.apply_symm_apply]; exact hy.2
  -- membership in the parts
  have hxsing : x ∈ A.sing := hQ.mem_sing
  have hxU : (⟨x, hxK⟩ : U) ∈ A'.hypPart b₀ := by
    refine Or.inl ⟨_, hΘ'B, by rw [OpenPartialHomeomorph.subtypeRestr_source]; exact hxΘ, ?_⟩
    show Θ x ∈ _
    rw [hΘx]; exact hX
  have hxA : x ∈ A.hypPart b₀ := Or.inr ⟨L, inferInstance, C, hx, hC⟩
  have hpieces : ∀ z : U, (z : M) ≠ x → ∀ P,
      (z ∈ A'.regPiece P ↔ (z : M) ∈ A.regPiece P) ∧
      (z ∈ A'.singPiece P ↔ (z : M) ∈ A.singPiece P) := by
    intro z hzx P
    by_cases hzF : (z : M) ∈ F0
    · obtain ⟨v, hv, hvz⟩ := hzF.resolve_left hzx
      have hv2 : v ∈ Ioo 0 t₂ ×ˢ Ioo a' b' := ⟨⟨hv.1.1, hv.1.2.trans_lt h12⟩, hIcc hv.2⟩
      have hv1 : v ∈ Ioo 0 t₁ ×ˢ Ioo a' b' := ⟨⟨hv.1.1, lt_of_le_of_ne hv.1.2 fun h =>
        z.2 (by rw [← hvz]; exact ⟨v, ⟨h, hv.2⟩, rfl⟩)⟩, hIcc hv.2⟩
      have hzs : (z : M) ∉ A.sing := hvz ▸ hregJ v hv2
      have hzs' : z ∉ A'.sing := by rw [hA's]; exact fun h => hzs h.1
      refine ⟨?_, iff_of_false (fun h => hzs' (A'.singPiece_subset_sing P h))
        fun h => hzs (A.singPiece_subset_sing P h)⟩
      obtain ⟨e, he, hze⟩ := A.exists_chart hzs
      have hze' : J v ∈ e.source := by rw [hvz]; exact hze
      obtain ⟨g, hg⟩ := (hJ v hv2).read e he hze'
      rw [SingularHSStructure.mem_regPiece_iff_region hΨ'B (x := z)
        (by rw [hΨ's]; exact ⟨v, hv1, hvz⟩), SingularHSStructure.mem_regPiece_iff_region he hze]
      have h1 : Ψ' z = pol F (v.1, H v.2) := by
        show Ψ (z : M) = _
        rw [← hvz]; exact hΨ v hv1
      have h2 : e z = g • pol F v := by rw [← hvz]; exact hg.self_of_nhds
      rw [h1, h2, HS.region_smul, region_pol F v.1 (H v.2) v.2]
    · have hz := (hψs z).2 hzF
      exact ⟨(regPiece_iff_of_isIso hψ hz P).symm, (singPiece_iff_of_isIso hψ hz P).symm⟩
  have hhyp : ∀ b₁, A'.hypPart b₁ = Subtype.val ⁻¹' A.hypPart b₁ := by
    intro b₁
    ext z
    by_cases hzx : (z : M) = x
    · obtain rfl : z = ⟨x, hxK⟩ := Subtype.ext hzx
      show _ ↔ x ∈ A.hypPart b₁
      by_cases hbb : b₁ = b₀
      · rw [hbb]; exact iff_of_true hxU hxA
      · have hd : ∀ {N : Type _} [TopologicalSpace N] {D : SingularHSStructure N},
            Disjoint (D.hypPart b₀) (D.hypPart b₁) := fun {N _ D} => by
          rcases b₀ with _ | _ <;> rcases b₁ with _ | _
          · exact absurd rfl hbb
          · exact D.disjoint_hypPart.symm
          · exact D.disjoint_hypPart
          · exact absurd rfl hbb
        exact iff_of_false (disjoint_left.1 hd hxU) (disjoint_left.1 hd hxA)
    · exact or_congr (hpieces z hzx _).1 (hpieces z hzx _).2
  have hds : A'.dsPart = Subtype.val ⁻¹' A.dsPart := by
    ext z
    by_cases hzx : (z : M) = x
    · obtain rfl : z = ⟨x, hxK⟩ := Subtype.ext hzx
      exact iff_of_false (disjoint_left.1 (A'.disjoint_hypPart_dsPart b₀) hxU)
        (disjoint_left.1 (A.disjoint_hypPart_dsPart b₀) hxA)
    · exact or_congr (hpieces z hzx .deSitter).1 (hpieces z hzx .deSitter).2
  have hsU : j '' sector F (Ioo a' b') t₁ ⊆ U := by
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact hDK v (hD1 hv) hv.1.2.ne
  refine ⟨U, A', ⟨?_, ?_, ?_, hxK, hsU, ⟨hA.1.ofOpens U, ?_, fun z hz => ?_⟩, hA's, hhyp, hds, ?_,
    ⟨ψ, ?_, hψe, hψ⟩, hHm, fun φ hφ => hH1 φ ⟨by linarith [hφ.1], hφ.2⟩,
    fun φ hφ => hH2 φ ⟨hφ.1, by linarith [hφ.2]⟩, hhI, ⟨Ψ', ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [← him]; rfl
  · rw [← him]; exact hKc
  · rw [← him]; exact hF0c
  · haveI := hA.2.1
    exact DiscreteTopology.of_continuous_injective
      (f := fun z : A'.sing => (⟨(z : U), ((Set.ext_iff.1 hA's z).1 z.2).1⟩ : A.sing))
      (Continuous.subtype_mk (continuous_subtype_val.comp continuous_subtype_val) _)
      (fun z z' h => Subtype.ext (Subtype.ext (congrArg (fun q : A.sing => (q : M)) h)))
  · have hz' := hz
    rw [hA's] at hz'
    have hzF : (z : M) ∉ F0 := by
      rintro (h | ⟨v, hv, h⟩)
      · exact hz'.2 h
      · exact hregJ v ⟨⟨hv.1.1, hv.1.2.trans_lt h12⟩, hIcc hv.2⟩ (h ▸ hz'.1)
    obtain ⟨L', _, C', Δ', φ, h1, h2⟩ := hA.2.2 z hz'.1
    exact ⟨L', inferInstance, C', Δ', ψ.trans φ, by
      rw [OpenPartialHomeomorph.trans_source]; exact ⟨(hψs z).2 hzF, h1⟩, hψ.trans h2⟩
  · show (A'.hypPart true ∪ A'.hypPart false ∪ A'.dsPart)ᶜ = _
    rw [hhyp, hhyp, hds]; rfl
  · ext z
    rw [hψs]
    refine not_congr ⟨?_, ?_⟩
    · rintro (h | ⟨v, hv, h⟩)
      · exact Or.inl h
      · refine Or.inr ⟨pol F v, ⟨v, ⟨⟨hv.1.1, lt_of_le_of_ne hv.1.2 fun hc => ?_⟩, hv.2⟩, rfl⟩, h⟩
        exact z.2 (by rw [← h]; exact ⟨v, ⟨hc, hv.2⟩, rfl⟩)
    · rintro (h | ⟨_, ⟨v, hv, rfl⟩, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨v, ⟨⟨hv.1.1, hv.1.2.le⟩, hv.2⟩, h⟩
  · rw [hΨ's, him]; rfl
  · have h1 : Ψ'.target = Ψ '' (J '' (Ioo 0 t₁ ×ˢ Ioo a' b')) := by
      rw [← Ψ'.image_source_eq_target, hΨ's]
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩; exact ⟨z, hz, rfl⟩
      · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
        exact ⟨⟨J v, hDK v (hD1 hv) hv.1.2.ne⟩, ⟨v, hv, rfl⟩, rfl⟩
    rw [h1, ← hhI]
    ext y
    constructor
    · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
      exact ⟨(v.1, H v.2), ⟨hv.1, mem_image_of_mem _ hv.2⟩, (hΨ v hv).symm⟩
    · rintro ⟨⟨t, _⟩, ⟨ht, φ, hφ, rfl⟩, rfl⟩
      exact ⟨J (t, φ), ⟨(t, φ), ⟨ht, hφ⟩, rfl⟩, hΨ (t, φ) ⟨ht, hφ⟩⟩
  · intro z t ht φ hφ hz
    show Ψ (z : M) = _
    rw [hz]; exact hΨ (t, φ) ⟨ht, hφ⟩
  · intro e he z hz hze
    exact eventually_smul_eq_of_mem_gxGroupoid (A'.compatible e he Ψ' hΨ'B) hze hz

end Recut

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector sg hgt)
open GX.ConeRecutCircle
open GX.ConeRecutCircle.IsCircleRecut

/-! ## 2. The development of the circle after the re-cut, explicitly -/

section Circle

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b₀ : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {X : HS 2} {F : TFrame X} {j : HS 2 → M} {x : M} {θ a' a b b' t₁ t₂ : ℝ}
  {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {h : ℝ ≃ₜ ℝ}

/-- **The new pair, `D` increasing, with its values**: before the sector `D'` is `D`, in the sector it is `D` widened by `h`. With `D' (s + 1) = ρ f (D' s)` this determines `D'` by `D`. The proof is the one of
`GX.ConeRecutCircle.IsCircleRecut.exists_pair_of_strictMono`. -/
theorem exists_pair_recut (S : IsCircleRecut A Z H b₀ x F θ a' a b b' t₁ t₂ j U A' h) (hP : IsHypSidePair A Z H b₀ E D) (hD : StrictMono D) {f : GTilde}
    (hf : ∀ s, D (s + 1) = f (D s)) {a₁ b₁ : ℝ} (ha₁ : a' < a₁) (ha₁' : a₁ < a) (hb₁ : b < b₁) (hb₁' : b₁ < b') {s : ℝ → ℝ} {q : GTilde} (hsc : Continuous s)
    (hsq : ∀ φ ∈ Icc a₁ b₁, E (s φ) = j (pol F (Real.pi / 4, φ)) ∧ D (s φ) = q (φ / (2 * Real.pi))) :
    ∃ (E' : ℝ → U) (D' : ℝ → ℝ), (∀ s, (E' s : M) = E s) ∧
      IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' ∧ StrictMono D' ∧
      (∀ s, D' (s + 1) = (q * GTilde.rot (2 * Real.pi - θ) * q⁻¹ * f) (D' s)) ∧
      (∀ v, f⁻¹ (q (b₁ / (2 * Real.pi))) ≤ D v → D v ≤ q (a / (2 * Real.pi)) → D' v = D v) ∧
      (∀ v, q (a / (2 * Real.pi)) ≤ D v → D v ≤ q (b₁ / (2 * Real.pi)) → D' v = q (h (q⁻¹ (D v) * (2 * Real.pi)) / (2 * Real.pi))) := by
  have hA := S.isSurface
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  have hR := S.recut
  have hjt : IsHSMap A (sector F (Ioo a' b') t₁) j :=
    S.isHSMap.mono (image_mono (prod_mono (Ioo_subset_Ioo_right S.t₁_lt_t₂.le) le_rfl))
  have hab₁ : a₁ < b₁ := ha₁'.trans (S.lt_b.trans hb₁)
  have hI₁ : Icc a₁ b₁ ⊆ Ioo a' b' := Icc_subset_Ioo ha₁ hb₁'
  have h42 : Real.pi / 4 < t₂ := S.lt_t₁.trans S.t₁_lt_t₂
  have hdiv : ∀ {φ φ' : ℝ}, φ < φ' → φ / (2 * Real.pi) < φ' / (2 * Real.pi) := fun h => by gcongr
  have hsm : StrictMonoOn s (Icc a₁ b₁) := fun φ hφ φ' hφ' hlt => by
    rw [← hD.lt_iff_lt, (hsq φ hφ).2, (hsq φ' hφ').2]
    exact GTilde.strictMono q (hdiv hlt)
  have ma₁ : a₁ ∈ Icc a₁ b₁ := ⟨le_rfl, hab₁.le⟩
  have mb₁ : b₁ ∈ Icc a₁ b₁ := ⟨hab₁.le, le_rfl⟩
  have ma : a ∈ Icc a₁ b₁ := ⟨ha₁'.le, (S.lt_b.trans hb₁).le⟩
  have mb : b ∈ Icc a₁ b₁ := ⟨(ha₁'.trans S.lt_b).le, hb₁.le⟩
  have hs1 : s a₁ < s a := hsm ma₁ ma ha₁'
  have hs2 : s a < s b := hsm ma mb S.lt_b
  have hs3 : s b < s b₁ := hsm mb mb₁ hb₁
  -- the sector is met once in a period
  have hpi : InjOn (pol F) (Ioo 0 t₂ ×ˢ Ioo a' b') := ConeRecut.injOn_pol F S.t₂_lt.le (fun φ h φ' h' => by
    have := S.arc_lt; have := S.θ_le
    rw [abs_lt]; constructor <;> linarith [h.1, h.2, h'.1, h'.2])
  have hs4 : s b₁ < s a₁ + 1 := by
    by_contra hc
    push Not at hc
    obtain ⟨φ, hφ, hφs⟩ := intermediate_value_Icc hab₁.le hsc.continuousOn
      (show s a₁ + 1 ∈ Icc (s a₁) (s b₁) from ⟨by linarith, hc⟩)
    have h1 : j (pol F (Real.pi / 4, φ)) = j (pol F (Real.pi / 4, a₁)) := by
      have h2 := apply_add_int hP (s a₁) 1
      rw [Int.cast_one, ← hφs, (hsq φ hφ).1, (hsq a₁ ma₁).1] at h2
      exact h2
    have h2 := S.injOn (pol_mem_sector h42 (hI₁ hφ)) (pol_mem_sector h42 (hI₁ ma₁)) h1
    have h3 := congrArg Prod.snd (hpi ⟨⟨by positivity, h42⟩, hI₁ hφ⟩ ⟨⟨by positivity, h42⟩, hI₁ ma₁⟩ h2)
    simp only at h3
    rw [h3] at hφs
    linarith
  -- the angle of a photon of the sector
  set ang : ℝ → ℝ := fun v => q⁻¹ (D v) * (2 * Real.pi) with hang
  have hangs : ∀ φ ∈ Icc a₁ b₁, ang (s φ) = φ := fun φ hφ => by
    simp only [hang]; rw [(hsq φ hφ).2, GTilde.inv_apply_apply]; field_simp
  have hsurj : ∀ v ∈ Icc (s a₁) (s b₁), ∃ φ ∈ Icc a₁ b₁, s φ = v := fun v hv =>
    intermediate_value_Icc hab₁.le hsc.continuousOn hv
  set κ := 2 * Real.pi - θ with hκ
  set ρ := q * GTilde.rot κ * q⁻¹ with hρ
  have hρq : ∀ y, ρ (q y) = q (y + κ / (2 * Real.pi)) := fun y => by
    rw [hρ, GTilde.coe_mul_apply, GTilde.inv_apply_apply, GTilde.coe_mul_apply, GTilde.rot_apply]
  have hκ0 : 0 ≤ κ := sub_nonneg.2 S.θ_le
  have hρle : ∀ y, y ≤ ρ y := GTilde.le_conj_apply (fun y => by
    rw [GTilde.rot_apply]; have : 0 ≤ κ / (2 * Real.pi) := by positivity
    linarith) q
  -- the new development on a period
  set P : ℝ → ℝ := fun v => if v ≤ s a then D v else if v ≤ s b then q (h (ang v) / (2 * Real.pi)) else ρ (D v) with hPdef
  have hPin : ∀ v ∈ Icc (s a₁) (s b₁), P v = q (h (ang v) / (2 * Real.pi)) := fun v hv => by
    obtain ⟨φ, hφ, rfl⟩ := hsurj v hv
    have hD' := (hsq φ hφ).2
    simp only [hPdef, hangs φ hφ]
    split_ifs with h1 h2
    · rw [hR.h_before φ ⟨(hI₁ hφ).1, (hsm.le_iff_le hφ ma).1 h1⟩, hD']
    · rfl
    · rw [hR.h_after φ ⟨((hsm.lt_iff_lt mb hφ).1 (not_le.1 h2)).le, (hI₁ hφ).2⟩, hD', hρq, add_div]
  have hPl : ∀ v, v < s a → ∀ᶠ t in 𝓝 v, P t = D t := fun v hv => by
    filter_upwards [Iio_mem_nhds hv] with t ht using if_pos (le_of_lt ht)
  have hPr : ∀ v, s b < v → ∀ᶠ t in 𝓝 v, P t = ρ (D t) := fun v hv => by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    have h1 : s b < t := ht
    simp only [hPdef]; rw [if_neg (not_le.2 (hs2.trans h1)), if_neg (not_le.2 h1)]
  have hPm : ∀ v ∈ Icc (s a) (s b), ∀ᶠ t in 𝓝 v, ang t ∈ Ioo a' b' ∧ E t = j (pol F (Real.pi / 4, ang t)) ∧
      P t = q (h (ang t) / (2 * Real.pi)) := fun v hv => by
    filter_upwards [Ioo_mem_nhds (hs1.trans_le hv.1) (hv.2.trans_lt hs3)] with t ht
    have ht' := Ioo_subset_Icc_self ht
    refine ⟨?_, ?_, hPin t ht'⟩
    · obtain ⟨φ, hφ, rfl⟩ := hsurj t ht'
      rw [hangs φ hφ]; exact hI₁ hφ
    · obtain ⟨φ, hφ, rfl⟩ := hsurj t ht'
      rw [hangs φ hφ]; exact (hsq φ hφ).1
  have hangc : Continuous ang := ((GTilde.continuous q⁻¹).comp hP.contD).mul continuous_const
  have hPc : ∀ v, ContinuousAt P v := fun v => by
    rcases lt_or_ge v (s a) with h1 | h1
    · exact (hP.contD.continuousAt).congr (EventuallyEq.symm (hPl v h1))
    · rcases lt_or_ge (s b) v with h2 | h2
      · exact ((GTilde.continuous ρ).comp hP.contD).continuousAt.congr (EventuallyEq.symm (hPr v h2))
      · have hc : Continuous fun t => q (h (ang t) / (2 * Real.pi)) :=
          (GTilde.continuous q).comp ((h.continuous.comp hangc).div_const _)
        exact hc.continuousAt.congr (EventuallyEq.symm ((hPm v ⟨h1, h2⟩).mono fun t ht => ht.2.2))
  obtain ⟨D', hD'n, hD'P⟩ := exists_equivariant (P := P) (f := ρ * f) (ω := s b₁) (by
    have h1 : ∀ᶠ t in 𝓝 (s b₁ - 1), P (t + 1) = ρ (D (t + 1)) := by
      have h2 : Tendsto (fun t : ℝ => t + 1) (𝓝 (s b₁ - 1)) (𝓝 (s b₁)) := by
        have := (show Continuous fun t : ℝ => t + 1 by fun_prop).tendsto (s b₁ - 1)
        rwa [sub_add_cancel] at this
      exact h2.eventually (hPr _ hs3)
    filter_upwards [h1, hPl (s b₁ - 1) (by linarith)] with t h2 h3
    rw [h2, h3, hf]; exact (GTilde.coe_mul_apply ρ f _).symm)
  have hD'1 : ∀ t, D' (t + 1) = (ρ * f) (D' t) := fun t => by
    have := hD'n t 1; rwa [Int.cast_one, zpow_one] at this
  -- `E` in `U`
  have hEU : ∀ t, E t ∈ U := fun t => S.closure_subset (mem_closure_of_pair hP t)
  set E' : ℝ → U := fun t => ⟨E t, hEU t⟩ with hE'def
  have hE'c : Continuous E' := hP.contE.subtype_mk _
  have hE' : ∀ t, (E' t : M) = E t := fun _ => rfl
  have hred : ∀ t : ℝ, ∃ (v : ℝ) (n : ℤ), v ∈ Icc (s b₁ - 1) (s b₁) ∧ t = v + n := fun t =>
    ⟨s b₁ - 1 + Int.fract (t - s b₁), ⌊t - s b₁⌋ + 1, ⟨by linarith [Int.fract_nonneg (t - s b₁)],
      by linarith [Int.fract_lt_one (t - s b₁)]⟩, by push_cast; linarith [Int.floor_add_fract (t - s b₁)]⟩
  have hjH : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H :=
    mapsTo_sector S.mem_regions hP S.mem_hyp S.lt_t₁ S.t₁_lt hjt (hI₁ ma) (hsq a ma).1.symm
  -- side maps on a period
  have hside₀ : ∀ v ∈ Icc (s b₁ - 1) (s b₁), ∃ N k, IsSideMap A' (Subtype.val ⁻¹' H) b₀ E' D' v N k := fun v hv => by
    have hvP := hD'P v hv
    by_cases hvm : v ∈ Icc (s a) (s b)
    · refine exists_sideMap_sector hR S.mem_hyp S.lt_t₁ S.t₁_lt hjt hjH hE' (q := q) (ang := ang) ?_
      filter_upwards [hPm v hvm, hvP] with t h1 h2
      exact ⟨h1.1, h1.2.1, h2.trans h1.2.2⟩
    · have hout : E v ∉ insert x (j '' sector F (Icc a b) t₁) := by
        rintro (h1 | ⟨_, ⟨⟨t, φ⟩, ⟨ht, hφ⟩, rfl⟩, h1⟩)
        · exact hP.notMem hA S.mem_regions v (h1 ▸ S.mem_H)
        · have hφ₁ : φ ∈ Icc a₁ b₁ := ⟨ha₁'.le.trans hφ.1, hφ.2.trans hb₁.le⟩
          have hσ : pol F (t, φ) ∈ sector F (Ioo a' b') t₁ := ⟨(t, φ), ⟨ht, hI₁ hφ₁⟩, rfl⟩
          have hreg := (hjt.2 _ hσ).1
          obtain ⟨e, he, hσe⟩ := A.exists_chart hreg
          obtain ⟨G, hG⟩ := hjt.reading (ConeRecut.isOpen_sector F isOpen_Ioo (by linarith [S.t₁_lt])) hσ he hσe
          obtain ⟨N, k, hk⟩ := hP.side v
          have h2 := hk.mem_regPiece (h1 ▸ hreg)
          rw [← h1, SingularHSStructure.mem_regPiece_iff_region he hσe, hG.self_of_nhds, HS.region_smul,
            ← HS.mem_piece_iff_region, ConeRecut.pol_mem_bdPiece_iff F S.mem_hyp ht.1.le (ht.2.trans S.t₁_lt)] at h2
          obtain rfl : t = Real.pi / 4 := h2
          rw [← (hsq φ hφ₁).1] at h1
          obtain ⟨n, hn⟩ := (hP.fiber _ _).1 h1
          have h3 : s φ ∈ Icc (s a) (s b) := ⟨(hsm.le_iff_le ma hφ₁).2 hφ.1, (hsm.le_iff_le hφ₁ mb).2 hφ.2⟩
          have hn0 : n = 0 := AnnulusFullTurn.int_eq_zero_of_abs (by
            rw [← hn, abs_lt]; constructor <;> linarith [hv.1, hv.2, h3.1, h3.2])
          rw [hn0, Int.cast_zero, sub_eq_zero] at hn
          exact hvm (hn ▸ h3)
      obtain ⟨N, k, hk⟩ := hP.side v
      obtain ⟨N', k', hk'⟩ := exists_sideMap_outside hR hE'c hE' hout hk
      rcases lt_or_ge v (s a) with h1 | h1
      · exact ⟨_, _, isSideMap_smul hk' 1 (by
          filter_upwards [hvP, hPl v h1] with t h2 h3; rw [h2, h3, GTilde.one_apply])⟩
      · have h2 : s b < v := not_le.1 fun hc => hvm ⟨h1, hc⟩
        exact ⟨_, _, isSideMap_smul hk' ρ (by filter_upwards [hvP, hPr v h2] with t h3 h4; rw [h3, h4])⟩
  have hD'c : Continuous D' := continuous_iff_continuousAt.2 fun t => by
    obtain ⟨v, n, hv, rfl⟩ := hred t
    have h1 : ContinuousAt D' v := (hPc v).congr (EventuallyEq.symm (hD'P v hv))
    have h2 : D' = fun u => ((ρ * f) ^ n) (D' (u - n)) := funext fun u => by rw [← hD'n, sub_add_cancel]
    rw [h2]
    refine (GTilde.continuous _).continuousAt.comp ?_
    refine ContinuousAt.comp (g := D') (f := fun u : ℝ => u - n) ?_ (by fun_prop)
    rw [add_sub_cancel_right]; exact h1
  have hpair : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b₀ E' D' := by
    refine ⟨hE'c, ?_, fun u t => ?_, hD'c, fun t => ?_⟩
    · ext z
      rw [mem_preimage, ← hP.range]
      exact ⟨fun ⟨u, hu⟩ => ⟨u, congrArg Subtype.val hu⟩, fun ⟨u, hu⟩ => ⟨u, Subtype.ext hu⟩⟩
    · rw [← hP.fiber]
      exact ⟨fun hu => congrArg Subtype.val hu, fun hu => Subtype.ext hu⟩
    · obtain ⟨v, n, hv, rfl⟩ := hred t
      obtain ⟨N, k, hk⟩ := hside₀ v hv
      have h1 := isSideMap_smul (D₂ := fun u => ((ρ * f) ^ n) (D' u)) hk ((ρ * f) ^ n) (Eventually.of_forall fun _ => rfl)
      refine ⟨_, _, isSideMap_reparam (φ := fun u : ℝ => u - n) (c := v + n) (by fun_prop)
        (by rw [add_sub_cancel_right]; exact h1) (Eventually.of_forall fun u => ?_) (Eventually.of_forall fun u => ?_)⟩
      · refine Subtype.ext ?_
        show E u = E (u - n)
        have := apply_add_int hP (u - n) n
        rwa [sub_add_cancel] at this
      · show D' u = ((ρ * f) ^ n) (D' (u - n))
        rw [← hD'n, sub_add_cancel]
  have hlo : ∀ v, f⁻¹ (q (b₁ / (2 * Real.pi))) ≤ D v ↔ s b₁ - 1 ≤ v := fun v => by
    have e : f⁻¹ (D (s b₁)) = D (s b₁ - 1) := by rw [show D (s b₁) = f (D (s b₁ - 1)) by rw [← hf, sub_add_cancel], GTilde.inv_apply_apply]
    rw [← (hsq b₁ mb₁).2, e, hD.le_iff_le]
  refine ⟨E', D', hE', hpair, ?_, hD'1, fun v h1 h2 => ?_, fun v h1 h2 => ?_⟩
  rotate_left
  · rw [← (hsq a ma).2, hD.le_iff_le] at h2
    rw [(hD'P v ⟨(hlo v).1 h1, h2.trans (hs2.trans hs3).le⟩).self_of_nhds]
    exact if_pos h2
  · rw [← (hsq a ma).2, hD.le_iff_le] at h1
    rw [← (hsq b₁ mb₁).2, hD.le_iff_le] at h2
    rw [(hD'P v ⟨by linarith, h2⟩).self_of_nhds]
    exact hPin v ⟨hs1.le.trans h1, h2⟩
  refine (strictMono_or_strictAnti hpair).resolve_right fun hanti => ?_
  have h1 : D' (s b₁ - 1) = D (s b₁ - 1) := by
    rw [(hD'P _ ⟨le_rfl, by linarith⟩).self_of_nhds, (hPl _ (by linarith)).self_of_nhds]
  have h2 := hanti (show s b₁ - 1 < s b₁ - 1 + 1 by linarith)
  rw [hD'1, h1, GTilde.coe_mul_apply, ← hf] at h2
  have h3 := hρle (D (s b₁ - 1 + 1))
  have h4 := hD (show s b₁ - 1 < s b₁ - 1 + 1 by linarith)
  linarith


end Circle

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.Scatter (Hyp base turn IsTurnLift eq_of_turn_eq lorentz_mem_hyp base_mem lor_conj_rot)

local notation "𝕄" => Causal.Minkowski 2

/-! ## 3. The centre of a turn and the angles at a point -/

section Centre

variable {b : Bool} {X : HS 2}

/-- The point of the future sheet `{Q = −1, x₀ > 0}` on the line of `X ∈ ℍ²_b`. -/
def ctr (b : Bool) (X : HS 2) : 𝕄 := (cond b 1 (-1) / √(-Causal.Flat.minkQ (X : 𝕄))) • (X : 𝕄)

theorem ctr_mem (hX : X ∈ HS.piece 2 (hypPiece b)) : ctr b X ∈ Hyp := by
  have hQ : 0 < -Causal.Flat.minkQ (X : 𝕄) := neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX)
  have hs := Real.sqrt_pos.2 hQ
  have hs2 := Real.sq_sqrt hQ.le
  refine ⟨?_, ?_⟩
  · rw [ctr, Causal.Flat.minkQ_smul, div_pow, hs2]
    have hne : Causal.Flat.minkQ (X : 𝕄) ≠ 0 := by intro h0; rw [h0] at hQ; simp at hQ
    cases b <;> simp only [cond_true, cond_false] <;> field_simp
  · rw [ctr, Prod.smul_fst, smul_eq_mul]
    cases b
    · have h1 : Causal.Flat.IsFutureTimelike (-(X : 𝕄)) := hX
      have h2 : 0 < -(X : 𝕄).1 := h1.1
      rw [cond_false, div_mul_eq_mul_div]
      exact div_pos (by linarith) hs
    · have h1 : Causal.Flat.IsFutureTimelike (X : 𝕄) := hX
      have h2 : 0 < (X : 𝕄).1 := h1.1
      rw [cond_true, div_mul_eq_mul_div]
      exact div_pos (by linarith) hs

theorem eq_of_ctr_eq {X' : HS 2} (hX : X ∈ HS.piece 2 (hypPiece b)) (hX' : X' ∈ HS.piece 2 (hypPiece b)) (h : ctr b X = ctr b X') : X = X' := by
  have hs : 0 < √(-Causal.Flat.minkQ (X : 𝕄)) := Real.sqrt_pos.2 (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX))
  have hs' : 0 < √(-Causal.Flat.minkQ (X' : 𝕄)) := Real.sqrt_pos.2 (neg_pos.2 (minkQ_lt_zero_of_mem_hypPiece hX'))
  have h1 : (X : 𝕄) = (√(-Causal.Flat.minkQ (X : 𝕄)) / √(-Causal.Flat.minkQ (X' : 𝕄))) • (X' : 𝕄) := by
    have h2 := congrArg (fun v => (cond b 1 (-1) * √(-Causal.Flat.minkQ (X : 𝕄))) • v) h
    simp only [ctr, smul_smul] at h2
    cases b <;> simp only [cond_true, cond_false] at h2
    · rw [show (-1 * √(-Causal.Flat.minkQ (X : 𝕄)) * (-1 / √(-Causal.Flat.minkQ (X : 𝕄))) : ℝ) = 1 by field_simp,
        show (-1 * √(-Causal.Flat.minkQ (X : 𝕄)) * (-1 / √(-Causal.Flat.minkQ (X' : 𝕄))) : ℝ) = √(-Causal.Flat.minkQ (X : 𝕄)) / √(-Causal.Flat.minkQ (X' : 𝕄)) by field_simp, one_smul] at h2
      exact h2
    · rw [show (1 * √(-Causal.Flat.minkQ (X : 𝕄)) * (1 / √(-Causal.Flat.minkQ (X : 𝕄))) : ℝ) = 1 by field_simp,
        show (1 * √(-Causal.Flat.minkQ (X : 𝕄)) * (1 / √(-Causal.Flat.minkQ (X' : 𝕄))) : ℝ) = √(-Causal.Flat.minkQ (X : 𝕄)) / √(-Causal.Flat.minkQ (X' : 𝕄)) by field_simp, one_smul] at h2
      exact h2
  rw [← rayNormalize_raySphere (HS.pole 2) X, h1, rayNormalize_smul_of_pos _ (raySphere_ne_zero _) (by positivity), rayNormalize_raySphere]

/-- `q` gives the angles at `X` in the frame `F`: the photon in the direction `φ` is over `q (φ/2π)`. -/
def IsPolar (b : Bool) (F : TFrame X) (q : GTilde) : Prop := ∀ φ : ℝ, bdPt b (q (φ / (2 * Real.pi))) = pol F (Real.pi / 4, φ)

theorem IsPolar.lor_conj {F : TFrame X} {q : GTilde} (hq : IsPolar b F q) (c : ℝ) : lor (q * GTilde.rot c * q⁻¹) = ConeRecut.rot F c := by
  refine lorentz_eq_of_arc (b := b) (D := fun φ : ℝ => q (φ / (2 * Real.pi))) (a := 0) ?_ (Eventually.of_forall fun φ => ?_)
  · have h1 : IsOpenMap fun x : ℝ => q x := (show IsOpenMap ((Homeomorph.smul q : ℝ ≃ₜ ℝ) : ℝ → ℝ) from (Homeomorph.smul q).isOpenMap)
    exact h1.comp isOpenMap_div
  · show lor (q * GTilde.rot c * q⁻¹) • bdPt b (q (φ / (2 * Real.pi))) = ConeRecut.rot F c • bdPt b (q (φ / (2 * Real.pi)))
    rw [← bdPt_apply, hq φ, ConeRecut.rot_smul_pol, ← hq, GTilde.coe_mul_apply, GTilde.inv_apply_apply, GTilde.coe_mul_apply, GTilde.rot_apply, add_div]

theorem IsPolar.lor_base {F : TFrame X} {q : GTilde} (hq : IsPolar b F q) (hX : X ∈ HS.piece 2 (hypPiece b)) : (lor q : 𝕄 ≃ₗ[ℝ] 𝕄) base = ctr b X := by
  refine (eq_of_turn_eq (lorentz_mem_hyp _ base_mem) (ctr_mem hX) (φ := Real.pi) (by rw [Real.cos_pi]; norm_num) ?_).symm
  rw [← lor_conj_rot, hq.lor_conj, ctr, map_smul]
  congr 1
  exact ConeRecut.coe_smul_eq F (ConeRecut.rot_smul_self F _)

/-- **The lifted turn of angle `θ` at `X`**, in the angles of a frame. -/
theorem IsPolar.isTurnLift {F : TFrame X} {q : GTilde} (hq : IsPolar b F q) (hX : X ∈ HS.piece 2 (hypPiece b)) (θ : ℝ) :
    IsTurnLift (ctr b X) θ (q * GTilde.rot θ * q⁻¹) := ⟨q, hq.lor_base hX, rfl⟩

/-- Two systems of angles differ by a power of `δ`. -/
theorem IsPolar.eq_zpow {F : TFrame X} {q q' : GTilde} (hq : IsPolar b F q) {φ₀ : ℝ} (hq' : ∀ᶠ φ in 𝓝 φ₀, bdPt b (q' (φ / (2 * Real.pi))) = pol F (Real.pi / 4, φ)) :
    ∃ m : ℤ, q' = GTilde.delta ^ m * q := by
  have h1 : lor (q' * q⁻¹) = 1 := by
    refine lorentz_eq_of_arc (b := b) (D := fun φ : ℝ => q (φ / (2 * Real.pi))) (a := φ₀) ?_ (hq'.mono fun φ hφ => ?_)
    · have h1 : IsOpenMap fun x : ℝ => q x := (show IsOpenMap ((Homeomorph.smul q : ℝ ≃ₜ ℝ) : ℝ → ℝ) from (Homeomorph.smul q).isOpenMap)
      exact h1.comp isOpenMap_div
    · rw [one_smul, ← bdPt_apply, GTilde.coe_mul_apply, GTilde.inv_apply_apply, hφ, hq]
  obtain ⟨m, hm⟩ := ScatterProduct.exists_zpow_of_lor_eq_one h1
  exact ⟨m, by rw [← hm]; group⟩

end Centre

/-! ## 4. The matched arc -/

section Arc

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {F : TFrame X} {j : HS 2 → M}

/-- **The arc of the sector, in given angles.** `j` a sector at `X`, which gives the points of the circle near `v₀`: `j (bdPt b (D u)) = E u`. -/
theorem exists_matched_arc [T2Space M] (hP : IsHypSidePair A Z H b E D) (hX : X ∈ HS.piece 2 (hypPiece b)) (hf : ∀ s, D (s + 1) = f (D s))
    {a' b' t₂ : ℝ} (h4 : Real.pi / 4 < t₂) (h2 : t₂ ≤ Real.pi) (hj : IsHSMap A (sector F (Ioo a' b') t₂) j)
    (hinj : InjOn j (sector F (Ioo a' b') t₂)) (hjZ : ∀ φ ∈ Ioo a' b', j (pol F (Real.pi / 4, φ)) ∈ Z)
    {a₁ b₁ : ℝ} (ha : a' < a₁) (hab : a₁ < b₁) (hb : b₁ < b') {q : GTilde} (hq : IsPolar b F q) {φ₀ v₀ : ℝ} (hφ₀ : φ₀ ∈ Ioo a₁ b₁) (hv₀ : D v₀ = q (φ₀ / (2 * Real.pi)))
    (hE : ∀ᶠ u in 𝓝 v₀, j (bdPt b (D u)) = E u) :
    ∃ s : ℝ → ℝ, Continuous s ∧ ∀ φ ∈ Icc a₁ b₁, E (s φ) = j (pol F (Real.pi / 4, φ)) ∧ D (s φ) = q (φ / (2 * Real.pi)) := by
  obtain ⟨s, q', hsc, hs⟩ := exists_arc hP hX h4 h2 hj hinj hjZ ha hab hb
  have hφ₀' := Ioo_subset_Icc_self hφ₀
  have hp : ∀ φ ∈ Ioo a' b', pol F (Real.pi / 4, φ) ∈ sector F (Ioo a' b') t₂ := fun φ hφ => pol_mem_sector h4 hφ
  have hI : ∀ φ ∈ Icc a₁ b₁, φ ∈ Ioo a' b' := fun φ hφ => ⟨ha.trans_le hφ.1, hφ.2.trans_lt hb⟩
  -- the branch
  have h1 : E (s φ₀) = E v₀ := by rw [(hs φ₀ hφ₀').1, ← hq, ← hv₀, hE.self_of_nhds]
  obtain ⟨n, hn⟩ := (hP.fiber _ _).1 h1
  have hDn : ∀ u (n : ℤ), D (u + n) = (f ^ n) (D u) := fun u n => by
    have hp : ∀ u (n : ℕ), D (u + n) = (f ^ n) (D u) := fun u n => by
      induction n with
      | zero => simp
      | succ n ih =>
        have e : f ^ (n + 1) = f * f ^ n := pow_succ' f n
        rw [e, GTilde.coe_mul_apply, ← ih, ← hf]; congr 1; push_cast; ring
    obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
    · rw [zpow_natCast]; exact_mod_cast hp u n
    · have := hp (u + ((-(n : ℤ) : ℤ) : ℝ)) n
      push_cast at this ⊢
      rw [show u + -(n : ℝ) + n = u by ring] at this
      rw [zpow_neg, zpow_natCast, this]; exact (GTilde.inv_apply_apply (f ^ n) _).symm
  have hs' : ∀ φ ∈ Icc a₁ b₁, E (s φ - n) = j (pol F (Real.pi / 4, φ)) ∧ D (s φ - n) = (f ^ (-n) * q') (φ / (2 * Real.pi)) := fun φ hφ => by
    constructor
    · rw [← (hs φ hφ).1]
      exact (hP.fiber _ _).2 ⟨-n, by push_cast; ring⟩
    · rw [GTilde.coe_mul_apply, ← (hs φ hφ).2, ← hDn]; congr 1; push_cast; ring
  have hs₀ : s φ₀ - n = v₀ := by linarith
  have hsc' : Continuous fun φ => s φ - n := hsc.sub continuous_const
  have h3 : ∀ᶠ φ in 𝓝 φ₀, bdPt b ((f ^ (-n) * q') (φ / (2 * Real.pi))) = pol F (Real.pi / 4, φ) := by
    have hSo : IsOpen (sector F (Ioo a' b') t₂) := ConeRecut.isOpen_sector F isOpen_Ioo h2
    have h5 : ∀ᶠ u in 𝓝 v₀, bdPt b (D u) ∈ sector F (Ioo a' b') t₂ :=
      ((continuous_bdPt b).comp hP.contD).continuousAt.preimage_mem_nhds (hSo.mem_nhds (by
        show bdPt b (D v₀) ∈ _; rw [hv₀, hq]; exact hp _ (hI _ hφ₀')))
    have hc : Tendsto (fun φ => s φ - n) (𝓝 φ₀) (𝓝 v₀) := by have := hsc'.tendsto φ₀; simp only [hs₀] at this; exact this
    filter_upwards [hc.eventually hE, hc.eventually h5, Ioo_mem_nhds hφ₀.1 hφ₀.2] with φ k1 k2 k3
    have k3' := Ioo_subset_Icc_self k3
    rw [← (hs' φ k3').2]
    exact hinj k2 (hp _ (hI _ k3')) (k1.trans (hs' φ k3').1)
  obtain ⟨m, hm⟩ := hq.eq_zpow h3
  have h6 := (hs' φ₀ hφ₀').2
  rw [hs₀, hv₀, hm, GTilde.coe_mul_apply, GTilde.delta_zpow_apply] at h6
  have hm0 : m = 0 := by
    have : (m : ℝ) = 0 := by linarith
    exact_mod_cast this
  rw [hm0, zpow_zero, one_mul] at hm
  exact ⟨_, hsc', fun φ hφ => by rw [← hm]; exact hs' φ hφ⟩

end Arc

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.HypComplete (gaugeSq horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle

local notation "𝕄" => Causal.Minkowski 2

/-! ## 5. The ray from a particle to the circle of light -/

section Ray

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x : M} {v₀ : ℝ}

/-- **The particle `x` is seen from the photon `E v₀`, at the position `X`**: `j` continues the side maps at `v₀` along the geodesic from the photon to `X`, where it tends to `x`, and it is injective on a thin
sector at `X` around this geodesic. -/
structure IsRay (A : SingularHSStructure M) (H Z : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) (v₀ : ℝ) (X : HS 2) (x : M) (j : HS 2 → M) : Prop where
  mem_hyp : X ∈ HS.piece 2 (hypPiece b)
  mem_sing : x ∈ H ∩ A.sing
  near : ∀ᶠ u in 𝓝 v₀, j (bdPt b (D u)) = E u
  germ : ∀ N k, IsSideMap A H b E D v₀ N k → j =ᶠ[𝓝[HS.piece 2 (hypPiece b)] bdPt b (D v₀)] k
  sec : ∀ F : TFrame X, ∃ φ₀ : ℝ, pol F (Real.pi / 4, φ₀) = bdPt b (D v₀) ∧
    Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x) ∧ ∀ ε : ℝ, 0 < ε → ∃ a' b' t₂ : ℝ,
      φ₀ ∈ Ioo a' b' ∧ b' - a' < ε ∧ Real.pi / 4 < t₂ ∧ t₂ ≤ 3 * Real.pi / 4 ∧
      IsHSMap A (sector F (Ioo a' b') t₂) j ∧ InjOn j (sector F (Ioo a' b') t₂) ∧ ∀ φ ∈ Ioo a' b', j (pol F (Real.pi / 4, φ)) ∈ Z

/-- **It is the first one seen from there**: `j` is defined on the horodisc at the photon which has `X` on its boundary. -/
structure IsFirst (A : SingularHSStructure M) (H Z : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) (v₀ : ℝ) (X : HS 2) (x : M) (j : HS 2 → M) : Prop extends IsRay A H Z b E D v₀ X x j where
  hs : IsHSMap A (horoball b (bdPt b (D v₀)) (gaugeSq (bdPt b (D v₀)) (X : 𝕄))) j
  lim : Tendsto j (𝓝[horoball b (bdPt b (D v₀)) (gaugeSq (bdPt b (D v₀)) (X : 𝕄))] X) (𝓝 x)

theorem _root_.GX.HypExpDisc.IsHSMap.comp_smul_preimage {S : Set (HS 2)} (h : IsHSMap A S j) (hS : IsOpen S) (g : Causal.Flat.lorentz 2) :
    IsHSMap A ((fun σ : HS 2 => g • σ) ⁻¹' S) fun σ => j (g • σ) := by
  have hc : Continuous fun σ : HS 2 => g • σ := continuous_const_smul g
  refine ⟨h.1.comp hc.continuousOn fun _ h => h, fun σ hσ => ⟨(h.2 _ hσ).1, fun e he hσe => ?_⟩⟩
  obtain ⟨G, hG⟩ := h.reading hS hσ he hσe
  refine ⟨G * g, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hc.continuousAt.eventually hG] with σ' h1
  rw [h1, mul_smul]

theorem gaugeSq_smul_smul (G : Causal.Flat.lorentz 2) (p : HS 2) : ∃ κ : ℝ, 0 < κ ∧ ∀ σ : HS 2, gaugeSq (G • p) ((G • σ : HS 2) : 𝕄) = κ * gaugeSq p (σ : 𝕄) := by
  obtain ⟨c, hc, h⟩ := HS.exists_coe_smul G p
  refine ⟨c ^ 2, by positivity, fun σ => ?_⟩
  obtain ⟨c', hc', h'⟩ := HS.exists_coe_smul G σ
  rw [h', HypComplete.gaugeSq_smul _ hc'.ne', gaugeSq, gaugeSq, h, Causal.Flat.minkB_smul_left, Causal.Flat.lorentz.minkQ_apply G.2]
  have : Causal.Flat.minkB ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (p : 𝕄)) ((G : 𝕄 ≃ₗ[ℝ] 𝕄) (σ : 𝕄)) = Causal.Flat.minkB (p : 𝕄) (σ : 𝕄) := Scatter.minkB_lorentz G _ _
  rw [this]; ring

/-- A frame moved by an element of `SO₀(1,2)`. -/
theorem smul_pol_eq {X X' : HS 2} {G : Causal.Flat.lorentz 2} (hG : G • X = X') {b : Bool} (hX : X ∈ HS.piece 2 (hypPiece b)) (F : TFrame X) (F' : TFrame X') :
    ∃ c : ℝ, ∀ t φ : ℝ, G • pol F (t, φ) = pol F' (t, φ + c) := by
  have hX' : X' ∈ HS.piece 2 (hypPiece b) := hG ▸ (HS.smul_mem_piece_iff G).2 hX
  have hs : ConeRecut.sg F' = ConeRecut.sg F := by rw [ConeRecut.sg_eq F hX, ConeRecut.sg_eq F' hX']
  set g := F'.A * F.A⁻¹
  have hg := ConeRecut.smul_pol F F' hs
  have hgX : g • X = X' := by
    have := hg (0, 0)
    rwa [ConeRecut.pol_zero, ConeRecut.pol_zero] at this
  have h1 : (G * g⁻¹) • X' = X' := by rw [mul_smul, ← hgX, inv_smul_smul, hG, hgX]
  obtain ⟨c, hc⟩ := ConeRecut.exists_smul_pol_eq F' (⟨G * g⁻¹, ConeRecut.coe_smul_eq F' h1⟩ : GammaP X')
  refine ⟨c, fun t φ => ?_⟩
  rw [← hc, ← hg, smul_smul]
  show G • _ = (G * g⁻¹ * g) • _
  rw [inv_mul_cancel_right]

/-- **From a regular photon of the circle there is a first particle**, if `D` is onto and there is one particle at least. -/
theorem exists_first (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hcpt : IsCompact (closure H)) (hP : IsHypSidePair A Z H b E D) (hD : Function.Surjective D)
    (hne : (H ∩ A.sing).Nonempty) (hv₀ : E v₀ ∉ A.sing) : ∃ X x j, IsFirst A H Z b E D v₀ X x j := by
  haveI := hA.1.t2Space
  have hz : E v₀ ∈ closure H := IsCircleRecut.mem_closure_of_pair hP v₀
  obtain ⟨N, k, hk⟩ := hP.side v₀
  have hzp : E v₀ ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece hv₀)
  obtain ⟨e, he, hae⟩ := A.exists_chart hv₀
  rcases HypFirstCone.first_cone hA hH hcpt hz hzp hv₀ he hae with ⟨j, hj, -, hnear⟩ | ⟨c, j, X, x, h⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    obtain ⟨-, -, h0, -⟩ := HypExpDisc.exp_disc hA hH hP hD hG ⟨v₀, W, k, hW, hWj⟩
    exact absurd h0 hne.ne_empty
  obtain ⟨W, hWo, hwW, -, -, G, hG⟩ := hk.exists_chart_eq he hae univ_mem
  have hGp : e (E v₀) = G • bdPt b (D v₀) := by rw [← hk.apply]; exact (hG _ ⟨hwW, bdPt_mem_closure b _⟩).2
  have hc : Continuous fun σ : HS 2 => G • σ := continuous_const_smul G
  have hct : Tendsto (fun σ : HS 2 => G • σ) (𝓝 (bdPt b (D v₀))) (𝓝 (e (E v₀))) := by rw [hGp]; exact hc.tendsto _
  obtain ⟨κ, hκ, hgκ⟩ := gaugeSq_smul_smul G (bdPt b (D v₀))
  set X₁ : HS 2 := G⁻¹ • X with hX₁
  have hGX : G • X₁ = X := smul_inv_smul _ _
  have hX₁h : X₁ ∈ HS.piece 2 (hypPiece b) := (HS.smul_mem_piece_iff _).2 h.mem_hyp
  have hball : HypFirstCone.gaugeDisc b (e (E v₀)) c = horoball b (e (E v₀)) (gaugeSq (e (E v₀)) (X : 𝕄)) := by
    rw [HypFirstCone.gaugeDisc_eq h.c_pos.le, ← HypFirstCone.gauge_sq h.mem_hyp, h.gauge_eq]
  have hpre : (fun σ : HS 2 => G • σ) ⁻¹' (HypFirstCone.gaugeDisc b (e (E v₀)) c) = horoball b (bdPt b (D v₀)) (gaugeSq (bdPt b (D v₀)) (X₁ : 𝕄)) := by
    ext σ
    rw [hball, mem_preimage, hGp]
    show (G • σ ∈ HS.piece 2 (hypPiece b) ∧ gaugeSq (G • bdPt b (D v₀)) ((G • σ : HS 2) : 𝕄) < gaugeSq (G • bdPt b (D v₀)) (X : 𝕄)) ↔ _
    rw [HS.smul_mem_piece_iff, hgκ, ← hGX, hgκ, mul_lt_mul_iff_right₀ hκ]; rfl
  have ho : IsOpen (HypFirstCone.gaugeDisc b (e (E v₀)) c) := by rw [hball]; exact HypComplete.isOpen_horoball _ _ _
  refine ⟨X₁, x, fun σ => j (G • σ), ⟨hX₁h, h.mem_sing, ?_, fun N' k' hk' => ?_, fun F => ?_⟩, ?_, ?_⟩
  · filter_upwards [(((continuous_bdPt b).comp hP.contD).tendsto v₀).eventually (hct.eventually h.near), hk.eq,
      ((continuous_bdPt b).comp hP.contD).continuousAt.preimage_mem_nhds (hWo.mem_nhds hwW)] with u h1 h2 h3
    obtain ⟨h4, h5⟩ := hG _ ⟨h3, bdPt_mem_closure b _⟩
    show j (G • bdPt b (D u)) = E u
    rw [show j (G • bdPt b (D u)) = e.symm (G • bdPt b (D u)) from h1, ← h2]
    have h5' : e (k (bdPt b (D u))) = G • bdPt b (D u) := h5
    have h4' : k (bdPt b (D u)) ∈ e.source := h4
    change e.symm (G • bdPt b (D u)) = k (bdPt b (D u))
    rw [← h5', e.left_inv h4']
  · refine EventuallyEq.trans ?_ (hP.germ_eq hA hk hk')
    filter_upwards [nhdsWithin_le_nhds (hct.eventually h.near), self_mem_nhdsWithin, nhdsWithin_le_nhds (hWo.mem_nhds hwW)] with σ h1 h2 h3
    obtain ⟨h4, h5⟩ := hG _ ⟨h3, subset_closure h2⟩
    show j (G • σ) = k σ
    rw [h1, ← h5, e.left_inv h4]
  · obtain ⟨F'⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece h.mem_hyp)
    obtain ⟨c', hc'⟩ := smul_pol_eq hGX hX₁h F F'
    obtain ⟨φ₀, hφ₀, hs⟩ := h.exists_sector F'
    obtain ⟨ε₀, hε₀, hwid⟩ := HypDegreeZero.exists_width F' (HypDegreeZero.eventually_mem_Z hP he hae h.near)
    have hφ₁ : pol F (Real.pi / 4, φ₀ - c') = bdPt b (D v₀) := by
      refine MulAction.injective G ?_
      show G • pol F (Real.pi / 4, φ₀ - c') = G • bdPt b (D v₀)
      rw [hc', sub_add_cancel, hφ₀, hGp]
    refine ⟨φ₀ - c', hφ₁, ?_, fun ε hε => ?_⟩
    · have e1 : (fun t => j (G • pol F (t, φ₀ - c'))) = fun t => j (pol F' (t, φ₀)) := funext fun t => by rw [hc', sub_add_cancel]
      show Tendsto (fun t => j (G • pol F (t, φ₀ - c'))) _ _
      rw [e1]
      have hπ := Real.pi_pos
      refine h.lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have h2 : Tendsto (fun t : ℝ => pol F' (t, φ₀)) (𝓝 0) (𝓝 (pol F' (0, φ₀))) :=
          ((ConeRecut.continuous_pol F').comp (continuous_id.prodMk continuous_const)).tendsto 0
        rw [ConeRecut.pol_zero] at h2
        exact h2.mono_left nhdsWithin_le_nhds
      · have hp : e (E v₀) ∈ HS.piece 2 (bdPiece b) := by
          rw [← hφ₀]; exact (ConeRecut.pol_mem_bdPiece_iff F' h.mem_hyp (by positivity) (by linarith) φ₀).2 rfl
        obtain ⟨φ₁, k', hk', hpk⟩ := HypFirstCone.exists_dir hp h.mem_hyp F'
        have h3 : ConeRecut.dirVec F' φ₀ = ConeRecut.dirVec F' φ₁ := by
          obtain ⟨-, n, hn⟩ := (ConeRecut.pol_eq_pol_iff F' (v := (Real.pi / 4, φ₀)) (v' := (Real.pi / 4, φ₁))
            ⟨by positivity, by simp only; linarith⟩ ⟨by positivity, by simp only; linarith⟩).1 (hφ₀.trans (HypFirstCone.pol_quarter hk' hpk).symm)
          simp only at hn
          rw [hn, ConeRecut.dirVec, ConeRecut.dirVec, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
        rw [← h3] at hpk
        filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht3
        obtain ⟨s, hs3, h4⟩ := HypFirstCone.pol_eq_ray hp h.mem_hyp hk' hpk ht3
        exact h.geodesic_subset ⟨s, hs3, h4⟩
    · obtain ⟨a', b', t₂, k1, k2, k3, k4, -, k5, k6⟩ := hs (min ε ε₀) (lt_min hε hε₀)
      have hpres : ∀ σ ∈ sector F (Ioo (a' - c') (b' - c')) t₂, G • σ ∈ sector F' (Ioo a' b') t₂ := by
        rintro _ ⟨⟨t, φ⟩, ⟨h1, h2⟩, rfl⟩
        exact ⟨(t, φ + c'), ⟨h1, by constructor <;> linarith [h2.1, h2.2]⟩, (hc' t φ).symm⟩
      have hπ := Real.pi_pos
      refine ⟨a' - c', b' - c', t₂, ⟨by linarith [k1.1], by linarith [k1.2]⟩, by linarith [min_le_left ε ε₀], k3, k4, ?_, ?_, fun φ hφ => ?_⟩
      · exact (k5.comp_smul_preimage (ConeRecut.isOpen_sector F' isOpen_Ioo (by linarith)) G).mono hpres
      · exact fun σ hσ τ hτ hst => MulAction.injective G (k6 (hpres σ hσ) (hpres τ hτ) hst)
      · show j (G • pol F (Real.pi / 4, φ)) ∈ Z
        rw [hc']
        exact hwid φ₀ (φ + c') hφ₀ (by rw [abs_lt]; constructor <;> linarith [k1.1, k1.2, hφ.1, hφ.2, min_le_right ε ε₀])
          ((ConeRecut.pol_mem_bdPiece_iff F' h.mem_hyp (by positivity) (by linarith) _).2 rfl)
  · rw [← hpre]; exact h.hs.comp_smul_preimage ho G
  · rw [← hpre]
    refine h.lim.comp (tendsto_nhdsWithin_iff.2 ⟨?_, self_mem_nhdsWithin⟩)
    have := hc.tendsto X₁
    rw [hGX] at this
    exact this.mono_left nhdsWithin_le_nhds

end Ray

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.HypComplete (gaugeSq horoball)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)

local notation "𝕄" => Causal.Minkowski 2

/-! ## 6. The cut along a ray, with given parameters -/

section Cut

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x : M} {v₀ θ : ℝ}

/-- The sector of a ray, at a given angle and with symmetric sides. -/
theorem IsRay.sector_at (h : IsRay A H Z b E D v₀ X x j) (F : TFrame X) {φ₀ : ℝ} (hφ₀ : pol F (Real.pi / 4, φ₀) = bdPt b (D v₀)) :
    Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x) ∧ ∃ w T : ℝ, 0 < w ∧ Real.pi / 4 < T ∧ T ≤ 3 * Real.pi / 4 ∧
      IsHSMap A (sector F (Ioo (φ₀ - w) (φ₀ + w)) T) j ∧ InjOn j (sector F (Ioo (φ₀ - w) (φ₀ + w)) T) ∧ ∀ φ ∈ Ioo (φ₀ - w) (φ₀ + w), j (pol F (Real.pi / 4, φ)) ∈ Z := by
  have hπ := Real.pi_pos
  obtain ⟨φ₁, h1, h2, h3⟩ := h.sec F
  obtain ⟨-, n, hn⟩ := (ConeRecut.pol_eq_pol_iff F (v := (Real.pi / 4, φ₀)) (v' := (Real.pi / 4, φ₁))
    ⟨by positivity, by simp only; linarith⟩ ⟨by positivity, by simp only; linarith⟩).1 (hφ₀.trans h1.symm)
  simp only at hn
  have hp : ∀ t φ, pol F (t, φ + n * (2 * Real.pi)) = pol F (t, φ) := fun t φ => ConeRecut.pol_add_int F t φ n
  refine ⟨by rw [hn]; simpa only [hp] using h2, ?_⟩
  obtain ⟨a', b', T, k1, -, k3, k4, k5, k6, k7⟩ := h3 1 one_pos
  set w := min (φ₁ - a') (b' - φ₁)
  have hw : 0 < w := lt_min (by linarith [k1.1]) (by linarith [k1.2])
  have hI : ∀ φ ∈ Ioo (φ₀ - w) (φ₀ + w), φ - n * (2 * Real.pi) ∈ Ioo a' b' := fun φ hφ => by
    have h4 := min_le_left (φ₁ - a') (b' - φ₁)
    have h5 := min_le_right (φ₁ - a') (b' - φ₁)
    constructor <;> linarith [hφ.1, hφ.2]
  have hsub : sector F (Ioo (φ₀ - w) (φ₀ + w)) T ⊆ sector F (Ioo a' b') T := by
    rintro _ ⟨⟨t, φ⟩, ⟨m1, m2⟩, rfl⟩
    exact ⟨(t, φ - n * (2 * Real.pi)), ⟨m1, hI φ m2⟩, by rw [← hp, sub_add_cancel]⟩
  refine ⟨w, T, hw, k3, k4, k5.mono hsub, k6.mono hsub, fun φ hφ => ?_⟩
  have := k7 _ (hI φ hφ)
  rwa [← hp, sub_add_cancel] at this

/-- **The cut at a particle along a ray**, for all small parameters and every widening, with the new development. -/
theorem IsRay.exists_cut (h : IsRay A H Z b E D v₀ X x j) (hA : IsSingularHSSurface M A) (hH : H ∈ A.hypRegions b) (hP : IsHypSidePair A Z H b E D)
    (hm : StrictMono D) (hf : ∀ s, D (s + 1) = f (D s)) (hx : HasParticle A x θ) (hθ : θ ≤ 2 * Real.pi) (F : TFrame X) {q : GTilde} (hq : IsPolar b F q) {φ₀ : ℝ}
    (hφ₀ : D v₀ = q (φ₀ / (2 * Real.pi))) :
    0 < θ ∧ ∃ u₀ T₀ : ℝ, 0 < u₀ ∧ 8 * u₀ < θ ∧ Real.pi / 4 < T₀ ∧ ∀ u ∈ Ioc 0 u₀, ∀ t₂ ∈ Ioc (Real.pi / 4) T₀, ∀ η : ℝ ≃ₜ ℝ, IsWidening θ (φ₀ - 2 * u) (φ₀ + 2 * u) η →
      ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (E' : ℝ → U) (D' : ℝ → ℝ),
        IsCircleRecut A Z H b x F θ (φ₀ - 4 * u) (φ₀ - 2 * u) (φ₀ + 2 * u) (φ₀ + 4 * u) ((Real.pi / 4 + t₂) / 2) t₂ j U A' η ∧ (∀ s, (E' s : M) = E s) ∧
        IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b E' D' ∧ StrictMono D' ∧
        (∀ s, D' (s + 1) = (q * GTilde.rot (2 * Real.pi - θ) * q⁻¹ * f) (D' s)) ∧
        (∀ v, f⁻¹ (q ((φ₀ + 3 * u) / (2 * Real.pi))) ≤ D v → D v ≤ q ((φ₀ - 2 * u) / (2 * Real.pi)) → D' v = D v) ∧
        ∀ v, q ((φ₀ - 2 * u) / (2 * Real.pi)) ≤ D v → D v ≤ q ((φ₀ + 3 * u) / (2 * Real.pi)) → D' v = q (η (q⁻¹ (D v) * (2 * Real.pi)) / (2 * Real.pi)) := by
  haveI := hA.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨L, _, C, hC, hCp, rfl⟩ := hx
  have hCp' := (HypFirstCone.exists_link hH h.mem_sing).2 L C hC
  have hθ0 := C.coneAngle_pos_of_timelike hCp
  obtain ⟨hlim, w, T, hw, k1, k2, k3, k4, k5⟩ := h.sector_at F (φ₀ := φ₀) (by rw [← hq, hφ₀])
  set u₀ := min (w / 4) (C.coneAngle / 16)
  have hu₀ : 0 < u₀ := lt_min (by positivity) (by positivity)
  have hu1 : u₀ ≤ w / 4 := min_le_left _ _
  have hu2 : u₀ ≤ C.coneAngle / 16 := min_le_right _ _
  refine ⟨hθ0, u₀, T, hu₀, by linarith, k1, fun u hu t₂ ht₂ η hη => ?_⟩
  have h0 := hu.1
  have h1 := hu.2
  have h2 := ht₂.1
  have h3 := ht₂.2
  have hsub : sector F (Ioo (φ₀ - 4 * u) (φ₀ + 4 * u)) t₂ ⊆ sector F (Ioo (φ₀ - w) (φ₀ + w)) T :=
    image_mono (Set.prod_mono (Ioo_subset_Ioo_right h3) (Ioo_subset_Ioo (by linarith) (by linarith)))
  have hj := k3.mono hsub
  have hi := k4.mono hsub
  have hZ : ∀ φ ∈ Ioo (φ₀ - 4 * u) (φ₀ + 4 * u), j (pol F (Real.pi / 4, φ)) ∈ Z := fun φ hφ => k5 φ ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
  obtain ⟨U, A', hR⟩ := exists_isConeRecut_widen hA hC hCp' hθ h.mem_hyp F (a' := φ₀ - 4 * u) (a := φ₀ - 2 * u) (b := φ₀ + 2 * u) (b' := φ₀ + 4 * u) (by linarith) (by linarith)
    (by linarith) (by linarith) (t₁ := (Real.pi / 4 + t₂) / 2) (t₂ := t₂) (by linarith) (by linarith) (by linarith) hj hi (φ₀ := φ₀) ⟨by linarith, by linarith⟩ hlim hη
  have S : IsCircleRecut A Z H b x F C.coneAngle (φ₀ - 4 * u) (φ₀ - 2 * u) (φ₀ + 2 * u) (φ₀ + 4 * u) ((Real.pi / 4 + t₂) / 2) t₂ j U A' η :=
    ⟨hA, h.mem_hyp, hH, h.mem_sing.1, hθ, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, hj, hi, hZ, hR⟩
  obtain ⟨s, hsc, hs⟩ := exists_matched_arc hP h.mem_hyp hf h2 (by linarith) hj hi hZ (a₁ := φ₀ - 3 * u) (b₁ := φ₀ + 3 * u) (by linarith) (by linarith) (by linarith) hq
    (φ₀ := φ₀) ⟨by linarith, by linarith⟩ hφ₀ h.near
  obtain ⟨E', D', m1, m2, m3, m4, m5, m6⟩ := exists_pair_recut S hP hm hf (a₁ := φ₀ - 3 * u) (b₁ := φ₀ + 3 * u) (by linarith) (by linarith) (by linarith) (by linarith) hsc hs
  exact ⟨U, A', E', D', S, m1, m2, m3, m4, m5, m6⟩

end Cut

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle

local notation "𝕄" => Causal.Minkowski 2

/-! ## 7. Two discs which are the same, seen from their circles -/

section Same

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {H Z : Set M} {K W : Set N} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {Φ : M → N}

/-- **`Φ` carries the closed disc of `A` to the one of `B`**, an isomorphism inside, and the photon developed at `y` to the photon developed at `y`. -/
structure IsSame (A : SingularHSStructure M) (H : Set M) (E : ℝ → M) (D : ℝ → ℝ) (B : SingularHSStructure N) (K : Set N) (E₂ : ℝ → N) (D₂ : ℝ → ℝ) (Φ : M → N) : Prop where
  cont : ContinuousOn Φ (closure H)
  inj : InjOn Φ (closure H)
  image : Φ '' H = K
  circle : ∀ u v, D u = D₂ v → Φ (E u) = E₂ v
  sing : ∀ z ∈ H, Φ z ∈ B.sing ↔ z ∈ A.sing
  iso : ∀ z ∈ H, z ∉ A.sing → ∀ e ∈ A.atlas, z ∈ e.source → ∀ e' ∈ B.atlas, Φ z ∈ e'.source → ∃ G : Causal.Flat.lorentz 2, ∀ᶠ y in 𝓝 z, e' (Φ y) = G • e y

/-- An HS-map into `H` followed by `Φ`. -/
theorem IsSame.comp_isHSMap (h : IsSame A H E D B K E₂ D₂ Φ) {S : Set (HS 2)} {k : HS 2 → M} (hk : IsHSMap A S k) (hm : MapsTo k S H) :
    IsHSMap B S fun σ => Φ (k σ) := by
  refine ⟨h.cont.comp hk.1 fun σ hσ => subset_closure (hm hσ), fun σ hσ => ?_⟩
  have hs := (hk.2 σ hσ).1
  refine ⟨fun hc => hs ((h.sing _ (hm hσ)).1 hc), fun e' he' hσe' => ?_⟩
  obtain ⟨e, he, hσe⟩ := A.exists_chart hs
  obtain ⟨G, hG⟩ := (hk.2 σ hσ).2 e he hσe
  obtain ⟨g, hg⟩ := h.iso _ (hm hσ) hs e he hσe e' he' hσe'
  refine ⟨g * G, ?_⟩
  have hc : Tendsto k (𝓝[S] σ) (𝓝 (k σ)) := hk.1 σ hσ
  filter_upwards [hG, hc.eventually hg] with τ h1 h2
  rw [h2, h1, mul_smul]

/-- **A side map followed by `Φ` is a side map.** -/
theorem IsSame.comp_isSideMap (h : IsSame A H E D B K E₂ D₂ Φ) (hD : IsOpenMap D) (hD₂ : Continuous D₂) {u v : ℝ} (huv : D u = D₂ v)
    {V : Set (HS 2)} {k : HS 2 → M} (hk : IsSideMap A H b E D u V k) : IsSideMap B K b E₂ D₂ v V fun σ => Φ (k σ) := by
  have hkcl : MapsTo k (V ∩ closure (HS.piece 2 (hypPiece b))) (closure H) := by
    have h1 : V ∩ closure (HS.piece 2 (hypPiece b)) ⊆ closure (V ∩ HS.piece 2 (hypPiece b)) := hk.isOpen.inter_closure
    intro σ hσ
    have h2 := (hk.cont σ hσ).mono (inter_subset_inter_right V (subset_closure (s := HS.piece 2 (hypPiece b))))
    exact h2.mem_closure (h1 hσ) hk.maps
  refine ⟨hk.isOpen, by rw [← huv]; exact hk.mem, h.cont.comp hk.cont hkcl, fun σ hσ τ hτ hst => hk.inj hσ hτ (h.inj (hkcl hσ) (hkcl hτ) hst), h.comp_isHSMap hk.hs hk.maps,
    fun σ hσ => h.image ▸ mem_image_of_mem Φ (hk.maps hσ), ?_⟩
  have h1 : ∀ᶠ y in 𝓝 (D₂ v), ∃ u', D u' = y ∧ k (bdPt b (D u')) = E u' := by
    rw [← huv]
    filter_upwards [hD.image_mem_nhds hk.eq] with y hy
    obtain ⟨u', h2, h3⟩ := hy
    exact ⟨u', h3, h2⟩
  filter_upwards [hD₂.continuousAt.eventually h1] with v' hv'
  obtain ⟨u', h2, h3⟩ := hv'
  show Φ (k (bdPt b (D₂ v'))) = E₂ v'
  rw [← h2, h3]; exact h.circle u' v' h2

end Same

section Widened

variable {M : Type*} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {X : HS 2} {F : TFrame X} {j : HS 2 → M} {x : M} {θ a' a b₁ b' t₁ t₂ : ℝ}
  {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {η : ℝ ≃ₜ ℝ}

/-- A value of an HS-map in a region of sign `b` comes from `ℍ²_b`. -/
theorem mem_hyp_of_mem (hH : H ∈ A.hypRegions b) {S : Set (HS 2)} (hj : IsHSMap A S j) {σ : HS 2} (hσ : σ ∈ S) (h : j σ ∈ H) : σ ∈ HS.piece 2 (hypPiece b) := by
  obtain ⟨y, -, rfl⟩ := hH
  have h1 : j σ ∈ A.hypPart b := connectedComponentIn_subset _ _ h
  have hs := (hj.2 σ hσ).1
  have h2 : j σ ∈ A.regPiece (hypPiece b) := h1.resolve_right fun hc => hs (A.singPiece_subset_sing _ hc)
  obtain ⟨e, he, hσe⟩ := A.exists_chart hs
  obtain ⟨G, hG⟩ := (hj.2 σ hσ).2 e he hσe
  have h3 := (SingularHSStructure.mem_regPiece_iff_region he hσe).1 h2
  rw [hG.self_of_nhdsWithin hσ, HS.region_smul, ← HS.mem_piece_iff_region] at h3
  exact h3

/-- **The widened sector is a side map of `A'`**, in the angles `q`. -/
theorem isSideMap_widened (S : IsCircleRecut A Z H b x F θ a' a b₁ b' t₁ t₂ j U A' η) (hP : IsHypSidePair A Z H b E D) {q : GTilde} (hq : IsPolar b F q) {E' : ℝ → U} (hE' : ∀ s, (E' s : M) = E s)
    {D' ang : ℝ → ℝ} {v : ℝ} (hv : ∀ᶠ s in 𝓝 v, ang s ∈ Ioo a' b' ∧ E s = j (pol F (Real.pi / 4, ang s)) ∧ D' s = q (η (ang s) / (2 * Real.pi))) :
    ∃ k : HS 2 → U, IsSideMap A' (Subtype.val ⁻¹' H) b E' D' v (sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁) k ∧ IsHSMap A' (sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁) k ∧
      ∀ t ∈ Ioo 0 t₁, ∀ φ ∈ Ioo a' b', (k (pol F (t, η φ)) : M) = j (pol F (t, φ)) := by
  have hπ := Real.pi_pos
  have hjt : IsHSMap A (sector F (Ioo a' b') t₁) j := S.isHSMap.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S.t₁_lt_t₂.le) le_rfl))
  have hv0 := hv.self_of_nhds
  have hjH : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H := mapsTo_sector S.mem_regions hP S.mem_hyp S.lt_t₁ S.t₁_lt hjt hv0.1 hv0.2.1.symm
  obtain ⟨K, hK, hKi, hKv⟩ := S.recut.exists_isHSMap fun σ hσ => (hjt.2 σ hσ).1
  have hWo : IsOpen (sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁) := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith [S.t₁_lt])
  have hWm : ∀ {s}, ang s ∈ Ioo a' b' → η (ang s) ∈ Ioo a' (b' + (2 * Real.pi - θ)) := fun hs => by
    rw [← S.recut.h_image]; exact mem_image_of_mem _ hs
  refine ⟨K, ⟨hWo, ?_, hK.1.mono inter_subset_left, hKi.mono inter_subset_left, hK.mono inter_subset_left, ?_, ?_⟩, hK, hKv⟩
  · show bdPt b (D' v) ∈ _
    rw [hv0.2.2, hq]; exact pol_mem_sector S.lt_t₁ (hWm hv0.1)
  · rintro _ ⟨⟨⟨t, ψ⟩, ⟨ht, hψ⟩, rfl⟩, hH⟩
    have ht4 := (ConeRecut.pol_mem_hypPiece_iff F S.mem_hyp ht.1.le (ht.2.trans S.t₁_lt) ψ).1 hH
    have hψ' : ψ ∈ η '' Ioo a' b' := by rw [S.recut.h_image]; exact hψ
    obtain ⟨φ, hφ, rfl⟩ := hψ'
    show (K (pol F (t, η φ)) : M) ∈ H
    rw [hKv t ht φ hφ]
    exact hjH ⟨(t, φ), ⟨⟨ht.1, ht4⟩, hφ⟩, rfl⟩
  · filter_upwards [hv] with s hs
    refine Subtype.ext ?_
    show (K (bdPt b (D' s)) : M) = _
    rw [hs.2.2, hq, hKv _ ⟨by positivity, S.lt_t₁⟩ _ hs.1, hE', hs.2.1]

end Widened

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle

local notation "𝕄" => Causal.Minkowski 2

section Up

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {A : SingularHSStructure M} {B : SingularHSStructure N} {H Z : Set M} {K W : Set N} {b : Bool}
  {E : ℝ → M} {D : ℝ → ℝ} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {X : HS 2} {F : TFrame X} {x : M} {y : N} {θ a' a b₁ b' t₁ t₂ : ℝ} {j : HS 2 → M} {k : HS 2 → N}
  {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {V : TopologicalSpace.Opens N} {B' : SingularHSStructure V} {η : ℝ ≃ₜ ℝ} {q : GTilde}
  {E' : ℝ → U} {D' : ℝ → ℝ} {E₂' : ℝ → V} {D₂' : ℝ → ℝ} {Φ' : U → V} {ang ang₂ : ℝ → ℝ} {v v₂ φ₀ : ℝ}

/-- **If the two discs are the same after one and the same cut, they are the same.** -/
theorem IsSame.up [T2Space N] (S₁ : IsCircleRecut A Z H b x F θ a' a b₁ b' t₁ t₂ j U A' η) (S₂ : IsCircleRecut B W K b y F θ a' a b₁ b' t₁ t₂ k V B' η)
    (hP₁ : IsHypSidePair A Z H b E D) (hP₂ : IsHypSidePair B W K b E₂ D₂) (hq : IsPolar b F q) (hE' : ∀ s, (E' s : M) = E s) (hE₂' : ∀ s, (E₂' s : N) = E₂ s)
    (hP₁' : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b E' D') (hP₂' : IsHypSidePair B' (Subtype.val ⁻¹' W) (Subtype.val ⁻¹' K) b E₂' D₂')
    (hv : ∀ᶠ s in 𝓝 v, ang s ∈ Ioo a' b' ∧ E s = j (pol F (Real.pi / 4, ang s)) ∧ D' s = q (η (ang s) / (2 * Real.pi)))
    (hv₂ : ∀ᶠ s in 𝓝 v₂, ang₂ s ∈ Ioo a' b' ∧ E₂ s = k (pol F (Real.pi / 4, ang₂ s)) ∧ D₂' s = q (η (ang₂ s) / (2 * Real.pi)))
    (hvv : D v = D₂ v₂) (hDD : ∀ s t, D s = D₂ t → D' s = D₂' t) (hφ₀ : φ₀ ∈ Ioo a' b') (hxs : x ∈ A.sing) (hys : y ∈ B.sing)
    (hl₁ : Tendsto (fun t => j (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 x)) (hl₂ : Tendsto (fun t => k (pol F (t, φ₀))) (𝓝[>] 0) (𝓝 y))
    (h' : IsSame A' (Subtype.val ⁻¹' H) E' D' B' (Subtype.val ⁻¹' K) E₂' D₂' Φ') :
    ∃ Φ : M → N, IsSame A H E D B K E₂ D₂ Φ ∧ Φ x = y ∧ ∀ z : U, (z : M) ∈ closure H → Φ z = Φ' z := by
  classical
  have hπ := Real.pi_pos
  have hU := S₁.closure_subset
  have hV := S₂.closure_subset
  have hHU : H ⊆ U := subset_closure.trans hU
  have hHo := S₁.isSurface.isOpen_of_mem_hypRegions S₁.mem_regions
  have hoe : IsOpenEmbedding (Subtype.val : U → M) := U.isOpen.isOpenEmbedding_subtypeVal
  have hcl : closure (Subtype.val ⁻¹' H : Set U) = Subtype.val ⁻¹' closure H :=
    (hoe.isOpenMap.preimage_closure_eq_closure_preimage continuous_subtype_val H).symm
  set Φ : M → N := fun m => if hm : m ∈ U then (Φ' ⟨m, hm⟩ : N) else y with hΦdef
  have hΦ : ∀ z : U, Φ z = Φ' z := fun z => by simp only [hΦdef, dif_pos z.2]
  -- the widened sectors correspond
  obtain ⟨K₁, c1, c2, c3⟩ := isSideMap_widened S₁ hP₁ hq hE' hv
  obtain ⟨K₂, d1, d2, d3⟩ := isSideMap_widened S₂ hP₂ hq hE₂' hv₂
  have hDv := hDD v v₂ hvv
  have g1 := hP₂'.germ_eq S₂.recut.isSingularHSSurface (h'.comp_isSideMap hP₁'.isOpenMap hP₂'.contD hDv c1) d1
  set W₀ := sector F (Ioo a' (b' + (2 * Real.pi - θ))) (Real.pi / 4) with hW₀
  have hW₀s : W₀ ⊆ sector F (Ioo a' (b' + (2 * Real.pi - θ))) t₁ ∩ HS.piece 2 (hypPiece b) := by
    rintro _ ⟨⟨t, φ⟩, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨(t, φ), ⟨⟨h1.1, h1.2.trans S₁.lt_t₁⟩, h2⟩, rfl⟩, (ConeRecut.pol_mem_hypPiece_iff F S₁.mem_hyp h1.1.le (by linarith [h1.2]) φ).2 h1.2⟩
  have hW₀o : IsOpen W₀ := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  have hW₀c : IsPreconnected W₀ := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ (ConeRecut.continuous_pol F).continuousOn
  have hv0 := hv.self_of_nhds
  have hηv : η (ang v) ∈ Ioo a' (b' + (2 * Real.pi - θ)) := by rw [← S₁.recut.h_image]; exact mem_image_of_mem _ hv0.1
  haveI : T2Space V := inferInstance
  have hEq : ∀ σ ∈ W₀, Φ' (K₁ σ) = K₂ σ := by
    have e1 : IsHSMap B' W₀ fun σ => Φ' (K₁ σ) := h'.comp_isHSMap (c1.hs.mono hW₀s) fun σ hσ => c1.maps (hW₀s hσ)
    have e2 : IsHSMap B' W₀ K₂ := d1.hs.mono hW₀s
    -- a point of `W₀` near the photon
    have e3 : Tendsto (fun t : ℝ => pol F (t, η (ang v))) (𝓝[<] (Real.pi / 4)) (𝓝[HS.piece 2 (hypPiece b)] bdPt b (D₂' v₂)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have h1 : bdPt b (D₂' v₂) = pol F (Real.pi / 4, η (ang v)) := by rw [← hDv, hv0.2.2, hq]
        rw [h1]
        exact (((ConeRecut.continuous_pol F).comp (continuous_id.prodMk continuous_const)).tendsto (Real.pi / 4)).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht
        exact (ConeRecut.pol_mem_hypPiece_iff F S₁.mem_hyp ht.1.le (by linarith [ht.2]) _).2 ht.2
    obtain ⟨O, hO, hOO⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 g1
    obtain ⟨O', hO'O, hO'o, hO'm⟩ := mem_nhds_iff.1 hO
    have e4 := (e3.eventually (inter_mem (mem_nhdsWithin_of_mem_nhds (hO'o.mem_nhds hO'm)) self_mem_nhdsWithin)).and (Ioo_mem_nhdsLT (show (0 : ℝ) < Real.pi / 4 by positivity))
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ := e4.exists
    have h4 : pol F (t, η (ang v)) ∈ W₀ := ⟨(t, η (ang v)), ⟨h3, hηv⟩, rfl⟩
    exact e1.eqOn e2 hW₀o hW₀c h4 (by
      filter_upwards [hO'o.mem_nhds h1, (isOpen_hyp b).mem_nhds h2] with σ h5 h6
      exact hOO ⟨hO'O h5, h6⟩)
  -- so the sectors correspond
  have hjt : IsHSMap A (sector F (Ioo a' b') t₁) j := S₁.isHSMap.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S₁.t₁_lt_t₂.le) le_rfl))
  have hkt : IsHSMap B (sector F (Ioo a' b') t₁) k := S₂.isHSMap.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S₂.t₁_lt_t₂.le) le_rfl))
  have hjH : MapsTo j (sector F (Ioo a' b') (Real.pi / 4)) H := mapsTo_sector S₁.mem_regions hP₁ S₁.mem_hyp S₁.lt_t₁ S₁.t₁_lt hjt hv0.1 hv0.2.1.symm
  have hkH : MapsTo k (sector F (Ioo a' b') (Real.pi / 4)) K :=
    mapsTo_sector S₂.mem_regions hP₂ S₂.mem_hyp S₂.lt_t₁ S₂.t₁_lt hkt hv₂.self_of_nhds.1 hv₂.self_of_nhds.2.1.symm
  have hjk : ∀ t ∈ Ioo 0 (Real.pi / 4), ∀ φ ∈ Ioo a' b', Φ (j (pol F (t, φ))) = k (pol F (t, φ)) := fun t ht φ hφ => by
    have ht' : t ∈ Ioo 0 t₁ := ⟨ht.1, ht.2.trans S₁.lt_t₁⟩
    have h1 : pol F (t, η φ) ∈ W₀ := ⟨(t, η φ), ⟨ht, by rw [← S₁.recut.h_image]; exact mem_image_of_mem _ hφ⟩, rfl⟩
    rw [← c3 t ht' φ hφ, ← d3 t ht' φ hφ, hΦ, hEq _ h1]
  have hS₀o : IsOpen (sector F (Ioo a' b') (Real.pi / 4)) := ConeRecut.isOpen_sector F isOpen_Ioo (by linarith)
  -- heights
  have hhgt : ∀ {t φ}, t ∈ Ioo 0 t₁ → φ ∈ Ioo a' b' → j (pol F (t, φ)) ∈ H → t < Real.pi / 4 := fun {t φ} ht hφ hc =>
    (ConeRecut.pol_mem_hypPiece_iff F S₁.mem_hyp ht.1.le (ht.2.trans S₁.t₁_lt) φ).1 (mem_hyp_of_mem S₁.mem_regions hjt ⟨(t, φ), ⟨ht, hφ⟩, rfl⟩ hc)
  have hhgt₂ : ∀ {t φ}, t ∈ Ioo 0 t₁ → φ ∈ Ioo a' b' → k (pol F (t, φ)) ∈ K → t < Real.pi / 4 := fun {t φ} ht hφ hc =>
    (ConeRecut.pol_mem_hypPiece_iff F S₂.mem_hyp ht.1.le (ht.2.trans S₂.t₁_lt) φ).1 (mem_hyp_of_mem S₂.mem_regions hkt ⟨(t, φ), ⟨ht, hφ⟩, rfl⟩ hc)
  -- the first properties
  have hcont : ContinuousOn Φ (closure H) := by
    have h1 : ContinuousOn (fun z : U => (Φ' z : N)) (Subtype.val ⁻¹' closure H) := by
      rw [← hcl]; exact continuous_subtype_val.comp_continuousOn h'.cont
    intro m hm
    have h2 := (h1 ⟨m, hU hm⟩ hm)
    have h3 : Tendsto (Φ ∘ Subtype.val) (𝓝[Subtype.val ⁻¹' closure H] (⟨m, hU hm⟩ : U)) (𝓝 (Φ m)) := by
      rw [show Φ m = (Φ' ⟨m, hU hm⟩ : N) from hΦ ⟨m, hU hm⟩]
      exact h2.congr' (Eventually.of_forall fun z => (hΦ z).symm)
    have h4 : map Subtype.val (𝓝[Subtype.val ⁻¹' closure H] (⟨m, hU hm⟩ : U)) = 𝓝[closure H] m := by
      exact hoe.map_nhdsWithin_preimage_eq _ _
    rw [← tendsto_map'_iff, h4] at h3
    exact h3
  have hinj : InjOn Φ (closure H) := fun m hm m' hm' hmm => by
    have h1 : Φ' ⟨m, hU hm⟩ = Φ' ⟨m', hU hm'⟩ := Subtype.ext (by rw [← hΦ, ← hΦ]; exact hmm)
    exact congrArg Subtype.val (h'.inj (by rw [hcl]; exact hm) (by rw [hcl]; exact hm') h1)
  have himg : Φ '' H = K := by
    ext n
    constructor
    · rintro ⟨m, hm, rfl⟩
      have : Φ' ⟨m, hHU hm⟩ ∈ (Subtype.val ⁻¹' K : Set V) := h'.image ▸ mem_image_of_mem _ hm
      rw [show Φ m = (Φ' ⟨m, hHU hm⟩ : N) from hΦ ⟨m, hHU hm⟩]; exact this
    · intro hn
      have : (⟨n, hV (subset_closure hn)⟩ : V) ∈ Φ' '' (Subtype.val ⁻¹' H) := by rw [h'.image]; exact hn
      obtain ⟨m, hm, hmn⟩ := this
      exact ⟨m, hm, by rw [hΦ, hmn]⟩
  have hxy : Φ x = y := by
    have hxH : x ∈ closure H := subset_closure S₁.mem_H
    have h1 : ContinuousAt Φ x := (hcont x hxH).continuousAt (mem_of_superset (hHo.mem_nhds S₁.mem_H) subset_closure)
    refine tendsto_nhds_unique (h1.tendsto.comp hl₁) (hl₂.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < Real.pi / 4 by positivity)] with t ht
    exact (hjk t ht φ₀ hφ₀).symm
  have hsing : ∀ z : U, z ∈ A'.sing ↔ (z : M) ∈ A.sing ∧ (z : M) ≠ x := fun z => by rw [S₁.recut.sing_eq]; rfl
  have hsing₂ : ∀ z : V, z ∈ B'.sing ↔ (z : N) ∈ B.sing ∧ (z : N) ≠ y := fun z => by rw [S₂.recut.sing_eq]; rfl
  have hne : ∀ z ∈ H, z ≠ x → Φ z ≠ y := fun z hz hzx hc => hzx (hinj (subset_closure hz) (subset_closure S₁.mem_H) (by rw [hc, hxy]))
  refine ⟨Φ, ⟨hcont, hinj, himg, fun s t hst => ?_, fun z hz => ?_, fun z hz hzs e he hze e' he' hze' => ?_⟩, hxy, fun z _ => hΦ z⟩
  · rw [← hE', hΦ, h'.circle s t (hDD s t hst), hE₂']
  · by_cases hzx : z = x
    · rw [hzx, hxy]
      exact iff_of_true hys hxs
    · have h1 := h'.sing ⟨z, hHU hz⟩ hz
      rw [hsing, hsing₂, ← hΦ] at h1
      exact ⟨fun h => (h1.1 ⟨h, hne z hz hzx⟩).1, fun h => (h1.2 ⟨h, hzx⟩).1⟩
  · by_cases hzj : z ∈ j '' sector F (Ioo a' b') t₁
    · obtain ⟨_, ⟨⟨t, φ⟩, ⟨ht, hφ⟩, rfl⟩, rfl⟩ := hzj
      have ht4 := hhgt ht hφ hz
      have hσ : pol F (t, φ) ∈ sector F (Ioo a' b') (Real.pi / 4) := ⟨(t, φ), ⟨⟨ht.1, ht4⟩, hφ⟩, rfl⟩
      have hj₀ : IsHSMap A (sector F (Ioo a' b') (Real.pi / 4)) j := hjt.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S₁.lt_t₁.le) le_rfl))
      have hk₀ : IsHSMap B (sector F (Ioo a' b') (Real.pi / 4)) k := hkt.mono (image_mono (Set.prod_mono (Ioo_subset_Ioo_right S₁.lt_t₁.le) le_rfl))
      obtain ⟨G, hG⟩ := hj₀.reading hS₀o hσ he hze
      have hjk0 := hjk t ⟨ht.1, ht4⟩ φ hφ
      obtain ⟨g, hg⟩ := hk₀.reading hS₀o hσ he' (by rw [← hjk0]; exact hze')
      refine ⟨g * G⁻¹, ?_⟩
      have h1 := hj₀.image_mem_nhds hS₀o hσ (inter_mem (hS₀o.mem_nhds hσ) (hG.and hg))
      filter_upwards [h1] with m hm
      obtain ⟨_, ⟨⟨⟨t', φ'⟩, ⟨ht', hφ'⟩, rfl⟩, h2, h3⟩, rfl⟩ := hm
      rw [hjk t' ht' φ' hφ', h3, h2, mul_smul, inv_smul_smul]
    · have hzx : z ≠ x := fun hc => hzs (hc ▸ hxs)
      have hout : z ∉ insert x (j '' sector F (Icc a b₁) t₁) := by
        rintro (h1 | ⟨_, ⟨⟨t, φ⟩, ⟨ht, hφ⟩, rfl⟩, h1⟩)
        · exact hzx h1
        · exact hzj (h1 ▸ ⟨_, ⟨(t, φ), ⟨ht, Icc_subset_Ioo S₁.lt_a S₁.lt_b' hφ⟩, rfl⟩, rfl⟩)
      have hout₂ : Φ z ∉ insert y (k '' sector F (Icc a b₁) t₁) := by
        rintro (h1 | ⟨_, ⟨⟨t, φ⟩, ⟨ht, hφ⟩, rfl⟩, h1⟩)
        · exact hne z hz hzx h1
        · have hφ' := Icc_subset_Ioo S₁.lt_a S₁.lt_b' hφ
          have ht4 := hhgt₂ ht hφ' (by rw [h1]; exact himg ▸ mem_image_of_mem Φ hz)
          rw [← hjk t ⟨ht.1, ht4⟩ φ hφ'] at h1
          have h2 := hinj (subset_closure (hjH ⟨(t, φ), ⟨⟨ht.1, ht4⟩, hφ'⟩, rfl⟩)) (subset_closure hz) h1
          exact hzj (h2 ▸ ⟨_, ⟨(t, φ), ⟨ht, hφ'⟩, rfl⟩, rfl⟩)
      obtain ⟨ψ₁, p1, p2, p3⟩ := S₁.recut.outside
      obtain ⟨ψ₂, r1, r2, r3⟩ := S₂.recut.outside
      set z' : U := ⟨z, hHU hz⟩
      have hz's : z' ∈ ψ₁.source := by rw [p1]; exact hout
      have hw's : Φ' z' ∈ ψ₂.source := by rw [r1]; show (Φ' z' : N) ∉ _; rw [← hΦ]; exact hout₂
      have hz'r : z' ∉ A'.sing := fun hc => hzs ((hsing _).1 hc).1
      have hw'r : Φ' z' ∉ B'.sing := fun hc => hz'r ((h'.sing z' hz).1 hc)
      obtain ⟨e₁, he₁, hze₁⟩ := A'.exists_chart hz'r
      obtain ⟨e₂, he₂, hze₂⟩ := B'.exists_chart hw'r
      obtain ⟨G, hG⟩ := h'.iso z' hz hz'r e₁ he₁ hze₁ e₂ he₂ hze₂
      obtain ⟨g₁, hg₁⟩ := p3.2 z' hz's hz'r e₁ he₁ hze₁ e he (by rw [p2]; exact hze)
      obtain ⟨g₂, hg₂⟩ := r3.2 (Φ' z') hw's hw'r e₂ he₂ hze₂ e' he' (by rw [r2, ← hΦ]; exact hze')
      refine ⟨g₂ * G * g₁⁻¹, ?_⟩
      have hc' : ContinuousAt Φ' z' := (h'.cont z' (by rw [hcl]; exact subset_closure hz)).continuousAt
        (mem_of_superset ((hHo.preimage continuous_subtype_val).mem_nhds (show z' ∈ _ from hz)) (by rw [hcl]; exact preimage_mono subset_closure))
      have h1 : ∀ᶠ m : U in 𝓝 z', e' (Φ m) = (g₂ * G * g₁⁻¹) • e m := by
        filter_upwards [hG, hg₁, hc'.eventually hg₂] with m m1 m2 m3
        rw [p2] at m2
        rw [r2] at m3
        rw [hΦ, m3, m1, m2, mul_smul, mul_smul, inv_smul_smul]
      have h2 := hoe.map_nhds_eq z'
      rw [show (z' : M) = z from rfl] at h2
      rw [← h2, eventually_map]; exact h1

end Up

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)

/-! ## 8. Two discs cut in the same way -/

section Dev

theorem dev_add_int {D : ℝ → ℝ} {f : GTilde} (hf : ∀ s, D (s + 1) = f (D s)) (u : ℝ) (n : ℤ) : D (u + n) = (f ^ n) (D u) := by
  have hp : ∀ u (n : ℕ), D (u + n) = (f ^ n) (D u) := fun u n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have e : f ^ (n + 1) = f * f ^ n := pow_succ' f n
      rw [e, GTilde.coe_mul_apply, ← ih, ← hf]; congr 1; push_cast; ring
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [zpow_natCast]; exact_mod_cast hp u n
  · have := hp (u + ((-(n : ℤ) : ℤ) : ℝ)) n
    push_cast at this ⊢
    rw [show u + -(n : ℝ) + n = u by ring] at this
    rw [zpow_neg, zpow_natCast, this]; exact (GTilde.inv_apply_apply (f ^ n) _).symm

/-- The development after the cut is a function of the one before. -/
theorem dev_match {D D₂ D' D₂' : ℝ → ℝ} {f f' q : GTilde} {α β : ℝ} {g : ℝ → ℝ} (hm : StrictMono D) (hD : Function.Surjective D) (hf : ∀ s, D (s + 1) = f (D s)) (hf₂ : ∀ s, D₂ (s + 1) = f (D₂ s))
    (hf' : ∀ s, D' (s + 1) = f' (D' s)) (hf₂' : ∀ s, D₂' (s + 1) = f' (D₂' s))
    (h1 : ∀ v, f⁻¹ (q β) ≤ D v → D v ≤ q α → D' v = D v) (h2 : ∀ v, q α ≤ D v → D v ≤ q β → D' v = g (D v))
    (k1 : ∀ v, f⁻¹ (q β) ≤ D₂ v → D₂ v ≤ q α → D₂' v = D₂ v) (k2 : ∀ v, q α ≤ D₂ v → D₂ v ≤ q β → D₂' v = g (D₂ v)) (s t : ℝ) (hst : D s = D₂ t) : D' s = D₂' t := by
  obtain ⟨w, hw⟩ := hD (q β)
  set n := ⌊w - s⌋
  have h3 : s + n ≤ w := by linarith [Int.floor_le (w - s)]
  have h4 : w - 1 ≤ s + n := by linarith [Int.sub_one_lt_floor (w - s)]
  have h5 : D (s + n) = D₂ (t + n) := by rw [dev_add_int hf, dev_add_int hf₂, hst]
  have h6 : D (s + n) ≤ q β := hw ▸ hm.monotone h3
  have h7 : f⁻¹ (q β) ≤ D (s + n) := by
    have e : f⁻¹ (q β) = D (w - 1) := by rw [← hw, show D w = f (D (w - 1)) by rw [← hf, sub_add_cancel], GTilde.inv_apply_apply]
    rw [e]; exact hm.monotone h4
  have h8 : D' (s + n) = D₂' (t + n) := by
    rcases le_total (D (s + n)) (q α) with h | h
    · rw [h1 _ h7 h, k1 _ (h5 ▸ h7) (h5 ▸ h), h5]
    · rw [h2 _ h h6, k2 _ (h5 ▸ h) (h5 ▸ h6), h5]
  rw [dev_add_int hf', dev_add_int hf₂'] at h8
  exact (GTilde.strictMono (f' ^ n)).injective h8

end Dev

section Disc

universe u w

/-- A disc with the development of its circle: increasing, onto, and regular. -/
structure IsDevDisc {M : Type u} [TopologicalSpace M] (A : SingularHSStructure M) (H Z : Set M) (b : Bool) (E : ℝ → M) (D : ℝ → ℝ) (f : GTilde) : Prop where
  surface : IsSingularHSSurface M A
  region : H ∈ A.hypRegions b
  compact : IsCompact (closure H)
  pair : IsHypSidePair A Z H b E D
  mono : StrictMono D
  onto : Function.Surjective D
  hol : ∀ s, D (s + 1) = f (D s)
  reg : ∀ s, E s ∉ A.sing

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x : M} {v₀ θ : ℝ}
  {N : Type w} [TopologicalSpace N] {B : SingularHSStructure N} {K W : Set N} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {k : HS 2 → N} {y : N} {v₂ : ℝ}

/-- No particle: the chart continues to all of `ℍ²_b`. -/
theorem IsDevDisc.exists_full (h : IsDevDisc A H Z b E D f) (h0 : H ∩ A.sing = ∅) : ∃ j : HS 2 → M, IsHSMap A (HS.piece 2 (hypPiece b)) j ∧
    ∃ a N k, IsSideMap A H b E D a N k ∧ EqOn j k (N ∩ HS.piece 2 (hypPiece b)) := by
  obtain ⟨N, k, hk⟩ := h.pair.side 0
  have hz : E 0 ∈ closure H := IsCircleRecut.mem_closure_of_pair h.pair 0
  have hzp : E 0 ∈ A.photonPart := AnnulusFullTurn.mem_photonPart_of_regPiece (hk.mem_regPiece (h.reg 0))
  obtain ⟨e, he, hae⟩ := A.exists_chart (h.reg 0)
  rcases HypFirstCone.first_cone h.surface h.region h.compact hz hzp (h.reg 0) he hae with ⟨j, hj, -, hnear⟩ | ⟨c, j, X, x, h'⟩
  · obtain ⟨G, hG, W, hW, hWj⟩ := hk.exists_smul_eqOn he hae hj (hnear.filter_mono nhdsWithin_le_nhds)
    exact ⟨_, hG, 0, W, k, hW, hWj⟩
  · exact absurd h'.mem_sing (by rw [h0]; exact fun h => h)

/-- The extension to the closed disc is injective. -/
theorem injOn_closed (h : IsDevDisc A H Z b E D GTilde.delta) {J : HS 2 → M} (i1 : InjOn j (HS.piece 2 (hypPiece b))) (i2 : j '' HS.piece 2 (hypPiece b) = H)
    (c2 : EqOn J j (HS.piece 2 (hypPiece b))) (c3 : ∀ s, J (bdPt b (D s)) = E s) : InjOn J (closure (HS.piece 2 (hypPiece b))) := by
  have hbd : ∀ σ ∈ HS.piece 2 (bdPiece b), ∃ s, bdPt b (D s) = σ := fun σ hσ => by
    obtain ⟨y, hy⟩ := HypExpDisc.exists_bdPt hσ
    obtain ⟨s, rfl⟩ := h.onto y
    exact ⟨s, hy⟩
  have hin : ∀ σ ∈ HS.piece 2 (hypPiece b), J σ ∈ H := fun σ hσ => by rw [c2 hσ, ← i2]; exact mem_image_of_mem _ hσ
  intro σ hσ τ hτ hst
  rw [HypExpDisc.closure_hyp] at hσ hτ
  rcases hσ with hσ | hσ <;> rcases hτ with hτ | hτ
  · exact i1 hσ hτ (by rw [← c2 hσ, ← c2 hτ, hst])
  · obtain ⟨s, rfl⟩ := hbd τ hτ
    exact absurd (hst ▸ hin σ hσ) (by rw [c3]; exact h.pair.notMem h.surface h.region s)
  · obtain ⟨s, rfl⟩ := hbd σ hσ
    exact absurd (hst ▸ hin τ hτ) (by rw [c3]; exact h.pair.notMem h.surface h.region s)
  · obtain ⟨s, rfl⟩ := hbd σ hσ
    obtain ⟨t, rfl⟩ := hbd τ hτ
    rw [c3, c3] at hst
    obtain ⟨n, hn⟩ := (h.pair.fiber _ _).1 hst
    rw [show s = t + n by linarith, dev_add_int h.hol, GTilde.delta_zpow_apply, bdPt_add_int]
/-- **Two discs without particle are the same.** -/
theorem same_of_regular (h : IsDevDisc A H Z b E D f) (h₂ : IsDevDisc B K W b E₂ D₂ f) (h0 : H ∩ A.sing = ∅) (h0₂ : K ∩ B.sing = ∅) : ∃ Φ : M → N, IsSame A H E D B K E₂ D₂ Φ := by
  classical
  haveI := h.surface.1.t2Space
  haveI := h₂.surface.1.t2Space
  obtain ⟨j, hj, hj0⟩ := h.exists_full h0
  obtain ⟨k, hk, hk0⟩ := h₂.exists_full h0₂
  have hfδ := ScatterProduct.holonomy_eq_delta h.surface h.region h.pair h.mono h.onto h.hol hj hj0
  subst hfδ
  obtain ⟨i1, i2, -, -, i3, -⟩ := HypExpDisc.exp_disc h.surface h.region h.pair h.onto hj hj0
  obtain ⟨-, l2, -, -, -, -⟩ := HypExpDisc.exp_disc h₂.surface h₂.region h₂.pair h₂.onto hk hk0
  obtain ⟨J, c1, c2, c3, -⟩ := HypExpDisc.exists_extension h.surface h.pair h.onto hj hj0
  obtain ⟨J₂, d1, d2, d3, -⟩ := HypExpDisc.exists_extension h₂.surface h₂.pair h₂.onto hk hk0
  obtain ⟨l1, -⟩ := HypExpDisc.exp_disc h₂.surface h₂.region h₂.pair h₂.onto hk hk0
  have hJi := injOn_closed h i1 i2 c2 c3
  have hJi₂ := injOn_closed h₂ l1 l2 d2 d3
  have hJim : J '' closure (HS.piece 2 (hypPiece b)) = closure H := by
    rw [HypExpDisc.closure_hyp, image_union, closure_eq_self_union_frontier, i3, ← i2]
    congr 1
    · exact image_congr fun σ hσ => c2 hσ
    · rw [← h.pair.range]
      ext m
      constructor
      · rintro ⟨σ, hσ, rfl⟩
        obtain ⟨y, hy⟩ := HypExpDisc.exists_bdPt hσ
        obtain ⟨s, rfl⟩ := h.onto y
        exact ⟨s, by rw [← hy]; exact (c3 s).symm⟩
      · rintro ⟨s, rfl⟩
        exact ⟨_, HypExpDisc.bdPt_mem b (D s), c3 s⟩
  haveI : CompactSpace (closure (HS.piece 2 (hypPiece b)) : Set (HS 2)) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  have hJmem : ∀ σ : (closure (HS.piece 2 (hypPiece b)) : Set (HS 2)), J σ ∈ closure H := fun σ => by rw [← hJim]; exact mem_image_of_mem J σ.2
  let g : (closure (HS.piece 2 (hypPiece b)) : Set (HS 2)) ≃ₜ closure H := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun σ => (⟨J σ, hJmem σ⟩ : closure H)) ⟨fun σ τ hst => Subtype.ext (hJi σ.2 τ.2 (congrArg Subtype.val hst)), fun m => by
      obtain ⟨σ, hσ, hm⟩ : (m : M) ∈ J '' closure (HS.piece 2 (hypPiece b)) := by rw [hJim]; exact m.2
      exact ⟨⟨σ, hσ⟩, Subtype.ext hm⟩⟩) ((continuousOn_iff_continuous_restrict.1 c1).subtype_mk hJmem)
  have hg : ∀ σ, (g σ : M) = J σ := fun _ => rfl
  let Φ : M → N := fun m => if hm : m ∈ closure H then J₂ (g.symm ⟨m, hm⟩) else E₂ 0
  have hΦ : ∀ σ ∈ closure (HS.piece 2 (hypPiece b)), Φ (J σ) = J₂ σ := fun σ hσ => by
    have hm : J σ ∈ closure H := hJim ▸ mem_image_of_mem J hσ
    have h1 : g.symm ⟨J σ, hm⟩ = ⟨σ, hσ⟩ := by rw [Homeomorph.symm_apply_eq]; exact Subtype.ext (hg ⟨σ, hσ⟩).symm
    show (if hm : J σ ∈ closure H then J₂ (g.symm ⟨J σ, hm⟩) else E₂ 0) = _
    rw [dif_pos hm, h1]
  have hΦj : ∀ σ ∈ HS.piece 2 (hypPiece b), Φ (j σ) = k σ := fun σ hσ => by rw [← c2 hσ, hΦ σ (subset_closure hσ), d2 hσ]
  have hsur : ∀ m ∈ H, ∃ σ ∈ HS.piece 2 (hypPiece b), j σ = m := fun m hm => by rw [← i2] at hm; exact hm
  have himg : Φ '' H = K := by
    rw [← i2, ← l2, image_image]; exact image_congr hΦj
  refine ⟨Φ, ⟨?_, fun m hm m' hm' hmm => ?_, himg, fun s t hst => ?_, fun z hz => ?_, fun z hz _ e he hze e' he' hze' => ?_⟩⟩
  · rw [continuousOn_iff_continuous_restrict]
    have h1 : Continuous fun m : closure H => J₂ (g.symm m) := (continuousOn_iff_continuous_restrict.1 d1).comp g.symm.continuous
    refine h1.congr fun m => ?_
    show _ = (if hm : (m : M) ∈ closure H then J₂ (g.symm ⟨m, hm⟩) else E₂ 0)
    rw [dif_pos m.2]
  · rw [← hJim] at hm hm'
    obtain ⟨σ, hσ, rfl⟩ := hm
    obtain ⟨τ, hτ, rfl⟩ := hm'
    rw [hΦ σ hσ, hΦ τ hτ] at hmm
    rw [hJi₂ hσ hτ hmm]
  · rw [← c3, hΦ _ (bdPt_mem_closure b _), hst, d3]
  · refine iff_of_false (fun hc => ?_) fun hc => ?_
    · have : Φ z ∈ K ∩ B.sing := ⟨himg ▸ mem_image_of_mem Φ hz, hc⟩
      rw [h0₂] at this; exact this
    · have : z ∈ H ∩ A.sing := ⟨hz, hc⟩
      rw [h0] at this; exact this
  · obtain ⟨σ, hσ, rfl⟩ := hsur z hz
    obtain ⟨G, hG⟩ := hj.reading (isOpen_hyp b) hσ he hze
    obtain ⟨g', hg'⟩ := hk.reading (isOpen_hyp b) hσ he' (by rw [← hΦj σ hσ]; exact hze')
    refine ⟨g' * G⁻¹, ?_⟩
    filter_upwards [hj.image_mem_nhds (isOpen_hyp b) hσ (inter_mem ((isOpen_hyp b).mem_nhds hσ) (hG.and hg'))] with m hm
    obtain ⟨τ, ⟨h1, h2, h3⟩, rfl⟩ := hm
    rw [hΦj τ h1, h3, h2, mul_smul, inv_smul_smul]

end Disc

end

section

open GX.HypExpDisc (IsHSMap IsSideMap IsHypSidePair bdPt isOpen_hyp bdPt_mem_closure continuous_bdPt lorentz_eq_of_arc)
open GX.ConeRecut (IsConeRecut pol sector)
open GX.ConeRecutCircle
open GX.ScatterGlue (HasParticle)
open GX.Scatter (IsTurnLift)

section Cuts

universe u w

variable {M : Type u} [TopologicalSpace M] {A : SingularHSStructure M} {H Z : Set M} {b : Bool} {E : ℝ → M} {D : ℝ → ℝ} {f : GTilde} {X : HS 2} {j : HS 2 → M} {x : M} {v₀ θ : ℝ}
  {N : Type w} [TopologicalSpace N] {B : SingularHSStructure N} {K W : Set N} {E₂ : ℝ → N} {D₂ : ℝ → ℝ} {k : HS 2 → N} {y : N} {v₂ : ℝ}

/-- All the particles of `H` have angles at most `2π`. -/
def Massive (A : SingularHSStructure M) (H : Set M) : Prop := ∀ x ∈ H ∩ A.sing, ∃ θ, HasParticle A x θ ∧ θ ≤ 2 * Real.pi

theorem Massive.anglesLe (h : Massive A H) : HypDegreeZero.AnglesLe A H := fun x hx => by
  obtain ⟨θ, ⟨L, i, C, h1, -, h3⟩, h4⟩ := h x hx
  exact ⟨L, i, C, h1, h3 ▸ h4⟩

/-- The disc after the cut. -/
theorem IsDevDisc.cut (h : IsDevDisc A H Z b E D f) (hM : Massive A H) {F : TFrame X} {a' a b₁ b' t₁ t₂ : ℝ} {U : TopologicalSpace.Opens M} {A' : SingularHSStructure U} {η : ℝ ≃ₜ ℝ}
    (S : IsCircleRecut A Z H b x F θ a' a b₁ b' t₁ t₂ j U A' η) {E' : ℝ → U} {D' : ℝ → ℝ} {f' : GTilde} (hE' : ∀ s, (E' s : M) = E s)
    (hP' : IsHypSidePair A' (Subtype.val ⁻¹' Z) (Subtype.val ⁻¹' H) b E' D') (hm' : StrictMono D') (hf' : ∀ s, D' (s + 1) = f' (D' s)) :
    IsDevDisc A' (Subtype.val ⁻¹' H) (Subtype.val ⁻¹' Z) b E' D' f' ∧ Massive A' (Subtype.val ⁻¹' H) ∧
      (∀ z : U, z ∈ (Subtype.val ⁻¹' H : Set U) ∩ A'.sing ↔ (z : M) ∈ (H ∩ A.sing) \ {x}) ∧ ∀ z : U, (z : M) ∈ (H ∩ A.sing) \ {x} → ∀ θ', HasParticle A (z : M) θ' → HasParticle A' z θ' := by
  obtain ⟨c1, c2, c3, c4⟩ := ScatterProduct.recut_facts S h.compact hM.anglesLe
  have hmem : ∀ z : U, z ∈ (Subtype.val ⁻¹' H : Set U) ∩ A'.sing ↔ (z : M) ∈ (H ∩ A.sing) \ {x} := fun z => by
    rw [← c3]; exact ⟨fun hz => mem_image_of_mem _ hz, fun ⟨z', hz', e⟩ => Subtype.ext e ▸ hz'⟩
  have hpart : ∀ z : U, (z : M) ∈ (H ∩ A.sing) \ {x} → ∀ θ', HasParticle A (z : M) θ' → HasParticle A' z θ' := by
    rintro z hz θ' ⟨L, i, C, h1, h2, h3⟩
    exact ⟨L, i, C, (c4 z ((hmem z).2 hz).2 C).1 h1, h2, h3⟩
  refine ⟨⟨S.recut.isSingularHSSurface, S.mem_hypRegions, c1, hP', hm', S.surjective_of_pair h.pair h.onto hE' hP', hf', fun s hs => ?_⟩, fun z hz => ?_, hmem, hpart⟩
  · rw [S.recut.sing_eq] at hs
    exact h.reg s (hE' s ▸ hs.1)
  · have h1 := (hmem z).1 hz
    obtain ⟨θ', h2, h3⟩ := hM z h1.1
    exact ⟨θ', hpart z h1 θ' h2, h3⟩

/-- The angles of the photons near the ray. -/
theorem eventually_ang {F : TFrame X} {q : GTilde} (hq : IsPolar b F q) (hP : IsHypSidePair A Z H b E D) {φ₀ u : ℝ} (hu : 0 < u) (hφ₀ : D v₀ = q (φ₀ / (2 * Real.pi)))
    (hE : ∀ᶠ s in 𝓝 v₀, j (bdPt b (D s)) = E s) {D' g : ℝ → ℝ}
    (h6 : ∀ v, q ((φ₀ - 2 * u) / (2 * Real.pi)) ≤ D v → D v ≤ q ((φ₀ + 3 * u) / (2 * Real.pi)) → D' v = q (g (q⁻¹ (D v) * (2 * Real.pi)) / (2 * Real.pi))) :
    ∀ᶠ s in 𝓝 v₀, q⁻¹ (D s) * (2 * Real.pi) ∈ Ioo (φ₀ - 4 * u) (φ₀ + 4 * u) ∧ E s = j (pol F (Real.pi / 4, q⁻¹ (D s) * (2 * Real.pi))) ∧
      D' s = q (g (q⁻¹ (D s) * (2 * Real.pi)) / (2 * Real.pi)) := by
  have hπ := Real.pi_pos
  have h1 : Continuous fun s => q⁻¹ (D s) * (2 * Real.pi) := ((GTilde.continuous q⁻¹).comp hP.contD).mul continuous_const
  have h2 : q⁻¹ (D v₀) * (2 * Real.pi) = φ₀ := by rw [hφ₀, GTilde.inv_apply_apply]; field_simp
  have hdiv : ∀ {φ φ' : ℝ}, φ < φ' → q (φ / (2 * Real.pi)) < q (φ' / (2 * Real.pi)) := fun h => GTilde.strictMono q (by gcongr)
  have h3 : ∀ᶠ s in 𝓝 v₀, D s ∈ Ioo (q ((φ₀ - 2 * u) / (2 * Real.pi))) (q ((φ₀ + 3 * u) / (2 * Real.pi))) :=
    hP.contD.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (by rw [hφ₀]; exact hdiv (by linarith)) (by rw [hφ₀]; exact hdiv (by linarith)))
  filter_upwards [hE, h1.continuousAt.preimage_mem_nhds (Ioo_mem_nhds (a := φ₀ - 4 * u) (b := φ₀ + 4 * u) (by rw [h2]; linarith) (by rw [h2]; linarith)), h3] with s k1 k2 k3
  refine ⟨k2, ?_, h6 s k3.1.le k3.2.le⟩
  rw [← hq, mul_div_cancel_right₀ _ (by positivity), GTilde.apply_inv_apply, k1]

/-- **Two discs with a particle of the same angle seen along the same ray are cut in the same way**, and they are the same if the cut discs are. -/
theorem exists_cuts (h : IsDevDisc A H Z b E D f) (hM : Massive A H) (h₂ : IsDevDisc B K W b E₂ D₂ f) (hM₂ : Massive B K) (r : IsRay A H Z b E D v₀ X x j) (r₂ : IsRay B K W b E₂ D₂ v₂ X y k)
    (hv : D v₀ = D₂ v₂) (hx : HasParticle A x θ) (hy : HasParticle B y θ) (hθ : θ ≤ 2 * Real.pi) :
    ∃ (U : TopologicalSpace.Opens M) (A' : SingularHSStructure U) (E' : ℝ → U) (D' : ℝ → ℝ) (V : TopologicalSpace.Opens N) (B' : SingularHSStructure V) (E₂' : ℝ → V) (D₂' : ℝ → ℝ) (ρ : GTilde),
      IsTurnLift (ctr b X) (2 * Real.pi - θ) ρ ∧ H ⊆ U ∧ K ⊆ V ∧
      IsDevDisc A' (Subtype.val ⁻¹' H) (Subtype.val ⁻¹' Z) b E' D' (ρ * f) ∧ IsDevDisc B' (Subtype.val ⁻¹' K) (Subtype.val ⁻¹' W) b E₂' D₂' (ρ * f) ∧
      Massive A' (Subtype.val ⁻¹' H) ∧ Massive B' (Subtype.val ⁻¹' K) ∧
      (∀ z : U, z ∈ (Subtype.val ⁻¹' H : Set U) ∩ A'.sing ↔ (z : M) ∈ (H ∩ A.sing) \ {x}) ∧ (∀ z : V, z ∈ (Subtype.val ⁻¹' K : Set V) ∩ B'.sing ↔ (z : N) ∈ (K ∩ B.sing) \ {y}) ∧
      (∀ z : U, (z : M) ∈ (H ∩ A.sing) \ {x} → ∀ θ', HasParticle A (z : M) θ' → HasParticle A' z θ') ∧
      (∀ z : V, (z : N) ∈ (K ∩ B.sing) \ {y} → ∀ θ', HasParticle B (z : N) θ' → HasParticle B' z θ') ∧ (∀ s t, D s = D₂ t → D' s = D₂' t) ∧
      ∀ Φ' : U → V, IsSame A' (Subtype.val ⁻¹' H) E' D' B' (Subtype.val ⁻¹' K) E₂' D₂' Φ' →
        ∃ Φ : M → N, IsSame A H E D B K E₂ D₂ Φ ∧ Φ x = y ∧ ∀ z : U, (z : M) ∈ closure H → Φ z = Φ' z := by
  haveI := h₂.surface.1.t2Space
  have hπ := Real.pi_pos
  obtain ⟨F⟩ := exists_tFrame (minkQ_lt_zero_of_mem_hypPiece r.mem_hyp)
  obtain ⟨q, hq⟩ := exists_angle F r.mem_hyp
  have hq : IsPolar b F q := hq
  set φ₀ := q⁻¹ (D v₀) * (2 * Real.pi) with hφ₀
  have hφ₁ : D v₀ = q (φ₀ / (2 * Real.pi)) := by rw [hφ₀, mul_div_cancel_right₀ _ (by positivity), GTilde.apply_inv_apply]
  have hφ₂ : D₂ v₂ = q (φ₀ / (2 * Real.pi)) := hv ▸ hφ₁
  obtain ⟨hθ0, u₁, T₁, k1, k2, k3, k4⟩ := r.exists_cut h.surface h.region h.pair h.mono h.hol hx hθ F hq hφ₁
  obtain ⟨-, u₂, T₂, l1, l2, l3, l4⟩ := r₂.exists_cut h₂.surface h₂.region h₂.pair h₂.mono h₂.hol hy hθ F hq hφ₂
  set u := min u₁ u₂
  have hu : 0 < u := lt_min k1 l1
  have hu1 : u ≤ u₁ := min_le_left _ _
  obtain ⟨η, e1, e2, e3, e4⟩ := ConeRecut.exists_widen hθ0 hθ (a := φ₀ - 2 * u) (b := φ₀ + 2 * u) (by linarith) (by linarith)
  obtain ⟨U, A', E', D', S₁, m1, m2, m3, m4, m5, m6⟩ := k4 u ⟨hu, hu1⟩ (min T₁ T₂) ⟨lt_min k3 l3, min_le_left _ _⟩ η ⟨e1, e2, e3, e4⟩
  obtain ⟨V, B', E₂', D₂', S₂, n1, n2, n3, n4, n5, n6⟩ := l4 u ⟨hu, min_le_right _ _⟩ (min T₁ T₂) ⟨lt_min k3 l3, min_le_right _ _⟩ η ⟨e1, e2, e3, e4⟩
  obtain ⟨c1, c2, c3, c4⟩ := h.cut hM S₁ m1 m2 m3 m4
  obtain ⟨d1, d2, d3, d4⟩ := h₂.cut hM₂ S₂ n1 n2 n3 n4
  have hDD := dev_match (f := f) (g := fun t => q (η (q⁻¹ t * (2 * Real.pi)) / (2 * Real.pi))) h.mono h.onto h.hol h₂.hol m4 n4 m5 m6 n5 n6
  refine ⟨U, A', E', D', V, B', E₂', D₂', _, hq.isTurnLift r.mem_hyp _, subset_closure.trans S₁.closure_subset, subset_closure.trans S₂.closure_subset, c1, d1, c2, d2, c3, d3, c4, d4, hDD, fun Φ' h' => ?_⟩
  exact h'.up S₁ S₂ h.pair h₂.pair hq m1 n1 m2 n2 (eventually_ang hq h.pair hu hφ₁ r.near m6) (eventually_ang hq h₂.pair hu hφ₂ r₂.near n6) hv hDD (φ₀ := φ₀)
    ⟨by linarith, by linarith⟩ r.mem_sing.2 r₂.mem_sing.2 (r.sector_at F (by rw [← hq, ← hφ₁])).1 (r₂.sector_at F (by rw [← hq, ← hφ₂])).1

/-- **One particle**: its position is the centre of the holonomy. -/
theorem IsRay.holonomy_of_one (h : IsDevDisc A H Z b E D f) (hM : Massive A H) (r : IsRay A H Z b E D v₀ X x j) (hx : HasParticle A x θ) (hθ : θ ≤ 2 * Real.pi) (h1 : H ∩ A.sing = {x}) :
    IsTurnLift (ctr b X) θ f := by
  obtain ⟨U, A', E', D', -, -, -, -, ρ, hρ, -, -, c1, -, -, -, c3, -⟩ := exists_cuts h hM h hM r r rfl hx hx hθ
  have h0 : (Subtype.val ⁻¹' H : Set U) ∩ A'.sing = ∅ := by
    ext z; rw [c3, h1]; simp
  obtain ⟨j', hj', hj0⟩ := c1.exists_full h0
  have h2 := ScatterProduct.holonomy_eq_delta c1.surface c1.region c1.pair c1.mono c1.onto c1.hol hj' hj0
  obtain ⟨q, hq, rfl⟩ := hρ
  refine ⟨q, hq, ?_⟩
  rw [ScatterProduct.eq_of_recut (f := f) (q := q) (θ := θ) rfl, h2]
  have hc : ∀ g, GTilde.delta * g = g * GTilde.delta := fun g => (Subgroup.mem_center_iff.1 GTilde.delta_mem_center g).symm
  rw [mul_assoc, ← hc, inv_mul_cancel_left]

/-- **Two discs with one particle of the same angle less than `2π` and the same holonomy are the same.** -/
theorem same_of_one (h : IsDevDisc A H Z b E D f) (hM : Massive A H) (h₂ : IsDevDisc B K W b E₂ D₂ f) (hM₂ : Massive B K) (hx : HasParticle A x θ) (hy : HasParticle B y θ) (hθ0 : 0 < θ) (hθ : θ < 2 * Real.pi)
    (h1 : H ∩ A.sing = {x}) (h1₂ : K ∩ B.sing = {y}) : ∃ Φ : M → N, IsSame A H E D B K E₂ D₂ Φ ∧ Φ x = y := by
  obtain ⟨X₁, x₁, j₁, r₁⟩ := exists_first h.surface h.region h.compact h.pair h.onto (by rw [h1]; exact ⟨x, rfl⟩) (h.reg 0)
  obtain ⟨v, hv⟩ := h₂.onto (D 0)
  obtain ⟨X₂, y₁, j₂, r₂⟩ := exists_first h₂.surface h₂.region h₂.compact h₂.pair h₂.onto (by rw [h1₂]; exact ⟨y, rfl⟩) (h₂.reg v)
  obtain rfl : x₁ = x := by have := r₁.mem_sing; rw [h1] at this; exact this
  obtain rfl : y₁ = y := by have := r₂.mem_sing; rw [h1₂] at this; exact this
  have t1 := r₁.toIsRay.holonomy_of_one h hM hx hθ.le h1
  have t2 := r₂.toIsRay.holonomy_of_one h₂ hM₂ hy hθ.le h1₂
  have hX : X₁ = X₂ := by
    refine eq_of_ctr_eq r₁.mem_hyp r₂.mem_hyp ?_
    have h3 : Real.cos θ ≠ 1 := fun hc => by
      rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith) hθ] at hc; exact hθ0.ne' hc
    refine GX.Scatter.eq_of_turn_eq t2.mem_hyp t1.mem_hyp h3 ?_
    rw [← t2.lor_apply, t1.lor_apply, GX.Scatter.turn_self]
  subst hX
  obtain ⟨U, A', E', D', V, B', E₂', D₂', ρ, -, -, -, c1, d1, -, -, c3, d3, -, -, -, hup⟩ := exists_cuts h hM h₂ hM₂ r₁.toIsRay r₂.toIsRay hv.symm hx hy hθ.le
  obtain ⟨Φ', hΦ'⟩ := same_of_regular c1 d1 (by ext z; rw [c3, h1]; simp) (by ext z; rw [d3, h1₂]; simp)
  obtain ⟨Φ, k1, k2, -⟩ := hup Φ' hΦ'
  exact ⟨Φ, k1, k2⟩

/-- **Two discs with two particles, of the same angles and the same holonomy, where one particle is seen along the same ray, are the same.** -/
theorem same_of_two {x' : M} {y' : N} {θ' : ℝ} (h : IsDevDisc A H Z b E D f) (hM : Massive A H) (h₂ : IsDevDisc B K W b E₂ D₂ f) (hM₂ : Massive B K) (r : IsRay A H Z b E D v₀ X x j)
    (r₂ : IsRay B K W b E₂ D₂ v₂ X y k) (hv : D v₀ = D₂ v₂) (hx : HasParticle A x θ) (hy : HasParticle B y θ) (hθ : θ ≤ 2 * Real.pi) (hx' : HasParticle A x' θ') (hy' : HasParticle B y' θ') (h0 : 0 < θ')
    (hθ' : θ' < 2 * Real.pi) (hne : x ≠ x') (hne₂ : y ≠ y') (h1 : H ∩ A.sing = {x, x'}) (h1₂ : K ∩ B.sing = {y, y'}) : ∃ Φ : M → N, IsSame A H E D B K E₂ D₂ Φ ∧ Φ x = y ∧ Φ x' = y' := by
  obtain ⟨U, A', E', D', V, B', E₂', D₂', ρ, -, a1, a2, c1, d1, c2, d2, c3, d3, c4, d4, -, hup⟩ := exists_cuts h hM h₂ hM₂ r r₂ hv hx hy hθ
  have e1 : x' ∈ (H ∩ A.sing) \ {x} := by rw [h1]; exact ⟨Or.inr rfl, hne.symm⟩
  have e2 : y' ∈ (K ∩ B.sing) \ {y} := by rw [h1₂]; exact ⟨Or.inr rfl, hne₂.symm⟩
  set xU : U := ⟨x', a1 e1.1.1⟩
  set yV : V := ⟨y', a2 e2.1.1⟩
  obtain ⟨Φ', p1, p2⟩ := same_of_one c1 c2 d1 d2 (x := xU) (y := yV) (c4 xU e1 θ' hx') (d4 yV e2 θ' hy') h0 hθ'
    (by ext z; rw [c3, h1]; constructor
        · rintro ⟨hz | hz, hz'⟩
          · exact absurd hz hz'
          · exact Subtype.ext hz
        · rintro rfl; rw [← h1]; exact e1)
    (by ext z; rw [d3, h1₂]; constructor
        · rintro ⟨hz | hz, hz'⟩
          · exact absurd hz hz'
          · exact Subtype.ext hz
        · rintro rfl; rw [← h1₂]; exact e2)
  obtain ⟨Φ, q1, q2, q3⟩ := hup Φ' p1
  exact ⟨Φ, q1, q2, by rw [show x' = (xU : M) from rfl, q3 xU (subset_closure e1.1.1), p2]⟩

end Cuts

end

end GX.ScatterPair
