import Causal.CBG.ETTSection4
import Causal.CBG.InitialData
import Causal.ErsSCWitnesses

/-!
# Probe of T-abs-cbg-restart-field

1. `restart_future_of_slice`, `restart_past_of_slice`: how a model with local uniqueness on a slice, and
   no BTZ point, supplies the fields `restart_future`, `restart_past`. Its inputs are the three steps of
   Sbierski's proof of Thm 3.6: `C` is open in `∂U` (Lemma 3.8, first clause), there is a slice
   (`τ_q` maximal on `∂U`), local uniqueness on it (Thm 2.6). The enlargement of `U` and the Cauchy
   property are `Causal.CauchySliceCausal`. `restartSlice_timelikeLine`: a slice exists on the line.
2. The flat geometry satisfies the restarts, and the A3 consumers still apply to it.
3. The two inputs other than the slice hold in every `Geometry` (`sliceUniqueness_of_geometry`,
   `openCorresponding_of_geometry`): they are consequences of the new fields.
4. `sliceRestart_of_geometry`: the fields are the ladder's `slice_restart`.
-/

open Causal Causal.CBG Set TopologicalSpace Topology Filter Function

universe u

namespace RestartProbe

variable {M : Type u} [TopologicalSpace M]

/-- `Σ` is a slice of `U` in the open `N` (Sbierski's `S`, l.681–690 of `Maximal_GHD2.tex`): a Cauchy surface
of `N`, acausal, inside `closure U` and above `S`, meeting `∂U`; and a point of `∂U` above `S` and below `Σ`
is on `Σ` (the maximality of `τ_q`). -/
structure IsRestartSlice (C : Causality M) (U N : Opens M) (S Sg : Set M) : Prop where
  subset : Sg ⊆ N
  subset_closure : Sg ⊆ closure (U : Set M)
  above : Sg ⊆ C.Jplus ⊤ S
  acausal : C.IsAcausal Sg
  meets : (Sg ∩ frontier (U : Set M)).Nonempty
  below : ∀ x ∈ frontier (U : Set M), x ∈ C.Jplus ⊤ S → ∀ r ∈ Sg, C.le ⊤ x r → x ∈ Sg
  ghOn : C.GloballyHyperbolicOn N
  cauchyOn : C.IsCauchySurfaceOn N Sg

theorem IsRestartSlice.spacelike {C : Causality M} {U N : Opens M} {S Sg : Set M}
    (h : IsRestartSlice C U N S Sg) {r : M} (hr : r ∈ Sg) :
    C.Jminus ⊤ {r} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S ⊆ {r} := by
  rintro x ⟨⟨hxr, hxf⟩, hxS⟩
  have hxr' : C.le ⊤ x r := by simpa using hxr
  exact h.acausal x (h.below x hxf hxS r hr hxr') r hr hxr'

section Geometry

variable (𝔊 : Geometry.{u}) {N : Type u} [TopologicalSpace N]

/-- The three inputs, for one common Cauchy sub-development `(U, ψ)`, and one time direction: `C` is
`𝔊.causality s` for the future and its dual for the past. -/
structure SliceInputs (C : Causality M) (s : 𝔊.Str M) (t : 𝔊.Str N) (U : Opens M) (ψ : M → N)
    (S : Set M) : Prop where
  /-- Lemma 3.8, first clause: `C` is open in `∂U`. -/
  openCorr : ∀ p ∈ correspondingSet (U : Set M) ψ,
    ∃ W : Opens M, p ∈ W ∧ (W : Set M) ∩ frontier (U : Set M) ⊆ correspondingSet (U : Set M) ψ
  /-- A slice in every neighbourhood of a point with (3.10). -/
  slice : ∀ p ∈ frontier (U : Set M), C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S = {p} →
    ∀ W : Opens M, p ∈ W → ∃ (O : Opens M) (Sg : Set M), O ≤ W ∧ IsRestartSlice C U O S Sg
  /-- Local uniqueness: on a slice whose boundary points correspond, `ψ` extends to a neighbourhood. -/
  unique : ∀ (O : Opens M) (Sg : Set M), IsRestartSlice C U O S Sg →
    Sg ∩ frontier (U : Set M) ⊆ correspondingSet (U : Set M) ψ →
    ∃ (O' : Opens M) (φ : M → N), Sg ⊆ O' ∧ 𝔊.IsMor s t O' φ ∧ EqOn φ ψ (O' ⊓ U : Opens M)

variable {𝔊} [T2Space M] [ConnectedSpace M] [SecondCountableTopology M]
  {s : 𝔊.Str M} {t : 𝔊.Str N} {U : Opens M} {ψ : M → N} {S : Set M}

/-- **The conclusion of `restart_future` from the slice**, when `sing₀ = ∅`. Of `𝔊` it uses the laws of
morphisms and A2, not the restart fields. -/
theorem restart_future_of_slice (h : CGHDData 𝔊 s t U ψ S) (h0 : 𝔊.sing s 0 = ∅)
    (I : SliceInputs 𝔊 (𝔊.causality s) s t U ψ S) {p : M} {q : N} (hp : p ∈ frontier (U : Set M))
    (e : (𝔊.causality s).Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jplus ⊤ S = {p})
    (hq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  obtain ⟨W, hpW, hW⟩ := I.openCorr p ⟨hp, q, corresponds_iff_mapClusterPt.2 hq⟩
  obtain ⟨O, Sg, hOW, hSg⟩ := I.slice p hp e W hpW
  obtain ⟨O', φ, hO', hφ, heq⟩ := I.unique O Sg hSg fun x hx => hW ⟨hOW (hSg.subset hx.1), hx.2⟩
  obtain ⟨r, hr, hrf⟩ := hSg.meets
  obtain ⟨U', h1, h2, h3, h4⟩ := 𝔊.slice_future_of_sing_zero_eq_empty s h0 U S h.gh h.ghOn h.subset
    h.cauchy h.cauchyOn r hrf (hSg.above hr) (subset_antisymm (hSg.spacelike hr) (singleton_subset_iff.2
      ⟨⟨by simpa using (𝔊.causality s).le_refl (U := ⊤) (x := r) trivial, hrf⟩, hSg.above hr⟩)) O' (hO' hr)
  exact ⟨U', _, h1, CBG.isMor_piecewise 𝔊 h.isMor hφ heq h2,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, h3, h4⟩

/-- **The conclusion of `restart_past` from the slice** of the dual causality, when `sing₀ = ∅`. -/
theorem restart_past_of_slice (h : CGHDData 𝔊 s t U ψ S) (h0 : 𝔊.sing s 0 = ∅)
    (I : SliceInputs 𝔊 (𝔊.causality s).dual s t U ψ S) {p : M} {q : N}
    (hp : p ∈ frontier (U : Set M))
    (e : (𝔊.causality s).Jplus ⊤ {p} ∩ frontier (U : Set M) ∩ (𝔊.causality s).Jminus ⊤ S = {p})
    (hq : MapClusterPt q (𝓝[(U : Set M)] p) ψ) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  classical
  obtain ⟨W, hpW, hW⟩ := I.openCorr p ⟨hp, q, corresponds_iff_mapClusterPt.2 hq⟩
  obtain ⟨O, Sg, hOW, hSg⟩ := I.slice p hp e W hpW
  obtain ⟨O', φ, hO', hφ, heq⟩ := I.unique O Sg hSg fun x hx => hW ⟨hOW (hSg.subset hx.1), hx.2⟩
  obtain ⟨r, hr, hrf⟩ := hSg.meets
  have hrS : r ∈ (𝔊.causality s).Jminus ⊤ S := hSg.above hr
  obtain ⟨U', h1, h2, h3, h4⟩ := 𝔊.slice_past_of_sing_zero_eq_empty s h0 U S h.gh h.ghOn h.subset
    h.cauchy h.cauchyOn r hrf hrS (subset_antisymm (hSg.spacelike hr) (singleton_subset_iff.2
      ⟨⟨by simpa using (𝔊.causality s).le_refl (U := ⊤) (x := r) trivial, hrf⟩, hrS⟩))
    O' (hO' hr)
  exact ⟨U', _, h1, CBG.isMor_piecewise 𝔊 h.isMor hφ heq h2,
    fun x hx => piecewise_eq_of_mem _ _ _ hx, h3, h4⟩

variable [T2Space N] [ConnectedSpace N] [SecondCountableTopology N]

/-- **The two fields are the ladder's `slice_restart`** (`Causal.Causality.SliceRestart`) at `W = ⊤`, `R = U`,
`L = correspondingSet U ψ`, with the conclusion "a strictly larger common Cauchy sub-development". -/
theorem sliceRestart_of_geometry (h : CGHDData 𝔊 s t U ψ S) :
    (𝔊.causality s).SliceRestart ⊤ S U (correspondingSet (U : Set M) ψ) fun _ =>
      ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
        (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by
  rintro p ⟨hpf, -, q, hc⟩ (e | e)
  · exact 𝔊.restart_future s t U ψ S h.isMor h.injOn h.gh h.gh' h.ghOn h.ghOn' h.subset h.cauchy
      h.cauchyOn h.cauchy' h.cauchyOn' p q hpf e (corresponds_iff_mapClusterPt.1 hc)
  · exact 𝔊.restart_past s t U ψ S h.isMor h.injOn h.gh h.gh' h.ghOn h.ghOn' h.subset h.cauchy
      h.cauchyOn h.cauchy' h.cauchyOn' p q hpf e (corresponds_iff_mapClusterPt.1 hc)

/-- In every `Geometry`, `C` is open in `∂U`. -/
theorem openCorresponding_of_geometry (h : CGHDData 𝔊 s t U ψ S) :
    ∀ p ∈ correspondingSet (U : Set M) ψ, ∃ W : Opens M, p ∈ W ∧
      (W : Set M) ∩ frontier (U : Set M) ⊆ correspondingSet (U : Set M) ψ :=
  fun _ hp => h.exists_nhds_correspondingSet hp

/-- In every `Geometry`, `ψ` extends to a neighbourhood of every `Σ ⊆ closure U` whose boundary points
correspond. -/
theorem sliceUniqueness_of_geometry (h : CGHDData 𝔊 s t U ψ S) (Sg : Set M)
    (hcl : Sg ⊆ closure (U : Set M))
    (hC : Sg ∩ frontier (U : Set M) ⊆ correspondingSet (U : Set M) ψ) :
    ∃ (O' : Opens M) (φ : M → N), Sg ⊆ O' ∧ 𝔊.IsMor s t O' φ ∧ EqOn φ ψ (O' ⊓ U : Opens M) := by
  obtain ⟨U', ψ', hUU', heq, h', hempty⟩ := h.exists_extension_correspondingSet_eq_empty
  refine ⟨U', ψ', fun x hx => ?_, h'.isMor, fun x hx => heq hx.2⟩
  by_contra hxU'
  have hxU : x ∉ (U : Set M) := fun hxU => hxU' (hUU' hxU)
  obtain ⟨-, q, hq⟩ := hC ⟨hx, by rw [U.isOpen.frontier_eq]; exact ⟨hcl hx, hxU⟩⟩
  have : x ∈ correspondingSet (U' : Set M) ψ' :=
    ⟨by rw [U'.isOpen.frontier_eq]; exact ⟨closure_mono hUU' (hcl hx), hxU'⟩, q,
      fun A hA A' hA' => by
        obtain ⟨y, hyU, hyA, hy⟩ := hq A hA A' hA'
        exact ⟨y, hUU' hyU, hyA, by rwa [heq hyU]⟩⟩
  rw [hempty] at this
  exact this

end Geometry

/-! ### The flat geometry -/

/-- The flat geometry is a `GermGeometry`, hence satisfies the new fields. -/
example (d : ℕ) : (flatGermGeometry d).toGeometry = flatGeometry d := rfl

/-- `ett_ext_germ`, whose proof reads A3, applies to the flat geometry as before. -/
example (d : ℕ) {M₀ : Type} [TopologicalSpace M₀] [Nonempty M₀] {s₀ : (flatGeometry d).Str M₀}
    {N₁ N₂ : Dev (flatGeometry d).toPreGeometry s₀} (X : CommonSubDev N₁ N₂) {p : N₁.carrier}
    {q : N₂.carrier} (hp : p ∈ frontier (range X.b)) (hpq : (p, q) ∈ Gluing.C X.b X.c) :
    ∃ (O : Opens N₁.carrier) (φ : N₁.carrier → N₂.carrier), p ∈ O ∧
      (flatGeometry d).IsMor N₁.str N₂.str O φ ∧
      φ p = q ∧ EqOn φ X.f ((O : Set N₁.carrier) ∩ range X.b) := ett_ext_germ X hp hpq

/-! ### A slice on the timelike line: `U = ]-∞, 1[`, `S = {0}`, `Σ = {1}`, `N = ]1/2, 3/2[` -/

theorem restartSlice_timelikeLine :
    IsRestartSlice timelikeLine iioOne ⟨Ioo (1 - 1 / 2) (1 + 1 / 2), isOpen_Ioo⟩ {0} {1} := by
  have hfr : frontier (iioOne : Set ℝ) = {1} := by
    show frontier (Iio (1 : ℝ)) = {1}; exact frontier_Iio
  have h1 : (1 : ℝ) ∈ frontier (iioOne : Set ℝ) := by rw [hfr]; rfl
  refine
    { subset := singleton_subset_iff.2 (show (1 : ℝ) ∈ Ioo _ _ from ⟨by norm_num, by norm_num⟩)
      subset_closure := singleton_subset_iff.2 (frontier_subset_closure h1)
      above := singleton_subset_iff.2 (by rw [timelikeLine_Jplus_top_singleton]; norm_num)
      acausal := fun x hx y hy _ => hx.trans hy.symm
      meets := ⟨1, rfl, h1⟩
      below := fun x hx _ _ _ _ => hfr ▸ hx
      ghOn := timelikeLine_globallyHyperbolicOn _
      cauchyOn := ErsSCWitness.isCauchySurfaceOn_Ioo_center (r := 1 / 2) (by norm_num) rfl }

end RestartProbe

#print axioms RestartProbe.restart_future_of_slice
#print axioms RestartProbe.restart_past_of_slice
#print axioms RestartProbe.sliceUniqueness_of_geometry
#print axioms RestartProbe.sliceRestart_of_geometry
#print axioms RestartProbe.restartSlice_timelikeLine
#print axioms Causal.CBG.cbg
#print axioms Causal.CBG.exists_common_extension
#print axioms Causal.CBG.exists_isMaximalIn
#print axioms Causal.CBG.Geometry.toGermGeometry
#print axioms Causal.CBG.CGHDData.exists_germ
#print axioms Causal.CBG.flatGermGeometry
