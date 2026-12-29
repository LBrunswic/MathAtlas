import GX.BBS.GerochSing
import GX.BBS.RestrictCauchy

/-!
# BBS § 6.5, research: a particle structure at κ = −1 is locally connected, so its components are clopen; Cauchy surfaces and the Causality of record pass to a clopen set, so each component is a connected particle structure with the Cauchy surface `Subtype.val ⁻¹' S`

Target `T-bbs-s6-particle-components` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N32 § 2, the first step of N31 § 2's chain-union route to
`CountableCofinality`). No ledger label, so no label is marked. **0 `sorry`**, standard axioms
only. Imports the strict `GX.BBS.GerochSing` and `GX.BBS.RestrictCauchy` only; lean-causal only
through them (DEC-33).

> *Local connectedness.* At a regular point a chart lands in `kModel (−1) 2`, which is locally
> path connected. [...] At a singular point, `hasBasis_isConnected_reg` gives open
> neighbourhoods `V` with `V ∖ A.sing` connected. `A.sing` has empty interior [...], so
> `V ∖ A.sing` is dense in `V`, and `V` is connected. Components are therefore open, hence clopen.
> (N32 § 2, a **[r]** claim, proved here)

> *Clopen restriction.* Let `K` be clopen and `c` a curve with values in `K`. An extension of `c`
> in `M` is continuous on an interval and meets `K`, so it stays in `K`. Hence `c` is inextensible
> in `K` iff it is inextensible in `⊤`. [...] The Causality of record of `A.restrictOpens U` is
> `(adsParticleCausality.restrict U).toSubtype` for every open `U` [...]. (N32 § 2, **[r]**,
> proved here)

## Main declarations

* § 1 general topology: `GX.IsOpen.isConnected_of_isConnected_diff` (an open `V` with `V \ S`
  connected and `interior S = ∅` is connected).
* § 2 local connectedness. Every κ:
  `GX.SingularChartStructure.locallyConnectedSpace_of_forall_isSingLinePoint` (`X_κ` locally
  connected, every singular point a singular-line point of any link type). κ = −1:
  `GX.locPathConnectedSpace_kModel_neg_one` (`X₋₁` is covered by `ℝ × ℝ²` through
  `adsCoverNormed`), **`…IsParticleStructure.locallyConnectedSpace`**,
  `…IsParticleStructure.isClopen_connectedComponent`.
* § 3 every Causality `C` of every space, every open `K` closed in `M`:
  `GX.causalCurveIn_iff_top_and_mapsTo` (any open `W`: a causal curve of `W` is a causal curve
  of `⊤` with values in `W`), `GX.CausalCurveIn.mapsTo_of_isClopen` (a causal curve over an
  interval meeting a clopen set stays in it), **`GX.inextensible_iff_of_isClosed`**
  (`C.Inextensible K I c ↔ C.Inextensible ⊤ I c ∧ MapsTo c I K`) and its form for a curve with
  values in `K`, `GX.inextensible_iff_of_isClosed_of_mapsTo`;
  **`GX.isCauchySurfaceOn_inter_of_isClosed`** (`C.IsCauchySurface S → C.IsCauchySurfaceOn K
  (S ∩ K)`), **`GX.isCauchySurface_restrict_toSubtype_of_isClosed`**
  (`((C.restrict K).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S)`).
* § 4 κ = −1, every open `U` (non-empty or not):
  **`GX.SingularChartStructure.adsParticleCausality_restrictOpens`**
  (`(A.restrictOpens U).adsParticleCausality hA.restrictOpens = ((A.adsParticleCausality hA).restrict U).toSubtype`).
* § 5 the assembly: `…IsParticleStructure.isCauchySurface_restrictOpens_of_isClosed` (every
  clopen `K`), **`…IsParticleStructure.exists_component`** (the component of `x`, as an `Opens`,
  is closed, a connected space, Hausdorff when `M` is, a particle structure under
  `restrictOpens`, and its Causality of record has the Cauchy surface `Subtype.val ⁻¹' S`
  whenever `A.adsParticleCausality hA` has `S`).
* § 6 instances: `GX.GammaLinkCircle.DevData.locallyConnectedSpace_suspSusp` (`e(𝔢(L))` of a
  time-like line: locally connected, one component); `GX.diagCausality` (the diagonal Causality
  on any space, lean-causal's `spacelikeLine` generalised), `GX.diagCausality_isCauchySurface_univ`
  and `GX.exists_isClosed_ne_top_isCauchySurface_restrict` (§ 3 at the clopen `{true}` of
  `Bool`, `≠ ⊥`, `≠ ⊤`).

## Hypothesis checklist

| target (N32 § 2) | here |
|---|---|
| `A : SingularKStructure (−1) M` | ✓ carried in §§ 2, 4, 5; ⚠ weakened in the local-connectedness lemma: every κ with `X_κ` locally connected |
| `hA : A.IsParticleStructure` | ✓ carried; ⚠ weakened for local connectedness: every singular point a singular-line point (`IsSingLinePoint`, any link type) |
| `K` clopen | ✓ carried (`K : Opens M`, `IsClosed (K : Set M)`); every Causality `C`, no κ-structure (§ 3) |
| `U` open, non-empty (iii) | ⚠ weakened: every open `U` (non-emptiness unused) |
| « Hausdorff when `M` is » | ✓ (the subtype instance) |
| `M` connected, second countable | — not assumed |

## SCOPE (disclosed)

* **(a) The instance of § 3 at a clopen `K ≠ ⊤` is built only for an abstract Causality**, the
  diagonal one on `Bool`, where every causal curve is constant (`univ` is a Cauchy surface). No
  disconnected particle structure with a Cauchy surface is built here; the instance of
  §§ 2 and 5 is `e(𝔢(L))`, which is connected (one component).
* **(b) Not here** (N32 § 2): the step « `K` meets `ι(i(S))` » of N31 § 2 (3), which uses the
  second countability of `K`, the count and the assembly of `CountableCofinality`
  (T-bbs-s6-countable-cofinality).
* **(c)** The Cauchy surface transported in §§ 3 and 5 is lean-causal's `IsCauchySurface`
  (inextensible curves meet `S` exactly once), not the record notion `IsCauchySurfaceFor` with
  its space-like and acausal clauses.
* **(d)** Local connectedness for κ ≠ −1 is proved only under `[LocallyConnectedSpace (kModel κ 2)]`,
  which is not discharged here for κ ≠ −1.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal `337f2ca`.
-/

noncomputable section

open Set Filter Topology

namespace GX

/-! ## 1. General topology -/

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- An open set `V` whose part off a set `S` with empty interior is connected is connected. -/
theorem IsOpen.isConnected_of_isConnected_diff {S V : Set X} (hV : IsOpen V)
    (hS : interior S = ∅) (h : IsConnected (V \ S)) : IsConnected V := by
  refine h.subset_closure sdiff_subset fun x hx => ?_
  have hd : Dense Sᶜ := interior_eq_empty_iff_dense_compl.1 hS
  rw [sdiff_eq]
  exact hd.open_subset_closure_inter hV hx

end Topology

/-! ## 2. Local connectedness -/

namespace SingularChartStructure

section Local

variable {κ : ℝ} {M : Type*} [TopologicalSpace M] {A : SingularKStructure κ M}

/-- **Local connectedness, every κ**: if `X_κ` is locally connected and every singular point is a
singular-line point (any link type), `M` is locally connected. A regular point: a chart of the
regular part (`ChartedSpace.locallyConnectedSpace`); a singular point: the neighbourhoods `V` of
`hasBasis_isConnected_reg`, connected through `IsOpen.isConnected_of_isConnected_diff`. -/
theorem locallyConnectedSpace_of_forall_isSingLinePoint [LocallyConnectedSpace (kModel κ 2)]
    (hA : ∀ x ∈ A.sing, A.IsSingLinePoint x) : LocallyConnectedSpace M := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x U hU
  by_cases hx : x ∈ A.sing
  · obtain ⟨V, hVU, hVo, hxV, hVc⟩ := (hA x hx).exists_isConnected_reg_subset hU
    exact ⟨V, hVU, hVo, hxV, IsOpen.isConnected_of_isConnected_diff hVo
      (interior_sing_eq_empty_of_forall_isSingLinePoint hA) hVc⟩
  · letI := A.regChartedSpace
    haveI : LocallyConnectedSpace A.regOpens := ChartedSpace.locallyConnectedSpace (kModel κ 2) _
    let y : A.regOpens := ⟨x, hx⟩
    have hU' : Subtype.val ⁻¹' U ∈ 𝓝 y :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds hU
    obtain ⟨V, hVU, hVo, hyV, hVc⟩ :=
      locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 inferInstance y _ hU'
    refine ⟨Subtype.val '' V, ?_, A.regOpens.isOpen.isOpenMap_subtype_val V hVo, ⟨y, hyV, rfl⟩,
      hVc.image _ continuous_subtype_val.continuousOn⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hVU hz

end Local

end SingularChartStructure

/-- `X₋₁` is locally path connected: it is covered by `ℝ × ℝ²` through `adsCoverNormed`. -/
theorem locPathConnectedSpace_kModel_neg_one : LocPathConnectedSpace (kModel (-1) 2) := by
  exact locPathConnectedSpace_of_isLocalHomeomorph_surjective
    isCoveringMap_adsCoverNormed.isLocalHomeomorph surjective_adsCoverNormed (kModel (-1) 2)

namespace SingularChartStructure

section Particle

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **A particle structure at κ = −1 is locally connected** (N32 § 2). -/
theorem IsParticleStructure.locallyConnectedSpace (hA : A.IsParticleStructure) :
    LocallyConnectedSpace M := by
  haveI := locPathConnectedSpace_kModel_neg_one
  exact locallyConnectedSpace_of_forall_isSingLinePoint fun _ hx => hA.isSingLinePoint hx

/-- **The components of a particle structure at κ = −1 are clopen.** -/
theorem IsParticleStructure.isClopen_connectedComponent (hA : A.IsParticleStructure) (x : M) :
    IsClopen (connectedComponent x) := by
  haveI := hA.locallyConnectedSpace
  exact _root_.isClopen_connectedComponent

end Particle

end SingularChartStructure

/-! ## 3. Clopen restriction, every Causality -/

section Clopen

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-- A causal curve of an open `W` is a causal curve of `⊤` with values in `W`, and conversely:
the local clause of `CurveOn` only asks about opens inside `W`. -/
theorem causalCurveIn_iff_top_and_mapsTo {W : TopologicalSpace.Opens M} {I : Set ℝ}
    {c : ℝ → M} : C.CausalCurveIn W I c ↔ C.CausalCurveIn ⊤ I c ∧ MapsTo c I W := by
  constructor
  · intro hc
    exact ⟨⟨hc.nonempty, hc.ordConnected, fun a ha b hb =>
      Causal.CurveOn.mono_opens C.isRelFamily_le (hc.curve a ha b hb) le_top⟩, fun t ht => hc.mem ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1.nonempty, h1.ordConnected, fun a ha b hb =>
      ⟨fun t ht => h2 (h1.ordConnected.out ha hb ht),
        fun t ht N _ htN => (h1.curve a ha b hb).rel t ht N le_top htN⟩⟩

/-- **A causal curve over an interval meeting a clopen set stays in it**: it is continuous on
every segment of the interval (`CurveOn.continuousOn`). -/
theorem CausalCurveIn.mapsTo_of_isClopen {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn ⊤ I c)
    {K : Set M} (hK : IsClopen K) {t : ℝ} (ht : t ∈ I) (hct : c t ∈ K) : MapsTo c I K := by
  intro s hs
  have hmin : min t s ∈ I := by rcases min_choice t s with h | h <;> rw [h] <;> assumption
  have hmax : max t s ∈ I := by rcases max_choice t s with h | h <;> rw [h] <;> assumption
  have hcont : ContinuousOn c (uIcc t s) :=
    (hc.curve _ hmin _ hmax).continuousOn C.isRelFamily_le
  have hsub := (isPreconnected_uIcc.image c hcont).subset_isClopen hK
    ⟨c t, ⟨t, left_mem_uIcc, rfl⟩, hct⟩
  exact hsub ⟨s, right_mem_uIcc, rfl⟩

/-- **Inextensibility in a clopen `K`** (N32 § 2): `c` is inextensible in `K` iff it is
inextensible in `M` and takes its values in `K`. An extension in `M` of a curve of `K` meets `K`,
so it stays in `K`. -/
theorem inextensible_iff_of_isClosed {K : TopologicalSpace.Opens M} (hK : IsClosed (K : Set M))
    {I : Set ℝ} {c : ℝ → M} :
    C.Inextensible K I c ↔ C.Inextensible ⊤ I c ∧ MapsTo c I K := by
  have hKc : IsClopen (K : Set M) := ⟨hK, K.isOpen⟩
  constructor
  · rintro ⟨hc, hne⟩
    obtain ⟨h1, h2⟩ := causalCurveIn_iff_top_and_mapsTo.1 hc
    refine ⟨⟨h1, fun ⟨I', c', hS⟩ => hne ⟨I', c', ?_⟩⟩, h2⟩
    obtain ⟨t, ht⟩ := h1.nonempty
    obtain ⟨φ, -, hφmaps, -, hφeq⟩ := hS.reparam
    have hmaps : MapsTo c' I' K := CausalCurveIn.mapsTo_of_isClopen hS.curve hKc (hφmaps ht)
      (by rw [hφeq t ht]; exact h2 ht)
    exact ⟨causalCurveIn_iff_top_and_mapsTo.2 ⟨hS.curve, hmaps⟩, hS.reparam, hS.grows⟩
  · rintro ⟨⟨h1, hne⟩, h2⟩
    exact ⟨causalCurveIn_iff_top_and_mapsTo.2 ⟨h1, h2⟩, fun ⟨I', c', hS⟩ =>
      hne ⟨I', c', ⟨(causalCurveIn_iff_top_and_mapsTo.1 hS.curve).1, hS.reparam, hS.grows⟩⟩⟩

/-- **A curve with values in a clopen `K` is inextensible in `K` iff it is inextensible in
`M`** (N32 § 2). -/
theorem inextensible_iff_of_isClosed_of_mapsTo {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) {I : Set ℝ} {c : ℝ → M} (hc : MapsTo c I K) :
    C.Inextensible K I c ↔ C.Inextensible ⊤ I c := by
  rw [inextensible_iff_of_isClosed hK]
  exact ⟨fun h => h.1, fun h => ⟨h, hc⟩⟩

/-- **A Cauchy surface of `M` cuts a Cauchy surface of every clopen `K`**, every Causality. -/
theorem isCauchySurfaceOn_inter_of_isClosed {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) {S : Set M} (hS : C.IsCauchySurface S) :
    C.IsCauchySurfaceOn K (S ∩ K) := by
  exact isCauchySurfaceOn_inter_iff.2 fun I c hc =>
    (show C.IsCauchySurfaceOn ⊤ S from hS) I c ((inextensible_iff_of_isClosed hK).1 hc).1

/-- **…read in the subtype** (`isCauchySurface_restrict_toSubtype_iff`): `Subtype.val ⁻¹' S` is a
Cauchy surface of `(C.restrict K).toSubtype`. -/
theorem isCauchySurface_restrict_toSubtype_of_isClosed {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) {S : Set M} (hS : C.IsCauchySurface S) :
    ((C.restrict K).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by
  rw [isCauchySurface_restrict_toSubtype_iff,
    show Subtype.val '' (Subtype.val ⁻¹' S : Set K) = S ∩ K from by ext x; simp [and_comm]]
  exact isCauchySurfaceOn_inter_of_isClosed hK hS

end Clopen

/-! ## 4. The Causality of record of an open restriction -/

namespace SingularChartStructure

section Record

variable {M : Type*} [TopologicalSpace M] {A : SingularKStructure (-1) M}

/-- **The Causality of record of an open restriction** (N32 § 2), every open `U`: both have the
precausality of `A.restrictOpens U` (`toPrecausality_restrict_toSubtype`), and a Causality is
determined by its precausality. -/
theorem adsParticleCausality_restrictOpens (hA : A.IsParticleStructure)
    (U : TopologicalSpace.Opens M) :
    (A.restrictOpens U).adsParticleCausality hA.restrictOpens =
      ((A.adsParticleCausality hA).restrict U).toSubtype := by
  exact causality_eq_of_toPrecausality_eq ((A.restrictOpens U).adsParticleCausality_toPrecausality
    hA.restrictOpens |>.trans
      (toPrecausality_restrict_toSubtype (A.adsParticleCausality_toPrecausality hA)).symm)

/-! ## 5. The assembly -/

/-- **The Cauchy surface passes to a clopen restriction**, for the Causality of record. -/
theorem IsParticleStructure.isCauchySurface_restrictOpens_of_isClosed
    (hA : A.IsParticleStructure) {K : TopologicalSpace.Opens M} (hK : IsClosed (K : Set M))
    {S : Set M} (hS : (A.adsParticleCausality hA).IsCauchySurface S) :
    ((A.restrictOpens K).adsParticleCausality hA.restrictOpens).IsCauchySurface
      (Subtype.val ⁻¹' S) := by
  rw [adsParticleCausality_restrictOpens hA]
  exact isCauchySurface_restrict_toSubtype_of_isClosed hK hS

/-- **The assembly** (N32 § 2): the component `K` of `x` is open (local connectedness) and
closed; with the restricted structure it is a connected particle structure, Hausdorff when `M`
is, whose Causality of record has the Cauchy surface `Subtype.val ⁻¹' S` whenever
`A.adsParticleCausality hA` has `S`. -/
theorem IsParticleStructure.exists_component (hA : A.IsParticleStructure) (x : M) :
    ∃ K : TopologicalSpace.Opens M, (K : Set M) = connectedComponent x ∧ IsClosed (K : Set M) ∧
      ConnectedSpace K ∧ (T2Space M → T2Space K) ∧
      (A.restrictOpens K).IsParticleStructure ∧
      ∀ S : Set M, (A.adsParticleCausality hA).IsCauchySurface S →
        ((A.restrictOpens K).adsParticleCausality hA.restrictOpens).IsCauchySurface
          (Subtype.val ⁻¹' S) := by
  haveI := hA.locallyConnectedSpace
  exact ⟨⟨connectedComponent x, isOpen_connectedComponent⟩, rfl, isClosed_connectedComponent,
    isConnected_iff_connectedSpace.1 isConnected_connectedComponent, fun _ => inferInstance,
    hA.restrictOpens, fun S hS =>
      hA.isCauchySurface_restrictOpens_of_isClosed isClosed_connectedComponent hS⟩

end Record

end SingularChartStructure

/-! ## 6. Instances -/

section Instances

/-- **Instance of § 2 and § 5** (κ = −1): the local model `e(𝔢(L))` of a time-like line is locally
connected, and it has one component. -/
theorem GammaLinkCircle.DevData.locallyConnectedSpace_suspSusp {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} (Δ : C.DevData)
    (hp : Causal.Flat.minkQ ((C.pt : HS 2) : Causal.Minkowski 2) < 0) :
    LocallyConnectedSpace (Susp (BiSusp L)) ∧
      ∀ x : Susp (BiSusp L), connectedComponent x = univ := by
  haveI := C.connectedSpace_suspSusp
  exact ⟨(Δ.isParticleStructure (-1) hp).locallyConnectedSpace,
    fun x => PreconnectedSpace.connectedComponent_eq_univ x⟩

/-- **The diagonal Causality** of a topological space: `x ≤_U y` iff `x = y ∈ U`, and no
chronological relation (lean-causal's `spacelikeLine`, on every space). -/
def diagCausality (M : Type*) [TopologicalSpace M] : Causal.Causality M where
  le U x y := x = y ∧ x ∈ U
  lt _ _ _ := False
  le_mem_left h := h.2
  le_mem_right h := h.1 ▸ h.2
  lt_mem_left h := h.elim
  lt_mem_right h := h.elim
  le_refl hx := ⟨rfl, hx⟩
  le_trans h₁ h₂ := ⟨h₁.1.trans h₂.1, h₁.2⟩
  lt_trans h _ := h
  le_mono h _ _ h' := ⟨h'.1, h h'.2⟩
  lt_mono _ _ _ h' := h'
  le_of_lt h := h.elim
  isOpen_lt_right _ _ := by simp
  isOpen_lt_left _ _ := by simp
  glues := glues_of_eq (fun _ _ _ h => h.1) fun _ _ _ h => h

/-- Every causal curve of the diagonal Causality is constant, so `univ` is a Cauchy surface. -/
theorem diagCausality_isCauchySurface_univ (M : Type*) [TopologicalSpace M] :
    (diagCausality M).IsCauchySurface univ := by
  intro I c hc
  obtain ⟨t, ht⟩ := hc.1.nonempty
  have hconst : ∀ s ∈ I, c s = c t := by
    intro s hs
    rcases le_total s t with h | h
    · exact (hc.1.le_of_le hs ht h).1
    · exact (hc.1.le_of_le ht hs h).1.symm
  refine ⟨c t, ⟨⟨t, ht, rfl⟩, trivial⟩, fun y hy => ?_⟩
  obtain ⟨⟨s, hs, rfl⟩, -⟩ := hy
  exact hconst s hs

/-- **Instance of § 3 at a clopen `K ≠ ⊤`** (an abstract Causality, disclosed): on `Bool`, the
clopen `{true}` (neither `⊥` nor `⊤`) inherits the Cauchy surface `univ` of the diagonal
Causality through `isCauchySurface_restrict_toSubtype_of_isClosed`. -/
theorem exists_isClosed_ne_top_isCauchySurface_restrict :
    ∃ K : TopologicalSpace.Opens Bool, IsClosed (K : Set Bool) ∧ K ≠ ⊤ ∧ K ≠ ⊥ ∧
      (diagCausality Bool).IsCauchySurface univ ∧
      (((diagCausality Bool).restrict K).toSubtype).IsCauchySurface
        (Subtype.val ⁻¹' (univ : Set Bool)) := by
  refine ⟨⟨{true}, isOpen_discrete _⟩, isClosed_discrete _, fun h => ?_, fun h => ?_,
    diagCausality_isCauchySurface_univ Bool,
    isCauchySurface_restrict_toSubtype_of_isClosed (isClosed_discrete _)
      (diagCausality_isCauchySurface_univ Bool)⟩
  · have : false ∈ (⊤ : TopologicalSpace.Opens Bool) := trivial
    rw [← h] at this
    simp at this
  · have : true ∈ (⟨{true}, isOpen_discrete _⟩ : TopologicalSpace.Opens Bool) := rfl
    rw [h] at this
    exact this

end Instances

end GX
