import GX.BBS.HSAntipodal

/-!
# The arcs `i^±(ℓ(p))` under DEC-218: the causal domains `I±_c`, and the corrected light-like arcs

Target `T-bbs-ipm-rulings` (`roadmap/roadmap.toml`; BBS § 3.3.2, DEC-218, delegated under
DEC-213). `papers/bbs/legacy/labeled/colI_v1.tex`. Builds on `GX/BBS/IPm.lean`, which it does not
change: `GX.iPlus`, `GX.iMinus` (the printed forms, read by the whole HS chain) stay as they are.

* **`bbsdef:lies_denote_respectively_set`** — `colI_v1.tex:819` — under DEC-218 (a): the
  time-like domains of record `GX.dsFutureDirs`, `GX.dsPastDirs` (`GX.iPlus`, `GX.iMinus` at
  `p ∈ dS²`), and the causal domains beside them, `GX.dsFutureCausalDirs`,
  `GX.dsPastCausalDirs` (`GX.iPlusC`, `GX.iMinusC`), with `I±_c = closure I±_τ`
  (`GX.iPlusC_eq_closure_iPlus`, `GX.iMinusC_eq_closure_iMinus`).
* **`bbsdef:lies_domain_respectively_set`** — `colI_v1.tex:828` — re-anchored under DEC-218 (b)
  on the corrected arcs `GX.iPlusR`, `GX.iMinusR`: the printed `c_v`-domains (`GX.lightDomain`)
  with the two tangent directions taken off the `dS²` side; bridge `GX.iMinusR_of_bdPlus`,
  `GX.iPlusR_of_bdMinus` (`= printed ∖ T`), `GX.iPlusR_eq_iPlus`, `GX.iMinusR_eq_iMinus`
  (equality elsewhere), and `GX.iPlusR_eq_interior`, `GX.iMinusR_eq_interior` at every `p`. The
  printed literal form stays beside it, refuted (`GX.not_isOpen_iMinus_of_bdPlus`, IPm.lean).
* **`bbsdef:circle_developing_map_preimages`** — `colI_v1.tex:842` — under DEC-218 (b), at every
  `p`: `GX.GammaLinkCircle.iPlusLR`, `iMinusLR`, assembled in `GX.GammaLinkCircle.devPreimagesR`
  (open, deck-invariant, projecting onto `i^±(L)`).

> If $p$ lies in $\dS^2$, we denote by $i^+(\ell(p))$ (respectively $i^-(\ell(p))$) the set of
> future oriented (resp. past oriented) directions. (l.820–821)
>
> If $p$ lies in $\partial\HH^2_+$, the domain $i^+(\ell(p))$ (respectively $i^-(\ell(p))$) is the
> set of directions $v$ such that $c_v(s)$ lies in $\HH^2_+$ (respectively $\dS^2$) for $s$
> sufficiently small. (l.829–830)
>
> In this situation, $i^+(\ell(p))$ and $i^-(\ell(p))$ are the connected components of the
> complement of the two points in $\ell(p)$ which are directions tangent to $\partial\HH^2_\pm$.
> (l.835–836) [...] Finally, observe that the extremities of the arcs $i^\pm(\ell(p))$ are
> precisely the fixed points of $\Gamma_p$. (l.840)
>
> The preimages $d^{-1}(i^+(\ell(p)))$ and $d^{-1}(i^-(\ell(p)))$ are open domain in $\tilde{L}$,
> preserved by the deck transformations. (l.843–844)
>
> If $I$ is a component of $\ell(p) \setminus (i^+(\ell(p)) \cup i^-(\ell(p)))$, then
> $L=i^+(L) = i^-(L)=\emptyset$. The singularity is a \textit{Misner singularity}. (l.877–878)

## Main declarations

* **(a) The causal domains.** `GX.iPlusC`, `GX.iMinusC` (every `p`): the future/past causal
  directions at `p ∈ dS²`; at a light-like `p` the closed arcs `{B(p,·) ≤ 0}`, `{B(p,·) ≥ 0}`
  (in the order of `i^±`); `∅` at a time-like `p`. `i±_c = closure i±` at every `p`
  (`GX.iPlusC_eq_closure_iPlus`, also `= closure i±_R`: `GX.iPlusC_eq_closure_iPlusR`). At
  `p ∈ dS²` they are connected (`GX.isConnected_iPlusC`) and their union's complement is the set
  of space-like directions (`GX.compl_iPlusC_union_iMinusC`).
* **l.877 about `I±_c`** (DEC-218 (a)): `GX.GammaLinkCircle.IsLiftedDev.misner_causal` — in the
  Misner case the developed image `I` is a component of `ℓ(p) ∖ (i⁺_c ∪ i⁻_c)`; and the whole
  trichotomy l.870–879 in the ruled form, `…spacelike_degree_zero_ruled`. Instance:
  `GX.exists_misner_causal` (a Misner circle at every `p ∈ dS²`).
* **(b) The corrected arcs.** `GX.iPlusR`, `GX.iMinusR`; open at every `p` (`GX.isOpen_iPlusR`,
  `GX.isOpen_iMinusR`), `Γ_p`-invariant (`GX.smul_mem_iPlusR_iff`, `…iMinusR_iff`).
  **l.835–836** at every light-like `p`: `GX.components_compl_tangentDirs_R`. **l.840** at every
  `p`: `GX.frontier_iPlusR_union_frontier_iMinusR`. **l.844** at every `p`:
  `GX.GammaLinkCircle.IsDevAlong.isOpen_preimage_iPlusR`, `…iMinusR`, `…deck_iPlusR`,
  `…deck_iMinusR`, `…image_preimage_iPlusR`, `…iMinusR`, assembled in
  `GX.GammaLinkCircle.devPreimagesR`. Instance: `GX.isOpen_iMinusR_of_bdPlus` and
  `GX.isOpen_preimage_iMinusR_regular` (the contrast to `GX.not_isOpen_preimage_iMinus_regular`).
* **What the correction changes on a circle.** `GX.GammaLinkCircle.iPlusLR ⊆ iPlusL`
  (`GX.GammaLinkCircle.iPlusLR_subset`), with equality off `∂ℍ²₋`
  (`GX.GammaLinkCircle.iPlusLR_eq_of_not_bdMinus`) and `iPlusLR = iPlusL ∖ {x | chart x ∈ T}`
  at `∂ℍ²₋` (`GX.GammaLinkCircle.iPlusLR_of_bdMinus`); symmetrically for `i⁻` at `∂ℍ²₊`. They
  differ at most by the points whose chart value is a tangent direction, i.e. a fixed point of
  `Γ_p` (`GX.fixedPoints_eq_of_null`); for the regular link at `p ∈ ∂ℍ²₊` they do differ
  (`GX.GammaLinkCircle.iMinusLR_regular_ne`). **The light-like types do not change**: on a
  light-like link of degree `0` the developed image avoids the tangent directions, so
  `i^±(L)` and the corrected `i^±_R(L)` agree, and the classification reads literally with the
  corrected arcs (`GX.GammaLinkCircle.IsLiftedDev.bdPlus_degree_zero_R`, `…bdMinus_degree_zero_R`:
  `I = i⁺_R(ℓ(p))` or `I = i⁻_R(ℓ(p))`, no `∖ T`).

## Hypothesis checklist

| BBS | here |
|---|---|
| `p ∈ dS²` (l.820) | ✓ `p ∈ HS.piece 2 .deSitter` |
| « future oriented (resp. past oriented) directions » (l.820–821) | ✓ DEC-218 (a): both domains, time-like `dsFutureDirs` of record, causal `dsFutureCausalDirs` beside it; `I_c = closure I_τ` proved at every `p` (the light-like definition: DEC-248) |
| `p ∈ ∂ℍ²±`, `c_v(s)` for `s` small (l.829–832) | ✓ `lightDomain`, corrected by DEC-218 (b): minus the tangent directions on the `dS²` side |
| l.835–836, l.840, l.844 « open », « deck » | ✓ at every `p`, for the corrected arcs |
| l.877 « `I` is a component of `ℓ(p) ∖ (i⁺ ∪ i⁻)` » | ✓ DEC-218 (a): about `I±_c` |
| hyperbolic holonomy with a fixed point, degree `0` (l.866–869) | ✓ `GTilde.IsHyperbolic f`, `∃ x, f x = x` (degree `0` is forced, as in `spacelike_degree_zero`) |

## SCOPE (disclosed)

* **(a)** The causal domain at a light-like `p` is *defined* as the closure of the time-like one
  (the closed arcs `{B(p,·) ≤ 0}` resp. `{B(p,·) ≥ 0}`): there is no Lorentzian metric on `T_p`
  at a light-like `p` to read « causal » off; the closure is the definitional choice that serves
  the theory (a delegated choice, DEC-248; the formula `i±_c = closure i±` is the target's, not DEC-218's). At `p ∈ ∂ℍ²₊`, `i⁻_c` is the printed
  `i⁻` (`GX.iMinusC_of_bdPlus_eq_iMinus`).
* **(b)** `GX.iPlus`, `GX.iMinus`, `GammaLinkCircle.iPlusL`, `iMinusL` are not redefined: the HS
  chain reads them. The corrected arcs live beside them with the bridge lemmas.
* **(c)** « Open domain » (l.844) is read « open set », as in `GX/BBS/IPm.lean` SCOPE (c): the
  preimage is invariant under `s ↦ s + 1` and, for the regular link at `p ∈ dS²`, not connected
  (`GX.not_isPreconnected_preimage_iPlus_regular`), so « connected » cannot be meant.
* **(d)** The second half of l.824 for the causal domains (the complement of `i⁺_c ∪ i⁻_c` has
  two components) is not restated: the complement is the open set of space-like directions
  (`GX.compl_iPlusC_union_iMinusC`), and the component l.877 needs is exhibited by
  `misner_causal`. Connectedness of `i^±_c` is proved (`GX.isConnected_iPlusC`).
* The marks rest on DEC-218 (delegated, DEC-213): (a) for `lies_denote` and l.877, (b) for
  `lies_domain` (re-anchored) and `circle_developing_map_preimages`. The printed forms and their
  refutations stay in `GX/BBS/IPm.lean`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal (through
`GX.BBS.IPm`).
-/

noncomputable section

open Set Filter Topology

namespace GX

/-- `ℝ^{1,2}`. -/
local notation "𝕄" => Causal.Minkowski 2

/-! ### (a) The causal domains `I±_c` -/

section CausalDomains

variable (p : HS 2)

/-- The future **causal** directions at `p ∈ dS²` (DEC-218 (a)), beside the time-like
`GX.dsFutureDirs` of record. -/
def dsFutureCausalDirs : Set (Link p) := {σ | Causal.Flat.IsFutureCausal (dsProj p σ)}

/-- The past **causal** directions at `p ∈ dS²`. -/
def dsPastCausalDirs : Set (Link p) := {σ | Causal.Flat.IsFutureCausal (-dsProj p σ)}

/-- **`i⁺_c(ℓ(p))`** (DEC-218 (a)): the future causal directions at `p ∈ dS²`; at `p ∈ ∂ℍ²₊` the
closed arc `{B(p,·) ≤ 0}`, at `p ∈ ∂ℍ²₋` the closed arc `{B(p,·) ≥ 0}` (the closures of `i⁺`);
`∅` at a time-like `p`. -/
def iPlusC : Set (Link p) :=
  match HS.region p with
  | .deSitter => dsFutureCausalDirs p
  | .bdPlus => {σ | nullPairing p σ ≤ 0}
  | .bdMinus => {σ | 0 ≤ nullPairing p σ}
  | .hypPlus => ∅
  | .hypMinus => ∅

/-- **`i⁻_c(ℓ(p))`** (DEC-218 (a)). -/
def iMinusC : Set (Link p) :=
  match HS.region p with
  | .deSitter => dsPastCausalDirs p
  | .bdPlus => {σ | 0 ≤ nullPairing p σ}
  | .bdMinus => {σ | nullPairing p σ ≤ 0}
  | .hypPlus => ∅
  | .hypMinus => ∅

variable {p}

theorem iPlusC_of_deSitter (hp : p ∈ HS.piece 2 .deSitter) : iPlusC p = dsFutureCausalDirs p := by
  simp only [iPlusC, HS.region_eq_of_mem hp]

theorem iMinusC_of_deSitter (hp : p ∈ HS.piece 2 .deSitter) : iMinusC p = dsPastCausalDirs p := by
  simp only [iMinusC, HS.region_eq_of_mem hp]

/-- The closure of `{B(p,·) < 0}` is `{B(p,·) ≤ 0}`, at a light-like `p`. -/
theorem closure_nullNeg (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    closure {σ : Link p | nullPairing p σ < 0} = {σ : Link p | nullPairing p σ ≤ 0} := by
  refine Subset.antisymm (closure_minimal (fun σ (h : nullPairing p σ < 0) => h.le)
    (isClosed_le (continuous_nullPairing p) continuous_const)) fun σ (h : nullPairing p σ ≤ 0) => ?_
  rcases h.lt_or_eq with h | h
  · exact subset_closure h
  · exact (mem_closure_nullPairing hp h).1

/-- The closure of `{B(p,·) > 0}` is `{B(p,·) ≥ 0}`, at a light-like `p`. -/
theorem closure_nullPos (hp : Causal.Flat.minkQ (p : 𝕄) = 0) :
    closure {σ : Link p | 0 < nullPairing p σ} = {σ : Link p | 0 ≤ nullPairing p σ} := by
  refine Subset.antisymm (closure_minimal (fun σ (h : 0 < nullPairing p σ) => h.le)
    (isClosed_le continuous_const (continuous_nullPairing p))) fun σ (h : 0 ≤ nullPairing p σ) => ?_
  rcases h.lt_or_eq with h | h
  · exact subset_closure h
  · exact (mem_closure_nullPairing hp h.symm).2

/-- At `p ∈ dS²`, the closure of the future time-like directions is the future causal ones. -/
theorem closure_dsFutureDirs (hp : p ∈ HS.piece 2 .deSitter) :
    closure (dsFutureDirs p) = dsFutureCausalDirs p := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  exact Subset.antisymm (closure_minimal (fun τ hτ => ⟨hτ.1.le, hτ.2.le⟩)
    (isClosed_isFutureCausal.preimage (continuous_dsProj p))) fun σ hσ => mem_closure_dsFutureDirs hQ hσ

theorem closure_dsPastDirs (hp : p ∈ HS.piece 2 .deSitter) :
    closure (dsPastDirs p) = dsPastCausalDirs p := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  exact Subset.antisymm (closure_minimal (fun τ hτ => ⟨hτ.1.le, hτ.2.le⟩)
    (isClosed_isFutureCausal.preimage (continuous_dsProj p).neg)) fun σ hσ =>
      mem_closure_dsPastDirs hQ hσ

/-- **`i⁺_c = closure i⁺`** at every `p` (DEC-218 (a)). -/
theorem iPlusC_eq_closure_iPlus (p : HS 2) : iPlusC p = closure (iPlus p) := by
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iPlusC, iPlus, hk, closure_empty]
  · simp only [iPlusC, iPlus, hk, closure_empty]
  · have hp : p ∈ HS.piece 2 .deSitter := HS.mem_piece_iff_region.2 hk
    simp only [iPlusC, iPlus, hk]; exact (closure_dsFutureDirs hp).symm
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    simp only [iPlusC, iPlus, hk]
    rw [lightDomain_hypPlus_eq hp, closure_nullNeg hp.1]
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    simp only [iPlusC, iPlus, hk]
    rw [lightDomain_deSitter_eq hp.1, closure_eq_iff_isClosed.2
      (isClosed_le continuous_const (continuous_nullPairing p))]

/-- **`i⁻_c = closure i⁻`** at every `p`. -/
theorem iMinusC_eq_closure_iMinus (p : HS 2) : iMinusC p = closure (iMinus p) := by
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iMinusC, iMinus, hk, closure_empty]
  · simp only [iMinusC, iMinus, hk, closure_empty]
  · have hp : p ∈ HS.piece 2 .deSitter := HS.mem_piece_iff_region.2 hk
    simp only [iMinusC, iMinus, hk]; exact (closure_dsPastDirs hp).symm
  · have hp : p ∈ HS.piece 2 .bdPlus := HS.mem_piece_iff_region.2 hk
    simp only [iMinusC, iMinus, hk]
    rw [lightDomain_deSitter_eq hp.1, closure_eq_iff_isClosed.2
      (isClosed_le continuous_const (continuous_nullPairing p))]
  · have hp : p ∈ HS.piece 2 .bdMinus := HS.mem_piece_iff_region.2 hk
    simp only [iMinusC, iMinus, hk]
    rw [lightDomain_hypMinus_eq hp, closure_nullNeg hp.1]

theorem isClosed_iPlusC (p : HS 2) : IsClosed (iPlusC p) := by
  rw [iPlusC_eq_closure_iPlus]; exact isClosed_closure

theorem isClosed_iMinusC (p : HS 2) : IsClosed (iMinusC p) := by
  rw [iMinusC_eq_closure_iMinus]; exact isClosed_closure

/-- At `p ∈ ∂ℍ²₊`, `i⁻_c` is the printed `i⁻` (the closed arc on the `dS²` side). -/
theorem iMinusC_of_bdPlus_eq_iMinus (hp : p ∈ HS.piece 2 .bdPlus) : iMinusC p = iMinus p := by
  simp only [iMinusC, iMinus, HS.region_eq_of_mem hp]
  rw [lightDomain_deSitter_eq hp.1]

/-- At `p ∈ ∂ℍ²₋`, `i⁺_c` is the printed `i⁺`. -/
theorem iPlusC_of_bdMinus_eq_iPlus (hp : p ∈ HS.piece 2 .bdMinus) : iPlusC p = iPlus p := by
  simp only [iPlusC, iPlus, HS.region_eq_of_mem hp]
  rw [lightDomain_deSitter_eq hp.1]

/-- **l.824 for `I±_c`, connectedness**: at `p ∈ dS²`, `i⁺_c(ℓ(p))` is connected. -/
theorem isConnected_iPlusC (hp : p ∈ HS.piece 2 .deSitter) : IsConnected (iPlusC p) := by
  rw [iPlusC_eq_closure_iPlus, iPlus_of_deSitter hp]
  exact (isConnected_dsFutureDirs hp).closure

theorem isConnected_iMinusC (hp : p ∈ HS.piece 2 .deSitter) : IsConnected (iMinusC p) := by
  rw [iMinusC_eq_closure_iMinus, iMinus_of_deSitter hp]
  exact (isConnected_dsPastDirs hp).closure

/-- At `p ∈ dS²`, the complement of `i⁺_c ∪ i⁻_c` is the set of space-like directions. -/
theorem compl_iPlusC_union_iMinusC (hp : p ∈ HS.piece 2 .deSitter) :
    (iPlusC p ∪ iMinusC p)ᶜ = {σ : Link p | 0 < Causal.Flat.minkQ (dsProj p σ)} := by
  have hQ : 0 < Causal.Flat.minkQ (p : 𝕄) := hp
  rw [iPlusC_of_deSitter hp, iMinusC_of_deSitter hp]
  ext σ
  have hx0 := dsProj_ne_zero p hQ.ne' σ
  simp only [mem_compl_iff, mem_union, dsFutureCausalDirs, dsPastCausalDirs, mem_setOf_eq,
    Causal.Flat.IsFutureCausal, Prod.fst_neg, Causal.Flat.minkQ_neg, neg_nonneg]
  constructor
  · intro h
    by_contra h'
    push Not at h'
    rcases le_total 0 (dsProj p σ).1 with h1 | h1
    · exact h (Or.inl ⟨h1, h'⟩)
    · exact h (Or.inr ⟨h1, h'⟩)
  · rintro h (⟨-, h2⟩ | ⟨-, h2⟩) <;> linarith

end CausalDomains

/-! ### (b) The corrected arcs `i^±_R` -/

section Corrected

/-- **`i⁺_R(ℓ(p))`**, the corrected arc (DEC-218 (b)): `i⁺(ℓ(p))` with the two tangent directions
taken off the `dS²` side at `p ∈ ∂ℍ²₋`; equal to `i⁺(ℓ(p))` elsewhere (`GX.iPlusR_eq_iPlus`). -/
def iPlusR (p : HS 2) : Set (Link p) :=
  match HS.region p with
  | .deSitter => dsFutureDirs p
  | .bdPlus => lightDomain p .hypPlus
  | .bdMinus => lightDomain p .deSitter \ tangentDirs p
  | .hypPlus => ∅
  | .hypMinus => ∅

/-- **`i⁻_R(ℓ(p))`**, the corrected arc (DEC-218 (b)): `i⁻(ℓ(p))` with the two tangent directions
taken off the `dS²` side at `p ∈ ∂ℍ²₊`; equal to `i⁻(ℓ(p))` elsewhere. -/
def iMinusR (p : HS 2) : Set (Link p) :=
  match HS.region p with
  | .deSitter => dsPastDirs p
  | .bdPlus => lightDomain p .deSitter \ tangentDirs p
  | .bdMinus => lightDomain p .hypMinus
  | .hypPlus => ∅
  | .hypMinus => ∅

variable {p : HS 2}

theorem not_bdMinus_of_bdPlus (hp : p ∈ HS.piece 2 .bdPlus) : p ∉ HS.piece 2 .bdMinus := fun h => by
  have := (HS.region_eq_of_mem hp).symm.trans (HS.region_eq_of_mem h)
  cases this

theorem not_bdPlus_of_bdMinus (hp : p ∈ HS.piece 2 .bdMinus) : p ∉ HS.piece 2 .bdPlus := fun h =>
  not_bdMinus_of_bdPlus h hp

theorem nullNonneg_sdiff_pos (p : HS 2) :
    {σ : Link p | 0 ≤ nullPairing p σ} \ {σ : Link p | 0 < nullPairing p σ} = tangentDirs p := by
  ext σ
  simp only [Set.mem_sdiff, mem_setOf_eq, tangentDirs, not_lt]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- Bridge: `i⁻_R = i⁻ ∖ T` at `p ∈ ∂ℍ²₊`. -/
theorem iMinusR_of_bdPlus (hp : p ∈ HS.piece 2 .bdPlus) : iMinusR p = iMinus p \ tangentDirs p := by
  simp only [iMinusR, iMinus, HS.region_eq_of_mem hp]

/-- Bridge: `i⁺_R = i⁺ ∖ T` at `p ∈ ∂ℍ²₋`. -/
theorem iPlusR_of_bdMinus (hp : p ∈ HS.piece 2 .bdMinus) : iPlusR p = iPlus p \ tangentDirs p := by
  simp only [iPlusR, iPlus, HS.region_eq_of_mem hp]

/-- Bridge: `i⁺_R = i⁺` off `∂ℍ²₋`. -/
theorem iPlusR_eq_iPlus (hp : p ∉ HS.piece 2 .bdMinus) : iPlusR p = iPlus p := by
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iPlusR, iPlus, hk]
  · simp only [iPlusR, iPlus, hk]
  · simp only [iPlusR, iPlus, hk]
  · simp only [iPlusR, iPlus, hk]
  · exact absurd (HS.mem_piece_iff_region.2 hk) hp

/-- Bridge: `i⁻_R = i⁻` off `∂ℍ²₊`. -/
theorem iMinusR_eq_iMinus (hp : p ∉ HS.piece 2 .bdPlus) : iMinusR p = iMinus p := by
  rcases hk : HS.region p with _ | _ | _ | _ | _
  · simp only [iMinusR, iMinus, hk]
  · simp only [iMinusR, iMinus, hk]
  · simp only [iMinusR, iMinus, hk]
  · exact absurd (HS.mem_piece_iff_region.2 hk) hp
  · simp only [iMinusR, iMinus, hk]

theorem iPlusR_of_bdPlus (hp : p ∈ HS.piece 2 .bdPlus) :
    iPlusR p = {σ : Link p | nullPairing p σ < 0} := by
  simp only [iPlusR, HS.region_eq_of_mem hp]; exact lightDomain_hypPlus_eq hp

theorem iMinusR_of_bdPlus' (hp : p ∈ HS.piece 2 .bdPlus) :
    iMinusR p = {σ : Link p | 0 < nullPairing p σ} := by
  simp only [iMinusR, HS.region_eq_of_mem hp]
  rw [lightDomain_deSitter_eq hp.1, nullNonneg_sdiff]

theorem iPlusR_of_bdMinus' (hp : p ∈ HS.piece 2 .bdMinus) :
    iPlusR p = {σ : Link p | 0 < nullPairing p σ} := by
  simp only [iPlusR, HS.region_eq_of_mem hp]
  rw [lightDomain_deSitter_eq hp.1, nullNonneg_sdiff]

theorem iMinusR_of_bdMinus (hp : p ∈ HS.piece 2 .bdMinus) :
    iMinusR p = {σ : Link p | nullPairing p σ < 0} := by
  simp only [iMinusR, HS.region_eq_of_mem hp]; exact lightDomain_hypMinus_eq hp

/-- **The corrected arc is the interior of the printed one**, at every `p`. -/
theorem iPlusR_eq_interior (p : HS 2) : iPlusR p = interior (iPlus p) := by
  by_cases hp : p ∈ HS.piece 2 .bdMinus
  · rw [iPlusR_of_bdMinus hp, ← self_sdiff_frontier, iPlus_of_bdMinus hp,
      lightDomain_deSitter_eq hp.1, frontier_nullNonneg hp.1]
  · rw [iPlusR_eq_iPlus hp, (isOpen_iPlus hp).interior_eq]

theorem iMinusR_eq_interior (p : HS 2) : iMinusR p = interior (iMinus p) := by
  by_cases hp : p ∈ HS.piece 2 .bdPlus
  · rw [iMinusR_of_bdPlus hp, ← self_sdiff_frontier, iMinus_of_bdPlus hp,
      lightDomain_deSitter_eq hp.1, frontier_nullNonneg hp.1]
  · rw [iMinusR_eq_iMinus hp, (isOpen_iMinus hp).interior_eq]

theorem iPlusR_subset (p : HS 2) : iPlusR p ⊆ iPlus p := by
  rw [iPlusR_eq_interior]; exact interior_subset

theorem iMinusR_subset (p : HS 2) : iMinusR p ⊆ iMinus p := by
  rw [iMinusR_eq_interior]; exact interior_subset

/-- `i⁺_R(ℓ(p))` is open at every `p`. -/
theorem isOpen_iPlusR (p : HS 2) : IsOpen (iPlusR p) := by
  rw [iPlusR_eq_interior]; exact isOpen_interior

/-- `i⁻_R(ℓ(p))` is open at every `p`. -/
theorem isOpen_iMinusR (p : HS 2) : IsOpen (iMinusR p) := by
  rw [iMinusR_eq_interior]; exact isOpen_interior

/-- **Instance**: at `p ∈ ∂ℍ²₊` the corrected `i⁻` is open (the printed one is not,
`GX.not_isOpen_iMinus_of_bdPlus`). -/
theorem isOpen_iMinusR_of_bdPlus (_hp : p ∈ HS.piece 2 .bdPlus) : IsOpen (iMinusR p) :=
  isOpen_iMinusR p

/-- `Γ_p` preserves the tangent directions. -/
theorem smul_mem_tangentDirs_iff (A : GammaP p) {σ : Link p} :
    A • σ ∈ tangentDirs p ↔ σ ∈ tangentDirs p := by
  show nullPairing p (A • σ : Link p) = 0 ↔ nullPairing p σ = 0
  rw [nullPairing_smul]
  have hc : 0 < ‖GammaP.tangent A σ‖⁻¹ := inv_pos.2 (norm_pos_iff.2 (tangent_ne_zero p A σ))
  exact mul_eq_zero_iff_left hc.ne'

/-- `Γ_p` preserves `i⁺_R(ℓ(p))`. -/
theorem smul_mem_iPlusR_iff (A : GammaP p) {σ : Link p} : A • σ ∈ iPlusR p ↔ σ ∈ iPlusR p := by
  by_cases hp : p ∈ HS.piece 2 .bdMinus
  · rw [iPlusR_of_bdMinus hp, Set.mem_sdiff, Set.mem_sdiff, smul_mem_iPlus_iff, smul_mem_tangentDirs_iff]
  · rw [iPlusR_eq_iPlus hp, smul_mem_iPlus_iff]

/-- `Γ_p` preserves `i⁻_R(ℓ(p))`. -/
theorem smul_mem_iMinusR_iff (A : GammaP p) {σ : Link p} : A • σ ∈ iMinusR p ↔ σ ∈ iMinusR p := by
  by_cases hp : p ∈ HS.piece 2 .bdPlus
  · rw [iMinusR_of_bdPlus hp, Set.mem_sdiff, Set.mem_sdiff, smul_mem_iMinus_iff, smul_mem_tangentDirs_iff]
  · rw [iMinusR_eq_iMinus hp, smul_mem_iMinus_iff]

/-- **l.835–836, corrected, at every light-like `p`**: `i⁺_R(ℓ(p))` and `i⁻_R(ℓ(p))` are the
connected components of the complement of the two tangent directions. -/
theorem components_compl_tangentDirs_R (hp : p ∈ HS.piece 2 .bdPlus ∨ p ∈ HS.piece 2 .bdMinus) :
    {K | ∃ σ ∈ (tangentDirs p)ᶜ, connectedComponentIn (tangentDirs p)ᶜ σ = K} =
      {iPlusR p, iMinusR p} := by
  rcases hp with hp | hp
  · rw [components_compl_tangentDirs_of_bdPlus hp, iMinusR_of_bdPlus hp,
      iPlusR_eq_iPlus (not_bdMinus_of_bdPlus hp)]
  · rw [components_compl_tangentDirs_of_bdMinus hp, iPlusR_of_bdMinus hp,
      iMinusR_eq_iMinus (not_bdPlus_of_bdMinus hp)]

/-- The corrected arcs have the frontiers of the printed ones. -/
theorem frontier_iPlusR (p : HS 2) : frontier (iPlusR p) = frontier (iPlus p) := by
  by_cases hp : p ∈ HS.piece 2 .bdMinus
  · rw [iPlusR_of_bdMinus' hp, iPlus_of_bdMinus hp, lightDomain_deSitter_eq hp.1,
      frontier_nullNonneg hp.1, (isOpen_lt continuous_const (continuous_nullPairing p)).frontier_eq,
      closure_nullPos hp.1, nullNonneg_sdiff_pos]
  · rw [iPlusR_eq_iPlus hp]

theorem frontier_iMinusR (p : HS 2) : frontier (iMinusR p) = frontier (iMinus p) := by
  by_cases hp : p ∈ HS.piece 2 .bdPlus
  · rw [iMinusR_of_bdPlus' hp, iMinus_of_bdPlus hp, lightDomain_deSitter_eq hp.1,
      frontier_nullNonneg hp.1, (isOpen_lt continuous_const (continuous_nullPairing p)).frontier_eq,
      closure_nullPos hp.1, nullNonneg_sdiff_pos]
  · rw [iMinusR_eq_iMinus hp]

/-- **l.840, for the corrected arcs, at every `p`**: their extremities are precisely the fixed
points of `Γ_p`. -/
theorem frontier_iPlusR_union_frontier_iMinusR (p : HS 2) :
    frontier (iPlusR p) ∪ frontier (iMinusR p) = {σ : Link p | ∀ A : GammaP p, A • σ = σ} := by
  rw [frontier_iPlusR, frontier_iMinusR, frontier_iPlus_union_frontier_iMinus]

/-- `i⁺_c = closure i⁺_R` at every `p`. -/
theorem iPlusC_eq_closure_iPlusR (p : HS 2) : iPlusC p = closure (iPlusR p) := by
  by_cases hp : p ∈ HS.piece 2 .bdMinus
  · rw [iPlusC_of_bdMinus_eq_iPlus hp, iPlusR_of_bdMinus' hp, closure_nullPos hp.1,
      iPlus_of_bdMinus hp, lightDomain_deSitter_eq hp.1]
  · rw [iPlusR_eq_iPlus hp, iPlusC_eq_closure_iPlus]

theorem iMinusC_eq_closure_iMinusR (p : HS 2) : iMinusC p = closure (iMinusR p) := by
  by_cases hp : p ∈ HS.piece 2 .bdPlus
  · rw [iMinusC_of_bdPlus_eq_iMinus hp, iMinusR_of_bdPlus' hp, closure_nullPos hp.1,
      iMinus_of_bdPlus hp, lightDomain_deSitter_eq hp.1]
  · rw [iMinusR_eq_iMinus hp, iMinusC_eq_closure_iMinus]

end Corrected

/-! ### `i^±_R(L)` and l.844 at every `p` -/

section Circle

variable {L : Type*} [TopologicalSpace L]

/-- **`i⁺_R(L)`** (l.845, DEC-218 (b)): the points of `L` whose chart value lies in `i⁺_R(ℓ(p))`. -/
def GammaLinkCircle.iPlusLR (C : GammaLinkCircle L) : Set L :=
  {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ iPlusR C.pt}

/-- **`i⁻_R(L)`** (l.845, DEC-218 (b)). -/
def GammaLinkCircle.iMinusLR (C : GammaLinkCircle L) : Set L :=
  {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ iMinusR C.pt}

theorem GammaLinkCircle.mem_iPlusLR_iff_of_mem_maximalAtlas (C : GammaLinkCircle L)
    {e : OpenPartialHomeomorph L (Link C.pt)}
    (he : e ∈ @StructureGroupoid.maximalAtlas (Link C.pt) L _ _ C.atlas
      (gxGroupoid (GammaP C.pt) (Link C.pt))) {x : L} (hx : x ∈ e.source) :
    x ∈ C.iPlusLR ↔ e x ∈ iPlusR C.pt :=
  C.chart_mem_iff_of_mem_maximalAtlas (fun A _ => smul_mem_iPlusR_iff A) he hx

theorem GammaLinkCircle.mem_iMinusLR_iff_of_mem_maximalAtlas (C : GammaLinkCircle L)
    {e : OpenPartialHomeomorph L (Link C.pt)}
    (he : e ∈ @StructureGroupoid.maximalAtlas (Link C.pt) L _ _ C.atlas
      (gxGroupoid (GammaP C.pt) (Link C.pt))) {x : L} (hx : x ∈ e.source) :
    x ∈ C.iMinusLR ↔ e x ∈ iMinusR C.pt :=
  C.chart_mem_iff_of_mem_maximalAtlas (fun A _ => smul_mem_iMinusR_iff A) he hx

/-- `i⁺_R(L) ⊆ i⁺(L)`. -/
theorem GammaLinkCircle.iPlusLR_subset (C : GammaLinkCircle L) : C.iPlusLR ⊆ C.iPlusL := by
  exact fun x hx => iPlusR_subset C.pt hx

theorem GammaLinkCircle.iMinusLR_subset (C : GammaLinkCircle L) : C.iMinusLR ⊆ C.iMinusL := by
  exact fun x hx => iMinusR_subset C.pt hx

theorem GammaLinkCircle.iPlusLR_eq_of_not_bdMinus (C : GammaLinkCircle L)
    (hp : C.pt ∉ HS.piece 2 .bdMinus) : C.iPlusLR = C.iPlusL := by
  simp only [GammaLinkCircle.iPlusLR, GammaLinkCircle.iPlusL, iPlusR_eq_iPlus hp]

theorem GammaLinkCircle.iMinusLR_eq_of_not_bdPlus (C : GammaLinkCircle L)
    (hp : C.pt ∉ HS.piece 2 .bdPlus) : C.iMinusLR = C.iMinusL := by
  simp only [GammaLinkCircle.iMinusLR, GammaLinkCircle.iMinusL, iMinusR_eq_iMinus hp]

/-- At `∂ℍ²₋`, `i⁺_R(L)` is `i⁺(L)` minus the points whose chart value is a tangent direction (a
fixed point of `Γ_p`). -/
theorem GammaLinkCircle.iPlusLR_of_bdMinus (C : GammaLinkCircle L)
    (hp : C.pt ∈ HS.piece 2 .bdMinus) :
    C.iPlusLR = C.iPlusL \ {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ tangentDirs C.pt} := by
  ext x
  simp only [GammaLinkCircle.iPlusLR, GammaLinkCircle.iPlusL, iPlusR_of_bdMinus hp, Set.mem_sdiff,
    mem_setOf_eq]

theorem GammaLinkCircle.iMinusLR_of_bdPlus (C : GammaLinkCircle L)
    (hp : C.pt ∈ HS.piece 2 .bdPlus) :
    C.iMinusLR = C.iMinusL \ {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ tangentDirs C.pt} := by
  ext x
  simp only [GammaLinkCircle.iMinusLR, GammaLinkCircle.iMinusL, iMinusR_of_bdPlus hp, Set.mem_sdiff,
    mem_setOf_eq]

/-- For the regular link at `p ∈ ∂ℍ²₊`, the correction changes `i⁻(L)`. -/
theorem GammaLinkCircle.iMinusLR_regular_ne {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) :
    (GammaLinkCircle.regular p).iMinusLR ≠ (GammaLinkCircle.regular p).iMinusL := by
  intro h
  obtain ⟨τ, hτ⟩ : (tangentDirs p).Nonempty := by
    rw [tangentDirs_eq hp.1]; exact ⟨_, mem_insert _ _⟩
  have h1 : τ ∈ (GammaLinkCircle.regular p).iMinusL := by
    show (chartAt (Link p) τ) τ ∈ iMinus p
    rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id, iMinus_of_bdPlus hp]
    exact tangentDirs_subset_lightDomain_deSitter hp.1 hτ
  rw [← h] at h1
  have h2 : (chartAt (Link p) τ) τ ∈ iMinusR p := h1
  rw [chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id, iMinusR_of_bdPlus hp] at h2
  exact h2.2 hτ

variable {C : GammaLinkCircle L} {M : Type*} [TopologicalSpace M] {E : M → L}
  {d : M → Link C.pt}

theorem GammaLinkCircle.IsDevAlong.preimage_iPlusR (hd : C.IsDevAlong E d) :
    d ⁻¹' iPlusR C.pt = E ⁻¹' C.iPlusLR :=
  hd.preimage_eq fun A _ => smul_mem_iPlusR_iff A

theorem GammaLinkCircle.IsDevAlong.preimage_iMinusR (hd : C.IsDevAlong E d) :
    d ⁻¹' iMinusR C.pt = E ⁻¹' C.iMinusLR :=
  hd.preimage_eq fun A _ => smul_mem_iMinusR_iff A

/-- **l.844, deck invariance**, for the corrected arcs. -/
theorem GammaLinkCircle.IsDevAlong.deck_iPlusR (hd : C.IsDevAlong E d) {φ : M → M}
    (hφ : E ∘ φ = E) : φ ⁻¹' (d ⁻¹' iPlusR C.pt) = d ⁻¹' iPlusR C.pt := by
  rw [hd.preimage_iPlusR, ← preimage_comp, hφ]

theorem GammaLinkCircle.IsDevAlong.deck_iMinusR (hd : C.IsDevAlong E d) {φ : M → M}
    (hφ : E ∘ φ = E) : φ ⁻¹' (d ⁻¹' iMinusR C.pt) = d ⁻¹' iMinusR C.pt := by
  rw [hd.preimage_iMinusR, ← preimage_comp, hφ]

/-- **l.845**: the projection of `d⁻¹(i⁺_R(ℓ(p)))` to `L` is `i⁺_R(L)`. -/
theorem GammaLinkCircle.IsDevAlong.image_preimage_iPlusR (hd : C.IsDevAlong E d)
    (hE : Function.Surjective E) : E '' (d ⁻¹' iPlusR C.pt) = C.iPlusLR := by
  rw [hd.preimage_iPlusR, image_preimage_eq _ hE]

theorem GammaLinkCircle.IsDevAlong.image_preimage_iMinusR (hd : C.IsDevAlong E d)
    (hE : Function.Surjective E) : E '' (d ⁻¹' iMinusR C.pt) = C.iMinusLR := by
  rw [hd.preimage_iMinusR, image_preimage_eq _ hE]

/-- **l.844, openness, at every `p`**, for the corrected arcs. -/
theorem GammaLinkCircle.IsDevAlong.isOpen_preimage_iPlusR (hE : Continuous E)
    (hd : C.IsDevAlong E d) : IsOpen (d ⁻¹' iPlusR C.pt) :=
  (isOpen_iPlusR C.pt).preimage (hd.continuous hE)

theorem GammaLinkCircle.IsDevAlong.isOpen_preimage_iMinusR (hE : Continuous E)
    (hd : C.IsDevAlong E d) : IsOpen (d ⁻¹' iMinusR C.pt) :=
  (isOpen_iMinusR C.pt).preimage (hd.continuous hE)

/-- **Instance**: for the link of a regular point of `∂ℍ²₊` and its developing map,
`d⁻¹(i⁻_R(ℓ(p)))` is open (the contrast to `GX.not_isOpen_preimage_iMinus_regular`). -/
theorem isOpen_preimage_iMinusR_regular {p : HS 2} (hp : p ∈ HS.piece 2 .bdPlus) :
    ∃ E : ℝ → Link p, IsPeriodicCover E ∧ ∃ d : ℝ → Link p,
      (GammaLinkCircle.regular p).IsDevAlong E d ∧ IsOpen (d ⁻¹' iMinusR p) ∧
        ¬ IsOpen (d ⁻¹' iMinus p) := by
  obtain ⟨E, hE⟩ := exists_isPeriodicCover (isCircle_link p)
  refine ⟨E, hE, E, fun s => ⟨1, Eventually.of_forall fun s' => ?_⟩,
    (isOpen_iMinusR p).preimage hE.isCoveringMap.continuous, fun ho => ?_⟩
  · show E s' = (1 : GammaP p) • (chartAt (Link p) (E s)) (E s')
    rw [one_smul, chartAt_self_eq, OpenPartialHomeomorph.refl_apply, id]
  · have h := hE.isCoveringMap.isOpenMap _ ho
    rw [image_preimage_eq _ hE.surjective] at h
    exact not_isOpen_iMinus_of_bdPlus hp h

/-- **`bbsdef:circle_developing_map_preimages` under DEC-218 (b)**, assembled (l.842–846), at
every `p`: every `(Γ_p, ℓ(p))`-circle has a developing map `d : L̃ = ℝ → ℓ(p)` along its
universal covering; the preimages `d⁻¹(i^±_R(ℓ(p)))` are open, preserved by the deck
transformations, and project onto `i^±_R(L)`. -/
theorem GammaLinkCircle.devPreimagesR (C : GammaLinkCircle L) :
    ∃ E : ℝ → L, IsPeriodicCover E ∧ ∃ d : ℝ → Link C.pt, C.IsDevAlong E d ∧
      (∀ φ : ℝ → ℝ, E ∘ φ = E → φ ⁻¹' (d ⁻¹' iPlusR C.pt) = d ⁻¹' iPlusR C.pt ∧
        φ ⁻¹' (d ⁻¹' iMinusR C.pt) = d ⁻¹' iMinusR C.pt) ∧
      IsOpen (d ⁻¹' iPlusR C.pt) ∧ IsOpen (d ⁻¹' iMinusR C.pt) ∧
      E '' (d ⁻¹' iPlusR C.pt) = C.iPlusLR ∧ E '' (d ⁻¹' iMinusR C.pt) = C.iMinusLR := by
  obtain ⟨E, hE, d, hd, -⟩ := C.exists_isDevAlong
  have hEc := hE.isCoveringMap.continuous
  exact ⟨E, hE, d, hd, fun φ hφ => ⟨hd.deck_iPlusR hφ, hd.deck_iMinusR hφ⟩,
    hd.isOpen_preimage_iPlusR hEc, hd.isOpen_preimage_iMinusR hEc,
    hd.image_preimage_iPlusR hE.surjective, hd.image_preimage_iMinusR hE.surjective⟩

end Circle

/-! ### l.877 about `I±_c`, and the light-like types read with `i^±_R` -/

section Types

variable {L : Type*} [TopologicalSpace L] {C : GammaLinkCircle L} {θ : TpHS C.pt ≃ₗ[ℝ] ℂ}
  {E : ℝ → L} {D : ℝ → ℝ} {f : GTilde}

/-- **l.877 under DEC-218 (a)**: in the Misner case of a space-like singularity of degree `0`,
the developed image `I` is a connected component of `ℓ(p) ∖ (i⁺_c(ℓ(p)) ∪ i⁻_c(ℓ(p)))`. -/
theorem GammaLinkCircle.IsLiftedDev.misner_causal (h : C.IsLiftedDev θ E D f)
    (hp : C.pt ∈ HS.piece 2 .deSitter) (hh : GTilde.IsHyperbolic f) (hfix : ∃ x, f x = x)
    (hS : linkCover C.pt θ '' range D ⊆ {σ | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}) :
    ∃ σ ∈ (iPlusC C.pt ∪ iMinusC C.pt)ᶜ,
      connectedComponentIn (iPlusC C.pt ∪ iMinusC C.pt)ᶜ σ = linkCover C.pt θ '' range D := by
  obtain ⟨⟨K, ⟨τ, -, rfl⟩, hK⟩, -⟩ := h.spacelike_degree_zero_misner hp hh hfix hS
  have hcont : Continuous (linkCover C.pt θ ∘ D) :=
    (isCoveringMap_linkCover C.pt θ).continuous.comp h.2.1
  have hpre : IsPreconnected (linkCover C.pt θ '' range D) := by
    rw [← range_comp]; exact isPreconnected_range hcont
  have hx₀ : linkCover C.pt θ (D 0) ∈ linkCover C.pt θ '' range D := ⟨D 0, mem_range_self 0, rfl⟩
  have hSU : {σ : Link C.pt | 0 < Causal.Flat.minkQ (dsProj C.pt σ)} ⊆
      (iPlus C.pt ∪ iMinus C.pt)ᶜ := fun x hx hxU => by
    rw [iPlus_of_deSitter hp, iMinus_of_deSitter hp] at hxU
    exact (minkQ_neg_of_timelike hxU).not_gt hx
  rw [compl_iPlusC_union_iMinusC hp]
  refine ⟨_, hS hx₀, Subset.antisymm ?_ (hpre.subset_connectedComponentIn hx₀ hS)⟩
  have hx₀K := (hK ▸ hx₀ :
    linkCover C.pt θ (D 0) ∈ connectedComponentIn (iPlus C.pt ∪ iMinus C.pt)ᶜ τ ∩
      {σ : Link C.pt | 0 < Causal.Flat.minkQ (dsProj C.pt σ)}).1
  rw [hK]
  refine subset_inter ?_ (connectedComponentIn_subset _ _)
  rw [connectedComponentIn_eq hx₀K]
  exact connectedComponentIn_mono _ hSU

/-- **Space-like singularities of degree `0`, l.870–879 in the ruled form (DEC-218 (a))**: `I`
is `i⁺(ℓ(p))` (BTZ-like past), `i⁻(ℓ(p))` (BTZ-like future), time-like domains of record, or a
component of `ℓ(p) ∖ (i⁺_c ∪ i⁻_c)` (Misner), with `i^±(L)` as printed. -/
theorem GammaLinkCircle.IsLiftedDev.spacelike_degree_zero_ruled (hθ : IsOrientedTangent C.pt θ)
    (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .deSitter) (hh : GTilde.IsHyperbolic f)
    (hfix : ∃ x, f x = x) :
    (linkCover C.pt θ '' range D = iPlus C.pt ∧ C.iPlusL = univ ∧ C.iMinusL = ∅) ∨
    (linkCover C.pt θ '' range D = iMinus C.pt ∧ C.iMinusL = univ ∧ C.iPlusL = ∅) ∨
    ((∃ σ ∈ (iPlusC C.pt ∪ iMinusC C.pt)ᶜ,
      connectedComponentIn (iPlusC C.pt ∪ iMinusC C.pt)ᶜ σ = linkCover C.pt θ '' range D) ∧
      C.iPlusL = ∅ ∧ C.iMinusL = ∅) := by
  rcases GammaLinkCircle.IsLiftedDev.spacelike_degree_zero hθ h hp hh hfix with h1 | h1 |
    ⟨hsub, h1, h2⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr ⟨h.misner_causal hp hh hfix hsub, h1, h2⟩)

/-- **Instance**: at every `p ∈ dS²` there is a Misner `(Γ_p, ℓ(p))`-circle (`GX.exists_misner`)
whose developed image is a component of `ℓ(p) ∖ (i⁺_c ∪ i⁻_c)`. -/
theorem exists_misner_causal {p : HS 2} (hp : p ∈ HS.piece 2 .deSitter) :
    ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L), C.pt = p ∧
      ∃ (θ : TpHS C.pt ≃ₗ[ℝ] ℂ) (E : ℝ → L) (D : ℝ → ℝ) (f : GTilde),
        IsOrientedTangent C.pt θ ∧ C.IsLiftedDev θ E D f ∧ GTilde.IsHyperbolic f ∧
        (∃ x, f x = x) ∧ C.iPlusL = ∅ ∧ C.iMinusL = ∅ ∧
        ∃ σ ∈ (iPlusC C.pt ∪ iMinusC C.pt)ᶜ,
          connectedComponentIn (iPlusC C.pt ∪ iMinusC C.pt)ᶜ σ = linkCover C.pt θ '' range D := by
  obtain ⟨L, _, C, hCp, θ, E, D, f, hθ, h, hh, hfix, hS⟩ := exists_misner hp
  subst hCp
  refine ⟨L, inferInstance, C, rfl, θ, E, D, f, hθ, h, hh, hfix,
    h.iPlusL_eq_empty fun s hs => ?_, h.iMinusL_eq_empty fun s hs => ?_,
    h.misner_causal hp hh hfix hS⟩
  · rw [iPlus_of_deSitter hp] at hs
    exact (minkQ_neg_of_timelike (Or.inl hs)).not_gt (hS ⟨D s, mem_range_self s, rfl⟩)
  · rw [iMinus_of_deSitter hp] at hs
    exact (minkQ_neg_of_timelike (Or.inr hs)).not_gt (hS ⟨D s, mem_range_self s, rfl⟩)

/-- A `Γ_p`-invariant set `S` read on `L` is all of `L` when the developing map lies in `S`. -/
theorem GammaLinkCircle.IsLiftedDev.chartSet_eq_univ (h : C.IsLiftedDev θ E D f)
    {S : Set (Link C.pt)} (hS : ∀ (A : GammaP C.pt) σ, A • σ ∈ S ↔ σ ∈ S)
    (hs : ∀ s, linkCover C.pt θ (D s) ∈ S) :
    {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ S} = univ := by
  obtain ⟨hE, -, -, hd, -⟩ := h
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨s, rfl⟩ := hE.surjective x
  have : s ∈ (linkCover C.pt θ ∘ D) ⁻¹' S := hs s
  rw [hd.preimage_eq hS] at this
  exact this

/-- … and empty when the developing map avoids `S`. -/
theorem GammaLinkCircle.IsLiftedDev.chartSet_eq_empty (h : C.IsLiftedDev θ E D f)
    {S : Set (Link C.pt)} (hS : ∀ (A : GammaP C.pt) σ, A • σ ∈ S ↔ σ ∈ S)
    (hs : ∀ s, linkCover C.pt θ (D s) ∉ S) :
    {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ S} = ∅ := by
  obtain ⟨hE, -, -, hd, -⟩ := h
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨s, rfl⟩ := hE.surjective x
  have : s ∈ E ⁻¹' {x | @chartAt (Link C.pt) _ L _ C.atlas x x ∈ S} := hx
  rw [← hd.preimage_eq hS] at this
  exact hs s this

/-- **Light-like singularities of degree `0` at `p ∈ ∂ℍ²₊`, read with the corrected arcs**
(l.880–888): `I = i⁺_R(ℓ(p))` (future cuspidal) or `I = i⁻_R(ℓ(p))` (extreme BTZ-like future),
literally, and `i^±_R(L)` are as printed; the corrected and printed `i^±(L)` agree there. -/
theorem GammaLinkCircle.IsLiftedDev.bdPlus_degree_zero_R
    (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .bdPlus) (hpar : GTilde.IsParabolic f)
    (hfix : ∃ x, f x = x) :
    (linkCover C.pt θ '' range D = iPlusR C.pt ∧ C.iPlusLR = univ ∧ C.iMinusLR = ∅) ∨
    (linkCover C.pt θ '' range D = iMinusR C.pt ∧ C.iMinusLR = univ ∧ C.iPlusLR = ∅) := by
  rcases h.null_degree_zero hp.1 hpar hfix with hN | hP
  · have hI : linkCover C.pt θ '' range D = iPlusR C.pt := by rw [hN, iPlusR_of_bdPlus hp]
    refine Or.inl ⟨hI, h.chartSet_eq_univ (fun A _ => smul_mem_iPlusR_iff A)
      (GammaLinkCircle.linkCover_mem_of_image_eq _ hI),
      h.chartSet_eq_empty (fun A _ => smul_mem_iMinusR_iff A) fun s hs => ?_⟩
    rw [iMinusR_of_bdPlus' hp] at hs
    exact lt_asymm (show nullPairing C.pt _ < 0 from
      GammaLinkCircle.linkCover_mem_of_image_eq _ hN s) hs
  · have hI : linkCover C.pt θ '' range D = iMinusR C.pt := by rw [hP, iMinusR_of_bdPlus' hp]
    refine Or.inr ⟨hI, h.chartSet_eq_univ (fun A _ => smul_mem_iMinusR_iff A)
      (GammaLinkCircle.linkCover_mem_of_image_eq _ hI),
      h.chartSet_eq_empty (fun A _ => smul_mem_iPlusR_iff A) fun s hs => ?_⟩
    rw [iPlusR_of_bdPlus hp] at hs
    exact lt_asymm (show 0 < nullPairing C.pt _ from
      GammaLinkCircle.linkCover_mem_of_image_eq _ hP s) hs

/-- The same at `p ∈ ∂ℍ²₋` (l.889–891). -/
theorem GammaLinkCircle.IsLiftedDev.bdMinus_degree_zero_R
    (h : C.IsLiftedDev θ E D f) (hp : C.pt ∈ HS.piece 2 .bdMinus) (hpar : GTilde.IsParabolic f)
    (hfix : ∃ x, f x = x) :
    (linkCover C.pt θ '' range D = iMinusR C.pt ∧ C.iMinusLR = univ ∧ C.iPlusLR = ∅) ∨
    (linkCover C.pt θ '' range D = iPlusR C.pt ∧ C.iPlusLR = univ ∧ C.iMinusLR = ∅) := by
  rcases h.null_degree_zero hp.1 hpar hfix with hN | hP
  · have hI : linkCover C.pt θ '' range D = iMinusR C.pt := by rw [hN, iMinusR_of_bdMinus hp]
    refine Or.inl ⟨hI, h.chartSet_eq_univ (fun A _ => smul_mem_iMinusR_iff A)
      (GammaLinkCircle.linkCover_mem_of_image_eq _ hI),
      h.chartSet_eq_empty (fun A _ => smul_mem_iPlusR_iff A) fun s hs => ?_⟩
    rw [iPlusR_of_bdMinus' hp] at hs
    exact lt_asymm (show nullPairing C.pt _ < 0 from
      GammaLinkCircle.linkCover_mem_of_image_eq _ hN s) hs
  · have hI : linkCover C.pt θ '' range D = iPlusR C.pt := by rw [hP, iPlusR_of_bdMinus' hp]
    refine Or.inr ⟨hI, h.chartSet_eq_univ (fun A _ => smul_mem_iPlusR_iff A)
      (GammaLinkCircle.linkCover_mem_of_image_eq _ hI),
      h.chartSet_eq_empty (fun A _ => smul_mem_iMinusR_iff A) fun s hs => ?_⟩
    rw [iMinusR_of_bdMinus hp] at hs
    exact lt_asymm (show 0 < nullPairing C.pt _ from
      GammaLinkCircle.linkCover_mem_of_image_eq _ hP s) hs

end Types

end GX
