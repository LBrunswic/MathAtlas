import Causal.PuncturedChronology
import Causal.PushUpOfMinimalLocal

/-!
# « Around which `M` is causally plain » (`rem:K_plongement_hypotheses`): what plainness near a point gives

`rem:K_plongement_hypotheses` — `ETT.tex:951` (the sentence of l.953–956). No label is marked.
Programme target `T-abs-local-plainness` (`programme/roadmap.toml`; layer 1: ETT-layer imports only).

> Hypothesis $(b)$ is where push-up enters: at a point which is strongly tarentin in the past and
> around which $M$ is causally plain, $K^-(x)=I^-(x)$ (Proposition \ref{prop:tarentin_fort_K}) and
> $(b)$ reads $J^-(x)\subset\overline{I^-(x)}$, the classical density of the chronological past in the
> causal past.

« Causally plain » is defined for a spacetime, not at a point (`defi:causalement_plat`), so « around
which » has to be read. On the `E_{≥0}`-manifolds of the paper no reading matters: each of them is
causally plain (`Causal.SFALocal.causallyPlain`, model layer). For a general `M`, the readings, and what
is proved of each:

| reading of « around which `M` is causally plain » | the sentence |
|---|---|
| (1) some open `O ∋ x` is causally plain as a spacetime (`CausallyPlainAround`) | **false**, both halves: `not_kEqI_of_plainNear`, `not_density_of_plainNear` |
| (2) the inclusions of `defi:causalement_plat` hold in every open set of `M`, for the subsets `A` of some open `O ∋ x` | `K⁻(x) = I⁻(x)` is **false**: `puncturedChronology_plain_for_subsets` |
| (3) as (1), and `K⁻`, `I⁻` are those of the spacetime `O` | **true**: `Kminus_eq_Iminus_of_causallyPlainOn` |
| (4) as (1), and `K⁻(x)`, `I⁻(x)` are compared near `x` only | **true** if `M` is causally arc-connected and strongly causal (open form): `exists_Kminus_inter_eq_Iminus_inter` |
| (5) `M` is causally plain around every point of the closure of `J⁻(x)` | **true**, both halves: `Kminus_eq_Iminus_of_plainAround_past`, `Jminus_density_iff_of_plainAround_past` |
| (6) `M` is causally plain, the hypothesis of `prop:tarentin_fort_K` | **true**: `Causality.Jminus_subset_closure_Kminus_iff` (`Causal.LinesReachable`); it is the same as « around every point of `M` », `causallyPlain_iff_forall_plainAround` |

Under hypothesis (a) of `prop:K_plongement_ordre` the closure in (5) is no restriction:
`Jminus_density_iff_of_isClosed`. If `M` is causally arc-connected it is not needed either
(`Kminus_eq_Iminus_of_plainAround_past_of_arc`). Without one of the two it cannot be removed:
`gapLine_closure_needed`; that witness is not tarentin.

What the proof of `prop:tarentin_fort_K` uses at `x` is the conclusion of `lem:passe_coherent`,
`J⁻(I⁻(x)) = I⁻(x)`, push-up at `x`. With it in place of plainness both halves of the sentence hold:
`Jminus_density_iff_of_passe_coherent`. It is a condition on the whole past of `x`, which is why (1) is
not enough.

## Hypothesis checklist

| paper hypothesis | here |
|---|---|
| second countable, Hausdorff | ⚠ weakened in the true forms: first countable, `T1`; ✓ carried by the refutations |
| `x` strongly tarentin in the past | ✓ carried |
| absolutely minimal (`prop:tarentin_fort_K`) | ✓ a field of `Causality` (DEC-167, DEC-308) |
| tarentin (`prop:tarentin_fort_K`) | not used in the true forms; ✓ carried by the refutations of (1) and (2) |
| « around which `M` is causally plain » | read, as in the table |

## SCOPE (disclosed)

* The witness against (1) is `halfChronoLine`; it is moreover globally hyperbolic, strongly causal and
  causally arc-connected (`halfChronoLine_refutes_around`), so (a) of `prop:K_plongement_ordre` holds on
  it. Hypothesis (b) holds at `0` too: what fails is that (b) *reads* as the density of `I⁻`.
* Of (2), only `K⁻(x) = I⁻(x)` is refuted in Lean. By hand, not formalized, the second half fails too: in
  the closed half plane `t ≥ 0` of `ℝ^{1+1}`, with Minkowski's chronology and causal curves which may also
  run along the edge `t = 0` towards increasing `x`, a point `(t₀, x₀)`, `t₀ > 0`, has every `(0, y)`,
  `y < x₀ - t₀`, in `K⁻` and none of them in the closure of `I⁻`; the inclusions hold for the subsets of
  `t > 0`, and the spacetime is tarentin.
* In (4), whether causal arc-connectedness can be dropped is not examined.
* Whether (5) holds with `J⁻(x)` in place of its closure for `M` tarentin is not decided.
* The choice of a reading for the paper is the author's; nothing here makes it.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter
open Relation (TransGen)

universe u

variable {M : Type u} [TopologicalSpace M]

namespace Causality

variable {C D : Causality M} {U V W : Opens M} {A : Set M} {p q x y z : M}

/-! ### Plainness of open sets -/

/-- `M` is **causally plain around `x`**: some open set containing `x` is causally plain as a
spacetime. -/
def CausallyPlainAround (C : Causality M) (x : M) : Prop :=
  ∃ O : Opens M, x ∈ O ∧ C.CausallyPlainOn O

theorem CausallyPlainOn.mono (h : C.CausallyPlainOn W) (hV : V ≤ W) : C.CausallyPlainOn V :=
  fun U hU => h U (hU.trans hV)

theorem CausallyPlain.causallyPlainOn (h : C.CausallyPlain) (W : Opens M) : C.CausallyPlainOn W :=
  fun U _ => h U

theorem CausallyPlain.causallyPlainAround (h : C.CausallyPlain) (x : M) : C.CausallyPlainAround x :=
  ⟨⊤, trivial, h.causallyPlainOn ⊤⟩

theorem dual_causallyPlainAround : C.dual.CausallyPlainAround x ↔ C.CausallyPlainAround x := by
  simp only [CausallyPlainAround, dual_causallyPlainOn]

/-- Plainness of `W` reads the relations of the open subsets of `W` only. -/
theorem CausallyPlainOn.congr (hD : D.CausallyPlainOn W) (h : ∀ U : Opens M, U ≤ W → ∀ x y,
    (C.le U x y ↔ D.le U x y) ∧ (C.lt U x y ↔ D.lt U x y)) : C.CausallyPlainOn W := by
  intro U hU A
  have h1 : C.Jplus U A = D.Jplus U A := by
    ext z; simp only [Precausality.mem_Jplus, (h U hU _ _).1]
  have h2 : C.Jminus U A = D.Jminus U A := by
    ext z; simp only [Precausality.mem_Jminus, (h U hU _ _).1]
  have h3 : C.Iplus U A = D.Iplus U A := by
    ext z; simp only [Precausality.mem_Iplus, (h U hU _ _).2]
  have h4 : C.Iminus U A = D.Iminus U A := by
    ext z; simp only [Precausality.mem_Iminus, (h U hU _ _).2]
  rw [h1, h2, h3, h4]
  exact hD U hU A

/-- On a `T1` space, an open set which is causally plain around each of its points has push-up. -/
theorem pushUpOn_of_forall_plainAround [T1Space M] (h : ∀ x ∈ W, C.CausallyPlainAround x) :
    C.PushUpOn W :=
  AbsolutelyMinimalOn.pushUpOn_of_locallyPushUpOn (C.absolutelyMinimalOn W) fun x hx => by
    obtain ⟨O, hO, hP⟩ := h x hx
    exact ⟨O, hO, pushUpOn_of_causallyPlainOn_of_absolutelyMinimalOn (C.absolutelyMinimalOn O) hP⟩

private theorem interior_Jplus_subset_of_forall_plainAround [T1Space M]
    (h : ∀ x ∈ W, C.CausallyPlainAround x) (hU : U ≤ W) (A : Set M) :
    interior (C.Jplus U A) ⊆ closure (C.Iplus U A) := by
  intro y hy
  have hyU : y ∈ U := Precausality.Jplus_subset_carrier (interior_subset hy)
  obtain ⟨O, hyO, hP⟩ := h y (hU hyU)
  have hsub : interior (C.Jplus U A) ∩ O ⊆ C.Jplus (U ⊓ O) (C.Jplus U A) := fun z hz =>
    ⟨z, interior_subset hz.1, C.le_refl
      ⟨Precausality.Jplus_subset_carrier (interior_subset hz.1), hz.2⟩⟩
  have hcl := (hP (U ⊓ O) inf_le_right (C.Jplus U A)).1
    (interior_maximal hsub (isOpen_interior.inter O.isOpen) ⟨hy, hyO⟩)
  refine closure_mono ?_ hcl
  rintro z ⟨b, ⟨a, ha, hab⟩, hbz⟩
  exact ⟨a, ha, (pushUpOn_of_forall_plainAround h U hU).2 hab (C.lt_mono inf_le_left hbz)⟩

/-- **Causal plainness is local** on a `T1` space: an open set is causally plain iff it is so around
each of its points. -/
theorem causallyPlainOn_iff_forall_plainAround [T1Space M] :
    C.CausallyPlainOn W ↔ ∀ x ∈ W, C.CausallyPlainAround x :=
  ⟨fun h _ hx => ⟨W, hx, h⟩, fun h _ hU A => ⟨interior_Jplus_subset_of_forall_plainAround h hU A,
    interior_Jplus_subset_of_forall_plainAround (C := C.dual)
      (fun x hx => dual_causallyPlainAround.2 (h x hx)) hU A⟩⟩

/-- `M` is causally plain iff it is causally plain around every point (`T1`). -/
theorem causallyPlain_iff_forall_plainAround [T1Space M] :
    C.CausallyPlain ↔ ∀ x, C.CausallyPlainAround x := by
  rw [← causallyPlainOn_top, causallyPlainOn_iff_forall_plainAround]
  exact ⟨fun h x => h x trivial, fun h x _ => h x⟩

/-! ### `K⁻ = I⁻` from push-up at one point -/

/-- `prop:tarentin_fort_K` in an open set `U`, with what its proof uses: `x` is a limit of points of
`I⁻_U(x)`, and `q ≤_U y ≪_U x` implies `q ≪_U x`. -/
theorem Kminus_eq_Iminus_of_pushUp_at [FirstCountableTopology M]
    (hZ : ∀ N ∈ 𝓝 x, (C.Iminus U {x} ∩ N).Nonempty)
    (hJ : ∀ q y, C.le U q y → C.lt U y x → C.lt U q x) :
    C.Kminus U {x} = C.Iminus U {x} := by
  obtain ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
  choose u huI huB using fun n => hZ (B n) (hB.mem n)
  have hux : ∀ n, C.lt U (u n) x := fun n => by simpa using huI n
  have hu : Tendsto u atTop (𝓝 x) := hB.tendsto huB
  rw [Kminus_eq_of_tendsto hu fun n => Iplus_subset_interior_Jplus (by simpa using hux n)]
  refine Subset.antisymm ?_ ?_
  · intro q hq
    obtain ⟨N, hN⟩ := mem_iUnion.1 hq
    have hqN := interiorWithin_subset hN
    simp only [mem_iInter] at hqN
    have hqu : C.le U q (u N) := by simpa using hqN N le_rfl
    simpa using hJ q (u N) hqu (hux N)
  · intro q hq
    have hqx : C.lt U q x := by simpa using hq
    obtain ⟨r, hrx, hqr⟩ := hZ _ ((C.isOpen_lt_right U q).mem_nhds hqx)
    have hrx' : C.lt U r x := by simpa using hrx
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (hu.eventually ((C.isOpen_lt_right U r).mem_nhds hrx'))
    refine mem_iUnion.2 ⟨N, mem_interiorWithin_of_mem_nhds (by simpa using C.le_of_lt hqx) ?_⟩
    refine mem_of_superset ((C.isOpen_lt_left U r).mem_nhds hqr) fun z hz => ?_
    simp only [mem_iInter]
    intro n hn
    simpa using C.le_of_lt (C.lt_trans hz (hN n hn))

/-- **The sentence of `ETT.tex:953–956` with push-up at `x`**, `J⁻(I⁻(x)) ⊆ I⁻(x)` (the conclusion of
`lem:passe_coherent`), in place of plainness: at a point strongly tarentin in the past, `K⁻(x) = I⁻(x)`,
and (b) reads `J⁻(x) ⊆ cl I⁻(x)`. -/
theorem Jminus_density_iff_of_passe_coherent [FirstCountableTopology M] (hx : x ∈ C.Zminus)
    (h : C.Jminus ⊤ (C.Iminus ⊤ {x}) ⊆ C.Iminus ⊤ {x}) :
    C.Kminus ⊤ {x} = C.Iminus ⊤ {x} ∧
      (C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) ↔ C.Jminus ⊤ {x} ⊆ closure (C.Iminus ⊤ {x})) := by
  have h' : C.Kminus ⊤ {x} = C.Iminus ⊤ {x} := Kminus_eq_Iminus_of_pushUp_at hx fun q y hqy hyx =>
    Precausality.mem_Iminus_singleton.1 (h ⟨y, Precausality.mem_Iminus_singleton.2 hyx, hqy⟩)
  exact ⟨h', by rw [h']⟩

/-- A point strongly tarentin in the past is so in every open set that contains it (`T1`). -/
theorem Iminus_inter_nonempty_of_mem_Zminus [T1Space M] (hx : x ∈ C.Zminus) (hxU : x ∈ U) :
    ∀ N ∈ 𝓝 x, (C.Iminus U {x} ∩ N).Nonempty := by
  intro N hN
  obtain ⟨N', hN'N, hN'o, hxN'⟩ := mem_nhds_iff.1 hN
  obtain ⟨y, hy⟩ := Iminus_nonempty_of_mem_Zminus hx
  have hyx : C.dual.lt ⊤ x y := by simpa using hy
  obtain ⟨r, hr, -⟩ := (C.dual.absolutelyMinimalOn ⊤).exists_lt_inf le_rfl
    (U ⊓ ⟨N', hN'o⟩) (show x ∈ U ⊓ ⟨N', hN'o⟩ from ⟨hxU, hxN'⟩) hyx
  have hr' : C.lt (⊤ ⊓ (U ⊓ ⟨N', hN'o⟩)) r x := hr
  exact ⟨r, by simpa using C.lt_mono (inf_le_right.trans inf_le_left) hr',
    hN'N (C.lt_mem_left hr').2.2⟩

/-! ### Reading (3): in the plain open set itself -/

/-- **Reading (3)**: in an open set `U ∋ x` which is causally plain, `K⁻_U(x) = I⁻_U(x)` at a point
strongly tarentin in the past. -/
theorem Kminus_eq_Iminus_of_causallyPlainOn [FirstCountableTopology M] [T1Space M]
    (hP : C.CausallyPlainOn U) (hxU : x ∈ U) (hx : x ∈ C.Zminus) :
    C.Kminus U {x} = C.Iminus U {x} :=
  Kminus_eq_Iminus_of_pushUp_at (Iminus_inter_nonempty_of_mem_Zminus hx hxU) fun _ _ h h' =>
    (pushUpOn_of_causallyPlainOn_of_absolutelyMinimalOn (C.absolutelyMinimalOn U) hP U le_rfl).2 h h'

/-- Reading (3), future. -/
theorem Kplus_eq_Iplus_of_causallyPlainOn [FirstCountableTopology M] [T1Space M]
    (hP : C.CausallyPlainOn U) (hxU : x ∈ U) (hx : x ∈ C.Zplus) :
    C.Kplus U {x} = C.Iplus U {x} :=
  Kminus_eq_Iminus_of_causallyPlainOn (C := C.dual) (dual_causallyPlainOn.2 hP) hxU hx

/-! ### Reading (4): near the point -/

/-- In a causally plain open set `V ∋ x` causally convex in `M`, `K⁻(x)` and `I⁻(x)` have the same
trace, for `M` causally arc-connected. -/
theorem Kminus_inter_eq_Iminus_inter [FirstCountableTopology M] [T1Space M]
    (hC : C.CausallyArcConnected) (hV : C.CausallyConvexIn (V : Set M) ⊤)
    (hP : C.CausallyPlainOn V) (hxV : x ∈ V) (hx : x ∈ C.Zminus) :
    C.Kminus ⊤ {x} ∩ V = C.Iminus ⊤ {x} ∩ V := by
  obtain ⟨-, hI, hK⟩ := restriction_convexe_past hC hV (singleton_subset_iff.2 hxV)
  rw [← hI, ← hK, Kminus_eq_Iminus_of_causallyPlainOn hP hxV hx]

/-- **Reading (4)**: if `M` is causally arc-connected and strongly causal (open form), and causally
plain around `x ∈ Z⁻(M)`, then `K⁻(x)` and `I⁻(x)` coincide on arbitrarily small open neighbourhoods
of `x`. -/
theorem exists_Kminus_inter_eq_Iminus_inter [FirstCountableTopology M] [T1Space M]
    (hC : C.CausallyArcConnected) (hS : C.StronglyCausalOpen) (hP : C.CausallyPlainAround x)
    (hx : x ∈ C.Zminus) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ V : Opens M, x ∈ V ∧ (V : Set M) ⊆ N ∧ C.Kminus ⊤ {x} ∩ V = C.Iminus ⊤ {x} ∩ V := by
  obtain ⟨O, hxO, hO⟩ := hP
  obtain ⟨V, hxV, hVN, hV⟩ := hS x _ (inter_mem hN (O.isOpen.mem_nhds hxO))
  exact ⟨V, hxV, hVN.trans inter_subset_left, Kminus_inter_eq_Iminus_inter hC hV
    (hO.mono fun _ hz => (hVN hz).2) hxV hx⟩

/-! ### Reading (5): around the causal past -/

/-- A relation `q ≤ y` with `y ≤ x` is one of every open set that contains the closure of `J⁻(x)`. -/
theorem le_of_closure_Jminus_subset (hV : closure (C.Jminus ⊤ {x}) ⊆ V) (hqy : C.le ⊤ q y)
    (hyx : C.le ⊤ y x) : C.le V q y := by
  let F : Opens M := ⟨(closure (C.Jminus ⊤ {x}))ᶜ, isClosed_closure.isOpen_compl⟩
  have hS : ∀ z ∈ (⊤ : Opens M), ∃ O ∈ ({V, F} : Set (Opens M)), z ∈ O := by
    intro z _
    by_cases hz : z ∈ closure (C.Jminus ⊤ {x})
    · exact ⟨V, by simp, hV hz⟩
    · exact ⟨F, by simp, hz⟩
  have hch := (C.absolutelyMinimalOn ⊤ _ hS ⊤ le_rfl q y).1 hqy
  clear hqy
  have link : ∀ a b, (∃ O ∈ ({V, F} : Set (Opens M)), C.le (⊤ ⊓ O) a b) → C.le ⊤ b x →
      C.le V a b ∧ C.le ⊤ a x := by
    rintro a b ⟨O, hO, hab⟩ hbx
    have hax : C.le ⊤ a x := C.le_trans (C.le_mono le_top hab) hbx
    rcases hO with rfl | hO
    · exact ⟨C.le_mono inf_le_right hab, hax⟩
    · rw [mem_singleton_iff] at hO
      subst hO
      exact absurd (subset_closure (by simpa using hax)) (C.le_mem_left hab).2
  suffices C.le V q y ∧ C.le ⊤ q x from this.1
  induction hch using TransGen.head_induction_on with
  | single h => exact link _ _ h hyx
  | head h _ ih =>
    obtain ⟨h1, h2⟩ := link _ _ h ih.2
    exact ⟨C.le_trans h1 ih.1, h2⟩

private theorem Kminus_eq_Iminus_of_le_open [FirstCountableTopology M] [T1Space M]
    (hx : x ∈ C.Zminus) (hP : ∀ q ∈ V, C.CausallyPlainAround q)
    (hle : ∀ q y, C.le ⊤ q y → C.le ⊤ y x → C.le V q y) :
    C.Kminus ⊤ {x} = C.Iminus ⊤ {x} := by
  refine Kminus_eq_Iminus_of_pushUp_at hx fun q y hqy hyx => ?_
  have hyV := hle q y hqy (C.le_of_lt hyx)
  -- the first step `y ≪ r` of `y ≪ x` can be taken in `V`
  obtain ⟨r, hyr, hr⟩ := (C.absolutelyMinimalOn ⊤).exists_lt_inf le_rfl V (C.le_mem_right hyV) hyx
  have hqr : C.lt ⊤ q r := C.lt_mono le_top
    ((pushUpOn_of_forall_plainAround hP V le_rfl).2 hyV (C.lt_mono inf_le_right hyr))
  rcases hr with rfl | hr
  · exact hqr
  · exact C.lt_trans hqr hr

/-- The open set of the points around which `M` is causally plain. -/
def plainLocus (C : Causality M) : Opens M where
  carrier := {q | C.CausallyPlainAround q}
  is_open' := isOpen_iff_mem_nhds.2 fun _ ⟨O, hq, hO⟩ =>
    mem_of_superset (O.isOpen.mem_nhds hq) fun _ hz => ⟨O, hz, hO⟩

/-- **Reading (5)**: at a point strongly tarentin in the past, if `M` is causally plain around every
point of the closure of `J⁻(x)`, then `K⁻(x) = I⁻(x)`. -/
theorem Kminus_eq_Iminus_of_plainAround_past [FirstCountableTopology M] [T1Space M]
    (hx : x ∈ C.Zminus) (hP : ∀ q ∈ closure (C.Jminus ⊤ {x}), C.CausallyPlainAround q) :
    C.Kminus ⊤ {x} = C.Iminus ⊤ {x} :=
  Kminus_eq_Iminus_of_le_open (V := C.plainLocus) hx (fun _ h => h) fun _ _ h h' =>
    le_of_closure_Jminus_subset hP h h'

/-- Reading (5), future. -/
theorem Kplus_eq_Iplus_of_plainAround_future [FirstCountableTopology M] [T1Space M]
    (hx : x ∈ C.Zplus) (hP : ∀ q ∈ closure (C.Jplus ⊤ {x}), C.CausallyPlainAround q) :
    C.Kplus ⊤ {x} = C.Iplus ⊤ {x} :=
  Kminus_eq_Iminus_of_plainAround_past (C := C.dual) hx fun q hq =>
    dual_causallyPlainAround.2 (hP q hq)

/-- For `M` causally arc-connected, plainness around the points of `J⁻(x)` itself is enough. -/
theorem Kminus_eq_Iminus_of_plainAround_past_of_arc [FirstCountableTopology M] [T1Space M]
    (hC : C.CausallyArcConnected) (hx : x ∈ C.Zminus)
    (hP : ∀ q, C.le ⊤ q x → C.CausallyPlainAround q) : C.Kminus ⊤ {x} = C.Iminus ⊤ {x} := by
  refine Kminus_eq_Iminus_of_le_open (V := C.plainLocus) hx (fun _ h => h) fun q y h h' => ?_
  obtain ⟨c, hc, rfl, rfl⟩ := (hC ⊤ le_rfl q y).1.1 h
  refine (hC C.plainLocus le_top _ _).1.2 ⟨c, ⟨fun t ht => ?_, fun t ht N _ htN => ?_⟩, rfl, rfl⟩
  · exact hP _ (C.le_trans (hc.le_of_le ht.1 ht.2 le_rfl) h')
  · exact hc.rel t ht N le_top htN

/-- **The sentence of `ETT.tex:953–956` in reading (5)**: at a point strongly tarentin in the past, `M`
being causally plain around every point of the closure of `J⁻(x)`, `K⁻(x) = I⁻(x)`, and (b) reads
`J⁻(x) ⊆ cl I⁻(x)`. -/
theorem Jminus_density_iff_of_plainAround_past [FirstCountableTopology M] [T1Space M]
    (hx : x ∈ C.Zminus) (hP : ∀ q ∈ closure (C.Jminus ⊤ {x}), C.CausallyPlainAround q) :
    C.Kminus ⊤ {x} = C.Iminus ⊤ {x} ∧
      (C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) ↔ C.Jminus ⊤ {x} ⊆ closure (C.Iminus ⊤ {x})) := by
  have h := Kminus_eq_Iminus_of_plainAround_past hx hP
  exact ⟨h, by rw [h]⟩

/-- The same under hypothesis (a) of `prop:K_plongement_ordre`, `J⁻(x)` closed: plainness around the
points `q ≤ x` is enough. -/
theorem Jminus_density_iff_of_isClosed [FirstCountableTopology M] [T1Space M]
    (ha : IsClosed (C.Jminus ⊤ {x})) (hx : x ∈ C.Zminus)
    (hP : ∀ q, C.le ⊤ q x → C.CausallyPlainAround q) :
    C.Kminus ⊤ {x} = C.Iminus ⊤ {x} ∧
      (C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) ↔ C.Jminus ⊤ {x} ⊆ closure (C.Iminus ⊤ {x})) :=
  Jminus_density_iff_of_plainAround_past hx fun q hq => hP q (by simpa [ha.closure_eq] using hq)

end Causality

/-! ### Reading (1) is false: the half-chronological line -/

/-- The half-chronological line is causally plain on `]-1, +∞[`: there its relations are the timelike
line's. -/
theorem halfChronoLine_causallyPlainOn :
    halfChronoLine.CausallyPlainOn ⟨Ioi (-1), isOpen_Ioi⟩ := by
  refine (timelikeLine_causallyPlain.causallyPlainOn _).congr fun U hU x y => ⟨Iff.rfl, ?_⟩
  rw [halfChronoLine_lt, timelikeLine_lt]
  exact ⟨fun h => h.2, fun h => ⟨hU (h.2 (left_mem_Icc.2 h.1.le)), h⟩⟩

theorem halfChronoLine_plainAround_zero : halfChronoLine.CausallyPlainAround 0 :=
  ⟨⟨Ioi (-1), isOpen_Ioi⟩, show (-1 : ℝ) < 0 by norm_num, halfChronoLine_causallyPlainOn⟩

theorem halfChronoLine_Kminus_zero : halfChronoLine.Kminus ⊤ {0} = Iio 0 := by
  rw [Causality.Kminus_eq_Jminus_diff halfChronoLine_isCausal
    (Causality.singularPastAt_of_le_iff (fun x y => by simp) 0), halfChronoLine_Jminus_zero]
  exact Iic_sdiff_right

/-- **The sentence fails on the half-chronological line, at `x = 0`.** It is globally hyperbolic,
strongly causal, causally arc-connected and tarentin; `0` is strongly tarentin in the past and
`]-1, +∞[ ∋ 0` is causally plain. But `K⁻(0) = ]-∞, 0[` and `I⁻(0) = ]-1, 0[`; hypothesis (b) holds at
`0`, and `J⁻(0)` is not in the closure of `I⁻(0)`. -/
theorem halfChronoLine_refutes_around :
    (halfChronoLine.GloballyHyperbolic ∧ halfChronoLine.StronglyCausal ∧
      halfChronoLine.CausallyArcConnected ∧ halfChronoLine.Tarentin) ∧
    (0 : ℝ) ∈ halfChronoLine.Zminus ∧ halfChronoLine.CausallyPlainAround 0 ∧
    halfChronoLine.Kminus ⊤ {0} = Iio 0 ∧ halfChronoLine.Iminus ⊤ {0} = Ioo (-1) 0 ∧
    halfChronoLine.Jminus ⊤ {0} ⊆ closure (halfChronoLine.Kminus ⊤ {0}) ∧
    ¬ halfChronoLine.Jminus ⊤ {0} ⊆ closure (halfChronoLine.Iminus ⊤ {0}) := by
  refine ⟨⟨timelikeLine_globallyHyperbolic, timelikeLine_stronglyCausal,
    halfChronoLine_causallyArcConnected, halfChronoLine_tarentin⟩, halfChronoLine_mem_Zminus,
    halfChronoLine_plainAround_zero, halfChronoLine_Kminus_zero, halfChronoLine_Iminus_zero, ?_, ?_⟩
  · rw [halfChronoLine_Kminus_zero, closure_Iio, halfChronoLine_Jminus_zero]
  · rw [halfChronoLine_Iminus_zero, halfChronoLine_Jminus_zero,
      closure_Ioo (by norm_num : (-1 : ℝ) ≠ 0)]
    intro h
    have := (h (show (-2 : ℝ) ∈ Iic 0 by norm_num)).1
    norm_num at this

/-- `ETT.tex:953–955` in reading (1): « at a point which is strongly tarentin in the past and around
which `M` is causally plain, `K⁻(x) = I⁻(x)` », for `M` tarentin (a hypothesis of
`prop:tarentin_fort_K` which the sentence does not repeat). -/
def KEqIOfPlainNear : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] (C : Causality M) (x : M),
    C.Tarentin → x ∈ C.Zminus → C.CausallyPlainAround x → C.Kminus ⊤ {x} = C.Iminus ⊤ {x}

/-- `ETT.tex:955–956` in reading (1): at such a point, « (b) reads `J⁻(x) ⊆ cl I⁻(x)` ». -/
def DensityOfPlainNear : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] (C : Causality M) (x : M),
    C.Tarentin → x ∈ C.Zminus → C.CausallyPlainAround x →
      (C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x}) ↔ C.Jminus ⊤ {x} ⊆ closure (C.Iminus ⊤ {x}))

/-- **In reading (1), `K⁻(x) = I⁻(x)` is false.** -/
theorem not_kEqI_of_plainNear : ¬ KEqIOfPlainNear := by
  intro h
  obtain ⟨⟨-, -, -, hT⟩, hZ, hP, -, -, hb, hd⟩ := halfChronoLine_refutes_around
  exact hd (h ℝ halfChronoLine 0 hT hZ hP ▸ hb)

/-- **In reading (1), « (b) reads `J⁻(x) ⊆ cl I⁻(x)` » is false.** -/
theorem not_density_of_plainNear : ¬ DensityOfPlainNear := by
  intro h
  obtain ⟨⟨-, -, -, hT⟩, hZ, hP, -, -, hb, hd⟩ := halfChronoLine_refutes_around
  exact hd ((h ℝ halfChronoLine 0 hT hZ hP).1 hb)

/-! ### Reading (2) is false: the timelike line without the chronology of `0` -/

/-- The timelike line without the chronology of `0` is causally plain around every other point. -/
theorem puncturedChronology_plainAround {x : ℝ} (hx : x ≠ 0) :
    puncturedChronology.CausallyPlainAround x := by
  refine ⟨⟨{0}ᶜ, isOpen_compl_singleton⟩, hx,
    (timelikeLine_causallyPlain.causallyPlainOn _).congr fun U hU x y => ⟨Iff.rfl, ?_⟩⟩
  rw [puncturedChronology_lt]
  exact ⟨fun h => h.1, fun h => ⟨h, hU (timelikeLine.lt_mem_left h), hU (timelikeLine.lt_mem_right h)⟩⟩

theorem puncturedChronology_mem_Zminus {x : ℝ} (hx : x ≠ 0) : x ∈ puncturedChronology.Zminus := by
  intro N hN
  obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ :=
    mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hN (isOpen_compl_singleton.mem_nhds hx))
  have h := hlr (show (l + x) / 2 ∈ Ioo l r from ⟨by linarith, by linarith⟩)
  refine ⟨(l + x) / 2, ?_, h.1⟩
  rw [Precausality.mem_Iminus_singleton, puncturedChronology_lt, timelikeLine_lt]
  exact ⟨⟨by linarith, fun _ _ => trivial⟩, h.2, hx⟩

/-- **Reading (2) does not give `K⁻(x) = I⁻(x)`.** On the timelike line without the chronology of `0`,
which is globally hyperbolic, strongly causal and tarentin, the two inclusions of
`defi:causalement_plat` hold in every open set of `ℝ` for all subsets `A` of `]0, +∞[`, and `1` is
strongly tarentin in the past; but `0 ∈ K⁻(1)` and `0 ∉ I⁻(1)`. -/
theorem puncturedChronology_plain_for_subsets :
    (puncturedChronology.GloballyHyperbolic ∧ puncturedChronology.StronglyCausal ∧
      puncturedChronology.Tarentin) ∧
    (1 : ℝ) ∈ puncturedChronology.Zminus ∧
    (∀ (W : Opens ℝ) (A : Set ℝ), A ⊆ Ioi 0 →
      interior (puncturedChronology.Jplus W A) ⊆ closure (puncturedChronology.Iplus W A) ∧
      interior (puncturedChronology.Jminus W A) ⊆ closure (puncturedChronology.Iminus W A)) ∧
    (0 : ℝ) ∈ puncturedChronology.Kminus ⊤ {1} ∧ (0 : ℝ) ∉ puncturedChronology.Iminus ⊤ {1} := by
  refine ⟨⟨timelikeLine_globallyHyperbolic, timelikeLine_stronglyCausal, timelikeLine_tarentin⟩,
    puncturedChronology_mem_Zminus one_ne_zero, fun W A hA => ⟨?_, ?_⟩, ?_, fun h => ?_⟩
  · refine ((timelikeLine_causallyPlain W A).1).trans (closure_mono ?_)
    rintro y ⟨a, ha, hay⟩
    have ha0 : (0 : ℝ) < a := hA ha
    exact ⟨a, ha, hay, ha0.ne', (ha0.trans hay.1).ne'⟩
  · refine ((timelikeLine_causallyPlain W A).2).trans ?_
    have hd : Dense ({0}ᶜ : Set ℝ) := dense_compl_singleton 0
    refine closure_minimal ((hd.open_subset_closure_inter Causality.isOpen_Iminus).trans
      (closure_mono ?_)) isClosed_closure
    rintro y ⟨⟨a, ha, hya⟩, hy⟩
    exact ⟨a, ha, hya, hy, (show (0 : ℝ) < a from hA ha).ne'⟩
  · rw [Causality.Kminus_eq_Jminus_diff (C := puncturedChronology) timelikeLine_isCausal
      (Causality.singularPastAt_of_le_iff (fun x y => timelikeLine_le_top) 1)]
    exact ⟨⟨1, rfl, timelikeLine_le_top.2 zero_le_one⟩, by norm_num⟩
  · exact puncturedChronology_not_lt_zero.2 (Precausality.mem_Iminus_singleton.1 h)

/-- **Reading (5) is weaker than global plainness**, and its hypotheses are met: at `-1`, the timelike
line without the chronology of `0` is causally plain around every point of the closure of `J⁻(-1)`, so
that `K⁻(-1) = I⁻(-1)`, and it is not causally plain. -/
theorem puncturedChronology_plainAround_past :
    ¬ puncturedChronology.CausallyPlain ∧ (-1 : ℝ) ∈ puncturedChronology.Zminus ∧
    (∀ q ∈ closure (puncturedChronology.Jminus ⊤ {-1}), puncturedChronology.CausallyPlainAround q) ∧
    puncturedChronology.Kminus ⊤ {-1} = puncturedChronology.Iminus ⊤ {-1} := by
  have hZ : (-1 : ℝ) ∈ puncturedChronology.Zminus := puncturedChronology_mem_Zminus (by norm_num)
  have hP : ∀ q ∈ closure (puncturedChronology.Jminus ⊤ {-1}),
      puncturedChronology.CausallyPlainAround q := by
    intro q hq
    have hsub : puncturedChronology.Jminus ⊤ {-1} ⊆ Iic (-1) := by
      rintro z ⟨_, rfl, hz⟩
      exact hz.1
    have hq' : q ≤ -1 := closure_minimal hsub isClosed_Iic hq
    exact puncturedChronology_plainAround (by linarith : q < 0).ne
  exact ⟨puncturedChronology_not_causallyPlain, hZ, hP,
    Causality.Kminus_eq_Iminus_of_plainAround_past hZ hP⟩

/-! ### The closure in reading (5) -/

/-- The precausality of the **gap line**: `x ≤_U y` iff `x = y`, or `x < y`, `[x, y] ⊆ U` and neither end
is `0`; `x ≪_U y` iff `x < y` and `[x, y] ⊆ U ∖ {0}`. -/
def gapLinePre : Precausality ℝ where
  le U x y := (x = y ∧ x ∈ U) ∨ puncturedChronology.lt U x y
  lt U x y := timelikeLine.lt (U ⊓ ⟨{0}ᶜ, isOpen_compl_singleton⟩) x y
  le_mem_left h := h.elim (fun h => h.2) puncturedChronology.lt_mem_left
  le_mem_right h := h.elim (fun h => h.1 ▸ h.2) puncturedChronology.lt_mem_right
  lt_mem_left h := (timelikeLine.lt_mem_left h).1
  lt_mem_right h := (timelikeLine.lt_mem_right h).1
  le_refl h := Or.inl ⟨rfl, h⟩
  le_trans := by
    rintro U x y z (⟨rfl, -⟩ | h) (⟨rfl, h'⟩ | h')
    · exact Or.inl ⟨rfl, h'⟩
    · exact Or.inr h'
    · exact Or.inr h
    · exact Or.inr (puncturedChronology.lt_trans h h')
  lt_trans h h' := timelikeLine.lt_trans h h'
  le_mono h _ _ h' := h'.imp (fun h' => ⟨h'.1, h h'.2⟩) (puncturedChronology.lt_mono h)
  lt_mono h _ _ h' := timelikeLine.lt_mono (inf_le_inf_right _ h) h'

theorem gapLinePre_glues : gapLinePre.Glues := by
  intro W S hS V hV x y
  refine ⟨?_, fun h => ?_⟩
  · rintro (⟨rfl, hx⟩ | h)
    · obtain ⟨O, hO, hxO⟩ := hS x (hV hx)
      exact TransGen.single ⟨O, hO, Or.inl ⟨rfl, hx, hxO⟩⟩
    · exact ((puncturedChronology_glues W S hS V hV x y).2 h).mono fun _ _ ⟨O, hO, h⟩ =>
        ⟨O, hO, Or.inr h⟩
  · refine ((timelikeLine_absolutelyMinimalOn W S hS _ (inf_le_left.trans hV) x y).2 h).mono ?_
    rintro a b ⟨O, hO, hab⟩
    exact ⟨O, hO, by rwa [inf_right_comm] at hab⟩

/-- The **gap line**: causal relations jump over `0`, chronological ones do not, and `0` is related to
itself only. -/
def gapLine : Causality ℝ where
  toPrecausality := gapLinePre
  le_of_lt {U x y} h := by
    have h' : timelikeLine.lt (U ⊓ ⟨{0}ᶜ, isOpen_compl_singleton⟩) x y := h
    exact Or.inr ⟨timelikeLine.lt_mono inf_le_left h', (timelikeLine.lt_mem_left h').2,
      (timelikeLine.lt_mem_right h').2⟩
  isOpen_lt_right U x := timelikeLine.isOpen_lt_right _ x
  isOpen_lt_left U x := timelikeLine.isOpen_lt_left _ x
  glues := gapLinePre_glues

theorem gapLine_le {U : Opens ℝ} {x y : ℝ} :
    gapLine.le U x y ↔ (x = y ∧ x ∈ U) ∨ puncturedChronology.lt U x y := Iff.rfl

theorem gapLine_lt {U : Opens ℝ} {x y : ℝ} :
    gapLine.lt U x y ↔ timelikeLine.lt (U ⊓ ⟨{0}ᶜ, isOpen_compl_singleton⟩) x y := Iff.rfl

theorem gapLine_plainAround {x : ℝ} (hx : x ≠ 0) : gapLine.CausallyPlainAround x := by
  refine ⟨⟨{0}ᶜ, isOpen_compl_singleton⟩, hx,
    (timelikeLine_causallyPlain.causallyPlainOn _).congr fun U hU x y => ⟨?_, ?_⟩⟩
  · rw [gapLine_le, puncturedChronology_lt]
    constructor
    · rintro (⟨rfl, h⟩ | h)
      · exact timelikeLine.le_refl h
      · exact timelikeLine.le_of_lt h.1
    · intro h
      rcases h.1.eq_or_lt with h' | h'
      · exact Or.inl ⟨h', timelikeLine.le_mem_left h⟩
      · exact Or.inr ⟨⟨h', h.2⟩, hU (timelikeLine.le_mem_left h), hU (timelikeLine.le_mem_right h)⟩
  · rw [gapLine_lt, inf_eq_left.2 hU]

/-- **The closure in reading (5) cannot be replaced by `J⁻(x)`** when `J⁻(x)` is not closed and `M` is not
causally arc-connected: on the gap line `1` is strongly tarentin in the past and the line is causally
plain around every point of `J⁻(1)`, but `-1 ∈ K⁻(1)` and `-1 ∉ I⁻(1)`. The gap line is not
tarentin. -/
theorem gapLine_closure_needed :
    (1 : ℝ) ∈ gapLine.Zminus ∧ (∀ q, gapLine.le ⊤ q 1 → gapLine.CausallyPlainAround q) ∧
    (-1 : ℝ) ∈ gapLine.Kminus ⊤ {1} ∧ (-1 : ℝ) ∉ gapLine.Iminus ⊤ {1} ∧ ¬ gapLine.Tarentin := by
  have hle : ∀ a b : ℝ, a < 0 → 0 < b → gapLine.le ⊤ a b := fun a b ha hb =>
    Or.inr ⟨⟨ha.trans hb, fun _ _ => trivial⟩, ha.ne, hb.ne'⟩
  refine ⟨fun N hN => ?_, fun q hq => ?_, ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨l, r, ⟨hl, hr⟩, hlr⟩ :=
      mem_nhds_iff_exists_Ioo_subset.1 (inter_mem hN (Ioi_mem_nhds (zero_lt_one' ℝ)))
    have h := hlr (show (l + 1) / 2 ∈ Ioo l r from ⟨by linarith, by linarith⟩)
    refine ⟨(l + 1) / 2, ?_, h.1⟩
    rw [Precausality.mem_Iminus_singleton, gapLine_lt, timelikeLine_lt]
    exact ⟨by linarith, fun z hz => ⟨trivial, ((show (0 : ℝ) < _ from h.2).trans_le hz.1).ne'⟩⟩
  · refine gapLine_plainAround ?_
    rcases hq with ⟨rfl, -⟩ | hq
    · exact one_ne_zero
    · exact hq.2.1
  · rw [Causality.mem_Kminus_singleton]
    intro v hv
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually (Ioi_mem_nhds (zero_lt_one' ℝ)))
    refine ⟨N, mem_interiorWithin_of_mem_nhds (by simpa using hle (-1) 1 (by norm_num) one_pos) ?_⟩
    refine mem_of_superset (Iio_mem_nhds (show (-1 : ℝ) < 0 by norm_num)) fun z hz => ⟨?_, ?_⟩
    · simpa using hle z 1 hz one_pos
    · simp only [mem_iInter]
      intro n hn
      simpa using hle z (v n) hz (hN n hn)
  · rw [Precausality.mem_Iminus_singleton, gapLine_lt, timelikeLine_lt] at h
    exact (h.2 (show (0 : ℝ) ∈ Icc (-1) 1 by norm_num)).2 rfl
  · obtain ⟨p, -, q, -, h0⟩ := h 0 univ univ_mem
    have h0' := Causality.mem_diamond.1 (Causality.openDiamond_subset_diamond h0)
    have hp : p = 0 := h0'.1.elim (fun h => h.1) fun h => absurd rfl h.2.2
    have hq : (0 : ℝ) = q := h0'.2.elim (fun h => h.1) fun h => absurd rfl h.2.1
    subst hp hq
    have hs : gapLine.openDiamond ⊤ 0 0 ⊆ {0} := fun z hz =>
      (Causality.mem_diamond.1 (Causality.openDiamond_subset_diamond hz)).1.elim
        (fun h => h.1.symm) fun h => absurd rfl h.2.1
    have := interior_maximal hs Causality.isOpen_openDiamond h0
    simp at this

end Causal
