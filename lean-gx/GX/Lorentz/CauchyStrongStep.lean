import GX.Lorentz.CauchySlabs
import Causal.DiamondConfinement

/-!
# BBS § 6.5, toward strong causality of the Cauchy class: an escape propagates along a failure of strong causality, cannot sit on an acausal surface, and steps into `J⁺(S)`

Target `T-bbs-sc-cauchy-step` (`roadmap/roadmap.toml`, kind `research`; route
`papers/bbs/NOTES-3+1.md` N41 §§ 3–5). No ledger label of its own: **nothing is marked**. The
escape data of `T-bbs-sc-escape` (N41 § 2) are taken as explicit hypotheses, so this file does
not import `StrongCausalEscape`; the assembly planned in N41 § 5 would compose
the two; it was dropped, strong causality being proved otherwise (`GX.Lorentz.CauchyGloballyHyperbolic`). Model-free. Lives under `GX/Lorentz/` once graduated (DEC-33): imports the strict
`GX.Lorentz.CauchySlabs` (lean-causal through it). **0 `sorry`**, standard axioms only.

> Let $l$ be an inextendible causal curve in $M$. It intersects the Cauchy surface $S$,
> and since $S$ is achronal, $l$ cannot be periodic. (`colI_v1.tex` l.2493–2494)

Item (b) below is the local form of that sentence (N41 § 4).

**Escape data at `y`** (N41 § 2): sequences `a b e f : ℕ → M` and points `e₀ f₀` with
`a n, b n → y`, `e n → e₀`, `f n → f₀`, `a n ≤ e n ≤ f n ≤ b n` (all `C.le ⊤`), `y ≤ e₀` and
`f₀ ≤ y`. Each theorem below takes only the part of the data its proof uses (kb/0007); the full
data supply every part (`a n ≤ f n` is `le_trans` of `a n ≤ e n` and `e n ≤ f n`).

## Main declarations

* (a) **propagation**: `GX.CauchyStrongStep.exists_nhds_not_causallyConvex_of_escape_future`
  (T2, Tarentin, `J⁺` of open sets open, `f₀ ≠ y`: some neighbourhood of `f₀` contains no
  neighbourhood of `f₀` causally convex in `M`, i.e. strong causality fails at `f₀`), its dual
  `…_of_escape_past` (at `e₀`, with `J⁻` of open sets open), and the global corollaries
  `stronglyCausal_fails_of_escape_future`, `stronglyCausal_fails_of_escape_past` (through
  `stronglyCausal_fails_of_exists_nhds`).
* (b) **not on the surface**: `GX.CauchyStrongStep.false_of_escape_at_mem` (causal, `S`
  acausal, `J^±(S)` closed and covering `M`, escape data at `s ∈ S` with `e₀ ≠ s ≠ f₀`), with
  the lemmas `notMem_Jminus_of_le_of_ne`, `notMem_Jplus_of_le_of_ne`.
* (c) **the step clause**: `GX.CauchyStrongStep.mem_Jplus_of_escape_of_notMem_Jminus`
  (`y ∉ J⁻(S)` gives `f₀ ∈ J⁺(S)`) and its dual `mem_Jminus_of_escape_of_notMem_Jplus`
  (`y ∉ J⁺(S)` gives `e₀ ∈ J⁻(S)`); `step_future`, `step_past` package (a) and (c) as the
  step of N41 § 5 minus `f₀ ∉ S` (which needs (b) at `f₀`, hence an escape at `f₀`: the
  assembly's business).
* **instances**: `GX.CauchyStrongStep.timelikeLine_hypotheses` (the timelike line with
  `S = {0}` satisfies every hypothesis of (a), (b), (c) but the escape data),
  `timelikeLine_step_instance` ((c) on it at `y = 1`), and `twoWayLine_escape_instance`
  (lean-causal's `Causal.twoWayLine`, a T2 Tarentin causality on `ℝ` with `J^±` of open sets
  open, every two points related, with escape data at `0` and `f₀ = 1`: (a) fires non-vacuously).

## Hypothesis checklist (the roadmap block)

| roadmap | here |
|---|---|
| (a) `T2Space M`, `C.Tarentin`, `C.Jplus ⊤` of open sets open, `f₀ ≠ y` | ✓ (`J⁺` of every `V : Opens M`) |
| (a) escape data at `y` | ⚠ weakened: only `a n → y`, `f n → f₀`, `a n ≤ f n`, `f₀ ≤ y` |
| (a) dual for `e₀`, `C.Jminus ⊤` of open sets open | ✓ uses `b n → y`, `e n → e₀`, `e n ≤ b n`, `y ≤ e₀` |
| (b) `C.IsCausal`, `C.IsAcausal S`, `J^±(S)` closed, cover, `s ∈ S`, `e₀ ≠ s ≠ f₀` | ✓ |
| (b) escape data at `s` | ⚠ weakened: `e n → e₀`, `f n → f₀`, `e n ≤ f n`, `s ≤ e₀`, `f₀ ≤ s` |
| (c) same hypotheses on `S`, `y ∉ J⁻(S)` gives `f₀ ∈ J⁺(S)`; dual | ⚠ weakened: `C.IsCausal` and `C.IsAcausal S` dropped (unused) |

## SCOPE (disclosed)

* Nothing of the paper is marked: the target is research (N41) and `bbsprop:ghtime`'s proof is
  only quoted. The assembly of N41 § 5 (the engine's chain) is not here.
* The conclusion of (a) is written out, `∃ U ∈ 𝓝 f₀, ∀ V ∈ 𝓝 f₀, V ⊆ U → ¬ C.CausallyConvexIn V ⊤`,
  the negation of lean-causal's `StronglyCausal` at the point `f₀`; no new definition is made.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`; lean-causal at the
package's pin (through `GX.Lorentz.CauchySlabs`).
-/

open Set Filter Topology Causal

namespace GX

namespace CauchyStrongStep

variable {M : Type*} [TopologicalSpace M] {C : Causal.Causality M}

/-! ### (a) Propagation -/

/-- **(a) An escape propagates to `f₀`** (N41 § 3): in a T2 Tarentin spacetime whose causal
futures of open sets are open, an escape at `y` with `f₀ ≠ y` makes strong causality fail at
`f₀`. Of the escape data only `a n → y`, `f n → f₀`, `a n ≤ f n` and `f₀ ≤ y` are used. -/
theorem exists_nhds_not_causallyConvex_of_escape_future [T2Space M] (hT : C.Tarentin)
    (hJp : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jplus ⊤ V)) {a f : ℕ → M} {y f₀ : M}
    (ha : Tendsto a atTop (𝓝 y)) (hf : Tendsto f atTop (𝓝 f₀))
    (haf : ∀ n, C.le ⊤ (a n) (f n)) (hfy : C.le ⊤ f₀ y) (hne : f₀ ≠ y) :
    ∃ U ∈ 𝓝 f₀, ∀ V ∈ 𝓝 f₀, V ⊆ U → ¬ C.CausallyConvexIn V ⊤ := by
  obtain ⟨Of, Oy, hOf, hOy, hfOf, hyOy, hdis⟩ := t2_separation hne
  refine ⟨Of, hOf.mem_nhds hfOf, fun V hV hVU hconv => ?_⟩
  obtain ⟨r, hrV, r', -, hfr⟩ := hT f₀ V hV
  let O : TopologicalSpace.Opens M := ⟨C.openDiamond ⊤ r r', isOpen_interior⟩
  have hyJ : y ∈ C.Jplus ⊤ (O : Set M) := ⟨f₀, hfr, hfy⟩
  have h1 : ∀ᶠ n in atTop, a n ∈ C.Jplus ⊤ (O : Set M) ∩ Oy :=
    ha.eventually (inter_mem ((hJp O).mem_nhds hyJ) (hOy.mem_nhds hyOy))
  have h2 : ∀ᶠ n in atTop, f n ∈ V := hf hV
  obtain ⟨n, ⟨⟨o, ho, hoa⟩, hay⟩, hfn⟩ := (h1.and h2).exists
  have hro : C.le ⊤ r o := (Causality.mem_diamond.1 (Causality.openDiamond_subset_diamond ho)).1
  have hanV : a n ∈ V :=
    hconv.2 r hrV (f n) hfn (Causality.mem_diamond.2 ⟨C.le_trans hro hoa, haf n⟩)
  exact Set.disjoint_left.1 hdis (hVU hanV) hay

/-- **(a), dual: an escape propagates to `e₀`**, with `J⁻` of open sets open. Of the escape
data only `b n → y`, `e n → e₀`, `e n ≤ b n` and `y ≤ e₀` are used. -/
theorem exists_nhds_not_causallyConvex_of_escape_past [T2Space M] (hT : C.Tarentin)
    (hJm : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jminus ⊤ V)) {b e : ℕ → M} {y e₀ : M}
    (hb : Tendsto b atTop (𝓝 y)) (he : Tendsto e atTop (𝓝 e₀))
    (heb : ∀ n, C.le ⊤ (e n) (b n)) (hye : C.le ⊤ y e₀) (hne : e₀ ≠ y) :
    ∃ U ∈ 𝓝 e₀, ∀ V ∈ 𝓝 e₀, V ⊆ U → ¬ C.CausallyConvexIn V ⊤ := by
  obtain ⟨U, hU, h⟩ := exists_nhds_not_causallyConvex_of_escape_future (C := C.dual)
    (Causality.dual_tarentin.2 hT) hJm hb he heb hye hne
  exact ⟨U, hU, fun V hV hVU hc => h V hV hVU (Causality.dual_causallyConvexIn.2 hc)⟩

/-- A point at which some neighbourhood contains no causally convex neighbourhood is a point
where `StronglyCausal` fails. -/
theorem stronglyCausal_fails_of_exists_nhds {p : M}
    (h : ∃ U ∈ 𝓝 p, ∀ V ∈ 𝓝 p, V ⊆ U → ¬ C.CausallyConvexIn V ⊤) : ¬ C.StronglyCausal := by
  intro hSC
  obtain ⟨U, hU, hno⟩ := h
  obtain ⟨V, hV, hVU, hc⟩ := hSC p U hU
  exact hno V hV hVU hc

/-- (a), global form: an escape at `y` with `f₀ ≠ y` refutes strong causality. -/
theorem stronglyCausal_fails_of_escape_future [T2Space M] (hT : C.Tarentin)
    (hJp : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jplus ⊤ V)) {a f : ℕ → M} {y f₀ : M}
    (ha : Tendsto a atTop (𝓝 y)) (hf : Tendsto f atTop (𝓝 f₀))
    (haf : ∀ n, C.le ⊤ (a n) (f n)) (hfy : C.le ⊤ f₀ y) (hne : f₀ ≠ y) :
    ¬ C.StronglyCausal :=
  stronglyCausal_fails_of_exists_nhds
    (exists_nhds_not_causallyConvex_of_escape_future hT hJp ha hf haf hfy hne)

/-- (a), dual global form: an escape at `y` with `e₀ ≠ y` refutes strong causality. -/
theorem stronglyCausal_fails_of_escape_past [T2Space M] (hT : C.Tarentin)
    (hJm : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jminus ⊤ V)) {b e : ℕ → M} {y e₀ : M}
    (hb : Tendsto b atTop (𝓝 y)) (he : Tendsto e atTop (𝓝 e₀))
    (heb : ∀ n, C.le ⊤ (e n) (b n)) (hye : C.le ⊤ y e₀) (hne : e₀ ≠ y) :
    ¬ C.StronglyCausal :=
  stronglyCausal_fails_of_exists_nhds
    (exists_nhds_not_causallyConvex_of_escape_past hT hJm hb he heb hye hne)

/-! ### (b) Not on the surface -/

/-- A point strictly in the causal future of a point of an acausal `S` is not in `J⁻(S)`
(causal `C`). -/
theorem notMem_Jminus_of_le_of_ne (hc : C.IsCausal) {S : Set M} (hS : C.IsAcausal S) {s x : M}
    (hs : s ∈ S) (hsx : C.le ⊤ s x) (hne : x ≠ s) : x ∉ C.Jminus ⊤ S := by
  rintro ⟨σ, hσ, hxσ⟩
  obtain rfl := hS s hs σ hσ (C.le_trans hsx hxσ)
  exact hne (hc hxσ hsx)

/-- A point strictly in the causal past of a point of an acausal `S` is not in `J⁺(S)`
(causal `C`). -/
theorem notMem_Jplus_of_le_of_ne (hc : C.IsCausal) {S : Set M} (hS : C.IsAcausal S) {s x : M}
    (hs : s ∈ S) (hxs : C.le ⊤ x s) (hne : x ≠ s) : x ∉ C.Jplus ⊤ S := by
  rintro ⟨σ, hσ, hσx⟩
  obtain rfl := hS σ hσ s hs (C.le_trans hσx hxs)
  exact hne (hc hxs hσx)

/-- **(b) No escape at a point of the surface** (N41 § 4): `C` causal, `S` acausal, `J^±(S)`
closed and covering `M`; escape data at `s ∈ S` with `e₀ ≠ s ≠ f₀` are contradictory. Of the
escape data only `e n → e₀`, `f n → f₀`, `e n ≤ f n`, `s ≤ e₀` and `f₀ ≤ s` are used. -/
theorem false_of_escape_at_mem (hc : C.IsCausal) {S : Set M} (hS : C.IsAcausal S)
    (hJpc : IsClosed (C.Jplus ⊤ S)) (hJmc : IsClosed (C.Jminus ⊤ S))
    (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) {e f : ℕ → M} {s e₀ f₀ : M} (hs : s ∈ S)
    (he : Tendsto e atTop (𝓝 e₀)) (hf : Tendsto f atTop (𝓝 f₀))
    (hef : ∀ n, C.le ⊤ (e n) (f n)) (hse : C.le ⊤ s e₀) (hfs : C.le ⊤ f₀ s)
    (hne : e₀ ≠ s) (hnf : f₀ ≠ s) : False := by
  have h1 : ∀ᶠ n in atTop, e n ∈ (C.Jminus ⊤ S)ᶜ :=
    he (hJmc.isOpen_compl.mem_nhds (notMem_Jminus_of_le_of_ne hc hS hs hse hne))
  have h2 : ∀ᶠ n in atTop, f n ∈ (C.Jplus ⊤ S)ᶜ :=
    hf (hJpc.isOpen_compl.mem_nhds (notMem_Jplus_of_le_of_ne hc hS hs hfs hnf))
  obtain ⟨n, h1n, h2n⟩ := (h1.and h2).exists
  obtain ⟨σ, hσ, hσe⟩ := (hcov (e n)).resolve_right h1n
  obtain ⟨σ', hσ', hfσ'⟩ := (hcov (f n)).resolve_left h2n
  obtain rfl := hS σ hσ σ' hσ' (C.le_trans hσe (C.le_trans (hef n) hfσ'))
  exact h1n ⟨σ, hσ, C.le_trans (hef n) hfσ'⟩

/-! ### (c) The step clause -/

/-- **(c) The step clause** (N41 § 5): `J^±(S)` closed and covering `M`, escape data at
`y ∉ J⁻(S)`; then `f₀ ∈ J⁺(S)`. Neither causality nor acausality is used. -/
theorem mem_Jplus_of_escape_of_notMem_Jminus {S : Set M} (hJpc : IsClosed (C.Jplus ⊤ S))
    (hJmc : IsClosed (C.Jminus ⊤ S)) (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S)
    {a f : ℕ → M} {y f₀ : M} (ha : Tendsto a atTop (𝓝 y)) (hf : Tendsto f atTop (𝓝 f₀))
    (haf : ∀ n, C.le ⊤ (a n) (f n)) (hy : y ∉ C.Jminus ⊤ S) : f₀ ∈ C.Jplus ⊤ S := by
  have h1 : ∀ᶠ n in atTop, a n ∈ (C.Jminus ⊤ S)ᶜ := ha (hJmc.isOpen_compl.mem_nhds hy)
  have h2 : ∀ᶠ n in atTop, f n ∈ C.Jplus ⊤ S := h1.mono fun n hn => by
    obtain ⟨σ, hσ, h⟩ := (hcov (a n)).resolve_right hn
    exact ⟨σ, hσ, C.le_trans h (haf n)⟩
  exact hJpc.mem_of_tendsto hf h2

/-- **(c), dual**: escape data at `y ∉ J⁺(S)` give `e₀ ∈ J⁻(S)`. -/
theorem mem_Jminus_of_escape_of_notMem_Jplus {S : Set M} (hJpc : IsClosed (C.Jplus ⊤ S))
    (hJmc : IsClosed (C.Jminus ⊤ S)) (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S)
    {b e : ℕ → M} {y e₀ : M} (hb : Tendsto b atTop (𝓝 y)) (he : Tendsto e atTop (𝓝 e₀))
    (heb : ∀ n, C.le ⊤ (e n) (b n)) (hy : y ∉ C.Jplus ⊤ S) : e₀ ∈ C.Jminus ⊤ S :=
  mem_Jplus_of_escape_of_notMem_Jminus (C := C.dual) hJmc hJpc (fun x => (hcov x).symm)
    hb he heb hy

/-- **The step of N41 § 5, future side**, from (a) and (c): an escape at `y ∉ J⁻(S)` with
`f₀ ≠ y` gives a point `f₀ ∈ J⁺(S)`, `f₀ ≤ y`, `f₀ ≠ y`, at which strong causality fails.
That `f₀ ∉ S` is (b) applied to an escape at `f₀`, the assembly's business. -/
theorem step_future [T2Space M] (hT : C.Tarentin)
    (hJp : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jplus ⊤ V)) {S : Set M}
    (hJpc : IsClosed (C.Jplus ⊤ S)) (hJmc : IsClosed (C.Jminus ⊤ S))
    (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) {a f : ℕ → M} {y f₀ : M}
    (ha : Tendsto a atTop (𝓝 y)) (hf : Tendsto f atTop (𝓝 f₀))
    (haf : ∀ n, C.le ⊤ (a n) (f n)) (hfy : C.le ⊤ f₀ y) (hne : f₀ ≠ y)
    (hy : y ∉ C.Jminus ⊤ S) :
    f₀ ∈ C.Jplus ⊤ S ∧ C.le ⊤ f₀ y ∧ f₀ ≠ y ∧
      ∃ U ∈ 𝓝 f₀, ∀ V ∈ 𝓝 f₀, V ⊆ U → ¬ C.CausallyConvexIn V ⊤ :=
  ⟨mem_Jplus_of_escape_of_notMem_Jminus hJpc hJmc hcov ha hf haf hy, hfy, hne,
    exists_nhds_not_causallyConvex_of_escape_future hT hJp ha hf haf hfy hne⟩

/-- **The step of N41 § 5, past side**: an escape at `y ∉ J⁺(S)` with `e₀ ≠ y` gives a point
`e₀ ∈ J⁻(S)`, `y ≤ e₀`, `e₀ ≠ y`, at which strong causality fails. -/
theorem step_past [T2Space M] (hT : C.Tarentin)
    (hJm : ∀ V : TopologicalSpace.Opens M, IsOpen (C.Jminus ⊤ V)) {S : Set M}
    (hJpc : IsClosed (C.Jplus ⊤ S)) (hJmc : IsClosed (C.Jminus ⊤ S))
    (hcov : ∀ x, x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S) {b e : ℕ → M} {y e₀ : M}
    (hb : Tendsto b atTop (𝓝 y)) (he : Tendsto e atTop (𝓝 e₀))
    (heb : ∀ n, C.le ⊤ (e n) (b n)) (hye : C.le ⊤ y e₀) (hne : e₀ ≠ y)
    (hy : y ∉ C.Jplus ⊤ S) :
    e₀ ∈ C.Jminus ⊤ S ∧ C.le ⊤ y e₀ ∧ e₀ ≠ y ∧
      ∃ U ∈ 𝓝 e₀, ∀ V ∈ 𝓝 e₀, V ⊆ U → ¬ C.CausallyConvexIn V ⊤ :=
  ⟨mem_Jminus_of_escape_of_notMem_Jplus hJpc hJmc hcov hb he heb hy, hye, hne,
    exists_nhds_not_causallyConvex_of_escape_past hT hJm hb he heb hye hne⟩

/-! ### Instances -/

/-- **Instance of the hypotheses on `S`** (the roadmap's): the timelike line with `S = {0}` is
T2, Tarentin, causal, with `J^±` of open sets open, `{0}` acausal, `J^±({0})` closed and
covering `ℝ`: every hypothesis of (a), (b), (c) but the escape data. -/
theorem timelikeLine_hypotheses :
    timelikeLine.Tarentin ∧ (∀ V : TopologicalSpace.Opens ℝ, IsOpen (timelikeLine.Jplus ⊤ V)) ∧
      (∀ V : TopologicalSpace.Opens ℝ, IsOpen (timelikeLine.Jminus ⊤ V)) ∧
      timelikeLine.IsCausal ∧ timelikeLine.IsAcausal ({0} : Set ℝ) ∧
      IsClosed (timelikeLine.Jplus ⊤ ({0} : Set ℝ)) ∧
      IsClosed (timelikeLine.Jminus ⊤ ({0} : Set ℝ)) ∧
      ∀ x : ℝ, x ∈ timelikeLine.Jplus ⊤ ({0} : Set ℝ) ∪ timelikeLine.Jminus ⊤ ({0} : Set ℝ) := by
  refine ⟨timelikeLine_tarentin, timelikeLine_isOpen_Jplus,
    timelikeLine_isOpen_Jminus, timelikeLine_isCausal, ?_,
    timelikeLine_sigma_separe_of_nonemptyChronalCones.1,
    timelikeLine_sigma_separe_of_nonemptyChronalCones.2.1, fun x => ?_⟩
  · intro x hx z hz _
    rw [mem_singleton_iff] at hx hz
    rw [hx, hz]
  · rcases le_total 0 x with h | h
    · exact Or.inl ⟨0, rfl, by simp [timelikeLine_le, h]⟩
    · exact Or.inr ⟨0, rfl, by simp [timelikeLine_le, h]⟩

/-- **Instance of (c), non-degenerate in `y`**: on the timelike line with `S = {0}`, the
constant escape data at `y = 1` (`a = b = e = f = 1`, `e₀ = f₀ = 1`) have `y ∉ J⁻({0})`, and
(c) yields `f₀ = 1 ∈ J⁺({0})`. -/
theorem timelikeLine_step_instance :
    (1 : ℝ) ∉ timelikeLine.Jminus ⊤ ({0} : Set ℝ) ∧
      (1 : ℝ) ∈ timelikeLine.Jplus ⊤ ({0} : Set ℝ) := by
  obtain ⟨-, -, -, -, -, hJpc, hJmc, hcov⟩ := timelikeLine_hypotheses
  have hy : (1 : ℝ) ∉ timelikeLine.Jminus ⊤ ({0} : Set ℝ) := by
    rintro ⟨σ, hσ, h⟩
    rw [mem_singleton_iff] at hσ
    subst hσ
    rw [timelikeLine_le] at h
    linarith [h.1]
  exact ⟨hy, mem_Jplus_of_escape_of_notMem_Jminus hJpc hJmc hcov
    (a := fun _ => (1 : ℝ)) (f := fun _ => (1 : ℝ)) tendsto_const_nhds tendsto_const_nhds
    (fun _ => timelikeLine.le_refl (mem_univ _)) hy⟩

/-- **Instance of (a), non-degenerate**: lean-causal's two-way line `Causal.twoWayLine`
(`Causal/DiamondConfinement.lean`: `x ≤_U y` when the segment between `x` and `y` lies in `U`, `≪` empty) is T2,
Tarentin, with `J^±` of open sets open, and carries escape data at `y = 0` with
`f₀ = e₀ = 1 ≠ 0` (`a = b = 0`, `e = f = 1`); (a) then shows strong causality fails at `1`,
and the two-way line is not strongly causal. (Up to the pin `51cbb004` the instance was
`Causal.totalLine`, with the same relations in `ℝ`; as it does not glue it is no longer a Causality.) -/
theorem twoWayLine_escape_instance :
    Causal.twoWayLine.Tarentin ∧
      (∀ V : TopologicalSpace.Opens ℝ, IsOpen (Causal.twoWayLine.Jplus ⊤ V)) ∧
      (∀ V : TopologicalSpace.Opens ℝ, IsOpen (Causal.twoWayLine.Jminus ⊤ V)) ∧
      (∃ U ∈ 𝓝 (1 : ℝ), ∀ V ∈ 𝓝 (1 : ℝ), V ⊆ U → ¬ Causal.twoWayLine.CausallyConvexIn V ⊤) ∧
      ¬ Causal.twoWayLine.StronglyCausal := by
  have hle : ∀ x y : ℝ, Causal.twoWayLine.le ⊤ x y := fun _ _ => subset_univ _
  have hdiam : ∀ p q : ℝ, Causal.twoWayLine.diamond ⊤ p q = univ := fun p q =>
    eq_univ_of_forall fun z => Causality.mem_diamond.2 ⟨hle _ _, hle _ _⟩
  have hT : Causal.twoWayLine.Tarentin := fun x U hU =>
    ⟨x, mem_of_mem_nhds hU, x, mem_of_mem_nhds hU, by
      rw [Causality.openDiamond, hdiam, interior_univ]; exact mem_univ _⟩
  have hJ : ∀ V : TopologicalSpace.Opens ℝ, IsOpen (Causal.twoWayLine.Jplus ⊤ V) := by
    intro V
    rcases (V : Set ℝ).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, Precausality.Jplus_empty]; exact isOpen_empty
    · convert isOpen_univ
      exact eq_univ_of_forall fun z => ⟨v, hv, hle _ _⟩
  have hJm : ∀ V : TopologicalSpace.Opens ℝ, IsOpen (Causal.twoWayLine.Jminus ⊤ V) := by
    intro V
    rcases (V : Set ℝ).eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, Precausality.Jminus_empty]; exact isOpen_empty
    · convert isOpen_univ
      exact eq_univ_of_forall fun z => ⟨v, hv, hle _ _⟩
  have hfail := exists_nhds_not_causallyConvex_of_escape_future (C := Causal.twoWayLine) (y := 0)
    hT hJ (a := fun _ => (0 : ℝ)) (f := fun _ => (1 : ℝ)) tendsto_const_nhds tendsto_const_nhds
    (fun _ => hle _ _) (hle _ _) one_ne_zero
  exact ⟨hT, hJ, hJm, hfail, stronglyCausal_fails_of_exists_nhds hfail⟩

end CauchyStrongStep

end GX
