import Causal.GerochEngine

/-!
# The generalised Geroch theorem, repaired by local causal closedness (DEC-148)

`theo:geroch` — `ETT.tex:1256` (statement l.1256–1267; (iii)⇒(i) l.1301–1306). **Not marked**:
the repaired (iii)⇒(i) is proved sorry-free only under two hypotheses the paper does not have
(causal openness, chronal cones); in the form the author ruled (DEC-148) it rests on one `sorry`
(SCOPE). `theo:geroch_sing` — `ETT.tex:1771` — is not certified here: its (iii)⇒(i) under DEC-149
is `CausalScaffold.GerochIIIImpI`, from the engine of `Causal.GerochEngine`. `theo:geroch_mr`
(`ETT.tex:1002`) is cited by the paper and not formalized (no Lorentzian manifolds).

> Let $M$ be a metrizable, locally compact topological spacetime. Assume moreover that $M$ is
> tarentin, causally arc-connected and locally causally convex, and that $J^\pm(p)\neq \{p\}$ for
> every $p\in M$. If $M$ admits a pair $(\mu_+,\mu_-)$ of measures admissible respectively in the
> future and in the past, then the following are equivalent: (i) $M$ is globally hyperbolic;
> (ii) $M$ admits a Cauchy time function; (iii) $M$ admits a Cauchy hypersurface.

> \underline{$(iii)\Rightarrow(i)$} This step is technical and uses the notion of quasi-limit of a
> sequence of causal curves (Definition 7, p.~407 of \cite{oneil}). [...] That proof carries over
> verbatim under the hypotheses of metrizability and local compactness.

The printed step is false (OQ-32: chronological Minkowski space, `CausalScaffold.GerochCauchy`).
DEC-148 rules repair (b): **local causal closedness**, `≤` closed near every point (O'Neill's use;
`lem:densite_modele` in the models). Read here as `LocallyCausallyClosed`: every point has an open
neighbourhood `U` with `≤_U` closed in `U × U`.

The sorry-free part is the strict module `Causal.GerochEngine` (same full names;
T-abs-geroch-engine): `LocallyCausallyClosed` and its lemmas, the engine
`globallyHyperbolic_of_isCauchySurface_of_isOpen`, `gh_of_cauchy`, and `theo:geroch` with local
causal closedness, causal openness (DEC-8) and `I^±(x) ≠ ∅`
(`geroch_of_locallyCausallyClosed_of_causallyOpen`). This file keeps what rests on a `sorry`.

## What is here

* **Repaired `theo:geroch` as ruled**: `geroch_of_locallyCausallyClosed`, the paper's hypotheses
  with local causal closedness; (iii)⇒(i) (`geroch_iii_imp_i_of_locallyCausallyClosed`) is its
  one `sorry`. `geroch_tfae_locallyCausallyClosed`: (i) ⇔ (ii) ∧ L ⇔ (iii) ∧ L.
* Local causal closedness cannot be dropped: chronological Minkowski space has every other
  hypothesis of the engine and of the sorry-free form, and is not GH
  (`CausalScaffold.GerochIIIImpI`: `chronoMinkowski_not_locallyCausallyClosed`).

## Hypothesis checklist (`geroch_of_locallyCausallyClosed`)

| paper hypothesis | here |
|---|---|
| metrizable, locally compact | ✓ carried |
| a topological spacetime: Hausdorff, second countable (`ETT.tex:255`) | ✓ carried (`SecondCountableTopology M`; T2 from metrizability) |
| tarentin, causally arc-connected, `J^±(p) ≠ {p}` | ✓ carried |
| locally causally convex | ⚠ reading: `StronglyCausal` (DEC-7) |
| a pair `(μ₊, μ₋)` | ✓ carried; `BorelSpace M` |
| local causal closedness (DEC-148) | ✓ carried (ruled); ⚠ reading of "closed near every point" (SCOPE) |
| (ii) DEC-15; (iii) DEC-14 | ✓ carried |
| — (`geroch_of_locallyCausallyClosed_of_causallyOpen`, in `Causal.GerochEngine`, only) | ⚠ strengthened: `CausallyOpen`, `NonemptyChronalCones` |

## SCOPE (disclosed)

* **Two `sorry`s.** The repaired one is `geroch_iii_imp_i_of_locallyCausallyClosed` (the other is
  the printed form's, below). The engine gives it as soon
  as `J^∓(W)` is open for open `W` and `J^±(S)` is closed. The first enters only through
  `PastNoncompactAt.of_le` and its time reversal (the past-noncompact points form a future set).
  The second the
  library derives only from chronology at every point (`sigma_separe_of_nonemptyChronalCones`)
  or from `SingularFlatAxioms`. Neither is a hypothesis of `theo:geroch`; whether (iii)⇒(i) holds
  with local causal closedness alone is open.
* **Reading of DEC-148**: `∃` one open `U ∋ p` with `≤_U` closed in `U × U`; a closed `≤_M`
  gives it with `U = M`. With strong causality and causal arc-connectedness it implies DEC-148's
  literal « `≤_M` closed near every point », which is all the engine uses; the converse is not
  shown (it seems to need open causally convex neighbourhoods), so this reading is not established
  as the weakest. Stating the engine with the literal form would change no proof.
* **The printed forms** `geroch_iii_imp_i`, `geroch_tfae_strict`, `geroch` are false
  (`Causal.not_gerochIIIImpIAsPrinted`, `Causal.not_geroch_tfae`); their `sorry` cannot be
  discharged. They are kept, statements unchanged, because `CausalScaffold.SingularGeroch` and the
  curation cite them.
* The witness `timelikeLine_geroch_tfae` rests on the printed form's `sorry`; the sorry-free
  witnesses are in `Causal.GerochEngine`.

Provenance: mathlib `fabf563a` (tag `v4.31.0`), pinned via `lakefile.toml`.
-/

namespace Causal

open Set TopologicalSpace Topology Filter MeasureTheory Metric

universe u

namespace Causality

/-! ### `theo:geroch`, repaired (DEC-148) -/

section Repaired

variable {M : Type u} [TopologicalSpace M] [MetrizableSpace M] [LocallyCompactSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M] {C : Causality M}
  {μp μm : Measure M}

/-- **`theo:geroch` (iii)⇒(i), repaired as ruled (DEC-148)**: the paper's hypotheses (with the
second countability of `def:category_topological_spacetimes`) and local causal closedness. Rests
on one `sorry`: `globallyHyperbolic_of_isCauchySurface_of_isOpen` proves it once `J^∓` of open sets
are open and `J^±(S)` closed, which these hypotheses are not known to give. -/
theorem geroch_iii_imp_i_of_locallyCausallyClosed (hT : C.Tarentin)
    (hC : C.CausallyArcConnected) (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) (hL : C.LocallyCausallyClosed)
    (h : ∃ S : Set M, C.IsCauchySurface S) : C.GloballyHyperbolic := by
  sorry -- SORRY(theo:geroch): open; globallyHyperbolic_of_isCauchySurface_of_isOpen (sorry-free, Causal.GerochEngine) proves it once J^∓ of every open set is open and J^±(S) is closed for the Cauchy surface S, and geroch_iii_imp_i_of_causallyOpen once M is causally open with nonempty chronal cones; neither J^∓(W) open nor J^±(S) closed is a hypothesis of theo:geroch or is derived from them here (the library closes J^±(S) only from chronology at every point, IsCauchySurface.sigma_separe_of_nonemptyChronalCones, or from SingularFlatAxioms); the openness enters the engine only through PastNoncompactAt.of_le and its time reversal

/-- **`theo:geroch`, repaired as ruled (DEC-148)**: under the paper's hypotheses and local causal
closedness, (i) ⇔ (ii) ⇔ (iii). (i)⇒(ii)⇒(iii) are proved (`Causal.Geroch`); (iii)⇒(i) is
`geroch_iii_imp_i_of_locallyCausallyClosed`, one `sorry`. -/
theorem geroch_of_locallyCausallyClosed (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) (hL : C.LocallyCausallyClosed) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set M, C.IsCauchySurface S] := by
  tfae_have 1 → 2 := geroch_i_imp_ii hμp hμm hT hC hJm hJp
  tfae_have 2 → 3 := geroch_ii_imp_iii hC hSC hJm hJp
  tfae_have 3 → 1 := geroch_iii_imp_i_of_locallyCausallyClosed hT hC hSC hJm hJp hμp hμm hL
  tfae_finish

/-- **`theo:geroch`, repaired, with local causal closedness in the conditions**: (i) ⇔ (ii) ∧ L ⇔
(iii) ∧ L, no closedness assumed; (i) gives L (`GloballyHyperbolic.locallyCausallyClosed`). -/
theorem geroch_tfae_locallyCausallyClosed (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) :
    List.TFAE [C.GloballyHyperbolic,
      (∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y) ∧
        C.LocallyCausallyClosed,
      (∃ S : Set M, C.IsCauchySurface S) ∧ C.LocallyCausallyClosed] := by
  tfae_have 1 → 2 := fun hG =>
    ⟨geroch_i_imp_ii hμp hμm hT hC hJm hJp hG, hG.locallyCausallyClosed hT⟩
  tfae_have 2 → 3 := fun ⟨h, hL⟩ => ⟨geroch_ii_imp_iii hC hSC hJm hJp h, hL⟩
  tfae_have 3 → 1 := fun ⟨h, hL⟩ =>
    geroch_iii_imp_i_of_locallyCausallyClosed hT hC hSC hJm hJp hμp hμm hL h
  tfae_finish

end Repaired

/-! ### The printed forms (refuted; kept for `CausalScaffold.SingularGeroch`) -/

section Printed

variable {M : Type u} [TopologicalSpace M] [MetrizableSpace M] [LocallyCompactSpace M]
  [MeasurableSpace M] [BorelSpace M] {C : Causality M} {μp μm : Measure M}

/-- `theo:geroch`, (iii)⇒(i), **as printed — FALSE** (`Causal.not_gerochIIIImpIAsPrinted`,
`CausalScaffold.GerochCauchy`). Kept, statement unchanged, because `CausalScaffold.SingularGeroch`
and the curation cite `geroch`; its `sorry` cannot be discharged. Repaired form:
`geroch_iii_imp_i_of_locallyCausallyClosed` (DEC-148). -/
theorem geroch_iii_imp_i (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) (h : ∃ S : Set M, C.IsCauchySurface S) :
    C.GloballyHyperbolic := by
  sorry -- SORRY(theo:geroch): FALSE as printed (Causal.not_gerochIIIImpIAsPrinted, CausalScaffold.GerochCauchy: chronological Minkowski space); kept only because CausalScaffold.SingularGeroch cites `geroch`; the repaired form is geroch_iii_imp_i_of_locallyCausallyClosed (DEC-148)

/-- `theo:geroch` as printed, under the name it had before DEC-15 — **FALSE**
(`Causal.not_geroch_tfae`); kept for the citations. -/
theorem geroch_tfae_strict (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set M, C.IsCauchySurface S] := by
  tfae_have 1 → 2 := geroch_i_imp_ii hμp hμm hT hC hJm hJp
  tfae_have 2 → 3 := geroch_ii_imp_iii hC hSC hJm hJp
  tfae_have 3 → 1 := geroch_iii_imp_i hT hC hSC hJm hJp hμp hμm
  tfae_finish

/-- `theo:geroch` as printed (DEC-15) — **FALSE** (`Causal.not_geroch_tfae`); kept because
`CausalScaffold.SingularGeroch` and the curation cite it. Repaired: `geroch_of_locallyCausallyClosed`
(as ruled, one `sorry`), `geroch_of_locallyCausallyClosed_of_causallyOpen` (sorry-free). -/
theorem geroch (hT : C.Tarentin) (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})
    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hμp : C.AdmissibleFuture μp)
    (hμm : C.AdmissiblePast μm) :
    List.TFAE [C.GloballyHyperbolic,
      ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set M, C.IsCauchySurface S] :=
  geroch_tfae_strict hT hC hSC hJm hJp hμp hμm

end Printed

end Causality

/-! ### Witness on the timelike line -/

/-- The printed form's witness, kept (it rests on the printed form's `sorry`). -/
theorem timelikeLine_geroch_tfae :
    List.TFAE [timelikeLine.GloballyHyperbolic,
      ∃ T : ℝ → ℝ, timelikeLine.IsCauchyTimeFunction T ∧
        ∀ x y, timelikeLine.le ⊤ x y → x ≠ y → T x < T y,
      ∃ S : Set ℝ, timelikeLine.IsCauchySurface S] :=
  Causality.geroch timelikeLine_tarentin timelikeLine_causallyArcConnected
    timelikeLine_stronglyCausal timelikeLine_Jminus_ne timelikeLine_Jplus_ne
    timelikeLine_admissible_past_and_future.2 timelikeLine_admissible_past_and_future.1

end Causal
