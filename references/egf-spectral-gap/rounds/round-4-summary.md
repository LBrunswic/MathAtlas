# Round 4 summary — state-dependent weights αᵢ(x) (DEC-305 (1), T-egf-alpha-litreview)

**Round 4 in numbers.**
- Searches:
  - 46 logged index searches (39 OpenAlex, 7 arXiv), 177 hits, 161 new. OpenAlex was not rate-limited
    this round.
  - 9 web searches. Their hits entered through `kb.py add --found-by web:…`: czudek2023mixing,
    berkes2023random, czudek2023unique, boulanger2022dirichlet, qin2026spectral,
    cipollina2025formalized, anon2026markovsemigroups, montenegro2006eigenvalues, naeem2025non and
    abrams2025iterated.
  - One chain step (saturation, below) added 39 candidates for round 5.
- Records: 171 round-4 records plus the 39 chain candidates.
  - 87 screened out.
  - 16 read: 15 round-4 inclusions plus choi2017metropolis, a round-1 candidate.
  - The rest are candidates, tagged with their plan row and `deferred:r5`, `background` or
    `no-open-copy`.
- Quotes: 518/518 round-4 quotes verified; **1726/1726** over the KB (1208 before the round).
- Tiers of the 16 read: T1 ×4, T2 ×10, T3 ×2.
  - T1: barnsley1988invariant, biskup2011recent, conze2000marches, diaconis1999iterated.
  - T2: abrams2025iterated, bahsoun2005position, berkes2023random, boulanger2022dirichlet,
    czudek2025simple, dolgopyat2019invariant, dyer2006markov, gelfert2017random,
    rudolf2018perturbation, szarek2003invariant.
  - T3: choi2017metropolis, degenne2025markov.
  - KB-wide, 55 papers read: T1 ×15, T2 ×32, T3 ×8.
- Process: five parallel readers. Every `kb.py` command that writes ran under one `flock`, so round
  3's stale-`refs.jsonl` incident did not recur. `KB status` reports `consistent`.
- Audit by the master:
  - I checked czudek2025simple Thm 1(2) against `text/` (verbatim).
  - I recomputed Choi's Example 5.1 by numpy: eigenvalues 1, (−1 ± i)/2; (P + P*)/2 on ℓ²(π) has
    spectrum {1, −0.25, −0.75}; so the spectral right gap is 1.5 and the additive gap 1.25. This
    confirms the reader's finding that Choi's identity γ(P) = γ((P + P*)/2) is false for non-normal P.
  - I read the relevance sections of all 16 notes.
- Mirrored links: one round-4 bullet added to the *Contradictions* of conze2013ergodicity (→
  conze2000marches) and of chatterjee2025spectral (→ choi2017metropolis). Nothing else in a round-1–3
  note was changed.
- `KB.json` still lists Q1–Q4. `init --force` would rewrite its creation date, so Q5–Q8 live in
  `round-4-plan.md` and in SYNTHESIS.md.

## Not read

| key | why |
|---|---|
| diaconis1993comparison, fill1991eigenvalue | projecteuclid refused automated fetches; reached through dyer2006markov `[V]`, which restates both |
| sinai1999simple | Springer, no open copy; reached through czudek2025simple and dolgopyat2019invariant `[S]` |
| stenflo2011survey, stenflo2002uniqueness | the author copies at uu.se fail TLS verification |
| gora2003absolutely | ScienceDirect 403; replaced by bahsoun2005position |
| hennion1993sur | AMS 403; row 10 answered through bahsoun2005position and barnsley1988invariant |
| Kaloshin–Sinai (2000), Zeitouni's notes, Kozlov 1985 | not found by any index, or no open copy; Kozlov reached through dolgopyat2019invariant §1.1 `[V]` |

## What round 4 found

1. **P_α is the environment chain of a random walk in a dynamically defined environment.** This
   literature answers Q5 for Γ = ℤ: an invariant probability always exists, may be singular, and is
   absolutely continuous iff a drift condition or a cohomological equation holds.
   - Confirmed by conze2000marches `[V]` §1 and dolgopyat2019invariant `[V]` §1.1. Two maps T, T⁻¹
     with weights p, q is exactly the environment chain.
   - Existence: Markov–Kakutani `[V conze2000marches]`.
   - An invariant probability equivalent to λ exists iff a drift summability condition holds, or, in
     the centred case, a multiplicative cohomological equation has an integrable solution
     `[V conze2000marches Thm 3.1(2); dolgopyat2019invariant Thm 5.4, 5.5, Cor. 6.5]`.
   - **It can be singular although p is bounded below:**
     - p ∈ {1/3, 2/3} on two half-circles, for every irrational rotation `[V conze2000marches §5.3]`;
     - analytic p = ½ + t sin 2πx and Liouville angles `[V §5.2]`;
     - analytic symmetric weights on 𝕋^d, d ≥ 2, give at least two ergodic stationary measures
       `[V czudek2025simple Thm 1(2)]`.
   - The conze2000marches paper (2000, the same authors) had already answered Open Question 3 of
     conze2013ergodicity for Γ = ℤ.
2. **When an absolutely continuous invariant measure exists, it is unique, equivalent to λ and
   ergodic** (Kozlov) `[V dolgopyat2019invariant §1.1; conze2000marches Prop. 2.3]`.
   - Under a drift with T uniquely ergodic, the density is **continuous**, hence bounded above and
     below `[V dolgopyat2019invariant §6.2.3; conze2000marches Thm 3.6(1)]`.
3. **The reversible subclass is the random conductance model, and there λ̂ is explicit**
   `[V biskup2011recent Lemma 2.1]`.
   - EGF translation `[D biskup2011recent note]`: a symmetric family with conductances
     cᵢ = c_ī∘Φᵢ gives αᵢ = cᵢ/Σc and λ̂ ∝ (Σc)·λ.
   - The subclass is exactly the αᵢ satisfying a cycle (coboundary) condition. A generic softmax
     head fails it.
4. **No contraction-on-average theory applies to EGF.**
   - The place-dependent IFS uniqueness theorems need average contraction `[V barnsley1988invariant;
     diaconis1999iterated; szarek2003invariant]`.
   - A reader's lemma shows that no λ-preserving family contracts on average, with any weights
     `[D szarek2003invariant note]`.
   - The position-dependent random-map a.c.i.m. theorems need expansion on average, and isometries
     are the borderline `[V/P bahsoun2005position]`.
   - Wasserstein perturbation needs τ < 1, but τ(P_αⁿ) ≥ 1 for isometries `[D rudolf2018perturbation
     note]`.
   - Doeblin, Harris and TV arguments fail for atomic kernels `[D]`.
   - The softmax head meets every *weight* condition these theories ask for (Dini, Hölder, BV,
     bounded below). It is the *maps* that fail.
5. **The comparison machinery is confirmed; its constants are derived here.**
   - Dirichlet-form comparison holds for chains with different stationary laws and without
     reversibility `[V dyer2006markov Thm 1, remark after Thm 8]`. The variance factor is not
     written there, so F5's c·m/M is `[D]`.
   - Mihail's identity is F4's second identity `[V dyer2006markov]`. The additive half is in choi2017metropolis `[V]`.
   - A one-sided gap buys continuous-time decay only. The directed 3-cycle has one and never
     converges `[V dyer2006markov Thm 22]`.
6. **No published L² gap theorem for state-dependent weights was found.**
   - Even for the reversible conductance model, the spectral side is posed as Problem 2.18
     `[V biskup2011recent]`.
   - boulanger2022dirichlet's position-dependent gap ⇔ non-amenability theorem is for a symmetric,
     absolutely continuous kernel on a cover, so it does not transfer `[V/P]`.
   - Two `[D]` results fill part of the gap (SYNTHESIS §Q6): an L²(λ) perturbation theorem for
     near-constant α when P_w has a norm gap, and a two-sided comparison in the conductance class.
     The first was derived independently by the rudolf2018perturbation reader and by the master.

## Tier changes

None for rounds 1–3. Round 4 opened a new question. It confirms, and does not contradict, the
round-1–3 notes it touches:
- conze2013ergodicity: Q3 is partly answered by the same authors' earlier paper;
- chatterjee2025spectral: Choi's error is the γ vs γ_A distinction that Chatterjee keeps apart;
- dyer2006markov agrees with chatterjee2025spectral on the τ² separation and on the rotation that
  never mixes.

## Plan rows

| # | outcome |
|---|---|
| 1 | **answered for Γ = ℤ** (conze2000marches, dolgopyat2019invariant, czudek2025simple): existence always; a.c. iff drift or a cohomological equation; singular examples with weights bounded below; continuous density under drift + unique ergodicity. Nothing for non-abelian Γ. |
| 2 | **answered** (biskup2011recent): explicit reversible λ̂; its EGF translation and the a/A comparison are `[D]`. |
| 3 | **answered**: conze2000marches is the people's own follow-up and the round's key paper. |
| 4 | **answered (negative for EGF)**: every uniqueness theorem needs contraction on average, impossible for λ-preserving maps (reader's lemma). |
| 5 | **answered (negative for EGF)**: a.c.i.m. theorems need expansion on average; isometries are the borderline. bahsoun2005position Example 5.1 shows weights alone move λ̂ away from λ. |
| 6 | **partly answered**: Szarek gives existence (Feller), and uniqueness for Fortet–Mourier-nonexpansive operators under concentration conditions. Isometries with **constant** weights are nonexpansive (Lemma 6.2.1). With place-dependent weights, nonexpansiveness is obtained only through average contraction (Lemma 6.2.2), which λ-preserving maps never satisfy. |
| 7 | **answered**: on the circle, BV of log h gives uniqueness (conze2000marches Thm 5.6); continuity alone does not (Brémont, via conze2000marches §4). On 𝕋^d, d ≥ 2, analyticity does not give uniqueness (czudek2025simple). Constant-weight minimal circle IFS: gelfert2017random. g-measures screened in as background only. |
| 8 | **answered**: framework `[V dyer2006markov]`, constants `[D]`; Choi's misstatement recorded (T3). |
| 9 | **answered (negative for the literature, positive by derivation)**: Wasserstein/TV perturbation theory does not apply; the L² transcription is `[D]`. |
| 10 | **partly answered**: quasi-compactness on BV/Lipschitz needs a Lasota–Yorke factor < 1, which is 1 for isometries (bahsoun2005position, barnsley1988invariant). Hennion unread. |
| 11 | **answered `[D]`**: atomic kernels are never λ-irreducible and never converge in TV; no source states it for EGF in those words. |
| 12 | **nothing found** beyond boulanger2022dirichlet, which does not transfer. |
| 13 | **answered**: Mathlib's kernel API (degenne2025markov `[V]`; `Kernel.Invariant`, `Kernel.IsReversible`, `Kernel.IsIrreducible` checked in the Mathlib source at the pin). No prover has place-dependent Markov operators. Formal Markov-chain developments with constant kernels (Isabelle/HOL, Lean MALA, Lean Perron–Frobenius, a Reservoir package) were screened in and not read. |
| 14 | **done**: the saturation check below. |

## Saturation

```
kb.py chain . --round 4 --max-tier 2 --min-relevance 2 --status read --to-round 5 --min-votes 2 --limit 40
```

- Ten seeds; 1068 linked works.
- Of the 66 works linked by at least 2 seeds, 9 were already in the KB (14%).
- Of the top 40, 4 were (10%): kozlov1985method, stenflo2002uniqueness, kapica2020random,
  islam2015approximation.
- By the round-2 measure, then, round 4 is **not saturated in breadth**.
- By content it is nearer saturation. 33 of the 39 new candidates are the contraction and
  synchronisation branch of IFS theory or general background. The no-contraction lemma rules out
  their main theorems for EGF, and they are tagged so.
- Six are relevant and tagged for a further round: czudek2024central (mixing rates on the circle),
  dolgopyat2021erratic (Liouville environments), szarek2016stability, hille2016existence
  (equicontinuous Markov operators), sine1974convergence (weakly almost periodic operators) and
  myjak2002hausdorff (non-contractive IFS).
- None is likely to supply what is missing, an L² gap theory for non-abelian Γ with state-dependent
  weights. Every source read treats Γ = ℤ (or ℤ^d translations, which have no gap), contracting
  maps, or expanding maps.
- Consequence: the review is saturated for its current sources. A further α round should start from
  the six tagged candidates and from Kaloshin–Sinai's primary texts. Their absence is the main hole
  in Q5 for 𝕋^d.
