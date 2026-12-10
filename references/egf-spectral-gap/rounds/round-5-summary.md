# Round 5 summary — quantitative convergence from explicit gaps (DEC-305 (2), T-egf-quant-litreview)

**Round 5 in numbers.**
- Searches:
  - 31 logged index searches: 29 OpenAlex and 2 arXiv. Both arXiv calls failed (HTTP 400 on a malformed field query, then HTTP 429), so OpenAlex and the web carried the round. They returned 65 hits, 53 of them new.
  - 6 web searches. Their hits entered through `kb.py add --found-by web:…`:
    - beveridge2010exit, rost1971markoff and rost1971stopping;
    - lei2026stable, hu2026understanding, yu2025secrets and morozov2026learning;
    - zhang2026ai4slt.
  - 3 more `kb.py add` calls:
    - brunswic2026universality (arXiv 2610.05490, named in the target);
    - the second edition of Levin–Peres, which resolved to the existing record levin2008markov;
    - a DOI for Rost's Inventiones paper.
  - For round 6:
    - one chain step (the saturation check below) added 40 candidates;
    - 3 named-work searches added the two leads lovasz1995efficient and aldous1997mixing, plus 7 hits screened out.
- Records: 62 new round-5 records were screened.
  - 37 screened out (off-topic, superseded, duplicates, artifact records).
  - 13 read.
  - 12 kept as candidates tagged `deferred:r6`.
  - Two candidates from earlier rounds were also read: paulin2012concentration (round 1) and montenegro2006mathematical (round 4). That makes **15 read**.
  - The 39 round-4 chain candidates, logged as round 5, keep their round-4 tags.
- Quotes: **585/585** round-5 quotes verified; **2311/2311** over the KB (1726 before the round).
- Tiers of the 15 read: T1 ×3, T2 ×8, T3 ×4.
  - T1: levin2008markov, montenegro2006mathematical, rudolf2012explicit.
  - T2: beveridge2010exit, brunswic2024theory, fan2018hoeffding, lovasz1995exact, morozov2025revisiting, paulin2012concentration, rost1971markoff, zhang2026ai4slt.
  - T3: brunswic2026universality, choi2018hitting, korolev2026stop, lei2026stable.
  - KB-wide, 70 papers read: T1 ×18, T2 ×40, T3 ×12.
- Process:
  - Five parallel readers (3–4 papers each) and one read-only mathlib-scout.
  - Every `kb.py` command that writes ran under `flock /tmp/egf-kb-r5.lock`. `KB status` reports `consistent`.
- Audit by the master:
  - I checked Montenegro–Tetali (2.11) against `text/` (Mihail's Lemma 2.13, "as formulated by Fill", then "by induction Var(kn) ≤ Var(k0)(1 − λPP*)n"). I also checked Rudolf's "reversibility is not needed in Theorem 3.41" and Fan–Jiang–Sun's α(λ) = (1 + λ)/(1 − λ). All verbatim.
  - I re-checked four inventory names in the Mathlib source:
    - `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun`, SubGaussian.lean:780;
    - `hasSubgaussianMGF_of_mem_Icc`, :860;
    - `meas_ge_le_variance_div_sq`, Variance.lean:399;
    - lean-egf's `lintegral_stopTime`, Sampling.lean:1379.
  - I read brunswic2026universality's and rost1971markoff's notes in full against the rubric. I checked the brunswic2026universality reader's L^∞ argument in outline:
    - a clipped ramp shows that I − L has no bounded inverse on L^∞₀;
    - the closed-graph step follows from it.
  - I lowered **korolev2026stop to T3** (reader: T2). Its NeurIPS 2026 venue rests only on the camera-ready footer of arXiv v3 (an "accepted" claim, which the rubric does not count). Its main theorem also assumes uniform geometric ergodicity, which its own ULA test case does not satisfy. The rationale is recorded.
- Mirrored links: one round-5 bullet was added to the *Contradictions* section of six older notes:
  - roberts1997geometric, chatterjee2025spectral and dyer2006markov;
  - kontoyiannis2011geometric, rudolf2018perturbation and karayel2025derandomization.
  
  Their quotes still verify.
- `rounds/mathlib-inventory.md` has a round-5 section: concentration, stopping times, Markov chains and Neumann series at the pin `fabf563a`, and the hub's own assets.
- `KB.json` still lists Q1–Q4, as in round 4, because `init --force` would rewrite its creation date. Q9–Q11 live in `round-5-plan.md` and SYNTHESIS.md.

## Not read, or not done

| item | why |
|---|---|
| brunswic2026universality | **Withdrawn**: arXiv v2 (8 Oct 2026) withdraws it, "pending corporate approval". v1 (4 Oct 2026) was fetched from the export mirror, archived and read. Tier capped at T3, withdrawal recorded as administrative, not a retraction |
| Lovász–Winkler, "Efficient stopping rules for Markov chains" (STOC '95, `lovasz1995efficient`) | No open copy (ACM DL). Its theory is reached `[V]` through beveridge2010exit (1.4)–(1.7), (1.16) and levin2008markov Thm 24.14 |
| lovasz1995exact | Read, but it is the *exact-mixing-for-an-unknown-chain* paper (EJC), not the stopping-rule theory; relevance 1 |
| Fill 1991 (`fill1991eigenvalue`) | Project Euclid refuses automated fetches (round 4). Its bound is reached `[V]` through montenegro2006mathematical (2.11) and paulin2012concentration's proof of (3.10) |
| Pitman 1977, "Occupation measures for Markov chains" | Not found by OpenAlex (two queries). Credited by beveridge2010exit for the conservation equation |
| rost1971stopping (Inventiones), Baxter–Chacon 1974, Rost 1976 | Not read; the AIF paper rost1971markoff carries the filling scheme for chains |
| glynn1996liapounov, lezaud1998chernoff, glynn2002hoeffding, miasojedow2014hoeffdings, wong1995probability, peres2013mixing, oliveira2012mixing, hu2026understanding, yu2025secrets, sonoda2025lean | Kept as candidates tagged `deferred:r6`. Several are reached through read notes: Lezaud and Glynn–Ormoneit through fan2018hoeffding; Peres–Sousi through levin2008markov |
| `kb.py chain` with levin2008markov as a seed | The helper crashed on a null Semantic Scholar response (`_s2_links`, `TypeError: 'NoneType' object is not iterable`) when it fell back from OpenAlex for that seed. The chain was rerun without it. The skill script was not edited (outside this KB) |
| Statistical rates for the cross-entropy term (row 11) | wong1995probability found and deferred. No source read; the row stays open |

## What round 5 found

1. **Flow matching is the conservation equation of a stopping rule's exit frequencies.**
   - The sources:
     - F_init + F_out π = F_term + F_out is Pitman's equation σ + xP = τ + x, where x is the occupation (exit-frequency) measure `[V beveridge2010exit (1.4); levin2008markov Lemma 10.5]`;
     - korolev2026stop proves it for a continuous non-acyclic GFlowNet `[V korolev2026stop Prop. 3.3]`.
   - E τ is the mass of x:
     - an identity on finite graphs `[V morozov2025revisiting Prop. 3.12]` and for occupation-measure flows `[V korolev2026stop Prop. 3.5]`;
     - an inequality on general spaces `[V brunswic2024theory; brunswic2026universality Thm 1]`, which is lean-egf's `sampling_theorem`;
     - an identity for EGF once π is λ-ergodic `[D brunswic2026universality note]`.
   - Confidence high.
2. **The minimal mean length of an exact rule is a sup-norm quantity of the Green operator.**
   - Finite chains `[V]`:
     - two rules' exit frequencies differ by a multiple of π, and the optimal rule is the one with a halting state `[V beveridge2010exit (1.5), (1.6); levin2008markov Thm 24.14]`;
     - H(σ, τ) = max_j(H(σ, j) − H(τ, j)) `[V beveridge2010exit (1.16); choi2018hitting Thm 1.1]`.
   - A fixed kernel can be de-biased by stopping alone, and the minimal mean cost is a sup-type density ratio n*_Q `[V korolev2026stop Thm 3.6, Cor. 3.7]` (T3).
   - The reader's form `[D]`: H(σ, τ) = max_k((τ − σ)Z)_k/π_k.
   - EGF transcription `[D]`:
     - an exact outflow exists iff ess inf Gφ > −∞, where Gφ is the Green operator on L²₀ applied to φ = f_init − f_term;
     - the minimal mass is then ‖(Gφ)⁻‖_∞.
3. **An L² gap does not supply that L^∞ bound, and for EGF nothing does.**
   - ‖Pⁿ − Π‖_{L^∞→L^∞} = 2·ess sup TV from points `[V rudolf2012explicit Prop. 3.23]`, which is 2 for every n for an atomic kernel on a non-atomic space `[D]`.
   - Exact matching by an L^∞ shift needs summable L^∞ mixing `[V brunswic2026universality Thm 21]`, which no finite λ-preserving family has `[D]`.
   - A clipped ramp shows I − L has no bounded inverse on L^∞₀ `[D, from brunswic2026universality Thm 72's template]`. With the closed-graph theorem, **some bounded f_init with the uniform target admits no exact finite outflow on 𝕋², despite the gap** `[D, non-constructive]`.
   - Rost's filling scheme gives an exact stopping time for any two laws of an ergodic family, but its mean can be infinite `[V rost1971markoff Satz 2, 2a; D for the reduction]`.
   - So **the ε-truncated `tvMass_construction` is necessary**. This confirms correction C-18 (v2 states ε-universality, l.264, l.280).
4. **V1 is sourced, without reversibility.**
   - The bound: ‖μPⁿ − π‖_TV ≤ ½‖P|L²₀‖ⁿ√χ²(μ‖π).
   - Sources:
     - montenegro2006mathematical (2.11), via Mihail and Fill, with 1 − λ_{PP*} = ‖P|L²₀‖² (Remarks 2.17, 2.19) `[V]`;
     - paulin2012concentration, proof of (3.10), citing Fill 1991 Thm 2.7 `[V]`;
     - rudolf2012explicit Prop. 3.12 `[V]`;
     - roberts1997geometric Thm 2 `[V]` (round 1).
   - The proofs use only that P* is the L² adjoint, so they carry over to EGF's atomic kernels with an L² initial density `[D]`.
   - For p < ∞, Riesz–Thorin gives L^p rates from the L² gap `[V rudolf2012explicit Prop. 3.17]`.
   - Confidence high.
5. **V2 and V5.**
   - E τ ≤ M(T+1) + 1 is the cost of the ε-approximate construction. It is tight for that construction `[D]`, and its log formula is a composition of V1 with Theorem 2.1 that no source writes `[D]`.
   - Lower bounds:
     - with P = Π (a perfect gap) the minimal exact E τ is ess sup(f_term − f_init)⁺, the rejection-sampling constant, so the factor M is unavoidable `[D]`;
     - an exact stationary time costs at least the Cesàro mixing profile, t‖ν_xᵗ − π‖_TV ≤ E_xτ (no reversibility) `[V levin2008markov Thm 6.19 proof]`, but from points;
     - reversible chains have t_stop ≤ 8t_mix, with no log(1/ε) `[V levin2008markov Lemma 24.7]`;
     - non-reversible chains can have t_stop ≫ t_mix (the greasy ladder) `[V Ex. 24.20]`.
   - Whether O(log(1/ε)/(1 − c)) is the right order for ε-approximate rules from L² densities is **not settled**.
   - A reader's remark `[D]`: stopping after an independent Poisson(t) number of steps is a randomised rule with E τ = t. Continuous-time decay under a **one-sided** gap `[V montenegro2006mathematical Cor. 2.6]` would then give the ε-approximate bound from the one-sided gap alone. lean-egf's lazy chain already gives a discrete version.
6. **Concentration under an L² gap, general state space, non-reversible, from a bounded density: three sources agree.** Confidence high.
   - Hoeffding with the optimal variance proxy α(λ) = (1 + λ)/(1 − λ) under the absolute gap `[V fan2018hoeffding Thm 2.1, 2.3, 6.2]`.
     - Its Thm 2.2 needs only the right gap λ_r, which is lean-egf's `HasBGSpectralGap` constant `[D]`.
     - The reader found that v4 cites the wrong lemma for the power step. The step still holds, by positivity `[D audit]`.
   - Paulin's pseudo-spectral gap `[V paulin2012concentration]`, with v5 correcting the published proofs. Under a power contraction, γ_ps ≥ (1 − c²)/N₀ `[D]`.
   - The MSE of path averages with burn-in `[V rudolf2012explicit Thm 3.41]`, where "reversibility is not needed".
   - 𝕋² `[D]`: α ≈ 228.57; 1/γ_ps ≤ 57.64; MSE ≤ 229.6/n + O(n⁻²) after a burn-in of 476–631 steps for M = 2–16.
   - But Algorithm 1 averages over **2B i.i.d. paths**. Its estimate needs only i.i.d. Hoeffding, which is in Mathlib by composition. Markov concentration enters only through the variance of a path functional, or for one long chain. No source covers the **killed** chain Σ_{t<τ} g(X_t) with weights p_t.
7. **GFlowNet theory has no sample complexity.**
   - brunswic2026universality's Section 5 rates g''(1)w_min/B̂² are for ratio losses with a frozen backward policy, on finite graphs `[V]`, and do not transfer to EGF's KL-weakFM training `[D]`.
   - Its KL-weakFM certificate is square-root in the loss excess `[P]`. A statistical error δ in the estimated loss therefore costs √δ in TV `[D]`.
   - lei2026stable's finite-sample certificate is an order-statistics bound from exact target samples, rate 1/m, and does not apply to empirical-mean losses `[V/D]`.
   - morozov2025revisiting: minimising expected length ⇔ minimising total flow (finite graphs) `[V]`.
8. **Formal assets.**
   - In Mathlib at the pin:
     - present: i.i.d. Hoeffding (composition of :860 and :780), Azuma–Hoeffding, Chebyshev, Markov, `Kernel.traj`, bounded optional stopping, Neumann series;
     - absent: Bernstein, McDiarmid, any Markov-chain concentration, Riesz–Thorin, Wald, unbounded optional stopping, a TV distance (the hub has one).
   - Elsewhere:
     - AI4SLT (Lean 4, about 30k lines) has Efron–Stein, Gaussian concentration and Dudley for independent data only, with its own sub-Gaussian notion `[V zhang2026ai4slt]`;
     - the only formal Markov-chain concentration found is Isabelle's expander-walk Chernoff bound (karayel2025derandomization, round 3).

## Tier changes

| key | change | reason |
|---|---|---|
| korolev2026stop | T2 (reader) → T3 (master audit) | venue only "accepted" per footer; main hypothesis fails for its own test case |
| rounds 1–4 | none | round 5 confirms and does not contradict; mirrored bullets in six notes |

## Plan rows

| # | outcome |
|---|---|
| 1 | **answered** (beveridge2010exit, levin2008markov Ch. 10 and 24, choi2018hitting, korolev2026stop): conservation equation, mean length = Σ exit frequencies, halting-state optimality, access-time formula. The STOC '95 primary is unread (no open copy). |
| 2 | **partly answered** (rost1971markoff): reachability by a stopping time for any positive L¹ contraction, with no irreducibility. Nothing on the mean; Rost 1976 and Baxter–Chacon unread. |
| 3 | **partly answered**: L² Green bounds via Paulin (proof of (3.19)) and brunswic2026universality Thms 19, 33; lean-egf already has ‖(I − T)⁻¹|L²₀‖ ≤ 1/(1 − c) from a one-sided gap. No L^∞ Poisson bound applies to EGF; the Lyapunov route (glynn1996liapounov) needs ψ-irreducibility and is deferred. |
| 4 | **answered**: (a) L^p rates for p < ∞ by Riesz–Thorin `[V rudolf2012explicit Prop. 3.17]`; (b) no L^∞ rate for atomic kernels `[V Prop. 3.23 + D]`. |
| 5 | **answered** (montenegro2006mathematical, paulin2012concentration; levin2008markov for what does *not* carry over): V1 sourced. Every TV mixing-time theorem from points pays log(1/π_min), which is vacuous for EGF. |
| 6 | **answered** (paulin2012concentration, corrected v5). |
| 7 | **answered** (fan2018hoeffding): general-state, non-reversible, absolute or right gap, L^p initial density. |
| 8 | **answered by reference**: uniform-ergodicity and minorization bounds (Glynn–Ormoneit, Douc et al.) are named in fan2018hoeffding as the alternative route; they do not apply to EGF `[D]`. Glynn–Ormoneit unread. |
| 9 | **answered** (rudolf2012explicit Thm 3.41). |
| 10 | **answered for trajectory length; nothing on sample complexity** (brunswic2026universality, brunswic2024theory, morozov2025revisiting, korolev2026stop, lei2026stable). hu2026understanding and yu2025secrets deferred. |
| 11 | **nothing read**; wong1995probability deferred. |
| 12 | **answered** (zhang2026ai4slt; karayel2025derandomization from round 3); sonoda2025lean deferred. |
| 13 | **done**: `rounds/mathlib-inventory.md`, round-5 section. |
| 14 | **done**: saturation below. |

## Saturation

```
kb.py chain . rudolf2012explicit fan2018hoeffding rost1971markoff beveridge2010exit brunswic2024theory \
  morozov2025revisiting montenegro2006mathematical paulin2012concentration zhang2026ai4slt \
  --max-tier 2 --min-relevance 2 --status read --to-round 6 --min-votes 2 --limit 40
```

- Nine seeds (levin2008markov dropped after the helper's crash); 811 linked works.
- A read-only recount with the same OpenAlex queries gives:
  - 84 works linked by at least two seeds, of which **16 (19%) were already in the KB** before the chain step;
  - 4 of the 8 most-linked works (three seeds) were already in the KB: lezaud1998chernoff, glynn2002hoeffding, fill1991eigenvalue and choi2017metropolis.
- The 40 new candidates, tagged:
  - 13 in the Markov-chain concentration branch (Marton, Samson, Kontorovich, Rao, Naor and others), background: fan2018hoeffding, paulin2012concentration and rudolf2012explicit already cover the general-state, non-reversible case EGF needs;
  - 13 GFlowNet and sampler works (Bengio 2021, trajectory balance, SubTB, applications), background;
  - 8 general background;
  - 6 relevant, deferred to round 6: León–Perron 2004, Lezaud 2001, Alquier–Doukhan–Fan 2019 (non-stationary chains), Adamczak–Bednorz 2015, Lahlou et al. 2023 (continuous GFlowNets), Maksimov et al. 2026.
- By breadth, round 5 is **not saturated**: it opened a new question, and most of its links are new. By content it is near saturation on Q9 and Q10 as posed:
  - the 40 candidates refine concentration constants or GFlowNet practice;
  - none is likely to supply what is missing: an L^∞ bound for EGF's Green operator, lower bounds on E τ from L² densities, a tail bound for τ, or concentration for the killed chain.
- A round 6 should start from:
  - Rost 1976 and Baxter–Chacon on the **mean** of filling-scheme stopping times;
  - Pitman 1977;
  - Lovász–Winkler STOC '95;
  - Alquier et al. 2019;
  - Lahlou et al. 2023;
  - a targeted search on pointwise (L^∞) bounds for the Poisson equation of random walks on tori, which round 5 found nowhere.
