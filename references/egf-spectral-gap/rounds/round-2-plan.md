# Round 2 plan — every query traced to round 1

Inputs: `round-1-summary.md` (findings, contradictions, gaps), `round-1-keypoints.md` (the harvest) and
the chain step:

```
kb.py chain … --round 1 --max-tier 2 --min-relevance 2 --status read --to-round 2 --min-votes 2 --limit 40
```

It found 1688 linked works and added 36 new candidates. Of the top 40 linked works (≥ 2 seed votes),
19 were already in the KB before the chain (48%). The other 21 are new, so the review is not
saturated after round 1.

Budget: 15 papers read. Screening is stricter than in round 1: a paper is included only if it answers
a row below, and it is tagged `plan#n`.

| # | derived from (key point / gap / lead, with key) | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | Gap 1: the V-gate bound 2√5/6 and LPS86 Thm 1.3 are only `[S]` (gamburd1999spectra, parzanchevski2017super) | named-work follow-up | lubotzky1986hecke; "Hecke operators and distributing points on S² II"; an open copy of either; Sarnak's golden-gates letter (anon2015letter) | a primary statement of the all-degree Ramanujan bound on L²₀(S²) and of the 2√(k−1)/k lower bound, with exact hypotheses |
| 2 | Gap 2: no bound for EGF's ±π/4 family; it is the Clifford conjugates of the order-8 T gate `[D parzanchevski2017super note]` | terminology + people | "Clifford+T" Hecke / Ramanujan; "T gate" spectral gap; Evra–Parzanchevski (evra2022ramanujan); Kliuchnikov–Maslov–Mosca; Sarnak letter | an explicit norm bound on L²₀(S²) for the π/4 family or a Hecke operator containing it; or a reason none exists |
| 3 | Gap 3: no effective tail bound for harmonic truncation (varju2013random existential; bourgain2012spectral, benoist2014spectral ineffective) | terminology + recency | "calculable lower bound" spectral gap gate set; "efficiency of universal sets of quantum gates"; "epsilon-nets unitary designs spectral gap"; chain: sowik2026quantum, bourgain2017random, kuperberg2026breaking | a theorem turning the gap on irreps of degree ≤ T into a certified gap on all of L²₀(SU(2)) or L²₀(S²) (truncation + tail) |
| 4 | Gap 4: a citable tempered/Kesten bound for SL₂(ℤ) on L²₀(T²), and ‖λ_{SL₂(ℤ)}(μ)‖ for {S^{±1}, T^{±1}} (bekka2015spectral, shalom2000explicit, conze2013ergodicity notes) | named-work + terminology | Furman–Shalom (no open copy); Derriennic–Guivarc'h; day1964convolutions; "spectral radius random walk modular group"; "random walks on free products / amalgams spectral radius" (Woess, Cartwright–Soardi) | an exact or certified upper bound on the Kesten norm of the S, T walk, hence an explicit two-sided gap for EGF's minimal four moves with any translations |
| 5 | Gap 5: relative (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²) with an explicit constant is not in shalom2000explicit; the d ≥ 3 tori have non-amenable stabilisers | named-work follow-up | burger1991kazhdan; shalom1999bounded (Numdam, open); kassabov2005kazhdan; "relative property (T)" Kazhdan constant SL₂ ⋉ ℤ² | explicit constants for the torus families of record (d = 2 via the relative pair; d ≥ 3 via Kazhdan constants of SL_d(ℤ)) |
| 6 | Gap 6: the non-compact family ℝ² (conze2013ergodicity: polynomial decay on non-compact extensions; varju2013random leads) | gap filling | varju2015random; boutonnet2018local; lindenstrauss2015random; "random walk translations ℝ^d no spectral gap local limit theorem" | what replaces a spectral gap for translations of ℝ² (local spectral gap, LLT rates), or confirmation that nothing does |
| 7 | Gap 7: no Monte-Carlo or mixing-time estimator was read (Q3) | gap filling | hsu2019mixing; wolfer2019estimating; "estimating spectral gap from a single trajectory" | which side of the bound a statistical estimate gives, and with what confidence |
| 8 | Gap 8 + Q4: Lean PSD/SOS checking, interval arithmetic, other provers (martindorel2016reflexive, karayel2025derandomization leads) | gap filling + web | li2026proof (Lean 4 exact SOS); solovyev2013formal (Flyspeck); harrison2007verifying; anon2024interval (girving/interval); "Lean 4 positive semidefinite certificate"; the AFP MGG definition | a Lean-native template for exact certificate checking; whether float/interval numerics are usable in Lean |
| 9 | Q3 lead: certified numerics for compact-group representations (chain: montealegremora2021certifying) | citation snowballing | montealegremora2021certifying | a certified way to compute or decompose Wigner-D blocks |
| 10 | Contradiction: benoist2014spectral Remark 1 vs parzanchevski2017super §5.1 | contradiction resolution | the published Inventiones version; follow-ups citing Remark 1; "spectral gap non-symmetric measure compact group spectral radius" | whether the published text corrects Remark 1 |
| 11 | Adversarial vs the leading conclusion "certified gaps need arithmetic or Kesten" | adversarial | "spectral gap" "random" generators SU(2) almost every (pikhurko2026zero); "no spectral gap" dense subgroup; "spectral gap property fails" | a family of non-arithmetic generators with a proved explicit gap, or a result that the gap is not computable |
| 12 | Q2 recency: works building on bekka2015spectral / conze2013ergodicity (chain: bekka2016spectral, schmidt1980asymptotically) | recency + snowballing | bekka2016spectral; schmidt1980asymptotically | quantitative or rigidity results for actions on homogeneous spaces; an SL₂(ℤ) action on S² without strong ergodicity (a counterexample relevant to the S² families) |
| 13 | conze2013ergodicity Open Question 3: state-dependent weights α_i(x) | gap filling | "place-dependent probabilities" iterated function system spectral gap / L² | any L² gap theory for state-dependent weights |
| 14 | Q1 lead: Cesàro rates and Ritt/Katznelson–Tzafriri for non-normal P (conze2013ergodicity, chatterjee2025spectral notes) | terminology | "rates in the mean ergodic theorem" spectral gap; "Ritt operator" Markov | a citable Cesàro-rate theorem from the one-sided bound (the C-30 fallback) |
