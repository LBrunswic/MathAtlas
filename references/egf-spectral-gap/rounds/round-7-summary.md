# Round 7 summary — the one-head and the two-head policies (T-egf-quant-heads-litreview)

**Round 7 in numbers** (2026-12-23).
- Searches: 51 logged index searches (33 OpenAlex, 18 arXiv; 104 hits, 81 new), 22 web searches, two
  citation chains (the one run at the end of round 6, and one of this round: 8 seeds, 757 linked works, 3
  new candidates).
- OpenAlex answered with HTTP 429 through the round. Two planned queries were not run there (« Poisson equation
  Markov chain nonnegative solution », « noise unconditional discrete diffusion »). Semantic Scholar was not
  used.
- **11 papers read**: T1 ×2 (sinclair1992improved, nagasawa1964time), T2 ×4 (baral2026universal,
  christensen2026beyond, doring2019skorokhod, sherman2013nearly), T3 ×5 (schapira2017oblivious,
  takano2023self, douglas2025diffusion, laroche2022non, li2025noise). 81 records screened out, by title; 17 kept as
  candidates, `deferred:r8` or from the chain of round 6.
- Reopened in `text/`: brunswic2026universality, lovasz2021flows, morozov2025revisiting, grabowski2022measurable,
  levin2008markov, deleu2025generative (§4.1.2 only). The other sources listed by the target were searched by
  keyword (time reversal, h-transform, residual, uniform backward), not read again.
- Quotes: **62** in the round's notes, **2477** over the KB, all verified.
- Process: one reader. Reading was targeted: each note's *Read* line names the sections.
- The early-stop rule was not met: no source has policy, exactness and length together on a measure space.
  schapira2017oblivious comes nearest: on finite connected undirected graphs, between two points, with a clock, and of
  logarithmic length on regular expanders only.

## Verdicts

| | one head | two heads |
|---|---|---|
| policy | **known as a family** on standard Borel spaces (frozen backward policy, free inflow); the formula is our case | the two legs **known** on finite connected undirected graphs, with a clock and a different second leg; memoryless form: elementary combination, statement not found |
| exactness | ε-statement **known**; exactness not claimed | known on finite graphs; on a standard Borel space, **exact flows without inverses follow by hand `[D]` from lovasz2021flows Thm 4.11**; statement with a gap, and by two functions, not found |
| length | elementary (usual L² bound on the mixing time); statement not found | 2k steps, k = log(2/π_min)/log(1/λ̄), **known on finite connected undirected graphs**: O(log n) on regular expanders, not on every graph; C + K log(M₀M₁): elementary combination, statement not found |

Deciding sources: brunswic2026universality (Thm 8, 20) for the one-head policy, with christensen2026beyond (§3.4)
for the principle; schapira2017oblivious (Algorithm 1) and laroche2022non (Thm 3) for the two-head policy;
lovasz2021flows (Thm 4.11) for exactness; schapira2017oblivious and montenegro2006mathematical (§2.3) for the length. Details, safe sentences and what
to cite: SYNTHESIS.md, Q13.

## Before claiming novelty

1. **The one-head family is the author's own earlier theorem**, in a preprint (arXiv:2610.05490v1, withdrawn in v2 for an administrative reason `[S]`,
   Theorems 8 and 20), as a family; the explicit formula is a special case. `SourceHead.lean`, `SourceHeadGeneral.lean` and Q12 (c) did not cite it. Its status as a citable
   reference is for the author to decide.
2. **Exactness without inverse moves is not a new phenomenon** `[D]`. lovasz2021flows Theorem 4.11 and a
   one-sided gap give, by a short proof by hand and on a standard Borel space, an exact flow with F_out(𝒮) ≤ (M₀ + M₁)/g between any two bounded densities,
   for one-way moves. The hypothesis is weaker than (H'). What remains to the two heads is the explicit form and the
   logarithm.
3. For {S, T} on 𝕋², from λ to ν ≤ 10λ, that flow has 𝔼τ ≤ 523.5 `[D]`, against the proved 8441. The number 8441
   should not be shown as the cost of having no inverses.
4. The derivation in 2 has been checked by hand and by linear programming on 200 random permutation families. It is
   **not proved in Lean**, and Theorem 4.11 was read as a statement, not re-proved.

## Plan rows

| # | outcome |
|---|---|
| 1 | **answered**: schapira2017oblivious, sinclair1992improved, baral2026universal |
| 2 | **answered**: takano2023self, douglas2025diffusion |
| 3 | **answered**: christensen2026beyond (diffusions); li2025noise is weaker; nothing for walks on graphs |
| 4 | **answered**: laroche2022non; the classical source derman1966note could not be opened |
| 5 | **answered**: nagasawa1964time; levin2008markov §17.6. chung1969reverse could not be opened |
| 6 | **partly**: doring2019skorokhod for one fixed process; nothing from an L² gap, nothing on a rule through π on infinite spaces |
| 7 | **answered**: sherman2013nearly. cohen2016almost downloaded, not read |
| 8 | **nothing found** beyond Q12. last2009invariant is a candidate, seen in search results only |
| 9 | **nothing found**: no GFlowNet with two flow functions or an edge flow as a sum of two state flows |
| 10 | **no statement found**; the consequence of lovasz2021flows above |
| 11 | **answered on finite graphs**; lawler2009mixing and harsha2008minimizing without an accessible copy. Their bound min(√m, O(T_mix)) is known through goranci2023electrical only |
| 12 | chain done; see below |

## Searched, with nothing returned

- Index queries with 0 hits: Cayley graph with random walk learning; Doob h-transform with Green potential, time
  reversal, last exit (OpenAlex and arXiv); Lovász–Winkler stopping rules; filling scheme (both); directed Laplacian solvers;
  balancing transport kernels (OpenAlex); GFlowNet with backward policy and state flow, or with a random walk on the symmetric
  group; discrete diffusion with Cayley; stopping time with a discrete reverse process; oblivious routing or random walks
  on directed expanders (both); exit frequencies; occupation measures with stationary policies on Borel spaces;
  measure-preserving with gap, transport and semigroup; forward-backward generative chains; Baxter–Chacon; last exit
  potentials; GFlowNet cyclic; permutation diffusion.
- A zero there says little: the indexes match all words. The decisive sources came from the web searches.
- Web searches with no matching source: edge flow as F(s)P_F + F(s')P_B; bounded flows between densities from a gap on
  Markov spaces; one-way moves with a gap; exact stopping from an L² gap; transport cost bounded by the gap and the logarithm of a
  density; balancing transports with finite mean under a gap; a stationary discrete diffusion on a graph.

## Not read, or not done

| item | why |
|---|---|
| derman1966note, chung1969reverse, lawler2009mixing, harsha2008minimizing, sinop2021robust | no accessible copy |
| valiant1981universal | scan with poor OCR, skimmed; cited through schapira2017oblivious |
| goranci2023electrical, lovasz1998reversal, cohen2016almost | introduction, or less, opened |
| broder1999static, last2009invariant, altman1996constrained, feinberg1996notes | found late; candidates |
| the published versions of schapira2017oblivious and laroche2022non | not found by the tool |

## Tier changes

None. Q12 is left as written; Q13 adds to its (b) (inverses are not needed) and to its (c) (brunswic2026universality).

## Saturation

On the policy, near saturation for finite graphs: the sources agree and the chain gave 3 new works, none needed. On the
memoryless two-function form and on one-way exactness the searches are few and the negative answers weak.

## Sentences to amend in the Lean files (for the master)

**The five edits first proposed here have been withdrawn.** An audit
(`lean-egf/campaign/T-egf-quant-two-heads/AUDIT-3.json`, verdict major) found one false attribution and nine
imprecisions in them. The texts below are the audit's `corrected_new_texts`, copied verbatim; edit 2 is unchanged.
Each `old` occurs once in its file at the time of writing, and every new line has at most 100 characters. Comments only.

```json
{
 "file": "lean-egf/EGF/Quant/TwoHeads.lean",
 "old": "for `{S, T}` is large because its certified contraction is weak. The iteration is the usual\nsuccessive approximation; no literature check was made for this file and no novelty is claimed.\n",
 "new": "for `{S, T}` is large because its certified contraction is weak. The iteration is the usual\nsuccessive approximation.\n\n**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q13). *Policy.* The edge flow of the\nfirst round of (4) adds two walks: `k` steps by the `Φᵢ` from `F_init`, and `l` steps by the `Φᵢ⁻¹`\nfrom `F_term`, read backwards. The ends of the two legs differ, which is the defect left to (3). On\nfinite connected undirected graphs the oblivious routing of schapira2017oblivious (Algorithm 1) has\nthe same two legs, with steps that depend on the time, and is exact between two points. That a\nprocess with a `σ`-finite visit measure has the visits of one memoryless policy is laroche2022non\n(Theorem 3, Markov decision processes). *Exactness.* Routing the residual again is a known device\n(sherman2013nearly, maximum flow on finite undirected graphs). By hand, not proved here: on a\nstandard Borel space, a one-sided gap and lovasz2021flows (Theorem 4.11, a cut condition) give exact\nflows between any two bounded densities, without inverse moves, with an outflow mass linear in the\nbounds and no formula. *Length.* The routing of schapira2017oblivious has `2k` steps, `k` of the\norder of `log(2/π_min)` over the logarithm of the inverse second eigenvalue: `O(log n)` on regular\nexpanders, not on every graph. Not found in the literature round of 2026-12-23: the memoryless\npolicy given by two functions, and its exactness and logarithmic length on measure-preserving\nfamilies. \"Not found\" is not a claim of novelty.\n"
}
```

```json
{
 "file": "lean-egf/EGF/Quant/SourceHead.lean",
 "old": "proved bound, and it too is given by one scalar function. What this file adds: the forward policy\nneeds no inverse move, so four independent translations are covered; the backward policy is fixed;\nfor `a > 0` the weights are bounded below, and they are continuous when `f` is.\n",
 "new": "proved bound, and it too is given by one scalar function. The differences: here the forward policy\nneeds no inverse move, so four independent translations are covered; the backward policy is fixed;\nfor `a > 0` the weights are bounded below, and they are continuous when `f` is. The policy itself is\nknown (SCOPE, prior work).\n"
}
```

```json
{
 "file": "lean-egf/EGF/Quant/SourceHead.lean",
 "old": "unconditional gap is in the library. **Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`,\nQ12 (c)): on finite graphs a fixed positive backward policy determines the forward policy and the\nflows (morozov2025revisiting, Lemma 3.4, Prop. 3.8), so (1) is detailed balance with a frozen\nbackward policy. Not found there: (2), and the bound of (3).\n",
 "new": "unconditional gap is in the library.\n\n**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q12 (c) and Q13). *Policy: known.* The\nflows with a frozen backward policy that preserves a finite measure and with a free inflow, on a\nstandard Borel space, are those of brunswic2026universality (preprint, v1, Theorems 8 and 20): any\ntwo `Lᵖ` densities of equal mass, `1 ≤ p < ∞`, are joined up to an arbitrarily small residual if the\nmixing sum on `Lᵖ` is finite, by the truncated Neumann series. Here the backward policy is\n`∑ᵢ wᵢ δ_{Φᵢ⁻¹}`; under (N) the sum on `L²` is at most `1/g`. For `a = 0` the edge flow of (3) is\nthat of `T` steps by the `Φᵢ⁻¹` from the target, read backwards; only the visits agree, that\nreversal depending on the time. For diffusions stopped at an exponential time the reversal is\nitself an h-transform, by the Green potential of the target (christensen2026beyond, §3.4). For\nRubik's cube and two other puzzles, takano2023self learns the last move of a random scramble from\nthe state alone, and uses it for search. On finite graphs a positive backward policy determines the\nforward policy and the flows (morozov2025revisiting, Lemma 3.4, Prop. 3.8), so (1) is detailed\nbalance with a frozen backward policy. (2): under (I), `wᵢ V(x) V(Φᵢ x)` is symmetric, as for the\nwalk of a weighted graph. *Length:* `T` is the usual bound on the `L²` mixing time from a density\n`≤ M`, for a norm gap (montenegro2006mathematical, §2.3, finite chains). Not found in the literature\nround of 2026-12-23: the bound of (3) for a stopped policy, and the gap transfer of (2) in this\nform. \"Not found\" is not a claim of novelty.\n"
}
```

```json
{
 "file": "lean-egf/EGF/Quant/SourceHeadGeneral.lean",
 "old": "Families whose translations or weights `w` vary are not excluded. `V` depends on the pair;\nnothing says that training finds it. `S²` is not treated: no unconditional gap is in the library.\n",
 "new": "Families whose translations or weights `w` vary are not excluded. `V` depends on the pair;\nnothing says that training finds it. `S²` is not treated: no unconditional gap is in the library.\n**Prior work** (`references/egf-spectral-gap/SYNTHESIS.md`, Q13): on a standard Borel space the\napproximation in (2) is a case of brunswic2026universality (preprint, v1, Theorems 8 and 20, at\n`p = 2`), which assumes a finite mixing sum, here at most `1/g` by (N), and states no length. What\n(1) adds is an explicit bounded `V`, the outflow mass and the bound on `𝔼τ`.\n"
}
```

```json
{
 "file": "lean-egf/EGF/Quant/ExactSteering.lean",
 "old": "(Thm 4.11, 4.17). Least length as a transport cost, finite graphs: maksimov2026your (Thm 3.2),\n",
 "new": "(Thm 4.11, 4.17); by hand, not proved here, on a standard Borel space and under a one-sided gap,\nThm 4.11 gives exact flows between any two bounded densities, also without inverse moves, with an\noutflow mass linear in the bounds and no formula (SYNTHESIS.md, Q13).\nLeast length as a transport cost, finite graphs: maksimov2026your (Thm 3.2),\n"
}
```

## Corrections after the audit

Each finding was checked against `text/` by the reader of the round. All ten are accepted.

| finding | checked in | corrected here |
|---|---|---|
| F1 length of schapira2017oblivious | Algorithm 1 line 8; « yielding an O(log n) approximation » is a congestion | verdict tables, Q13 *Length*, note |
| F2 its second leg acts on the law reached | Algorithm 1, v^(k+s) = v^(k+s−1)M^(k+s); Lemmas 2.2–2.3 | Q13 *Policy*, safe sentence, notes of schapira2017oblivious and laroche2022non |
| F3 settings of laroche2022non and sherman2013nearly | Theorem 3; abstract and §2 | Q13 *Exactness*, table, note |
| F4, F10 standard Borel space, proof by hand | lovasz2021flows, abstract: « all we need a standard Borel space with a measure on its square » | verdict tables, Q13 *Exactness* |
| F5 fixed horizon against exponential time | christensen2026beyond §3.4, Example 1: « 𝜁 is an independent Exp(𝑟)-time » | Q13 (a), safe sentence, notes |
| F6 no Cayley graph in takano2023self | the word does not occur; §6.1 is the 15 puzzle | Q13 (a), table, note |
| F7 L² mixing without reversibility | montenegro2006mathematical Prop. 2.12, (2.11); levin2008markov Thm 12.4, Lemma 12.18 assume it reversible | verdict table, Q13 (a) *Length* |
| F8, F9 setting of brunswic2026universality, formula ours | Theorems 8 and 20 | verdict tables, Q13 (a), table of claims |
