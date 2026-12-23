# Round 2 summary

**Round 2 in numbers.**
- Searches: 21 logged index searches (11 OpenAlex, 9 arXiv, 1 chain) and 9 web searches. Web hits were
  added with `--found-by web:…`.
- The chain added 36 candidates; 81 new records in all.
- Read: 15 papers, tagged `plan#n`.
  - 14 have status `read`.
  - The Sarnak letter (`anon2015letter`) was read in full. Its identifier does not resolve, so it is
    T5 by the rubric's hard override: status `excluded`, used only as a lead.
- Quotes: 512 verified (32 of them in the letter); with round 1, 1027/1027.
- Tiers of the 34 read papers after round 2: T1 ×11, T2 ×17, T3 ×6.
- Not readable, no open copy: lubotzky1986hecke and lubotzky1987hecke (LPS I/II, CPAM) and
  burger1991kazhdan (Crelle). Each has a `no-open-copy` tag.

## What round 2 added

1. **An explicit two-sided bound for EGF's minimal four moves on T², with any translations.**
   - The chain:
     - ‖P|L²₀(T²)‖ = ‖λ_Γ(μ)‖ for every μ on Γ ⊂ GL₂(ℤ) without translations
       `[V bekka2016spectral, Example 9.4]`.
     - Translations never increase the norm `[V bekka2015spectral, Prop. 19]`.
     - Pardo's certified bound 0.976336 < ρ(PSL₂(ℤ), {r, u, ū}) < 0.976642, with r = S and u = T
       `[V pardo2018cone, Thm 4.3]`.
     - Two elementary steps `[D pardo2018cone note]`: reduce SL₂ to PSL₂, where S⁻¹ = −S kills the
       odd part; and write the pushforward ½δ_r + ¼δ_u + ¼δ_ū = ¾ν₃ + ¼δ_r.
   - Result: ‖P|L²₀(T²)‖ ≤ ¾·0.976642 + ¼ = 0.98248, so the two-sided gap is ≥ 0.0175 and
     r(P) < 1.
   - Variant {(ST)^{±1}, T^{±1}}: ≤ 0.926762 `[D]`. [Withdrawn 2026-12-23: the source's Theorem B.3 is false; see the erratum in notes/pardo2018cone.md.]
   - Floating-point box truncations give 0.9671 / 0.9711 / 0.9725 (lower bounds, uncertified).
2. **An elementary explicit one-sided gap on T² with any translations.** Take Burger's four-cone lemma
   and Claim 2 from shalom1999bounded's proof of relative (T) for (SL₂(ℤ) ⋉ ℤ², ℤ²), applied on
   ℤ²∖{0} through Parseval. It gives a one-sided gap ≥ 1/512 for the unit-shear moves and ≥ 1/4608
   for {S^{±1}, T^{±1}} `[D shalom1999bounded note]`. The relative-(T) constant itself is
   F = {T^{±}, S^{±}, (±1,0), (0,±1)}, ε = 1/10 `[V shalom1999bounded Thm 2.1]`. The relevant pair
   for EGF is the compact-translation pair, whose dual is the lattice; ℤ² itself acts trivially on T².
3. **Shears by 2: equality.** ‖P|L²₀(T²)‖ = √3/2 without translations and ≤ √3/2 with any
   translations. This upgrades the round-1 `[D]` to rest on `[V bekka2016spectral Ex. 9.4]`, Kesten
   (`[V shalom2000explicit]`, as quoted) and Prop. 19.
4. **Periodic supports.** For every affine family on T² whose linear parts generate a non-amenable
   group, r(P|L²₀) = r(λ_Γ(μ)) < 1, for any weights and translations, including {S, T} where
   ‖P‖ = 1. This is `[P]`: bekka2016spectral Thm 5.7 + Ex. 9.4, a second route to
   conze2013ergodicity Cor. 3.12.
5. **Tori of dimension d ≥ 3.**
   - Explicit Kazhdan constants for SL_n(ℤ) with elementary generators:
     - K ≥ (64√n + 2850)⁻¹ is proved; the abstract's (42√n + 860)⁻¹ is only sketched
       `[V kassabov2005kazhdan; claims_exceed_evidence]`.
     - Shalom's constant is (20ν_n)⁻¹ with ν_n ≤ ½(3n² − n) + 51 `[V shalom1999bounded Thm 2.6]`.
   - The Kazhdan constant converts to a one-sided gap: K ⇒ λ_max ≤ 1 − K²/(2|S|)
     `[V anshu2026depth Lemma 2.4]`, matching round 1's derived ½·min α·κ².
6. **S², EGF's ±π/4 family.**
   - The six rotations are the Clifford conjugates of the order-8 T gate. They generate the whole
     arithmetic group SO₃(ℤ[1/√2]) = G(4,8), which acts transitively on the 3-regular tree; their walk
     projects to the simple random walk there `[D anon2015letter note; the arithmetic comes from the T5
     letter]`.
   - Hence the Kesten radius is 2√2/3 ≈ 0.943, and every gap of the family, one-sided included, is
     ≤ 1 − 2√2/3 ≈ 0.057 `[D]`. Round 1 had 0.2546.
   - If temperedness holds at the prime √2, ‖P|L²₀(S²)‖ = 2√2/3 exactly `[D, conditional]`.
   - No source states an explicit bound for this family. evra2022ramanujan explains why: automorphic
     bounds control Hecke operators only on functions invariant under the finite vertex stabiliser,
     unless the lattice acts simply transitively `[V]`.
7. **The truncation tail stays open.**
   - Słowik–Sawicki: gap_t ≥ α·g_{t₀}·log^{−2c}(βt) with c ≈ 4, computed in floating point from
     t₀ = 509–4599 `[V sowik2023calculable]`. It decays with t, so it is never a uniform gap.
   - δ(ν, t) is exactly the degree-≤t truncated norm, and it yields ε-nets, not the gap
     `[V oszmaniec2020epsilon]`.
   - The Solovay–Kitaev constant and Varjú's r₀ remain existential.
8. **ℝ², settled negatively.**
   - "If d ∈ {1, 2}, then Isom(ℝ^d) is nilpotent and thus the local spectral gap property never
     holds" `[V boutonnet2018local; for d = 2 the group is solvable, the reader notes]`.
   - Infinite-measure actions: no gap ⇔ r = 1 for every μ `[V bekka2016spectral Thm 5.7]`.
   - Translation families of ℝ² are Fourier multipliers m(ξ) = Σαᵢe^{i⟨bᵢ,ξ⟩}, with r = ‖P‖ = 1
     `[D]`. Only polynomial decay remains.
9. **Monte-Carlo, settled negatively for EGF.** Single-path estimators give two-sided statistical
   intervals, not certificates, for finite ergodic reversible chains `[V hsu2019mixing]`. EGF's kernels
   are atomic and never revisit states `[D]`.
10. **Lean certificate template.**
    - `posSemidef_real_of_LDLt`: an exact rational LDLᵀ, both hypotheses closed by `decide +kernel`,
      no `native_decide`; blocks ≤ 8×8 `[V jeong2026formalizing]`. Morrison's Lean `sos` package does
      the same `[S]`.
    - Verified interval arithmetic in HOL Light is 2000–4000× slower than C++ `[V solovyev2013formal]`.
    - A probabilistic certificate of representation decompositions cannot become a Lean proof, and is
      not needed `[V/P montealegremora2021certifying]`.
11. **Zero-one law.** The set of SU(2) pairs with a gap is null or conull, and meagre or comeagre;
    which alternative holds is open `[V pikhurko2026zero]`. Lemma 2.3 gives an elementary
    word-length transfer of Kazhdan constants (ε/L).

## Tier changes

| key | from | to | reason |
|---|---|---|---|
| varju2013random | T2 | T1 | its gap-at-scale theorem is the engine of sowik2023calculable Thm 1 and of montealegremora2021certifying Prop 13; its constants are confirmed existential by sowik2023calculable and oszmaniec2020epsilon |
| conze2013ergodicity | T2 | T1 | its radius criterion for periodic supports is reproduced independently by bekka2016spectral (Ex. 9.4 + Thm 5.7, a different author) and by a direct argument on S² in the anon2015letter note |
| anon2015letter | T5 prior | T5, excluded | read in full; the reader judged it T3 on the merits, but its identifier never resolves, so the hard override holds; used as a lead only |

No round-1 tier was lowered. Two round-1 conclusions were corrected without a tier change:
- the S² floor for the ±π/4 family rose from √5/3 to 2√2/3;
- "relative (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²) is the route" became "Burger's cone lemma on ℤ²∖{0} is the
  route".

New contested claims, recorded in their notes:
- oszmaniec2020epsilon §V/§IX: "gap ⇔ the support contains a universal set" fails for any uniform
  two-gate set.
- bekka2016spectral's introduction: "adapted ⇒ (gap ⇔ r < 1)" fails for a two-point swap.
- boutonnet2018local's introduction: the fixed-F equivalence fails for F = {S, T}.
- kassabov2005kazhdan: internal constant inconsistencies; the journal version must be checked
  before citing a number.

## Plan rows

| # | outcome |
|---|---|
| 1 | **partly answered.** The LPS primary texts and Burger have no open copy. The V-gate constant 2√5/6 stays `[S]`. The Sarnak letter's (26) holds only up to constants (false at t = 1). |
| 2 | **answered (negative for an explicit bound).** The ±π/4 group and tree structure come from a T5 lead; upper bound on the gap 0.057 `[D]`; no source bounds the six-rotation average on all of L²₀(S²). |
| 3 | **answered (negative).** No theorem turns a finite truncation into a uniform certified gap; the best available (sowik2023calculable) decays in t and rests on uncertified floats. |
| 4 | **answered.** ‖P‖ ≤ 0.98248 for {S^{±1}, T^{±1}} with any translations, via pardo2018cone + bekka2016spectral + bekka2015spectral `[V]` and two `[D]` steps. |
| 5 | **answered.** shalom1999bounded (ε = 1/10 for the relative pair; Burger cone ⇒ elementary one-sided gaps on T²); kassabov2005kazhdan and shalom1999bounded for d ≥ 3. |
| 6 | **answered (negative).** No gap notion holds for translations of ℝ². |
| 7 | **answered (negative for EGF).** Statistical intervals only, inapplicable. |
| 8 | **answered.** The Lean exact-LDLᵀ template exists (jeong2026formalizing); interval arithmetic is costly (solovyev2013formal); girving/interval and Morrison's `sos` are unread. |
| 9 | **answered (negative).** Probabilistic certificate only; not needed for exact decompositions. |
| 10 | **nothing found.** Whether the Inventiones version of benoist2014spectral corrects Remark 1 is unchecked; the main theorem is unaffected. |
| 11 | **answered.** No non-arithmetic pair with a proved gap; zero-one law only. "Explicit gaps need arithmetic, Kesten-type weak containment or a combinatorial cone/Schur certificate" stands. |
| 12 | **answered.** bekka2016spectral (survey; Prop. 3.4, Ex. 9.4, Thm 5.7). schmidt1980asymptotically has no open copy and is unread. |
| 13 | **nothing found.** No L² gap theory for state-dependent weights αᵢ(x) (web search; conze2013ergodicity Open Question 3 stands). |
| 14 | **partly.** Cesàro rates from the one-sided bound rest on chatterjee2025spectral Lemma 3.1 (round 1). gomilko2011rates / gomilko2015what were screened in, not read. |

## Saturation

- **Chain overlap.** Of the top 30 works linked to ≥ 2 round-2 seeds (8 T1/T2 seeds, read-only
  recomputation), 17 (57%) were already in the KB. After round 1 it was 19/40 (48%).
- **Changed conclusions.** 3 of 15 round-2 inclusions changed a round-1 conclusion: pardo2018cone,
  shalom1999bounded, and the anon2015letter lead. 5 more closed a round-1 gap (rows 6, 7, 8, 5 for
  d ≥ 3, 12).
- **Verdict: not saturated.** Round 2 produced the first explicit constants for the families of record.
  Its leads point at certificate methods (Nagnibeda / Gouëzel), the norm-versus-radius theory of
  non-normal operators (Lubetzky–Lubotzky–Parzanchevski) and Koopman-spectrum numerics with error
  bounds (Colbrook–Townsend), none of which is in the KB. A short third round follows (row plan in
  `round-3-plan.md`).
