# Round 3 summary

**Round 3 in numbers.**
- Searches: 14 logged.
  - 5 OpenAlex searches returned nothing: OpenAlex answered HTTP 429 throughout round 3.
  - 9 arXiv searches. 4 are duplicates, re-run after an incident (below).
- One web search identified Pak–Żuk (an author-hosted copy). It was not added, because OpenAlex could
  not resolve it.
- 8 new records; 5 papers read.
- Quotes: 181 verified, so 1208/1208 over the KB including the excluded letter.
- **Incident.** A rate-limited `kb.py search` running in the background saved a stale `refs.jsonl`
  after the arXiv additions had been written, and dropped them. The stale process was stopped. The
  same arXiv queries were re-run, which reproduced the same keys, and the statuses were re-applied
  before any reader recorded a judgement. `status` reports `consistent` afterwards. Lesson recorded
  for future rounds: never run two KB-writing commands at once.

## What round 3 added

1. **Certificate formats on both sides, for a spectral radius on a group** (r3#1).
   - Lower bound: a single test function, ρ ≥ ⟨Qu, u⟩/⟨u, u⟩. Gouëzel refines this by type systems
     and a Perron–Frobenius matrix whose power-iteration quotients are monotone, so every iterate is a
     valid bound `[V gouezel2013numerical]`.
   - Upper bound: Nagnibeda's certificate through Gabber's lemma `[V gouezel2013numerical]`. Its
     potential form is written out with proof in pardo2018cone Lemma 4.1 `[V]`. Its value equals the
     spectral radius on the tree of geodesics, so type refinements cannot improve it `[V]`.
   - Genus-2 bracket: 0.662772 ≤ ρ ≤ 0.662816, the lower end with 8,999,902 types `[V]`. These are floating-point values; the paper does not claim interval arithmetic.
2. **Norm versus radius, quantitatively** (r3#2). A spectral-radius bound ρ alone yields no finite-n
   bound on ‖Pⁿ‖. With r-normality (unitary similarity to blocks of size ≤ r) and an a-priori entry
   bound it gives ‖Pᵗ‖ ≤ r²·b^{(r−1)/2}·t^{r−1}·ρᵗ: exponential at rate ρ with a polynomial prefactor
   `[V/P lubetzky2017random (3.5)–(3.6)]`. The r of a family is not bounded by its degree
   (Remark 1.2, `[V]`).
3. **Certified constants for SL_n(ℤ), every n ≥ 3** (r3#6). With elementary generators,
   κ(SL_n(ℤ), E_n) ≥ √(0.157999(n − 2)/(n² − n)), Kazhdan radius ≤ 2. This improves on Kassabov's
   bound `[V kaluba2018property Remark 5.4, Thm 5.3]`. The residual absorption is Cor. 4.9 /
   Lemma 4.10, the same design as kaluba2018certifying `[V]`.
4. **Koopman numerics** (r3#3). ResDMD residuals only ever certify that a computed λ is near the
   spectrum. For P = Σαᵢ Uᵢ that is ‖P|L²₀‖ ≥ |λ| − τ, an **upper bound on the gap**; never a lower one
   `[V/P colbrook2021rigorous]`. On S² the degree blocks are exactly invariant, so the residual
   machinery adds nothing there. On T², trigonometric polynomials are mapped exactly, so
   ‖(P − λ)g‖ is computable exactly: a certified version of the box numerics (still the upper-bound
   side) `[D]`.
5. **The ±π/4 group, partly repaired** (r3#4).
   - "The set of 2 × 2 unitaries over the ring Z[1/√2, i] is equivalent to the set of those unitaries
     implementable exactly as single-qubit circuits constructed using H and T gates only"
     `[V kliuchnikov2012fast Thm 1]`.
   - Hence ⟨six ±π/4 rotations⟩ = the image of U₂(ℤ[1/√2, i]) in SO(3), contained in SO₃(ℤ[1/√2])
     `[D]`.
   - Equality with SO₃(ℤ[1/√2]), the tree and the radius 2√2/3 still rest on the T5 letter.
   - A finite exact check supports the tree: word growth s(n+1) = 2s(n) + 24 for n = 8–11, and all
     1104 / 4560 elements with entries in ¼ℤ[√2] / ⅛ℤ[√2] are short words `[D, computation]`.

## Tier changes

None. The candidates were considered and held:
- kaluba2018certifying: kaluba2018property builds on its SL₃(ℤ) certificate, but has the same authors.
- pardo2018cone: gouezel2013numerical confirms the method, but the paper is still unreviewed.
- anon2015letter: the identifier still does not resolve, although its U(2) half now has peer-reviewed
  support.

## Plan rows

| # | outcome |
|---|---|
| 1 | **answered.** Two-sided certificate formats for spectral radii on groups (test function / type-system lower bound; Nagnibeda potential upper bound). |
| 2 | **answered.** Radius ⇒ finite-n decay needs a block-size (r-normality) bound; no general finite-n rate. |
| 3 | **answered (negative for the lower side).** ResDMD bounds the gap from above only. |
| 4 | **partly answered.** The U(2) half is peer-reviewed; the SO(3) / tree half remains on the T5 lead plus an exact finite check. |
| 5 | **not read.** Pak–Żuk was found by web search with an author-hosted copy, but OpenAlex was rate-limited, so it could not enter as a verified record. The conversion it carries is covered by anshu2026depth Lemma 2.4 `[V]` and kaluba2018property Cor. 4.2 (citing BHV Rem. 5.4.7) `[V]`. |
| 6 | **answered.** Certified κ for SL_n(ℤ), all n ≥ 3. |

## Saturation

No round-3 inclusion overturned a conclusion. Two refined one: the finite-n meaning of a radius bound,
and the d ≥ 3 constants. The remaining open items are of two kinds:
- texts with no open copy: LPS I/II, Burger 1991, Furman–Shalom 1999, Kesten 1959;
- mathematics the literature has not done: an effective truncation tail on S², an explicit bound for
  the ±π/4 family, and gap theory for state-dependent weights.

The review is near saturation for Q1–Q4 as posed. It stops here.
