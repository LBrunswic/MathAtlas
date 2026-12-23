# grabowski2022measurable — Measurable equidecompositions for group actions with an expansion property

Łukasz Grabowski, András Máthé, Oleg Pikhurko
Journal of the European Mathematical Society 2022 · arXiv:1601.02958 (archived text: v6, 18 Aug 2023) · `pdf/grabowski2022measurable.pdf`

**Tier: T2** — peer-reviewed (JEMS), complete proofs; rests on Lyons–Nazarov and on local spectral gap results by others.
**Relevance: 3** — Q12 (b): **a spectral gap gives exact, deterministic, bounded-length transport between sets of equal measure that cover each other.**
**Read:** §1, Prop. 5.3 with its proof, Remark 7.5; the rest skimmed.

## Summary
Sets A and B of equal measure, one of them a domain of expansion, are equidecomposable with measurable pieces as soon as each is covered by finitely many images of the other. A spectral gap gives the expansion.

## Key points
- [V] **Thm 1.6 (i)**: for A a domain of expansion, B is essentially Borel equidecomposable to A iff they essentially cover each other and µ(A) = µ(B). [D] So 1_A λ is sent exactly to 1_B λ by finitely many group elements: a transport of bounded word length.
- [V] **Finite measure and spectral gap ⇒ expanding (Prop. 5.3)**, with an explicit expansion: µ(S.Y) ≥ µ(Y)(1 + c′µ(Ω∖Y)/µ(Ω)), c′ = c(2 − c) (display [P]).
- [V] The criterion is "based on a result of Lyons and Nazarov".
- [P] The example with SL(2, ℤ) is G₂ (with all translations) acting on ℝ², not a finite family on 𝕋².
- [D] **The covering hypothesis can fail on 𝕋² where the mean length is finite.** For linear moves, which fix 0, words of bounded length do not bring a set far from 0 onto a neighbourhood of 0. Finite mean length needs only the gap; bounded length needs more.

## Verified quotes
> "In particular, we prove that every bounded measurable subset of Rn , n ⩾ 3, with non-empty interior is measurably equidecomposable to a ball via isometries." — p. 1, abstract

> "It is not hard to show (see Proposition 5.3) that if µ is a finite measure and the action" — §1.5

> "This property is crucial in the following general criterion, based on a result of Lyons and Nazarov [27]." — §1.2

> "A subset B ⊆ Ω is essentially Borel equidecomposable to A if and only if A and B essentially cover each other, B is measurable and µ(A) = µ(B)." — §1.2, Thm 1.6 (i)

> "the action has local spectral gap with respect to a set X ⊆ Ω if and only if X is a domain of expansion" — §1.5

> "An upper bound on the number of pieces needed in Theorem 1.2 can be derived from our proof." — §1.1, Remark 1.3 (iv)

## Methods and evidence
- Group actions by Borel automorphisms on Polish spaces.

## Limitations and caveats
- Indicator densities only. The bounds on the pieces are astronomically large; no mean length is stated.

## Contradictions and tensions
- Stronger than the potential flow in kind (deterministic, bounded length), weaker in scope (sets, covering) and in constants.

## Open questions
- An explicit bound on the word length in terms of the gap.

## Leads for next round
- term: domain of expansion; local spectral gap
- cited: Boutonnet–Ioana–Salehi Golsefidy (in the KB as boutonnet2018local)
