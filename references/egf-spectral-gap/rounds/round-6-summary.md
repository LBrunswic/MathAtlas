# Round 6 summary — exact flows with a prescribed divergence (T-egf-quant-flow-litreview)

**Round 6 in numbers** (2026-12-23).
- Searches: 47 logged index searches (41 OpenAlex, 6 arXiv; 87 hits, 79 new), 17 web searches, and one
  citation chain (9 seeds, 468 linked works, 15 new candidates logged as round 7).
- Many long OpenAlex queries returned 0 hits; the round's decisive leads came from the web searches
  (`kb.py add --found-by web:…`): kolesov2026electric, kelner2010electric, robertson2024resistance,
  schild2018localization, jungers2017feedback, adams2017joint.
- Records added: 105. 71 screened out, 16 read, 18 kept as candidates (`deferred:r7`). Two candidates
  of round 5 were also read (maksimov2026your, morozov2026learning). **18 read.**
- Quotes: **104/104** in the round's notes, **2415/2415** over the KB.
- Tiers of the 18: T1 ×4 (campbell2024generative, lyons2011perfect, marks2017borel,
  peyre2018comparison), T2 ×8 (adams2017joint, grabowski2022measurable, jungers2017feedback,
  kelner2010electric, lovasz2021flows, mohammadpour2024maximum, schild2018localization, shaul2025flow),
  T3 ×6 (apers2022elfs, kolesov2026electric, kun2021measurable, maksimov2026your, morozov2026learning,
  robertson2024resistance).
- Process: one reader, no parallel agents. **Reading was targeted**: each note's *Read* line names the
  sections. Proofs not needed for a claim were not checked.
- `[D]` items were tested numerically on random symmetric chains: the √ bound and the bounded flow on
  185 chains (4 to 11 states), the logarithmic bound on 1944 chains (4 to 39 states). No violation.
  These test the algebra on finite spaces, not 𝕋².

## What round 6 found

1. **The policy is known.** It is the *electric walk* of kelner2010electric (2009), general start and
   exit laws included, and the sampler of kolesov2026electric (2025). Finite graphs in both.
2. **The formula J = conductance × (potential drop)⁺** is also the kinetic-optimal flux of
   shaul2025flow.
3. **The bound ‖φ‖₂/√(2g) was not found as a statement.** It is Cauchy–Schwarz on the energy and the
   gap, all quoted separately; the constant agrees with the finite d-regular case `[D]`.
4. **A bound logarithmic in M for the same flow** `[D]`: E τ ≤ 1 + 2T + c^T‖φ‖₂/g, by the ℓ¹ argument of
   the electrical-routing literature started from an L² density.
5. **The least length over all policies is a Kantorovich/Beckmann cost** (maksimov2026your, finite
   graphs).
6. **Measure spaces**: lovasz2021flows has the flows, the existence criterion and the walk; a gap gives
   exact bounded-length transport between sets that cover each other (grabowski2022measurable).
7. **Without a gap**: for every ergodic map some bounded density difference has no integrable flow
   (adams2017joint); yet some pairs have bounded flows under translations only (marks2017borel).
8. **(d)**: only the deterministic counterpart was found (jungers2017feedback).

## Not read, or not done

| item | why |
|---|---|
| lawler2009mixing, harsha2008minimizing, goranci2023electrical, sinop2021robust | found by the chain at the end of the round; ℓ^p and latency bounds for electrical routing. First to read in a round 7 |
| adams2022existence, deleu2025generative | archived; abstract and introduction, or a keyword search, only. Not counted as read, not cited as support |
| stanford1994some, Beckmann 1952, Essid–Solomon 2018, Laczkovich | not archived; reached through later papers |
| Kechris–Miller (planner's lead) | not searched beyond the graphing query; the question it was meant for is settled by adams2017joint |
| kolesov2026electric, journal version | only arXiv v1 read; the 2026 journal version may differ |
| Semantic Scholar | rate-limited during the chain |

## Tier changes

None. Two older notes got a mirrored bullet (morozov2025revisiting, brunswic2024theory). Three sentences
of the round-5 synthesis are qualified in the new section, not edited.

## Plan rows

| # | outcome |
|---|---|
| 1 | **answered**: kelner2010electric, schild2018localization, apers2022elfs |
| 2 | **answered for the ingredients** (robertson2024resistance, peyre2018comparison); the combined statement not found |
| 3 | **answered**: kolesov2026electric, shaul2025flow, campbell2024generative |
| 4 | **answered**: lovasz2021flows, grabowski2022measurable, lyons2011perfect, marks2017borel |
| 5 | **answered for one map** (adams2017joint); general amenable families open; kun2021measurable for uniqueness |
| 6 | **nothing found** in point-process or controlled-stopping form |
| 7 | **answered** on finite graphs: maksimov2026your, morozov2026learning |
| 8 | **partly answered**: morozov2025revisiting (round 5) and mohammadpour2024maximum; no reversibility, gap or log M statement |
| 9 | **nothing found** for random walks; jungers2017feedback for the deterministic version |
| 10 | **answered**: not the shortest flow; bounded length is not implied; existence can fail without a gap |
| 11 | done; see below |

## Saturation

Not saturated on electrical routing: 4 of the 15 new chain candidates bear on row 1, and were unknown
to the KB. Near saturation on (c): both decisive papers were already candidates. On (d) the searches are
too few to say.
