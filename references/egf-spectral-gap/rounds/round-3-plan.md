# Round 3 plan — a short targeted round

`round-2-summary.md` judged round 2 unsaturated:
- the chain overlap was 57%;
- 3 of 15 inclusions changed a round-1 conclusion;
- the first explicit constants for the families of record came in.

Round 3 follows only the leads that change what the Lean plan can certify. Budget: about 7 papers,
tagged `r3#n`.

| # | derived from (key point / lead, with key) | strategy | query or seeds | what would change our view |
|---|---|---|---|---|
| 1 | pardo2018cone's upper bound is a "Gabber–Galil / Nagnibeda certificate", re-checked in exact rationals; bekka2016spectral and pardo2018cone notes point at Nagnibeda and Gouëzel | named-work + terminology | Nagnibeda, spectral radius upper bound, surface groups; Gouëzel, numerical lower bound, spectral radius, surface groups | a general certificate format (positive potential / Schur test on a Cayley graph) for **upper** bounds on ‖λ_Γ(μ)‖, and certified **lower** bounds; hence a Lean-checkable two-sided certificate for the torus families |
| 2 | Q1: non-normal operators, norm vs radius (parzanchevski2017super §5.1, evra2022ramanujan normality; leads in both notes) | named-work | Lubetzky–Lubotzky–Parzanchevski, random walks on Ramanujan complexes and digraphs | a general theorem on ‖Pⁿ‖ vs r(P)ⁿ (cutoff / polynomial prefactor) for non-normal averaging operators, i.e. what a radius certificate buys quantitatively |
| 3 | Q3: rigorous Koopman spectra of deterministic maps (hsu2019mixing note lead: Ulam, EDMD, ResDMD) | terminology | Colbrook–Townsend rigorous data-driven Koopman spectra; ResDMD | a computational method with error bounds that applies to Koopman operators of measure-preserving maps, and on which side it bounds |
| 4 | The ±π/4 group structure rests on a T5 letter (anon2015letter) | contradiction/source repair | Kliuchnikov–Maslov–Mosca exact synthesis Clifford+T; Radin–Sadun subgroups of SO(3) | a resolvable, peer-reviewed source that Clifford+T = the unitaries over ℤ[1/√2, i], or that the π/4 axis rotations generate SO₃(ℤ[1/√2]) |
| 5 | Kazhdan constant ↔ gap conversions with three normalisations in the KB (kassabov2005kazhdan, anshu2026depth notes) | named-work | Pak–Żuk, On Kazhdan constants and mixing of random walks | the standard conversion K ⇒ gap (and back) with exact constants, for the Lean bridge lemma |
| 6 | d ≥ 3 tori: certified constants for SL_n(ℤ) beyond n = 3–5 (kaluba2018certifying, kassabov2005kazhdan notes) | named-work | kaluba2018property (Kaluba–Kielak–Nowak) | a certified Laplacian gap for SL_n(ℤ), n ≥ 3, usable as a cited Prop for EGF tori of dimension d ≥ 3 |
