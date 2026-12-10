# Round 1 plan — map the field

Review commissioned by DEC-298 (3) and DEC-299 (the author, 2026-12-09): a spectral-gap estimator
for generator families of *Ergodic Generative Flows*, as Lean code in `lean-egf`, planned from this
review. The setting: p measurable maps Φ_i of a probability space (X, λ), weights α_i, the Markov
operator P f = Σ α_i f∘Φ_i on L²₀(λ). Families of record: affine maps of T^d (S, T ∈ SL₂(ℤ) with
translations), translation-only families, rotations of S², translations of ℝ².

What `lean-egf` already has, and so what the review must disambiguate: `EGF.HasBGSpectralGap`
(one-sided ⟨Pf,f⟩ ≤ c‖f‖²), Bourgain–Gamburd's SU(d) Theorem 1 and Bekka–Guivarc'h's Theorem 5 as
named Props, the S² gap at d = 3 via SU(2) → SO(3). Correction C-30 needs spectral radius < 1 on
L²₀, which the one-sided bound does not give.

Budget: 20 papers read in round 1; screening covers many more. Searches run sequentially
(OpenAlex primary, arXiv for preprints, Semantic Scholar as cross-check), plus WebSearch per
question for recent work and venue pages.

| # | query | source | question | why |
|---|---|---|---|---|
| 1 | spectral gap affine actions on tori / nilmanifolds | openalex, arxiv | Q2 | Bekka–Guivarc'h, Furman–Shalom: the tori families of record |
| 2 | spectral gap SU(d) Bourgain Gamburd / random walks compact Lie groups | openalex, arxiv | Q2 | the S² route lean-egf already uses; Benoist–de Saxcé |
| 3 | Banach–Ruziewicz problem invariant means sphere rotations | openalex | Q2 | Drinfeld, Margulis, Sullivan: the origin of the S² gap |
| 4 | Ramanujan points on the sphere / Hecke operators on S² (Lubotzky–Phillips–Sarnak) | openalex | Q2, Q3 | optimal explicit constants for rotations |
| 5 | strong ergodicity amenable group action no spectral gap (Schmidt, Connes–Weiss, Jones–Schmidt) | openalex | Q1, Q2 | obstructions; the notion of almost-invariant vectors |
| 6 | Kesten symmetric random walks spectral radius amenability | openalex | Q1, Q2 | Kesten's bound; the lower bound on the spectral radius |
| 7 | relative property (T) SL2(Z) ⋉ Z² explicit Kazhdan constant (Burger, Shalom, Kassabov) | openalex, arxiv | Q2 | explicit constants for the torus families |
| 8 | spectral gap of non-reversible Markov operator, spectral radius vs norm, L² convergence | openalex, arxiv | Q1 | the C-30 question: one-sided vs norm vs radius for non-self-adjoint P |
| 9 | sums of squares group ring property (T) computer proof (Ozawa, Netzer–Thom, Kaluba–Nowak) | arxiv, openalex | Q3 | certified Kazhdan constants by semidefinite programming |
| 10 | spectral gap computation spherical harmonics rotations numerical (Gamburd–Jakobson–Sarnak) | openalex, arxiv | Q3 | harmonic truncation on S² |
| 11 | rigorous numerics validated eigenvalue bounds / interval arithmetic transfer operator | openalex, arxiv | Q3 | certified bounds for finite blocks |
| 12 | formalization: Lean Mathlib Fourier / spectral theory / interval arithmetic / SOS certificates | arxiv, web | Q4 | what the provers already have |
| 13 | survey: spectral gap group actions / expanders and property (T) | openalex | Q1–Q2 | surveys for round 2's snowballing |
| 14 | adversarial: no spectral gap for finitely many rotations, Liouville / Diophantine counterexample; spectral gap fails, non-normal operator pseudospectrum | openalex, arxiv | Q1, Q2 | evidence against the expected "gap ⇒ exponential mixing" route |
| 15 | translations of ℝ² / non-compact: random walks on ℝ^d, local limit theorem, no L² spectral gap | openalex, web | Q2 | the ℝ² family of record |

The paper's own spectral-gap bibliography (`kontoyiannis2012geometric`, `guivarc2016spectral`,
`marrakchi2018strongly`, `bekka2020spectral`, cited at v2 l.763) is a seed: those works enter
through `KB search` like any other.
