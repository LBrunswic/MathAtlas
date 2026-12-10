# sowik2023calculable — Calculable lower bounds on the efficiency of universal sets of quantum gates

Oskar Słowik, Adam Sawicki (two authors on the paper; the round-2 hint's "Słowik–Dulian–Sawicki" does not match the text)
Journal of Physics A: Mathematical and Theoretical 2023 · doi:10.1088/1751-8121/acbd24 · arXiv:2201.11774 · `pdf/sowik2023calculable.pdf` (arXiv v3, 6 Mar 2023; the J. Phys. A version was not compared)

**Tier: T3** — Peer-reviewed (J. Phys. A), and the main theorem is proved from cited inputs. But the "calculable" constants rest on a Solovay–Kitaev constant given only as c_s = d + 2 + O(ε), with the O(ε) dropped in the tables. The α column of Table 1 does not reproduce exactly from the printed formula, and the numerics are uncertified floating point. That is a notable methodological weakness for a paper whose claim is calculability.
**Relevance: 3** — Q3 (it is the closest thing in the KB to a "finite computation ⇒ bound at every scale" theorem, and it shows that what one gets is a polylog-decaying gap_t, never a uniform gap); Q1 (the per-scale norm gap on PU(d) = SO(3) for d = 2); Q2 (no constant for any concrete gate set; its hypothesis fails for EGF's ±π/4 family); Q4 (elementary Hilbert-space lemmas a Lean development could reuse).
**Read:** Full text (§1–§4, Tables 1–2, references).

## Summary
The paper works on G_d = PU(d), with the left regular representation and the averaging operator T_{ν_S} of a finite symmetric gate set S.
- **Notions.** It defines the norm gap gap(S) = 1 − ‖T̃_{ν_S}‖, where T̃ is T_{ν_S} on the mean-zero part, and the gap at scale t, gap_t(S), the same norm restricted to the irreps occurring in (U⊗Ū)^{⊗t}. It notes gap(S) = inf_t gap_t(S).
- **Why scale t.** Varjú's poly-log bound gap_r ≥ c·gap_{r₀}·log^{−A} r has a threshold r₀ that the authors judge to be far beyond any computable scale.
- **Theorem 1.** It replaces Varjú's constants by explicit ones. Bourgain's diameter-to-gap argument is combined with the Solovay–Kitaev theorem and with the ε-net bound of [[oszmaniec2020epsilon]]. Under the extra hypothesis that the squares of every two generator pairs form a universal set, it gives gap_t(S) ≥ α·g_{t0}(S)·log^{−2c}(βt) with c = log 5/log(3/2) ≈ 4.
  - g_{t0}(S) is built from gaps at a fixed scale t0 of subsets of the squared generators.
  - α, β and t0 are given by formulas in (d, ε0) and tabulated for d = 2, 3, 4. For d = 2, t0 runs from 509 (with α ≈ 0) to 4599 (with α ≈ 0.97).
- **Numerics.** A two-week, 1008-core floating-point run on 1000 Haar-random three-gate sets in d = 2 shows the bound is far from tight. The true gap_t is practically constant over t ≤ 1000.

## Key points
- [V] Notion: gap(S) := 1 − ‖T̃_{ν_S}‖_op (norm on the mean-zero part) and gap_t(S) := 1 − ‖T̃_{ν_S,t}‖_op. Also gap(S) = inf_t gap_t(S) (§2, eqs. (42), (43), (45)).
- [V] ‖T̃_{ν_S,t}‖_op = max over non-trivial λ ∈ Λ̃_t of ‖π_λ(ν_S)‖_op: the scale-t gap is a maximum of finitely many block norms (§4, eq. (85)).
- [V] Scale t means the irreps occurring in (U⊗Ū)^{⊗t}. Lemma 2 describes them as non-increasing integer sequences λ with |λ| = 0 and |λ⁺| ≤ t (§2, Lemma 2, eq. (19)).
- [P] For d = 2, G_2 = PU(2) ≅ SO(3). Λ_t is then {(ℓ, −ℓ) : 0 ≤ ℓ ≤ t}, i.e. the SO(3) irreps of degree ℓ ≤ t, of dimension 2ℓ+1. So gap_t(S) is exactly the harmonic truncation at degree t of the KB's Q3. Every degree ℓ occurs once in L²(S²), so on L²₀(S²) the degree-≤t truncation of P has the same norm, 1 − gap_t(S) (reader's derivation from Lemma 2 and (85)).
- [P] Non-symmetric reduction: ‖π(ν̃∗ν)‖ = ‖π(ν)‖² (eq. (50)), hence gap_t(ν̃_S∗ν_S) ≥ gap_t(S) ≥ ½·gap_t(ν̃_S∗ν_S) (eq. (51)). This is the same reduction as [[varju2013random]] §2.1 (§2).
- [P] Convergence: ‖T^ℓ_{ν_S} − T_μ‖_op ≤ (1 − gap(S))^ℓ ≤ e^{−ℓ·gap(S)} (eq. (57)). The full gap gives exponential convergence in operator norm. Theorem 3 then gives ε-nets at word length (dim G_d/gap(S))·log(1/ε) + B (§2–§3).
- [V] The authors' motivation: the full gap is not computable for general S, so one works at a scale (Abstract, §1).
- [V] Varjú's threshold r₀ is judged useless in practice: the authors' "preliminary analysis" says r₀ for SU(2) from the proof is "enormous orders of magnitude larger" than any computable scale. No number is given (§1).
- [V] Theorem 1. Let S = {U_1,…,U_k, U_1^{−1},…,U_k^{−1}} be universal and symmetric, with {U_i², U_j², U_i^{−2}, U_j^{−2}} universal for every i ≠ j. Then gap_t(S) ≥ α·g_{t0}(S)·log^{−2c}(βt), with c = log 5/log(3/2) ≈ 4 and "α and β are known constants" (§1, eq. (4); §4, eqs. (135)–(139)).
- [P] g_{t0}(S) = (1/|S|)·Σ_{m=0}^{|S|/2−2} gap²_{t0}(S²_m), where gap_{t0}(S²_m) is the smallest scale-t0 gap over the subsets of the squared generators with m pairs removed (eqs. (137)–(138)). It is a finite computation: norms of all blocks of degree ≤ t0 for each such subset.
- [P] Proof route (§4): Frobenius–Schur averaging (eq. (93)) gives h with ‖(π(h) − π(h⁻¹))w‖ large. h² is approximated by a word in the squares (Solovay–Kitaev at scale ε_m = 1/(4Ct)). A telescoping triangle inequality along the word gives a single generator square moving w by ≥ b = (…)/ℓ (eqs. (109)–(113)). Then ‖(π(U)+π(U⁻¹))w‖ ≤ 2 − b²/4 for all but one pair (eqs. (86)–(88), (118)–(121)).
- [V] Constants: c_s "is some constant (c_s = d + 2 + O(ε))", and C_b = 9π (§4, eqs. (129), (132)).
- [P] β = 4C/c_s² with C = π/2 equals the tabulated 0.393, 0.251, 0.175 for d = 2, 3, 4 exactly when c_s = d + 2. So the tables drop the O(ε) term (reader's check: 2π/16, 2π/25, 2π/36).
- [P] Reader's reproduction of Table 1.
  - The t0 column for d = 2 (4599, 3544, …, 820, 509), and the endpoints for d = 3 (29199, 1958) and d = 4 (134232, 5195), reproduce exactly from t0 = ⌈5d^{5/2}/ε0·τ(ε0,d)⌉ with τ as in [[oszmaniec2020epsilon]] eq. (6.16) and C_b = 9π.
  - The α column reproduces only approximately (within about 0.03–0.1 decades) under the best reading of the garbled eq. (136) I found.
  - The d = 2, ε0 = 0.14 entry α = 2.62e-04 is off its neighbours' trend by a factor ≈ 1.7 under every reading tried (predicted ≈ 1.5e-04).
- [V] Table 1 (d = 2): ε0 = 0.04, 0.05, …, 0.17 give t0 = 4599, 3544, …, 820, with α = 9.68e-01 at ε0 = 0.04 falling to 6.36e-06 at ε0 = 0.17. The minimal t0 = 509 at ε0 = 1/(d+2) = 0.25 has α ≈ 0. β = 0.393 throughout (§1, Table 1).
- [V] Table 1 (d = 3): t0 from 29199 (α = 7.25e-01) to 1958 (α ≈ 0), β = 0.251. Table 2 (d = 4): t0 from 134232 (α = 8.46e-01) to 5195, β = 0.175 (§1, Tables 1–2).
- [V] Numerics: 1000 Haar-random sets in d = 2 (three gates plus inverses), t0 from 550 to 900, bounds plotted for t ≤ 1000. The run took about two weeks on 1008 CPU cores. The bound is "far from being tight", and the true gap is "practically constant" in t over the inspected range (§1, Fig. 2).
- [V] The extra hypothesis (pairs of squares universal) is said to hold for generic, e.g. Haar-random, gates with probability 1 (§1).
- [P] The hypothesis **fails for EGF's six ±π/4 rotations** about the coordinate axes. Their squares are the π/2 axis rotations, and any two of them generate the finite octahedral group, which is not universal. So Theorem 1 says nothing about that family (reader's derivation).
- [V] Background claims cited, not proved: gap_opt < 1 depends only on |S| (Kesten); algebraic entries imply a gap (Bourgain–Gamburd); LPS give optimal gaps; "some commonly used one-qubit universal sets", citing V-basis, Clifford+T (Selinger), Sarnak's letter and KMM, "turned out to have the optimal spectral gap" (§1).

## Verified quotes
> "Yet, the computation of gap(S) is not possible for general S and in practice one considers spectral gap at a certain scale"

> "Our bounds are explicit in the sense that all parameters can be determined by numerical calculations on existing computers, at least for small d."

> "However it is unclear what is the magnitude of the minimal scale r0 from which the bound (3) holds, even for SU(2). Our preliminary analysis of this bound suggests that the value of r0 for SU(2) resulting from the proof is enormous orders of magnitude larger than the scale for which the numerical calculation of gapr0 (S) is remotely possible."

> "In this paper we exploit Bourgain’s argument for bounding gapr (S) by the diameter of S,"

> "Theorem 1. Let S = {U1 , . . . , Uk , U1−1 , . . . Uk−1 } be a universal symmetric set of d-dimensional quantum gates, such that for any Ui , Uj ∈ S, i 6= j, the set {Ui2 , Uj2 , Ui−2 , Uj−2 } is universal."

> "where c = log(5)/log(3/2) ≈ 4, α and β are known constants and gt0 (S) can be determined by the numerical calculations of gaps at a known scale t0 of certain universal sets that can be derived from S."

> "Our additional assumption on S is satisfied e.g. for generic quantum gates, such as Haar random gates (with probability 1)."

> "This motivates us to define the spectral gap of S as gap(S) := 1 − ||T̃νS ||op ."

> "Similarly, we define spectral gap of S at scale t as gapt (S) := 1 − ||T̃νS ,t ||op ."

> "It is clear that gap(S) = inf gapt (S),"

> "||T̃νS ,t ||op = maxλ∈Λ̃t ||πλ (νS )||op ,"

> "Lemma 2. The set Λt consists precisely of weights indexed by nonincreasing length d integer sequences λ such that |λ| = 0 and |λ+ | ≤ t, where |λ| denotes the sum of entries and λ+ is the subsequence of positive entries."

> "Thus each irrep of Gd appears in rep (U ⊗ U )⊗t for some t."

> "This means that we can obtain a non-trivial lower bound on gapt (S) for any t ≥ t0 ."

> "where c = log(5)/log(3/2) ≈ 4, cs is some constant (cs = d + 2 + O( ... of initial approximation in Solovay-Kitaev algorithm"

> "for Cb = 9π and t0,m ≥ 5d5/2 /"

> "We present the values of t0 up to the ones giving α around 1."

> "t0 4599 3544 2860 2384 2035 1769 1559 1391 1252 1137 1039 955 883 820 509"

> "α 9.68e-01 3.67e-01 1.49e-01 6.29e-02 2.72e-02 1.18e-02 5.15e-03 2.22e-03 9.38e-04 3.85e-04 2.62e-04 5.68e-05 1.99e-05 6.36e-06"

> "β 0.393 0.393 0.393"

> "t0 29199 18353 13170 10166 8219 6861 5864 5103 4504 4022 3625 3295 3014 2775 1958"

> "α 7.25e-01 1.73e-01"

> "β 0.251 0.251"

> "0.01 134232 0.02 61313"

> "α 8.46e-01 1.06e-01"

> "β 0.175 0.175"

> "Table 1: Examples of values of t0 , α and β for d = 2 (left) and d = 3 (right)."

> "Bold font indicates the choice of the smallest possible t0 ."

> "we chose 1000 Haar random sets S for d = 2, each consisting of three gates and their inverses. The computations took approximately two weeks and utilized 1008 CPU cores."

> "This is because the true value of the gap is practically constant for any chosen S in the inspected range of t. From Fig. 2 it is clear that our bound is far from being tight, at least in a tested range."

> "The gap exists, i.e. gap(S) > 0, if and only if 1 belongs to the spectrum σ(TνS ) i.e. it is the accumulation point of σ(TνS )."

> "The value of gap for chosen S, denoted gap(S), lies between 0 (no gap) and some optimal value gapopt < 1, depending only on the number of gates |S| [9]."

> "there are explicit constructions of examples of S with the optimal spectral gap for SU(2) with |S| = p − 1 for p ≡ 1 mod 4 [14, 15]. Finally, some commonly used one-qubit universal sets turned out to have the optimal spectral gap [16, 17, 18, 19]."

> "Note that Theorem 3 cannot be stated in analogous form for the t-averaging operators TνS ,t , since the normalized indicator function (65) does not belong to L2t (Gd ) for any t"

## Methods and evidence
- Data / setting: PU(d) with Haar measure and the left regular representation; finite symmetric gate sets S; the scale filtration by (U⊗Ū)^{⊗t}. Inputs taken as given: the Solovay–Kitaev theorem with a constant c_s; the ε-net bound of [[oszmaniec2020epsilon]] (eqs. (77)–(78)); Szarek's volume constants.
- Baselines: Varjú's Theorem 6 (existential c, r₀, A); Solovay–Kitaev (log^{3+δ} depth); Harrow–Recht–Chuang (log depth from a full gap).
- Evaluation: a proof of Theorem 1. One numerical experiment (Fig. 2, a ratio averaged over 1000 Haar-random sets, d = 2), with no error bars in the text and values shown only graphically.
- Artifacts: none released. No code, no table of computed gaps, no certified or interval arithmetic.

## Limitations and caveats
- **No uniform gap.** Theorem 1 bounds gap_t for each t, but the bound decays like log^{−2c}(βt) with 2c ≈ 7.94. Since gap(S) = inf_t gap_t(S), it gives no lower bound on the full gap. The decay is also much faster than Varjú's log^{−2} for SU(2) and SO(3). It is an explicit-constant, weaker-exponent version of [[varju2013random]] Theorem 6, not a tail bound.
- **The constants are not fully pinned.**
  - c_s is stated as "d + 2 + O(ε)" with no source, and the tables use c_s = d + 2.
  - The bound (120) is described as a "good approximation" for long words, though √(4 − b²) ≤ 2 − b²/4 holds exactly.
  - α does not reproduce exactly from the printed (garbled) eq. (136), and one α entry looks like a typo (see Key points).
  - "α and β are known constants" is therefore a claim about formulas, not about rigorously checked numbers.
- **The input g_{t0}(S) must be a certified lower bound on gaps at scale t0**, i.e. certified upper bounds on every block norm up to degree t0 for each subset of squared generators. The paper only computes it in floating point.
  - For d = 2 at the useful end (α ≈ 1) that is degrees up to t0 = 4599, blocks of size up to 9199, and about (4/3)t0³ ≈ 1.3·10¹¹ matrix entries per subset (reader's estimate). That is far from anything a proof assistant's kernel could check, and heavy even for an external certificate.
- **Applicability to EGF.**
  - The hypothesis on squares fails for the six ±π/4 rotations (octahedral squares).
  - It holds for the symmetrisation {a^{±1}, b^{±1}} of two infinite-order rotations with distinct axes: their squares again have infinite order and distinct axes, and a closed subgroup of SO(3) containing those is SO(3) (reader's argument).
  - EGF's actual two-rotation operator is non-symmetric with ‖P|L²₀‖ = 1, so (51) gives nothing for it.
- **Internal slips.**
  - (84) writes Λ_t as an intersection of the three types where a disjoint union is meant.
  - (20) uses L²₀(G_d) for the *constants* (scale 0), the opposite of the KB's L²₀ (mean-zero functions).
  - The sentence "gap(S) > 0 iff 1 belongs to the spectrum … i.e. it is the accumulation point" is inverted: it should be 1 ∉ σ(T̃). For a norm gap, −1 must be excluded too.
  - "|S| = p − 1" for LPS should be p + 1 (six generators for p = 5, as in [[gamburd1999spectra]] and [[parzanchevski2017super]]).
- Abstract versus body: the abstract claims lower bounds on gap_r(S) and on efficiency, "explicit in the sense that all parameters can be determined by numerical calculations". That matches the theorem's form. The caveats above concern rigour of the constants, not a headline the tables contradict. claims_exceed_evidence = false, with the c_s caveat recorded.

## Relevance to the questions
- **(i) Notion.** Norm gap on the mean-zero part, gap(S) = 1 − ‖T̃‖, and its truncation gap_t(S) = 1 − max_{λ∈Λ̃_t}‖π_λ(ν_S)‖. For d = 2 this is the maximum over SO(3) degrees 1 ≤ ℓ ≤ t (reader's derivation), equal to the truncated norm of EGF's P on L²₀(S²).
  - For symmetric S, P is self-adjoint and the norm equals the spectral radius.
  - Implications stated: gap = inf_t gap_t (block diagonality); gap_t(ν̃∗ν) ≥ gap_t(ν) ≥ ½gap_t(ν̃∗ν); ‖T^ℓ − T_μ‖ ≤ (1 − gap)^ℓ.
  - Nothing on the one-sided notion or the spectral radius for non-symmetric ν.
- **(ii) Constants.**
  - **No constant for any concrete gate set.**
  - The constants α(d, ε0), β(d) and t0(d, ε0) of Theorem 1 are tabulated. For d = 2: t0 = 4599 with α = 9.68e-01, down to t0 = 820 with α = 6.36e-06; β = 0.393; exponent 2c ≈ 7.94. These rest on c_s = d + 2 and on floating-point g_{t0}.
  - The full gap is "not possible" to compute for general S, in the paper's words.
- **(iii) Computation.**
  - Method: floating-point block norms at scale t0 for subsets of squared generators. These feed a closed-form lower bound on gap_t for every t ≥ t0.
  - Side: if the inputs were certified *lower* bounds on gap_{t0}(S²_m), the output would be a certified *lower* bound on gap_t(S), the gap side, at every finite scale. It is never a lower bound on gap(S), since the bound tends to 0 as t → ∞.
  - Uncertified floats can err either way, and the paper certifies nothing.
  - The empirical observation that gap_t is "practically constant" up to t = 1000 for Haar-random sets is evidence for a uniform gap but not a proof. Computing gap_t itself at finite t only gives an *upper* bound on gap(S).
  - Answer to the review's central question: the paper is a "finite computation ⇒ every scale" theorem with a polylog tail, not a "finite computation ⇒ L²₀" theorem.
- **(iv) Lean.**
  - Definitions: `gapAtScale t ν := 1 − max_{1≤ℓ≤t} ‖P_ℓ‖` on the degree-ℓ blocks of L²₀(S²), and `gap ν := 1 − ‖P|L²₀‖`, with the lemma gap = inf_t gapAtScale. That lemma needs the orthogonal block decomposition of L²(S²) into spherical harmonics, which is absent from Mathlib.
  - Mathlib-provable pieces (Hilbert-space and operator-norm facts):
    1. The C*-identity reduction (50)–(51).
    2. ‖(T − T_μ)^ℓ‖ ≤ ‖T − T_μ‖^ℓ with T·T_μ = T_μ (eq. (55)–(57)).
    3. The two elementary lemmas behind Bourgain's argument. (a) For unitary U and unit w, ‖(U + U⁻¹)w‖² = 4 − ‖(U − U⁻¹)w‖². (b) The telescoping bound: if ‖(π(g_1⋯g_ℓ) − 1)w‖ ≥ a then some ‖(π(g_i) − 1)w‖ ≥ a/ℓ.
    Together these give "if every unit vector is moved by ≥ b by some generator square, then the norm is ≤ 1 − b²/(c|S|)", a Kazhdan-constant-type lemma. Compare Lemma 2.4 of [[anshu2026depth]].
  - Named Prop, if wanted: Theorem 1 with exactly its hypotheses (S symmetric; each pair of squared generator pairs universal) and conclusion (∀ t ≥ t0, gap_t(S) ≥ α·g_{t0}(S)·log^{−2c}(βt)), carrying c_s as a parameter. It does not apply to the ±π/4 family and gives no uniform gap, so it is low priority for lean-egf. Its only EGF use would be a band-limited mixing statement: ‖Pⁿf‖ ≤ (1 − gap_t)ⁿ‖f‖ for f of degree ≤ t, a reader's corollary.

## Contradictions and tensions
- **Round-2 re-tier link:** this paper uses [[varju2013random]]'s theorem as its engine, which raised that note from T2 to T1.
- Confirms [[varju2013random]]: Theorem 6's c and r₀ are existential, and the authors judge r₀ for SU(2) "enormous orders of magnitude" beyond computable scales (no number). This paper is the explicit-constant follow-up Varjú's note asked for. It pays with exponent 2c ≈ 7.94 against A = 2, and still gives no uniform version: Varjú's open question stands.
- Confirms the non-symmetric norm reduction of [[varju2013random]] §2.1 (same inequality (51)) and round-1 Q1.2.
- Consistent with [[bourgain2012spectral]] (algebraic entries ⇒ gap, cited as [12, 13]) and with the round-1 consensus that general gap theorems are ineffective.
- [C: vs gamburd1999spectra, parzanchevski2017super] The paper writes the LPS sets as |S| = p − 1. Both round-1 notes give p + 1 generators (six for p = 5, the V-gates). This is a slip here.
- Tension with [[parzanchevski2017super]] on row 2 of the plan. This paper asserts, citing Selinger, Sarnak's letter and Kliuchnikov–Maslov–Mosca, that common one-qubit sets (Clifford+T included) "turned out to have the optimal spectral gap". That is `[S]`, with no constant and no statement of which averaging operator is meant. The round-1 note found that the six-rotation average is not itself a Hecke operator of the Clifford+T arithmetic group.
- Consistent with [[oszmaniec2020epsilon]]: C_b = 9π and the τ(ε,d) threshold come from it. The t0 column reproduces exactly from its eq. (6.16) (reader's check).

## Open questions
- Can c_s be pinned (a Solovay–Kitaev constant with an explicit O(ε) term) and α recomputed, so that Theorem 1 becomes a genuinely checkable inequality?
- Is there any route from the observed plateau of gap_t (constant in t ≤ 1000) to a uniform gap? That is Varjú's open question gap_r ≥ c·gap_{r₀} with explicit c, r₀.
- For SO(3), can the squared-pairs hypothesis be replaced by one the ±π/4 family satisfies, e.g. using the generators themselves rather than their squares? The squares are used only because the Frobenius–Schur average involves h².

## Leads for next round
- term: "gap at scale t" / "t-averaging operator"; "Frobenius–Schur indicator" (used to find a vector moved by h²); "Bourgain's diameter argument"; "efficiency of universal gate sets"; "Haar random gates spectral gap numerics".
- cited: [20] Varjú, Random walks in compact groups (Lemma 5, second part: Bourgain's diameter-to-gap argument); [21] Oszmaniec–Sawicki–Horodecki (IEEE TIT 68(2) 2022, the published version of [[oszmaniec2020epsilon]]); [18] Sarnak, Letter to Aaronson and Pollington on Solovay–Kitaev (2015), the claimed optimal gap for Clifford+T; [17] Selinger, Efficient Clifford+T approximation (QIC 2015); [19] Kliuchnikov–Maslov–Mosca, Practical approximation by Clifford+T (IEEE TC 2016); [16] Bocharov–Gurevich–Svore, V-basis; [23] Sawicki–Mattioli–Zimborás, How to check universality of quantum gates? (arXiv 2111.03862); [22] Szarek, Metric entropy of homogeneous spaces (volume constants).
- author: Adam Sawicki and Oskar Słowik (CFT PAN Warsaw), for later work on computing gap_t, possibly "sowik2026quantum" in the chain; Michał Oszmaniec.
- next round: search "Sawicki spectral gap SU(2) numerical" and "Słowik spectral gap" for any follow-up that certifies g_{t0} or pins c_s; and Sarnak's 2015 letter (anon2015letter) for the Clifford+T optimal-gap claim.
