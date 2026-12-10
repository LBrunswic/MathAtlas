# solovyev2013formal — Formal Verification of Nonlinear Inequalities with Taylor Interval Approximations

Alexey Solovyev, Thomas C. Hales
NASA Formal Methods (NFM 2013), Lecture Notes in Computer Science, 2013 · doi:10.1007/978-3-642-38088-4_26 · arXiv:1301.1702 (v1, 8 Jan 2013, read) · `pdf/solovyev2013formal.pdf`

**Tier: T2** — peer-reviewed (LNCS proceedings). The tool is the Flyspeck nonlinear-inequality verifier, and [[martindorel2016reflexive]] uses it as a baseline ("HOL Light/Taylor"). The formal procedure is only sketched here and deferred to Solovyev's thesis [3]. The evaluation covers 130 of 985 Flyspeck inequalities, chosen because they are simple. Not T1 for those two reasons.
**Relevance: 2** — Q4 (what a verified interval/floating-point layer inside a proof assistant costs, and how its number representation was engineered); Q3 (an untrusted search emitting a certificate that the prover replays, with strict inequalities only). It does not touch matrices or spectral gaps.
**Read:** full text of the arXiv v1 (15 pages); the published LNCS version was not compared.

## Summary
The paper presents a HOL Light procedure that proves strict inequalities f(x) < 0 for multivariate polynomial and non-polynomial f (with sqrt, arctan, arccos, π) on rectangular domains. It is the Flyspeck tool for the roughly 1000 nonlinear inequalities of the Kepler proof. An untrusted OCaml port of Hales's C++ verifier searches a subdivision of the box. On each sub-box it uses direct interval evaluation or a second-order Taylor interval bound (with monotonicity and convexity shortcuts), and records the result as a tree-shaped "solution certificate". HOL Light then replays the certificate formally. The formal side needed:
- the theory of partial derivatives and the multivariate Taylor formula with second-order remainder;
- an efficient formal arithmetic: natural numbers in an arbitrary fixed base (200 in the tests), and formal floating-point numbers with fixed mantissa precision whose every operation yields an inequality theorem bounding the real result from above or below;
- interval arithmetic on those floats, with caching.

An informal twin finds the minimal precision per certificate node ("adaptive precision"). The formal procedure is about 2000–4000 times slower than the C++ program, which the authors extrapolate to more than 4 years for all Flyspeck inequalities on one machine.

## Key points
- [V] Method: interval arithmetic with Taylor approximations, in HOL Light, for multivariate polynomial and non-polynomial inequalities on rectangular domains (Abstract).
- [V] Formalized prerequisites: partial derivatives, equality of mixed partials, and the multivariate Taylor formula with second-order error term (§3).
- [V] **Number representation**: formal natural-number arithmetic "works with numerals in an arbitrary fixed base". It improves standard HOL Light naturals by a factor log₂ b for linear operations and (log₂ b)² for quadratic ones. Reals are approximated by floating-point numbers of fixed mantissa precision, set by an informal parameter (§3).
- [V] **Every formal float operation yields an inequality theorem**: "All formal floating-point operations yield inequality theorems which approximate real results from above or below." Interval arithmetic is built on these formal floats, and all basic operations are cached (§3).
- [V] Tests used base 200 for the arithmetic, on an Intel Core i5 2.67 GHz in VirtualBox, OCaml 3.09.3 (§5).
- [V] **Skeptical architecture**: the informal OCaml search returns "a solution certificate", a tree encoding the subdivision and the verification steps (pass, monotonicity, convexity, glue). HOL Light replays it. Certificates with `Result_pass_mono` nodes are first transformed into a list of sub-certificates with references (§2.2, §3).
- [V] **Adaptive precision**: an informal re-implementation of the same arithmetic, "much simpler (because it does not prove anything) and faster", searches for the smallest precision per certificate node. The formal run then uses those precisions (§4.1).
- [V] Strict inequalities only: "The inequality must be a strict inequality (< or >)." (§5.1)
- [V] Interval arithmetic alone suffers from the dependency problem (f(x) = x − x on [0, 1] needs subdivision). Taylor bounds fix this (§2.1).
- [V] Overhead: "about 3000 times slower" than the C++ program (Abstract). In §5.3: "about 2000–4000 times slower".
  - "more than 4 years" for all Flyspeck inequalities on one computer, against about 9 hours informally (§1).
  - §5.3 gives "about 10 hours" for the C++ program on all 985 inequalities.
  - [P] The ratios computed from Table 3's formal and informal columns (3854/1.134, 10451/3.944, 28705/8.423, 16688/7.274) lie between about 2300 and 3400, consistent with the 2000–4000 range.
- [V] Coverage: "we have verified 130 inequalities" (§1). The Abstract says "more than 100". These are "several simple Flyspeck inequalities" (§1).
- [V] Flyspeck scale: 985 nonlinear inequalities. The C++ program verifies all of them in about 10 hours; 683 take under 10 s and 911 under 100 s informally (§5.3).
- [V] Polynomial benchmarks (Table 1, read by column [P]): total times 26.33, 8.06, 7.01, 17.30 s for schwefel, caprasse, magnetism (7 variables), heart (8 variables). Formal-only times 19.15, 1.29, 1.35, 1.28 s. PVS Bernstein totals 10.23, 11.44, 160.44, 79.68 s. "faster than the Bernstein polynomial procedure in PVS for most cases", but not all (§5.2).
- [V] Hardest reported case (Table 2, read by column [P]): inequality 3318775219 took 17091 s in total (15226 s formal) against 8.000 s informally. 5490182221 took 1726 s (1533 s formal) against 0.375 s (§5.3).
- [V] Prior formal interval work: a PVS tool with the same technique is univariate only (§1).

## Verified quotes
> "Our verification method is based on interval arithmetic with Taylor approximations." — §Abstract

> "Our tool is implemented in the HOL Light proof assistant and it is capable to verify multivariate nonlinear polynomial and non-polynomial inequalities on rectangular domains." — §Abstract

> "One of the main features of our work is an efficient implementation of the verification procedure which can prove non-trivial high-dimensional inequalities in several seconds." — §Abstract

> "We successfully tested our method on more than 100 Flyspeck inequalities and estimated that the formal verification procedure is about 3000 times slower than an informal verification method implemented in C++." — §Abstract

> "(we have verified 130 inequalities)" — §1

> "With this estimate, it will take more than 4 years to verify all Flyspeck nonlinear" — §1

> "inequalities formally on a single computer (the informal procedure requires about 9 hours)." — §1

> "There exists a tool in the PVS proof assistant which uses the same technique as our tool (interval arithmetic with Taylor approximations) [19] but this tool works only with univariate functions." — §1

> "Interval arithmetic works for any continuous function (at least in theory where numerical errors are not considered) but it is not very efficient in general. This is due to the dependency problem when even a simple function could require a lot of subdivisions in order to get the result on the full domain." — §2.1

> "We have modified the OCaml informal verification procedure such that it returns a partition of the original domain in a special tree-like structure which also contains all necessary information about verification steps for each subdomain." — §2.2

> "We call this structure a solution certificate for a given nonlinear inequality." — §2.2

> "We formalized all other important results including the theory of partial derivatives, the equality of second-order mixed partial derivatives, the multivariate Taylor formula with the second-order error term." — §3

> "We implemented efficient procedures for working with natural numbers and real numbers in HOL Light. Our implementation of formal natural number arithmetic works with numerals in an arbitrary fixed base." — §3

> "Our implementation improves the performance of standard HOL Light arithmetic operations with natural numbers by the factor log2 b (where b is a fixed base constant) for linear operations (in the size of input arguments) and by the factor (log2 b)2 for quadratic operations." — §3

> "We approximate real numbers with floating-point numbers which have fixed precision of the mantissa. This precision is controlled by an informal parameter which specifies the maximal number of digits in results of formal floating-point operations. All formal floating-point operations yield inequality theorems which approximate real results from above or below." — §3

> "Formal verification procedures are based on our implementation of interval arithmetic which works with formal floating-point numbers. We also cache results of all basic arithmetic operations to improve the performance of formal computations." — §3

> "This informal implementation is much simpler (because it does not prove anything) and faster (since it does not prove anything and all basic arithmetic is done by native machine arithmetic)." — §4.1

> "It finds out the smallest value of the precision parameter for each certificate node such that the verification result is correct." — §4.1

> "This adaptive precision technique increases the performance of formal arithmetic computations." — §4.1

> "All tests were performed on Intel Core i5, 2.67GHz running Ubuntu 9.10 inside Virtual Box 4.2.0 on a Windows 7 host; the Ocaml version was 3.09.3; the base of arithmetic was 200." — §5

> "The inequality must be a strict inequality (< or >)." — §5.1

> "The verification function returns a HOL Light theorem and a record with some verification information which includes verification time." — §5.1

> "The column total time contains total verification time, the column formal contains time of the formal verification only." — §5.2

> "The formal verification excludes all preliminary processes: computations of partial derivatives, search of solution certificates, adaptive precision search procedures." — §5.2

> "Test results show that our procedure is faster than the Bernstein polynomial procedure in PVS for most cases. On the other hand, there still exist cases where our tool is slower." — §5.2

> "26.33 8.06 7.01 17.30" — §5.2, Table 1, total time column

> "19.15 1.29 1.35 1.28" — §5.2, Table 1, formal column

> "10.23 11.44 160.44 79.68" — §5.2, Table 1, total PVS column

> "The Flyspeck project contains 985 nonlinear inequalities. The informal verification program written in C++ can verify all these inequalities in about 10 hours." — §5.3

> "Most inequalities (683) can be informally verified in less than 10 seconds. Almost all inequalities (911) can be informally verified in less than 100 seconds." — §5.3

> "431 1726 17091" — §5.3, Table 2, total time column, last three rows

> "387 1533 15226" — §5.3, Table 2, formal column, last three rows

> "0.070 0.375 8.000" — §5.3, Table 2, informal column, last three rows

> "Test results show that our formal verification procedure is about 2000–4000 times slower than the informal verification program." — §5.3

> "3854 10451 28705 16688" — §5.3, Table 3, formal column

> "1.134 3.944 8.423 7.274" — §5.3, Table 3, informal column

## Methods and evidence
- Data / setting: HOL Light with Harrison's Euclidean-space library. Untrusted OCaml search (a port of Hales's C++ verifier). Inequalities in sqrt, arctan, arccos, π on boxes. Benchmarks: four polynomial problems from Muñoz–Narkawicz (PVS Bernstein) and a selection of simple Flyspeck inequalities, including all those that are informally verifiable within 1 s and contain no disjunctions (Table 3).
- Baselines: the PVS Bernstein-polynomial procedure (Table 1); the informal C++ program (Tables 2–3).
- Evaluation: single wall-clock timings, no variance reported, in a virtual machine. Formal time is reported separately from total time, which also includes derivative computation, certificate search and adaptive-precision search.
- Artifacts: the tool is part of the Flyspeck repository and has a user manual [2] (code.google.com URLs from 2012–13; not checked here).

## Limitations and caveats
- The formal procedure and its correctness theorems are only sketched ("A description of our formal verification procedure is technical and it can be found in [3]"). The soundness argument cannot be checked from this paper alone.
- Coverage is partial and biased toward easy cases: 130 "simple" inequalities out of 985. The 3000× figure is an extrapolation used to estimate more than 4 years.
- Small internal inconsistencies: about 9 hours (§1) against about 10 hours (§5.3) for the C++ run; "more than 100" (Abstract) against 130 (§1); 3000× (Abstract) against 2000–4000× (§5.3). None changes the conclusion.
- Abstract versus body: "can prove non-trivial high-dimensional inequalities in several seconds" holds for the polynomial benchmarks (magnetism: 7.01 s total) but not for the harder Flyspeck cases (Table 2: up to 17091 s). The abstract says "can", which is accurate for some cases. Not flagged as an overclaim.
- Not about matrices: the tool proves scalar inequalities on boxes. Using it for spectral gaps is the reader's extrapolation.
- I read the arXiv v1 preprint; the LNCS text may differ.

## Relevance to the questions
- **(i) Notion.** None.
- **(ii) Constants.** None for spectral gaps. The method's own numbers are the overhead (2000–4000× against native C++) and the arithmetic base (200).
- **(iii) Computation.** Verified interval and Taylor-interval arithmetic with branch-and-bound, replaying an untrusted certificate tree.
  - **Side:** it certifies a strict upper bound sup_D f < 0 on a box, a one-sided enclosure.
  - For a spectral-gap estimator this matters only for *scalar* side conditions over a continuous parameter. Examples: an analytic tail bound as a function of degree ℓ or of a rotation angle; a weighted (Gabber–Galil-type) pointwise inequality over a continuous parameter; enclosures of irrational matrix entries (√2/2, cos θ).
  - It does not certify PSD of a matrix; for that see [[jeong2026formalizing]] and [[martindorel2016reflexive]] (reader's assessment).
- **(iv) Lean.** Lessons, not reusable code.
  - (a) The bottleneck is the verified number representation. The authors had to build base-b numerals and formal floats whose every operation emits a bound theorem. Lean's analogue would be dyadic or rational endpoints evaluated by `decide +kernel` or by `norm_num` extensions. Mathlib has only `NonemptyInterval` with exact arithmetic and no tactic support (inventory §5).
  - (b) The certificate-replay architecture (untrusted search, tree certificate, formal replay) is the same skeptical design as [[jeong2026formalizing]] and [[martindorel2016reflexive]].
  - (c) Adaptive precision, chosen informally and replayed formally, is a cheap and sound optimisation, because precision only affects whether the replay succeeds, never soundness.
  - (d) Only strict inequalities: a spectral bound must be certified with slack, c > λ_max + margin.
  - (e) Budget: a 2000–4000× overhead means anything taking more than seconds natively is out of reach in-kernel. Keep the formal part to finite exact checks, and keep transcendental enclosures few and low-dimensional.
  - Reader's remark, not from the paper: exact rational arithmetic suffices for the ±π/4 sphere family if computation is done in ℚ(√2). Verified interval arithmetic would be needed only for transcendental entries (irrational translations, generic rotation angles) or for analytic tail bounds.

## Contradictions and tensions
- **Consistent with [[martindorel2016reflexive]]**, which benchmarks against this tool ("HOL Light/Taylor (Solovyev–Hales)") and likewise proves only inequalities with a margin. Both locate their overhead in emulated arithmetic. Martin-Dorel–Roux report 10–50× over an OCaml checker; Solovyev–Hales report 2000–4000× over a C++ search-and-verify program. The baselines differ, so the factors are not comparable and do not contradict each other.
- **Tension with [[jeong2026formalizing]] over the number representation.** Solovyev–Hales needed formal floats because their functions are transcendental and the domains continuous. Jeong et al. need only exact rationals, because their matrices are rational. For a spectral-gap estimator the deciding question is whether block entries can be kept in an exact field: ℚ for linear torus families without translations, ℚ(√2) for the π/4 rotations.
- No round-1 note makes a claim about verified Taylor-interval methods, so there is nothing to confirm or contradict beyond the above.

## Open questions
- Does Lean 4 have a verified interval/float library with tactic support (girving/interval, listed as anon2024interval in the round-2 plan, is unread), and what is its overhead against native code?
- Was the full Flyspeck inequality verification eventually completed with this tool, and at what final cost? This would come from the formal Kepler proof (Hales et al. 2017, Forum Math. Pi), not read here.

## Leads for next round
- term: Taylor interval approximation; solution certificate (branch-and-bound tree replay); adaptive precision; formal floating-point with bound theorems; dependency problem; Bernstein polynomial verification; MetiTarski.
- cited: [3] A. Solovyev, *Formal Computations and Methods*, PhD thesis, Pittsburgh 2012 (the formal procedure itself); [2] Solovyev, tool manual (FormalVerifier.pdf); [16] Muñoz–Narkawicz, Bernstein polynomials in PVS (JAR 2012/13); [19] Daumas–Lester–Muñoz, "Verified real number calculations: a library for interval arithmetic" (IEEE TC 2009); [17] Zumkeller, formal global optimisation with Taylor models (IJCAR 2006); [12] Harrison 2007, SOS in HOL Light; [13, 14] MetiTarski. Outside this paper: the formal Kepler proof, Hales et al., Forum Math. Pi 5 (2017), cited as [15] in [[jeong2026formalizing]].
- author: Alexey Solovyev, Thomas Hales; César Muñoz, Anthony Narkawicz (PVS interval/Bernstein); Roland Zumkeller.
