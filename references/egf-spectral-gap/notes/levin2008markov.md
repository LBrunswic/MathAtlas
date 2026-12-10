# levin2008markov — Markov Chains and Mixing Times

David A. Levin, Yuval Peres, with contributions by Elizabeth L. Wilmer
American Mathematical Society (book) 2008 · doi:10.1090/mbk/058 · `pdf/levin2008markov.pdf` — **the KB record is the first edition (AMS 2008); the archived text is the second edition** (Levin–Peres, with Wilmer, AMS 2017, open copy https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf). All locators below are second-edition numbers. Chapter 24 and the ℓ^p material of §4.7 exist only in the second edition (its preface).

**Tier: T1** — the standard graduate text on mixing times (AMS; 2351 citations), with complete proofs; every result used here is classical and reproduced elsewhere (Lovász–Winkler, Aldous, Peres–Sousi, Montenegro–Tetali). Caveat: finite state spaces throughout, and most spectral results assume reversibility.
**Relevance: 3** — Q9: it sources, verbatim and for finite chains, the conservation equation of a stopping rule (Lemma 10.5), mean-optimality through halting states (Thm 24.14), the stationary-time bound on Cesàro mixing that needs no reversibility (Thm 6.19), and the non-reversible gap between the mean of an optimal stationary time and the mixing time (Example 24.20). It does **not** state Fill's non-reversible bound. Q10: Chebyshev and León–Perron sample sizes for reversible chains.
**Read:** Ch. 4 (§4.4–4.7 and notes), Ch. 6 (§6.2–6.7 and notes), Ch. 10 (§10.2, Lemma 10.5, §10.7), Ch. 12 (all, with notes and the solution of Ex. 12.4), §17.4 (statement), Ch. 24 (all, with notes); §5.3.5 and the Ch. 7 notes for the non-reversible items; grep of the whole text for "nonreversible", "reversibiliz", "Fill", "warm".

## Summary
A textbook on the quantitative convergence of finite Markov chains. Distances are total variation, ℓ^p(π) distances of the density P^t(x,·)/π, and separation. Spectral methods (Ch. 12) rest on the orthonormal eigenbasis of a reversible chain. They give the relaxation time t_rel = 1/γ⋆, the bound t_mix(ε) ≤ t_rel log(1/(επ_min)), its eigenvalue lower bound (valid for any chain), the ℓ² identity, and Chebyshev/León–Perron sample sizes for time averages. Stopping-time methods (Ch. 6, 10, 24) supply the pieces that bear on EGF's sampler. A stopping rule from µ to ν has an occupation measure ρ with ρP = ρ − µ + ν (Lemma 10.5), the exit-frequency conservation equation. Among stationary rules, one with a halting state has minimal mean length (Thm 24.14, after Lovász–Winkler). The mean of any stationary time bounds the Cesàro mixing time, without reversibility (Thm 6.19). For reversible chains t_stop ≍ t_mix, but for non-reversible chains t_stop can exceed t_mix by an unbounded factor (Example 24.20). The non-reversible spectral content is only the asymptotic d(t)^{1/t} → λ⋆ (notes to Ch. 12); Fill (1991) is cited once, without its bound.

## Key points
- [V] Edition: the archived text is the second edition. Chapter 24, which relates mixing and hitting parameters to stationary stopping times, is new there, and Chapter 4 gained an introduction to ℓ^p mixing (front matter; preface to the second edition).
- [V] ℓ^p setting: q_t(x, y) := P^t(x, y)/π(y), d^{(p)}(t) := max_x ‖q_t(x,·) − 1‖_p. The chain 2d(t) = d^{(1)}(t) ≤ d^{(2)}(t) ≤ d^{(∞)}(t) holds for any chain (4.37). Submultiplicativity d^{(p)}(s+t) ≤ d^{(1)}(s)d^{(p)}(t) is Lemma 4.18 (§4.7 and Ch. 4 notes). The ℓ² distance is "particularly convenient in the reversible case" (§4.7). All are worst-case over **point** starts.
- [V] Definitions (§12.2): λ⋆ = max{|λ| : λ eigenvalue, λ ≠ 1}, absolute spectral gap γ⋆ = 1 − λ⋆; for reversible chains γ = 1 − λ₂; t_rel = 1/γ⋆ is defined for reversible chains only. If P is not reversible, eigenvalues and eigenfunctions may not be real (§12.1).
- [V] (12.8) Var_π(P^t f) ≤ (1 − γ⋆)^{2t} Var_π(f) is stated in the reversible paragraph. Exercise 12.4 restates it with no hypothesis, but the book's solution uses the orthonormal eigenbasis of the reversible case (Appendix D, sol. 12.4). For non-reversible P it fails: an eigenvalue modulus does not bound the one-step L² norm (see Contradictions).
- [P] Theorem 12.4 (reversible, irreducible, finite): t_mix(ε) ≤ ⌈t_rel(½ log(1/π_min) + log(1/(2ε)))⌉ ≤ t_rel log(1/(επ_min)) and t_mix^{(∞)}(ε) ≤ ⌈t_rel log(1/(επ_min))⌉. The displays are garbled; the hypotheses are verbatim. The proof needs π_min > 0 (§12.2).
- [V] Theorem 12.5 (**any** irreducible aperiodic chain, eigenvalue λ ≠ 1): |λ|^t ≤ 2d(t), whence t_mix(ε) ≥ (1/(1 − |λ|) − 1) log(1/(2ε)); for reversible chains t_mix(ε) ≥ (t_rel − 1) log(1/(2ε)). The mixing-time formula is [P] (garbled); the proof tests the eigenfunction against P^t(x,·) − π with ‖f‖_∞, a **point** start (§12.2).
- [V] Notes to Ch. 12: "Even for nonreversible chains", d(t)^{1/t} → λ⋆ (12.37), by Gelfand's formula applied to P − Π, which has the eigenvalues of P except 1. This is the only non-reversible spectral rate in the book, and it is asymptotic. Jerison (2013) is cited for the absolute gap of non-reversible chains (Ch. 12 notes).
- [P] Lemma 12.18 (reversible): 4‖P^t(x,·) − π‖²_TV ≤ ‖P^t(x,·)/π − 1‖²₂ = Σ_{j≥2} f_j(x)²λ_j^{2t}. The ℓ² bound is from a point start; no version with a general initial law µ or warm start appears anywhere in the text (grep for "warm", "χ2", "chi"; §12.6).
- [V] Fill (1991) is cited once, in the notes to Ch. 7, about lower bounds via the bottleneck ratio. The multiplicative reversibilization PP* and Fill's bound do not appear in the book (Ch. 7 notes; grep).
- [V] Theorem 17.10 (lazy, irreducible, **not** necessarily reversible): t_mix(ε) ≤ t_mix^{(∞)}(ε) ≤ (2/Φ⋆²) log(1/(επ_min)), proved by evolving sets (Morris–Peres 2005). The constant is [P] (garbled display) (§17.4).
- [V] Lemma 10.5: if τ is a stopping time with P_µ{τ < ∞} = 1 and P_µ{X_τ ∈ ·} = ν, then the occupation measure ρ(x) := E_µ Σ_{t<τ} 1{X_t = x} satisfies **ρP = ρ − µ + ν**. Its proof copies Prop. 1.14 (Exercise 10.1) (§10.3). This is EGF's flow-matching equation F_init + F_out π = F_term + F_out with F_out = ρ, F_init = µ, F_term = ν.
- [P] E_µ τ = Σ_x ρ(x), the total mass of ρ. It is used in the proof of Thm 24.14 (display garbled). With the book's convention (visits at times 0, …, τ − 1) this is EGF Theorem 2.1's E τ = F_out(S)/F_init(S), up to EGF's "+1" counting convention (§24.3).
- [V] Theorem 24.14 (Lovász–Winkler 1995b): for any start µ on an irreducible chain, a stationary time (X_τ ∼ π) that has a **halting state** z (P_µ{τ ≤ τ_z} = 1) is mean-optimal among all stopping times with X_σ ∼ π. Proof: two such rules have occupation measures ψ, ϕ with (ϕ − ψ) = (ϕ − ψ)P. The kernel of P − I is one-dimensional, so ϕ − ψ = απ. ψ(z) = 0 forces α ≥ 0, hence ϕ ≥ ψ and E_µσ ≥ E_µτ (§24.3). The converse (every mean-optimal stationary time has a halting state) is Lovász–Winkler's, cited in the Ch. 24 notes.
- [V] Definition (24.1): t_stop = max_x inf{E_x τ : τ a stopping time with P_x{X_τ ∈ ·} = π}, allowing filtrations larger than the natural one, i.e. randomised rules (§24.1).
- [V] Theorem 6.19 (Lovász–Winkler 1998), **no reversibility or laziness**: if τ is a stationary time, then t_Ces(1/4) ≤ 4 max_x E_x τ + 1. The proof shows t‖ν_x^t − π‖_TV ≤ Σ_{ℓ≤t} P_x{τ ≥ ℓ} ≤ E_x τ for every t, with ν_x^t = (1/t)Σ_{s=1}^t P^s(x,·) (§6.6). The intermediate inequality is [P] (garbled display); the use of "τ + s is again stationary" is verbatim.
- [V] Remark 6.20: τ = hitting time of a π-distributed independent target is stationary, so t_Ces(1/4) ≤ 4t_hit + 1 (§6.6).
- [V] Proposition 24.4: t_G ≤ 4t_stop + 1 "for all chains" (geometric mixing time). Lemma 24.7: t_stop ≤ 8t_mix for reversible chains. Proposition 24.8: t_stop ≤ 8t_G and t_stop ≤ 4(t_Ces + 1) for reversible chains. These "fail for non-reversible chains, see Example 24.20" (§24.2). t_G ≍ t_Ces holds for all chains (Remark 24.11, Ex. 24.4).
- [V] Example 24.20 (the greasy ladder): non-reversible, upward skip-free, on {1, …, n}. t_mix is of order 1, while E_1(τ_i) = 2^i − 2 and t_stop = E_1(τ_π) = n/(1 − 2^{−n}) − 2. The exponent and t_stop formula are [P] (garbled). "For a non-reversible chain t_stop can be much bigger than t_mix" (§24.6).
- [V] Example 24.2 (biased walk on the n-cycle): t_mix ≍ n², but t_stop = O(n), so t_Ces ≍ t_G ≍ t_stop ≍ n: "averaging over the first t steps may approximate π faster than using the state of the chain at time t" (§24.1).
- [V] Example 24.15: on the triangle the optimal stationary time is 0 w.p. 1/3 and 1 w.p. 2/3, so E τ = 2/3. No strong stationary time can equal 0 with positive probability. Optimal randomised rules beat strong stationary times (§24.3).
- [V] Proposition 24.23: for an irreducible P and any **positive** eigenvalue λ, 1 − λ ≥ 1/(t_G + 1); for reversible lazy chains t_rel ≤ t_G + 1 (§24.8).
- [V] Proposition 10.26 (finite irreducible aperiodic, **no reversibility**): π(x)E_π(τ_x) = Σ_{t≥0}[P^t(x,x) − π(x)], a diagonal entry of the Green/fundamental operator Σ(P^t − Π) (§10.7). Lemma 12.17 (reversible): the target time is t_⊙ = Σ_{j≥2} 1/(1 − λ_j), the trace of the Green operator on ℓ²₀ (formula [P], garbled) (§12.5).
- [V] Theorem 12.21 (reversible; start x; burn-in r ≥ t_mix(ε/2); t ≥ [4Var_π(f)/(η²ε)]γ^{−1}): P_x{|t^{−1}Σ_{s<t} f(X_{r+s}) − E_π f| ≥ η} ≤ ε. The proof couples P^r(x,·) to π optimally and uses Lemma 12.22: E_π(Σ_{s<t} f(X_s))² ≤ 2tE_π(f²)/γ for E_π f = 0, hence the variance of the average ≤ 2Var_π(f)/(tγ) (§12.7).
- [V] Remark 12.23: thinning at multiples of ⌈γ^{−1}⌉ with t ≥ 7Var_π(f)/(η²ε) samples gives the same guarantee (§12.7).
- [V] Notes to Ch. 12: León and Perron (2004), for λ₀ = max{λ, 0} and 0 ≤ f ≤ 1, give P_π{Σ_{s<t} f(X_s) > t(E_π f + η)} ≤ exp(−2((1 − λ₀)/(1 + λ₀))tη²). Hence (12.29) holds once t ≥ (1 + λ₀)log(2/ε)/(2(1 − λ₀)η²) and r ≥ t_mix(ε/2). The exponent and threshold are [P] (garbled display); the hypotheses are verbatim. The context is reversible chains with a stationary start.
- [V] §5.3.5: the winning streak (window n) mixes in at most 2 steps, while its time reversal mixes in exactly n steps. Time reversal can change the mixing time drastically (non-reversible chains; Lemma 4.13 shows equality for random walks on groups).

## Verified quotes
> "Markov Chains and Mixing Times, second edition" — p. i

> "We added three new chapters: Chapter 22 on monotone chains, Chapter 23 on the exclusion process, and Chapter 24 that relates mixing times and hitting time parameters to stationary stopping times." — p. xi, preface to the second edition

> "The `2 distance is particularly convenient in the reversible case due to the identity given as Lemma 12.18(i)." — §4.7

> "2d(t) = d(1) (t) ≤ d(2) (t) ≤ d(∞) (t)" — §4.7, (4.37)

> "The distance d(p) is submultiplicative: d(p) (s + t) ≤ d(1) (s)d(p) (t) ≤ d(p) (s)d(p) (t) ." — §4 notes, Lemma 4.18

> "and note that qt (x, y) = qt (y, x) when P is reversible with respect to π." — §4.7

> "If P is not reversible, then the eigenfunctions and eigenvalues may not be real." — §12.1

> "The difference γ? := 1 − λ? is called the absolute spectral gap." — §12.2

> "The spectral gap of a reversible chain is defined by γ := 1 − λ2 . Exercise 12.3 shows that if the chain is lazy, then γ? = γ." — §12.2

> "Varπ (P t f ) ≤ (1 − γ? )2t Varπ (f )." — §12.2, (12.8)

> "Show that for a function f : Ω → R, Varπ (P t f ) ≤ (1 − γ? )2t Varπ (f )." — §12 exercises, Ex. 12.4

> "Since the fj ’s are an orthonormal basis," — p. 409, solution of Ex. 12.4

> "Let P be the transition matrix of a reversible, irreducible Markov chain with state space X , and let πmin := minx∈X π(x). Then" — §12.2, Thm 12.4

> "Suppose that λ ... is an eigenvalue for the transition matrix P of an irreducible and aperiodic Markov chain. Then" — §12.2, Thm 12.5

> "|λ|t ≤ 2d(t)." — §12.2, proof of Thm 12.5, (12.15)

> "tmix (ε) ≥ (trel − 1) log" — §12.2, (12.14)

> "Even for nonreversible chains, d(t)1/t → λ?" — §12 notes, (12.37)

> "The matrix P − Π, where Π has all rows equal to π, has the same eigenvalues as P except 1." — §12 notes

> "For a discussion of the absolute gap for non-reversible chains, see Jerison (2013)." — §12 notes

> "Let P be a reversible transition matrix, with eigenvalues" — §12.6, Lemma 12.18

> "Results related to Theorem 7.4 can be found in Mihail (1989), Fill (1991), and Chen, Lovász, and Pak (1999)." — §7 notes

> "Here we give a direct proof for the same bound, not requiring reversibility, using evolving sets, a process introduced by Morris and Peres (2005) and defined below." — §17.4

> "Let P be a lazy irreducible transition matrix, so that P (x, x) ≥ 1/2 for all x ∈ X , with stationary distribution π." — §17.4, Thm 17.10

> "Suppose that for two probability distributions µ and ν on X , there is a stopping time τ with Pµ {τ < ∞} = 1 and such that Pµ {Xτ = ·} = ν." — §10.3, Lemma 10.5

> "then ρP = ρ − µ + ν. In particular, if µ = ν then ρP = ρ." — §10.3, Lemma 10.5

> "The proof is very similar to the proof of Proposition 1.14. The details are left to the reader in Exercise 10.1." — §10.3

> "When τ satisfies Pa {Xτ = a} = 1 (for example, τ = τa+ or τ = τa,b ), then ρ as defined by (10.12) equals the Green’s function Gτ (a, ·)" — §10.3, Remark 10.6

> "Let µ be any starting distribution and π the stationary distribution for an irreducible Markov chain. Let τ be a stationary time for µ, that is, a stopping time such that Pµ {Xτ = x} = π(x) for all x. If τ has a halting state, then it is mean optimal in the sense that" — §24.3, Thm 24.14

> "A state z is called a halting state for the stopping time τ and the initial distribution µ if Pµ {τ ≤ τz } = 1, where τz is the first hitting time of state z." — §24.3, Def. 24.12

> "By Lemma 10.5, ψP = ψ − µ + π ." — §24.3, proof of Thm 24.14

> "Since the kernel of P − I is one dimensional (see Lemma 1.16), ϕ − ψ must be a multiple of the stationary distribution, i.e. for a constant α we have that (ϕ − ψ) = απ." — §24.3, proof of Thm 24.14

> "Suppose that τ has a halting state, i.e. there exists a state z such that ψ(z) = 0. Therefore we get that ϕ(z) = απ(z), and hence α ≥ 0." — §24.3, proof of Thm 24.14

> "Theorem 24.14 is from Lovász and Winkler (1995b), who also proved its converse: every mean optimal stationary time must have a halting state." — §24 notes

> "Lovász and Winkler (1995b, Theorem 5.1) showed that a stationary time has minimal expectation among all stationary times if and only if it has a halting state." — §6 notes

> "tstop = max inf{Ex (τ x ) : τ x is a stopping time with Px {Xτ x = ·} = π}." — §24.1, (24.1)

> "Note that the set of stopping times over which the infimum is taken includes stopping times with respect to filtrations larger than the natural filtration." — §24.1

> "the minimum expectation of a stationary time tstop . The first three are equivalent for all chains, while the last is equivalent to the others for reversible chains." — §24.1

> "The following general result due to Lovász and Winkler (1998) shows that the expectation of every stationary time yields an upper bound for tCes (1/4). Remarkably, this does not need reversibility or laziness." — §6.6

> "Consider a finite chain with transition matrix P and stationary distribution π on X . If τ is a stationary time for the chain, then tCes (1/4) ≤ 4 maxx∈X Ex (τ ) + 1." — §6.6, Thm 6.19

> "Since τ is a stationary time, so is τ + s for every s ≥ 1. Therefore, for every y ∈ X ," — §6.6, proof of Thm 6.19

> "Summing the last inequality over all y ∈ X such that the left-hand side is positive," — §6.6, proof of Thm 6.19

> "Thus for t ≥ 4Ex (τ ) we have kνxt − πkTV ≤ 1/4." — §6.6, proof of Thm 6.19

> "tCes (1/4) ≤ 4thit + 1 ." — §6.6, (6.19)

> "For all chains we have that tG ≤ 4tstop + 1 ." — §24.2, Prop. 24.4

> "For a reversible chain, tstop ≤ 8tmix ." — §24.2, Lemma 24.7

> "Lemma 24.7 and Proposition 24.8 fail for non-reversible chains, see Example 24.20." — §24.2

> "In fact, tG ... tCes for all chains (not necessarily reversible)." — §24.2, Remark 24.11

> "Here, tmix is of order 1." — §24.6, Example 24.20

> "E1 (τi ) = 2i − 2, for all i ≥ 2" — §24.6, Example 24.20

> "This example shows that for a non-reversible chain tstop can be much bigger than tmix ; also, see Exercise 6.11, which shows that tCes = O(tmix )." — §24.6, Example 24.20

> "However, we will now show that tstop = O(n)." — §24.1, Example 24.2

> "Thus, averaging over the first t steps may approximate π faster than using the state of the chain at time t." — §24.1, Example 24.2

> "Clearly, E(τ ) = 2/3. But any strong stationary time cannot equal 0 with positive probability." — §24.3, Example 24.15

> "If P is an irreducible transition matrix, then for any positive eigenvalue λ > 0," — §24.8, Prop. 24.23

> "In particular, for reversible lazy chains, trel ≤ tG + 1 ." — §24.8, Prop. 24.23

> "The following proposition, which does not require reversibility, relates the mean hitting time of a state x to return probabilities." — §10.7

> "Consider a finite irreducible aperiodic chain with transition matrix P with stationary distribution π on X . Then for any x ∈ X ," — §10.7, Prop. 10.26

> "Lemma 12.17 (Random Target Lemma for Reversible Chains). For an irreducible reversible Markov chain," — §12.5

> "Let (Xt ) be a reversible Markov chain. If r ≥ tmix (ε/2) and t ≥ [4 Varπ (f )/(η 2 ε)]γ −1 , then for any starting state x ∈ X ," — §12.7, Thm 12.21

> "the next theorem shows that after a “burn-in” period of the order of tmix , order [Varπ (f )/η 2 ]γ −1 samples suffices." — §12.7

> "By Lemma 12.22, the variance of t−1 s=0 f (Zs ) is bounded by 2 Varπ (f )/(tγ)." — §12.7, proof of Thm 12.21

> "In particular, if r ≥ tmix (ε/2) and t ≥ 7 Varπ (f )/(η 2 ε), then for any starting state x ∈ X ," — §12.7, Remark 12.23

> "Theorem 12.21 can be improved upon by making use of a concentration inequality in place of Chebyshev. León and Perron (2004) prove that, for λ0 = max{λ, 0}, if 0 ≤ f ≤ 1, then" — §12 notes

> "and r ≥ tmix (ε/2), then (12.29) holds." — §12 notes

> "The winning streak chain with window n has a time-reversal with a significantly different mixing time." — §5.3.5

> "a coupling argument we provide shortly shows that the chain has mixing time at most 2, while a simple direct argument shows that the mixing time of the reversal is exactly n." — §5.3.5

> "The idea goes back to the construction of a Skorokhod embedding due to Dubins (1968)." — §6 notes

> "Saloff-Coste (1997) and Montenegro and Tetali (2006) emphasize analytic tools." — §4 notes

## Methods and evidence
- Data / setting: discrete-time chains on a **finite** state space X (countable spaces only in Ch. 21), irreducible, usually aperiodic; distances from point starts maximised over x. Spectral chapters (12–13) assume reversibility except where noted (Thm 12.5, (12.37), Prop. 10.26, Thm 17.10, Thm 6.19, Prop. 24.4).
- Baselines: textbook. Ch. 24 follows Peres–Sousi (2015a); Thm 6.19 and Thm 24.14 are Lovász–Winkler (1995b, 1998); Lemma 24.7 is Aldous (1982).
- Evaluation: proofs and worked examples. The examples that matter here are counterexamples for non-reversible chains: the greasy ladder (Ex. 24.20), the winning streak (§5.3.5) and the biased cycle (Ex. 24.2).
- Artifacts: none (open PDF of the second edition).

## Limitations and caveats
- **Finite state spaces and π_min.** Theorem 12.4, Lemma 12.18, Theorem 17.10 and the burn-in of Theorem 12.21 bound distances from **point** starts and pay log(1/π_min). For EGF's atomic kernels on a non-atomic λ, P^t(x,·) ⊥ λ for every t, so d(t) = 1, t_mix = ∞, π_min = 0. These bounds are vacuous there (reader; same scope mismatch as [[kontoyiannis2011geometric]] and [[roberts1997geometric]] Prop. 1).
- **Non-reversible spectral content is thin.** Only (12.37), d(t)^{1/t} → λ⋆, is non-reversible, and it is an asymptotic rate with no constant. The ℓ²/χ² bound is reversible and from a point (Lemma 12.18). There is no general-µ or warm-start χ² bound, no singular-value (PP*) bound, and Fill (1991) is cited only in the Ch. 7 notes. For V1/V2, read [[montenegro2006mathematical]], not this book.
- **Exercise 12.4 is stated without the reversibility its solution uses.** Read literally for a non-reversible chain, Var_π(P^t f) ≤ (1 − γ⋆)^{2t}Var_π(f) is false: Montenegro–Tetali's Example 6.2 has λ⋆ = 1/√2 and λ_{PP*} = 0, i.e. ‖P|ℓ²₀‖ = 1 (reader's cross-check).
- **Theorem 24.14 is stated for the target π** (stationary times), although Lemma 10.5 holds for any target ν. The proof's key step uses only that the kernel of P − I (acting on signed measures) is one-dimensional, so it works verbatim for any target ν (reader's [D]). Lovász–Winkler's general-target statement is in [[lovasz1995exact]] (round-5 key, note pending).
- **Halting states need atoms.** A halting state is a point z with P_µ{τ ≤ τ_z} = 1. On a non-atomic space hitting a point has probability 0. The transferable form of the proof is "the occupation measure ψ has ess inf dψ/dπ = 0" (reader's [D], see (ix)).
- Abstract versus content: the KB abstract is publisher blurbs for the second edition; nothing is overclaimed. `claims_exceed_evidence = false`.

## Relevance to the questions
- **(ix) Q9 trajectory length.**
  - *Conservation equation of exit frequencies.* Lemma 10.5 `[V]`: ρP = ρ − µ + ν for the occupation measure of any a.s. finite stopping rule from µ to ν. Here ρ(X) = E_µτ (proof of Thm 24.14, `[P]`). This is exactly EGF's flow matching with F_out = ρ, and EGF Theorem 2.1's E τ = F_out(S)/F_init(S) (+1 by EGF's counting). The book's proof is finite-state bookkeeping. It uses no reversibility, irreducibility or π_min, so it transfers to EGF's general (S, λ) once sums become integrals and the occupation measure is σ-finite (reader's [D]; lean-egf's `EGF.sampling_theorem` already proves the EGF direction).
  - *Mean-optimal rules, the L^∞ side.* Theorem 24.14 `[V]` (finite, irreducible, target π): any two rules differ by απ, and a rule with a halting state is minimal. So the minimal exit-frequency measure is ψ_part + α*π with the least α* making it non-negative. That is the round's structural lead, sourced on finite chains. Transfer to EGF (reader's [D]): for densities, "kernel of P − I one-dimensional" becomes "every λ-absolutely-continuous signed invariant measure is a multiple of λ". This follows from ergodicity of λ for the family, which the L² gap gives on L² and must be checked on L¹. The halting condition becomes ess inf dψ/dλ = 0. The minimal E τ is then ψ_part(S) + α*, with α* = −ess inf of the Green density Gφ. **This is an L^∞ quantity that no L² gap controls.** The book gives no general-space version (that is Rost [[rost1971markoff]], round-5 key, note pending).
  - *Non-reversible mixing from a gap.* Nothing usable. Theorem 12.4 and Lemma 12.18 are reversible and from points. Theorem 12.5's lower bound (1/(1 − |λ|) − 1)log(1/(2ε)) holds for any finite chain, but from a point start and with an eigenvalue (`[V]` hypotheses, `[P]` formula). (12.37) is asymptotic only. Which gap: the eigenvalue modulus λ⋆ (spectral radius of P − Π), never a norm or singular value. Theorem 17.10 is non-reversible but needs laziness, the conductance Φ⋆ and π_min.
  - *Does a one-sided gap bound discrete-time mixing?* The book never uses a one-sided gap for non-reversible chains (the Dirichlet form appears only for reversible chains in Ch. 13). Silent; see [[montenegro2006mathematical]] Example 6.12 and [[dyer2006markov]] for the counterexample.
  - *Stopping time versus mixing (V5).* Three facts, all `[V]`:
    - (a) Thm 6.19's proof gives, for every t and every stationary time τ from x, t‖ν_x^t − π‖_TV ≤ E_xτ, without reversibility. So **any exact stationary rule has E τ ≥ sup_t t·d_Ces,x(t)**: its mean is at least of the order of the Cesàro mixing time. The proof is a measure-theoretic coupling of τ + s with s uniform. It transfers to a general state space and any initial law µ (reader's [D]).
    - (b) For reversible chains t_stop ≤ 8t_mix (Lemma 24.7): exact sampling costs O(t_mix), **with no log(1/ε)**.
    - (c) For non-reversible chains t_stop can be unboundedly larger than t_mix (greasy ladder, Ex. 24.20: t_stop ≈ n versus t_mix = O(1)).
    - V5 reading (reader's [D]): an ε-approximate deterministic-time rule costs t_mix(ε) ≤ ⌈log₂(1/ε)⌉t_mix ((4.34), finite chains). On the greasy ladder this is far below the exact t_stop ≈ n whenever log(1/ε) ≪ n. So V2's ε-approximate E τ = O(N₀ log(1/ε)/(1 − c)) is not an upper bound on exact flow matching, and exact flow matching can cost unboundedly more than mixing for a non-reversible chain. The right lower-bound benchmark for V2 is the Cesàro/geometric mixing profile from µ, by (a). It is governed by the singular value of I − P ([[chatterjee2025spectral]]), not by ‖P₀‖.
  - *Green operator.* Prop. 10.26 `[V]` (finite, aperiodic, no reversibility) identifies π(x)E_π τ_x with a diagonal entry of Σ_t(P^t − Π). Lemma 12.17 (reversible) identifies the target time with the trace Σ_{j≥2} 1/(1 − λ_j). On L²₀(λ) of a non-atomic space that trace is infinite and point hitting times are infinite (reader's [D]), consistent with EGF needing set- or density-valued targets. No L² or L^∞ norm bound on the Green operator is given; for B̂ = Σ‖P₀ⁿ‖ ≤ N₀/(1 − c) see GFNBounds.
- **(x) Q10 sample complexity.**
  - Theorem 12.21 / Lemma 12.22 `[V]`: reversible chains, stationary start. The variance of the path average is ≤ 2Var_π(f)/(tγ) with γ = 1 − λ₂ (one-sided). Sample size t ≥ 4Var_π(f)/(η²εγ) after a burn-in r ≥ t_mix(ε/2), handled by an optimal TV coupling from a point. Thinning variant: 7Var_π(f)/(η²ε) samples at spacing ⌈1/γ⌉ (Remark 12.23).
  - León–Perron (2004) Chernoff bound (Ch. 12 notes, `[V]` hypotheses, `[P]` exponent): exp(−2((1 − λ₀)/(1 + λ₀))tη²), 0 ≤ f ≤ 1, λ₀ = max{λ, 0}, stationary start, reversible context.
  - Transfer to EGF: (1) Lemma 12.22's proof uses the reversible eigenbasis; for non-reversible P the analogue needs Σ_k|⟨f, P^k f⟩| ≤ Σ‖P₀^k‖·‖f‖², i.e. B̂ (reader's [D]). (2) The point-start TV-coupling burn-in is impossible for atomic kernels. An L² initial density would be handled by a change of measure, P_µ(A) ≤ ‖dµ/dπ‖₂ P_π(A)^{1/2}, which the book does not give (reader's [D]). (3) Nothing on non-reversible concentration, truncation, path buffers, importance weights or GFlowNets. See [[paulin2012concentration]] and [[rudolf2012explicit]] (round-5 keys, notes pending).
- **(xi) Q11 / Lean.**
  - *Provable from Mathlib.*
    - Lemma 10.5 / EGF Theorem 2.1 (already proved in lean-egf as `EGF.sampling_theorem`).
    - The halting-state minimality argument of Thm 24.14 for densities, given an ergodicity hypothesis "λ-a.c. P-invariant finite signed measures are multiples of λ", carried as a named Prop or derived from the L² gap plus an L¹ approximation (`MeasureTheory.Lp`, `ProbabilityTheory.Kernel`, `Measure.bind`).
    - Thm 6.19's inequality t‖ν^t − π‖ ≤ E τ: elementary measure theory plus `MeasureTheory.IsStoppingTime`; the path measure comes through Ionescu-Tulcea `Kernel.traj` (names per `rounds/mathlib-inventory.md`).
    - Chebyshev for path averages (Thm 12.20's i.i.d. case).
  - *Carry as named cited Props* (only on finite types, if at all): Lovász–Winkler's converse (mean-optimal ⇒ halting state); the greasy-ladder value t_stop = n/(1 − 2^{−n}) − 2. The latter could be checked by `decide`/`norm_num` for small n as a counterexample instance.
  - *V status.*
    - V1: silent (no general-µ χ² or singular-value bound; see [[montenegro2006mathematical]]).
    - V2: identity half sourced. E τ = mass of the occupation measure, which satisfies flow matching `[V]` (Lemma 10.5); the log formula is not in the book.
    - V3: silent.
    - V4: silent (Markov's inequality is used in §24.5 for hitting times, not for truncation).
    - **V5: partly answered.** Lower bound E τ ≥ t·d_Ces(t) for exact rules (Thm 6.19 proof `[V]`). Reversible exact cost O(t_mix) with no log(1/ε) (Lemma 24.7 `[V]`). Non-reversible exact cost can exceed mixing without bound (Ex. 24.20 `[V]`). So the O(log(1/ε)/gap) of V2 is the cost of the ε-approximate truncated construction, not an intrinsic exact-rule order.

## Contradictions and tensions
- [[montenegro2006mathematical]]: Levin–Peres Ex. 12.4, Var_π(P^t f) ≤ (1 − γ⋆)^{2t}Var_π(f), is printed without "reversible" but solved with the reversible eigenbasis. Montenegro–Tetali's Example 6.2 (λ_max = 1/√2, λ_{PP*} = 0) shows it fails for non-reversible chains: the one-step contraction is the singular value √(1 − λ_{PP*}), not λ⋆. The two texts agree that for non-reversible chains the eigenvalue modulus governs only the asymptotic rate ((12.37) here; Theorem 5.9 there) and the lower bound (Thm 12.5 here; Thm 5.9 there).
- [[chatterjee2025spectral]]: agrees. Ex. 24.2 (biased cycle: t_mix ≍ n², t_Ces ≍ t_stop ≍ n) is the finite-time-average phenomenon Chatterjee's relaxation time (singular value of I − P) captures; his lazy biased walk has τ ~ N, mixing ~ N². Remark 24.11 (t_G ≍ t_Ces for all chains) and Thm 6.19 are the stopping-time side of his Thm 1.2.
- [[dyer2006markov]]: consistent. Dyer's non-reversible results (Mihail's identity, the multiplicative reversibilization) are absent here; the book cites Fill and Mihail only in the Ch. 7 notes.
- [[kontoyiannis2011geometric]]: (12.37) is the finite-dimensional form of the spectral-radius rate, d(t)^{1/t} → λ⋆, the same Gelfand-formula notion as KM's L² gap. Both give only C_ρρⁿ-type rates with unspecified constants for non-normal P.
- [[roberts1997geometric]]: Lemma 12.18 is the finite, point-start, reversible case of RR Thm 2(iv)'s ½‖µ − π‖₂ prefactor. Consistent.
- [[lovasz1995exact]], [[beveridge2010exit]], [[rost1971markoff]] (round-5 keys, notes pending): Thm 24.14 and Thm 6.19 are their results as relayed here. Check there that the halting-state criterion holds for arbitrary targets ν and how the access time H(σ, τ) is written via the exit-frequency/fundamental matrix.

## Open questions
- What is the general-space version of Thm 24.14 for an atomic kernel on (𝕋², λ)? Is the minimal exit-frequency measure ψ_part + α*λ with α* = −ess inf(Gφ), and is it finite when φ ∈ L² only? Gφ need not be bounded below, in which case no exact flow-matching outflow exists.
- Does Thm 6.19's lower bound E τ ≥ t·d_Ces,µ(t) give, for EGF's 𝕋² family and an L² start, a lower bound of order 1/(1 − ‖P₀‖), which would make V2 tight up to log(1/ε)? The Cesàro error is controlled by the singular value of I − P ([[chatterjee2025spectral]]); its lower bound needs a test density.
- Is there a non-reversible analogue of Lemma 24.7 (t_stop ≲ t_mix) under a norm gap ‖P₀^{N₀}‖ ≤ c rather than reversibility? Computing ‖P₀ᵏ‖ on ℓ²₀(π) for the greasy ladder would show whether its t_stop ≈ n is compatible with a uniform norm gap (not computed here).

## Leads for next round
- term: stopping rule; exit frequencies; halting state; mean-optimal stationary time; access time; t_stop; Cesàro mixing time; geometric mixing time t_G; large-set hitting time t_H(α); random target lemma; target time t_⊙; fundamental matrix / Green's function G_τ; strong stationary time; separation distance; Skorokhod embedding (Dubins 1968); evolving sets; greasy ladder; winning streak.
- cited: Lovász & Winkler (1995b) "Efficient stopping rules for Markov chains" (STOC 1995), Thm 5.1, the halting-state characterisation; Lovász & Winkler (1998) "Mixing times" (DIMACS volume), Thm 6.19 and the winning streak; Aldous (1982) "Some inequalities for reversible Markov chains", J. London Math. Soc., t_stop ≍ t_mix and the greasy ladder; Peres & Sousi (2015a) "Mixing times are hitting times of large sets", J. Theoret. Probab.; Jerison (2013) "General mixing time bounds for finite Markov chains via the absolute spectral gap"; León & Perron (2004) "Optimal Hoeffding bounds for discrete reversible Markov chains", Ann. Appl. Probab.; Fill (1991) [fill1991eigenvalue]; Morris & Peres (2005) evolving sets; Griffiths–Kang–Oliveira–Patel (2012) t_H(α) comparability; Oliveira (2012) continuous-time reversible equivalences; Dubins (1968) Skorokhod embedding.
- author: L. Lovász; P. Winkler; D. Aldous; P. Sousi; D. Jerison; A. Beveridge; R. I. Oliveira.
