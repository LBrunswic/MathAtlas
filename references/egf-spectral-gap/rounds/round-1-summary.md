# Round 1 summary

**Round 1 in numbers.** 110 logged searches (OpenAlex, arXiv, Semantic Scholar, web). 394 records
screened, 248 screened out with reasons, 20 read in full. Every read paper has a note and a tier, and
`verify-quotes` finds 515/515 quotes. Tiers: T1 ×8 (bourgain2012spectral, benoist2014spectral,
schmidt1981amenability, hoory2006expander, ozawa2014noncommutative, netzer2014kazhdan,
kontoyiannis2011geometric, roberts1997geometric) and T2 ×12. Two classics had no open copy and are
deferred: kesten1959symmetric (the AMS PDF refused scripted access) and furman1999sharp (paywalled).
The Mathlib side is inventoried in `mathlib-inventory.md` (Mathlib pin `fabf563a`).

Claim grades: `[V]` = verified quote in the cited note; `[P]` = the reader's paraphrase of the text;
`[S]` = known only through a secondary source; `[D]` = a derivation by a reader or the reviewer, not
stated by any paper (an open item until a source or a Lean proof backs it).

## Findings per research question

### Q1 — notions and how they relate

1. **Four inequivalent meanings of "spectral gap" are in use**, plus two group-theoretic ones. They
   coincide for self-adjoint P and come apart for non-symmetric μ.
   - (a) **One-sided** ⟨Pf,f⟩ ≤ c‖f‖² on L²₀, i.e. the gap of the additive symmetrisation (P+P*)/2:
     `[V]` wang2013criteria. This is the notion of the introduction of bourgain2012spectral
     (λ₁(z) < 2k, `[V]`) and of lean-egf's `HasBGSpectralGap`.
   - (b) **One-step norm** ‖P|L²₀‖ < 1: `[V]` roberts1997geometric Thm 2(ii); bekka2015spectral §1.
   - (c) **Spectral radius** r(P|L²₀) < 1. This is the notion of kontoyiannis2011geometric (δ₂; the
     identification is `[P]`), of conze2013ergodicity ("(SG)", `[V]` Def. 0.1) and of
     benoist2014spectral (Def. 2.1, `[V]`).
   - (d) **Singular value** of I − P: `[V]` chatterjee2025spectral Def. 1.1.
   - (e) **No almost-invariant vectors** (a Kazhdan pair): bekka2015spectral, schmidt1981amenability,
     conze2013ergodicity.
   - (f) **Strong ergodicity**: schmidt1981amenability.
2. **The implications.**
   - (c) ⇒ (e) always `[V conze2013ergodicity]`.
   - (e) ⇒ (c) exactly when supp μ lies in no coset of ker χ for a non-trivial character χ realised by an
     eigenfunction in L²(X). This is Cor. 3.12, proved through Jones–Schmidt
     `[V conze2013ergodicity]`.
   - For aperiodic μ (support in no coset of a proper subgroup), (b) ⇔ (c) ⇔ (e)
     `[V bekka2015spectral §1, citing BHV G.4.2]`.
   - (b) ⇔ (c) when P is self-adjoint `[V roberts1997geometric]`.
   - (e) ⇒ (f), and the converse fails (Example 2.7) `[V schmidt1981amenability]`. The converse holds
     for affine actions on nilmanifolds `[V bekka2015spectral Cor. 2]`.
   - For Koopman averages with all αᵢ > 0, (a) ⇔ (e). The proof is the identity
     Re⟨Pf,f⟩ = ‖f‖² − ½Σαᵢ‖f∘Φᵢ − f‖², which gives ½·min αᵢ·κ² ≤ 1 − c ≤ ½κ² for a Kazhdan
     constant κ of the generating set `[D, conze2013ergodicity note]`.
   - (b) for μ is (a) for the symmetric measure μ̌*μ. Equivalently, ‖P‖ < 1 iff the group generated
     by {Φᵢ⁻¹Φⱼ} acts with no almost-invariant vectors (with the aperiodicity caveat)
     `[D, bekka2015spectral and varju2013random notes]`.
3. **Which notion gives which convergence.**
   - Pⁿ → 0 exponentially on L²₀ iff (c), because r(P) = inf ‖Pⁿ‖^{1/n}
     `[V roberts1997geometric Remark 1]`.
   - (b) gives the one-step rate ‖Pⁿ‖ ≤ ρⁿ.
   - (a) gives only Cesàro convergence at rate O(1/n): ‖(1/n)Σ_{k<n}Pᵏg − μg‖ ≤ 2τ‖g − μg‖/n
     `[V chatterjee2025spectral Lemma 3.1]`, with 2/(n(1−c)) in the EGF normalisation `[D]`. It also
     gives a contraction of the lazy chain (I+P)/2, but nothing about Pⁿ itself.
   - (e) alone gives nothing quantitative.
4. **Counterexamples that bear on EGF** (each with ‖P|L²₀‖ = 1 and r(P|L²₀) < 1).
   - {S, T} with uniform weights on T²: TS⁻¹ has order 3, so f∘S = f∘T for a non-zero mean-zero f
     `[D bekka2015spectral note, checked by the reviewer]`.
   - Any two rotations a, b of S²: f(x) = ⟨x, axis(ab⁻¹)⟩ works `[D benoist2014spectral note]`.
   - The explicit non-normal operator of parzanchevski2017super §5.1 on L²₀(PU(2)), with spectrum on
     |λ| = 1/√k and W_S = 1 `[V]`.
   - Chatterjee's deterministic rotation: γ > 0 but it never mixes `[V chatterjee2025spectral]`.
   - Bipartite graphs, where a one-sided λ₂ bound does not give mixing `[P hoory2006expander]`.

### Q2 — which families have a gap, and with what constants

1. **Obstruction.** Amenable G ⇔ no ergodic action of G is strongly ergodic
   `[V schmidt1981amenability]`. No action of a countable amenable group on a non-atomic space has a
   spectral gap `[V bekka2015spectral, citing JuRo79]`. So translation-only families, rotations of
   S¹, single maps and abelian families have no gap in any of senses (a)–(f) `[D]`. The SO(2) case is
   already in lean-egf.
2. **Tori, qualitative.**
   - Bekka–Guivarc'h Thm 5: no gap ⇔ a non-trivial invariant factor torus on which the projected
     linear part is amenable (equivalently virtually abelian) `[V bekka2015spectral]`.
   - Conze–Guivarc'h Prop. 2.1: r(Π₀) < 1 if supp μᵗ fixes no measure on P^{d−1}, with no symmetry
     needed `[V conze2013ergodicity]`.
   - All of this is ineffective `[V bekka2015spectral Remark 34]`.
   - Two structural inequalities are usable as stated. First, ‖U⁰(μ)‖ ≤ ‖U⁰(p_a μ)‖: adding
     translations never increases the norm (Prop. 19, `[V]`). Second, Herz's majoration
     ‖Ind σ(μ)‖ ≤ ‖λ_{G/H}(μ)‖ (Prop. 17, `[V]`), over the orbit decomposition
     U_tor ≅ ⊕λ_{Γ/Γ_χ} (`[V]`).
3. **Tori, explicit.**
   - Kesten route: stabilisers of non-zero frequencies in SL₂(ℤ) are amenable, so the Koopman
     representation on L²₀(T²) is weakly contained in λ_Γ and ‖P‖ ≤ ‖λ_Γ(μ_lin)‖ for any translations.
     For the free pair of shears by 2 this gives ‖P|L²₀(T²)‖ ≤ √3/2. Two readers derived this
     independently `[D bekka2015spectral, hoory2006expander, shalom2000explicit notes]`. The mechanism
     (weak containment ⇒ Kesten bound ‖π(μ)‖ ≤ √(2m−1)/m) is `[V shalom2000explicit]`.
   - Gabber–Galil for the discrete tori ℤ_n² with the shears by 2 plus unit shifts: λ ≤ 5√2/8 ≈ 0.884
     for all n, of which the survey proves λ ≤ 7.3/8 in full `[V hoory2006expander §8]`.
   - No round-1 source gives a number for EGF's own {S^{±1}, T^{±1}}.
   - Relative property (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²) with an explicit constant is **not** in
     shalom2000explicit `[P]`; it is in Burger 1991 `[S]`, to be read.
4. **Compact groups and S², qualitative.**
   - Bourgain–Gamburd: algebraic entries and dense ⇒ gap on SU(d). §10 proves the two-sided bound
     ‖f*ν‖ ≤ (1−ε)‖f‖ on L²₀ for symmetric ν (eq. (10.2), `[V]`). ε depends on the generators
     (heights, escape rate) and is ineffective `[V/P bourgain2012spectral]`.
   - Benoist–de Saxcé: any compact simple Lie group, any adapted μ with Ad g algebraic, no symmetry
     assumed: r(T_μ|L²₀) < 1 `[V benoist2014spectral]`. It applies directly in SO(3), with no lift to
     SU(2).
   - Varjú: gap_r ≥ c·gap_{r₀}·log^{−A} r (A = 2 for SO(3)), with existential c and r₀
     `[V varju2013random]`.
5. **S², explicit.**
   - LPS's six rotations about the coordinate axes by angle arccos(−3/5) (the "V-gates", from
     1+2i, 1+2j, 1+2k) are Ramanujan, with normalised ‖P|L²₀‖ = 2√5/6 ≈ 0.745 at every degree. This
     is `[S]`, through gamburd1999spectra and parzanchevski2017super.
   - LPS86 Thm 1.3 gives the lower bound 2√(k−1)/k for any symmetric k-set `[S via
     parzanchevski2017super]`. So EGF's six ±π/4 rotations have a gap of at most
     1 − √5/3 ≈ 0.2546 `[D]`.
   - No source gives any bound for the ±π/4 family itself. It is the Clifford conjugates of the
     order-8 T gate `[D]`; parzanchevski2017super replaces T by involutions.
   - GJS give explicit **asymptotic** bounds only, e.g. lim‖ẑ₇(π_N)‖ ≤ 5.83/6 with an ineffective N₀
     `[V gamburd1999spectra]`.
6. **Kazhdan constants.**
   - SL(3,ℤ): certified λ ≥ 0.27990, κ ≈ 0.216 `[V kaluba2018certifying, fujiwara2017computing,
     netzer2014kazhdan]`.
   - **No EGF family has property (T)**: the torus groups map onto SL₂(ℤ), translations are abelian,
     and dense free subgroups of SO(3) are free `[P ozawa2014noncommutative note]`.

### Q3 — computation and certification, and the side of the bound

1. **Harmonic truncation on S².** ‖P|L²₀(S²)‖ = sup_{ℓ≥1}‖P_ℓ‖ over (2ℓ+1)-dimensional blocks
   `[V/P gamburd1999spectra]`; the equality is exact for normal blocks `[P benoist2014spectral note]`.
   - A finite set of certified blocks gives a **lower bound on ‖P‖**, i.e. an **upper bound on the
     gap**.
   - A certified lower bound on the gap needs a uniform tail bound over ℓ. No round-1 source supplies
     an effective one: Varjú's constants are existential, BG/BdS are ineffective, and GJS give lim
     only.
   - The exception is arithmetic families (LPS), where Deligne bounds every ℓ.
2. **Torus.** Fourier turns affine maps into permutations of frequencies, by A^{−T}, times phases
   `[V bekka2015spectral (4); V hoory2006expander §8]`. P on L²₀ becomes an operator on
   ℓ²(ℤ^d∖{0}), an infinite graph.
   - Box truncations bound ‖P‖ from below.
   - Certified upper bounds on ‖P‖ come either from a potential-function / weighted AM–GM inequality
     (Gabber–Galil, as in hoory2006expander §8) or from weak containment plus Kesten (Q2.3).
3. **Group-ring SOS certificates.** Δ² − εΔ = Σξᵢ*ξᵢ in ℝ[Γ] ⇔ (T) `[V ozawa2014noncommutative]`.
   - Exact rationalisation `[V netzer2014kazhdan]`.
   - The residual is absorbed by λ ≥ λ₀ − 2^{m(S)}‖r‖₁, with interval arithmetic
     `[V kaluba2018certifying]`.
   - These give certified **lower** bounds on the Laplacian gap, uniformly over all unitary
     representations: the one-sided notion (a), for symmetric generating sets only.
   - They do not apply to EGF's groups (no (T)). The design transfers to finite blocks.
4. **PSD certificates for finite blocks.** ValidSDP checks a floating-point Cholesky with Rump's error
   bound and absorbs a perturbation by Q − sδI ⪰ 0 `[V martindorel2016reflexive]`. Applied to
   cI − B for a symmetric block B, this certifies a lower bound on the gap of that block only. In
   Lean, an exact rational LDLᵀ is the simpler route `[D]`.
5. **Test functions.** Rayleigh quotients, and the GJS float eigenvalues (e.g. z̃₇ is not Ramanujan),
   give **upper** bounds on the gap. Floating-point values are uncertified
   `[V gamburd1999spectra]`.
6. **Non-symmetric blocks.** The spectral radius of a finite truncation of a non-normal P certifies
   nothing in either direction `[D conze2013ergodicity / kontoyiannis notes]`. A Lyapunov LMI
   PᵀXP ≺ ρ²X would certify r < ρ `[D martindorel2016reflexive note]`.
7. Monte-Carlo and mixing-time estimation: not read in round 1 (a gap).

### Q4 — formal proof

1. **Isabelle/HOL.** The AFP `Expander_Graphs` entry (Karayel, 7054 LoC) proves the
   Margulis–Gabber–Galil bound λ_a ≤ 5√2/8 for all n, following hoory2006expander §8. It is
   finite-graph only, and it defines both λ_a (two-sided) and λ₂ (one-sided) variationally
   `[V karayel2025derandomization]`. The author found no prior expander formalization.
2. **Coq.** ValidSDP: a reflexive positivity tactic using a floating-point Cholesky with a verified
   error bound `[V martindorel2016reflexive]`.
3. **Lean/Mathlib**, from `mathlib-inventory.md`.
   - Present: Koopman operators (`Lp.compMeasurePreservingₗᵢ`); Fourier bases on AddCircle and
     UnitAddTorus with Parseval; Rayleigh quotients and ‖T‖ = sup|R_T| for symmetric T;
     ρ = ‖T‖ for self-adjoint T over ℝ or ℂ; ρ ≤ ‖Tⁿ‖^{1/n} over any field; Gelfand's formula over ℂ
     only; PSD/LDL/Gram/Gershgorin; SL₂(ℤ) = ⟨S, T⟩; the von Neumann mean ergodic theorem.
   - Absent: an L²₀ object; adjoint = inverse Koopman; Peter–Weyl; spherical harmonics / Wigner-D;
     irreducibles of SU(2); property (T), Kazhdan constants, expanders; amenability as a class;
     interval arithmetic with tactic support; Cholesky; min-max.
4. No formalization of property (T), Ramanujan graphs or spherical-harmonic spectral bounds was found
   in any prover.

## Consensus (at least two T1/T2 sources)

- The spectral-radius notion r(P|L²₀) < 1 is the one equivalent to exponential L² decay of Pⁿ. It is
  the definition of kontoyiannis2011geometric, conze2013ergodicity, benoist2014spectral and
  bekka2015spectral §1. For self-adjoint P it equals the norm (roberts1997geometric,
  kontoyiannis2011geometric Lemma 2.2).
- Amenability of the generated group excludes every kind of gap (schmidt1981amenability,
  bekka2015spectral).
- The general gap theorems for tori and compact groups are ineffective (bekka2015spectral Remark 34,
  bourgain2012spectral, benoist2014spectral, varju2013random).
- Group-ring SOS certificates certify lower bounds on the Laplacian gap over all unitary
  representations (ozawa2014noncommutative, netzer2014kazhdan, kaluba2018certifying,
  fujiwara2017computing).
- Explicit constants come from arithmetic (LPS / golden gates, Deligne), from Kesten plus weak
  containment, or from ad hoc Fourier inequalities (Gabber–Galil) (gamburd1999spectra,
  parzanchevski2017super, shalom2000explicit, hoory2006expander).

## Contradictions

- **benoist2014spectral Remark 1 vs parzanchevski2017super §5.1.** The Remark claims
  r(T_μ) < 1 ⇔ r(T_μT_μ̌) < 1, but §5.1 gives r < 1 with W_S = 1. The two-rotation family is a
  second counterexample `[D]`. Likely reason: the Remark conflates radius and norm. The theorem
  survives for non-symmetric μ by another reduction. The published Inventiones version is unchecked.
- **Terminology.** "L² spectral gap" means the radius in kontoyiannis2011geometric and
  conze2013ergodicity, the norm in roberts1997geometric, the singular value in
  chatterjee2025spectral, and the symmetrisation in wang2013criteria. There is no mathematical
  conflict; the setting (reversible vs not) decides which ones coincide.
- **bourgain2012spectral, internal.** The introduction states the one-sided notion, while §10 proves
  the two-sided norm bound (10.2).
- **karayel2025derandomization prose vs hoory2006expander §8.** The prose says unit shears plus pure
  translations; the survey's construction is shears by 2 plus unit shifts. The AFP definition must
  be checked.
- **fujiwara2017computing, internal.** Thm 3.4 calls 0.238 a gap bound, but it bounds √(2ε/|S|).
- **gamburd1999spectra, internal.** It says "cos ξ = 3/5" while its matrices give cos 2ξ = −3/5, and
  §5 drops the lim from 5.83.
- **The EGF families are periodic** ({S, T}, {S^{±1}, T^{±1}}), so the aperiodic equivalence of
  bekka2015spectral §1 does not apply to them. That is a failed hypothesis, not a contradiction;
  conze2013ergodicity Cor. 3.12 covers the radius anyway.

## Gaps (questions round 1 did not answer)

1. The primary LPS texts (CPAM 1986/87): the V-gate bound 2√5/6 and the lower bound of Thm 1.3 are
   only `[S]`.
2. An explicit bound for EGF's exact ±π/4 family: Clifford+T Hecke operators, Sarnak's letter,
   Evra–Parzanchevski.
3. An effective tail bound for harmonic truncation on S² or SU(2): effective Bourgain–Gamburd,
   Solovay–Kitaev-type, Dolgopyat.
4. A citable statement that the Koopman representation of SL₂(ℤ) on L²₀(T²) is tempered (Furman–Shalom,
   no open copy), and the value of ‖λ_{SL₂(ℤ)}(μ)‖ for μ uniform on {S^{±1}, T^{±1}} (random walks on
   free products and amalgams: Woess, Cartwright–Soardi; Derriennic–Guivarc'h; Day 1964).
5. Relative property (T) of (SL₂(ℤ) ⋉ ℤ², ℤ²) with an explicit constant: Burger 1991, Shalom 1999,
   Kassabov; and the d ≥ 3 tori, where stabilisers are non-amenable.
6. The non-compact family ℝ²: random walks in Euclidean space (Varjú), local limit theorems,
   Conze–Guivarc'h's polynomial decay n^{−d/2} on non-compact extensions.
7. Monte-Carlo and mixing-time estimation from trajectories (Hsu–Kontorovich–Szepesvári,
   Wolfer–Kontorovich).
8. Formal: PSD/Cholesky certificate checking and interval arithmetic in Lean 4 (girving/interval is
   unread); SOS in HOL Light (Harrison); Flyspeck interval verification; the AFP MGG definition.
9. Certificates for r < 1 of non-symmetric operators (Lyapunov LMI, pseudospectra), and rates in the
   mean ergodic theorem.
10. State-dependent weights α_i(x): Conze–Guivarc'h's Open Question 3.

## Vocabulary learned (terms the round-1 queries did not contain)

property (SG); aperiodic measure; characters realised in L²(X); tempered representation / weak
containment in the regular representation; Herz majoration principle; quasi-regular representation
λ_{Γ/Γ_χ}; stable spectral gap; almost Diophantine measure; adapted measure; gap at scale r; Ramanujan
element; golden / super-golden gates; V-gates; Kesten–McKay law; non-backtracking walk; Ramanujan
digraph; additive / multiplicative reversibilisation; pseudo-spectral gap; singular-value gap;
V-uniform ergodicity; L^V_∞ gap; π-contracting norm; residual absorption; augmentation ideal;
Gram-matrix method; Lasserre hierarchy; Garland / Żuk link condition; Lyapunov LMI; uniform Kazhdan
constant; Margulis–Gabber–Galil expander; shift property of the DFT under affine maps.
