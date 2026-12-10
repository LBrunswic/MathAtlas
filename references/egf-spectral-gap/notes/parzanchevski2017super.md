# parzanchevski2017super — Super-Golden-Gates for PU(2)

Ori Parzanchevski, Peter Sarnak
Advances in Mathematics 2017 · doi:10.1016/j.aim.2017.06.022 · arXiv:1704.02106 · `pdf/parzanchevski2017super.pdf`

**Tier: T2** — peer-reviewed (Adv. Math.), by the authors of the theory it extends (LPS); its spectral bounds are not new theorems but transfers of Deligne / Jacquet–Langlands (Ramanujan) to quaternion S-arithmetic groups, stated with little proof; the EGF-relevant identifications are not in the paper.
**Relevance: 3** — Q1 (explicit non-normal example with spectral radius < 1 but norm 1 on L²₀), Q2 (Ramanujan constants 2√q/(q+1) for golden-gate rotation families of PU(2) ≅ SO(3); Kesten/LPS lower bound for any symmetric k-set), Q4 (what a cited Prop for S² would say).
**Read:** full text (arXiv v1 of 7 Apr 2017; the published version was not compared).

## Summary
The paper builds finite "universal gate sets" of PU(2) ≅ SO(3) of the form "finite Platonic group C plus one involution T", inside S-arithmetic groups of definite quaternion algebras over Q, Q(√2), Q(√5). The requirement that the S-arithmetic group act transitively on the *edges* (not just vertices) of its (q+1)-regular Bruhat–Tits tree leaves only finitely many such "super-golden-gate" sets (Pauli, minimal Clifford, Hurwitz, Clifford, icosahedral, ...). Via a general covering lemma (Prop. 3.1: uncovered measure ≤ W²/µ(B), with W the norm of the averaging operator on L²₀), the Ramanujan bound for the Hecke operators (eq. 3.10) gives optimal almost-covering of PU(2) by words of given T-count. Section 2 treats navigation (strong approximation for sums of four squares; NP-completeness of the general task, heuristic poly-time algorithm for diagonal targets). Section 5 analyses the *non-symmetric* operator of the free semigroup S = {Tc : c ≠ 1}: its spectrum on L²₀(PU(2)) lies in {|λ| = 1/√k} ∪ {±1/k}, yet its norm on L²₀ is exactly 1.

## Key points
- [V] Golden gates need the S-arithmetic unit-quaternion group to act transitively on the vertices of the (q+1)-regular tree; super-golden gates additionally need transitivity on edges, which allows only finitely many sets (§1).
- [V] The averaging operator is T_{S,a} f(x) = Σ_s a_s f(x s⁻¹) (right convolution by ν = Σ a_s δ_s) on L²(L), L a compact group; the quantity used throughout is W = ‖T_{S,a}|L²₀(L)‖, called the "spectral norm" (§3.1, eq. 3.2).
- [V] Prop. 3.1 (covering lemma): µ(L \ ∪_s Bs) ≤ W²/µ(B). Consequence stated for continuous L: W² ≥ 1/(4|S|), i.e. W ≥ 1/(2|S|^{1/2}) for **any** finite S and weights (§3.1, after Prop. 3.1). Reader's observation: the proof uses only that the maps preserve µ and that µ is non-atomic, so ‖P|L²₀‖ ≥ 1/(2√p) holds for any EGF family of p measure-preserving maps (p = 6: ≥ 0.204).
- [V] Hecke operators T_t (sum over the sphere of radius t in the tree X_P) are self-adjoint on L²₀(Γ\(L × X_P)) with eigenvalues |λ| ≤ (t+1) N(P)^{t/2} (eq. 3.10), from Ramanujan = Deligne + Jacquet–Langlands. For t = 1 the normalised (averaging) constant is 2√q/(q+1), q = N(P) (my normalisation: divide by the q+1 neighbours).
- [V] In the vertex-transitive case L²(Γ\(G × X_P)) is identified with the U_Γ-invariant functions on G, U_Γ = stabiliser of the origin; T_k then becomes an operator of the form (3.2) "with a sharp spectral bound" (§3.2). So for the full S-arithmetic group the bound lives on L²(U_Γ\PU(2)), not on all of L²(PU(2)); only when U_Γ = {1} (simply transitive, "Golden Gate" case) is it a bound on L²₀(PU(2)).
- [V] Prop. 4.1(4): for a super-golden-gate set (C, T), Δ = ⟨cTc⁻¹ : c ∈ C⟩ is a Golden-Gate set, acting simply transitively on vertices, a free product of |C| copies of Z/2Z (§4). [P, inference] If (3.10) applies to Δ, the |C| involutions cTc⁻¹ give ‖(1/|C|)Σ_c R(cTc⁻¹)|L²₀(PU(2))‖ ≤ 2√q/(q+1), q = |C| − 1. The paper does not check that Δ falls under (3.10) (which is derived for the full S-arithmetic group); see Limitations.
- [V] Golden-gate example (A), "V-gates": p = 5, the six generators 1 ± 2i, 1 ± 2j, 1 ± 2k, Γ ≅ Z∗Z∗Z (§3.2). [P, inference] These are the rotations by ±2·arctan 2 (≈ ±126.87°) about the three coordinate axes; the LPS bound (cited, LPS86/87) for this set is 2√5/6 ≈ 0.745 on L²₀, which equals the LPS lower bound for k = 6 below, so the V-gates are optimal among 6-element symmetric families.
- [V] Lower bound quoted from [LPS86, Thm 1.3]: for any symmetric S′ ⊆ PU(2) of size k, max Spec T_{S′}|L²₀(PU(2)) ≥ 2√(k−1)/k, the spectral radius of the random walk on the free group (§5.1). [P] Applied to EGF's six ±π/4 axis rotations: ≥ 2√5/6 ≈ 0.745 (the display is garbled; whether "max Spec" means the top of the spectrum or sup |λ| is not said).
- [V] Octahedral cases: C24 = Clifford group (Sym4) with involution T24 at P = 5 − √2, N(P) = 23 (24-regular tree), Γ = ⟨C24, T24⟩ is the full {P}-arithmetic group; "3-gates (ramified P)" at P = √2 give C3 (order 3) with an involution T3, the "minimal Clifford plus T", generating a finite-index subgroup of the usual Clifford+T group (§1, §4.1.3). [P, inference] Normalised Ramanujan constants: 2√23/24 ≈ 0.400 (Δ of C24+T24) and 2√2/3 ≈ 0.943 (Δ of C3+T3, 3-regular tree).
- [V] The usual Clifford+T set uses the order-8 element T = diag(1, e^{iπ/4}); that Clifford+T generates an S-arithmetic group is attributed to [KMM13b] (§1). The paper's super-gates replace T by an involution; it proves **nothing** about operators built from the order-8 T gate.
- [V] §5.1 (non-normal example): for S = {Tc : 1 ≠ c ∈ C}, k = |S| = |C| − 1, Spec(T_S|L²₀(PU(2))) ⊆ {|λ| = 1/√k} ∪ {±1/k}, the spectrum of the non-backtracking walk on the (k+1)-regular tree; T_S is not normal and W_S = 1 (§5.1, eqs. 5.2–5.3).
- [P] (5.3) (garbled display, reconstructed and checked at r = 0, 1): W_{S^r} = sqrt( (r²(k−1)² + 2k + r(k−1)·sqrt(r²(k−1)² + 4k)) / (2k^{r+1}) ) = O(r(k−1)/k^{r/2}); so ‖P^r‖ decays at rate k^{−r/2} = r(P)^r although ‖P‖ = 1. It is derived from the 2×2 Iwahori-fixed blocks of tempered principal-series representations (§5.1).
- [P] Remark 3 to Prop. 3.1: when T_{S,a} is normal one can work eigenvalue by eigenvalue (eq. 3.4), allow a few exceptional eigenvalues and discard very high frequencies, which are small for indicator functions (§3.1).
- [P] Reader's check of (3.6): as printed, W_{S(n)} ≤ n^{1/2} d(n)/|S(n)| with |S(n)| = 8σ(n) gives √p/(4(p+1)) for n = p, a factor 8 below the normalised LPS value 2√p/(p+1); the factor 8 is the unit group {±1, ±i, ±j, ±k}. This looks like a typo; the paper's conclusions are up to constants, so they are unaffected.

## Verified quotes
> "To each of the symmetry groups of the Platonic solids we adjoin a carefully designed involution yielding topological generators of PU (2) which have optimal covering properties as well as efficient navigation." — §Abstract

> "The key feature that was needed for a Golden-Gate construction was that the corresponding S-arithmetic unit quaternion group act transitively on the vertices of the corresponding (q + 1)regular tree (here q is a prime power). The extra “miracle” that is needed here is that the group act transitively on the edges." — §1

> "The Clifford gates form a finite subgroup C24 of order 24 in G and to make the set universal one ... needs to add an extra element of G. The popular choice is the order 8" — §1

> "That these generate an S-arithmetic group was shown in [KMM13b], see also [Sar15d]." — §1

> "(Note: These generate a finite index subgroup of the usual “Clifford plus T” group but the latter has redundancies in that the circuits for the exactly synthesizable elements are not unique. For our choices, it is.)" — §1

> "νs defines a right convolution operator TS,a on L2 (L) by" — §3.1

> "W ≤ 1 and we estimate the covering properties of S in terms of the spectral norm W ." — §3.1

> "and hence from Proposition 3.1, W ≥ 4|S| or W ≥ 2|S|1/2 . In our applications W will be" — §3.1

> "If TS,a is normal and hence diagonalizable with an o.n.b. φj , j = 1, 2, . . . of L20 (L), then" — §3.1

> "In the form (3.4) one can allow exceptions to this as long as there aren’t too many such j’s" — §3.1

> "The Ramanujan Conjectures (Deligne’s Theorem [Del74]) imply that (see [LPS87] and also the discussion below)" — §3.2

> "For p and odd prime |S (p)| = 8 (p + 1) and after multiplying on the right by u ∈ U there are (p + 1) solutions." — §3.2

> "It is self adjoint and its eigenvalues λ on L20 (Γ\ (L × XP )) satisfy ... |λ| ≤ (t + 1) N (P )" — §3.2, eq. 3.10

> "In this transitive case L2 (Γ\ (G × XP )) may be identified with functions h on G which are UΓ invariant" — §3.2

> "and according to (3.10) Tk is the kind of operator considered in (3.2), with a sharp spectral bound." — §3.2

> "(A) V-gates: We take p = 5. Then p + 1 = 6 and the generators are 1 ± 2i, 1 ± 2j, 1 ± 2k;" — §3.2

> "(4) ∆ is a Golden-Gate set; namely, it acts simply transitively on the vertices of XP , and thus is a free product of |C| copies of Z/2Z." — §4, Prop. 4.1

> "which corresponds in P U (2) to the Clifford group" — §4.1.3

> "For P = 5 − 2 , there is a (unique) continuous isomorphism ... = Q23 , which" — §4.1.3

> "gives the super-golden-gate set Γ = hC24 , T24 i, which is the full {P }-arithmetic group in O." — §4.1.3

> "3-gates (ramified P ). For the prime P =" — §4.1.3

> "This should be compared with [LPS86, Thm. 1.3], which asserts that for any symmetric set S 0 ⊆ P U (2) of size k ... 2√k − 1" — §5.1

> "While the latter bound corresponds to the spectral radius of the random walk on the Cayley graph of a free group, the bound √1k in (5.2) is the spectral radius of the random walk on a free semigroup." — §5.1

> "One should note, however, that TS is not normal, so that (5.2) is not enough to determine the spectral norm WS . In fact, it turns out that WS = 1." — §5.1

> "is contained in that of the NBRW on a (k + 1)regular tree, which is {λ ∈ C | |λ| = 1/ k} ∪ {±1/k}." — §5.1

> "The Ramanujan conjectures imply that every irreducible, infinite-dimensional Iwahori-spherical representation which appears in L2 (P U (2)) is tempered" — §5.1

> "Remark 4.2. Our focus throughout has been on optimal covering exponent and navigation. If one relaxes the class number 1 assumption or that S consists of a single prime, then one loses these optimal features." — §4.1.4

## Methods and evidence
- Data / setting: compact group L = PU(2) (also SU(2) ≅ S³ and products over the real places); S-arithmetic subgroups of definite quaternion algebras with class number one (orders from Kirschmer–Voight's table), acting on Bruhat–Tits trees.
- Baselines: LPS golden gates (LPS86/87); Clifford+T (KMM13); the free-group and free-semigroup bounds as optimal benchmarks.
- Evaluation: proofs; the spectral inputs are cited (Deligne, Jacquet–Langlands, Satake) rather than proved; one numerical figure (the spectrum of a Ramanujan digraph Cayley(PSL2(F23)), Fig. 5.1).
- Artifacts: none (navigation algorithms are referred to [RS15]).

## Limitations and caveats
- The spectral bound (3.10) is stated for the full S-arithmetic group Γ and gives a bound on L²(U_Γ\PU(2)). Statements on all of L²₀(PU(2)) need a group acting simply transitively on vertices (U_Γ = 1). For Δ in Prop. 4.1(4) the paper never checks that (3.10) applies: temperedness at level Δ needs Δ to be a congruence subgroup, which is not discussed. Every bound for Δ or the V-gates on L²₀(PU(2)) in this note is therefore my inference, backed by LPS86/87 for the V-gates.
- None of the listed gate sets is EGF's family. EGF's six ±π/4 axis rotations are (my identification via the Bloch sphere) the Clifford-conjugates of the order-8 T gate. The paper replaces that T by involutions and analyses no operator built from the order-8 T.
- The display of the LPS lower bound is garbled; it does not say whether "max Spec" is the top of the spectrum or sup |λ| (which matters for EGF's one-sided notion), nor the hypotheses of LPS86 Thm 1.3.
- (3.6) appears to lose a factor 8 (see Key points). This is a reader's check, not confirmed against LPS87.
- Abstract versus body: "efficient navigation" is heuristic, conditional on fast factoring, optimal only for diagonal targets, and 3× the optimal length otherwise (§2, §3.2). "Optimal covering" is optimal *almost*-covering up to log factors; the covering exponent of all balls is not optimal ("big holes", §1). This is a mild overstatement, and it does not touch the spectral claims.
- Read from arXiv v1; the published version may differ.

## Relevance to the questions
- **(i) Notion.** W = ‖T_{S,a}|L²₀‖ (the operator norm, called the "spectral norm") is the notion used for covering. Eigenvalue bounds (3.10) are for self-adjoint Hecke operators (W = spectral radius there). §5.1 separates the notions explicitly for a **non-normal** P = T_S (S = {Tc : c ≠ 1}, a non-symmetric family of right translations of PU(2)): r(P|L²₀) = 1/√k < 1 but ‖P|L²₀‖ = 1, and ‖P^r|L²₀‖ ~ r(k−1)k^{−r/2} → 0. This is a concrete instance, on a compact group, where the norm notion fails, the spectral-radius notion holds, and P^n still converges exponentially, exactly the distinction behind EGF correction C-30. [P, reader's computation from the 2×2 blocks of §5.1] Each block [[s/√k, 0], [(k−1)s/k, 1/(s√k)]] (|s| = 1) has norm exactly 1 but numerical radius ≤ 1/√k + (k−1)/(2k) < 1. So here even the two-sided numerical-range bound |⟨Pf,f⟩| ≤ c‖f‖², c < 1, holds while ‖P‖ = 1. The covering lower bound gives a notion-free fact: W ≥ 1/(2√|S|) for any finite family.
- **(ii) Constants.** (3.10): |λ(T_t)| ≤ (t+1)q^{t/2} on L²₀, so 2√q/(q+1) normalised at t = 1 (exact Ramanujan constant, effective). Golden gates for PU(2) (my normalisation, valid where the vertex group is simply transitive): V-gates (six rotations about the coordinate axes by ±2 arctan 2): 2√5/6 ≈ 0.745; LPS p = 3 example (B) (four involutions): 2√3/4 ≈ 0.866; Δ of C24+T24: 2√23/24 ≈ 0.400; Δ of minimal Clifford C3+T3: 2√2/3 ≈ 0.943. Non-symmetric semigroup S = {Tc}: r = 1/√k (k = 23 for C24: ≈ 0.209; k = 2 for C3: ≈ 0.707), norm 1, explicit ‖P^r‖ (5.3). Lower bounds: any symmetric k-set has max Spec ≥ 2√(k−1)/k (LPS86, quoted), and any finite family has W ≥ 1/(2√|S|). **For EGF's ±π/4 axis rotations the paper gives no upper bound.** What it implies: ‖P|L²₀(S²)‖ ≥ 2√5/6 ≈ 0.745 (via the LPS lower bound, if "max Spec" is sup |λ|), and the family generates the Clifford+T group, which is S-arithmetic at P = (√2), q = 2. The six-rotation average is not a Hecke operator there, because the vertex stabiliser C24 does not act simply transitively on the 3 neighbours.
- **(iii) Computation.** No numerical gap computation. Covering is derived from W through an L² variance argument. Remark (3.4) notes that for normal P one can bound the gap frequency by frequency and drop high frequencies, which is the harmonic-truncation idea, but only qualitatively.
- **(iv) Lean.** (a) Provable from Mathlib (measure theory, L² of a probability space): the covering lemma Prop. 3.1 and its corollary ‖P|L²₀‖ ≥ 1/(2√p) for any p measure-preserving maps of a non-atomic probability space. This is a cheap, general **lower** bound on the norm, i.e. an upper bound on any gap. (b) A cited Prop `LPS_V_gates`: for the six rotations R_{e_i}(±2 arctan 2), i = 1, 2, 3, of S², ‖P|L²₀(S²)‖ ≤ 2√5/6. Hypotheses: none beyond the explicit generators; cite LPS86/87, with this paper as secondary. The S² transfer needs L²(S²) ⊂ L²(SO(3)) to contain the same nontrivial irreducibles (integer spin), which is representation theory not in Mathlib. (c) A cited Prop `LPS_lower`: for any symmetric k-subset S of SO(3), sup of the spectrum on L²₀ ≥ 2√(k−1)/k. Check the precise statement in LPS86 Thm 1.3 before stating it. (d) A Lean-checkable counterexample for C-30's distinction would need §5.1's operator, which depends on the arithmetic of Iwahori–Hecke modules. It is not a good Lean target; a finite-dimensional non-normal matrix with the same norm/radius pattern would do the same job.

## Contradictions and tensions
- [[benoist2014spectral]] cites §5.1 here as a published counterexample to the "only if" half of Benoist–de Saxcé's Remark 1, which reduces a non-symmetric μ to a symmetric one through spectral radii. My reading supports that: r(T_S|L²₀) = 1/√k < 1 while W_S = ‖T_S|L²₀‖ = 1, so r(T_S T_S*) = ‖T_S‖² = 1. Consistent, and mirrored there.
- [[gamburd1999spectra]] agrees on the V-gates / z₅ constant 2√5/6 (cited from LPS by both) and on the lower bound 2√(k−1)/k for any symmetric k-set. It also resolves this note's ambiguity: its route (weak convergence of block spectra to the Kesten measure) bounds the **top of the spectrum**, so the lower bound constrains even EGF's one-sided constant. Consistent.
- [[bekka2015spectral]] finds the same norm-1 / radius-<1 split for EGF's affine {S, T} family on 𝕋², the same phenomenon as §5.1 here. Consistent.
- Internal: (3.6) versus the normalised LPS constant (factor 8; see Limitations).

## Open questions
- Does the averaging operator of EGF's six ±π/4 axis rotations (Clifford-conjugates of the T gate) have an explicit Ramanujan-type bound on L²₀(S²)? Its group is the Clifford+T group ({√2}-arithmetic, 3-regular tree), but the operator mixes the vertex stabiliser C24 non-trivially. A route: express it through Hecke operators on L²(Γ\(G × G_p)/K′) for a deeper level K′ on which C24 acts freely, then use temperedness. Kliuchnikov et al. or Evra–Parzanchevski may have this.
- Is Δ = ⟨cTc⁻¹⟩ (Prop. 4.1(4)) a congruence subgroup in each example, so that the Ramanujan bound 2√q/(q+1) holds on all of L²₀(PU(2))?
- What exactly does LPS86 Thm 1.3 assert (top of spectrum or spectral radius; hypotheses on S′)? [[gamburd1999spectra]] gives an independent top-of-spectrum version through the Kesten measure, which may be enough for lean-egf.
- Would substituting the V-gates (±2 arctan 2 about the axes) for EGF's ±π/4 rotations give EGF an S² family with a citable, optimal constant 2√5/6?

## Leads for next round
- term: golden gates; super-golden gates; Ramanujan digraph; non-backtracking random walk (NBRW); Iwahori–Hecke algebra; strong approximation on spheres; covering exponent; "spectral norm W".
- cited: [LPS86] Lubotzky–Phillips–Sarnak, Hecke operators and distributing points on the sphere I (CPAM 1986), Thm 1.3, the lower bound for any symmetric set; [LPS87] Hecke operators and distributing points on S² II (CPAM 1987), the explicit S² bound for V-gates / LPS rotations; [LP16] Lubetzky–Peres, Cutoff on all Ramanujan graphs (NBRW spectral analysis); [LLP17] Lubetzky–Lubotzky–Parzanchevski, Random walks on Ramanujan complexes and digraphs (non-normal operators, norm vs spectral radius); [KMM13b] Kliuchnikov–Maslov–Mosca (Clifford+T is S-arithmetic); [Sar15d] Sarnak letter on Solovay–Kitaev and Golden Gates; [KBRY15] Kliuchnikov–Bocharov–Roetteler–Yard (general S-arithmetic gate sets); [DSV03] Davidoff–Sarnak–Valette (elementary Ramanujan graphs, for a Lean-friendly proof route).
- author: Parzanchevski; Evra (golden gates in PU(3)); Lubetzky; Sardari (optimal strong approximation, covering exponent).
