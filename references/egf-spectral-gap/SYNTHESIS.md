# Synthesis — spectral gaps of EGF generator families, for a Lean estimator

> **Round 4** (2026-12-10, DEC-305 (1)) adds the section "Q5–Q8 — state-dependent weights αᵢ(x)"
> at the end: 16 more papers read and 1726/1726 quotes verified over the KB. The sections below it are
> unchanged.

Commissioned by DEC-298 (3) and DEC-299 (2026-12-09). Three rounds, 39 papers read (plus one
unresolvable letter read as a lead), 1208/1208 quotes verified. Every statement cites keys and carries:
- a **claim grade**:
  - `[V]` verified quote in the note;
  - `[P]` paraphrase of the full text;
  - `[S]` known only through a secondary source;
  - `[D]` a derivation by a reader or the reviewer, not stated by any paper. A `[D]` is an open item
    until a source or a Lean proof backs it; it is never a cited input.
- a **confidence**:
  - **high**: several T1/T2 sources agree;
  - **medium**: one T2 or several T3;
  - **low**: T3/T4 only, contested, or `[D]`.

Notation: a family Φ₁…Φ_p of λ-preserving maps, weights αᵢ, P f = Σαᵢ f∘Φᵢ, P₀ = P|L²₀(λ), and
Γ = ⟨Φᵢ⟩ with μ = Σαᵢδ_{Φᵢ}.

---

## Q1 — notions, and how they relate

**Six notions** are in use. The first four are properties of P₀; the last two are properties of the
action of Γ.

| # | notion | definition | sources |
|---|---|---|---|
| N1 | one-sided (Rayleigh) | ∃c<1: Re⟨P₀f,f⟩ ≤ c‖f‖², i.e. the gap of (P+P*)/2 | wang2013criteria `[V]`; bourgain2012spectral intro (λ₁(z) < 2k) `[V]`; lean-egf's `HasBGSpectralGap` |
| N2 | norm | ‖P₀‖ < 1 | roberts1997geometric Thm 2(ii) `[V]`; bekka2015spectral §1 `[V]` |
| N3 | spectral radius | r(P₀) < 1, equivalently ∃N ‖P₀^N‖ < 1 | kontoyiannis2011geometric `[P]`; conze2013ergodicity "(SG)" `[V]`; benoist2014spectral Def 2.1 `[V]` |
| N4 | singular value | inf‖(I−P)f‖ over unit f ∈ L²₀ > 0 | chatterjee2025spectral Def 1.1 `[V]` |
| N5 | no almost-invariant vectors / Kazhdan pair | ∃κ>0 ∀f∈L²₀ ∃i ‖f∘Φᵢ − f‖ ≥ κ‖f‖ | schmidt1981amenability, bekka2015spectral, bekka2016spectral `[V]` |
| N6 | strong ergodicity | no non-trivial almost-invariant sets | schmidt1981amenability `[V]` |

### Implications (confidence high unless marked)

- **N3 ⇒ N5 always.** **N5 ⇒ N3** holds iff supp μ lies in no coset of ker χ, for every non-trivial
  character χ of Γ realised by an eigenfunction in L²(X) (Cor. 3.12, via Jones–Schmidt).
  `[V conze2013ergodicity]`. For the torus and sphere families of record that character set is trivial,
  so N5 ⇔ N3 for any positive weights. A second, independent route for tori: bekka2016spectral
  Ex. 9.4 + Thm 5.7 `[V/P]`.
- **Aperiodic μ** (support in no coset of a proper subgroup): N2 ⇔ N3 ⇔ N5
  `[V bekka2015spectral §1 citing BHV G.4.2; bekka2016spectral Prop. 3.4]`. **EGF's families of record
  are periodic.** {S, T} and {S^{±1}, T^{±1}} both lie in a coset of the kernel of χ(S) = χ(T) = −1
  `[D bekka2015spectral note]`.
- **Self-adjoint P** (symmetric families): N2 ⇔ N3, ‖P₀‖ = r(P₀) `[V roberts1997geometric;
  kontoyiannis2011geometric Lemma 2.2]`. N2 = N1 plus a bound on the bottom of the spectrum.
- **N1 ⇔ N5 for Koopman averages with all αᵢ > 0.** The identity
  Re⟨P₀f,f⟩ = ‖f‖² − ½Σαᵢ‖f∘Φᵢ − f‖² gives ½·min αᵢ·κ² ≤ 1 − c ≤ ½κ².
  - `[D conze2013ergodicity note]`, confirmed by anshu2026depth Lemma 2.4 (λ_max ≤ 1 − K²/(2|S|))
    `[V]`.
  - With laziness or an odd relation, the bottom end is controlled too (anshu2026depth Lemmas 2.7,
    2.12) `[V]`.
  - Confidence high.
- **N2 for μ is N1 for the symmetric measure μ̌*μ**: ‖P₀‖² = ‖P₀*P₀‖, and P₀*P₀ is the average over
  the "difference family" {Φⱼ⁻¹Φᵢ} `[V sowik2023calculable (51); oszmaniec2020epsilon Lemma 4;
  varju2013random]`. So ‖P₀‖ < 1 iff ⟨Φᵢ⁻¹Φⱼ⟩ acts with no almost-invariant vectors `[D]`.
  Confidence high.
- **N5 ⇒ N6 always, and the converse fails** (Example 2.7, free group on 3 generators)
  `[V schmidt1981amenability; bekka2016spectral Ex. 7.10]`. The converse holds for affine actions on
  nilmanifolds `[V bekka2015spectral Cor. 2]`.
- **N4 vs N1.** ½γ_A ≤ γ ≤ √(2γ_A), where γ_A is the N1 gap; a reader sharpens the lower bound to
  γ ≥ γ_A `[V/D chatterjee2025spectral]`. Confidence medium.

### What gives convergence

- **Pⁿ → 0 exponentially on L²₀ ⇔ N3**, because r(T) = inf‖Tⁿ‖^{1/n}
  `[V roberts1997geometric Remark 1]`. Confidence high.
- A radius bound alone gives no finite-n rate. With r-normality, ‖Pᵗ‖ ≤ C·t^{r−1}·ρᵗ, and r is not
  bounded by the degree `[V/P lubetzky2017random]`. Confidence medium. **The finite-n certificate is
  therefore ‖P₀^m‖ ≤ c < 1 for an explicit m**, which gives ‖P₀ⁿ‖ ≤ c^{⌊n/m⌋} and r ≤ c^{1/m}.
- **N2** gives ‖P₀ⁿ‖ ≤ ρⁿ directly.
- **N1 gives only Cesàro convergence**: ‖(1/n)Σ_{k<n}P^k g − μg‖ ≤ 2τ‖g − μg‖/n
  `[V chatterjee2025spectral Lemma 3.1]`, i.e. ≤ 2‖g‖/(n(1−c)) in the EGF normalisation `[D]`. It
  also contracts the lazy chain (I+P)/2. It says nothing about Pⁿ itself. Confidence high.

### Counterexamples (each has ‖P₀‖ = 1 and r(P₀) < 1)

| family | why ‖P₀‖ = 1 | source |
|---|---|---|
| {S, T} on T², uniform | TS⁻¹ has order 3, so f = e_{(1,0)} + e_{(−1,1)} + e_{(0,−1)} satisfies f∘S = f∘T | `[D bekka2015spectral note, checked by hand]` |
| any two rotations a, b of S² | f(x) = ⟨x, axis(ab⁻¹)⟩ | `[D benoist2014spectral note]` |
| uniform two-gate set in PU(d) | the adjoint-block witness | `[D oszmaniec2020epsilon note]` |
| F₂ with μ uniform on {a, b} | — | `[V bekka2016spectral Rem. 3.21]` |
| the non-normal operator of PS §5.1 on L²₀(PU(2)) | spectrum on |λ| = 1/√k, W_S = 1, ‖P^r‖ ~ r·k^{−r/2} | `[V parzanchevski2017super]` |

Two finite chains make the same point. Chatterjee's deterministic rotation has N4 > 0 but never mixes
`[V chatterjee2025spectral]`. A bipartite graph has a one-sided λ₂ bound without mixing
`[P hoory2006expander]`.

**Contested.**
- benoist2014spectral Remark 1 ("r(T_μ) < 1 ⇔ r(T_μT_μ̌) < 1") is false in the "only if" direction;
  the counterexamples above refute it. Its main theorem survives through another reduction.
  `[C, benoist2014spectral vs parzanchevski2017super]`
- Introductions that equate a gap with r < 1 for merely adapted μ, or with ‖T‖ < 1 for a fixed set,
  are over-statements (bekka2016spectral, boutonnet2018local, oszmaniec2020epsilon §V).

**Consequence for C-30.** lean-egf's `HasBGSpectralGap` is N1. For symmetric families it upgrades to
N2 = N3 once the bottom of the spectrum is bounded. For non-symmetric families, N1 gives only Cesàro
rates; N3 needs conze2013ergodicity Cor. 3.12 (ineffective) or an explicit power contraction.

---

## Q2 — which families have a gap, and with what constants

### Obstructions (confidence high)

- **Amenable groups.** Γ amenable ⇔ no ergodic action of Γ is strongly ergodic
  `[V schmidt1981amenability]`. No action of a countable amenable group on a non-atomic probability
  space has a gap `[V bekka2015spectral, citing JuRo79]`.
  - So the following have **no gap in any sense N1–N6**: translation-only families on T^d, rotations
    of S¹, any single map, and any abelian or virtually solvable family `[D]`.
  - The mechanism for translation families: P₀ is the Fourier multiplier
    m(k) = Σαᵢ e^{2πi⟨k, bᵢ⟩}, and sup_{k≠0}|m(k)| = 1 by simultaneous Dirichlet approximation `[D]`.
- **ℝ²** (EGF family (c)), every notion fails.
  - "If d ∈ {1, 2}, then Isom(ℝ^d) is nilpotent and thus the local spectral gap property never holds"
    `[V boutonnet2018local]` (solvable for d = 2, notes the reader).
  - An infinite-measure action has no gap ⇔ r = 1 for every μ `[V bekka2016spectral Thm 5.7]`.
  - Translations act on L²(ℝ²) as multipliers with sup|m| = 1 `[D]`. Only polynomial decay
    (local-limit type) remains `[P conze2013ergodicity §3]`.
  - The literature offers nothing better for ℝ².

### Affine families on T² (the families of record)

| family (uniform weights) | translations | result | notion | grade | confidence |
|---|---|---|---|---|---|
| any family whose linear parts generate a non-amenable Γ ⊂ GL₂(ℤ) | any | r(P₀) = r(λ_Γ(μ)) < 1 | N3 | `[V bekka2016spectral Thm 5.7, Ex. 9.4; V conze2013ergodicity Cor. 3.12]` | high |
| same | none | ‖P₀‖ = ‖λ_Γ(μ)‖ exactly, for every μ | N2 | `[V bekka2016spectral Ex. 9.4]` | high (T2 survey; mechanism in shalom2000explicit) |
| same | any | ‖P₀‖ ≤ ‖P₀ without translations‖ | N2 | `[V bekka2015spectral Prop. 19]` | high |
| shears by 2, [[1,2],[0,1]], [[1,0],[2,1]] and inverses | none / any | = √3/2 / ≤ √3/2 ≈ 0.866 | N2 | Kesten's free-group value `[V as quoted in shalom2000explicit, bekka2016spectral]` + the rows above | high |
| **EGF's minimal four moves {S^{±1}, T^{±1}}** | any | **‖P₀‖ ≤ 0.98248**, so two-sided gap ≥ 0.0175 | N2 | ρ(PSL₂(ℤ), uniform {r, u, ū}) < 0.976642 `[V pardo2018cone Thm 4.3, certificate re-checked in exact rationals]` + Ex. 9.4 + Prop. 19 + two elementary steps (S⁻¹ = −S kills the odd part; ½δ_r + ¼δ_u + ¼δ_ū = ¾ν₃ + ¼δ_r) `[D]` | medium (Pardo is T3, single source; uncertified box numerics 0.9671–0.9725 agree) |
| {(ST)^{±1}, T^{±1}} | any | ‖P₀‖ ≤ 0.926762 | N2 | pardo2018cone Thm B.3 `[V]` + `[D]` | medium |
| {S^{±1}, T^{±1}} / unit shears | any | one-sided gap ≥ 1/4608 / ≥ 1/512, hence ‖P₀‖ ≤ 1 − gap (see the domination lemma, Q3) | N1 → N2 | Burger's four-cone Lemma 2.2 + Claim 2 inside shalom1999bounded's proof of relative (T) (F, ε = 1/10, Thm 2.1 `[V]`), applied on ℤ²∖{0} `[D]` | low–medium (elementary, unreviewed transfer) |
| {S, T} (two moves) | any | ‖P₀‖ = 1, r(P₀) < 1 | N2 fails, N3 holds | Q1 counterexamples | high |
| mixed families: pure translations of total weight w plus linear moves μ_lin (e.g. the RL torus family of EGF, legacy main.tex l.440) | any | ‖P₀‖ ≤ w + (1−w)‖λ_Γ(μ_lin)‖ < 1 when μ_lin generates a non-amenable group | N2 | Prop. 19 applied to p_a μ = wδ_e + (1−w)μ_lin `[D]` | medium |

**Margulis–Gabber–Galil.** For the discrete tori ℤ_n² with the shears by 2 and unit shifts,
λ ≤ 5√2/8 ≈ 0.884 for all n; the survey proves 7.3/8 in full `[V hoory2006expander §8]`. Confidence
high.

**Bekka–Guivarc'h Theorem 5** (lean-egf already carries it as a named Prop): no gap ⇔ a non-trivial
invariant factor torus with amenable projected linear part. It is ineffective (Remark 34) `[V]`.

### Affine families on T^d, d ≥ 3

- For SL_n(ℤ) with the elementary generators E_ij^{±1} (|S| = 2n(n−1)), Δ² − λΔ is a sum of squares
  with Laplacian gap ≥ 0.157999(n − 2) for every n ≥ 3, and
  κ ≥ √(0.157999(n−2)/(n²−n)) `[V kaluba2018property Prop. 5.2, Cor. 4.2, Rem. 5.4]`.
- SL₃(ℤ) directly: λ ≥ 0.27990 at radius 2 `[V kaluba2018certifying]`, with
  netzer2014kazhdan and fujiwara2017computing agreeing.
- Older explicit constants: Kassabov (64√n + 2850)⁻¹ proved, (42√n + 860)⁻¹ sketched; Shalom
  (20ν_n)⁻¹ `[V kassabov2005kazhdan, shalom1999bounded; internal inconsistencies in Kassabov — check
  the journal version]`.
- Consequence for EGF tori with the elementary linear moves and any translations:
  ‖P₀‖ ≤ 1 − λ_d/(2d(d−1)), e.g. ≤ 0.976675 at d = 3 `[D kaluba2018property note]`, using the
  domination lemma of Q3. Confidence medium.
- For d ≥ 3 the frequency stabilisers are non-amenable, so the Kesten route of d = 2 does not apply;
  property (T) does `[P]`.

### Compact groups and S²

- **Dense subgroups with algebraic entries.**
  - Bourgain–Gamburd: g₁…g_k ∈ SU(d) algebraic, generating a dense subgroup ⇒ for the symmetric
    ν = (1/2k)Σ(δ_{g_i} + δ_{g_i⁻¹}), ‖f*ν‖ ≤ (1−ε)‖f‖ on L²₀ (eq. (10.2): **two-sided**, stronger
    than the introduction's one-sided form). ε depends on the generators and is ineffective
    `[V bourgain2012spectral]`. Confidence high.
  - Benoist–de Saxcé: any compact connected simple Lie group, any adapted μ with Ad g algebraic, **no
    symmetry needed** ⇒ r(T_μ|L²₀(G)) < 1 `[V benoist2014spectral Thm 1.2]`. It applies directly in
    SO(3) and restricts to S² `[D]`. Confidence high.
- **No effective tail.**
  - gap_r ≥ c·gap_{r₀}·log^{−A} r (A = 2 for SO(3)), with existential c and r₀
    `[V varju2013random]` (T1 after round 2).
  - Słowik–Sawicki's computable version decays in t and uses uncomputed Solovay–Kitaev constants and
    floats `[V sowik2023calculable]`.
  - Approximate t-designs give ε-nets, not the gap `[V oszmaniec2020epsilon]`.
  - Confidence high that no effective general tail exists in the literature.
- **LPS V-gates** (six rotations about the coordinate axes by angle arccos(−3/5), from 1+2i, 1+2j,
  1+2k): Ramanujan, ‖P₀‖ = 2√5/6 = √5/3 ≈ 0.745 at every degree. `[S]` via gamburd1999spectra and
  parzanchevski2017super (the LPS primary texts have no open copy). Confidence medium.
- **Lower bound for any symmetric k-set**: ‖T_S|L²₀‖ ≥ 2√(k−1)/k `[S LPS86 Thm 1.3, via
  parzanchevski2017super]`. Confidence medium.
- **EGF's six ±π/4 axis rotations.**
  - Algebraic and dense, so they have a gap in senses N1 = N2 = N3; the family is symmetric. The gap
    is ineffective (BG / BdS).
  - Group structure: ⟨H, T⟩ = U₂(ℤ[1/√2, i]) `[V kliuchnikov2012fast Thm 1]`, so the six generate the
    image of U₂(ℤ[1/√2, i]) in SO(3) ⊂ SO₃(ℤ[1/√2]) `[D]`. That this is all of SO₃(ℤ[1/√2]) = G(4,8),
    acting on the 3-regular tree with the walk projecting to simple random walk, comes from a T5 lead
    (anon2015letter, Sarnak) and an exact finite check (word growth s(n+1) = 2s(n) + 24) `[D]`.
  - Hence the Kesten radius is 2√2/3, and **every gap of this family is ≤ 1 − 2√2/3 ≈ 0.057** `[D]`.
    Confidence low–medium.
  - Equality ‖P₀‖ = 2√2/3 would follow from temperedness at the prime √2 of the definite quaternion
    algebra over ℚ(√2); no resolvable source states it `[D, conditional]`.
  - No source bounds this family explicitly. Automorphic bounds control Hecke operators only on
    functions invariant under the finite vertex stabiliser `[V evra2022ramanujan Cor. 4.3]`; on
    octahedrally invariant functions the six-rotation average is ⅓·(tree adjacency) `[D]`.
  - **This family is a poor expander next to the V-gates.**
- **Two rotations** (EGF's second sphere family): ‖P₀‖ = 1 always `[D]`. r(P₀) < 1 when they are
  algebraic and dense `[V benoist2014spectral]`. For Haar-random pairs, a zero-one law (null or conull;
  meagre or comeagre) with the alternative open `[V pikhurko2026zero]`.

### Kesten (classic, no open copy)

For F_m free on S, μ uniform on S ∪ S⁻¹: ‖λ(μ)‖ = √(2m−1)/m. This is the optimal uniform bound for a
symmetric 2m-set `[V as quoted in shalom2000explicit; proved in bekka2016spectral by Friedman's
argument]`. For non-symmetric μ off amenable subgroups, r < 1 (Derriennic–Guivarc'h, as cited)
`[V shalom2000explicit Thm C]`.

---

## Q3 — computing and certifying, and the side of each bound

| method | what it certifies | side | sources | Lean |
|---|---|---|---|---|
| **M1 test function** (Rayleigh quotient, residual ‖(P−λ)g‖ ≤ τ) | ‖P₀‖ ≥ Re⟨P₀f,f⟩/‖f‖², or ≥ \|λ\| − τ | **upper bound on the gap** (any notion) | gouezel2013numerical; colbrook2021rigorous (ResDMD residuals) `[V]`; kassabov2005kazhdan's test function √(2/n) `[V]` | Mathlib-ready (`rayleighQuotient_le_norm`); exact on trigonometric / polynomial f |
| **M2 finite block, exact LDLᵀ** | cI − B ⪰ 0 for a symmetric block B | **lower bound on the gap of that block only**; a full lower bound needs a tail theorem | jeong2026formalizing `posSemidef_real_of_LDLt` `[V]`; martindorel2016reflexive (Coq, float Cholesky + Rump bound) `[V]` | template exists (Lean 4, `decide +kernel`, blocks ≤ 8×8 measured) |
| **M3 positive potential / Schur test / Nagnibeda certificate** on an infinite graph (ℤ^d∖{0}, or a Cayley graph via cone types) | ‖K‖ ≤ ρ for a nonnegative symmetric K with Kφ ≤ ρφ pointwise | **lower bound on the two-sided gap**, for all translations at once (domination) | pardo2018cone Lemma 4.1, Thm 4.3 `[V]`; gouezel2013numerical (Nagnibeda via Gabber's lemma) `[V]`; hoory2006expander §8 (Gabber–Galil weighted AM–GM) `[V]` | elementary ℓ² proof; the certificate is finite (cone types / homogeneous weights + rational constants) |
| **M4 Burger cone lemma** | explicit Kazhdan pair on ℤ²∖{0} | **lower bound on the one-sided gap**, which becomes two-sided through domination | shalom1999bounded Lemma 2.2 `[V]`, transfer `[D]` | pure combinatorics + Parseval; no computer |
| **M5 group-ring SOS** (Ozawa) | Δ² − εΔ = Σξᵢ*ξᵢ in ℚ[Γ] | **lower bound on the one-sided gap in every unitary representation** of a group with (T) | ozawa2014noncommutative, netzer2014kazhdan, kaluba2018certifying, kaluba2018property `[V]` | needs a star on `MonoidAlgebra` (absent); exact rational identity + LDLᵀ of the Gram matrix; **applies only to d ≥ 3 tori** (no EGF family on T² or S² has (T)) |
| **M6 Kesten + weak containment** | ‖P₀‖ ≤ ‖λ_Γ(μ)‖ | **lower bound on the gap** | bekka2016spectral Ex. 9.4, shalom2000explicit Prop. 2.4 `[V]` | cited Props; the regular-representation norm still needs M3 |
| **M7 power contraction** | ‖P₀^m‖ ≤ c for an explicit m, via N1 of the symmetric family (P^m)*P^m (words of length m) | **lower bound on N3** (and finite-n decay) | roberts1997geometric Remark 1 `[V]`; lubetzky2017random `[V/P]` | reduces C-30 to M2–M5 on a symmetric family |
| **M8 type-system lower bounds** (Gouëzel) | ρ ≥ value from a finite Perron–Frobenius matrix | upper bound on the gap | gouezel2013numerical `[V]` | finite matrix |
| **M9 floating-point truncations, GJS numerics, Słowik–Sawicki tables** | nothing | uncertified | gamburd1999spectra, sowik2023calculable `[V]` | — |
| **M10 Monte-Carlo / single-path estimators** | statistical interval for finite ergodic reversible chains | neither side; inapplicable to EGF (atomic kernels, no revisits) | hsu2019mixing `[V]`, `[D]` | — |
| **M11 rigorous Koopman numerics** (ResDMD) | λ is near the spectrum | upper bound on the gap only | colbrook2021rigorous `[V]` | — |

**Domination lemma** (`[D]`, consistent with bekka2015spectral Prop. 19 `[V]`). On T^d, Fourier turns
an affine family into phases times permutations of ℤ^d∖{0}. So
|(P_b f)^| ≤ P_0|f^| entrywise, where P_0 is the operator without translations, nonnegative on ℓ².
For a symmetric linear part, P_0 is self-adjoint and nonnegative, so ‖P_0‖ = sup spec(P_0). Hence **a
one-sided bound for the linear part is a two-sided norm bound for every choice of translations.** This
resolves the bottom of the spectrum for all torus families. Confidence medium; a Lean proof is cheap.

**Side summary.** Upper bounds on a gap are easy and computable: M1, M8, any block. Certified lower
bounds need one of:
- a structure theorem (M3 / M4 / M5);
- an arithmetic tail (LPS);
- a cited ineffective Prop, which gives existence only.

On S², the only certified full lower bounds in the literature are for arithmetic (Ramanujan) families
`[S]`.

---

## Q4 — formal proof: what exists

- **Lean 4 / Mathlib** (pin `fabf563a`; full inventory with file:line in
  `rounds/mathlib-inventory.md`).
  - Present:
    - Koopman isometries (`Lp.compMeasurePreservingₗᵢ`);
    - Fourier bases with Parseval on `AddCircle` and `UnitAddTorus` (`mFourierBasis`);
    - Rayleigh quotients, and ‖T‖ = sup|R_T| for symmetric T;
    - ρ = ‖T‖ for self-adjoint T over ℝ or ℂ (`ContinuousLinearMap.spectralRadius_eq_nnnorm`);
    - ρ ≤ ‖Tⁿ‖^{1/n} over any field (`spectrum.spectralRadius_le_pow_nnnorm_pow_one_div`);
    - Gelfand's formula, over ℂ only;
    - the von Neumann mean ergodic theorem;
    - `Matrix.PosSemidef`, LDL (decomposition, not certification), Gram matrices, Gershgorin;
    - SL₂(ℤ) = ⟨S, T⟩ (`SpecialLinearGroup.SL2Z_generators`);
    - Følner filters.
  - Absent:
    - an L²₀ object; adjoint of Koopman = Koopman of the inverse; kernels as L² operators;
    - numerical range, min-max, an infinite-dimensional spectral theorem;
    - Peter–Weyl, spherical harmonics, Wigner-D matrices, irreducibles of SU(2)/SO(3);
    - property (T), Kazhdan constants, expanders, an amenability class;
    - a star on `MonoidAlgebra`;
    - Cholesky, Sylvester's criterion;
    - interval arithmetic with tactic support. `polyrith` is retired.
- **Lean, outside Mathlib.**
  - `posSemidef_real_of_LDLt`: exact rational LDLᵀ ⇒ real PSD, `decide +kernel`, no
    `native_decide` `[V jeong2026formalizing]`.
  - Morrison's `sos` package (rational LDLᵀ) `[S; web record, unread]`.
  - girving/interval (conservative interval arithmetic on software floats) `[web record, unread]`.
  - Lean-PEP and the Vasc / Dittert certificates (exact rational SOS/LDLᵀ) are screened in and unread.
- **Isabelle/HOL.** AFP `Expander_Graphs` (Karayel, 7054 LoC): the Margulis–Gabber–Galil bound
  λ_a ≤ 5√2/8 on finite graphs, following hoory2006expander §8, with both λ_a (two-sided) and λ₂
  (one-sided) defined variationally `[V karayel2025derandomization]`. Which exact graph the AFP
  formalizes is to be checked: the prose says unit shears plus translations.
- **Coq.** ValidSDP: float Cholesky with a verified error bound, a reflexive positivity tactic,
  10–50× slower than native, strict inequalities only `[V martindorel2016reflexive]`.
- **HOL Light.** Flyspeck verified Taylor-interval arithmetic, 2000–4000× slower than C++
  `[V solovyev2013formal]`.
- No formalization of property (T), Ramanujan graphs, spherical-harmonic spectral bounds or L² mixing of
  group actions was found in any prover.

**What a sound estimator needs** (detailed below):
1. an operator-level definition of P₀ with bridges to lean-egf's raw-function definitions;
2. the Q1 implications as theorems;
3. per-space exact reductions (Fourier on T^d; polynomial blocks on S²);
4. kernel-checked certificate checkers for M1–M4, and later M5;
5. a small, explicit set of cited Props for what cannot be proved (ineffective theorems, Kesten, Pardo's
   constant, LPS).

---

## What the literature does not settle

1. **An effective tail for harmonic truncation on S² / SU(2)** for non-arithmetic families. No theorem
   turns finitely many blocks into a certified gap on all of L²₀ (varju2013random,
   sowik2023calculable, oszmaniec2020epsilon).
2. **An explicit bound for EGF's six ±π/4 rotations.**
   - Only the upper bound on the gap 1 − 2√2/3 ≈ 0.057, and it rests on a T5 lead plus a finite
     check.
   - Equality needs temperedness at √2 for the quaternion algebra over ℚ(√2), with no resolvable
     source.
3. **The LPS constants** (√5/3 for the V-gates; the 2√(k−1)/k floor) are `[S]`. The primary texts
   (CPAM 1986/87) have no open copy.
4. **The exact value of ‖λ_{SL₂(ℤ)}(μ)‖ for {S^{±1}, T^{±1}}**: only the bracket [√3/2-type floor,
   0.98248], the upper end resting on one T3 certificate. A weighted Nagnibeda certificate for the
   exact EGF weights would sharpen it.
5. **State-dependent weights αᵢ(x)**: no L² gap theory found. conze2013ergodicity's Open Question 3
   stands.
6. **Non-symmetric finite blocks**: no certificate of r < 1 from blocks. A Lyapunov inequality
   PᵀXP ≺ ρ²X is a candidate format `[D]`, untested in the literature read.
7. Whether the published versions correct benoist2014spectral Remark 1, Kassabov's constants and
   oszmaniec2020epsilon's non-symmetric claims.
8. Furman–Shalom 1999 (no open copy), the source of the sharp torus ergodic theorems, is unread. Its
   content reaches the KB only through bekka2015spectral, conze2013ergodicity and bekka2016spectral.

## Recommended reading order

1. **bekka2016spectral**: the notions, Prop. 3.4, Ex. 9.4 (‖P₀‖ = ‖λ_Γ(μ)‖ on T²), Thm 5.7.
2. **conze2013ergodicity**: the radius notion and Cor. 3.12.
3. **roberts1997geometric**: norm vs radius, and what needs reversibility.
4. **hoory2006expander §8**: the Fourier-on-ℤ² certificate for affine torus maps.
5. **pardo2018cone** with **gouezel2013numerical**: two-sided certificates for a spectral radius, and
   the S, T number.
6. **shalom1999bounded**: Burger's cone lemma.
7. **gamburd1999spectra** with **bourgain2012spectral**: S² blocks; effective vs ineffective.
8. **jeong2026formalizing**: the Lean LDLᵀ template.

---

## For the Lean plan

Everything below is a proposal for `lean-egf` targets. Items marked `[D]` are proof obligations for
Lean, not literature facts. Named Props are hypotheses, never axioms (DEC-141 / DEC-187 practice).

### A. Definitions to formalize

1. **`L2Zero μ`**: the closed subspace of `Lp 𝕜 2 μ` orthogonal to constants, built from `Lp.const`
   and `Submodule.orthogonal`. Real first; complex where Gelfand is needed.
2. **`koopman hΦ`**: `(Lp.compMeasurePreservingₗᵢ 𝕜 Φ hΦ).toContinuousLinearMap`.
   **`markovOp α Φ`** := Σ αᵢ • koopman (Φ i), and **`markovOp₀`** its restriction to `L2Zero`.
   Bridge lemmas to `EGF.HasBGSpectralGap`, `HasSpectralGap` and `mixingCoeff`, which use raw `MemLp`
   functions.
3. **Gap notions on an operator T of a Hilbert space:**
   - `OneSidedGap T c` (N1);
   - `NormGap T c` (N2);
   - `PowContraction T m c` := ‖T^m‖ ≤ c < 1 (N3 in certifiable form; the C-30 notion);
   - `SpectralRadiusLt T r`;
   - `IsKazhdanPair U κ` (N5; `HasAlmostInvariantVectors` already exists in `TorusFamilies`).
4. **`differenceFamily`** {Φⱼ⁻¹∘Φᵢ} with weights αᵢαⱼ, and **`wordFamily m`** (all words of length m),
   whose averages are P*P and (P^m)*P^m.
5. **Certificate data types:**
   - `BlockCert` (rational or ℚ(√2) symmetric B, c, L, d with cI − B = L·diag(d)·Lᵀ and d ≥ 0);
   - `PotentialCert` (a finite cone/type structure on ℤ^d∖{0} or on a Cayley graph, with rational
     weights);
   - `TestFnCert` (an explicit trigonometric or polynomial f, and a rational value).
   - `GroupRingSOSCert` comes later, after a star on `MonoidAlgebra`.

### B. Theorems provable from Mathlib now (with sources)

1. P is a contraction that fixes constants and preserves `L2Zero` (`norm_compMeasurePreserving`).
2. The adjoint of `koopman Φ` is `koopman Φ⁻¹` for invertible measure-preserving Φ, so a symmetric
   family has P self-adjoint (`LinearIsometry.adjoint_comp_self`, `compMeasurePreserving_comp`) `[D]`.
3. **Rayleigh–Kazhdan identity** Re⟨Pf,f⟩ = ‖f‖² − ½Σαᵢ‖Uᵢf − f‖², hence N1 ⇔ N5 with
   ½·min α·κ² ≤ 1 − c ≤ ½κ² `[D conze2013ergodicity note; V anshu2026depth Lemma 2.4]`. Also the
   word-length transfer: a Kazhdan constant ε for words of length ≤ L gives ε/L for the generators
   `[V pikhurko2026zero Lemma 2.3]`.
4. Self-adjoint case: N2 ⇔ N3 ⇔ (N1 + bottom bound), via `ContinuousLinearMap.spectralRadius_eq_nnnorm`
   and `norm_eq_iSup_rayleighQuotient` `[roberts1997geometric, kontoyiannis2011geometric]`.
5. ‖P₀‖² = ‖P₀*P₀‖, with P₀*P₀ = markovOp of the difference family, so NormGap c ⇔ OneSidedGap c² of
   the difference family. Likewise for words: PowContraction m ⇔ OneSidedGap of `wordFamily m`
   `[sowik2023calculable (51), oszmaniec2020epsilon Lemma 4, lubetzky2017random note]`.
6. PowContraction ⇒ ‖P₀ⁿ‖ ≤ c^{⌊n/m⌋}, r ≤ c^{1/m}
   (`spectrum.spectralRadius_le_pow_nnnorm_pow_one_div`), and summable L² mixing (already
   `isSummablyL2Mixing_of_pow_contraction`).
7. N1 ⇒ Cesàro rate ‖(1/n)Σ_{k<n}P₀^k‖ ≤ 2/(n(1−c)): the fallback for C-30, via coercivity /
   Lax–Milgram `[chatterjee2025spectral Lemma 3.1]`. Also N1 ⇒ NormGap of (I+P)/2 `[D]`.
8. **Refutations as theorems:**
   - {S, T}: ‖P₀‖ = 1 on L²₀(T²);
   - two rotations of S²: ‖P₀‖ = 1;
   - translation-only families on T^d: no N1 (multiplier + simultaneous Dirichlet approximation;
     Mathlib has the one-dimensional `Real.exists_int_int_abs_mul_sub_le`);
   - translations of ℝ²: no gap.

   `[D; schmidt1981amenability, boutonnet2018local V]`.
9. **Torus Fourier reduction**: L²₀(T^d) ≅ ℓ²(ℤ^d∖{0}) (`mFourierBasis`), with affine maps acting as
   phase × permutation by Aᵀ (`EGF.mFourier_comp_torusAffine`), and the **domination lemma** of Q3
   ⇒ translations never increase ‖P₀‖ `[D; bekka2015spectral Prop. 19 V]`.
10. **Schur-test soundness** (M3): K nonnegative symmetric on a countable set, φ > 0, Kφ ≤ ρφ ⇒
    ‖K‖ ≤ ρ `[D; pardo2018cone Lemma 4.1 V, hoory2006expander §8]`.
11. **Burger cone lemma ⇒ explicit OneSidedGap on T²** for unit shears (≥ 1/512) and for
    {S^{±1}, T^{±1}} (≥ 1/4608), any translations, and NormGap via item 9
    `[D from shalom1999bounded Lemma 2.2 V]`. Sign conditions only (`omega` / `linarith`) plus
    Parseval.
12. **Block-certificate soundness** (M2): cI − B = L·diag(d)·Lᵀ with d ≥ 0 ⇒ B ≤ c·I (`Matrix.le_iff`,
    `posSemidef_iff_dotProduct_mulVec`), reusing jeong2026formalizing's lemma shape. Also a
    perturbation lemma, λ_max(B) ≤ λ_max(B̃) + ‖B − B̃‖, from Rayleigh quotients `[D]`.
13. **Test-function soundness** (M1): Re⟨P₀f,f⟩/‖f‖² ≤ ‖P₀‖ (`rayleighQuotient_le_norm`), and the
    residual lemma ‖g‖ = 1, ‖(P−λ)g‖ ≤ τ ⇒ ‖P₀‖ ≥ |λ| − τ `[colbrook2021rigorous]`.

### C. Results to carry as named cited Props (exact statements)

1. **`BourgainGamburdNorm`**, replacing or strengthening `BourgainGamburdTheorem1`.
   - Hypotheses: d ≥ 2; g₁…g_k ∈ SU(d) with algebraic entries; ⟨gᵢ⟩ dense.
   - Conclusion: ∃ ε > 0, ∀ f ∈ L²₀(SU(d)), ‖f*ν‖₂ ≤ (1 − ε)‖f‖₂, with
     ν = (1/2k)Σ(δ_{gᵢ} + δ_{gᵢ⁻¹}).
   - Source: bourgain2012spectral eq. (10.2) `[V]`. Two-sided, so it gives NormGap = C-30 for
     symmetric sphere families through the existing SU(2) → SO(3) transfer.
2. **`BenoistDeSaxce`**.
   - Hypotheses: G a compact connected simple Lie group; μ a Borel probability on G whose support
     generates a dense subgroup; Ad g has algebraic entries in a fixed basis for every g ∈ supp μ.
   - Conclusion: spectralRadius(T_μ|L²₀(G)) < 1.
   - Source: benoist2014spectral Thm 1.2 `[V]`. Non-symmetric; apply to G = SO(3). The restriction
     to L²₀(S²) ⊂ L²₀(SO(3)) is provable (‖(T|V)ⁿ‖ ≤ ‖Tⁿ‖).
3. **`ConzeGuivarchCor312`**.
   - Hypotheses: Γ a countable group of invertible λ-preserving maps; μ finitely supported with
     ⟨supp μ⟩ = Γ; no almost-invariant vectors in L²₀; supp μ in no coset of ker χ for any
     non-trivial character χ realised by an L² eigenfunction.
   - Conclusion: r(P|L²₀) < 1.
   - Source: conze2013ergodicity `[V]`.
4. **`BekkaGuivarchProp19`**: ‖U⁰(μ)‖ ≤ ‖U⁰(p_a μ)‖ for every probability μ on Aff(T^d)
   `[V bekka2015spectral]`. Optional, since B9 proves it for finitely supported μ. Keep the existing
   `BekkaGuivarchTheorem5`.
5. **`BekkaTorusRegular`**: for Γ ⊂ GL₂(ℤ) and every probability μ on Γ,
   ‖π_{T²}(μ)|L²₀‖ = ‖λ_Γ(μ)‖ `[V bekka2016spectral Ex. 9.4]`. It needs ℓ²(Γ) and λ_Γ as objects.
6. **`KestenFree`**: for F_m free on S and μ uniform on S ∪ S⁻¹, ‖λ(μ)‖ = √(2m−1)/m. Classic
   (kesten1959symmetric, no open copy); `[V]` as quoted in shalom2000explicit, and proved in
   bekka2016spectral by Friedman's argument, so it is a candidate for an eventual proof.
7. **`PardoPSL2Bound`**: ρ(PSL₂(ℤ), uniform on {r, u, ū}) < 0.976642, with r = [[0,−1],[1,0]],
   u = [[1,1],[0,1]] `[V pardo2018cone Thm 4.3; T3]`. Its certificate is a finite cone-type system
   plus 5 rational weights, so it can later be **proved** with B10 once the cone types (Thm 3.3) are
   formalized.
8. **`KalubaKielakNowakSLn`**: for n ≥ 3 and S = {E_ij^{±1}}, Δ_n² − λ_nΔ_n is a sum of hermitian
   squares in ℝ[SL_n(ℤ)] with λ_n = 0.157999(n − 2); for SL₃(ℤ) also λ₃ = 0.2799 at radius 2
   `[V kaluba2018property, kaluba2018certifying]`. Consequence (B3 + B9): ‖P₀|L²₀(T^d)‖ ≤
   1 − λ_d/(2d(d−1)) for the elementary affine moves with any translations `[D]`. A Lean check of the
   SL₃(ℤ) certificate (121-element ball) is a later target (M5).
9. **`LPSVGates`** `[S; flagged]`: for the six rotations about the coordinate axes by angle θ with
   cos θ = −3/5, ‖P₀|L²₀(S²)‖ = √5/3. **`LPSFloor`** `[S]`: for any symmetric k-set of rotations,
   ‖T_S|L²₀(S²)‖ ≥ 2√(k−1)/k. Source: Lubotzky–Phillips–Sarnak 1986/87, via gamburd1999spectra and
   parzanchevski2017super. **Do not use them as hypotheses of a published theorem until the primary
   text is read.**
10. **Not recommended:**
    - `VarjuGapAtScale` (existential constants, useless for certification);
    - a "π/4-family Ramanujan" Prop (no resolvable source; keep it as an open question).

### D. Per-space reductions that make an estimate computable

- **T^d** (exact; the best-supported space).
  - Fourier: P₀ is a phase-weighted permutation operator on ℓ²(ℤ^d∖{0}) along the orbits of the Aᵢᵀ
    (B9).
  - Lower bounds on the gap, valid for all translations at once:
    - d = 2: Burger cone (B11), or a potential certificate on ℤ²∖{0} (B10; homogeneous weights reduce
      to finitely many cones), or `BekkaTorusRegular` + a potential certificate on the Cayley graph
      (C5 + C7);
    - d ≥ 3: C8.
  - Upper bounds on the gap: exact trigonometric test functions (B13).
  - Boxes of frequencies are **not** invariant, so a box gives only the upper-bound side
    (jeong2026formalizing and montealegremora2021certifying notes).
- **S²** (exact blocks, open tail).
  - L²₀(S²) = ⊕_{ℓ≥1} H_ℓ, dim H_ℓ = 2ℓ+1, each block invariant; ‖P₀‖ = sup_ℓ ‖P_ℓ‖ exactly, for
    any P `[gamburd1999spectra; D]`.
  - The spectral radius is not the sup of the block radii for non-normal P (benoist2014spectral note).
  - Mathlib has no spherical harmonics. **Avoid Wigner-D**: polynomials of degree ≤ L restricted to S²
    form the rotation-invariant space ⊕_{ℓ≤L} H_ℓ.
    - Their monomial Gram matrix is rational:
      E[x^{2a}y^{2b}z^{2c}] = (2a−1)!!(2b−1)!!(2c−1)!!/(2a+2b+2c+1)!!.
    - The ±π/4 rotations act with entries in ℚ(√2).
    - So blocks are exact over ℚ(√2) `[D jeong2026formalizing note]`.
  - Certified per-block bounds via B12 give the gap of degrees ≤ L only. A full lower bound needs a
    tail Prop, available only for arithmetic families (C9, `[S]`).
  - Certified upper bounds on the gap come from any block or test function.
  - For a citable explicit S² constant, **use the LPS V-gates, not the ±π/4 family**.
- **SO(3) / SU(2) / compact groups.**
  - By Peter–Weyl, L²₀(SO(3)) = ⊕_{ℓ≥1}(2ℓ+1)·D^ℓ: the same blocks as S², so
    ‖P|L²₀(SO(3))‖ = ‖P|L²₀(S²)‖ `[D]`. SU(2) adds the half-integer spins.
  - Peter–Weyl is absent from Mathlib: a large infrastructure target. The polynomial route above avoids
    it for S².
- **ℝ²**: no reduction. The estimator should return a proved "no gap" (B8).

### E. Certification methods a Lean checker could verify, by side

| checker | input | proves | side | status |
|---|---|---|---|---|
| `checkTestFn` | explicit f (trigonometric polynomial / polynomial on S²), rational value | ‖P₀‖ ≥ v, i.e. the gap ≤ 1 − v | upper bound on the gap | B13; ready |
| `checkBlock` | ℚ or ℚ(√2) block, c, L, d | block norm ≤ c | lower bound on the block's gap (full gap only with a tail Prop) | B12; template in jeong2026formalizing |
| `checkPotential` | cone/type structure + rational weights on ℤ^d∖{0} or a Cayley graph | ‖K‖ ≤ ρ, hence NormGap for all translations | lower bound on the two-sided gap | B9 + B10; pardo2018cone's certificate is the first instance |
| `checkBurgerCones` | none (a fixed proof) | explicit N1 on T² | lower bound (one-sided ⇒ two-sided by domination) | B11 |
| `checkGroupRingSOS` | exact rational ξᵢ on a word ball, residual ℓ¹ bound | Δ² − εΔ ⪰ 0 in every unitary representation | lower bound on N1 for (T) groups (d ≥ 3 tori) | needs a star on `MonoidAlgebra`; later |
| `checkPowContraction` | m + one of the above applied to `wordFamily m` | ‖P₀^m‖ ≤ c | lower bound on N3 (C-30), with finite-n decay | B5 + B6 |

**Suggested first targets**, in order:
1. A1–A3 and B1–B6: the notions and their implications; this settles C-30's wording.
2. B8: the refutations.
3. B9–B11: the torus estimator, giving an explicit gap for the minimal four moves without any cited
   Prop.
4. B12–B13: the block and test-function checkers, then the S² polynomial blocks for the V-gates and
   the ±π/4 family, upper-bound side.
5. C1–C3 as named Props for the ineffective existence results.

---

## Q5–Q8 — state-dependent weights αᵢ(x) (round 4, DEC-305 (1))

Round 4 read 16 papers (T1 ×4, T2 ×10, T3 ×2) and verified 518 quotes. Plan, summary and saturation
check: `rounds/round-4-plan.md` and `rounds/round-4-summary.md`. Grades and confidences as above. A `[D]`
is a derivation by a reader or the reviewer. Several of this section's results are `[D]`, because the
literature does not treat the setting.

**Notation.**
- The operator: P_α f(x) = Σᵢ αᵢ(x) f(Φᵢx), with Φᵢ invertible and λ-preserving, αᵢ > 0 measurable,
  and Σᵢ αᵢ = 1.
- Its transfer operator on densities: L_α h = Σᵢ (αᵢh)∘Φᵢ⁻¹. L_α is the L²(λ)-adjoint of P_α, and
  ∫L_α h dλ = ∫h dλ.
- S_α := L_α 1 = Σᵢ αᵢ∘Φᵢ⁻¹.
- λ̂ = hλ is an invariant probability, i.e. L_α h = h.
- w is a constant probability vector and P_w its operator, with ρ_w := ‖P_w|L²₀(λ)‖.
- δ := Σᵢ ‖αᵢ − wᵢ‖_∞, and c := infᵢ,ₓ αᵢ(x)/wᵢ.

### The dictionary (confidence high)

- **P_α is the environment-viewed-from-the-particle chain** of a random walk on Γ = ⟨Φᵢ⟩ whose jump
  law at the environment x is (αᵢ(x))ᵢ.
  - For Γ = ℤ (Φ₁ = T, Φ₂ = T⁻¹) this is the classical random walk in a dynamically defined
    environment `[V conze2000marches §1; dolgopyat2019invariant §1.1; czudek2025simple (3)]`.
  - Its reversible subclass is the random conductance model `[V biskup2011recent Lemma 2.1]`.
- **It is also an IFS with place-dependent probabilities whose maps are isometries**, so average
  contraction fails `[V barnsley1988invariant; diaconis1999iterated; szarek2003invariant]`.
- **The two literatures answer different questions.** The environment-chain literature works for
  isometries but almost only for Γ = ℤ or ℤ^d translations, which are amenable and have no gap
  (SYNTHESIS Q2). The IFS literature works for any maps but needs contraction.
- **conze2013ergodicity's Open Question 3 had been answered for Γ = ℤ** by the same authors in 2000
  `[V conze2000marches]`. For non-abelian Γ, which includes EGF's affine families of 𝕋² and rotation
  families of S², no source was found.

### Q5 — invariant measures

**Invariance of λ (F2), confidence high.**
- The density of λP_α with respect to λ is S_α = Σᵢ αᵢ∘Φᵢ⁻¹. So λ is invariant iff S_α = 1 a.e.
  - `[V conze2000marches (3.1.1) with β = 1; dolgopyat2019invariant (1.1) with ρ ≡ 1, Lemma 2.3]` for
    two maps.
  - `[P bahsoun2005position Lemma 3.1(iii) specialised to unit Jacobians; barnsley1988invariant
    Lemma 4.2]` in general.
- Weights alone move λ̂ away from λ: an identity and a translation with weights ≥ 1/3 have invariant
  density (2/3, 4/3) `[V bahsoun2005position Example 5.1]`.
- In lean-egf, `Landscape.transfer_constTrue` (EGF/LossLandscape.lean:2563) is a two-move instance
  with S_α(true) = 2 = p‖1‖_∞. The general bound is λP_α ≤ pλ (`IsEGFPolicy.bind_le_smul`, :1172).

**Existence of some invariant probability, confidence high.**
- On a compact X with continuous Φᵢ and αᵢ (a softmax head), P_α is Feller, so an invariant
  probability exists (Markov–Kakutani / Krylov–Bogolyubov).
  `[V conze2000marches §2.1; czudek2025simple §1.1; barnsley1988invariant p. 370; szarek2003invariant
  Thm 5.1]`
- It may be singular or atomic.
- **Pure types.** The λ-absolutely-continuous and λ-singular parts of an invariant probability are
  each invariant. So an absolutely continuous invariant probability exists as soon as some invariant
  probability has a non-zero λ-a.c. part.
  `[P barnsley1988invariant Thm 1.2(b), applied with m = λ because the Φᵢ map null sets to null sets;
  reader]`
- Mathlib has no Krylov–Bogolyubov for kernels at the pin.

**Absolute continuity, the crux.**

| setting | result | grade | confidence |
|---|---|---|---|
| Γ = ℤ (moves T^{±1}), T ergodic, p, q > 0 (dolgopyat2019invariant: ε ≤ p ≤ 1 − ε) | λ̂ ~ λ exists iff a **drift** condition holds (Σₖ∫hₖ^{±1}dλ < ∞, forcing ∫log(p/q) ≠ 0), or, in the **centred** case, the multiplicative cohomological equation h = φ∘T/φ has an integrable solution φ > 0. Explicit density in the drift case: dλ̂/dλ ∝ p⁻¹Σₙ Πₖ₌₁ⁿ (q/p)(Tᵏx). | `[V conze2000marches Thm 3.1(2); dolgopyat2019invariant Thm 5.4, 5.5, Cor. 6.5, §6.2.2 (Alili; Kaloshin–Sinai credited)]` | high |
| same, T uniquely ergodic, p continuous, drift | a unique invariant probability, absolutely continuous, with a **continuous** density, hence m ≤ dλ̂/dλ ≤ M | `[V conze2000marches Thm 3.6(1); dolgopyat2019invariant §6.2.3]`; the bounds `[D]` | high |
| same, centred | without the cohomological equation "the invariant density simply does not exist" | `[V dolgopyat2019invariant Rem. 1.1(d)]` | high |
| symmetric family, α in **conductance form** αᵢ = cᵢ/Σⱼcⱼ with c_ī∘Φᵢ = cᵢ | λ̂ = (Σc/∫Σc)λ is reversible; with a ≤ cᵢ ≤ A, dλ̂/dλ ∈ [a/A, A/a]. This is exactly the reversible subclass (if the family is free a.e.); a generic softmax head is not in it. | `[V biskup2011recent Lemma 2.1]` for ℤ^d; EGF form `[D biskup2011recent note]` | medium |
| **λ-preserving α** (S_α = 1) | λ̂ = λ | F2 | high |
| **near-constant α**: ρ_w < 1 and δ < 1 − ρ_w | λ̂ = hλ ~ λ exists, unique among a.c. probabilities, with ‖h − 1‖_{L²(λ)} ≤ δ/(1 − ρ_w − δ) | `[D]` (below; the rudolf2018perturbation reader and the reviewer derived it independently) | medium |
| non-abelian Γ, α bounded below, far from constant | **no source** | — | — |

**The near-constant theorem `[D]`.**
- *Step 1.* ‖L_α − L_w‖_{L²(λ)} ≤ δ, since each Φᵢ⁻¹ is λ-preserving. Both operators preserve
  L²₀(λ), and ‖L_w|L²₀‖ = ρ_w by adjunction, so ‖L_α|L²₀(λ)‖ ≤ ρ_w + δ < 1.
- *Step 2.* e := S_α − 1 ∈ L²₀(λ) with ‖e‖₂ ≤ δ. Put g := Σₙ (L_α|L²₀)ⁿ e. Then h := 1 + g solves
  L_α h = h.
- *Step 3.* h ≥ 0, because h = lim L_αⁿ1 in L².
- *Step 4.* With αᵢ > 0 and λ ergodic under Γ, the set {h > 0} is Γ-invariant, hence conull.
- *Consequence.* For every φ ∈ L²(λ), L_αⁿφ → (∫φ dλ)·h at rate (ρ_w + δ)ⁿ in L²(λ).
- **What it needs and what it lacks.** It needs no bound on dλ̂/dλ. It gives no L^∞ bound either:
  atomic kernels have no L^∞ gap.
- **What it settles for v2.** v2's def:summably_mixing weights γₙ by λ̂, so this theorem gives it
  only when h ∈ L^∞.

**Uniqueness and equivalence, confidence high.**
- An absolutely continuous invariant probability is unique, equivalent to λ, and the stationary
  chain is ergodic (Kozlov) `[V dolgopyat2019invariant §1.1; conze2000marches Prop. 2.3]`.
- For general Γ the same argument works when every αᵢ > 0 and the action is ergodic `[D]`.
  - *Proof.* λ̂(Z) = 0 for Z = {h = 0} gives αᵢ(x)1_Z(Φᵢx) = 0 λ̂-a.e., so {h > 0} ⊂ Φᵢ⁻¹{h > 0} a.e.
    Measure preservation makes this an a.e. equality, and ergodicity makes {h > 0} conull.
  - This is what turns any λ̂ ≪ λ into the hypothesis of lean-egf's `universal_iff_ergodic`
    (UniversalityErgodic.lean:1633), with F3.
- **Uniqueness among all invariant probabilities fails for EGF's torus families.**
  - Every finite Γ-orbit carries an atomic invariant probability, whatever the weights. For linear
    moves δ₀ is invariant, and rational points with rational translations have finite orbits `[D]`.
    Theorem 2.9 of barnsley1988invariant excludes atoms only when all word-images are distinct
    `[P barnsley1988invariant note]`.
  - Continuity of the weights does not exclude atoms even on the circle: Brémont's continuous h has
    an atomic invariant probability at every rational point `[V conze2000marches §4, Rem. 4]`.
  - C^s weights do exclude atoms on 𝕋^d translations `[V czudek2025simple Thm 1(3)]`.

**Counterexamples with weights bounded below.**

| counterexample | source | confidence |
|---|---|---|
| p = 2/3 on [0, ½) and 1/3 on [½, 1), moves x ± θ: λ̂ is **singular for every irrational θ** | `[V conze2000marches §5.3]` | high |
| analytic p = ½ + t sin 2πx (0 < t < ½), for Liouville-type θ: singular λ̂ | `[V conze2000marches §5.2]` | high |
| analytic symmetric p on 𝕋^d, d ≥ 2, rationally independent translations: at least two ergodic stationary measures, hence at least one singular atomless one | `[V czudek2025simple Thm 1(2)]`; the singular conclusion `[D]` (Kozlov) | high / medium |
| i.i.d. environments, E log(p/q) = 0: no absolutely continuous invariant probability | `[V conze2000marches Cor. 3.4]` | high |

- *Consequence for v2.* For EGF's translation-only families, a smooth softmax policy (any p ∈ (0,1)
  is a two-logit softmax) can have **no** finite invariant measure equivalent to λ. Theorem B.1
  (v2 l.880) then does not apply.
- Theorem B.1 and the paragraph at l.240 state that existence as a hypothesis or a definition, so no
  printed statement is shown wrong (no `found` entry from round 4). A remark in the new iteration
  could say that positive weights do not supply λ̂ `[V conze2000marches]`.

### Q6 — gaps relative to λ̂

**Nothing published.**
- No source gives an L² gap, norm or spectral-radius bound for P_α with non-constant weights in the
  isometric setting.
- For the reversible conductance model, the link between the walk's spectrum and the environment
  chain's is posed as an open problem `[V biskup2011recent Problem 2.18]`.
- boulanger2022dirichlet's "gap ⇔ non-amenable" theorem for a position-dependent kernel does not
  transfer. Its kernel is symmetric and absolutely continuous on a cover, and its proof uses
  p^{∗2} ≥ c·1_B `[V/P boulanger2022dirichlet]`.
- Everything below is therefore the comparison and Dirichlet-form toolkit (`[V]`) applied by
  derivation (`[D]`).

**F4, the two identities.** For any P_α-invariant λ̂ and real f:
- Re⟨(I − P_α)f, f⟩_λ̂ = ½∫Σᵢαᵢ|f∘Φᵢ − f|² dλ̂;
- ‖f‖² − ‖P_αf‖² = ½∫Σᵢⱼαᵢαⱼ|f∘Φᵢ − f∘Φⱼ|² dλ̂.

Sources:
- the Dirichlet form of a non-reversible chain is that of (P + P*)/2, and Mihail's identity is
  var ϕ − var Pϕ `[V dyer2006markov]`, on finite spaces;
- the additive half in abstract form `[V choi2017metropolis Ex. 3.3]`;
- the general-space proof is integral algebra plus invariance of λ̂ `[D]`.

Confidence high. Neither identity needs reversibility.

**F5, the comparison.**
- *What is sourced.* Dirichlet forms compare for chains with different stationary laws and without
  reversibility `[V dyer2006markov Thm 1, Remark after Thm 8: "an extra factor arises to account for
  the difference between varπ ϕ and varπ′ ϕ"]`. The factor itself is not written there.
- *The derivation `[D]`*, with length-1 paths: E_α ≥ c·m·E_w and var_λ̂ ≤ M·var_λ. This gives:
  - **one-sided gap(P_α; λ̂) ≥ (c·m/M)·gap(P_w; λ)**;
  - through F4's second identity, **1 − ‖P_α|L²₀(λ̂)‖² ≥ (c²·m/M)(1 − ‖P_w|L²₀(λ)‖²)**;
  - with the sharper constant (inf ραᵢ/wᵢ)/(sup ρ) for ρ = dλ̂/dλ `[P dyer2006markov note]`.
- Confidence medium: the framework is high, the constants are elementary.

**Better constants in three classes `[D]`.**
1. **λ-preserving α** (S_α = 1).
   - Then β := (α − cw)/(1 − c) is also λ-preserving, so P_β is an L²(λ) contraction
     (Cauchy–Schwarz and S_β = 1), and P_α = cP_w + (1 − c)P_β (F1).
   - Hence:
     - one-sided gap ≥ c·gap(P_w);
     - **1 − ‖P_α|L²₀(λ)‖ ≥ c(1 − ‖P_w|L²₀(λ)‖)** (linear in c, better than F5's c²);
     - **‖P_α^m|L²₀(λ)‖ ≤ 1 − c^m(1 − ‖P_w^m|L²₀(λ)‖)**, so power contractions transfer, which
       settles non-symmetric families such as {S, T}.
   - F1 alone `[V dyer2006markov Obs. 13]` has the special case w = δ_id.
2. **Conductance class** (symmetric family, cᵢ ∈ [a, A]).
   - E_α = (1/2Z)∫Σcᵢ|∇ᵢf|² dλ and ⟨(I + P_α)f, f⟩_λ̂ = (1/2Z)∫Σcᵢ|f∘Φᵢ + f|² dλ.
   - Both compare with the uniform operator P_u, factor a·p/Z, against ‖f‖²_λ̂ ≤ (pA/Z)‖f‖²_λ.
   - Hence **‖P_α|L²₀(λ̂)‖ ≤ 1 − (a/A)(1 − ‖P_u|L²₀(λ)‖)**: two-sided, and P_α is self-adjoint, so
     norm, radius and C-30 coincide `[D biskup2011recent note; reviewer]`.
   - For a softmax head with edge-symmetric logits (sᵢ = s_ī∘Φᵢ, |sᵢ| ≤ B), a/A = e^{−2B}.
3. **Symmetric families, non-reversible α.**
   - Peskun's ordering gives one-sided gap(P_α; λ̂) ≥ gap(M₁; λ̂). M₁ is the reversible chain with
     conductances min{ραᵢ, (ρα_ī)∘Φᵢ} `[D choi2017metropolis note]`.
   - This still needs ρ = dλ̂/dλ.
   - For non-symmetric families (e.g. {S, T}) the minimum vanishes and the comparison is empty.

**Perturbation.**
- The published perturbation theories need Wasserstein contraction (τ < 1), a V-norm or uniform
  ergodicity `[V rudolf2018perturbation]`. All three fail: τ(P_αⁿ) ≥ 1 for isometries `[D
  rudolf2018perturbation note]`, and atomic kernels are not uniformly ergodic.
- The L²(λ) theorem of Q5 is the usable form `[D]`.
- A Keller–Liverani step would also give a spectral gap of P_α itself on L²(λ) for small δ `[D
  rudolf2018perturbation note (3)]`, with a resolvent constant.

**What a one-sided gap buys, non-reversible case** (confirms round 1, Q1):
- continuous-time L² decay e^{−2λ₁t} `[V dyer2006markov Thm 22]`;
- in discrete time nothing: the directed 3-cycle has λ₁ > 0 and never converges
  `[V dyer2006markov]`.

**A contested source.** choi2017metropolis equates its spectral right gap with the gap of
(P + P*)/2. That is false for non-normal P.
- On Choi's own Example 5.1 the two are 1.5 and 1.25: (P + P*)/2 has spectrum {1, −0.25, −0.75}
  on ℓ²(π), while P has eigenvalues 1 and (−1 ± i)/2. The reader computed this and the reviewer
  recomputed it.
- Its comparison lemmas hold for the Dirichlet (numerical-range) gap only. `[C: choi2017metropolis vs
  chatterjee2025spectral]`, T3.

**The 𝕋² instance** (EGF's minimal four moves S^{±1}, T^{±1}, every translation). lean-egf proves
‖P_u|L²₀‖ ≤ 1 − 23/2640 (`EGF.minimalMoves_normGap`, EGF/SpectralGap/BurgerTorus.lean:1158). Hence
`[D]`:
- **near-constant**: δ = Σᵢ‖αᵢ − ¼‖_∞ < 23/2640 ≈ 1/114.8 gives λ̂ ~ λ, ‖h − 1‖₂ ≤ δ/(23/2640 − δ),
  and L²(λ)-decay at rate 1 − 23/2640 + δ;
- **λ-preserving** with αᵢ ≥ a: 1 − ‖P_α|L²₀(λ)‖ ≥ 4a·23/2640 = 23a/660;
- **conductance class** with symmetric translations (b_ī = −A_i⁻¹bᵢ) and logits |sᵢ| ≤ B:
  ‖P_α|L²₀(λ̂)‖ ≤ 1 − e^{−2B}·23/2640.

### Q7 — ergodicity and convergence without a gap

**Which theory survives isometries.**

| theory | what it needs of the weights | of the maps | for EGF | source |
|---|---|---|---|---|
| place-dependent IFS (BDEG, Stenflo, Szarek Ch. 6) | Dini (Hölder, Lipschitz) modulus; pᵢ ≥ δ or overlap | contraction on average | **fails**: no λ-preserving family contracts on average, with any weights `[D szarek2003invariant note, proof via D(x) = ∫d(x,y)dλ]` | `[V barnsley1988invariant Abstract, §2A; szarek2003invariant Lemma 6.2.2, Thm 6.3.3; diaconis1999iterated Thm 5.1, Ex. 6.1–6.2]` |
| Fortet–Mourier nonexpansive operators | — | nonexpansive (constant weights + isometries: yes, Lemma 6.2.1; place-dependent: only via contraction) | constant weights only | `[V szarek2003invariant]` |
| position-dependent random maps (a.c.i.m. via Lasota–Yorke on BV) | BV / piecewise C¹ | expansion on average, Σpₖ/\|τₖ′\| < 1 | **fails**: the sum is 1 for unit Jacobians; quasi-compactness on BV gives nothing | `[V/P bahsoun2005position]` |
| Wasserstein / V-norm perturbation | — | τ(P) < 1, drift | **fails** (τ ≥ 1) | `[V rudolf2018perturbation; D note]` |
| Doeblin, Harris, φ-irreducibility, TV | — | an absolutely continuous component | **fails**: Kⁿ(x,·) is finitely supported | `[D]` |
| environment chain, Γ = ℤ on the circle | log(p/(q∘T)) of **bounded variation** | an irrational rotation | uniqueness + uniform Cesàro convergence; λ̂ singular in the centred non-coboundary case | `[V conze2000marches Thm 5.6, Cor. 5.8]` |
| environment chain, Γ = ℤ, uniquely ergodic T | continuous, elliptic, with drift | any uniquely ergodic homeomorphism | unique λ̂ ~ λ with continuous density | `[V dolgopyat2019invariant §6.2.3; conze2000marches Thm 3.6(1)]` |
| translations of 𝕋^d, d ≥ 2 | analytic is **not** enough for uniqueness; C^s gives atomless and mixing ergodic components; asymmetry gives unique ergodicity (Kaloshin–Sinai) | translations | | `[V czudek2025simple Thm 1(2)–(3)]`; Kaloshin–Sinai `[S czudek2025simple]` |
| minimal circle IFS, constant weights | constant pᵢ > 0 | minimality (homeomorphisms) | uniqueness, including isometries; the method needs constant weights | `[V gelfert2017random Cor. 2]` |

- **What a softmax head buys.** On a compact space it is smooth and bounded below, so it meets every
  *weight* condition in the table (Dini, Hölder, BV, positivity, ellipticity). It is the *maps* that
  fail the IFS and random-map hypotheses. Confidence high.
- **What the weight conditions alone do not buy.** Even for Γ = ℤ, regularity plus positivity of the
  weights never gives an absolutely continuous λ̂. The drift/cohomology dichotomy decides, and
  analytic weights can give singular or several invariant measures (Q5 counterexamples). Confidence
  high.
- **Ergodicity (F3) is the robust part.** Positive weights make the kernel ergodic for λ and for any
  λ̂ ~ λ `[V conze2000marches Prop. 2.3; dolgopyat2019invariant §1.1 (Kozlov)]`. lean-egf already
  proves it: `IsEGFPolicy.isKernelErgodic_iff`, DefEGF.lean:227, and `isKernelErgodic_congr`.
- **Convergence without a gap.** Once λ̂ ~ λ exists, Cesàro convergence in L²(λ̂) holds (von Neumann;
  for Γ = ℤ also a.e. `[V conze2000marches Prop. 2.3]`). lean-egf has it for any kernel leaving a
  finite λ invariant, position-dependent weights included: `EGF.SpectralGap.Relations`, with
  `norm_transferOp₀_le_one`, `integral_cesaro_transfer_sq_le` and `exists_poisson_transferOp₀`.
  Rates need a gap.

### Q8 — formal proof

- **Nothing in any prover treats Markov operators with place-dependent weights**, their invariant
  measures, or Dirichlet-form comparison (plan row 13; degenne2025markov).
- **Mathlib at the pin.**
  - From degenne2025markov `[V]`: `ProbabilityTheory.Kernel`, `IsMarkovKernel`, `Kernel.comp`,
    `Measure.bind`, `Measure.withDensity`, `Kernel.withDensity`, `Kernel.rnDeriv`, kernel `+` and `≤`.
  - From the Mathlib source:
    - `Kernel.Invariant κ μ := μ.bind κ = μ` (Mathlib/Probability/Kernel/Invariance.lean:39);
    - `Kernel.IsReversible` with `IsReversible.invariant`;
    - `Kernel.IsIrreducible` (Kernel/Irreducible.lean).
  - Caveats from the degenne2025markov note:
    - `Kernel` has no ℝ≥0∞ scalar action;
    - `Kernel.withDensity` silently returns 0 for a non-measurable density;
    - no kernel acts as an operator on `Lp`.
- **lean-egf.**
  - `egfKernel` (EGF/Defs.lean:201) and `IsEGFPolicy.bind_eq_sum_map` (EGF/InflowNonsingular.lean:91).
  - `Markov.densityActionL2` (EGF/UniversalityErgodic.lean:749), a contraction of L²(ν) for any
    kernel leaving ν invariant.
  - `transferOp₀` and the Relations results above.
  - `Landscape.transfer_constTrue`.
- **Other provers.** Formal developments with constant kernels were screened in and not read:
  Isabelle/HOL (holzl2016markov), a Lean MALA spectral gap (qin2026spectral), Lean Perron–Frobenius
  (cipollina2025formalized) and a Reservoir package (anon2026markovsemigroups, unresolved).

### F1–F6

| fact | status | grade | sources |
|---|---|---|---|
| **F1** P_α = cP_w + (1−c)P_β | true (an identity). It gives gap bounds only when the operators share an invariant measure, i.e. for λ-preserving α (then constants c, linear). Kernel form: pointwise on measures, or via `Kernel.withDensity` | `[D]`; special case w = δ_id `[V dyer2006markov Obs. 13]` | — |
| **F2** λ invariant ⇔ S_α = 1 a.e. | **confirmed**; the ZMod 3 witness is valid (on ZMod 3 with moves ±1, λ is invariant iff p is constant) | `[V conze2000marches (3.1.1); dolgopyat2019invariant (1.1)]`, `[P bahsoun2005position, barnsley1988invariant]` | high |
| **F3** ergodicity transfers to λ̂ ~ λ | **confirmed**; plus Kozlov: an a.c. λ̂ is automatically ~ λ, unique and ergodic | `[V conze2000marches Prop. 2.3; dolgopyat2019invariant §1.1; biskup2011recent Prop. 2.3]`; general Γ `[D]` | high |
| **F4** the two identities | **confirmed**; no reversibility needed | `[V dyer2006markov (Mihail); choi2017metropolis Ex. 3.3]` + `[D]` for general spaces | high |
| **F5** c·m/M, c²·m/M | **framework confirmed, constants derived**; sharper in the λ-preserving (c, linear) and conductance (a/A, two-sided) classes | `[V dyer2006markov Thm 1, remark after Thm 8]` + `[D]` | medium |
| **F6** a lower bound buys ergodicity, not density bounds | **confirmed and sharpened**: weights bounded below (even analytic) can give a singular λ̂ or several invariant measures; density bounds come from drift + unique ergodicity (Γ = ℤ), from the conductance form, or from near-constancy (L² only) | `[V conze2000marches §5.2–5.3; czudek2025simple Thm 1(2); dolgopyat2019invariant Rem. 1.1(d), §6.2.3]` + `[D]` | high |

### What the literature does not settle (α)

1. **Non-abelian Γ.**
   - Existence of λ̂ ~ λ for weights bounded below but far from constant, on EGF's 𝕋² affine and S²
     rotation families, is open: no source.
   - No counterexample exists there either: every singular example read is for Γ = ℤ or ℤ^d
     translations.
2. **L^∞ bounds on dλ̂/dλ** outside the reversible class and the Γ = ℤ drift case. The near-constant
   theorem gives only L². v2's λ̂-weighted γₙ needs L^∞.
3. **An L² gap for P_α on L²₀(λ̂)** outside the three `[D]` classes. Even the reversible conductance
   model leaves the environment chain's spectral side open `[V biskup2011recent Problem 2.18]`.
4. **Primary texts unread:**
   - Kaloshin–Sinai (asymmetric ⇒ unique ergodicity on any 𝕋^d), Sinai 1999 and Kozlov 1985, all `[S]`;
   - Diaconis–Saloff-Coste 1993 and Fill 1991, reached through dyer2006markov;
   - Stenflo's surveys and Hennion 1993.
5. Whether **smooth** weights on a translation family can make λ̂ singular for **Diophantine**
   angles. For the circle, Sinai's smooth-density result `[S]` says no in the centred case.
6. The six chain candidates tagged `r4-chain: relevant` are unread, among them mixing rates on the
   circle (czudek2024central) and equicontinuous operators (hille2016existence).

### For the α Lean plan

Items marked `[D]` are proof obligations, not literature facts. Named Props are hypotheses, never
axioms. File homes and labels are the planner's (T-egf-alpha-lean-plan).

**A. Definitions.**
1. **`weightPushSum Φ α : X → ℝ := Σᵢ αᵢ ∘ (Φ i).symm`**, i.e. S_α = L_α 1, for `Φ : Fin p → X ≃ᵐ X`.
2. **`IsLambdaPreserving λ Φ α : Prop := weightPushSum Φ α =ᵐ[λ] 1`**: the doubly stochastic class.
3. **`markovOpW λ Φ α : Lp ℝ 2 λ →L[ℝ] Lp ℝ 2 λ`**, the Koopman form Σᵢ M_{αᵢ}∘koopman(Φᵢ), with
   M_{αᵢ} multiplication by a bounded measurable function.
   - Bound: ‖·‖ ≤ ‖S_α‖_∞^{1/2} ≤ √p.
   - Its adjoint is the transfer operator `transferW` (L_α h = Σ (αᵢh)∘Φᵢ⁻¹).
   - With λ-preserving α it maps `L2Zero` to itself and is a contraction.
   - For an invariant λ̂ ≠ λ, use `Markov.densityActionL2 (egfKernel …) λ̂ hinv` (the adjoint on
     L²(λ̂)) and Bridges' `transferOp₀`.
   - Whether Mathlib has an L^∞-module structure on `Lp` for M_{αᵢ} is a mathlib-scout question.
4. **`IsConductanceFamily bar Φ c`** for an involution `bar : Fin p → Fin p` with
   `Φ (bar i) = (Φ i).symm`, `cᵢ > 0` and `c (bar i) ∘ Φ i = c i`.
   - Derived weights `condWeights c i := c i / Σⱼ c j`.
   - Derived measure `condMeasure c := λ.withDensity (Σⱼ c j / ∫ Σⱼ c j)`.
5. **`dirForm Φ α λ̂ f := ½∫Σᵢ αᵢ (f∘Φᵢ − f)² dλ̂`** and
   **`varForm Φ α λ̂ f := ½∫Σᵢⱼ αᵢαⱼ (f∘Φᵢ − f∘Φⱼ)² dλ̂`**, as finite sums of integrals. Avoid
   kernels-as-operators.

**B. Theorems provable from Mathlib and lean-egf now.**
1. **F2.** `bind_egfKernel = λ.withDensity (ofReal ∘ weightPushSum Φ α)`, from
   `IsEGFPolicy.bind_eq_sum_map` with `MeasurePreserving.map_eq` / `withDensity` under a measurable
   equivalence. Hence `Kernel.Invariant (egfKernel …) λ ↔ IsLambdaPreserving λ Φ α`.
   - Witness: ZMod 3, moves ±1, non-constant p. λ is not invariant, and the invariant probability is
     explicit.
2. **Duality.** ∫(L_α h)f dλ = ∫h(P_α f) dλ (`MeasurePreserving.integral_comp`). Hence λ̂ = hλ is
   invariant iff L_α h = h `[P bahsoun2005position Lemma 3.1(iii)]`.
3. **F1** as a pointwise identity of measures, `egfKernel Φ α x = c • egfKernel Φ w x + (1−c) •
   egfKernel Φ β x`, or with `Kernel.withDensity`. Also `IsLambdaPreserving α → IsLambdaPreserving β`.
4. **λ-preserving comparisons `[D]`.** P_β is a contraction of L²(λ) (Cauchy–Schwarz plus
   S_β = 1). Then, with lean-egf's `OneSidedGap`, `NormGap` and `PowContraction`:
   - `OneSidedGap (P_w) g → OneSidedGap (P_α) (1 − c(1−g))`;
   - `NormGap (P_w) ρ → NormGap (P_α) (cρ + 1 − c)`;
   - `PowContraction (P_w) m θ → PowContraction (P_α) m (1 − c^m(1−θ))`.

   The 𝕋² corollary, from `minimalMoves_normGap`: αᵢ ≥ a λ-preserving ⇒ 1 − ‖P_α|L²₀‖ ≥ 23a/660.
5. **F4.** Both identities for any invariant λ̂: integral algebra, Σαᵢ = 1, and invariance applied to
   f and f².
6. **F5 `[D]`**: one-sided gap(P_α; λ̂) ≥ (c·m/M)·gap(P_w; λ) and the squared-norm form with c²m/M,
   from B5, `integral_mono` and the variance bound var_λ̂ ≤ M·var_λ.
7. **Equivalence (Kozlov-type, general Γ) `[D]`.** λ̂ ≪ λ invariant, αᵢ > 0 and the moves ergodic
   imply λ ≪ λ̂. Combined with F3, any absolutely continuous invariant λ̂ feeds
   `universal_iff_ergodic`.
8. **Conductance class `[D]`.**
   - Reversibility of `condMeasure` (change of variables), hence `Kernel.Invariant` and
     `Kernel.IsReversible`.
   - The density bounds [a/A, A/a].
   - **‖P_α|L²₀(λ̂)‖ ≤ 1 − (a/A)(1 − ‖P_u|L²₀(λ)‖)**.
   - The 𝕋² corollary 1 − e^{−2B}·23/2640 for edge-symmetric logits and symmetric translations.
9. **Near-constant theorem `[D]`.**
   - ‖L_α − L_w‖ ≤ δ and ‖L_α|L²₀(λ)‖ ≤ ρ_w + δ.
   - Existence of h by a Neumann series (`NormedRing.summable_geometric_of_norm_lt_one`, or
     `ContractingWith.fixedPoint`), with ‖h − 1‖₂ ≤ δ/(1 − ρ_w − δ).
   - h ≥ 0 (limit of L_αⁿ1), λ̂ ~ λ (B7), and L²(λ)-decay at rate ρ_w + δ.
   - The 𝕋² corollary: δ < 23/2640.
10. **Refutations `[D]`.**
    - (a) No λ-preserving family contracts on average: no continuous r with r(t) < t satisfies
      Σαᵢ(x)d(Φᵢx, Φᵢy) ≤ r(d(x, y)) when λ is not a Dirac mass `[szarek2003invariant note]`. Uses
      `IsCompact.exists_isMinOn` and `MeasurePreserving.integral_comp`.
    - (b) `¬ Kernel.IsIrreducible (egfKernel …) λ` for an atomless λ, because orbits are countable.
    - (c) `Kernel.Invariant (egfKernel …) (Measure.dirac 0)` for linear torus moves, so uniqueness
      among all probabilities fails.
    - (d) The ZMod 3 witness of B1.
    - (e) The directed 3-cycle: a one-sided gap without convergence. lean-egf's ZMod 3 rotation in
      Bridges already plays this role.
11. **Peskun for symmetric families `[D choi2017metropolis note]`**: dirForm(P_α) ≥ dirForm(M₁) with
    conductances min{ραᵢ, (ρα_ī)∘Φᵢ}. Needs a.e. freeness.

**C. Named cited Props (exact statements).** Each has hypotheses on Γ = ℤ, and none touches EGF's
non-abelian families.
1. **`ConzeGuivarchThm31`** `[V conze2000marches Thm 3.1(2)]`.
   - Hypotheses: (X, µ) a probability space, T an invertible µ-preserving ergodic map, p, q
     measurable, p + q = 1, p, q > 0. Put h := p/(q∘T) and let hₖ be its multiplicative cocycle.
   - Conclusion: a P-invariant probability equivalent to µ exists iff one of:
     - (i) Σₖ∫hₖ dµ < ∞;
     - (ii) Σₖ∫hₖ⁻¹ dµ < ∞;
     - (iii) h = (φ∘T)/φ with φ > 0 µ-integrable.
2. **`ConzeGuivarchCor58`** `[V conze2000marches Cor. 5.8]`.
   - Hypotheses: T = R_θ an irrational rotation of 𝕋¹, h of bounded variation.
   - Conclusion: Pν = ν has a unique solution, which is non-atomic, and Cesàro means converge
     uniformly on C(𝕋¹).
   - Moreover, if ∫log h = 0 and h is not a λ-integrable coboundary, ν ⊥ λ.
3. **`ConzeGuivarchSingularExample`** `[V conze2000marches §5.3]`: for p = 2/3·1_{[0,½)} +
   1/3·1_{[½,1)} and every irrational θ, the invariant probability is singular. This is the
   refutation witness that positive weights do not give λ̂ ~ λ (v2 Theorem B.1's hypothesis).
4. **`DolgopyatGoldsheidUniquelyErgodic`** `[V dolgopyat2019invariant §6.2.3, m = 1]`.
   - Hypotheses: X compact metric, T a uniquely ergodic homeomorphism, p continuous with
     ε ≤ p ≤ 1 − ε, and ∫log(p/q) dµ ≠ 0.
   - Conclusion: an invariant density exists and is continuous.
5. **`CzudekNonUniqueness`** `[V czudek2025simple Thm 1(2)]`: for every d ≥ 2 there are α ∈ 𝕋^d with
   1, α₁, …, α_d rationally independent and an analytic symmetric p : 𝕋^d → (0, 1) with at least two
   ergodic stationary measures. It is a witness only.
6. **Not recommended:** Kaloshin–Sinai and Sinai 1999 (`[S]`, primary texts unread); Kozlov's
   uniqueness (B7 proves the general version).

**D. Comparison constants.**

| class | hypothesis | conclusion | grade |
|---|---|---|---|
| λ-preserving, αᵢ ≥ c·wᵢ | S_α = 1 | one-sided ≥ c·gap₁(P_w); 1 − ‖P_α‖ ≥ c(1 − ‖P_w‖); ‖P_α^m‖ ≤ 1 − c^m(1 − ‖P_w^m‖), on L²₀(λ) | `[D]` |
| general, invariant λ̂ with mλ ≤ λ̂ ≤ Mλ, αᵢ ≥ c·wᵢ | — | one-sided ≥ (cm/M)·gap₁(P_w); 1 − ‖P_α‖² ≥ (c²m/M)(1 − ‖P_w‖²), on L²₀(λ̂) | `[V]` framework, `[D]` constants |
| conductance, cᵢ ∈ [a, A], symmetric family | — | dλ̂/dλ ∈ [a/A, A/a]; ‖P_α|L²₀(λ̂)‖ ≤ 1 − (a/A)(1 − ‖P_u|L²₀(λ)‖) | `[V]` λ̂, `[D]` gap |
| near-constant | ρ_w + δ < 1 | ‖L_α|L²₀(λ)‖ ≤ ρ_w + δ; ‖dλ̂/dλ − 1‖₂ ≤ δ/(1 − ρ_w − δ) | `[D]` |
| 𝕋², S^{±1}, T^{±1}, every translation | ρ_u ≤ 1 − 23/2640 (lean-egf) | δ < 23/2640; λ-preserving: gap ≥ 23a/660; conductance with logits in [−B, B]: ‖P_α‖ ≤ 1 − e^{−2B}·23/2640 | `[D]` |

**E. Suggested order.**
1. A1–A2, B1–B3: F2, the duality and F1, with the ZMod 3 and refutation witnesses B10.
2. A3, B4: the λ-preserving class, which reuses every round-1–3 gap as is. This is the cheapest
   route to "gap for state-dependent α".
3. A5, B5–B7: F4, F5 and equivalence.
4. A4, B8: the conductance class. This is the one design in which a trained head has an explicit λ̂
   and a certified gap.
5. B9: the near-constant theorem with the 𝕋² constant.
6. C3–C5 as cited witnesses; C1–C2 only if a Γ = ℤ statement is wanted.

**F. What stays open for Lean.** These have no literature to formalize:
- λ̂ for weights far from constant on non-abelian Γ;
- L^∞ density bounds;
- a gap on L²₀(λ̂) outside the three classes.

A Lean target there would be research, not formalization.
