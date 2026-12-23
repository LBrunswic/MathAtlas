# Synthesis — spectral gaps of EGF generator families, for a Lean estimator

> **Round 5** (2026-12-10, DEC-305 (2)) adds the section "Q9–Q11 — quantitative convergence from
> explicit gaps" at the end: 15 more papers read and 2311/2311 quotes verified over the KB. It ends with
> "For the quantitative Lean plan". The sections above it are unchanged.
>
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
| two rotations a, b of S² (‖P₀‖ = 1 for every pair; r(P₀) < 1 not for every pair, e.g. r = 1 about one axis) | f(x) = ⟨x, axis(ab⁻¹)⟩ | `[D benoist2014spectral note]` |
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
| {(ST)^{±1}, T^{±1}} | any | ~~‖P₀‖ ≤ 0.926762~~ withdrawn 2026-12-23; ‖P₀‖ ≥ 79/85 ≈ 0.9294 at zero translations | N2 | pardo2018cone Thm B.3 is false as printed (`EGF.not_pardoTheoremB3Printed`: ρ ≥ 3595/3878 ≈ 0.92702; exact arithmetic outside Lean gives ρ ≥ 0.9617); the lower bound is `EGF.norm_markovOp₀_stSL_ge` | refuted in Lean |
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
   - No counterexample was found in the sources either: every singular example read is for Γ = ℤ or ℤ^d
     translations. Since then, proved here (2026-12-23, `EGF.torus_weights_bounded_below_not_universal`):
     measurable weights `≥ a`, any `a < 1/11`, on S^{±1}, T^{±1} of 𝕋² with a common fixed point, with no
     finite non-zero invariant measure ≪ λ. Still open: continuous weights, floors from
     1/11 to about 0.2484, translations without a common fixed point, and S².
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

---

## Q9–Q11 — quantitative convergence from explicit gaps (round 5, DEC-305 (2))

Round 5 read 15 papers (T1 ×3, T2 ×8, T3 ×4) and verified 585 quotes. The plan, summary,
saturation check and reader brief are `rounds/round-5-plan.md`, `round-5-summary.md` and
`reader-brief-r5.md`. The Mathlib facts are in `rounds/mathlib-inventory.md`, round-5 section.
Grades and confidences are as above. A `[D]` is a derivation by a reader or the reviewer: a proof
obligation, never a cited input.

**Notation.**
- (S, λ) is a probability space and π a Markov kernel with λπ = λ. For EGF,
  π(x, ·) = Σᵢ αᵢ δ_{Φᵢx}, an **atomic** kernel.
- L h = d((hλ)π)/dλ is the transfer operator on densities, and L₀ = L|L²₀(λ). For λ-preserving
  invertible moves, ‖L₀ⁿ‖ = ‖P₀ⁿ‖.
- A power contraction is ‖L₀^{N₀}‖ ≤ c < 1.
- φ := f_init − f_term, with F_init = f_init λ and F_term = f_term λ probabilities and f_term ≤ M.
- G := Σₙ L₀ⁿ is the Green operator on L²₀(λ), and B̂ := Σₙ ‖Lⁿ − Π‖ the GFNBounds constant.
- On 𝕋² (minimal four moves, uniform weights, every translation), lean-egf proves
  c = 1 − 23/2640 = 2617/2640 with N₀ = 1 (`EGF.minimalMoves_gaps`). This supersedes the roadmap's
  1 − 1/4608.

### Q9 — from a gap to the length of trajectories

**The dictionary: flow matching is the conservation equation of a stopping rule.** Confidence high.
- For any stopping rule from σ to τ, the occupation (exit-frequency) measure x, with
  x(A) = E #{t < τ : X_t ∈ A}, satisfies **σ + xπ = τ + x**, and the mean length is x(S).
  - Finite chains: `[V levin2008markov Lemma 10.5; beveridge2010exit (1.4), credited to Pitman 1977]`.
  - A continuous non-acyclic GFlowNet: `[V korolev2026stop Prop. 3.3]`.
- This is EGF's flow matching F_init + F_out π = F_term + F_out, with F_out = x. Theorem 2.1's
  E τ ≤ F_out(S)/F_init(S) + 1 is the mean-length identity, up to the "+1" that counts the initial
  state.
  - An **identity** on finite graphs `[V morozov2025revisiting Prop. 3.12]` and for
    occupation-measure flows `[V korolev2026stop Prop. 3.5]`.
  - An **inequality** on general measurable spaces `[V brunswic2024theory; brunswic2026universality
    Thm 1]`, which is lean-egf's `EGF.sampling_theorem`.
  - **An identity for EGF once π is λ-ergodic** `[D brunswic2026universality note]`. The part D of
    F_term + F_out that the sampler never traverses satisfies Dπ = D and D ≪ λ, so D = cλ. It vanishes
    where f_term > 0, hence D = 0.
- EGF's stop probability f_term/(f_term + f_out) is the Markovian rule that realises prescribed exit
  frequencies. Expected visits are x + τ, and each visit ends in an exit or a halt
  `[D beveridge2010exit note]`.
- Conversely, any non-negative solution of the conservation equation is realised by some rule
  `[V beveridge2010exit §1.2]` (finite chains). In general state space, Rost's filling scheme
  realises a stopped law by a stopping time `[V rost1971markoff Satz 2a]`. The filling identity is the
  conservation equation `[D rost1971markoff note]`.

**What an L² gap gives.** Confidence high.
- **TV from an L² density, no reversibility (V1).**
  - The bound: ‖μPⁿ − π‖_TV ≤ ½‖P|L²₀‖ⁿ √χ²(μ‖π).
  - Sources:
    - montenegro2006mathematical (2.11): Var(kₙ) ≤ (1 − λ_{PP*})ⁿ Var(k₀) from any initial density,
      by Mihail's identity "as formulated by Fill", with 1 − λ_{PP*} = ‖P|L²₀‖² (Remarks 2.17, 2.19)
      `[V]`;
    - paulin2012concentration, the proof of (3.10), applying Fill 1991 Thm 2.7 to (P*)ᵏPᵏ for every k
      `[V]`;
    - rudolf2012explicit Prop. 3.12 `[V]`;
    - roberts1997geometric Thm 2 (ii) ⇒ (iii) `[V]` (round 1).
  - The proofs use only that P* is the L²(λ) adjoint with P1 = 1 and λP = λ. No irreducibility and
    no π_min enter, so the bound holds for EGF's atomic kernels `[D montenegro2006mathematical
    note]`.
  - In lean-egf's ½-free `tvMass`: **tvMass(F_init πⁿ, F_term πⁿ) ≤ ‖L₀ⁿ‖·‖φ‖₂ ≤ c^{⌊n/N₀⌋}‖φ‖₂**.
- **L^p rates for p < ∞.** ‖Lⁿ − Π‖_{p→p} ≤ 2^{2/p}β^{2n(p−1)/p} for p ∈ (1, 2), and
  ≤ 2^{2(p−1)/p}β^{2n/p} for p ∈ [2, ∞), with β = ‖L₀‖, by Riesz–Thorin `[V rudolf2012explicit Prop.
  3.17]`. So initial densities in L^p, p > 1, suffice for exponential TV decay `[D]`. Mathlib has no
  Riesz–Thorin.
- **The L² Green operator.**
  - Under a power contraction, B̂ ≤ N₀/(1 − c): for n ≥ 1, Lⁿ − Π = (L − Π)ⁿ, then a geometric sum
    `[D brunswic2026universality note]`. Paulin's proof of (3.19) has the same bound,
    Σᵢ‖(P − π)ⁱ‖ ≤ k/(1 − √(1 − γ((P*)ᵏPᵏ))) `[P]`.
  - **𝕋²: B̂ ≤ 2640/23 ≈ 114.8** `[D]`.
  - On finite graphs, B̂ is the least coercivity constant in ‖h − Πh‖ ≤ B̂‖(I − P)h‖
    `[V brunswic2026universality Thm 33]`. In general B̂ ≤ Σ‖Pⁿ − Π‖ (Thm 19 = GFNBounds
    `lem_sigma_mixing`) `[V]`.
  - (I − L₀)⁻¹ exists with norm ≤ 1/(1 − c) under a **one-sided** gap alone, by Lax–Milgram. lean-egf
    has it (`OneSidedGap.exists_inverse_one_sub`, `exists_poisson_transferOp₀`). The Neumann series
    Σ L₀ⁿ needs a norm or power contraction.

**What an L² gap does not give: the L^∞ side.** Confidence medium. The finite-chain facts are high,
and the EGF transcriptions are `[D]` by two readers independently, checked in outline by the
reviewer.
- **Exact rules are a sup-norm problem.**
  - Two rules from σ to τ have exit frequencies differing by a multiple of the stationary law, and a
    rule is mean-optimal iff it has a halting state, where x vanishes `[V beveridge2010exit (1.5),
    (1.6); levin2008markov Thm 24.14]`.
  - The access time is H(σ, τ) = max_j(H(σ, j) − H(τ, j)) `[V beveridge2010exit (1.16)]`, which is
    the infimum over transporting stopping times of E τ `[V choi2018hitting Thm 1.1]`. On the complete
    graph it is n·max_j(ν_j − µ_j), a sup-norm quantity even under the best possible gap `[V
    choi2018hitting]`.
  - For a fixed kernel de-biased by stopping, the minimal mean length is the sup-type density ratio
    n*_Q `[V korolev2026stop Thm 3.6, Cor. 3.7]`. That source is T3, and its uniform-ergodicity
    hypothesis fails for EGF.
  - Reader's form: H(σ, τ) = max_k ((τ − σ)Z)_k/π_k, with Z the fundamental matrix `[D]`.
- **EGF transcription** `[D]`:
  - for ergodic π with an L² gap, every finite outflow solving flow matching has density Gφ + const;
  - an exact outflow exists iff ess inf Gφ > −∞;
  - the minimal mass is ‖(Gφ)⁻‖_∞, so the minimal exact E τ is 1 + ‖(Gφ)⁻‖_∞ (F_init(S) = 1).
- **For EGF the L^∞ side fails.**
  - ‖Pⁿ − Π‖_{L^∞→L^∞} = 2·ess sup_x ‖πⁿ(x, ·) − λ‖_TV `[V rudolf2012explicit Prop. 3.23]`. That is
    2 for every n, on L^∞ and on L¹, when πⁿ(x, ·) is atomic and λ non-atomic `[D]`.
  - brunswic2026universality's exact join shifts the Green image by its sup norm under summable
    L^∞ mixing `[V Thm 21]`. No finite λ-preserving family has that `[D]`.
  - A clipped ramp f = max(0, n − d), with d a word distance to a small ball, gives
    ‖(I − L)f‖_∞ ≤ 1 while ‖f − Πf‖_∞ grows with n. So I − L has no bounded inverse on L^∞₀(λ)
    `[D, after brunswic2026universality Thm 72]`.
  - The closed-graph theorem then gives a **bounded f_init, with uniform target, that admits no
    exact finite outflow on 𝕋²**, although the L² gap holds `[D, non-constructive]`.
  - Rost's criterion is met for any two laws of an ergodic family, because excessive functions are
    constant. So an exact stopping time always exists, but **its mean can be infinite** `[V
    rost1971markoff Satz 2, 2a; D reduction]`.
  - The literature's own L² counterexample is the doubling graph `[V brunswic2026universality Thm 76]`:
    B̂ = ∞ in every L^p while backward trajectories have finite mean, and exact flow matching with
    L² outflows fails for some densities.
- **Consequence.** The ε-truncated `EGF.tvMass_construction` is necessary, not a convenience.
  This confirms correction C-18: v2 states ε-universality, l.264 and l.280. No printed statement is
  shown wrong, so there is no new `found` entry.

**The quantitative construction (V2–V4).**
- `tvMass_construction` with R = (T+1)M·λ has outflow mass (T+1)M and defect ≤
  tvMass(F_init π^{T+1}, F_term π^{T+1}). With V1 and Theorem 2.1:
  - **T + 1 = N₀⌈log(‖φ‖₂/ε)/log(1/c)⌉ ⇒ δF_init(S) + δF_term(S) ≤ ε and E τ ≤ M(T+1) + 1**
    `[D]`. This composes V1 `[V]` with lean-egf's theorems. No source writes it, and
    brunswic2026universality's Thm 20 is the same truncated-Neumann-plus-clipping construction
    without the log formula `[V/P]`.
  - With the identity above, the bound is attained for this construction: it is tight, not slack
    `[D]`.
- **Truncation (V4):** P(τ > t_max) ≤ E τ/t_max, by Markov's inequality on lean-egf's
  `lintegral_stopTime` `[D]`. So t_max ≥ (M(T+1) + 1)/ε costs at most ε more in TV.
  - No source gives a geometric tail for a generative-flow sampler's τ.
  - korolev2026stop truncates rollouts at N_max without analysis `[P]`.

| 𝕋², minimal four moves, every translation | value | grade |
|---|---|---|
| c = ‖P₀‖ | ≤ 2617/2640 (1 − c = 23/2640 ≈ 0.00871) | lean-egf, proved |
| 1/(1 − c), and B̂ | 2640/23 ≈ 114.78 | `[D]` |
| T + 1 | ⌈log(‖φ‖₂/ε)/log(2640/2617)⌉ ≤ ⌈(2640/23)·log(‖φ‖₂/ε)⌉ | `[D]` |
| ‖φ‖₂ when f_init = 1 | ≤ √(M − 1) (∫f_term² ≤ M) | `[D]` |
| example: f_init = 1, M = 10, ε = 0.01 | T + 1 = 652, E τ ≤ 6521, t_max ≈ 6.5·10⁵ for a further 0.01 | `[D]`, computed |

**Lower bounds and optimality (V5).** Confidence low. The question is open in general; one case is
settled since (the row V5 of the table V1–V5).
- With π = Π, i.i.d. resampling from λ (a perfect gap), the minimal exact E τ is
  ess sup(f_term − f_init)⁺, the rejection-sampling constant. So V2's factor M is unavoidable, and
  log(1/ε)/(1 − c) is what a slow chain adds `[D rost1971markoff and beveridge2010exit notes]`.
- Any exact stationary time costs at least the Cesàro mixing profile: t‖ν_xᵗ − π‖_TV ≤ E_xτ for every
  t, with no reversibility `[V levin2008markov Thm 6.19 proof]`. That is from points, and vacuous for
  EGF.
- Reversible chains: t_stop ≤ 8t_mix, so exact sampling costs no log(1/ε) `[V levin2008markov Lemma
  24.7]`.
- Non-reversible chains: t_stop can be far larger than t_mix (the greasy ladder, t_mix = O(1), t_stop
  ≈ n) `[V levin2008markov Ex. 24.20]`.
- An eigenvalue λ gives t_mix(ε) ≥ (1/(1 − |λ|) − 1)log(1/(2ε)) `[V/P levin2008markov Thm 12.5;
  montenegro2006mathematical Thm 5.9]`. That is from points, and transfers to L² starts only with a
  bounded eigenfunction `[D]`.
- **A one-sided gap suffices for the ε-approximate bound** `[D]`. Stopping after an independent
  Poisson(t) number of steps is a randomised rule with E τ = t. Continuous-time decay e^{−t(1−c)}
  holds under a one-sided gap `[V montenegro2006mathematical Cor. 2.6]`, so E τ ≈
  log(‖φ‖₂/ε)/(1 − c) needs only `HasBGSpectralGap`.
  - Whether `tvMass_construction` reweights this way is open.
  - lean-egf's lazy chain gives the discrete version: ‖(I + L₀)/2‖ ≤ √((1 + c)/2), so T ≈
    4log(‖φ‖₂/ε)/(1 − c) `[D]`.
- A one-sided gap alone never bounds discrete-time mixing: a deterministic rotation has λ > 0 and
  PP* = I `[V montenegro2006mathematical Ex. 6.12]`. This agrees with dyer2006markov and
  chatterjee2025spectral.

**What carries over from finite-chain mixing theory.** Confidence high.
- Every TV mixing-time theorem from points pays log(1/π_min), including LPW Thms 12.4, 17.10, 12.21
  and Montenegro–Tetali Cors 2.6/2.14. Each is vacuous for atomic kernels on a non-atomic λ.
- What survives:
  - the L² operator identities (Mihail, (2.11), (2.12), Remarks 2.17 and 2.19);
  - the conservation equation;
  - the argument of Thm 6.19;
  - the minimality argument of Thm 24.14, with "kernel of P − I is one-dimensional" read as
    ergodicity in L¹.

  `[V/D levin2008markov, montenegro2006mathematical notes]`.

### Q10 — sample complexity

**What Algorithm 1 estimates** (v2 l.463–482).
- Its loss is an average over **2B i.i.d. paths** run to t_max, each state weighted by a product p_t
  of continuation probabilities, plus a κ batch for −E_κ log f̂_term.
- Each path functional Y = Σ_{t≤t_max} p_t δf_init(s_t) lies in [0, t_max‖δf_init‖_∞].
- So **plain i.i.d. Hoeffding applies**: P(|Ȳ − EY| ≥ η) ≤ 2exp(−4Bη²/(t_max‖δf_init‖_∞)²) `[D]`.
  - It is in Mathlib by composing `hasSubgaussianMGF_of_mem_Icc` (SubGaussian.lean:860) and
    `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (:780) over `Measure.pi` with `iIndepFun_pi`.
  - The fan2018hoeffding and lei2026stable readers reached the same conclusion: Algorithm 1's
    estimate needs no Markov structure `[D]`.
- The κ batch is the same, given a ≤ f̂_term ≤ b on the batch `[D]`.

**Markov-chain concentration under an L² gap, for one long path or for the variance of Y.**
Confidence high: T1 and two T2 agree on the factor and on non-reversibility being harmless under a
norm gap.
- **Hoeffding, general state space, not reversible** `[V fan2018hoeffding Thms 2.1, 2.3, 6.2]`:
  - the variance proxy is **α(λ) = (1 + λ)/(1 − λ)** times Σ(bᵢ − aᵢ)²/4, under the absolute gap
    λ = ‖P|L²₀‖, and α is the smallest possible coefficient (the León–Perron chain);
  - a non-stationary start with dν/dπ ∈ L^p costs a factor ‖dν/dπ‖_p and q = p/(p − 1) in the
    exponent;
  - Thm 2.2 needs only the right gap λ_r, which is lean-egf's `HasBGSpectralGap` constant `[D]`;
  - v4 justifies its power step by a lemma for normal operators. The step holds because the operator
    preserves positivity `[D audit]`. The JMLR version cites the Berger–Pearcy inequality instead.
- **Bernstein, pseudo-spectral gap** `[V paulin2012concentration]`:
  - γ_ps = max_k γ((P*)ᵏPᵏ)/k, and Var_π Σf(Xᵢ) ≤ 4nV_f/γ_ps;
  - v5 corrects the published general-state proofs after Fan–Jiang–Sun's critique;
  - under a power contraction, **γ_ps ≥ (1 − c²)/N₀** `[D]`.
- **MSE with burn-in** `[V rudolf2012explicit Thm 3.41]`:
  - e_ν(S_{n,n₀}, f)² ≤ 2‖f‖²/(n(1 − β)) + 64‖f‖²_∞β^{n₀}‖dν/dπ − 1‖₂/(n²(1 − β)²) at p = ∞;
  - "reversibility is not needed" `[V]`;
  - a sharper variance factor (1 + β)/(1 − β) `[D]`.
- **Not applicable to EGF.** Minorization- and uniform-ergodicity-based bounds (Glynn–Ormoneit;
  Douc et al.) are named in fan2018hoeffding as the alternative route `[V]`, and fail for atomic
  kernels `[D]`.
- **𝕋²** `[D]`:
  - α(c) = 5257/23 ≈ 228.57;
  - 1/γ_ps ≤ 57.64;
  - Fan's Thm 6.2 at p = ∞ from a density ≤ M gives P(|mean − λf| > ε) ≤
    2M·exp(−2nε²/(α(b − a)²)), so n ≈ 114.3·(b − a)²·log(2M/δ)/ε²;
  - Rudolf's bound gives MSE ≤ 229.6/n + O(n⁻²) after a burn-in of about 476–631 steps for M = 2–16.
- **Open: the killed chain.** No source covers Σ_{t<τ} g(X_t) with the random horizon τ and the
  state-dependent weights p_t of the sampler `[V absence; rudolf2012explicit, fan2018hoeffding,
  paulin2012concentration notes]`.

**From loss to sampling error.** Confidence medium; the sources are T3.
- KL-weakFM: TV ≤ √(½(L − H)) + min(1, ‖dν_B/dν_T‖_{q*}(L − H)) `[P brunswic2026universality]`.
  A statistical error δ in the estimated loss therefore costs about √δ in TV, so an ε in TV needs
  δ ≈ ε², and B ≍ (t_max‖δf_init‖_∞)²·log(1/δ′)/ε⁴ paths `[D]`.
- With minibatches, coverage (‖dν_B/dν_T‖) defeats the certificate: 0 of 16 sampled configurations
  certify `[V brunswic2026universality exp23]`.
- lei2026stable `[V]`:
  - a uniform trajectory-balance loss ≤ c² gives TV ≤ 1 − e^{−2c};
  - its finite-sample certificate is an order-statistics bound from exact target samples, with rate
    1/m;
  - neither applies to an empirical-mean loss such as KL-weakFM `[D]`;
  - per-transition (DB/FM) bounds scale with the maximal trajectory length, and are vacuous for
    non-acyclic flows `[V]`.

**GFlowNet convergence.**
- The follow-up's rate g''(1)w_min/B̂² is the linearised rate for **ratio** losses (FM/DB) with a
  frozen backward policy. The full dynamics give ϱ/2 on **finite** graphs only `[V
  brunswic2026universality §5]`.
- There is no rate for the KL-weakFM difference loss EGF trains, and the frozen-kernel reading does
  not transfer to a free outflow `[D]`.
- Minimising expected trajectory length ⇔ minimising total flow, on finite graphs with P_B > 0
  `[V morozov2025revisiting]`.
- No source read gives a sample-complexity theorem for GFlowNet training. hu2026understanding and
  yu2025secrets are deferred.
- The statistical rate of the cross-entropy term was not reached; wong1995probability is deferred.

### Q11 — formal proof

- **Mathlib at the pin** (`rounds/mathlib-inventory.md`, round 5).
  - Present:
    - Markov (`meas_ge_le_lintegral_div`, Markov.lean:104) and Chebyshev
      (`meas_ge_le_variance_div_sq`, Variance.lean:399);
    - sub-Gaussian MGFs, Hoeffding's lemma and Hoeffding's inequality (SubGaussian.lean :606, :860,
      :780) and Azuma–Hoeffding (:932);
    - Chernoff via mgf (Moments/Basic.lean:429);
    - strong law, qualitative;
    - stopping times with `WithTop` values and optional stopping for bounded times;
    - Ionescu-Tulcea (`Kernel.traj`, `Kernel.trajMeasure`);
    - kernel powers;
    - Neumann series (`Units.oneSub`, `geom_series_eq_inverse`, `tsum_geometric_le_of_norm_lt_one`);
    - `ContractingWith` a-priori bounds;
    - L^p monotonicity on a probability space (CompareExp.lean:97).
  - Absent:
    - Bernstein, Bennett, McDiarmid, Efron–Stein;
    - any Markov-chain concentration;
    - Wald's identity and unbounded optional stopping;
    - a time-homogeneous chain object;
    - a TV distance and Pinsker (the hub has both);
    - Riesz–Thorin;
    - L^p contraction of a kernel;
    - mixing times.
- **The hub.**
  - lean-egf: `tvMass`, `tvDist`, `sampling_theorem`, `main_quantitative_sampling`,
    `tvMass_construction`, `lintegral_stopTime` (E τ = Σ P(τ > n)), `pushIter`, `minimalMoves_gaps`,
    and the one-sided-gap Poisson and Cesàro results of `EGF.SpectralGap.Relations`.
  - GFNBounds (copied, never imported, OQ-1): `Mixing.S`, `Mixing.B`, `lem_sigma_mixing`.
- **Other systems.**
  - AI4SLT, in Lean 4 (about 30k lines): Efron–Stein, Gaussian Poincaré and log-Sobolev, Gaussian
    Lipschitz concentration, covering numbers and Dudley, for **independent** data only, with its own
    `IsSubGaussianProcess`. It has no Hoeffding or Bernstein for sums `[V zhang2026ai4slt]`. Its "first
    Dudley in Lean 4" claim is contested by sonoda2025lean's abstract (unread).
  - The only formal Markov-chain concentration found is Isabelle's expander-walk Chernoff bound on
    finite regular graphs `[V karayel2025derandomization]`.
  - brunswic2026universality's Lean development (GFNBounds) has no stochastic process: visit counts
    are solutions of linear systems `[V]`.

### V1–V5

| case | status | grade | sources |
|---|---|---|---|
| **V1** tvMass ≤ ‖φ‖₂ c^{⌊n/N₀⌋} | **confirmed**, no reversibility, carries to atomic kernels | `[V]` + `[D]` transfer | montenegro2006mathematical (2.11), Rem. 2.17/2.19; paulin2012concentration (3.10) via Fill; rudolf2012explicit Prop. 3.12; roberts1997geometric Thm 2 |
| **V2** E τ ≤ M(T+1)+1, T+1 = N₀⌈log(‖φ‖₂/ε)/log(1/c)⌉ | **structurally confirmed, formula derived**; tight for the construction | `[V]` identity, `[D]` formula | levin2008markov Lemma 10.5; brunswic2026universality Thms 1, 20; morozov2025revisiting Prop. 3.12 |
| **V3** 𝕋² numbers | **derived** at c = 1 − 23/2640 (not 1 − 1/4608) | `[D]` | the table above |
| **V4** P(τ > t_max) ≤ E τ/t_max | **trivially true**; no sharper tail in any source | `[D]` | — |
| **V5** is O(log(1/ε)/gap) the right order? | **settled in one case** (2026-12-23, `EGF/Quant/UniformLog.lean`): for the minimal four moves of 𝕋² at zero translations, uniform weights, F_init = λ and the uniform law on the centred square of density M, the least 𝔼τ within ε is of order M log(1/ε) on both sides, for M ≥ 10 and ε ≤ M^(−100) or M ≥ 20 and ε ≤ M^(−12) (`EGF.square_uniform_two_sided`), and with weights η/2 on each of T^{±1}, (1 − η)/2 on each of S^{±1}, 0 < η ≤ 1/2, both sides gain the factor 1/(2η), which is of the order of 1/gap, for M ≥ 10 and ε ≤ (2η/M)^100 or M ≥ 20 and ε ≤ (2η/M)^12 (`EGF.leastTime_shearKernel_two_sided`); **open** for other targets, translations and policies; M unavoidable; exact rules cost an L^∞ quantity, possibly infinite for EGF | `[V]` finite chains, `[D]` EGF | beveridge2010exit, levin2008markov Ch. 24, choi2018hitting, korolev2026stop |

### What the literature does not settle (quantitative)

1. **An L^∞ bound on Gφ for EGF**, or an explicit φ with ess inf Gφ = −∞ on 𝕋².
   - The non-existence of exact outflows for some bounded f_init is `[D, non-constructive]`.
   - Since then (2026-12-23) φ = 1 − M 1_B, B the centred square of density M ≥ 9.06, is explicit for the
     minimal four moves at uniform weights and zero translations: if ess inf Gφ > −∞, (Gφ + a)λ would be
     a finite exact outflow (`EGF/Quant/Exact.lean`), against `EGF.square_uniform_leastTime` `[D]`.
   - A reader conjectures a log(1/dist) singularity of Gφ at finite invariant orbits, such as the
     fixed point 0 of linear SL₂(ℤ) moves `[D, heuristic]`.
2. **Lower bounds on E τ for ε-approximate rules from L² densities.** Every published lower bound
   starts from points, or is for exact rules.
3. **A tail bound for the sampler's τ** better than Markov's inequality.
4. **Concentration for the killed chain** Σ_{t<τ} p_t g(s_t), and the variance of Algorithm 1's path
   functional in terms of the gap.
5. **A rate for KL-weakFM training**, and the statistical rate of its cross-entropy term.
6. **Primary texts unread:**
   - Lovász–Winkler STOC '95 (no open copy);
   - Pitman 1977 (not found);
   - Fill 1991 (Project Euclid refused);
   - Rost 1976 and Baxter–Chacon on the mean of filling-scheme times.

### For the quantitative Lean plan

Items marked `[D]` are proof obligations, not literature facts. Named Props are hypotheses, never
axioms. GFNBounds is copied, never imported (OQ-1). File homes and labels are the planner's
(T-egf-quant-torus, T-egf-quant-lean-plan). The results belong to the new iteration, not to v2
(DEC-303).

**A. Definitions.**
1. **`greenOp₀`**: the Green operator on L²₀(λ), (I − L₀)⁻¹.
   - lean-egf has it under a one-sided gap: `OneSidedGap.exists_inverse_one_sub`,
     EGF/SpectralGap/Relations.lean:835.
   - Under PowContraction it equals Σₙ L₀ⁿ (`geom_series_eq_inverse`, Analysis/SpecificLimits/
     Normed.lean:339, applied to L₀^{N₀} blockwise).
2. **`occupation F Finit`**: the sampler's exit-frequency measure, A ↦ E #{t < τ : s_t ∈ A}, on
   `GenerativeFlow.pathLaw` (EGF/Sampling.lean:825). lean-egf's `occ` / `stopped` (Sampling.lean,
   `chainLaw_eq`) may already be it; check before defining.
3. **`truncatedOutflow π T Finit Fterm M`**: the outflow of `tvMass_construction` with
   R = ((T+1)M)•λ, named so that its mass (T+1)M is a lemma.

**B. Theorems provable now.**
1. **V1** `[V montenegro2006mathematical, paulin2012concentration]`:
   tvMass(pushIter π n Finit, pushIter π n Fterm) ≤ ‖(transferOp₀)ⁿ‖·‖f_init − f_term‖₂.
   - Steps:
     - `EGF.transfer` (EGF/Defs.lean:346) for densities;
     - `tvDist_withDensity` (EGF/SamplingCorollaries.lean:494) for tvMass as ∫|·|;
     - L¹ ≤ L² by `eLpNorm_le_eLpNorm_of_exponent_le` (MeasureTheory/Function/LpSeminorm/
       CompareExp.lean:97).
   - With PowContraction N₀ c: ≤ c^{⌊n/N₀⌋}‖φ‖₂.
2. **Quantitative universality (V2)** `[D]`. For PowContraction N₀ c and f_term ≤ M, with
   T + 1 := N₀⌈log(‖φ‖₂/ε)/log(1/c)⌉, the truncated outflow gives:
   - δF_init(S) + δF_term(S) ≤ ε;
   - E τ ≤ M(T+1) + 1, through `EGF.tvMass_construction` (EGF/Universality.lean:273), B1 and
     `EGF.sampling_theorem` (EGF/Sampling.lean:1636) for the virtual flow.

   This is T-egf-quant-torus (1)–(3) as planned.
3. **The 𝕋² instance (V3)** `[D]`. From `EGF.minimalMoves_gaps` (EGF/SpectralGap/BurgerTorus.lean:1314):
   - N₀ = 1, c = 2617/2640;
   - T + 1 ≤ ⌈(2640/23)·log(‖φ‖₂/ε)⌉, using log(1/c) ≥ 1 − c;
   - E τ ≤ M⌈(2640/23)log(‖φ‖₂/ε)⌉ + 1, for every translation and with no cited Prop;
   - with f_init = 1, ‖φ‖₂ ≤ √(M − 1).

   **Replace 4608 by 2640/23** in T-egf-quant-torus (4) and (5).
4. **Green bound** `[D]`. Σₙ‖Lⁿ − Π‖ ≤ N₀/(1 − c) under PowContraction with ‖L‖ ≤ 1. For n ≥ 1,
   Lⁿ − Π = (L − Π)ⁿ; then `norm_pow_le'` and `tsum_geometric_le_of_norm_lt_one` (Normed.lean:293).
   - So the copied GFNBounds `Mixing.B` ≤ 2640/23 on 𝕋².
   - Under a one-sided gap only: ‖(I − L₀)⁻¹‖ ≤ 1/(1 − c), already in lean-egf.
5. **Truncation (V4)** `[D]`.
   - P(τ > t) ≤ E τ / t: `meas_ge_le_lintegral_div` (MeasureTheory/Integral/Lebesgue/Markov.lean:104)
     on the cast of `stopTime`, with `lintegral_stopTime` (Sampling.lean:1379).
   - Then tvDist(law of s_{τ∧t_max}, law of s_τ) ≤ P(τ > t_max), using `tvDist_eq_iSup`
     (Sampling.lean:506).
6. **Exit-frequency structure** `[V finite: beveridge2010exit (1.5), levin2008markov Thm 24.14; D
   general]`. If π is λ-ergodic with an L² gap, two outflows ≪ λ flow-matching the same
   (F_init, F_term) differ by a multiple of λ. The L¹ fixed points of the transfer operator are
   constants, by truncation and the L² gap.
   - Corollaries: the identity **E τ = 1 + F_out(S)/F_init(S)**; and "an exact outflow exists iff
     ess inf Gφ > −∞, with minimal mass ‖(Gφ)⁻‖_∞".
   - Ergodicity of EGF kernels is already proved (`IsEGFPolicy.isKernelErgodic_iff`, DefEGF.lean:227).
7. **No L^∞ rate, and no bounded L^∞ Green operator** `[D; V rudolf2012explicit Prop. 3.23]`. Take a
   finite family of continuous λ-preserving maps, with λ non-atomic of full support.
   - (a) ‖(Pⁿ − Π)1_A‖_∞ ≥ 1 − kⁿλ(B) on a small ball B: no L^∞ rate.
   - (b) The clipped ramp: I − L has no bounded inverse on L^∞₀.
   - (c) Optional, needs Mathlib's closed-graph theorem (name to be found by a mathlib-scout):
     a bounded f_init with the uniform target admits no exact finite outflow.

   A refutation-type statement, in the style of round 1's B8.
8. **Sample complexity of Algorithm 1's estimate** `[D]`. With Y ∈ [0, t_max‖δf_init‖_∞] i.i.d. over
   2B paths: P(|Ȳ − EY| ≥ η) ≤ 2exp(−4Bη²/(t_max‖δf_init‖_∞)²).
   - Proof: `hasSubgaussianMGF_of_mem_Icc` (Probability/Moments/SubGaussian.lean:860), then
     `HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun` (:780) over `Measure.pi` with `iIndepFun_pi`
     (Probability/Independence/Basic.lean:892), plus the negated tail.
   - The κ-batch term is the same, given bounds on log f̂_term. All Mathlib; no Markov structure.
9. **MSE of a path average, one long chain** `[V rudolf2012explicit Thm 3.41; D sharpened form,
   rudolf2012explicit note]`:
   E_ν|n⁻¹Σ_{j≤n} f(X_{j+n₀}) − λf|² ≤ (1+β)‖g‖₂²/(n(1−β)) + (1+β)β^{n₀+1}‖g‖_∞‖g‖₂‖dν/dλ − 1‖₂/(n²(1−β)²).
   - Proof needs only L² operator norms, Cauchy–Schwarz and geometric sums.
   - Tails by `meas_ge_le_variance_div_sq`.
   - The path measure is the `Kernel.trajMeasure` pattern of `GenerativeFlow.pathLaw`.

**C. Named cited Props (exact statements).**
1. **`FanJiangSunHoeffding`** `[V fan2018hoeffding Thms 2.1, 2.3, 6.2; T2, JMLR 2021]`.
   - Hypotheses:
     - X standard Borel and P a Markov kernel with invariant probability π;
     - λ := ‖P|L²₀(π)‖ < 1;
     - fᵢ : X → [aᵢ, bᵢ] measurable;
     - X₀ ∼ ν with dν/dπ ∈ L^p(π), p ∈ (1, ∞], q = p/(p − 1).
   - Conclusion: E_ν exp(tΣᵢ(fᵢ(Xᵢ) − πfᵢ)) ≤ ‖dν/dπ‖_p·exp((t²/2)·q·α(λ)·Σᵢ(bᵢ − aᵢ)²/4), with
     α(λ) = (1 + λ)/(1 − λ).
   - Variant (Thm 2.2): a single f, with the right gap λ_r in place of λ.
   - State it as `HasSubgaussianMGF` after the change of measure. Its proof (León–Perron
     extremality, Weyl's theorem) is not in Mathlib.
   - Record the reader's audit of the power step.
2. **`PaulinPseudoGapBernstein`** `[V paulin2012concentration, v5]`, optional.
   - Var_π Σ f(Xᵢ) ≤ 4nV_f/γ_ps is pure L². Prove it as a B item rather than carry it.
   - Carry only the Bernstein tail (3.25) if wanted.
   - The bound γ_ps ≥ (1 − c²)/N₀ is a `[D]` lemma.
3. **Not recommended:**
   - a Lovász–Winkler access-time Prop (finite chains only; B6 is the general statement);
   - Rost's Satz 2a (qualitative, no mean);
   - Riesz–Thorin L^p rates (`[V rudolf2012explicit Prop. 3.17]`; stay in L², which is all B1–B9
     need);
   - korolev2026stop's Thm 3.6 (uniform ergodicity, T3).

**D. Constants for the 𝕋² targets** (minimal four moves, every translation; all `[D]` from
lean-egf's c = 2617/2640).

| quantity | value |
|---|---|
| 1 − c | 23/2640 ≈ 0.008712 |
| B̂ ≤ 1/(1 − c) | 2640/23 ≈ 114.78 |
| 1/log(1/c) | ≈ 114.28 |
| T + 1 for error ε | ⌈log(‖φ‖₂/ε)/log(2640/2617)⌉ ≤ ⌈(2640/23)log(‖φ‖₂/ε)⌉ |
| E τ | ≤ M(T + 1) + 1 |
| α(c) = (1 + c)/(1 − c) | 5257/23 ≈ 228.57 |
| γ_ps ≥ 1 − c² | ≈ 0.01735 (1/γ_ps ≤ 57.64) |
| path-average samples (Fan, p = ∞) | n ≈ 114.3·(b − a)²·log(2M/δ)/ε² |

**E. Suggested order.**
1. B1, B2, B3: T-egf-quant-torus (1)–(4), constants updated to 2640/23.
2. B4, B5: T-egf-quant-torus (5)–(6).
3. B8: the estimate of Algorithm 1's loss. All Mathlib; the first sample-complexity target.
4. B6: the identity E τ = 1 + F_out(S)/F_init(S) and the minimal-outflow characterisation.
5. B7 (a)–(b): the L^∞ refutations; (c) last.
6. B9, then C1 if log(1/δ) tails along one path are wanted.

**F. What stays open for Lean.** These have no literature to formalize:
- an L^∞ bound for Gφ on 𝕋², or an explicit φ without an exact outflow;
- lower bounds on E τ from L² densities;
- tails of τ;
- concentration for the killed chain;
- a rate for KL-weakFM training.

A Lean target there would be research, not formalization.

---

## Q12 — exact flows (round 6)

Round 6 (2026-12-23, T-egf-quant-flow-litreview) read 18 papers (T1 ×4, T2 ×8, T3 ×6; most of them
in the sections named in each note, not cover to cover) and verified 104 quotes. The plan and summary are `rounds/round-6-plan.md` and `round-6-summary.md`. Grades and
confidences are as above; a `[D]` is a proof obligation, never a cited input. "Not found" means not
found by the 47 index searches, 17 web searches and one citation chain of the round. It is not a
claim of novelty.

**The construction to place.** λ a probability, Φ₁…Φ_p λ-preserving, closed under inversion with
symmetric weights w, P f = Σ wᵢ f∘Φᵢ, a gap g, φ = f_init − f_term, (I − P)u = φ,
J_i = w_i(u − u∘Φ_i)⁺, policy J_i/ΣJ_j, stopping with probability f_term/(f_term + ΣJ_j), and
E τ ≤ 1 + ‖φ‖₂/√(2g).

### (a) The potential flow and its length bound

**The policy is prior art on finite graphs, under the name "electric walk".** Confidence high.
- kelner2010electric (ISAAC 2009) forwards "along an edge with positive flow, with probability
  proportional to the edge flow value" and calls it the electric walk `[V §1]`. Its Appendix C treats a
  general unit flow, with a start law and an exit probability at each vertex `[V]`. This is the policy
  above after cancelling min(f_init, f_term).
- kolesov2026electric (arXiv 2025) uses it as a **generative sampler**: movement rule and termination
  probability on a connected graph (Def. 3.1), and "transforms distribution p … into distribution q"
  (Cor. 3.3) `[V]`. It does not cite kelner2010electric or the non-acyclic GFlowNets.
- shaul2025flow (ICLR 2025) has the **same flux formula** in continuous time: conductance times the
  positive part of a potential difference, the potential solving a discrete Poisson equation, and
  unique as the least kinetic energy flux `[V (21)–(22), Prop. B.1]`.
- Among flows of given divergence the potential flow has least energy: Thomson's principle, for two
  points `[P levin2008markov Thm 9.10]` and for measures `[P robertson2024resistance Thm 3.4]`.
- Do not confuse it with the *elfs* process, which samples an edge by its energy f_e²/w_e and restarts
  `[V apers2022elfs]`.

**The length bound: every ingredient is known, the statement was not found.** Confidence medium.
- Mean length = ℓ¹ norm of a circulation-free flow `[V schild2018localization §1; kelner2010electric
  App. D]`; for GFlowNets, E n_τ = normalized total flow `[V morozov2025revisiting Prop. 3.12]`.
- Energy ≤ ‖h‖₂²/λ₂ `[V robertson2024resistance §2]`, and ‖·‖₁ ≤ √m‖·‖₂ on edges `[P
  kelner2010electric App. A, behind the m^{1/2} of Thm 1.6]`.
- Together, on a d-regular graph with n vertices: √(m/λ₂)‖φ/n‖₂ = ‖φ‖_{L²}/√(2g), with m = nd/2 and
  λ₂ = dg `[D]`. So the bound is a three-line consequence of quoted facts, constant included.
- The continuous counterpart is W₂(µ, ν) ≤ 2‖µ − ν‖_{Ḣ⁻¹(µ)} `[V peyre2018comparison Thm 1]`.
- Not found: the bound for an L² density on a measured group action, or for a GFlowNet.

**A better bound in M, from the ℓ¹ argument of the same literature** `[D]`.
- kelner2010electric bounds the latency on expanders by O(d_max α⁻² ln n) `[V Thm 1.6]`, and
  schild2018localization reproves the expander case by cutting the Neumann series at the mixing time
  `[V Ex. 1.2]`. Their L¹ → L¹ norm is infinite for EGF, but the cut works from an L² density:
  - ΣJ_i has integral ½Σw_i∫|u − u∘Φ_i| ≤ ‖u‖₁ ≤ Σ_t min(2, c^t‖φ‖₂), under a two-sided gap
    ‖P₀‖ ≤ c = 1 − g;
  - so **E τ ≤ 1 + 2T + c^T‖φ‖₂/g for every T**, and with T = ⌈log‖φ‖₂/g⌉ (‖φ‖₂ ≥ 1),
    E τ ≤ 1 + 2T + 1/g.
- The *same* potential flow is therefore exact with E τ = O((1 + log M)/g). No k-step prefix is needed
  (item (7) of the exact-steering target).
- At g = 1807/94400: 412.9 against 162.5 at M = 1000; the logarithmic bound wins from M ≈ 1.2·10⁴.
- Checked on 1944 random symmetric chains of 4 to 39 states: no violation.

**It is not the shortest flow.** Confidence high.
- Even for adjacent s, t in an expander the electric walk takes an O(log n) path with constant
  probability `[V kelner2010electric Remark D.1]`. On some graphs it is of order √m times longer than
  the shortest path `[P schild2018localization Ex. 1.1]`.
- On 185 random symmetric chains of 4 to 11 states the ratio to the least flow was at most 1.94, median
  1.26 `[D]`.

### (b) Flows of prescribed divergence on measure spaces and graphings

**The framework is Lovász's theory of flows on measurable spaces.** Confidence high.
- A σ-τ flow is a measure ϕ ≥ 0 on J × J with ϕ₁ − ϕ₂ = σ − τ `[V lovasz2021flows §4.3]`. For EGF,
  ϕ = Σ_i (J_iλ) ⊗ δ_{Φ_i x}, which is flow matching `[D]`.
- Feasible flows under a capacity ψ exist iff ψ(S × S^c) ≥ σ(S) − τ(S) for all S `[V Thm 4.11]`.
- Every acyclic flow is realised by a random walk, the walk of the flow itself `[V Thm 4.17]`. This is
  the exact sampling theorem for acyclic flows; the potential flow is acyclic `[D]`.

**With a gap or expansion.** Confidence high for the sources.
- A finite measure and a spectral gap make the action expanding, and then sets of equal measure that
  essentially cover each other are equidecomposable with finitely many Borel pieces, up to null sets
  `[V grabowski2022measurable Thm 1.6; P Prop. 5.3]`. That is an exact, deterministic transport of
  **bounded** length, for indicators.
- The method is that of lyons2011perfect, whose matching theorem extends to "measure-preserving
  equivalence relations with expansive generating graphings" `[V]`.
- So "a gap gives exact transport" is known. "With finite **mean** length bounded by the gap, for all
  L² densities" was not found.
- `[D]` Bounded length can fail on 𝕋² where the mean is finite: linear moves fix 0, and words of
  bounded length do not reach every neighbourhood of 0.
- `[D]` From Lovász's Theorem 4.11 and a one-sided gap: an exact flow exists with
  **f_out ≤ (ess sup φ − ess inf φ)/g almost everywhere**. Non-constructive; feasibility checked on 185
  random chains. The potential flow gives only f_out ∈ L².

**Without a gap.** Confidence high for one map.
- For **every** ergodic map τ there is a bounded mean-zero f with no integrable transfer function `[V
  adams2017joint Remark 9.8]`, and generic f has not even a measurable one `[V Prop. 9.1]`. An
  integrable exact flow with the moves τ^{±1} would give one `[D]`. Item (6) of the exact-steering
  target (irrational rotations) is a special case.
- But a gap is **not necessary for a given pair**: on 𝕋^k, enough translations carry a bounded exact
  flow between sets of small boundary `[V marks2017borel Lemma 4.2, Lemma 2.1; D reading]`.
- Some graphings carry no non-zero integrable antisymmetric circulation `[V kun2021measurable Thm
  1.2]`. There an integrable flow of given divergence is unique, so the potential flow, when it exists,
  is the shortest `[D]`.
- Not found: a characterisation of the families for which every bounded φ has an integrable flow.

### (c) Non-acyclic GFlowNets: least length, uniform backward policy

- **The least expected length over all policies is a Kantorovich cost.** Confidence high on finite
  graphs.
  - With the source law fixed, the minimum-flow GFlowNet equals optimal transport with shortest-path
    cost, "also equivalent to the discrete graph-based formulation of the Beckmann problem" `[V
    maksimov2026your Thm 3.2]`.
  - From one source state, the minimizers move only along shortest paths `[V morozov2026learning Thm
    3.4]`.
  - On measurable spaces the linear-programming duality is lovasz2021flows Thm 4.12 `[P]`.
  - So « the least outflow over all EGF policies is a transport distance along the moves » is known on
    finite graphs and should be cited, not claimed.
- **This answers the open question of round 5** on morozov2025revisiting. The least total flow over a
  *trained* backward policy is a Beckmann cost, not the access time of a fixed chain.
- **Uniform backward policy.**
  - On finite graphs a fixed P_B > 0 determines the forward policy and the flows uniquely, with finite
    but possibly large mean length `[V morozov2025revisiting Lemma 3.4, Prop. 3.8, Cor. 3.11]`. So item
    (1) of T-egf-quant-source-head (α_i ∝ f_in*(Φ_i x)) is detailed balance with a frozen P_B, known
    there `[D reading]`.
  - A positive P_B cannot be length-optimal when some edge lies on no shortest path `[D from
    morozov2026learning Thm 3.4]`.
  - On an infinite graph a uniform backward policy can fail outright, being transient `[V
    brunswic2026universality, round 5]`.
  - On acyclic graphs the entropy-maximal backward policy counts paths and is not the uniform one in
    general `[V mohammadpour2024maximum]`; path counts are infinite with cycles.
  - Not found: the reversibility of that forward policy, its gap, or the bound O(log(M/ε)/g).
- The follow-up arXiv 2610.05490 (withdrawn, round 5) cites neither the optimal-transport paper nor the
  electrical-flow literature.

### (d) State-dependent weights and an attracting fixed point

Confidence low: the searches were few and gave little.
- **Nearest result, deterministic.** For two planar matrices whose products all have determinant 1, a
  choice depending on x(t) sends every point of ℝ² to 0, although no fixed sequence contracts `[V
  jungers2017feedback Example 1, after Stanford–Urbano 1994]`. In control theory this is *feedback
  stabilizability* of a switched linear system.
- **Not found:** a random walk on ℝ² or 𝕋² by SL₂(ℤ) maps, with weights bounded below, that converges
  to a fixed point. Nor a theorem excluding it for measurable or continuous weights.
- Round 4's item 1 of "What the literature does not settle (α)" therefore stands as far as sources go.

### What to cite, and what may be claimed

| programme statement | status | cite |
|---|---|---|
| the policy "move in proportion to J_i, stop with f_term/(f_term + f_out)" | **known**, finite graphs | kelner2010electric; kolesov2026electric for generation |
| J_i = w_i(u − u∘Φ_i)⁺ from a Poisson equation | **known** (electrical flow); same flux in shaul2025flow | levin2008markov Ch. 9; shaul2025flow |
| edge flows on a measure space, sampled by their own walk | **known** for acyclic flows | lovasz2021flows; brunswic2024theory |
| E τ = 1 + total flow | **known** | morozov2025revisiting; schild2018localization |
| E τ ≤ 1 + ‖φ‖₂/√(2g) | elementary combination; **statement not found** | the ingredients: kelner2010electric, robertson2024resistance, peyre2018comparison |
| least E τ over all policies = transport cost along the moves | **known**, finite graphs | maksimov2026your; morozov2026learning; lovasz2021flows |
| no exact flow for some bounded φ on T^{±1}, T ergodic | **known** as a coboundary statement | adams2017joint |
| exact universality on 𝕋² with explicit constants for the paper's four moves | not found | — |
| adding a circulation to make all weights positive | **known** device | campbell2024generative Prop. 3.3 |

A safe sentence: « The policy is the electric walk of Kelner and Maymounkov, used for generation on
finite graphs by Kolesov et al.; we carry it to measure-preserving families with a spectral gap, where
Thomson's energy bound gives a finite mean length. »

### Corrections to the reading of earlier sections

The earlier sections are left as written. Three of their sentences are true for a **fixed** kernel only:
1. Q9, "the ε-truncated `EGF.tvMass_construction` is necessary, not a convenience": necessary for the
   constant-weight policy. With state-dependent weights exact outflows exist under the gap `[D]`.
2. Q9 (V5), "V2's factor M is unavoidable": for λ-preserving policies and, up to a/A, conductance ones,
   as `EGF/Quant/LowerBound.lean` states. With free weights and F_init = λ, a time
   of order √M, or log M, is enough `[D]`.
3. Q9, "exact rules are a sup-norm problem": for stopping rules of one kernel. Over all kernels on the
   moves it is a Beckmann (L¹) problem.

### What the literature does not settle (exact flows)

1. Which families without a gap give integrable exact flows for all bounded densities.
2. The least E τ over all policies on 𝕋² in terms of M and g; both bounds above are upper bounds for one
   flow.
3. Regularity of the potential weights: nothing on continuity of u for L² or bounded φ on 𝕋².
4. A random sink under SL₂(ℤ) moves with a floor on the weights.
5. Primary texts unread: Lawler–Narayanan 2009 (ℓ^p bounds by the mixing time, `[S
   schild2018localization]`), Harsha et al. 2008 (average latency), Stanford–Urbano 1994, Beckmann
   1952, Essid–Solomon 2018, Laczkovich 1988 and 1992.

### Recommended reading order (exact flows)

kelner2010electric (§1, App. C–D), kolesov2026electric (§3.2), lovasz2021flows (§4.3),
maksimov2026your (§3), schild2018localization (§1), adams2017joint (§8–§9), grabowski2022measurable
(§1.2, Prop. 5.3).

## Q13 — the one-head and the two-head policies (round 7)

Round 7 (2026-12-23, T-egf-quant-heads-litreview) read 11 papers (T1 ×2, T2 ×4, T3 ×5, most of them in
the sections named in each note) and reopened six archived ones. Grades are as above; `[D]` is the
reader's own inference. "Not found" means not found by the 51 index searches, 22 web searches and one
citation chain of the round. It is not a claim of novelty. Corrected on the same day after an audit
(`lean-egf/campaign/T-egf-quant-two-heads/AUDIT-3.json`, F1–F10), each finding checked against `text/`.

**The constructions.** Moves Φ_i preserving a probability λ, constants w_i, no inverse move,
P u = Σ w_i u∘Φ_i. **Two heads**: J_i(x) = w_i(U(x) + V(Φ_i x)). **One head**: U = 0,
α_i(x) = w_iV(Φ_i x)/PV(x), V = a + Σ_{t<T} Pᵗf₁.

### Verdicts

| | one head | two heads |
|---|---|---|
| **policy** | **known as a family**: frozen backward policy and free inflow, on a standard Borel space (brunswic2026universality Thm 8, 20); the formula α_i is our special case `[D]`. Same principle for diffusions stopped at an exponential time, with the resolvent G_r as potential (christensen2026beyond §3.4) | **the two legs are known on finite connected undirected graphs, with a clock** (schapira2017oblivious, Algorithm 1); its second leg starts from the law actually reached, so its edge flow is not ours. Memoryless form: **elementary combination** with laroche2022non Thm 3, **statement not found** |
| **exactness** | approximate by design; the ε-statement is **known** on a standard Borel space, for L^p densities, p < ∞, under a finite mixing sum on L^p (brunswic2026universality Thm 20). Exact flows of this family under an L^∞ mixing sum: Thm 21 there | exact flows between bounded densities, without inverse moves, under a one-sided gap, on a standard Borel space: **follow by a short hand proof `[D]` from lovasz2021flows Thm 4.11**; the statement itself, and the two-head form, **not found** |
| **length** | T = log(√(M−1)/ε)/g is the usual upper bound on the L² mixing time from a density ≤ M: **elementary**; the statement for a stopped policy **not found** | **known on finite connected undirected graphs**: 2k steps, k = log(2/π_min)/log(1/λ̄), which is O(log n) on regular expanders, **not on every graph** (schapira2017oblivious `[P]`); C + K log(M₀M₁) on a measure space: elementary combination, **not found** |

### The planner's observation holds, and settles the principle of the policy

`[D]`, checked on 200 random permutation families (error below 3·10⁻¹⁴).
- V(Φ_i x)w_i is the expected number of crossings of Φ_i x → x by the inverse walk from f₁. Read backwards
  it is the crossing x → Φ_i x. So J counts « T steps from f₀, then T steps of the inverse walk from f₁,
  reversed », and its mass is 2T.
- The ends of the two legs, P*ᵀf₀ and Pᵀf₁, differ. So J is a sum of two edge counts and not that of one
  process; the difference is the defect left to the next round, which starts from its two parts, not from
  f₀ and f₁.
- Passing from processes that know their time to one memoryless policy is a theorem on Markov decision
  processes. Any policy with a σ-finite occupancy measure has the visits of a Markovian
  one, the Radon–Nikodym derivative, « including infinite state and action spaces and absence of
  discounting » `[V laroche2022non Thm 3]`. On finite graphs it is morozov2025revisiting Prop. 3.7 `[P]`.
- Only the visit counts agree. The number of steps is fixed for the process and random for the policy
  `[V laroche2022non §1.1]`. By Nagasawa the reversal from a constant time is « in general, temporally
  inhomogeneous » `[V nagasawa1964time]`.
- With a geometric horizon, V_q = Σ qᵗPᵗf₁, the reversal is itself a homogeneous Markov chain, moves
  q w_iV_q(Φ_i x)/V_q(x), stopping f₁/V_q, so no information is lost `[D from nagasawa1964time Thm 3.5]`.

### (a) One head

**The family and the principle are prior art.** Confidence high.
- brunswic2026universality (the author's own preprint, v1; withdrawn in v2 for an administrative reason `[S]`) has the family on a standard Borel
  space: « generative flows with star backward policy … and free star inflow f ≥ 0 », weakly L^p universal
  under Σ‖Pⁿ − Π‖ < ∞, by « truncating the Neumann series of the Green operator and clipping » `[V Thm
  20]`. The setting: a Markov kernel preserving a finite measure, its density action bounded on L^p, L^p
  densities of equal mass, p < ∞. With the backward policy Σ w_i δ_{Φ_i⁻¹} this is `sourceFlow`, and V is
  the truncated series `[D]`; the formula w_iV(Φ_i x)/PV(x) is not written there. Under a norm gap g the
  mixing sum on L² is at most 1/g `[D]`.
  **Round 6 did not use this theorem in Q12 (c); it should be the first citation.**
- christensen2026beyond has the principle for diffusions on ℝ^d. The reversal is homogeneous **because the
  horizon is an independent exponential time**: it is the h-transform by ∫G_r(x,y)α(dy), a resolvent and
  not a truncated sum, killed on the target `[P §3.4, Example 1]`. For our fixed T the reversal depends on
  the time and only the visits agree.
- takano2023self, on three puzzles with one goal state each: a network predicts the last move of a random
  scramble from the state alone, at all scramble lengths `[V]`. The minimiser of its loss, without its
  exclusion of redundant moves, is α_i ∝ w V(Φ_i x) `[D]`, for moves available at every state. The paper
  does not mention Cayley graphs, and its 15 puzzle is not one: the legal moves depend on the state. The
  prediction is used for a search, not for sampling.
- douglas2025diffusion keeps the time, on graphs of group actions, SL₂(ℤ_p) among them `[V]`.
- morozov2025revisiting Prop. 3.8: on finite graphs a positive backward policy determines the forward
  policy (Q12 (c)).
- Reversibility: for symmetric w, w_iV(x)V(Φ_i x) is symmetric, so α is the walk on a weighted graph
  (levin2008markov §9.1), reversible for V·PV `[D]`. A one-line remark, not a result to claim. The gap
  transfer of `SourceHead.lean` (2) was not found in this form.

**Length.** The reversal started from λ instead of Pᵀf₁ errs by ‖Pᵀf₁ − 1‖₁ ≤ (1−g)ᵀ√(M−1), the classical
L² bound for a norm gap, without reversibility: montenegro2006mathematical §2.3, « kn = (P*)ⁿk0 », on finite
chains `[V]`. levin2008markov has it for reversible chains and point starts only (Theorem 12.4, Lemma
12.18), so it does not cover our P. T is an upper bound on the mixing time, not the mixing time. The mean
length is then at most 1 + T + a + ε/2, ε the total defect. No source states it for a stopped policy.

### (b) Two heads

**Policy.** Confidence high for the principle, medium for « not found ».
- schapira2017oblivious: k steps of the walk from the source, then operators that « "invert" each step of a
  random walk that starts at the destination » `[V]`. The operator from x to y is proportional to
  A(y,x)·m(y), m the law of the walk from the target `[P Algorithm 1]`.
  - These operators act on the law v **actually reached** by the first leg, not on m. That is what makes the
    routing exact between two points (Lemmas 2.2–2.3).
  - The two-head flow adds the reversed walk itself. The operators coincide; the edge flows are equal only
    if the two walks have the same law at time k `[D]`. The published r_ij is moreover a net flow.
- The two-phase principle is older: Valiant's random intermediate destination `[S schapira2017oblivious]`,
  sinclair1992improved Thm 8 (paths of length 2τ of the chain, conditioned on the end) `[P]`.
  baral2026universal joins a forward and a « time-reversed » process, in particular h-step random walks on a
  static network, on paths of length 2h `[V]`.
- The sum U(x) + V(y) is **not** a Schrödinger bridge, whose kernel is a product of the two ends `[D]`.
- The memoryless policy with two state functions was not found under any name, on finite graphs included.
  With laroche2022non it is a short combination, leg by leg `[D]`.

**Exactness.** Confidence high for the sources, `[D]` for the consequence.
- On a finite irreducible chain, exact stopping between any two laws with finite mean is classical
  (lovasz1995exact, beveridge2010exit). For one fixed process it needs a **non-negative** integrable
  solution of the Poisson equation (doring2019skorokhod, for Lévy processes) `[V]`; that is V = 0. The
  second head removes the sign condition `[D]`.
- **What the literature already gives on a measure space, without inverse moves `[D]`.** Take the capacity
  ψ = c Σ w_i λ⊗δ_{Φ_i x} in lovasz2021flows Theorem 4.11 (a feasible σ-τ flow exists iff
  ψ(S × S^c) ≥ σ(S) − τ(S) for all S `[V]`).
  - A one-sided gap gives ψ(S × S^c) = c(λ(S) − ⟨1_S, P1_S⟩) ≥ c g λ(S)λ(S^c).
  - For φ = f₀ − f₁, ∫_S φ ≤ (ess sup φ − ess inf φ) λ(S)λ(S^c).
  - So c = (ess sup φ − ess inf φ)/g works. By hand, not proved in Lean: **an exact flow with F_out(𝒮) ≤ (ess sup φ − ess inf φ)/g ≤
    (M₀ + M₁)/g exists for every pair of bounded densities**. The source needs S standard Borel; the Lean theorems do
    not.
  - Neither inverses nor reversibility are used. Q12 (b) stated the bound; it did not say that inverses
    are not needed. Feasibility was checked by linear programming on 200 random non-symmetric permutation
    families: no failure.
  - A contracting power ‖Pᵀ‖ < 1 implies a one-sided gap: if ⟨Pu_n, u_n⟩ → 1 then ‖Pu_n − u_n‖ → 0 and
    ‖Pᵀu_n‖ → 1. So this covers the hypothesis (H') of `TwoHeads.lean`.
- **Consequence.** « Two moves without inverses carry any bounded density to any other exactly, with finite
  mean length » must not be presented as a new phenomenon. What the two heads add to it is an explicit
  policy given by two scalar functions, a constructive series, and a logarithm of M in place of M.
- The proved number can be far from the best. For {S, T} on 𝕋², from λ to ν ≤ 10λ, the flow above has
  E τ ≤ 1 + 10·94400/1807 ≤ 523.5, against 8441 in `twoMoves_twoHead_number` `[D: {S,T} has the quadratic
  form of the four paired moves, so their one-sided gap]`.
- Iterating on the residual is a known device: « repeatedly invoke AlmostRoute on the remaining residual »
  `[V sherman2013nearly §2]`, for approximate maximum flow on finite undirected graphs, with a last step
  through a spanning tree; also marks2017borel §4 for sums of averaged flows.
- grabowski2022measurable: exact, bounded length, for sets, by group actions with finite **symmetric** sets
  of moves in the proof `[V]`. It uses the inverses and does not give densities.
- Not found: the theorem « a contracting power of a one-way averaging operator gives exact flows between all
  bounded densities ».

**Length.** Confidence high on finite graphs.
- On a finite connected undirected graph, 2k steps with k = log(2/π_min)/log(1/λ̄). This is O(log n) on
  regular expanders and not in general: of order n² log n on a cycle `[D]`. The O(log n) stated in the paper
  is a performance ratio, that is a congestion, for expanders (Theorem 1.4). The length is read off
  Algorithm 1. Exact, for each pair of points `[P schapira2017oblivious]`, so
  for each pair of laws by mixing over a coupling `[D]`. This is M = n.
- Its proof bounds one law by three times the other entrywise. That is an L^∞ statement and fails for
  atomic kernels on a non-atomic space; `exact_twoHead` replaces it by an L² iteration.

### The two exact constructions side by side

| | potential flow (`ExactSteering.lean`) | two heads (`TwoHeads.lean`) | Lovász flow `[D]` |
|---|---|---|---|
| moves | closed under inversion | one-way | one-way |
| hypothesis | one-sided gap; two-sided for the log bound | a contracting power | one-sided gap, standard Borel space |
| functions | one | two | none given |
| E τ in M | O(√M), and O(log M) | O(log M₀M₁) | O(M₀ + M₁) |
| on finite graphs | electric walk (kelner2010electric) | same two legs: dispersion and gathering (schapira2017oblivious) | supply-demand theorem |

Both logarithms have the same source: T steps after which an L² density is flat.

### What to cite, and what may be claimed

| programme statement | status | cite |
|---|---|---|
| frozen backward policy, free inflow; α_i = w_iV∘Φ_i/PV as a case | family **known**; the formula is our case `[D]` | brunswic2026universality Thm 8, 20; morozov2025revisiting (finite graphs); principle: christensen2026beyond, takano2023self |
| ε-universality of the source heads, any bounded source | approximation **known** for a finite mixing sum, standard Borel space, free inflow f ≥ 0; our V is moreover bounded, and bounded below by a positive constant | brunswic2026universality Thm 20 at p = 2 |
| 𝔼τ ≤ 1 + ε/2 + a + T, T = ⌈log(√(M−1)/ε)/g⌉ | elementary; **statement not found** | ingredient: montenegro2006mathematical §2.3 (finite chains, no reversibility) |
| J_i = w_i(U + V∘Φ_i) | the two legs **known** with a clock, finite connected undirected graphs; the memoryless form not found | schapira2017oblivious; laroche2022non |
| iteration on the residual | **known** device, and the usual successive approximation | sherman2013nearly (approximate maximum flow, finite undirected graphs) |
| exact flows between all bounded densities, one-way moves, a one-sided gap | by hand from a known theorem `[D]`, standard Borel space; **statement not found** | lovasz2021flows Thm 4.11 |
| the same by two scalar functions, 𝔼τ ≤ C + K log(M₀M₁) | elementary combination; **statement not found** | all of the above |
| constants on 𝕋² for the paper's moves | not found | — |

**Safe sentence, one head.** « We freeze the backward policy to constant weights and leave the inflow V free,
as in [Brunswic 2026, preprint]. With V a truncated Green potential of the target, plus a constant a ≥ 0, the
expected moves are, for a = 0, those of T steps of the inverse random walk from the target, read backwards; for a
diffusion stopped at an exponential time the reversal is itself an h-transform, by the resolvent of the target
(Christensen et al.). From the uniform source, the memoryless sampler is within ε of the target in total variation
and its mean length is at most 1 + ε/2 + a + T, T the usual L² bound on the mixing time of the walk. »

**Safe sentence, two heads.** « The first round of the two-head flow adds the expected moves of a random walk from
the source and those of an inverse random walk from the target, read backwards: the two legs of oblivious routing by random
walks on finite undirected graphs (Schapira and Shahaf), written as one memoryless policy. The two legs do not
meet exactly; on measure-preserving families with a contracting power we iterate on the residual and obtain an
exact flow between bounded densities, with a mean length logarithmic in the bounds and without inverse moves. »

Do not write « first », « new policy » or « surprisingly, inverses are not needed ».

### What the literature does not settle (heads)

1. The least 𝔼τ for one-way moves; the Lovász flow and the two-head flow are upper bounds, linear and
   logarithmic in M.
2. A memoryless version of dispersion and gathering on finite graphs, and its hitting time.
3. Primary texts not opened: Valiant–Brebner 1981 (skimmed OCR only), Derman–Strauch 1966, Chung–Walsh 1969,
   Lawler–Narayanan 2009, Harsha et al. 2008, Broder–Frieze–Upfal 1999.

### Recommended reading order (heads)

brunswic2026universality (Theorems 8, 20, 21), schapira2017oblivious (§1–§2), christensen2026beyond (§3),
laroche2022non (§1.1, §2), lovasz2021flows (§4.3), sinclair1992improved (Theorem 8), takano2023self (§3).
