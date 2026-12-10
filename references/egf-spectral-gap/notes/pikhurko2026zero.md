# pikhurko2026zero — A zero-one law for the spectral gap property of pairs in SU(2)

Oleg Pikhurko, Kohki Sakamoto
Bulletin of the London Mathematical Society 2026 · doi:10.1112/blms.70527 · arXiv:2603.17869 · `pdf/pikhurko2026zero.pdf` (arXiv v2, 19 Oct 2026, which thanks an anonymous referee; the journal version was not compared)

**Tier: T2** — Peer-reviewed short note (BLMS, per the DOI in the record; v2 acknowledges a referee). The proof is elementary, complete and short. The reader re-derived Lemma 3.1, the domain in Lemma 3.2, the Jacobian 8cos²α = 2tr(a)², and the semi-conjugacy f∘T = φ∘f. It rests on Fisher's fibrewise theorem (cited, IMRN 2006) and on ergodicity of the doubling map. It is too recent (2026) to have been reproduced. Claims match the abstract.
**Relevance: 2** — Q2 (adversarial row 11: no unconditional gap for generic pairs; the measure-theoretic and topological zero-one alternatives) and Q1 (the gap notion is "no almost-invariant vectors"; the reader derives the transfer to S² and to EGF's non-symmetric two-rotation operator). It is ineffective and gives no constant (Q2/Q3), and contributes one elementary Lean lemma (Q4).
**Read:** Full text (5 pp.).

## Summary
Gamburd–Jakobson–Sarnak conjectured that Haar-almost every n-tuple in SU(2) has a spectral gap. Fisher proved a zero-one law for n ≥ 3: the set SG_n of tuples with a gap is null or conull. His proof uses that the gap depends only on the generated subgroup, together with Goldman's ergodicity of Out(F_n) on the character variety. For n = 2, Out(F₂) is not ergodic: its components are the level sets of tr[a, b] (Pickrell–Xia). So Fisher got only a fibrewise law (Theorem 2.2).

The authors close the gap for n = 2. Non-gap is inherited by any pair of words in a and b (Lemma 2.3). The word map Φ(a, b) = (a², b) is nonsingular for Haar measure. In the coordinates (tr a, tr[a, b]) it becomes φ(x, t) = (x² − 2, x²(t − 2) + 2), which is semi-conjugate to the doubling map, so ergodicity of doubling mixes the fibres of tr[a, b]. Result: SG₂ is null or conull (Theorem 1.1), and also meagre or comeagre (Theorem 1.2). **Which alternative holds is not decided.** This is a zero-one law, not a resolution of the GJS conjecture.

## Key points
- [V] GJS conjecture: for n ≥ 2, almost every n-tuple in SU(2) (Haar measure) has a spectral gap (Abstract, §1).
- [V] Fisher: a zero-one law for n ≥ 3, and only a partial result for n = 2 (Abstract, §1).
- [V] Theorem 1.1: SG₂ ⊂ SU(2)² has either zero or full Haar measure (§1).
- [V] Theorem 1.2: SG₂ is either meagre or comeagre (§1).
- [V] Remark 4.1: for every n ≥ 2, SG_n is meagre or comeagre. If SG₂ is meagre then every SG_n is meagre: Γⁿ is dense for a dense non-gap Γ (attributed to A. Máthé) (§4).
- [V] Definition 2.1 (the notion). Take the left regular representation λ of K = SU(2) on L²₀(K). An n-tuple has spectral gap if ∃ε > 0 ∀v ∈ L²₀(K) ∃k with ‖λ(g_k)v − v‖ ≥ ε‖v‖. That is, no almost-invariant vectors, a Kazhdan-pair condition for the set {g₁, …, g_n}. "Differs in form from that in [GJS], but the two are equivalent" (see Fisher) (§2).
- [V] The property depends only on the generated subgroup (Fisher), so it is invariant under Aut(F_n) and under simultaneous conjugation (§2).
- [V] Theorem 2.2 (Fisher, Thm 2.3): for a.e. t ∈ [−2, 2], the set g⁻¹(t) ∩ SG₂ (with g(a, b) = tr[a, b]) is null or conull for the disintegrated measure on the fibre (§2).
- [V] Lemma 2.3: if (a, b) ∉ SG₂ then (x, y) ∉ SG₂ for all x, y ∈ ⟨a, b⟩. The proof is the quantitative inequality ‖λ(w)v − v‖ ≤ ℓ(w)·max{‖λ(a)v − v‖, ‖λ(b)v − v‖}, from unitarity and the triangle inequality (§2).
- [P] Reader's restatement of Lemma 2.3 as a constant transfer. If words x, y of length ≤ L in a^{±1}, b^{±1} form a Kazhdan pair with constant ε on L²₀, then (a, b) has Kazhdan constant ≥ ε/L. This is effective and elementary (§2).
- [V] Lemma 3.1: with x = tr a and t = tr[a, b], tr(a²) = x² − 2 and tr[a², b] = x²(t − 2) + 2 (Cayley–Hamilton). The reader re-derived it (§3).
- [V] Lemma 3.2: Π(a, b) = (tr a, tr[a, b]) maps SU(2)² onto D = {x² − 2 ≤ t ≤ 2}. The pushforward of Haar is equivalent to Lebesgue, with density 1/(2π√(4 − x²)) (§3).
- [V] Φ(a, b) = (a², b) is nonsingular: the Jacobian of a ↦ a² is 8cos²α = 2tr(a)², non-zero off a null set (§3).
- [V] Lemma 3.3 via T(α, r) = (2α, r) and f(α, r) = (2cos α, 2(1 − r)cos 2α + 2r), with f∘T = φ∘f. "the ergodicity of the doubling map" gives null/conull fibres; overlapping intervals (4r − 2, 2) then force I to be null or conull (§3). The reader re-checked f∘T = φ∘f.
- [P] Proof of Theorem 1.2. If every dense pair has a gap, SG₂ is comeagre. If some dense pair lacks a gap, Lemma 2.3 puts the dense set ⟨a, b⟩² in the complement, and the complement is a dense G_δ. So **SG₂ is comeagre iff every pair generating a dense subgroup has a gap**, which is GJS's stronger problem (2) (§4).
- [P] What the paper does **not** do: decide either alternative; give any constant; treat any explicit pair; treat non-symmetric averaging operators, norms or spectral radii (whole text).

## Verified quotes
> "For n ≥ 2, Gamburd, Jakobson, and Sarnak [J. Eur. Math. Soc. 1, 51–85 (1999)] conjectured that almost every n-tuple in SU(2) has a spectral gap."

> "Toward this conjecture, Fisher [Int. Math. Res. Not. (2006), Art. ID 26028] established a zero-one law for n ≥ 3, but obtained only a partial result for n = 2."

> "In this paper, we prove that the zero-one law also holds for n = 2."

> "Rosenblatt showed that it suffices to find a finite subset of the rotation group whose action on L2 (S 2 ) has a spectral gap [9, Theorem 1.4]."

> "In their influential paper, Bourgain and Gamburd [1] extended this to n-tuples with algebraic entries that generate a dense subgroup of SU(2), but the set of such tuples has zero measure."

> "As a first step toward resolving this conjecture, Fisher [3] proved a zero-one law for spectral gap for n ≥ 3, namely, that the set of n-tuples with spectral gap has zero measure or full measure."

> "However, when n = 2, it is known that the action is no longer ergodic, and indeed has many ergodic components described by the trace of the commutator as shown by Pickrell and Xia [8, Theorem 2.1.4]."

> "Theorem 1.1. The set of pairs with spectral gap SG2 ⊂ SU(2)2 has either zero measure or full measure with respect to the Haar measure."

> "Our argument is elementary and relies on the observation that the set of non-spectral-gap pairs is stable under certain word maps, allowing the locus to move across ergodic components."

> "Theorem 1.2. The set of pairs with spectral gap SG2 ⊂ SU(2)2 is either meager or comeager."

> "The following definition differs in form from that in [4], but the two are equivalent (see [3] for details)."

> "Definition 2.1. Let λ denote the left regular representation of K on L2 (K), and let L20 (K) denote the orthogonal complement of the constant functions."

> "An n-tuple (g1 , . . . , gn ) ∈ K n is said to have spectral gap if the restriction of λ to Γ = ⟨g1 , . . . , gn ⟩ has spectral gap, i.e., there exists ε > 0 such that for every element v ∈ L20 (K) there exists k ∈ {1, . . . , n} such that ∥λ(gk )v − v∥ ≥ ε ∥v∥."

> "As Fisher explains in [3], this property actually depends only on the generated subgroup, and this is the starting point of his argument."

> "Since this action is ergodic for n ≥ 3 ([5]), the zero-one law follows."

> "Then, for almost every t ∈ [−2, 2], the set g −1 (t) ∩ SG2 is null or conull with respect to the disintegrated measure on the fiber g −1 (t)."

> "Lemma 2.3. If (a, b) ∈ / SG2 , then (x, y) ∈ / SG2 for every x, y ∈ ⟨a, b⟩."

> "∥λ(w)v − v∥ ≤ ℓ(w) max{∥λ(a)v − v∥, ∥λ(b)v − v∥}"

> "In fact, it is enough to consider the map Φ : (a, b) 7→ (a2 , b) for our purpose."

> "By Fubini’s theorem and the ergodicity of the doubling map on the circle, for almost every r ∈ [0, 1] the set {α : (α, r) ∈ F } is null or conull in T."

> "First, suppose that SG2 contains every pair generating a dense subgroup of K. Then, since the set of pairs generating dense subgroups is comeager in K 2 , it follows that SG2 is comeager."

> "Second, suppose that there exists (a, b) ∈ / SG2 generating a dense subgroup of K. We will show that SG2 is meager in this case"

> "Remark 4.1. For every integer n ≥ 2, the set SGn ⊂ K n of n-tuples with spectral gap is either meager or comeager."

## Methods and evidence
- Data / setting: Haar measure on SU(2)²; the left regular representation on L²₀(SU(2)); the character-variety coordinates (tr a, tr[a, b]).
- Baselines: Fisher's zero-one law (n ≥ 3) and fibrewise law (n = 2); Goldman's ergodicity; Pickrell–Xia's ergodic components; Bourgain–Gamburd (algebraic dense tuples have a gap, a null set).
- Evaluation: complete elementary proofs (Lemmas 2.3, 3.1–3.3), given Fisher's Theorem 2.2. A referee simplified Lemma 3.3. Figure 1 is an illustration.
- Artifacts: none needed.

## Limitations and caveats
- **A zero-one law, not a resolution.** The abstract's headline ("the zero-one law also holds for n = 2") matches Theorem 1.1 exactly. The paper never claims that a.e. pair has a gap. claims_exceed_evidence = false.
- The measure alternative (Thm 1.1) and the category alternative (Thm 1.2) are proved separately. The paper does not say they must agree. Conull-and-meagre or null-and-comeagre are not excluded by anything here.
- Qualitative only. No ε, no dependence on the pair, no rate. Even in the "full measure" alternative it would give no number for any specific pair.
- It concerns SU(2) and the left regular representation (all of L²₀(SU(2)), half-integer spins included). The transfer to S² and to EGF's operator is not in the paper (Relevance (i)).
- It rests on Fisher's Theorem 2.2 (cited, not re-proved). The step from "a.e. fibre null/conull" to "N = g⁻¹(I) modulo null sets for a Borel I" is a standard disintegration argument, stated without detail.

## Relevance to the questions
- **(i) Notion.**
  - The paper's notion is (e) of round 1: no almost-invariant vectors on L²₀(SU(2)) for the generating set (a Kazhdan pair).
  - Reader's derivations, graded [P], connecting it to EGF's two-rotation family on S², P f = α f∘a + (1 − α) f∘b with 0 < α < 1, for a pair generating a dense subgroup:
    - (1) **SU(2) and S² agree.**
      - (e) on L²₀(SU(2)) implies (e) on L²₀(S²) ⊂ L²₀(SU(2)) by restriction.
      - Conversely, let v_k be almost invariant on the odd (half-integer-spin) or even part. The rank-one operators v_k ⊗ v̄_k are almost invariant in HS(L²₀), whose Γ-invariants are the SO(3)-invariants (Γ is dense) ⊕ ℂ·I_{V_j}. The invariant component has norm² ≤ max 1/dim V_j ≤ 1/2.
      - The rest is almost invariant in a sum of nontrivial integer-spin irreducibles, i.e. inside ∞·L²₀(S²). Averaging over the copies yields almost-invariant vectors in L²₀(S²).
      - So the zero-one law holds verbatim for Haar-random pairs of rotations of S² (Haar on SO(3)² is the image of Haar on SU(2)²).
    - (2) **(e) ⇔ one-sided (a).** By the identity Re⟨Pf, f⟩ = ‖f‖² − ½[α‖f∘a − f‖² + (1−α)‖f∘b − f‖²] (round 1), with ½·min(α, 1−α)·ε² ≤ 1 − c ≤ ½ε².
    - (3) **(e) ⇒ r(P|L²₀(S²)) < 1.**
      - If r = 1, some |λ| = 1 is an approximate eigenvalue (a boundary point of the spectrum). By strict convexity, U_a v_k − λv_k → 0 and U_b v_k − λv_k → 0. Then v_k ⊗ v̄_k is almost invariant under a and b.
      - On L²₀(S²) = ⊕_{ℓ≥1} V_ℓ, multiplicity one, its SO(3)-invariant part has norm² ≤ 1/3. The remainder is almost invariant inside ∞·L²₀(S²), contradicting (e).
      - This agrees with [[conze2013ergodicity]] Cor. 3.12: no non-trivial character is realised by an L² eigenfunction, because SO(3) has no non-trivial continuous character.
      - And (c) ⇒ (e) always.
    - So for every pair and every weight α ∈ (0, 1), **(a), (c) and (e) on L²₀(S²) coincide**, and the zero-one law applies to all three at once. ‖P|L²₀(S²)‖ = 1 always (round 1: f(x) = ⟨x, axis(ab⁻¹)⟩). Under the "full measure" alternative, Haar-a.e. pair of rotations would give EGF's two-rotation P both lean-egf's `HasBGSpectralGap` and r(P|L²₀) < 1, which is what correction C-30 needs. With no constant.
- **(ii) Constants.** None. The result is purely qualitative. Lemma 2.3 is the only effective statement: a Kazhdan constant for words of length ≤ L transfers to the generators divided by L. Combined with the identity in (i)(2): a certified ε for words gives the one-sided bound c ≤ 1 − min α_i·ε²/(2L²) for the generators (reader's derivation).
- **(iii) Computation.** None. For the review's adversarial row 11 ("certified gaps need arithmetic or Kesten"), this paper is no counter-example. It shows that the generic case is all-or-nothing and still open. It gives no non-arithmetic pair with a proved, let alone explicit, gap. The leading conclusion stands: explicit gaps come from arithmetic (LPS, golden gates) or from Kesten-type weak containment.
- **(iv) Lean.**
  - (1) **Provable from Mathlib.** Lemma 2.3's inequality ‖U_w v − v‖ ≤ ℓ(w)·max_s ‖U_s v − v‖ for isometries U_s and words w (induction on `FreeGroup` reduced words, triangle inequality, `LinearIsometry`). It gives a lemma `kazhdan_const_of_words` usable for every EGF family: for any measure-preserving family, a gap certificate for a set of words transfers to the generators.
  - (2) **Definition.** Def. 2.1 is the right Lean form of notion (e): `HasKazhdanGap (U : Fin n → H →ₗᵢ[ℂ] H) (V : Submodule ℂ H) : Prop := ∃ ε > 0, ∀ v ∈ V, ∃ k, ε * ‖v‖ ≤ ‖U k v - v‖`, with V = L²₀.
  - (3) **Named Prop, `GJS_ZeroOne_Pairs`.** Hypotheses: none. Conclusion: μ_Haar(SG₂) ∈ {0, 1}. This is of little use to lean-egf, because it settles nothing about a given pair.
  - (4) The transfer (i)(3), (e) ⇒ r < 1 for dense rotation families of S², would need the multiplicity-one harmonic decomposition of L²(S²) and Hilbert–Schmidt tensors. Spherical harmonics are absent from Mathlib (mathlib-inventory), so carry it as a named Prop citing [[conze2013ergodicity]] Cor. 3.12, or prove it once harmonics exist.

## Contradictions and tensions
- [[gamburd1999spectra]] Consistent. PS restate GJS's conjecture (1), almost every tuple has a gap, and leave it open. They say their Definition 2.1 is equivalent to GJS's (via Fisher). The reader's check: GJS define "gap" through lim_N ‖ẑ(π_N)‖ < ‖z‖, and for dense Γ every block is strict, so lim < ‖z‖ ⟺ sup_N < ‖z‖ ⟺ no almost-invariant vectors. Consistent with the GJS note. Theorem 1.2's proof shows that the comeagre alternative is exactly GJS's problem (2) for pairs (every pair generating a dense subgroup, i.e. acting ergodically on S², has a gap).
- [[bourgain2012spectral]] and [[benoist2014spectral]] Consistent. PS cite BG for the algebraic dense case and note that it is a null set, so it does not decide the law. Nothing here is effective, in line with round-1's ineffectivity consensus.
- [[conze2013ergodicity]] Confirmed. The reader's transfer (e) ⇒ r(P) < 1 on L²₀(S²), for dense rotation families with any positive weights, is an instance of Cor. 3.12 (no non-trivial character realised in L²). It gives a direct proof for S² by the v ⊗ v̄ argument.
- [[benoist2014spectral]] Remark 1 / [[parzanchevski2017super]] §5.1. Not touched. The paper's notion (e) is insensitive to the norm/radius split, and the reader's (i)(3) shows (e) ⇒ r < 1 while ‖P‖ = 1 for two rotations. That is consistent with the round-1 counterexample to Remark 1.

## Open questions
- Which alternative holds, in measure and in category? Both are open. A single dense pair without a gap would make SG₂ meagre (Theorem 1.2), while BG gives gaps for all algebraic dense pairs.
- Can the zero-one law be made quantitative, for instance "for a.e. pair, ε(a, b) ≥ some function of the Diophantine type of (a, b)"? GJS's diophantine conjecture (4) and Benoist–de Saxcé's almost-Diophantine criterion point this way.
- Does the law transfer to weighted, non-symmetric averages with a **uniform** rate? It transfers qualitatively ((i)(3)), but the rate r(P) depends on the pair in an uncontrolled way.

## Leads for next round
- term: zero-one law for spectral gap; Out(F_n) action on character varieties (Goldman ergodicity); ergodic components by tr[a, b] (Pickrell–Xia); Banach–Ruziewicz problem; word maps on compact groups; Kazhdan pair; meagre/comeagre spectral gap.
- cited: [3] D. Fisher, "Out(F_n) and the spectral gap conjecture", IMRN 2006, Art. ID 26028 (the equivalence of definitions; the fibrewise theorem); [5] W. Goldman, "An ergodic action of the outer automorphism group of a free group", GAFA 17 (2007) 793–805; [8] Pickrell–Xia, Comment. Math. Helv. 77 (2002) 339–362; [9] J. Rosenblatt, Trans. AMS 265 (1981) 623–636 (a gap on L²(S²) ⇒ Ruziewicz); [2] Drinfeld 1984; [7] Margulis 1980; [10] Sullivan 1981.
- not cited, relevant: Benoist–de Saxcé's almost-Diophantine criterion (in the KB) as the quantitative handle; "random pairs SU(2) spectral gap" work after 2026 (forward citations of this paper).
- author: O. Pikhurko; K. Sakamoto; D. Fisher; A. Máthé.
