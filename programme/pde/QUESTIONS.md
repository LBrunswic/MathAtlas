# Uniqueness questions seen by causality

Vocabulary of `15-determination.tex` and `16-dominating.tex`. Keys [XX]: `SOURCES.md`; a star means « not opened ». Examples, and the full proofs of R3 to R6 and R11 to R17 (field `argument` of each `[[result]]`): `atlas.toml`. « checked_by » says who has checked the mathematics: the author of this file, a second reader, or Lean. Lean names are in the strict libraries.

Domination by a cone field is a statement on *covectors*: which hypersurfaces can stop a solution (R1). So each question of uniqueness has two halves: *order and convexity* (which cones, which domains) and *analysis* (which covectors are bad, for a given class of solutions).

---

## 1. Theorems of the catalogue

### R1. The bridge is an equivalence
*C a closed cone field with no empty fibre. Its causality dominates at u if and only if u is unique across the hypersurfaces of C.*

One direction is `thm:bridge`. Conversely let v = u on {φ < φ(p)}, with dφ_p > 0 on C(p). As C is closed, dφ(z) ≥ c|z| on C near p, so φ increases strictly along causal curves near p. In a small U, y ≤_U p and y ≠ p give φ(y) < φ(p). So v = u near y, and v = u near p.

Hence dominating cones are the duals of convex cones of « good » covectors. Conditions on the second derivatives of φ (pseudo-convexity) are not seen by a cone field.
**checked_by: lean**: `Causal.dominates_iff_uniqueAcross`.

### R2. Constant coefficients
*C a constant closed cone, not empty. It dominates P(D)u = 0 (smooth solutions, or distributions) if and only if no real characteristic covector is positive on C.*

*If*: Holmgren [LL, Theorem 1.6] and R1. *Only if*: for σ characteristic there is a smooth solution of support {σ ≥ 0} (Hörmander, Theorem 8.6.7, quoted in [Kal]); for P homogeneous it is f(σ). If σ > 0 on C it is 0 near each y ≠ 0 before 0, and not near 0.
**checked_by: second reader.** Lean, « only if », for equations with plane waves: `Causal.Equation.IsLinear.not_dominates_of_planeWave`. Lean, both halves, for heat in ℝ × ℝⁿ and smooth solutions: `Causal.HeatCones.constPair_dominates_heat_iff`; there the cone may depend on the point: `Causal.HeatCones.dominates_iff_horizontal`.

### R3. A hyperbolic operator has a slowest causality
*P hyperbolic in the direction dt, Γ the component of dt in {P_m ≠ 0}, Γ\* its dual. Γ\* dominates. Each causality which dominates, along which t increases, invariant by translation, causally arc-connected and with ≤ closed, is faster than that of Γ\*.*

*Idea*: the covectors positive on a dominating cone form a convex set, which contains dt and no characteristic covector; so it is in Γ. A closed semigroup whose elements can be cut into small ones is a convex cone. The part on cones follows also from a classical fact: the hull of the support of the fundamental solution is Γ\* [JMR, p. V-4].
**checked_by: second reader.** Lean, for the wave equation in every dimension: `Causal.lightCone_leNested_of_dominates`; the converse, in every dimension: `SymmetricHyperbolic.dominates_waveEquation_iff`.

### R4. Smooth linear waves: the light cones are the slowest
*Let Pu = □_g u + X(u) + au, g smooth, dt time-like, C a closed cone field with dt > 0 on C and no empty fibre, which dominates P. Then C contains the light cones.*

*Idea*: on a null hypersurface, a progressing wave gives a smooth solution which is 0 on one side, and not on the other near p. The hypersurface has a conormal σ ≠ 0, null, positive on C(p). In dimension at least 2 the fibres of C may be empty.

Each half of domination is enough, by time reversal. With `thm:linear-waves`: C dominates at u if and only if it contains the light cones.
**checked_by: second reader.** Lean: the equivalence on every time-oriented surface, `Lorentz.linearWaveEquation_tfae_of_finrank_two`; for e^{2f(t)}(−dt² + |dx|²) in every dimension, X and a functions of t, `Lorentz.conformalSlab_linearWaveEquation_tfae`; for every metric, *if* the progressing solutions exist, `Lorentz.dominates_linearWaveEquation_iff_of_hasNullSolutions`. *Left in Lean*: these solutions for n ≥ 2, that is, a linear Cauchy problem with variable coefficients.

### R5. No bubble if and only if Osgood
*(1) Let g be continuous, T a constant time-like vector in a chart, and |g_{y+sT} − g_y| ≤ C ω(s) locally, with ∫₀ ds/ω = ∞, ω continuous and nondecreasing, ω(0) = 0, ω > 0 after. Then locally J⁺(p) is in the closure of I⁺(p). (2) If ω is concave and the integral converges, a metric of modulus ω in dimension 1+1 has a bubble.*

*Idea*: push a causal curve along T by f_ε, with f' = Kω(f) + ε; Osgood's condition gives f_ε → 0. Metrics which are Lipschitz in time are included, whatever the regularity in x; [GP, Theorem 1.3] has push-up under this condition for some products.
**checked_by: lean.** `Lorentz.osgood_tfae`, `Lorentz.TimeOrientation.coneCausality_pushUp_of_osgood`, `Lorentz.OsgoodBubble.isCausalBubble`.

### R6. « J or I? » depends on the equation
*Let g be a continuous Lorentzian metric, V a continuous causal vector field towards the future, w constant along all the integral curves of V, continuous or not. Let C_lim be the causality whose curves are the finite chains of uniform limits of time-like curves. If w = 0 near each y ≠ p before p for C_lim, then w = 0 near p.*

*Idea*: the integral curves of V + εT are time-like and converge to integral curves of V, on which w is constant.

For the closed cones themselves, in Lean: `Causal.ConePair.dominatesEquation_invariants`; for a continuous velocity, `Causal.dominatesEquation_halfLine_annihilated`.

C_lim may be strictly slower than J: [CG, Example 1.11]. A bubble alone does not imply it: with max(u,0) in place of |u| there is a bubble, and C_lim = J. In the same example, for the wider class of the solutions in the sense of distributions, C_lim fails (1_{u>0}), and J fails too (the indicator of the bubble): J is not a remedy. J is needed, and enough, for the equation ∂_x v = 0 everywhere, ∂_u v = 0 off the axis {u = 0}.
**checked_by: lean**: `Causal.ConePair.limCausality_dominatesEquation_transportAlong`, `Causal.TimelikeLimits.limCausality_strictly_slower`, `Causal.TimelikeLimits.offAxis_not_dominated`, `Causal.TimelikeLimits.flatOff_separates`; `Causal.TimelikeLimits.half_bubble` and `half_axis` for the second bubble, whose points and those of the axis are after 0 for C_lim. Second reader for the distributions, and for the equality C_lim = J there.

### R7. Equations without maps
`thm:determination` compares germs only: a **presheaf of sets** is enough. The bridge passes from « good points » to « v = u on an open set »: it needs a **separated** presheaf. So classes modulo null sets, distributions and entropy solutions are allowed. *Proposed for* `def:equation`.
**checked_by: second reader.**

### R8. The segment and the double cone
In Minkowski space the domains of the sideways causalities of {(t,0) : |t| ≤ T} cover {|t| + |x| ≤ T}, and the segment determines nothing more. This is the classical form of the timelike tube theorem [SW]; [LRR, Example 1.17]. Proof: entry `wave-constant`. **checked_by: second reader.**

### R9. Smooth incompressible Euler has no causality which is good at every solution
*Let n ≥ 2. No closed cone field dominates it, lateral or not: each one fails at some constant solution. Let n = 2. A closed cone field dominates at the constant solution c if and only if each of its cones contains (1,c) or −(1,c), and neither dt nor −dt is positive on it.*

*Idea*: two families of solutions, a change to an accelerated frame, and moving vortices. The first one works at every smooth solution, for every causality with t increasing. The second one works at c if neither (1,c) nor −(1,c) is in the cone of some point. Conversely the vorticity is transported, and a field of the plane with no divergence and no vorticity is holomorphic. So the sideways cones of e dominate at 2e, and not at 0. It is the criterion of R2 for the equation linearised at c.

Navier-Stokes is dominated by the horizontal half-lines, at every solution (second reader). Entries `euler-incompressible`, `navier-stokes`.
**checked_by: lean**: `Causal.EulerVortex.not_dominatesEquation_euler`, `Causal.EulerVortex.dominates_const_iff`, `Causal.EulerVortex.sideways_example`, `Causal.PdeNegative.not_dominates_euler`. *Left*: n ≥ 3 at c, where the vorticity satisfies a linear system along the flow; the solutions which are not constant.

### R10. Two halves
Entropy and viscosity solutions are determined by the past, not by the future (entries `burgers`, `hamilton-jacobi`). `thm:determination` uses one half. *Proposed*: « dominates the past ». **checked_by: second reader.**

### R11. The dominating cone fields generate Strohmaier's envelope
*Let M be time-oriented, P a wave operator with analytic coefficients on M, and O open. For A open, let c(A) be the union of A and of the domains D^±(S) in W, for all open W, all S ⊂ A ∩ W closed in W, and all closed cone fields on W, with non-empty fibres, which dominate P on W. Let Y be the union of the iterates cⁿ(O). Then Y is the smallest open set Z ⊃ O with the two properties: (h) if a homotopy of time-like arcs has its first curve and its ends in Z, it stays in Z ([LRR, Definition 1.9]); (d) the domains D^±(S) of the light cones in W are in Z, for S ⊂ Z ∩ W closed in W. This set is the envelope E(O) of Strohmaier.*

*Idea*: ⊃, small double cones for the sideways cones. ⊂, let Sol be the maps equal locally to 0 or to the indicator of the complement of Z: it is an equation; `thm:bridge` and `thm:determination` apply to it as they are. No step of the proof is left open. Analyticity is used for uniqueness across space-like conormals only: coefficients analytic in t are enough [LRR, Theorem 1.14].
*Credit*: the envelope, and the uniqueness on it for metrics analytic in time, are in [Str, Section 2.4 and Theorem 3.2], after Araki in Minkowski space. His two properties are the domain of a Cauchy surface, and time-like curves with fixed ends; they generate the same set as (h) and (d) (proof in `atlas.toml`). What we add, as far as found, is that this set is made of the domains of the dominating cone fields.
**checked_by: second reader**; the author for the text on the equality of the two sets.

### R12. Coupling fills the convex hull, n ≤ 3
*P₁u = αv, P₂v = βu: two wave operators with constant coefficients on R^{1+n}, homogeneous of order 2, solid future cones Γ₁, Γ₂ on which t increases, α, β constants, (α,β) ≠ (0,0), n ≤ 3. The domain of influence of the origin is the whole convex hull Γ of Γ₁ ∪ Γ₂, if αβ ≥ 0, and for all αβ < 0 except a countable set.*

*Idea*: the fundamental solutions are positive measures, so the support of E₁\*E₂ is the sum of the supports, which is Γ; the dependence on αβ is entire.

*For data on a set S of {t = 0}*, without coupling, the pair is determined on D₁ ∩ D₂. If S is closed and convex this is the domain of the hull. For some S which are not convex it is larger.

*Lean, for two transports in place of the waves, n = 1*: the influence of the origin is the hull iff (α,β) ≠ (0,0), with no exceptional αβ (`Causal.CouplingHull.influence_eq_hull_iff`); with a coupling, the initial condition on S closed determines exactly the domain of the hull (`Causal.CouplingHull.determined_iff_mem_domain`). The slowest causality does not see the coupling (`Causal.CouplingHull.dominates_iff_uncoupled`).
**checked_by: second reader.**

### R13. Dimension 1+1: Osgood's condition is sharp for the wave equation of a metric
*Let ω be a concave modulus. These are equivalent: (i) ∫₀ ds/ω = ∞; (ii) for every continuous Lorentzian metric with a time orientation, of local modulus Cω, on an open set of R², the closed light cones dominate d\*du = 0 among the continuous weak solutions in W^{1,1}_loc.*

Among the locally Lipschitz solutions no condition is needed: the closed light cones of every continuous metric dominate. So the class of the solutions decides too.

What is sharp is the condition on the modulus, not on one metric. (i) ⇒ (ii) needs no concavity, and contains H¹_loc. The counterexample is in H¹ only if ∫₀ ds/ω² < ∞. No lower order term and no density.

*Idea*: (i) ⇒ (ii): the equation is exactly two transports ∂_t w + f∂_x w = 0. For E(t) = ∫|w|dx, with a cut-off, and m(t) = ∫|∂_x w|dx, regularise f at the scale δ: E' ≤ C(ω(δ)/δ)E + Cω(δ)m for every δ > 0. The scale may depend on t: δ = E(t) gives E' ≤ Cω(E)(1 + m), and Osgood's lemma gives E = 0. No curve, and no theorem on measures; for the derivatives ∂_x w, uniqueness is known in every dimension [AB, Theorem 1], [CJMO, Theorem 3], and the second proof is near this one. The converse: f(x) = sgn(x)min(ω(|x|),1), null directions (1,f), (1,f−2), Φ(r) = ∫₀^r ds/min(ω,1), h(s) = e^{−1/s} for s > 0 and 0 for s ≤ 0: u = h(t − Φ(|x|)) is a solution, 0 for t ≤ 0 and not after, and |u_x| ≤ C/min(ω(|x|),1). Lipschitz solutions: mollify; the error along a null field is at most Lip(u) times the oscillation of the metric.
**checked_by: lean**: `Lorentz.RoughWaves.coneCausality_dominates_of_osgood`, `Lorentz.RoughWaves.osgood_iff_dominates`, `Lorentz.RoughWaves.exists_wave_not_dominated`, `Lorentz.RoughWaves.exists_wave_not_dominated_sobolev`, `Lorentz.RoughWaves.coneCausality_dominates_lipschitz`.

### R14. Metrics independent of t
*g continuous, independent of t, with ∂_t time-like. The light cones dominate □_g u = 0 for u ∈ H¹ (weak solutions).*

*Idea*: mollify in t, and use the current of energy of ∂_t. Lower order terms are not treated.
It is also the case C = 0 of R17, by another proof.
**checked_by: lean**, on a vector space: `Lorentz.OsgoodWavesN.coneCausality_dominatesAE_of_invariant`; the proof by mollification: second reader.

### R15. Transport: 2a + b > 1
*f continuous, div f = 0, f bounded in time with values in C^{0,b}, u bounded in time with values in C^{0,a}, ∂_t u + div(fu) = 0. If 2a + b > 1, the half-line (1,f) dominates.*

*Idea*: the commutator of Constantin, E and Titi gives the conservation of w²; so uniqueness across the hypersurfaces of (1,f), and R1. The flow is not used, and w may not be constant along the curves of f. For w bounded, renormalisation gives the same if f is continuous and W^{1,1} in x. The threshold is that of Obukhov and Corrsin [CCS].
*Constancy does fail*, with a = b = 1/2 and div f = 0: an explicit f on ℝ × ℝ², homogeneous of degree 1/2, and u = t − x₁|x|^(−1/2); the curve x = 0 is one of f, and u(t,0) = t.
**checked_by: lean**, for f and u continuous in (t,x): `Causal.HolderTransport.dominatesEquation_weakTransport_of_divFree`; the example: `Causal.HolderTransport.sol_notMem_invariants`. The case of W^{1,1}: second reader.

### R16. Under Osgood's condition the light cones dominate, among the solutions of class C², in every dimension
*a^{ij} real, symmetric, of Lorentzian type, of modulus Cω in all the variables near each point, ∫₀ ds/ω = ∞; Pu = a^{ij}∂_i∂_j u + b^i∂_i u + cu, b and c only locally bounded, real or complex. The closed light cones dominate Pu = f among the solutions of class C².*

The operator is not in divergence form. No ω has to be concave, and b, c need not be measurable. Quasilinear: a(x,u,du) with such a modulus in x, and Lipschitz in (u,du).

*Idea*: mollify a at the scale δ(s), s = φ − φ(p) + |x−p|², where δ' = Kω(δ) + ε. By Osgood's condition δ → 0 with ε, K fixed. Take the current of energy with the weight e^{−Λs}/δ(s). The derivative of 1/δ absorbs ∂ã = O(ω(δ)/δ) if K is large, and the error (a−ã)∂²u contributes only O(ω(δ)), since ∂²u is bounded. Then ε → 0, and Λ → ∞.
Necessity in this class: not in Lean, and the counterexample of R13 is not in this class, since it is not Lipschitz. By [DSP1, Remark 3], Colombini and Del Santo have a counterexample when the condition fails; we have not read it.
One neighbourhood serves for all the solutions. The Cauchy problem on a half space, with u of class C² up to the boundary and everything given on that side, follows: the equation gives ∂_t²u = 0 on the boundary, so the extension by 0 is of class C².
*On the novelty*: [DSP1, Remark 3] calls the question open in 2004, and names no class of solutions. The abstract of Colombini and Del Santo (2002), which it cites there, defines uniqueness with solutions of class C² and bounded complex coefficients; for a real principal part of this modulus, not in divergence form, R16 gives that uniqueness. We found no earlier proof, but we searched titles and abstracts only, and did not open their paper, nor the full text of Colombini-Lerner (1995), nor Del Santo-Jäh (2013). The proof is short, and it may be known: a specialist has to be asked before it is called new.
**checked_by: lean**: `Lorentz.OsgoodClassical.linear_dominatesEquation`, `Lorentz.OsgoodClassical.dominates_of_coefficients`, `Lorentz.OsgoodClassical.exists_nhds_forall_eq_zero_of_coordinates`, `Lorentz.OsgoodClassical.eventually_eq_zero_of_halfSpace`.

### R17. Under Osgood's condition the light cones dominate the wave equation in H¹, in every dimension
*g a continuous Lorentzian metric with a time orientation on a manifold. Near each point, in a chart of class C¹, |g_{y+rT} − g_y| ≤ C ω(|r|) for one constant time-like vector T, with ∫₀ ds/ω = ∞, ω nondecreasing. The closed light cones dominate ∂_i(√|g| g^{ij} ∂_j u) = 0 among the functions u of H¹_loc, modulo null sets.*

The hypothesis is that of R5 (1): the same condition on g gives push-up, no bubble, and domination. Nothing is asked across T: R14 is the case C = 0. « Modulo null sets »: « v = u near y » is read « almost everywhere near y ». Among the continuous functions of H¹_loc the domination is the usual one.

*Idea*: coordinates (t,x) whose lines x = const are lines of T, so that the coefficients keep the modulus ω in t. Replace them by their mean in t at the scale δ(t), δ' = Kω(δ) + ε. Solve the dual problem backward, in spaces of finite dimension in x, for these coefficients: the energy of ψ is at most C(δ(T)/δ(t))^{1/2}. The error in the pairing is ∫ω(δ)²|dψ|² ≤ Cδ(T)ω(δ(T)), which tends to 0 with ε. No regularity in x is used, and no localisation in frequency.

The local uniqueness holds for ∂_i(A^{ij}∂_j u) = 0, A continuous, symmetric, of Lorentzian type, with the modulus along T: no density is needed, so n = 1 with det(A) not constant is included.
*Not treated*: terms of lower order in the theorem on metrics (the estimate has them, `Lorentz.OsgoodDuality.ae_eq_zero_lower`: b of modulus ω in t, c bounded); b only bounded, with u in H¹ only; coefficients only measurable in x. Necessity: R13, and only for ∫₀ ds/ω² < ∞.
*On the literature*: not found in what was read, which is titles and abstracts for a large part; the list, and what was not read, are in `lean-lorentz/campaign/T-lor-osgood-duality/LITERATURE.md`. A specialist has to be asked before it is called new.
**checked_by: lean**: `Lorentz.OsgoodWavesN.coneCausality_dominatesAE_of_osgood`, `Lorentz.OsgoodWavesN.coneCausality_dominates_of_osgood`, `Lorentz.OsgoodWavesN.osgood_pushUp_and_dominates`; the local uniqueness, `Lorentz.OsgoodWavesN.WaveNear.eventually_eq_zero`, `Lorentz.OsgoodWavesN.exists_ae_eq_zero_of_isWeakOn`; the estimate, `Lorentz.OsgoodDuality.ae_eq_zero`.

---

## 2. Open questions, ranked

« Open » means: called so in a source, or not found in the searches listed in `SOURCES.md`.

### Q1. Does the wave equation follow its light cones under Osgood's condition, for n ≥ 2?
*g of modulus ω in all the variables, ∫₀ ds/ω = ∞, u ∈ H¹. Do the light cones dominate □_g u = 0?*

**Answered, as written here: yes**, R17 (H¹, divergence form) and R16 (C², not in divergence form, bounded lower order terms). This says nothing on whether it was known: see the remarks on the literature in R16 and R17. What the table still calls open is the rest.

| case | answer | proof or source |
|---|---|---|
| ω(s) = s log(1/s), all n, lower order terms of [CM] | yes | [CM, Theorem 1.4, Remark 1.6], b_j, c_j ∈ C^α, 1/2 < α < 1 |
| n = 1, wave equation of a metric, Osgood, u continuous in W^{1,1} | yes | R13, Lean: `Lorentz.RoughWaves.coneCausality_dominates_of_osgood` |
| n = 1, wave equation of a metric, only continuous, u locally Lipschitz | yes, without Osgood | R13, Lean: `Lorentz.RoughWaves.coneCausality_dominates_lipschitz` |
| n = 1, ∂_j(a_jk ∂_k u) with det(a) not constant, Osgood, u ∈ H¹ | yes | R17, the local uniqueness in Lean: `Lorentz.OsgoodWavesN.exists_ae_eq_zero_of_isWeakOn`, then R1; for u only in W^{1,1}: open |
| independent of t, ∂_t time-like, all n | yes, without Osgood | R14, Lean: `Lorentz.OsgoodWavesN.coneCausality_dominatesAE_of_invariant` |
| all n, Osgood, u of class C², lower order terms only bounded, not in divergence form | yes | R16, Lean: `Lorentz.OsgoodClassical.linear_dominatesEquation` |
| depending on t only, Hölder | expected yes, without Osgood | duality with the Gevrey theory [CM, p. 2, on Colombini, De Giorgi, Spagnolo]; finite speed for the dual problem to be verified |
| all n, wave equation of a metric, Osgood along one time-like direction, continuous in x, u ∈ H¹ | yes | R17, Lean: `Lorentz.OsgoodWavesN.coneCausality_dominatesAE_of_osgood` |
| the same with b^i∂_i u, b only bounded, u ∈ H¹ | **open** in our sources | for u ∈ C²: R16. [DSP1, Remark 3] (2004) calls the sufficiency of Osgood's condition « an open problem », and names no class of solutions |
| u less regular than H¹, Osgood, n ≥ 2 | **open** in our sources | log-Lipschitz: [CM, Theorem 1.4], H^s, s > 1 − α |
| Osgood fails, all n, class W^{1,1} | no | R13, the counterexample, with flat variables; n = 1 in Lean: `Lorentz.RoughWaves.exists_wave_not_dominated` |
| Osgood fails, ∫₀ ds/ω² < ∞, all n, H¹ | no | the same; n = 1 in Lean: `Lorentz.RoughWaves.exists_wave_not_dominated_sobolev` |

*Order*: everything else; under Osgood the cones have no bubble (R5). *Analysis*: uniqueness across one space-like hypersurface.
*First step*, for what remains: b bounded and u ∈ H¹. The dual operator contains ∂_i(b^iψ), which the energy of ψ does not control; R16 avoids duality, but needs ∂²u.
**checked_by: second reader** for the statement; the rows as in R13, R14, R16, R17.

### Q2. Is there a sideways causality for analytic semilinear waves?
*F analytic, n ≥ 2, □u = F(u), smooth solutions. Do the sideways cones dominate?*

The difference of two solutions satisfies a linear equation with a real smooth potential q = ∫₀¹F'(su + (1−s)v)ds. Real potentials do not help by themselves (section 3). So a proof must use where q comes from.
*Known*: Holmgren's theorem has no general non-linear form [Met\*]; the counterexamples are not for wave operators, and no non-linear Holmgren theorem was known except at order 1 [LLe, p. 5].
*First step*: F(u) = −u³, second solution 0: is there v ≠ 0 with v = 0 for x₁ < 0? It is the potential q = v² for v itself. Try to build it as in [LQZ].
**checked_by: second reader.**

### Q3. Dimension 1+1, finite energy: between Osgood and ∫ds/ω² < ∞
*Let Osgood fail and ∫₀ ds/ω² = ∞, for example ω(s) = s^b with 1/2 ≤ b < 1. Do the light cones dominate d\*du = 0 for u ∈ H¹?*

*Order*: the null curves branch, there are bubbles. *Analysis*: signed densities in L² for a velocity in C^{0,b}, dimension 1. One point from which the curves leave gives a density 1/ω, which is not in L². So the example of R13 does not work.
*First step*: a set of points of emission of positive dimension, which moves with time; or a proof that a solution in L² cannot be created.
*Around it, in Lean*: no for ω(s) = s^b with b < 1/2 (`Lorentz.RoughWaves.tiltTime_rpow_sobolev`); yes for every continuous metric if u is locally Lipschitz (`Lorentz.RoughWaves.coneCausality_dominates_lipschitz`); yes under Osgood's condition for every continuous u in W^{1,1} (`Lorentz.RoughWaves.coneCausality_dominates_of_osgood`).
*Status*: not found; this precise range was not searched separately.
**checked_by: author.**

### Q4. Transport below the threshold, bounded in time
*0 < a, 2a + b < 1, f ∈ L^∞(C^{0,b}), div f = 0, u ∈ L^∞(C^{0,a}). Is there a solution which no t-increasing causality dominates?*

*Known*: yes for a = 0, that is u bounded, for each concave modulus of f which fails Osgood [LLT, Theorem 2]. For a > 0, anomalous dissipation with exponents in time tied by 1/p + 2/p° = 1 [CCS, Theorem A].
*First step*: read which of these constructions gives two solutions, and not only dissipation, and follow the norm in C^{0,a}.
**checked_by: second reader** for the statement.

### Q5. At which entropy solutions is there a past?
*Isentropic Euler, dimension 2, bounded admissible solutions with values in a compact set of states without vacuum. At which u does a closed cone field with t increasing dominate the past?*

*Order*: domination is a property of one solution. *Known*: yes at Lipschitz solutions, by relative entropy [Daf\*]; no at some solutions born of compression waves [CDK, Corollary 1.2].
*First step*: one planar shock. The literature after 2015 has to be read first; it was not searched.
**checked_by: author.**

### Q6. Is the smaller causality C_lim always enough for finite energy, n = 1?
*Assume that the closed light cones dominate d\*du = 0 in H¹. Does C_lim dominate?*

*Known*: yes for the metric of [CG, Example 1.11], 0 < λ < 1. On each side of the axis w₊ = G(sgn(u)|u|^{1−λ}/(1−λ) − x), with the same G since a function of H¹ has no jump, and w₊ is constant if λ ≥ 1/2. If w₊ = 0 near the null curve which arrives at a point of the axis, then G = 0 near the corresponding value, and w₊ = 0 near this point. This null curve is a limit of time-like curves. So both causalities dominate. Yes also for solutions constant along all the null curves (R6).
*The hypothesis is needed*: it fails for f₊ = sgn(x)|x|^b, b < 1/2.
*First step*: a metric with bubbles at a Cantor set of points.
**checked_by: second reader.**

### Q7. One theorem of determination for unknowns up to gauge
*An equivalence between u and v is given near a closed S. Does it extend to D⁺(S), if it extends near each p from the events before p?*

**Answered, when the changes of gauge are the sections of a sheaf of groups of maps.** *M locally compact, causally arc-connected, ≤ locally closed; u determined by the past up to gauge. If (R) the stabilisers of u are determined by the past, and (A) S is not reached again from D⁺(S), the equivalence extends to a neighbourhood of D⁺(S), in one way.* With a Cauchy surface S, J⁺(S) and J⁻(S) closed, no time loop, and both directions: to M. None of (R), (A), « ≤ locally closed » can be left out. If the action is free, none of them is needed, nor local compactness: this contains `thm:determination`, for a solution u.
*Maxwell*: for dA = F with F given, A is determined up to A ↦ A + dχ if and only if the causality is connected just before each point; every constant closed cone in an open half-space, not empty, is suitable. For d*dA = J in ℝ × ℝⁿ one needs also that the field be determined by the past: the light cones do it, and so does every faster causality, for every n and every J, because dF = 0 and d*F = J contain a symmetric hyperbolic system whose energy current is in the light cone. So, if A' = A + dχ₀ near a slice {t = t₀}, then A' = A + dχ on ℝ × ℝⁿ, with χ = χ₀ near the slice; and near D⁺(S), for a closed S which is not reached again.
**checked_by: lean**: `Causal.GaugeAction.DeterminedByPast.exists_equiv`, `.exists_equiv_of_isCauchySurface`; `Causal.PotentialGauge.field_determinedByPast_iff`, `.maxwell_one_exists_gauge`; `.not_exists_gauge_two_slices`, `.not_exists_equiv_winding`, `.not_exists_gauge_leaves`. Maxwell, for every n: `SymmetricHyperbolic.Maxwell.lightPair_dominates_field`, `SymmetricHyperbolic.Maxwell.maxwell_fieldDeterminedByPast`, `SymmetricHyperbolic.Maxwell.maxwell_exists_gauge_light`, `SymmetricHyperbolic.Maxwell.maxwell_exists_gauge_of_slice`. The free case: `Causal.GaugeAction.DeterminedByPast.exists_equiv_of_free`.

*Open.* (1) **Metrics**: the changes of gauge are diffeomorphisms; they move the points, and are not maps U → G. One needs a stack, and the restart (Definition `def:restart`) in place of « extends near p ». (2) **Yang-Mills**: the theorem applies to connections on a trivial bundle, and (R) holds if there are events just before each p, as an equivalence from A to A is parallel (by hand). What is missing is the hypothesis of local determination up to gauge. [BSS] states the Cauchy problem for the stack. (3) **The weaker conclusion**: u and v are equivalent near D⁺(S), by some equivalence. It is false without (R) (`not_exists_equiv_winding`), and without (A) (by hand: ℝ × (ℝ² minus a disc), A = 0, A' = dθ, S a closed ring with a gap at t = 0, and a piece which covers the gap at t = 1/2; there is an angle near each piece, and none near D⁺(S), which goes round the disc). Without « ≤ locally closed »: not known. (4) Is « locally compact » needed?
*First step*: (2), Yang-Mills by a gauge in which the equation is hyperbolic. Maxwell is done for every n (`T-lor-maxwell-gauge`).

### Q8. When is there a slowest cone field, for variable coefficients?
Let N(p) be the set of the covectors across which uniqueness holds. Assume (S): if K is an open convex cone in N(p) and K' is compactly inside K, then K' ⊂ N(q) for q near p. *Is there a slowest dominating cone field with t increasing if and only if each N(p) has a largest open convex cone around dt?*

Both directions use (S): « if », to have a closed cone field; « only if », to extend a cone at p to a dominating field near p. *Known*: yes for constant coefficients and for waves; no slowest one for two times and for elliptic equations.
*First step*: ∂_t² − t²∂_x² with lower order terms, where the cone degenerates at t = 0. (S) may fail there.
**checked_by: second reader** for the role of (S).

### Q9. What R12 leaves
n ≥ 4, where the fundamental solutions are not positive; and whether an exceptional αβ < 0 exists for n ≤ 3.
For two transports, n = 1, there is none: the function of Riemann Σ (αβξη)^j/(j!)² is analytic and is 1 at 0, so it is not 0 on a dense set (Lean: `Causal.CouplingHull.dense_riemann_ne_zero`, `Causal.CouplingHull.coupling_fills_hull`).
*First step*: two waves, n = 1, αβ < 0: the support of the fundamental solution of an explicit operator of order 4. **checked_by: author.**

---

## 3. Thought open, and not open

- **Do the sideways cones resist real potentials?** Called « a challenging open problem » in [LRR, p. 6], and an « open question » in [Ler]. A preprint gives a negative answer; its proof has not been checked by us: [LQZ, v1, Theorem 2.2], and [LQZ, v3, Proposition 4.1] in each Gevrey class s > 1. If it is right, analyticity in t is what matters, not reality. For potentials independent of t the answer is yes, by [LRR, Theorem 1.14].
- **Does causality explain the envelope of an open set?** Yes, for the envelope of Strohmaier: R11. It contains the « timelike envelope » of [SW], which is made of homotopies only, in one step. The holes and the « doldrums » of [LRR] do no harm, since R11 describes both sides by the same local moves.
- **Does a ball distinguish coupled and uncoupled waves?** No: for a convex S the domain of the hull is the intersection of the domains. The right question is on the influence of a point: R12.
- **First steps under Osgood**: n = 1 is R13, now in Lean with its converse (`Lorentz.RoughWaves.osgood_iff_dominates`); coefficients independent of t, R14; all n, for the solutions of class C², R16, and in H¹, R17.
- **Transport for 1 − b < 2a**: R15 (Lean: `Causal.HolderTransport.dominatesEquation_weakTransport`).
- **Is the dual of the hyperbolicity cone the slowest causality?** Yes: R3.
- **Do the cones of a smooth solution of Burgers' equation control its entropy competitors?** No: u = 0 and a shock. Without a common bound on the values, no cone field with dt > 0 determines u = 0 by the past (Lean: `Causal.PdeNegative.not_determinedByPastAE_entropy_of_cone`). At a constant c, for states in [a,b], the smallest cone is given by the speeds [(a+c)/2, (b+c)/2].
- **Is heat dominated by nothing useful?** No: the horizontal half-lines dominate it, and a closed cone field dominates it iff each of its cones contains a horizontal vector (Lean, in ℝ × ℝⁿ: `Causal.HeatCones.dominates_iff_horizontal`).
