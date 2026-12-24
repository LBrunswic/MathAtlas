# 3+1 intuition log — a co-construction

*Started 2026-11-02. The author proposes an intuition; the session answers with what the flat
(G,X) setting forces, what it leaves open, and what would settle it. **[r]** marks the session's own
reasoning, which nobody has proved yet. Entries are append-only: each new entry gets a date, and a
superseded one is marked rather than edited.*

---

## N1 (2026-11-02) — strings interacting along a surface; knotted traces; a minimal surface instead of a cone

### The author's picture

- In string theory, strings interact along a codimension-2 surface (the worldsheet), not at a point.
- Suppose a massive string leaves a **knotted** trace in the future hyperbolic region ℍ³₊ of the link.
  Then near the event, the future is the suspension of a topologically non-trivial hyperbolic
  (cone-)manifold.
- The surface joining the past knot to the future knot could be a **minimal surface**, rather than
  the cone from the centre O.
- **Question:** can such a suspension, which is no longer the pure conical one, still give a
  standard topology?

### Session answer **[r]**

**(a) The manifold M is already standard; the pair (M, S) is what the knot spoils.**
- In the conical picture, M is locally the cone over the link Σ_x. M is a manifold at x iff
  Σ_x ≅ S³ (BBS l.963, one dimension up).
- Knotting the singular set *inside* Σ_x ≅ S³ does not change that, so M ≅ ℝ⁴ near x.
- What the knot changes is the **pair**. The singular sheet near x is the cone over a knot K ⊂ S³,
  which is a disc that is **not locally flat at O** unless K is the unknot. This is the Fox–Milnor
  cone. So the question becomes: can the pair (M, S) be made standard, with S a locally flat
  surface?

**(b) In flat (G,X) geometry, a singular sheet cannot be a curved minimal surface.**
- At a codimension-2 point y, the local model is (the 2+1 BBS line model) × ℝ (REVIEW §D).
- The holonomy around the sheet lies in the **pointwise** stabiliser of its tangent plane P. So the
  sheet develops into the fixed set of a non-trivial isometry, which is an affine 2-plane.
- Consequently every sheet is **totally geodesic**: minimal, but planar. All the curvature of S sits
  on the lower strata: junction lines (codim 3) and vertices (codim 4).
- **A lone string cannot even bend.** Take a timelike junction line where only two sheet-pieces
  meet. Its link is a spherical cone S² with exactly two cone points. Those points are antipodal,
  with equal angles: the "football", by Troyanov's classification of spherical metrics with two
  cone points, which has to be checked against `references/` before it is cited. So the two pieces
  are one plane. Bending needs a third sheet: **strings bend only by interacting.**
- For spacelike junction lines, the analogue is BBS's own commented-out
  `le:interaction` (TeX l.1128–1129): *"a singularity is an interaction iff the HS-surface has at
  least 3 singularities"*. It is announced and never proved in the paper.

**(c) The minimal-surface picture belongs to Ricci-flat geometry, not to flat geometry.**
- In 2+1, vacuum Einstein means locally constant curvature. That is why BBS's (G,X) approach
  captures *all* of 2+1 gravity with particles.
- In 3+1, vacuum means Ricci-flat, which is not flat: there are gravitational waves.
- A curved, Nambu–Goto-like worldsheet would need a non-flat vacuum outside the string, which is
  beyond any (G,X)-structure.
- So the flat cone-manifolds of this campaign are the **wave-free sector** of 3+1. The author's
  minimal surface is either outside that sector, or it survives in *discrete* form:
  - a **polyhedral** worldsheet with a balance condition at each junction line;
  - at a timelike junction, that balance is exactly the existence condition for the spherical cone
    sphere (Troyanov's angle condition, already `TroyanovAngleCondition` in gx);
  - physically, this reads as tension balance at a string Y-junction.

  The analogy "balance at junctions ≈ discrete stationarity, hence discrete minimality" is a
  heuristic. It is not a theorem.

**(d) Inside flat geometry, a "smeared" interaction is a polyhedral worldsheet, and its topology is
a question of 4-ball genus.**
- Replace the single vertex O by an *interaction region*: a ball B containing several vertices,
  junction lines and sheet-pieces. Each point of B is still conical, with its own link, so smearing
  does not remove vertices; it distributes them.
- The pair (B, S ∩ B) is standard, i.e. S is a locally flat surface, iff **every vertex link is an
  unknotted circle** (for a vertex of a surface; vertices where three or more sheets meet carry a
  graph instead).
- Globally, let K ⊂ ∂B ≅ S³ be the knot that the singular set traces on the sphere around the region
  (past and future strands together). A smeared interaction with a locally flat worldsheet of
  genus g exists *topologically* iff K bounds a **PL** locally flat genus-g surface in B⁴.
  - A disc exists iff K is **smoothly** slice. In dimension 4 the PL and smooth categories agree.
  - In general the genus must be at least the smooth 4-ball genus g₄(K).
- **Striking consequence.** Flat structures are piecewise linear, so they see *smooth* 4-dimensional
  topology, not topological. Freedman's topologically-slice-but-not-smoothly-slice knots, such as
  the untwisted Whitehead double of the trefoil, could not be smeared to a disc in flat geometry,
  although a topological disc exists.
- The **genus of the interaction worldsheet** is bounded below by g₄ of the knot it resolves, which
  is a 4-ball analogue of a string loop order.

**(e) In 2+1 terms, this is BBS §7.2 surgery.**
- BBS replace a *cylindrical neighbourhood* (Def, TeX l.3019) of a particle point by one containing
  an interaction (Lemma `surgery-key`, l.2950; Cor l.3042).
- The 3+1 version would replace the cone over K by a polyhedral worldsheet inside B, with the
  boundary data on ∂B held fixed.
- So the non-conical "suspension" the author asks about is a **surgery on a cylindrical
  neighbourhood**, not a new local model. Every point stays conical; only the *region* is
  non-conical.

### Open, and what would settle it

| id | question | what would settle it |
|---|---|---|
| N1-Q1 | Does an HS³-sphere exist whose singular set is a **closed knotted cone geodesic** inside the ℍ³₊ region, with the rest (photon sphere, dS³, ℍ³₋) regular? Physically: a knotted closed string born at x. | Hyperbolic cone-manifolds of infinite volume with a cone knot and a standard conformal boundary S². Geometrically finite cone-manifold theory (Hodgson–Kerckhoff for deformations; Bromberg for the geometrically finite case) is the place to look. **Not yet in `references/`**, and the citations must be fetched and checked before use. |
| N1-Q2 | The same, with K passing through every region (a string through x, knotted in Σ_x). | As N1-Q1, plus an HS³ gluing across ∂ℍ³₊, which needs the photon sphere's two Möbius structures to match (REVIEW §D, codim 4). |
| N1-Q3 | Do two singular points on an HS²-sphere force antipodality (BBS's unproved `le:interaction`)? This decides whether spacelike strings can bend without interacting. | A proof by the developing map, or a counterexample. It belongs to W2/W4 of REVIEW §E. |
| N1-Q4 | Can every smoothly slice knot be realised as the boundary of a **flat** polyhedral disc interaction, i.e. with the geometric constraints (causality, positivity, balance) and not only the PL topology? | First test: the unknot with a non-trivial band move (a ribbon disc). Then 6₁, the first non-trivial slice knot. |
| N1-Q5 | Should the campaign admit the Ricci-flat (non-flat) sector, where curved worldsheets live, or stay inside (G,X)? | The author's ruling. Admitting it leaves the gx library's scope. |

---

## N2 (2026-11-02) — two competing theories, a physical selection principle, and the Ricci-flat sector

### The author's direction

- **Build both theories and compare them:**
  - **F**, flat (G,X), polyhedral;
  - **R**, Ricci-flat, with conical sheets.
- There may be many polyhedral, non-minimal interacting sheets. **The right property should come
  from physics.**
- The author's main interest is **R**, because it allows physically realistic interactions: a long-range
  gravitational field coming from the interaction core, Ricci-flat and Schwarzschild-like far away.

### What the literature already says about the competition (checked by web search 2026-11-02; PDFs **not yet archived**)

- **The thin limit of a self-gravitating string (Boisseau, Charmousis and Linet).**
  Sources: gr-qc/9607029 (Phys. Rev. D 55, 616, 1997) and gr-qc/9710071 ("Can a self-gravitating thin
  cosmic string obey the Nambu-Goto dynamics?"). Model the string as a smoothed cone in GR and let its
  radius go to zero:
  - in general, the worldsheet of the central line is **totally geodesic**;
  - it obeys **Nambu–Goto**, i.e. is a minimal surface, only when an extra constraint is imposed on
    the core model.

  So the F-versus-minimal competition already exists *inside* R. Totally geodesic is the generic
  thin limit; minimal needs a core assumption. The "property from physics" is a property of the
  **thick-string model**: which matter fills the core.
  - The global-vortex variant (gr-qc/9708001) also concludes "totally geodesic".
  - The scalar-tensor variant (gr-qc/9706020) gives "generically null extrinsic curvature; with a
    constraint, only the mean curvature vanishes".
- **Thin strings are not distributional sources (Geroch–Traschen, Phys. Rev. D 36, 1017, 1987).**
  For their regular class of metrics, curvature can concentrate only on codimension ≤ 1. Strings
  (codim 2) and point particles (codim 3) are excluded. Consequences for R:
  - "Einstein's equations with a string source" has no meaning in the thin limit.
  - R must be posed either **geometrically**, as a Ricci-flat metric off the sheets with a prescribed
    conical behaviour at them (BBS-style, a local-model definition), or as a **limit of thick
    strings**.
  - Later frameworks, Garfinkle's class and Colombeau nonlinear distributions, are the known ways
    around this. *[to verify on archive]*

### Comparison of the two theories **[r]**, to be grounded entry by entry

| axis | F: flat (G,X) | R: Ricci-flat with conical sheets |
|---|---|---|
| local model at a sheet | (2+1 BBS line) × ℝ; holonomy fixes the plane pointwise | tangent cone = an F model (the bridge conjecture below) |
| shape of a sheet | totally geodesic: locally an affine plane | totally geodesic in the curved metric generically; minimal (Nambu–Goto) under a core constraint (BCL) |
| bending | only at junctions (N1 (b)) | possible through the ambient curvature; gravitational waves can travel along the string *[to ground: Garfinkle–Vachaspati travelling waves]* |
| string **endpoints** | impossible: a round-sphere link with one cone point does not exist, so strings end only at junctions **[r]** | possible **on horizons**: Schwarzschild pierced by a string (Aryal–Ford–Vilenkin 1986), a black hole pulled by a string (the C-metric, Kinnersley–Walker) *[to verify]* |
| **point particles** (codim 3) | none: a timelike line whose link is a regular round S² is regular, so the 3+1 analogue of a 2+1 particle is a *string* | yes: Schwarzschild cores, black holes |
| negative-mass sheets (θ > 2π) | allowed (BBS l.1157) | appear as **struts** holding black holes apart (Bach–Weyl, Israel–Khan) *[to verify]* |
| long-range field | none: locally flat outside the sheets; only global holonomy and deficit | ADM/Bondi mass; Schwarzschild at leading order when asymptotically flat; **conical at infinity** if a string reaches infinity (Schwarzschild × deficit) |
| interactions | junction balance = holonomy product = 1 (non-linear momentum conservation); the continuation is **not unique** (BBS Rem l.2766, already in 2+1) | thin-limit dynamics ill-posed (Geroch–Traschen); determinism must come from the thick-string model |
| formalisability (Lean) | high: gx/ETT, waves W0–W5 | the causal and topological skeleton (ETT is metric-free) and the link/tangent-cone layer; the analysis stays at paper level for now |

### The bridge between the theories **[r]** (conjecture)

**Conjecture.** At a point of an R-spacetime with conical singularities (under a regularity class
still to be fixed, e.g. polyhomogeneous edge expansions in the sense of Mazzeo's edge calculus), the
**tangent cone** is the flat cone over a singular HS³-sphere. So **F classifies the infinitesimal
singularities of R**.

If this holds:
- the whole link layer (REVIEW §B, L0–L2) is shared by both theories;
- the theories differ only in how the cones are assembled:
  - F assembles them rigidly, by flat gluing;
  - R assembles them with curvature in between, which is where the long-range field comes from.

### Candidate selection principles from physics, cheapest to test first

1. **Y-junction kinematics.** Compare F's holonomy balance at a timelike junction (Troyanov's
   condition on the spherical link) with the Nambu–Goto junction constraints of Copeland, Kibble and
   Steer (2006) *[to verify]*. Do they agree to first order in Gμ?
2. **Reconnection (intercommutation).** Abelian-Higgs simulations, starting with Shellard 1987
   *[to verify]*, say crossing strings exchange partners. Does that pick one F continuation among
   the many?
3. **The Regge action.** Is Σ (area × deficit) − Σ (tension × area) stationary among polyhedral
   continuations? (The Schläfli identity kills the variation of the deficit angles.)
4. **The thick-string limit.** Which core matter gives "totally geodesic" and which gives
   "Nambu–Goto" (BCL's extra constraint)? This is the physical input that decides between the two
   sheet laws in R.

### The author's target, stated

**Interaction core → Ricci-flat → Schwarzschild far field.** The exact solutions above (Schwarzschild
with strings, the C-metric, Israel–Khan) are the **static and stationary test cases**: a core with
strings attached and a computable far field. The dynamical version, where a string loop collapses into
a core that then radiates, is where R really departs from F. The relevant literature is the formation
of black holes by collapsing cosmic-string loops (Hawking 1990) *[to verify]*.

### Open (N2)

| id | question |
|---|---|
| N2-Q1 | The regularity class for R: Geroch–Traschen-excluded but geometric (Ricci-flat off S, plus a conical edge expansion)? This is what the bridge conjecture is stated over. |
| N2-Q2 | Do the F junction conditions coincide with the Nambu–Goto ones to leading order in Gμ (selection test 1)? |
| N2-Q3 | Archive the eight R references: BCL ×2, Geroch–Traschen, Aryal–Ford–Vilenkin, Kinnersley–Walker, Israel–Khan, Garfinkle–Vachaspati, Hawking 1990. Plus N1's Hodgson–Kerckhoff and Bromberg. Each gets a note with verbatim quotes before any of it is cited as established. |

---

## N3 (2026-11-02) — interactions are not deterministic: an outcome law on moduli space, and a dictionary from geometry to physics

### The author's idea (held for a long time)

- Interacting particles are **not deterministic**.
- **The moduli space of interaction manifolds should contain the law of in→out probabilities.**
- Geometric invariants should carry physical meaning. The angular defect is the mass. In 2+1, as far
  as the author knows, **the momentum law has never been written out explicitly**.

### (a) The 2+1 momentum law, read off the link **[r]**

Let Σ be the HS-sphere at an interaction point x, with singular points p₁…p_n. Fix a base point and
a standard set of loops γ_i around the p_i on the punctured sphere, so that γ₁⋯γ_n = 1 in π₁. The
holonomy P_i := ρ(γ_i) ∈ SO₀(1,2) lies in the **pointwise** stabiliser Γ_{p_i}, which gives the
following correspondence for a single singular point:

| singularity | P_i | physical reading |
|---|---|---|
| massive particle | rotation about the timelike direction p_i ∈ ℍ²_± by the deficit 2π − θ_i | **group-valued momentum**: the axis is the velocity, the angle is the mass. To first order, P_i ≈ 1 + (2π−θ_i)·u_i·J, i.e. linear momentum m_i u_i |
| tachyon | a boost fixing the spacelike p_i | spacelike momentum; the sign ± (BBS l.906–915) says whether light rays are attracted |
| photon | parabolic | null momentum |
| BTZ-like | hyperbolic, degree 0 | black-hole mass (the trace) |
| spin | a translation along the line | **excluded** by the pointwise stabiliser. gx's `massive_particle_intended` has spin (a screw motion) |

**Theorem M (momentum conservation, to state and prove).** The ordered relation

  ∏ P_i = 1

holds. In the causally regular case (Theorem 5.6, type 1), where the past disc carries the incoming
particles and the future disc the outgoing ones, it splits into three parts:

- **(M1) Incoming total.** hol(C₋) = ordered product of the incoming P_i.
- **(M2) Outgoing total.** hol(C₊) = ordered product of the outgoing P_j.
- **(M3) Conservation across the de Sitter annulus.**
  - With no singularity in the annulus, BBS prove that **C₋ and C₊ are projectively isomorphic**
    (Remark after Lemma `surgery-key`, TeX l.3013). That is **conservation of total momentum**.
  - If C₊ is elliptic of angle Θ, the interaction **embeds in the one-particle model 𝒫_Θ** (Lemma
    `surgery-key`, l.2950). So from outside, the whole interaction looks like **one particle of
    total mass 1 − Θ/2π**.
  - With tachyons or photons in the annulus, the two sides differ by one parabolic or hyperbolic
    factor per such singularity (§5.1, l.1926–1930). That is momentum carried off by tachyons and
    photons.

**Linear limit.** Σ m_i u_i (in) = Σ m_j u_j (out) + tachyon and photon terms.

So the law *is* in BBS, but only implicitly, scattered across §5.1 and §7.2, and only for the
elliptic case. Making it explicit is **Theorem M**.

**The dictionary between geometric invariants and physics:**

| geometry | physics |
|---|---|
| deficit 2π − θ | rest mass (×8πG) |
| p ∈ ℍ² | velocity |
| holonomy P | group-valued momentum (non-commutative) |
| the class of the photon-circle holonomy (angle Θ) | total mass of the in- or out-system |
| BBS Def 4.2: closed spacelike dS geodesics have length < 2π | **positive total energy** |
| causality: no CCC, no Misner | no Gott-type time machine *[to ground: Gott 1991; Deser–Jackiw–'t Hooft 1992]* |

**Non-commutativity is physical.** The product depends on the cyclic order of the p_i on the
sphere. That order is geometric data of the interaction, and it disappears only in the linear limit.

**3+1 version.**
- At a junction line, the product of the sheets' holonomies is 1. This is tension balance.
- At a vertex with singular graph K ⊂ S³, the holonomy is a representation of the **knot or graph
  group** π₁(S³ ∖ K) sending meridians to elliptic, boost or parabolic classes. **The Wirtinger
  relations are the momentum law of a knotted interaction.** This connects to N1-Q1, because
  hyperbolic Dehn filling deforms exactly such representations.

### (b) Where the law of outcomes could live **[r]**

- Fix the singularity classes, i.e. the masses. By the Ehresmann–Thurston principle, the space of
  interaction spheres is locally the **relative character variety**

  𝓜(C₁…C_n) = {(P_i) ∈ ∏ C_i : ∏ P_i = 1} / conjugation.

  For n elliptic classes in PSL(2,ℝ) its dimension is 2n − 6, as for hyperbolic cone spheres.
- **It carries a canonical symplectic form**: Goldman's, relative to the boundary classes. On the
  Teichmüller-type component, this is the **Weil–Petersson** form of the hyperbolic cone metric
  *[to verify: Goldman 1984; Weil–Petersson for cone metrics with angles < π, e.g. Schumacher–Trapani,
  Mondello]*.
- **Candidate law.** The probability of an outcome given the incoming data is proportional to the
  **Liouville / Weil–Petersson volume of the fibre** of 𝓜 over the incoming data.
  - For cone angles ≤ π, these volumes are **computable by recursion**: Mirzakhani's volume
    polynomials, extended to cone points *[to verify: Tan–Wong–Zhang; Do–Norbury]*.
  - In the spherical (Euclidean-signature) analogue, Witten's character formula computes the volume
    of the moduli of flat SU(2)-connections on a punctured sphere *[to verify]*.
- **The physics reading.** 2+1 gravity is a Chern–Simons theory whose phase space is a moduli space of
  flat connections (Witten 1988). The Liouville measure is its canonical classical measure, and in
  "effective 3d quantum gravity" the Feynman rules carry group-valued momenta and Haar-measure delta
  functions δ(∏P) *[to verify: Freidel–Livine 2006; Ponzano–Regge with particles, Freidel–Louapre]*.
  The author's "law in the moduli space" would be the semiclassical shadow of that.
- **The key difficulty, where a coupling constant must enter.** Outcomes with different particle
  numbers live on strata of **different dimensions** (2n − 6). Comparing their volumes needs a
  weight per particle, as a vertex factor does in a Feynman expansion. Geometry alone does not fix
  it. That weight is the dimensionful input, e.g. G or ħ in Planck units.
- **The non-compactness question.** Teichmüller space has infinite volume, while moduli space (after
  the mapping class group, i.e. relabelling and braiding) has finite volume. Which quotient is
  physical depends on whether outgoing particles are **distinguishable** and whether **braiding**
  (the order of (a)) is observable.

### What would settle it, cheapest first

| id | step | kind |
|---|---|---|
| N3-1 | State and prove **Theorem M** (M1–M3) in 2+1 from BBS §5.1 / §7.2 | paper; then Lean in gx: holonomy of a punctured HS-sphere. Needs a presentation of π₁ of a punctured sphere, **not in mathlib** |
| N3-2 | Compute 𝓜 and its Goldman volume for the smallest interactions. **2 → 1** (n = 3): 𝓜 is 0-dimensional, so given the incoming pair, P₃ = (P₁P₂)⁻¹ is forced and the outcome is **deterministic**, as momentum conservation says it should be. **2 → 2** (n = 4): 𝓜 is 2-dimensional; the incoming data (P₁, P₂) up to conjugation is 1-dimensional (the relative rapidity); so the **fibre is 1-dimensional**, the analogue of the CM scattering angle. This is the first non-trivial **outcome distribution**: an explicit density on one angle, with the out-masses fixed. Freeing the out-masses adds 2 dimensions | paper / sympy |
| N3-3 | Compare that density with the 2+1 scattering literature *[to verify: 't Hooft; Deser–Jackiw; Carlip's book]* | literature |
| N3-4 | 3+1: momentum law = representations of the knot or graph group of the vertex link; outcome law = volume on the corresponding relative character variety into SO₀(1,3) (dimensions to compute) | research |
| N3-5 | The author's ruling: distinguishable or indistinguishable outcomes (Teichmüller or moduli quotient), and where the per-particle weight comes from | ruling |

---

## N4 (2026-11-03) — Theorem M on paper, and the first outcome law (2 → 2)

*A paper derivation. The topology here is elementary; the cited external results (Goldman's twist
flows) are **[to verify]** before this leaves the notes.*

### Setting

- Σ is a **causally regular** HS-sphere (Thm `tm:thierry` type 1, TeX l.2175).
- The past hyperbolic region D₋ is a disc carrying the incoming massive particles p₁…p_a.
- The future disc D₊ carries the outgoing ones, q₁…q_b.
- A de Sitter annulus A joins the photon circles C₋ = ∂D₋ and C₊ = ∂D₊.
- In this entry: only elliptic singularities, and A and C_± regular, which is BBS's `surgery-key`
  setting (l.2950).
- Write P(x) ∈ PSL(2,ℝ) ≅ SO₀(1,2) for the holonomy of a small positive loop around x.
- Write P̃(x) for its canonical lift to the universal cover G̃ of PSL(2,ℝ). This is the rotation by
  the **real** cone angle, not taken mod 2π (BBS §3.3.1, l.742–744).

### Theorem M (momentum and energy conservation at a 2+1 interaction)

Choose a base point on C₋, with arcs to the p_i in the cyclic order the orientation induces (BBS
l.621–623). Then:

- **(M1) Incoming total.** hol(C₋) = P(p₁)⋯P(p_a).
  - Proof: π₁(D₋ ∖ {p_i}) is free on loops γ_i around the p_i, and a loop parallel to C₋ inside D₋
    is homotopic to γ₁⋯γ_a.
  - Lifted to G̃, this defines the **total angle** Θ₋ ∈ ℝ of the incoming system. Θ₋ is the angle
    of the elliptic ℝP¹-circle C₋ from the hyperbolic side (BBS §5.1, l.1900–1912).
- **(M2) Outgoing total.** hol(C₊) = P(q₁)⋯P(q_b), with total angle Θ₊. The proof is the same.
- **(M3) Conservation.** Θ₋ = Θ₊, **as real numbers**, and hol(C₋) = hol(C₊).
  - At the level of holonomy, this is topology: a loop parallel to C₋ is homotopic across the
    regular annulus A to a loop parallel to C₊.
  - At the level of the **real** angle, it is BBS's remark after Lemma `surgery-key` (l.3013).
    There, the left isotropic foliation of A induces a projective isomorphism ῑ : C₋ → C₊, so the
    two ℝP¹-circles, degree included, are isomorphic.
  - By Lemma `surgery-key`, the interaction then embeds in the one-particle model 𝒫_Θ.
- **Physical reading.**
  - (M1–M2) say total momentum is the ordered product of the group-valued momenta.
  - (M3) says **total energy is conserved as a real number, not just mod 2π**. That is why the
    universal cover G̃ is needed, and the holonomy representation alone does not see it.
  - From outside, the interaction is one particle of total mass M = 1 − Θ/2π.
  - Positivity of the total mass is Θ < 2π. On the annulus 𝒫_Θ ⊃ A, the closed spacelike geodesic
    has length Θ, so this is **exactly BBS Def 4.2** (positive mass, l.1821) **[r]**.
- **With tachyons or photons in A** (beyond the `surgery-key` setting): hol(C₊) = hol(C₋)·∏(one
  parabolic or hyperbolic factor per singularity of A), as in BBS §5.1 (l.1926–1930). This is
  momentum radiated into tachyons and photons. Writing it with the order and the lifts made precise
  is **(M4)**, still to do.

**Conjecture G (Gott exclusion) [r].** Suppose Σ is causal and causally regular, but with C_±
allowed to be non-elliptic. Then C_± is elliptic or parabolic: **the total momentum of a causal
interaction is never spacelike**.
- Heuristic: a hyperbolic total holonomy makes A a quotient of a dS region by a boost. The causality
  of such a quotient (Misner-like) is what has to be checked.
- Physics context *[to verify]*: Gott's two-particle spacetime (1991) has spacelike total momentum
  and contains CTCs. Carroll, Farhi and Guth (1992) and Deser, Jackiw and 't Hooft (1992) show that
  such a total cannot arise from timelike constituents in an open universe.
- In BBS's language this would be a corollary of causality (Def `def:Hcausal`) together with
  Prop `pro.hyphyp`.

### The 2 → 2 outcome law

**The moduli.** Fix four elliptic classes (the masses m₁…m₄). The relative character variety
𝓜 = {(P₁,…,P₄) ∈ ∏ C_i : P₁P₂P₃P₄ = 1}/conj has dimension 2·4 − 6 = 2.

- **Incoming data:** the conjugacy class of (P₁, P₂), equivalently the total angle Φ of P₁P₂ (the
  relative rapidity of the pair, given m₁ and m₂). This is 1-dimensional.
- **The fibre over the incoming data.** P_tot := P₁P₂ is elliptic with fixed point u_tot ∈ ℍ² (the
  **CM frame**). Write R_s for the rotation by s about u_tot. The pairs (P₃, P₄) with
  P₃P₄ = P_tot⁻¹ and the out-masses fixed form exactly one orbit of conjugation by the R_s. So the
  fibre is that orbit. Physically this is 2-body kinematics: in the CM frame the magnitudes are fixed
  by conservation, and **only the direction s is free**.

**The Liouville law.**
- Goldman's Hamiltonian flow of the angle function Φ = angle(hol γ), where γ separates {1,2} from
  {3,4}, is the **twist along γ at unit speed**: conjugate one side by R_s *[to verify: Goldman 1986,
  "Invariant functions on Lie groups and Hamiltonian flows of surface group representations"]*.
- Hence ω = dΦ ∧ ds, the elliptic analogue of Fenchel–Nielsen length–twist.
- **The conditional law on the fibre is therefore uniform in the twist s.**

**The period of s, which is the subtle point [r].**
- At the level of representations, s is defined mod 2π, because R_{2π} = 1 in PSL(2,ℝ).
- **Geometrically** the gluing of D₊ to A along C₊ is a lift to G̃ acting on C̃₊. It is defined
  modulo the deck generator, which is the rotation by the **real** total angle Θ. So the geometric
  twist lives in ℝ/Θℤ, the circle of length Θ.
- Twists by s and s + 2π have the same holonomy but different HS-spheres unless 2π ∈ Θℤ. Here the
  Ehresmann–Thurston map is a local homeomorphism and **not** injective.
- A full Dehn twist about γ (s ↦ s + Θ) changes only the marking, not the spacetime. It is a pure
  mapping class, so the particles' labels are preserved, and **the physical outcome space is the
  circle ℝ/Θℤ.**

**Prediction (2 → 2, fixed species).** The out-pair direction is **uniformly distributed on the
CM-frame circle of length Θ**, the total cone angle: isotropic scattering in the conical CM frame.
- In the weak-gravity limit (Θ → 2π) this is ordinary isotropic 2-body phase space in two spatial
  dimensions.
- Gravity changes the kinematics (group-valued momenta, non-additive total mass) and the **period**
  of the angle (Θ instead of 2π). It does not change the uniformity.

**What the simplest case does *not* fix.**
- **Masses are Casimirs.** The boundary classes are Casimirs of Goldman's Poisson structure, so the
  Liouville measure lives on leaves of fixed mass. **Branching ratios between species, or between
  out-masses, are not geometric**: they need an external measure on masses, which is the particle
  spectrum.
- **Different particle numbers** (2 → 2 versus 2 → 3) compare leaves of different dimension. This
  needs a per-particle weight (N3 (b)).
- **Radiation into tachyons and photons** changes A: a new stratum, (M4).

So the geometry yields the **angular** law canonically, and the **branching** law needs input. That
is a clean division of labour between geometry and physics.

### Next (N4)

| id | step |
|---|---|
| N4-1 | Prove (M3) at the level of the real angle directly from BBS l.2960–3013 (it is their argument), and write (M4) with tachyon and photon factors |
| N4-2 | Prove or refute Conjecture G (whether a boost quotient of the dS annulus is causal) |
| N4-3 | Check the twist-flow claim against Goldman 1986 (archive the PDF) and confirm ω = dΦ∧ds with the normalisation |
| N4-4 | 2 → 3, with the out-masses fixed: dim 𝓜 = 2·5 − 6 = 4, and the incoming data is 1-dimensional, so the **fibre is 3-dimensional**. Its coordinates are the CM direction plus two internal parameters of the out-triple, e.g. the angle and twist of the sub-pair {4,5}. Compute the Liouville density (angle–twist coordinates of a pants decomposition of the out-side). This is the first case where the law is **not uniform** in the naive kinematic variables |
| N4-5 | Lean (later): (M1–M3) need π₁ of a punctured disc with its free generators. **Not in mathlib**; gx's `Paths`/`Galois` may have pieces (check before building) |

---

## N5 (2026-11-03) — Conjecture G becomes Theorem G (spacelike total momentum forms a black hole), and the 2 → 3 law

### Theorem G: the outcome class is set by the type of the total incoming momentum

**What BBS's proof actually uses.**
- In Prop `pro.hyphyp` (TeX l.2056), the hypothesis "H̄ is not a disc" is used **only once**: through
  Prop `pro.hypdegree0` (l.1938), to get that C is a **hyperbolic ℝP¹-circle of degree 0 from the
  hyperbolic side** (l.2083–2085).
- Everything after that runs on that one fact plus positivity and causality: the regularisation of
  tachyons and photons in T (l.2069–2081), the development of the regularised T′ onto W/⟨γ₀⟩
  (l.2087–2101), and the first-return-map argument (l.2129–2147).
- Regularisation acts on the de Sitter side, so it does not change the structure of C from the
  hyperbolic side.

**Proposition G0 (BBS's proof, re-hypothesised).** Let Σ be a positive, causal singular HS-surface.
Let T be a de Sitter region adjacent to a hyperbolic region H along a photon circle C, and assume C
is hyperbolic of degree 0 from the hyperbolic side. Then **either** T is a disc containing exactly
one BTZ-like singularity, **or** ∂T = C ⊔ {one extreme BTZ-like singularity}. In particular, T does
not connect H to a hyperbolic region of the opposite time orientation.
- *Proof:* that of `pro.hyphyp` from l.2083 on, unchanged.

**Lemma F (the funnel lemma) [r], to be written in full.** Let H be a complete hyperbolic cone disc
(the region D₋) with all cone angles < 2π (positive), and suppose the holonomy of its end loop is
**hyperbolic**. Then the end is a funnel, and C is hyperbolic of degree 0 from the hyperbolic side.
- *Sketch.* Minimise length in the free homotopy class of the end loop in H ∖ {cone points}. Loops
  escaping to the end get longer. A minimiser is either a closed geodesic, or a geodesic polygon whose
  vertices are cone points where the *inner* angle is ≥ π. In both cases the region between it and
  C is a regular hyperbolic annulus with locally convex inner boundary and hyperbolic holonomy. That
  annulus embeds in the funnel ℍ²/⟨γ₀⟩, so C is the quotient of an interval between consecutive fixed
  points, i.e. **degree 0**.
- The cone-point bookkeeping is the induction of `pro.hypdegree0`'s proof (l.1957–2017). Note that
  this proof itself assumes the angle relevant to minimisation is < π (l.1979–1981). That is to be
  checked when it is written out.

**Theorem G (classification by total momentum) [r], from G0 + F + Theorem M.** Let Σ be a positive,
causal HS-sphere, let D₋ be its past hyperbolic region, assume D₋ is a disc, and let P_in = hol(C₋)
be the total incoming momentum.

| P_in | end of D₋ | outcome, absent tachyons and photons in the adjacent T |
|---|---|---|
| **elliptic** (timelike total momentum, angle Θ) | conical at infinity, C₋ elliptic | causally regular scattering into a future disc is possible (type 1, `tm:thierry`). By `surgery-key`, from outside it is one particle of angle Θ |
| **hyperbolic** (spacelike total momentum: **a Gott pair**) | a funnel, C₋ hyperbolic of degree 0 (Lemma F) | **no outgoing hyperbolic region through T.** T is a disc carrying **one future BTZ-like singularity**, whose holonomy is P_in⁻¹ by Theorem M; or T ends at an extreme BTZ-like singularity. **The pair forms a black hole** (Thm 5.6, type 2) |
| **parabolic** | a cusp: no photon circle, and D₋ closes up at a cuspidal singularity | the extreme case |

- If T *does* carry tachyons or photons, the holonomies on the two sides of T differ by their factors
  (Theorem M, part M4), and P_in alone no longer decides the outcome.
- **Physical reading.** A causal, positive interaction whose incoming total momentum is spacelike
  cannot emit massive particles into a future disc: it **collapses to a black hole (BTZ-like)
  singularity**. This is the geometric counterpart, inside BBS's local theory, of two pieces of 2+1
  physics *[to verify, archive]*:
  - 't Hooft's resolution of Gott's time machine: the universe crunches before a CTC forms.
  - Matschull's creation of BTZ black holes from colliding particles in AdS. BBS cite this at
    l.1397–1401, and it fits the table above.
- Conjecture G (N4) is the corollary: **in type 1, C_± are elliptic**, i.e. the total momentum of a
  scattering interaction is timelike.

### The 2 → 3 outcome law **[r]**

**Moduli and coordinates.**
- Five elliptic classes (masses m₁…m₅), so dim 𝓜 = 4.
- Use a pants decomposition of the 5-punctured sphere by γ_tot (separating {1,2} from {3,4,5}) and
  γ₄₅ (around {4,5}).
- Angle–twist coordinates are (Φ_tot, s_tot; Φ₄₅, s₄₅). By the elliptic analogue of Fenchel–Nielsen
  coordinates, ω = dΦ_tot∧ds_tot + dΦ₄₅∧ds₄₅ *[to verify: Goldman 1986]*.

**The fibre over the incoming data** (Φ_tot fixed) has coordinates (s_tot, Φ₄₅, s₄₅):
- **s_tot**, the CM direction: uniform on ℝ/Θ_totℤ (as in N4).
- **Φ₄₅**, the total angle of the sub-pair {4,5}, i.e. its gravitational invariant mass. It ranges
  over the **kinematic interval** where the two pants (3, 45, tot) and (4, 5, 45) exist with the
  prescribed elliptic classes. Three elliptic elements with product 1 exist iff a hyperbolic cone
  sphere with three cone points exists, which is the triangle condition on the angles.
- **s₄₅**: uniform on ℝ/Φ₄₅ℤ. The geometric period is the **real** angle Φ₄₅, by the argument of
  N4.

**Integrating out the twists gives the law of the sub-pair's angle:**

  **dP(Φ₄₅) ∝ Φ₄₅ dΦ₄₅ on the kinematic interval.**

The period of s₄₅ is what produces the factor Φ₄₅. This is the first non-uniform law.

**Check against special relativity (weak gravity).**
- In 2+1 gravity the deficit of a system at rest is 8πG × (its energy) (Deser–Jackiw–'t Hooft
  *[to verify]*). So Φ₄₅ = 2π − 8πG M₄₅, and dP ∝ (1 − 4G M₄₅) dM₄₅.
- Relativistic 3-body phase space in **2 spatial dimensions**, written in the sub-pair mass, is
  **uniform in M₄₅**. The reason: 2-body phase space in 2 spatial dimensions is ∝ dθ/√s, with no
  power of |p|, so dΦ₃ ∝ d(M₄₅²)/M₄₅ ∝ dM₄₅. *[standard, to verify against a reference]*
- **The Liouville law reproduces it as G → 0**, with an explicit **gravitational correction factor
  (1 − 4G M₄₅)** that suppresses heavy sub-pairs.
- This is the first quantitative statement of the program: **geometry gives phase space plus a
  gravitational correction**.
- The kinematic interval's ends should likewise tend to [m₄ + m₅, E_cm − m₃] in the CM frame.

### Next (N5)

| id | step |
|---|---|
| N5-1 | Write Lemma F in full, including whether the angle-< π restriction in `pro.hypdegree0` (l.1979–1981) is a genuine restriction |
| N5-2 | Verify the Goldman normalisation, ω = dΦ∧ds with geometric twist period Φ. **The 2 → 3 law depends on it** |
| N5-3 | Compute the kinematic interval of Φ₄₅ exactly (triangle conditions for elliptic triples in PSL(2,ℝ), with real angles in the universal cover) |
| N5-4 | Archive the physics references: Deser–Jackiw–'t Hooft 1984, Gott 1991, Carroll–Farhi–Guth 1992, 't Hooft 1992, Matschull 1999, and a 2+1 phase-space reference |

---

## N6 (2026-11-03) — what Seppi's work gives the cocycle suspension, and the first 3+1 vertex examples

The reading is `SEPPI-READING.md`, with sources in `sources/seppi/` (seven papers, sha256 recorded).
All 55 table quotes were re-checked against `pdftotext` by the main session; every one is found in
its paper. Below, **[q]** = established by a quoted source, **[r]** = inference.

**Design consequences for L0/L1 (to be adopted after the gx round-2 audit):**

1. **Equivariance on germs, not on a fixed neighbourhood [r].** With boosts present there is no
   bounded H-invariant neighbourhood of the apex. So `ConicStructure`'s equivariance must be required
   on germs at the apex (on U ∩ h⁻¹U, shrinking), not on a fixed U_p.

2. **The radial cocycle takes values in germs at 0 of homeomorphisms of [0,∞) [r], refining the
   author's "cocycle on Susp L".** H acts on germs of Susp L at O by (σ, r) ↦ (h·σ, ρ(h,σ)(r)), and ρ
   satisfies the cocycle identity. There are three instances:

   | instance | ρ(h,σ)(r) | where it is used |
   |---|---|---|
   | trivial | r | Riemannian / Thurston (the current `ConicStructure`) |
   | linear scalar | c(h,σ)·r, with c(h,σ) = ‖hσ‖ for the unit-sphere section | the flat point suspension Sing HS^n → Sing E^{1,n} (L3b) |
   | projective | b·r/(1 + a·r) | the HS-level suspension at a **null** point p (photon, extreme BTZ, cuspidal) |

   In the projective case, the pointwise stabiliser of a null vector (null rotations) has no
   invariant complement to ℝv, so no linear chart exists at p.

   **The class of ρ is canonical** (projective setting [q] FS1–FS6, Fillastre–Seppi §2–3); a choice
   of section changes ρ by a coboundary.

   **The obstruction, sharpened [r].** The class is trivial on a subgroup iff every element has
   eigenvalue 1 on each null ray it fixes. A boost fails this, which is the sharp form of F2. BBS's
   pointwise stabiliser is precisely this condition along the apex ray. On non-null rays, the
   hyperboloid / de Sitter normalisation v/√|Q(v)| is invariant, so ρ ≡ id there.

   **The celestial suspension becomes a twisted cone.** It is homeomorphic to Susp Σ, because the
   structure group (germs of homeomorphisms of [0,∞) fixing 0) is contractible. The homeomorphism
   needs a choice of trivialisation; the geometry does not.

3. **Correction: spin is not an instance of the point suspension [q][r].** The aside under ruling 1
   ("spin later as an instance of H") was the session's, not the author's, and it is wrong. A screw
   holonomy fixes no point: with spin, the singular line "is a circle and not a line"
   (Barbot–Meusburger 1108.1005 [q]). Spin belongs to the **line model**, as a translation cocycle
   z ↦ z + a·r + τ, i.e. the `Affine` bridge to `quotientBase`. Both Bonsante–Seppi (elliptic) and
   Nie–Seppi (parabolic) express "no spin" as the triviality of the translation cocycle around the
   singularity [q]. A null singular line already carries a second cocycle z ↦ z + a·r even without
   spin [r].

4. **The curvature family κ ∈ {−1, 0, 1} (BBS-Q8) [r].**
   - In the Klein chart at p, the curvature-κ model is the H-invariant region
     D_κ = {w : −κQ(w) < 1}, with the same H, link and cocycle for every κ.
   - Fillastre–Seppi's transition by "blowing up a point" sends D_κ to D_{κt²} [q].
   - So there is **one suspension with a family of domains**. This holds for germs only: BBS's AdS
     e(Σ) extends past the chart.

5. **The first 3+1 vertex examples: Riolo–Seppi's foams [q].** The four-dimensional cone-manifolds
   transitioning from hyperbolic to AdS have singular loci made of:
   - **spacelike sheets with boost holonomy** (tachyonic sheets);
   - **triple-junction spacelike edges**, whose link is a theta-graph;
   - **four-valent vertices**, whose link carries the tetrahedron's edge graph, K₄.

   No massive, photon or knotted strata occur, and they say it is unknown whether embedded-surface
   singular loci can even deform. The links do not depend on κ [r], so these give **flat 3+1 vertex
   links** too: singular HS³-spheres whose singular graph is K₄ inside the de Sitter region. Their
   half-pipe meridians are Minkowski translations, i.e. dislocations, so they fall outside the
   spinless setting.

**Still open from the reading:**
- the conformal-factor reading of ρ on the photon sphere ∂ℍ^n (to check against a reference);
- whether BBS's light-like HS singularities act projectively as predicted by row 3 of the table;
- Nie–Seppi 2111.04532 and Danciger's half-pipe papers, not yet fetched.

---

## N7 (2026-11-03) — Benzécri: the suspension systematised

### The author's recollection

Benzécri did a lot of work on **affine suspensions**. The author was inspired by it at the time, and
thought **the general approach should be systematised to the singular case**.

### The classical construction *[to verify, archive]*

- **Source.** J.-P. Benzécri, *Sur les variétés localement affines et localement projectives*,
  Bull. SMF 88 (1960) 229–332.
- **The construction.** Start from a real projective manifold M, developing into the projective
  sphere S^n = (ℝ^{n+1}∖0)/ℝ₊*, with holonomy lifted to GL(n+1). Pulling back the ℝ₊*-bundle
  ℝ^{n+1}∖0 → S^n gives a **radiant affine** (n+1)-manifold: a cone over M, carrying the Euler
  (radial) vector field.
- **Two classical quotients:**
  - the quotient by a homothety, M × S¹, is the **Benzécri suspension**;
  - the quotient by a projective automorphism is the **affine suspension**.

  (Modern literature on radiant affine manifolds and generalised affine suspensions: Choi; Fox,
  arXiv:2106.04270 *[to verify]*.)

### Why this is exactly the framework the campaign needs **[r]**

1. **It is the intrinsic form of the author's "cocycle on Susp L"** (ruling 2026-11-03).
   - HS^n *is* the projective sphere S^n of V = ℝ^{1,n}, and SO₀(1,n) ⊂ SL(n+1) acts **linearly**. So
     the lift from projective to linear holonomy is canonical, and the Benzécri cone over a singular
     HS-manifold is canonical: the ℝ₊*-bundle with its Euler flow.
   - The cocycle c(h,σ) on Susp L is this cone written in the trivialisation given by a radius
     function (the unit sphere: c = ‖hσ‖).
   - The class of c is canonical; c itself is not. This matches N6 (2).
   - The **flat point suspension Sing HS^n → Sing E^{1,n} is Benzécri's radiant cone with the apex
     added.**
2. **Linear versus projective radial action.** These are the two Benzécri-type suspensions, and they
   explain the two cocycle instances of N6 (2).
   - **(B1) The linear (radiant) suspension** at the origin of a vector space: (G ≤ GL(V), S(V)) →
     (G, V). Rays are lines through 0, and the radial action is r ↦ c(h,σ)·r.
     - G = SO(n+1) gives c ≡ 1: Thurston's Euclidean cone.
     - G = SO₀(1,n) gives a non-trivial c: Minkowski.
   - **(B2) The projective suspension** at a point p = [v] of S(V): (Γ_p, S(V/ℝv)) → (G, S(V)). This
     is BBS's 𝔢(L), along projective segments [p, −p] (TeX l.776–781).
     - A direction at p is defined only **modulo v**, so g sends [v + t w] to [v + t(a v + b w′)],
       which is [v + (b t/(1 + a t)) w′]. **The radial action is r ↦ b r/(1 + a r).**
     - When v is timelike or spacelike, v^⊥ is an invariant complement, so a = 0 and the action is
       linear.
     - When v is null, the null rotations admit **no** invariant complement, so a ≠ 0 is
       unavoidable. This is exactly N6's projective instance, now *derived* rather than observed.
3. **The whole BBS / Thurston / thesis scheme becomes one recursion of Benzécri suspensions:**

   E^{1,n} ←(B1)— HS^n ←(B2)— {S^{n−1}, HS^{n−1}, E^{n−1}₊ ⊔ S^{n−2} ⊔ E^{n−1}₋} ←(B2)— …

   - The first step is linear and every later step is projective.
   - At each step, the "link by signature" layer (REVIEW §B, L2) chooses the linear group: the
     pointwise stabiliser of the stratum's tangent subspace.
   - The Riemannian branch is the special case in which every cocycle is trivial (orthogonal
     groups).
4. **What "singular" adds to Benzécri.** Benzécri's suspension takes a *regular* projective manifold
   and produces a cone without its apex. Systematising to the singular case means three things:
   - the input is a singular (a.e.) projective manifold Σ (`SingularGXStructure`);
   - the output is a singular (G, V)-manifold on the twisted cone **with** the apex;
   - the regularity of the apex, and of every ray, is read off Σ. This is the "ray over a regular
     point is regular iff …" result now proved in `Celestial` (`mk_mem_reg_iff`, with compact links),
     in the radius-preserving case.

   So **gx L0 = the singular Benzécri suspension**, in its two forms (B1) and (B2).

### Consequence for the Lean redesign (after gx graduates the current three modules)

| new module | what it defines |
|---|---|
| `RadiantCone` (B1) | for G ≤ GL(V), the cone over a singular (G, S(V))-manifold as the ℝ₊*-bundle with the Euler flow; its identification with `Susp Σ` via a radius function, with the cocycle as the coordinate form; the apex; regularity |
| `ProjectiveCone` (B2) | for p = [v] ∈ S(V) and its pointwise stabiliser, the cone over a singular (Γ_p, S(V/ℝv))-manifold inside S(V), with the projective radial cocycle; the linear specialisation when ℝv has an invariant complement |

The current radius-preserving `ConicStructure` is the trivial-cocycle special case. The counterexamples
in `Affine` (`isEmpty_conicStructure_nullIsom0_stabilizer`) mark exactly where the cocycle becomes
necessary.

**References to archive:** Benzécri 1960 (numdam), the relevant chapter of Goldman's *Geometric
structures on manifolds*, and Choi's work on radiant affine manifolds.

---

## N8 (2026-11-03) — correction from gx: radial cocycles and Hausdorff quotients

gx proved at 78d83f7 that REVIEW §H.2's tachyon and photon quotient, built with the Euclidean-radius
action, is **not Hausdorff**:
- `GX.rayLiftQuotient_tachyon_not_t1`;
- `GX.rayLiftQuotient_photon_not_t2`.

The repair, certified in gx, is `GX.ThetaLiftQuotient`: ℤ acts on θ alone, and an equivariant
developing map is built from a fundamental-domain curve.

**The lesson for the Benzécri radiant cone (B1) [r].** Quotients are where the radial cocycle
c(h,σ) matters.
- Let ⟨g⟩ act on the cone with a non-trivial cocycle along an orbit, as a boost does. The product
  ∏ c(g, g^k σ) tends to 0 or ∞ along the orbit, so the orbits accumulate at the apex (or at
  infinity), and the quotient fails to be Hausdorff near the apex.
- Benzécri's own suspension (Ch.1 §3) quotients the cone by a **homothety** λ. That is a constant
  cocycle acting freely on each ray, and it gives the compact V × S¹. It is the clean case.
- For singular lines, the quotient must be taken **away from the apex**: the line model × ℝ, as in
  gx's ThetaLift, quotienting the angular variable only.
- So `RadiantCone` should state the Hausdorff criterion for a quotient explicitly. The cocycle's
  growth along orbits decides it.

---

## N9 (2026-11-22) — Lemma F written out: degree 0 from positivity, through the lifted holonomy

*The planner's entry for roadmap target T-3p1-funnel-lemma (N5-1). It supersedes N5's sketch of
Lemma F, which is left as written. **[q]** is a verbatim quote of `legacy/labeled/colI_v1.tex`;
that file, `legacy/orig/colI_v1.tex` and `sources/1010.3602/eprint/colI_v1.tex` have the same line
numbers. **[r]** is the session's reasoning, checked nowhere else. Nothing here is compiled.*

### Outcome

- **Lemma F holds**, in the form stated in §1 below, which is slightly stronger than N5's. The proof
  in §2–§4 is complete at the **[r]** level. It does not minimise length. It rests on one relation
  between lifted holonomies, (N) of §3, which is proved there.
- **N5's sketch fails as written once a cone angle is ≥ π.** A length minimiser can pass through a
  cone point. There, minimality makes the angle on the side of C at least π (not the inner angle),
  so the annulus between the minimiser and C is not locally convex. Example (E) in §5 shows this
  with two cone points of angle 1.8π. The sketch is sound when every cone angle is < π.
- **`pro.hypdegree0`'s own angle step is not a genuine restriction** (§6). That step is at
  l.1991–1992, not l.1979–1981 as N5 cites.
- **A correction to N5's Theorem G table** (§7, parabolic row). Positivity also gives the elliptic
  row its bound Θ₋ < 2π.

### 1. Statement

**Lemma F [r].** Let Σ be a singular HS-surface. Let H be a hyperbolic region of Σ adjacent to a
photon circle C, and let H̄ be H together with the cuspidal singularities in its closure (BBS's H̄,
l.1941). Assume H̄ is homeomorphic to a disc and that C is its end. Let p₁ … p_m be the time-like
singularities of H, with cone angles θ₁ … θ_m. Let q₁ … q_n be the cusps of H̄, and write
a = m + n. Assume **positivity**: 0 < θ_j < 2π for every j (BBS's definition, l.1510–1511:
« all time-like singularities have a cone angle less that $2\pi$ » [q]). Orient C as the boundary
of H. Let hol̃(C) ∈ G̃ be the holonomy of the ℝP¹-structure on C from the hyperbolic side
(l.1905), taken for the generator of (eq>) (l.733–737). Then:

- **(F1)** if a ≥ 1, hol̃(C)·x < δx for every x ∈ ℝP̃¹;
- **(F2)** if hol(C) is hyperbolic, C is a hyperbolic ℝP¹-circle **of degree 0** from the
  hyperbolic side, and the end of H at C is a funnel: a neighbourhood of C in H ∪ C is isometric
  to a neighbourhood of one end of ℍ²/⟨g⟩, g = hol(C);
- **(F3)** if hol(C) is parabolic, C is a parabolic ℝP¹-circle of degree 0, hence positive
  (l.754–756);
- **(F4)** if hol(C) is elliptic, its angle satisfies 0 < Θ < 2π.

N5's Lemma F is (F2) for n = 0 (« a complete hyperbolic cone disc »). (F4) is N4's « Positivity of
the total mass is Θ < 2π », now derived for a disc D₋ rather than assumed. Completeness of H is not
used: the proof needs finitely many singularities (H is of finite type, l.1933–1936) and the
collar of C (§3.4).

### 2. Conventions

The paper's own definitions, quoted:

- the order: « We fix a homeomorphism between $\widetilde{\R\PP}^1$ and the real line: this defines
  an orientation and an order $<$ on $\widetilde{\R\PP}^1$. » (l.676–677) [q]
- δ: « Let $\delta$ be the generator of the center $\Z$ such that for every $x$ in
  $\widetilde{\R\PP}^1$ the inequality $\delta x > x$ holds. » (l.684–685) [q]
- the decomposition: « Parabolic and hyperbolic elements can all be decomposed as a product
  $\tilde{g}=\delta^kg$ where $g$ has the same nature (parabolic or hyperbolic) than $\tilde{g}$,
  but admits fixed points in $\widetilde{\R\PP}^1$. The integer $k \in \Z$ is uniquely defined. »
  (l.696–698) [q]
- the generator and the sign of the degree: « Let $\gamma_0$ be the generator of $\pi_1(L)$ such
  that, for the canonical orientation defined above, and for every $x$ in the image of the
  developing map: » (l.733–734), followed by the displayed inequality « \rho(\gamma_0)x > x »
  labelled eq> (l.735–737), and « According to the inequality \eqref{eq>}, the degree $k$ is
  non-negative. » (l.740) [q]
- degree 0: « In this case, $L$ is isomorphic to the quotient by $g$ of a segment $]x_0, x_1[$
  admitting as extremities two successive fixed points of $g$. » (l.752–753) [q]
- the structure from the hyperbolic side: « $C$ inherits, as conformal boundary of $A_{H}$, a
  $\R\PP^1$-structure that we call \textit{$\R\PP^1$-structure on $C$ from the hyperbolic side.} »
  (l.1905) [q]
- cone points: « time-like singularities are nothing but the usual cone singularities of hyperbolic
  surfaces, since they admit neighborhoods locally modeled on the Klein model of the hyperbolic
  disk. » (l.806–807) [q]

The orientation and the rotation lifts **[r]**:

- **Orientation.** H is oriented so that its developing maps preserve orientation. ∂ℍ² carries the
  boundary orientation of ℍ², and ℝP̃¹ carries the lifted order. Then the canonical orientation of
  the ℝP¹-circle C (l.729–731: the one for which the developing map preserves orientation) is the
  boundary orientation of H, and γ₀ is C traversed as the boundary of H. If BBS's fixed order is
  the opposite one, every inequality below reverses at once and no conclusion changes.
- **R̃_c(φ)**, for c ∈ ℍ² and φ ∈ ℝ, is the lift of the rotation about c by angle φ along the
  one-parameter rotation group. In the visual-angle coordinate ψ at c, which identifies ℝP̃¹ with ℝ
  and in which δ is ψ ↦ ψ + 2π, R̃_c(φ) is ψ ↦ ψ + φ. Hence R̃_c(2π) = δ, and:
  - **(S)** for 0 < φ < 2π, x < R̃_c(φ)x < δx for every x ∈ ℝP̃¹;
  - **(S′)** an element g̃ ∈ G̃ with a fixed point satisfies g̃x < δx for every x.
    Proof: the fixed set is δ-invariant and non-empty. Take a fixed point u with u ≤ x < δu. Then
    g̃ preserves [u, δu], so g̃x < δu ≤ δx.
- Both (S) and (S′) survive conjugation in G̃, because conjugation by an order-preserving
  homeomorphism commuting with δ preserves the pointwise inequalities.

### 3. Lifted holonomy of the end: the relation (N)

**3.1 Tangent lifts [r].** Fix u₀ ∈ UTℍ² and identify PSL(2,ℝ) with UTℍ² by g ↦ g·u₀.

- **The tangent lift.** Let γ be an immersed closed curve in the regular part, based at ∗, with
  u₀ the developed γ′(0). Its developed unit tangent field is a path in PSL(2,ℝ) from 1 to
  ρ(γ). Its lift to G̃ from 1 ends at **T̃(γ)**, a lift of ρ(γ). Under regular homotopy T̃(γ)
  changes by conjugation only.
- **The framing lift.** Let X be a nowhere-zero vector field on a surface S in the regular part.
  Developing X gives a map S̃ → PSL(2,ℝ), x̃ ↦ g(x̃), equivariant for ρ. It lifts to G̃
  because S̃ is simply connected, and the lift is equivariant for a unique homomorphism
  ρ̃_X : π₁(S) → G̃ lifting ρ. This is a homotopy invariant, not only a regular-homotopy one.
- **The comparison.** If w(γ, X) is the number of turns of γ′ relative to X along γ, then
  **T̃(γ) = δ^{w(γ,X)} ρ̃_X(γ)**, up to conjugation. The tangent path is the X-path
  right-multiplied by the rotation at the base point through the angle from X to γ′, and that angle
  grows by 2π·w(γ, X).

**3.2 Cone points and cusps [r].** Let σ be a small circle about a cone point p of angle θ, traversed
counterclockwise. It develops to an arc of angle θ of a circle about the developed p, and its
tangent field is carried along by the rotation group about that point. So T̃(σ) = R̃(θ): the
« rotation by the real cone angle », P̃(p) of N4 (l.330–331 of these notes).

Let σ be a horocycle about a cusp, traversed counterclockwise. Its tangent field is carried along
by a parabolic one-parameter group, so T̃(σ) is the lift of that parabolic element that has fixed
points.

**3.3 The end [r].** By BBS l.1898–1905, a closed annulus A ⊃ C has a hyperbolic side A_H whose
conformal boundary is C. Near each point of C, A_H ∪ C is a Klein chart near ∂ℍ² (the HS-structure
at a photon). The construction:

- **The field X.** Take a thin collar N ⊂ A_H of C and a nowhere-zero field X on N whose geodesic
  rays leave through C near the foot of the collar. Rays pointing towards the boundary from a point
  close to it fill an open interval of directions of angle less than π. So local choices patch by a
  partition of unity, normalised.
- **The two lifts.** The visual map x̃ ↦ (endpoint of the developed X-ray) is dev_C ∘ e on Ñ,
  for a continuous equivariant e : Ñ → C̃. Two lifts to ℝP̃¹ of one map from a connected space
  differ by a constant δ^m. On the image of dev_C, equivariance then gives
  ρ̃_X(γ₀)·y = hol̃(C)·y. Two elements of G̃ that agree on an open interval are equal. So
  **ρ̃_X(γ₀) = hol̃(C)**.
- **The circle c.** Let c be a closed curve in N that is homotopic to C and transverse to X (a level
  of a collar coordinate s with ds(X) > 0). Then w(c, X) = 0, so **T̃(c) = hol̃(C)**.

**3.4 The relation (N) [r].** Let S be H̄ less small open discs about the p_j and cusp neighbourhoods
about the q_j, cut off outside c. S is a disc with a holes, so it embeds in the oriented plane; let
X₀ be the constant field there. Choose a base point on c and arcs to the small circles σ_j in the
cyclic order (Theorem M, (M1)). Then [c] = σ₁′ ⋯ σ_a′ in π₁(S), with σ_j′ the based conjugates.

By Hopf's Umlaufsatz, each of c, σ₁, …, σ_a has w(·, X₀) = +1, since each is a counterclockwise
simple closed curve. So by 3.1–3.3:

  hol̃(C) = T̃(c) = δ·ρ̃_{X₀}(c) = δ·∏_j ρ̃_{X₀}(σ_j′) = δ·∏_j (δ⁻¹ T̃(σ_j))′,

that is, since δ is central:

  **(N)  hol̃(C) = δ^{1−a} · P̃₁′ ⋯ P̃_a′,**

with P̃_j′ a conjugate of R̃(θ_j) at a cone point, and of the parabolic lift with fixed points at a
cusp. Three checks:

- a = 0: D₋ = ℍ², and hol̃(C) = δ, the elliptic circle of angle 2π.
- a = 1: hol̃(C) = P̃(p₁), angle θ₁.
- Two cone points pushed together (§5): angle θ₁ + θ₂ − 2π, the merged cone.

This is the normalisation that the T-3p1-theorem-m REPORT (N4:M1) expected and left unproved
(« The session expects hol~(C-) = delta^(1-a) P~(p1)...P~(pa) »,
`lean-gx/campaign/T-3p1-theorem-m/REPORT.json` [q]). The termwise product of N4 (M1) is off by
δ^{a−1}.

### 4. Proof of Lemma F [r]

- **(F1).** For each j and every y, P̃_j′y < δy: by (S) at a cone point, since 0 < θ_j < 2π, and
  by (S′) at a cusp. Each P̃_j′ is increasing, so by induction f := P̃₁′ ⋯ P̃_a′ satisfies
  f(x) < δ^a x. By (N), hol̃(C)x = δ^{1−a} f(x) < δx. **Positivity is used here, and only
  here.**
- **(F2) and (F3).** Write hol̃(C) = δ^k g₀ with g₀ having a fixed point x₀ (l.696–698).
  - If k ≥ 1, then hol̃(C)x₀ = δ^k x₀ ≥ δx₀, which contradicts (F1). So k ≤ 0.
  - If k ≤ −1, then g₀x < δx (S′) gives hol̃(C)x < δ^{k+1}x ≤ x for every x, which contradicts
    (eq>) on the non-empty image of dev_C. So k ≥ 0, which is BBS's l.740.
  - Hence **k = 0**, and C = ]x₀, x₁[/g₀ (l.752–759).
- **The funnel.** dev_C is injective onto ]x₀, x₁[ (l.714–715). The collar's developing map is a
  local homeomorphism that is injective on C̃. Injectivity spreads to a neighbourhood of a compact
  fundamental arc K and of K ∪ τK ∪ τ²K, with τ the deck generator. By equivariance it then holds
  on a τ-invariant neighbourhood. So a neighbourhood of C is W/⟨g₀⟩, with W a g₀-invariant
  neighbourhood of ]x₀, x₁[ in ℍ²: a neighbourhood of an end of the funnel ℍ²/⟨g₀⟩.
  G0 does not use this sentence; it uses the degree.
- **(F4).** hol̃(C) is conjugate to R̃(Θ). Then (eq>) gives Θ > 0 and (F1) gives Θ < 2π.

**What positivity buys, physically [r].** With every incoming particle of positive mass:

- a timelike total momentum has positive total mass, Θ₋ < 2π;
- a spacelike one has a degree-0 funnel end, which is exactly G0's hypothesis. A degree k ≥ 1 end
  needs at least one cone angle ≥ 2π, that is, negative mass.

### 5. Example (E): where N5's sketch breaks

**The minimality condition, corrected [r].** Let c be a loop in the class of C in H ∖ {p_j},
passing through a cone point p, with angle α on the side of C and β = θ − α on the side of the cone
points. Cutting the corner on one side moves p to the other side. To keep p enclosed, the cut must
be made on the side of C. So **minimality means α ≥ π, and then β < π** (by positivity).

The annulus between c and C therefore has a **reflex** corner at p unless α = π. N5's « a geodesic
polygon whose vertices are cone points where the *inner* angle is ≥ π », followed by « locally
convex inner boundary », is consistent only when α = π. The sketch goes through verbatim when no
cone point of angle ≥ π lies on the minimiser, for instance when every θ_j < π.

**Example (E) [r].** In ℍ², take q₁, q₂ at distance d. On one side of the segment [q₁q₂], take
the geodesic ray ray₁ from q₁ making angle θ₁/2 with [q₁q₂], and ray₂ from q₂ making angle θ₂/2,
with θ₁/2, θ₂/2 ∈ (π/2, π). Let R be the convex region bounded by ray₁ ∪ [q₁q₂] ∪ ray₂. Its
double D(R) along that broken line is a complete hyperbolic cone disc, with cone angles θ₁, θ₂ at
q₁, q₂ and one end, whose ideal circle is the double of R's ideal arc J.

- **The end holonomy.** The holonomy of the end is r_{ℓ₂} r_{ℓ₁}, with ℓ_i the line of ray_i
  (a rotation by θ is a product of two reflections at angle θ/2). The extensions of ℓ₁, ℓ₂ beyond
  the segment form base angles π − θ_i/2 < π/2. So for d large they are ultraparallel, and the
  holonomy is **hyperbolic**.
- **The degree.** The common perpendicular of ℓ₁, ℓ₂ has one endpoint beyond ℓ₁ and one beyond
  ℓ₂. Neither lies in J. Each reflection r_{ℓ_i} preserves the arc between them that contains J.
  So the developed ideal circle is that arc, and the end has **degree 0**, as (F2) says.
- **The minimiser.** Every loop in the class meets ray₁ and ray₂, so its length is at least
  2·dist_{D(R)}(ray₁, ray₂). Folding D(R) onto R is 1-Lipschitz, so this is
  2·dist_R(ray₁, ray₂). The distance between two geodesics is convex. At (q₁, q₂) both partial
  derivatives are −cos(θ_i/2) > 0. So the minimum is d, at (q₁, q₂). The minimiser is therefore
  the **doubled segment**, of length 2d: angle 0 on the side of the cone points, and α = θ_i > π on
  the side of C at both vertices.
- **What breaks.** The annulus D(R) ∖ [q₁q₂] is not locally convex. The closed geodesic of
  ℍ²/⟨g⟩ lies behind the cone points, not in D(R). The end is a funnel only as a neighbourhood of
  C.

With θ_i < π instead, the rays converge. The common perpendicular then meets them, and its double is
the funnel's closed geodesic, as the sketch says.

At the critical distance d₀, ℓ₁ and ℓ₂ are asymptotic. The end holonomy is then **parabolic**, and
C is a parabolic circle of degree 0, the flaring end of a parabolic cylinder (§7).

### 6. The angle step of `pro.hypdegree0` (l.1946–2016), checked [r]

There, H̄ is not a disc and the minimisation is in H, with cone points allowed on loops. The three
places where cone angles enter:

- **(i)** « It is obviously simple, and it contains no singular point, since every path containing
  a singularity can be shortened. » (l.1962–1963) [q] This holds by positivity: one side of a path
  through a point of angle < 2π is < π. The author's comment at l.1964 says as much: « here we
  could add that the argument works because cone angles are less than $2\pi$ » [q].
- **(ii)** « Singularities of cone angle $2\pi-2\theta < \pi$ cannot be approached by length
  minimizing closed loops, hence $\theta \leq \pi/2$. » (l.1991–1992) [q] This is a deduction, not
  a hypothesis. A(r₁) is an embedded regular collar of the geodesic c₀ (l.1975–1977), so near x₁
  it is a half-disc bounded by an equidistant arc. It cannot meet x₁ in two sectors, which would
  need a cone angle ≥ 2π. So it fills exactly one sector of angle π at x₁. Hence the cone angle is
  ≥ π, the side of A′(r₁) has angle π − 2θ ≥ 0, and the removed wedge lies on that side, as
  l.1993–1995 take « without loss of generality ».
- **(iii)** The shortening (l.1995–2001):
  - It needs θ > 0, so that Δ_i^ε, which is orthogonal to l_i, meets ĉ transversally. ĉ makes
    angle π/2 − θ with l_i.
  - It needs the convexity of the collar A(r₁) (a neighbourhood of a geodesic). That keeps the
    segments [p_i, y_i^ε] in the closure of A′(r₁).
  - It also works at θ = π/2 (cone angle π), where A′(r₁) is a cusp-shaped region between ĉ and the
    tangent ray l_i.

So `pro.hypdegree0` holds for every positive cone angle. **N5-1's « angle-< π restriction » is not
a genuine restriction of BBS's proof.** It is a genuine restriction of N5's sketch, for the other
reason given in §5: a minimiser in H ∖ {cone points} may sit on cone points of angle ≥ π. The line
range « l.1979–1981 » in N5 is the definition of R. The angle sentence is l.1991–1992.

### 7. Consequences for Theorem G, and what would settle this entry

**Theorem G (N5), row by row [r]:**

- **Hyperbolic row.** G0's hypothesis « C is hyperbolic of degree 0 from the hyperbolic side » now
  follows from P_in hyperbolic and D₋ a disc, by (F2). G0 itself is BBS's proof of `pro.hyphyp`
  from l.2083 on, which N5 leaves unchanged.
- **Elliptic row.** Θ₋ ∈ (0, 2π), by (F4).
- **Parabolic row: a correction.** N5's « a cusp: no photon circle, and D₋ closes up at a cuspidal
  singularity » is not what happens when C₋ is a photon circle with parabolic holonomy. Then C₋ is
  a positive parabolic circle of degree 0 (F3): the flaring end of a parabolic cylinder, realised
  by example (E) at d = d₀. The cusp of that cylinder is behind the cone points, not in D₋. The
  outcome in T for this row needs G0 re-run with a parabolic degree-0 C, where the regularised T′
  is W/⟨g₀⟩ with g₀ parabolic. That is not done here.
- **Orientation.** Lemma F uses D₋'s orientation only. N5's « holonomy is P_in⁻¹ » (the
  hyperbolic row) is OQ-36's orientation question and is untouched.

**What would settle it:**

1. **(N) against a source.** Relative Euler numbers of hyperbolic cone structures. *[to verify]* A
   reference is not archived.
2. **3.3's collar when C carries light-like singularities.** l.1924–1925 says only the de Sitter
   side's holonomy changes, by one parabolic factor per singularity. Whether the Klein collar of
   the hyperbolic side survives at such a point is *[to verify]*.
3. **A Lean statement.** It needs G̃ acting on ℝP̃¹ and the degree of an ℝP¹-circle
   (T-bbs-rp1-circles), tangent lifts, and π₁ of the punctured disc (N4-5). (F1) is then a lemma
   about G̃, and (N) is the geometric input.

---

## N10 (2026-11-22) — the 2+1 references checked against their archived texts (T-bbs-archive)

*The planner's entry for roadmap target T-bbs-archive. Archived under `references/`: `djh1984`,
`djh1992`, `thooft1992` (page images only, no quotes yet) and `thooft1993`, beside `cfgo1994` and
`matschull1999`. « » marks a verbatim quote, checked with `pdftotext -q`, at its PDF page.
**[r]** is the planner's reading. No earlier entry is edited.*

**1. N4's attribution to CFG and DJH (1992) needs one correction.** N4 says they « show that such a
total cannot arise from timelike constituents in an open universe ».
- DJH 1992 say the opposite of the literal words (`references/djh1992`, PDF p.2): « while each of
  Gott's two cosmons is separately subluminal, together they give rise to a tachyonic center of
  mass, which cannot arise in a system with physical, timelike center-of-mass momentum. »
- What DJH 1992 show (PDF p.2): « Such a "boost-identified" spacetime will never arise by boosting
  a "rotation-identified" space-time. Consequently, Gott's CTC's cannot be created or destroyed,
  but come towards the interaction region from spacelike infinity. »
- The statement about subsystems is CFGO's (`references/cfgo1994`, PDF p.4): « We show that if S
  has the topology of IR2 and the total momentum passing through S is timelike, then there is
  insufficient energy for a spacelike subsystem to arise. »
- **[r]** So N4 should read: *in an open universe whose total momentum is timelike, a spacelike
  subsystem (a Gott pair) cannot arise (CFGO 1994, sharpening CFG 1992); and a boostlike total is
  never obtained from a rotationlike one, so Gott's CTCs are a boundary condition at spacelike
  infinity (DJH 1992).* Conjecture G and Theorem G are unaffected. They are local statements
  about an HS-sphere and do not use the attribution.

**2. N5's « deficit of a system at rest is 8πG × (its energy) » holds in DJH's normalisation.**
- `references/djh1984`, PDF p.10, Fig. 1's caption, as the OCR renders it: `The angle 2b is
  proportional to the mass: /3 = 4xGM = n( 1 - a).`
- **[r]** That reads β = 4πGM, with the excised wedge 2β, so the deficit is 8πGM.
- The same paper (PDF p.11): « The mass of a single point source must be less than 1/4G »; and
  « The sum of the three masses is 1/2G and space becomes compact ». These are a deficit below 2π
  and a total of 4π = 2π·χ(S²).
- N5's *[to verify]* on this point is discharged.

**3. N5's « 't Hooft's resolution of Gott's time machine: the universe crunches before a CTC
forms » is 't Hooft's own summary, for closed universes.**
- `references/thooft1993`, PDF p.2: « a Gott pair of particles leads to a ‘big crunch’ [3]:
  spacetime shrinks to a point ‘before’ any closed timelike curve has a chance of opening up. Any
  open universe with a Gott pair in it must have physically unacceptable boundary conditions (a
  closed timelike loop at the boundary). We here consider only closed spaces. »
- Its reference [3] is the 1992 paper, CQG 9 1335.
- **[r]** The crunch is global, while Theorem G's BTZ-like singularity is local. N5's comparison is
  an analogy, as N5 already presents it.

**Still open.**
- Gott 1991 (PRL 66, 1126) and CFG 1992 (PRL 68, 263) have no free copy; they need journal copies.
- N5-4's « 2+1 phase-space reference » is not named anywhere in these notes. N5 has only
  « *[standard, to verify against a reference]* ».
- `references/thooft1992` cannot be quoted until it has a text layer.

What would settle each: the two journal PDFs; a named phase-space source, or the author's
decision that a derivation in the notes replaces it; an OCR pass, or a text copy of CQG 9 1335.

## N11 (2026-11-25) — N5's 2+1 phase-space claim, derived (T-bbs-archive, DEC-205)

*The planner's entry for roadmap target T-bbs-archive. DEC-205 (registers/DECISIONS.md) rules:
« N5-4's unnamed « 2+1 phase-space reference » is replaced by a derivation marked [r]. » This is
that derivation. The claim it replaces is N5's « Relativistic 3-body phase space in **2 spatial
dimensions**, written in the sub-pair mass, is **uniform in M₄₅**. The reason: 2-body phase space
in 2 spatial dimensions is ∝ dθ/√s, with no power of |p|, so dΦ₃ ∝ d(M₄₅²)/M₄₅ ∝ dM₄₅. *[standard,
to verify against a reference]* » (N5, « The 2 → 3 outcome law »). Everything below is **[r]**.
No earlier entry is edited.*

**Conventions [r].** Special relativity in 2+1 dimensions, c = 1, no gravity (the G → 0 side of
N5's comparison). The n-body phase-space element of total momentum P is the Lorentz-invariant
measure with constant matrix element:

  dΦₙ(P; p₁…pₙ) = δ³(P − Σ pᵢ) Πᵢ d²pᵢ / (2Eᵢ),   Eᵢ = √(|pᵢ|² + mᵢ²).

Factors of 2π are dropped throughout; they do not affect a shape in M₄₅. Write s = P².

**1. Two bodies: dΦ₂ = dθ / (4√s), with no power of |p| [r].**
- In the CM frame P = (√s, 0). The spatial delta fixes p₂ = −p₁ =: −p. What remains is
  d²p δ(√s − E₁ − E₂) / (4E₁E₂).
- In polar coordinates d²p = p dp dθ, with p = |p|. The energy sum E₁ + E₂ is increasing in p,
  with d(E₁ + E₂)/dp = p/E₁ + p/E₂ = p (E₁ + E₂) / (E₁E₂).
- So the radial delta contributes E₁E₂ / (p (E₁ + E₂)) = E₁E₂ / (p √s), and the factors p and
  E₁E₂ cancel: **dΦ₂ = dθ / (4√s)**, for √s > m₁ + m₂ (zero below).
- Integrated: Φ₂ = π / (2√s). This depends on s alone, so it holds in every frame.
- For contrast, in 3+1 the same steps give p² dp dΩ and leave dΦ₂ ∝ |p| dΩ / √s. The missing power
  of |p| is the dimension count, exactly as N5 says.

**2. Three bodies through the sub-pair {4, 5} [r].**
- Insert the identity 1 = ∫ dM² ∫ d³q δ(q² − M²) θ(q⁰) δ³(q − p₄ − p₅), and use
  ∫ dq⁰ δ(q² − M²) θ(q⁰) = 1 / (2E_q). This gives the standard factorization
  dΦ₃(P; p₃, p₄, p₅) = dΦ₂(P; p₃, q) · dM₄₅² · dΦ₂(q; p₄, p₅), with q² = M₄₅².
- By step 1: dΦ₃ = [dθ / (4√s)] · 2M₄₅ dM₄₅ · [dθ′ / (4M₄₅)] = **dθ dθ′ dM₄₅ / (8√s)**.
- The two 2-body factors are non-zero exactly when M₄₅ > m₄ + m₅ and √s > m₃ + M₄₅. So the law of
  M₄₅ is **uniform on [m₄ + m₅, √s − m₃]**. N5's claim holds, and so does its expected kinematic
  interval « [m₄ + m₅, E_cm − m₃] in the CM frame » (N5).
- Integrated: Φ₃ = π² (√s − m₃ − m₄ − m₅) / (2√s).

**3. A numerical check, independent of the factorization [r].**
- Sample p₃, p₄ uniformly in [−L, L]⁴ and set p₅ = −p₃ − p₄. Approximate the energy delta by a
  window of width ε. Weight each kept sample by 1/(8E₃E₄E₅), and histogram M₄₅.
- Parameters: m = (0.3, 0.5, 0.7), √s = 3, L = 2.6, ε = 0.01, 6·10⁷ samples. This was a pure
  Python script, run on node1 on 2026-11-25. It is not archived, and its sha256 was
  `524c81b5…f045f7e9e`. The method above is enough to rerun it.
- Total: Monte Carlo 2.4727 against the formula 2.4674 (with the 2π's of step 2's θ-integrals
  kept, (2π)² (√s − Σm) / (8√s)).
- The density of M₄₅ in five equal bins on [1.2, 2.7] came out 1.658, 1.625, 1.659, 1.623, 1.677,
  against the constant 1.645 of the formula. The bins agree to within 2%, which is the size of the
  sampling noise, and the density shows no trend.

**What this settles, and what it does not.**
- It settles N5's *[standard, to verify against a reference]* in the sense DEC-205 allows: by a
  derivation, not a citation. The uniformity is for the bare phase-space measure (a constant
  matrix element), which is the measure N5's Liouville law is compared with.
- It does not touch the gravitational side of N5: the factor Φ₄₅ dΦ₄₅, the Goldman normalisation
  (N5-2) and the exact kinematic interval of Φ₄₅ (N5-3) stay open.
- What would settle the entry beyond the derivation: the author's reading of steps 1–2, or any
  textbook statement of 2-body phase space in 2+1 dimensions that is archived with a verbatim
  quote.

---

## N12 (2026-11-29) — germ rigidity at the vertex when the holonomy is not trivial: the boundedness statement, proved through the radial half-planes

*The planner's entry for roadmap target T-bbs-vertex-germ-rigidity-lightlike. **[l]** is a verbatim
quote of a strict lean-gx docstring or of a tagged scaffold `sorry` at the hub's `HEAD`
(427e8bec), with its file. **[r]** is the planner's reasoning, checked against the declarations it
names but not compiled. No earlier entry is edited.*

### Outcome

- The question of the target, « decide whether h p₀ = p₀ », has the answer **h p₀ = p₀ [r]**,
  for every κ and for **every** target link with ρ′ ≠ 1, light-like or not. The case ρ′ = 1 is
  already proved (`axis_of_reading_trivial`). So `vertex_germ_rigidity` would hold with no
  hypothesis on `p′`.
- The boundedness statement the target was reduced to (§1) is a consequence of a stronger fact
  (§3, Step 2). Along each radial half-plane `{s} × ]0, π[ × ]0, δ[` of the covering, the
  coordinate `s′` of `Ψ` is **constant**. The proof uses two things. The fixed space of ρ is
  carried onto that of ρ′^m (§3, Step 1). The developing map `d′` of the link has discrete fibres.
- Lead (b) of the target (compose `h` with a translation `R_μ` along the line) is **not needed**.
  It stays true algebraically, but a conjugacy alone does not give the link descent.

### 1. The statement the target reduces to

What is proved, and what is not:

- **[l]** `GX/BBS/VertexGermRigidity.lean`, SCOPE (b): « **(b) Light-like lines with non-trivial
  (parabolic) holonomy** are excluded by the hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1`: there `linkInv` and
  the fixed line only give `h p₀` on the developed null line (T-bbs-vertex-germ-rigidity-lightlike).
  The reading `vertex_reading` and `m = ±1` hold there. »
- **[l]** `lean-gx/scaffold/GXScaffold/BBS/SingularLinesTypeOpen.lean`, the tag of
  `linkType_eq_or_antipode`: « h p0 = p0 for the developed holonomy-free reading h in G_kappa, not
  controlled when the image of a radial segment winds in the universal cover of L' with unbounded
  lifts ».

**(B) Boundedness [r].** Let ψ be an isomorphism of vertex germs of `e(𝔢(L))` and `e(𝔢(L′))`, vertex
to vertex. Let `(δ, h, m, Ψ)` be its reading by `vertex_reading_unit`. Then for every `s` and every
`r ∈ ]0, δ[`, the coordinate `(Ψ (s, t, r)).1` stays bounded as `t → 0⁺`.

**(B) ⇒ h p₀ = p₀ [r].** This is the target's evidence, (iii).
- Take `t_n → 0` with `(Ψ (s, t_n, r)).1` convergent.
- Then `D′ ∘ Ψ = h ∘ D` passes to the limit, by continuity of `kDev` on the closed region. It gives
  `h Ξ_κ(r p) = Ξ_κ(u p′)`, where `ψ(singLine L r) = singLine L′ u`.
- As `r → 0`, `u → 0`, since ψ is continuous at the vertex and sends it to the vertex. So
  `h p₀ = p₀`.

### 2. Why the two existing routes stop there [r]

- **The invariants `linkInv p′ = (x₀, ⟨p′, ·⟩, Q)`** are Γ_{p′}-invariant (`linkInv_kLin`). They
  are constant on the null line `{Ξ_κ(λ p′)}`: there they equal `(1, 0, 0)`. So
  `linkInv_eq_of_tendsto` only places `h p₀` on that line.
- **The orbits of a parabolic `A′` are not separated near the line.** Write `w = a p′ + b u` in the
  null plane `p′^⊥`. Then `A′^k w = (a + k c b) p′ + b u`. If `k b → c₀` as `b → 0`, the points
  tend to `(a + c c₀) p′`. Every point of the line is therefore a limit of developed values of
  points near any one point of the line. That is the « winding with unbounded lifts » of the tag.

  This argument concerns arbitrary approaches. Along a radial half-plane the developed image is
  confined to a plane, and that confinement is what §3 uses.

### 3. The proof of (B), in a stronger form [r]

Notation, as in `VertexGermRigidity`:
- `D = kDev κ`, with `D(s, t, r) = Ξ_κ(r (cos t p + sin t w(s)))`, where `w = Δ.vlift` and
  `Ξ_κ = kStraight κ`, `kStraight κ u = (kStrX(κ Q u), kStrM(κ Q u) • u)`;
- `e₀ = kBase 2 = p₀`;
- `ρ = kLin Δ.hol = diag(1, A)` and `ρ′ = diag(1, A′)`;
- `h ρ = ρ′^m h` and `m = ±1`, from `vertex_reading_unit`.

**Step 1. h carries the developed line onto the developed line.**
- Claim: `h (span(e₀, (0, p))) = span(e₀, (0, p′))` whenever `ρ′ ≠ 1`.
- Both `e₀` and `(0, p)` are fixed by ρ, since `A p = p` for `A ∈ Γ_p`. So their images are fixed
  by `ρ′^m`.
- `ρ′^m = diag(1, A′^{±1})` with `A′ ≠ 1`. Its fixed space in `KAmb 2` is `ℝ e₀ ⊕ Fix(A′^{±1})`.
- A Lorentz element `A′ ∈ Γ_{p′}` other than 1 has fixed space exactly `ℝ p′`, for every kind of
  `p′`:
  - for `Q(p′) ≠ 0` this is `exists_eq_smul_of_apply_eq_self`;
  - for null `p′`, a fixed `w` has a fixed direction, hence a tangent one, so `B(p′, w) = 0`. In
    the null plane `p′^⊥ = span(p′, u)`, `A′(a p′ + b u) = (a + c b) p′ + b u` with `c ≠ 0`, so
    `b = 0`. This is the vector form of the argument of `GX.eq_or_eq_neg_of_smul_eq_of_null`
    (LinkDeterminesTimelike).
- Then `h` is injective and carries a 2-dimensional space into a 2-dimensional one, so the
  inclusion is an equality.
- As a by-product, `ρ ≠ 1` (`hhol_iff` inside `vertex_germ_rigidity`, whose proof is
  hypothesis-free). Also `p` is null iff `p′` is.

**Step 2. Along a radial half-plane, `s′` is constant.**
- Fix `s`. For every `(t, r)`, `D(s, t, r) ∈ V_s := span(e₀, (0, p), (0, w(s)))`, a 3-space.
- By Step 1, `h V_s = span(e₀, (0, p′), (0, w′_s))`, where `w′_s` is the `𝕄`-part of
  `h (0, w(s))`. We have `w′_s ∉ ℝ p′`, since `h` is injective.
- Write `Ψ(s, t, r) = (s′, t′, r′)` with `t′ ∈ ]0, π[` and `r′ > 0`. Then
  `D′(s′, t′, r′) = h D(s, t, r) ∈ h V_s`.
- Its `𝕄`-part is `kStrM(·) r′ (cos t′ p′ + sin t′ w′(s′))`, and `kStraightInv` recovers the
  vector. So `w′(s′) ∈ span(p′, w′_s)`, because `sin t′ > 0`.
- Hence `Δ′.d (s′) = dirOf p′ (w′(s′)) ∈ {σ, −σ}`, where `σ = dirOf p′ w′_s` and `Δ′.dirOf_vlift`
  is used.
- `Δ′.d` is a local homeomorphism (`isLocalHomeomorph_d`, LinkDeterminesDescent), so
  `Δ′.d⁻¹{σ, −σ}` is discrete.
- `(t, r) ↦ (Ψ(s, t, r)).1` is continuous on the connected `]0, π[ × ]0, δ[`
  (`ContinuousOn Ψ (vRegion δ)`). It is therefore constant, say equal to `s′₀(s)`. In particular it
  is bounded, which is (B).
- Here ψ maps the whole radial half-plane over `E s`, the image of `{s} × ]0, π[ × ]0, δ[`, into
  the radial half-plane over `E′ s′₀(s)`. In `radial_const_of_reading` only the radial segments are
  mapped (fixed `t`), and that needs `h = diag(1, B)` first. Here the order is reversed.

**Step 3. The limit.**
- Let `t → 0⁺`. `ψ (Δ.kPt (s, t, r)) → ψ (singLine L r) = singLine L′ u`, by `continuous_kPt`,
  continuity of ψ, and `IsIso` preserving `sing`.
- We have `u ≠ 0`, since ψ is injective and `r > 0`. So `t′ → 0` or `t′ → π` (`BiSusp.continuous_ht`
  off the vertex), and `r′ → |u|` (`r_kPt`).
- `kDev′` is continuous, so `D′(s′₀, t′, r′) → Ξ_κ(u p′)`. Hence `h Ξ_κ(r p) = Ξ_κ(u p′)` for every
  `r ∈ ]0, δ[`.
- Let `r → 0`. Then `h p₀ = p₀`.
- From there the proof of `vertex_germ_rigidity` runs unchanged: `h = diag(1, B)`,
  `B ρ B⁻¹ = ρ′^m`, `B p = ±p′`, and `radial_const_of_reading`.

**Remark (κ).** Nothing above uses the sign of κ. The only metric input is `kStraightInv` on
`E_κ(p₀)`, where `kStrM > 0`. This is the same input as `radial_const_of_reading`.

### 4. What it unblocks, and the readings recommended under the delegation

Recommended reading **[r]** (DEC-213, generalisation). The germ rigidity of record is
hypothesis-free: `vertex_germ_rigidity` for every pair of links. The semisimple form, with
hypothesis `Q(p′) ≠ 0 ∨ ρ′ = 1`, becomes a corollary. The grounds:
- the proof of §3 covers every `ρ′ ≠ 1` uniformly;
- the case `ρ′ = 1` is already proved;
- the hypothesis was the trace of a proof method (step (4) of T-bbs-vertex-germ-rigidity, the
  projection onto `Fix ρ′`), not of the mathematics.

Consequences:
- **T-bbs-futpast-converse** (the light-like remainder). `FutPastConverse` uses its hypothesis
  `hp : Q(p) ≠ 0 ∨ ρ = 1` only to call `vertex_germ_rigidity`, through `vertex_reading_lineVal`,
  `vertex_devTransfer`, `devTransfer_of_isIso`, `IsIso.isCurve_model`, `image_futIn_model` and
  `germ_independence`. With the hypothesis-free rigidity, each statement holds without `hp`. This
  is a restatement in a new file, not new mathematics.
- **T-bbs-singular-lines-type-unique.** Once `h = diag(1, B)` with `B p = ±p′`, the descent of
  T-bbs-singular-lines-type-semisimple applies verbatim: `descent_of_reading`,
  `isIsoMoved_of_reading`, the flip through `IsSingLinePointVia.antipode`, then
  `IsIsoMoved.linkType_eq`. So **the converse of l.850–853 at light-like apices
  (T-bbs-link-determines-converse) is no longer on its path**.

  The 3-dimensional germ carries the radial direction, which the 2-dimensional apex germ of
  `LinkDeterminesOpen` does not have. That is why the HS-level question stays open while the
  spacetime-level one closes.
- **LinkDeterminesOpen** (`false_of_germIso_opposite`) is **not** settled by this. An HS germ at
  an apex has no radial coordinate, and §3, Step 2 has no analogue there. The question
  « `G p = −p′` excluded? » stays as the tag states it.

  A corollary is worth recording **[r]**. Suppose two light-like apices in opposite pieces have
  HS-isomorphic germs, and that germ isomorphism extends to an isomorphism of the vertex germs of
  the suspensions. Then the extension gives `B p = −p′` and `IsIsoMoved C C′⁻`. Whether every
  HS germ isomorphism suspends is the HS question again.

### 5. Routes and files

The closer target this entry supports is **T-bbs-vertex-germ-rigidity-all** (roadmap, added
2026-11-29). It writes the new strict file `lean-gx/GX/BBS/VertexGermRigidityAll.lean`, importing
`GX.BBS.VertexGermRigidity` and `GX.BBS.LinkDeterminesDescent`:
- `GX.GammaP.eq_smul_of_apply_eq_self` (every `p`, `A ≠ 1`): Step 1's fixed-vector lemma;
- `GX.GammaLinkCircle.DevData.kLin_fixed_span` (`h` carries `span(e₀, (0, p))` onto
  `span(e₀, (0, p′))` when `ρ′ ≠ 1`): Step 1;
- `…radial_plane_const_of_reading`: Step 2, on the model of `radial_const_of_reading`;
- `…vertex_fix_of_hol_ne_one`: Step 3, `h p₀ = p₀`;
- `…vertex_germ_rigidity_of_hol_ne_one`: the conclusion of `vertex_germ_rigidity`, hypothesis
  `Δ'.hol ≠ 1`;
- `…vertex_germ_rigidity_all`: no hypothesis, by cases on `Δ'.hol = 1`;
- `SingularChartStructure.IsSingLinePointVia.exists_conj_hol_all`;
- an instance: a light-like `L` with parabolic holonomy (a cuspidal circle, `HasType` of
  HSClassification), and the flip `e(𝔢(L)) → e(𝔢(L⁻))` of `exists_germ_independence_flip`, whose
  reading has `B = 1` and `B p = −(−p)`. All the hypotheses then hold with `Q(p) = 0` and `ρ ≠ 1`.

### 6. What would settle this entry

- **`vertex_germ_rigidity_all` compiled sorry-free** in `VertexGermRigidityAll.lean`, with its
  instance. This settles §3.
- The weak point to check first is Step 2's use of `kStraightInv` on `D′(Ψ x)`. That value lies in
  `E_κ(p₀)` only for `r′` small. If the `vRegion δ` of `vertex_reading_unit` does not ensure this,
  shrink δ, as `radial_const_of_reading` already does implicitly.
- A counterexample would be a vertex germ isomorphism with `ρ′ ≠ 1` whose reading `h` moves `p₀`
  along the null line. Step 1 and Step 2 together exclude one. If the closer finds a gap, it should
  be in one of those two steps, and the entry should then be amended by a new entry, not edited.

---

## N13 (2026-11-29) — after `vertex_germ_rigidity_all`: two corrections to N12 § 4, the HS apex question closed by the same radial argument, and the vertex of `bbslem:CTC`

*The planner's entry, for roadmap targets T-bbs-futpast-converse, T-bbs-link-determines-converse
and T-bbs-ctc-vertex-curves. **[l]** is a verbatim quote of a strict lean-gx docstring, a proof
comment or a tagged scaffold `sorry` at the hub's `HEAD` (12e8c9f9), with its file. **[p]** is a
verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names but not compiled. N12 is not edited; this entry
amends its § 4 in two places.*

### Outcome

- **Correction 1 (N12 § 4, first bullet).** N12 says `FutPastConverse` uses its hypothesis
  `Q(p) ≠ 0 ∨ ρ = 1` « only to call `vertex_germ_rigidity` ». That is not so. The proof of
  `vertex_reading_lineVal` also uses it directly, in the step that computes the line values. The
  hypothesis-free restatement therefore needs one new argument. It is short (§ 1): `s′` is
  constant along the segment `t ↦ (0, t, r)`, by `radial_plane_const_of_reading`.
- **Correction 2 (N12 § 4, third bullet).** N12 says the HS-level question of
  `LinkDeterminesOpen` is « **not** settled » because « an HS germ at an apex has no radial
  coordinate ». It has one: the height `t` from the apex, which `apex_reading_null_inj` already
  uses through `coneHt`. N12 § 3, Step 2 transposes to it word for word. It gives **G p = p′ for
  every germ isomorphism of light-like apices with non-trivial holonomy, in either piece [r]**
  (§ 2). So the last tagged `sorry` of `LinkDeterminesOpen` is provable: no germ isomorphism
  exists between light-like apices in opposite pieces.
- **The vertex of `bbslem:CTC` (§ 3).** Under FutPast's reading (interactions crossed
  continuously, with no clause), a closed causal curve through the vertex of `e(Σ)` exists iff a
  future causal curve of `e(Σ)` reaches the vertex through the suspension of the de Sitter region.
  The same curves are what would make l.1040–1042 false at an interaction. The question is
  reduced to one growth condition, which is not settled here. A reading that settles it, the
  *vertex clause*, is recommended (§ 3.4).

### 1. `FutPastConverse` without its hypothesis

**[l]** `lean-gx/GX/BBS/FutPastConverse.lean`, module docstring, § 2 of « Main declarations »:
« from `p′`-pairing, or the vector
  itself when `ρ′ = 1`, of the identity `D′ ∘ Ψ = diag(1, B) D` along `t ↦ (0, t, r)`, `t → 0, π`:
  `⟨w′, p′⟩`, resp. `w′`, is periodic hence bounded) »

**[l]** The same file, proof of `vertex_reading_lineVal`, the two branches of the step `key`:
« -- pair with `p′`: `⟨w′, p′⟩` is periodic, hence bounded » and « -- trivial holonomy: `w′` is
periodic, hence bounded ».

The step `key` is `pageA (ψ z) • p′ = (r cos t₀) • B p` at a line point `z = [σ, t₀, r]`, with
`t₀ ∈ {0, π}`. It is the limit as `u → t₀` of the identity
`a(u) p′ + b(u) W(u) = B (r · arcVec p (w(0)) u)`. Here `b(u) → 0`, because the image is on the
line, and `W(u) = Δ′.vlift (Ψ (0, u, r)).1`. The term `b(u) W(u)` must tend to `0`. The proof
bounds `W(u)` in one of two ways:
- if `Q(p′) ≠ 0`, the pairing `⟨W(u), p′⟩` is periodic, hence bounded;
- if `ρ′ = 1`, `W` itself is periodic, hence bounded.

For a light-like `p′` with `ρ′` parabolic, neither works. `W(s′) = Δ′.vlift s′` grows linearly
in `s′` along `p′`, and the pairing with `p′` is then zero (N12 § 2, second bullet).

**The fix [r].** Take `(B, Ψ)` from `vertex_germ_rigidity_all`. Then `h := kLin B` sends `e₀` to
`e₀` (the `𝕄`-part of `kLin B e₀` is `0 = 0 • p′`), and `(0, p)` to `(0, B p) = (0, ±p′)`. These
are the hypotheses `h0` and `hp` of `radial_plane_const_of_reading`. Its conclusion, for
`x = (0, u, r)` and `y = (0, π/2, r)`, both in `vRegion δ` for `u ∈ ]0, π[` and `r < δ`, is
`(Ψ (0, u, r)).1 = (Ψ (0, π/2, r)).1`. So `W(u)` is constant on `]0, π[`, the term `b(u) W(u)`
tends to `0`, and `key` follows as in the trivial-holonomy branch, now **with no case split**.
Everything else in `FutPastConverse` uses the hypothesis only to pass it on:
- `vertex_lineVal`, `vertex_devTransfer`, `devTransfer_of_isIso`, `IsIso.isCurve_model`,
  `image_futIn_model`, `futIn_subset_of_vertex` and `futIn_ball_eq` call `vertex_reading_lineVal`
  or the lemma before them in this list;
- `germ_independence` also builds `hp′` from `hp`, which is no longer needed.

The coercion of `kLin B` to `kGroup κ 2` is the one weak point to check first. `kStraight_lorentz`
and `exists_kLin_of_mem_kStab` are used in that direction already.

### 2. The HS apex question: G p = p′ for light-like apices with non-trivial holonomy [r]

**[l]** `lean-gx/scaffold/GXScaffold/BBS/LinkDeterminesOpen.lean:92`, the tag: « the conjugacy G
rho G^-1 = rho'^m gives G p = p' or G p = -p', and G p = -p' is not excluded; every other pair
is proved (isIsoMoved_of_germIso_of_not_opposite) ».

**[l]** The same file, SCOPE (a): « The conjugacy
  `G ρ G⁻¹ = ρ′ᵐ` gives `G p = ±p′`, and `G p = −p′` (which lies in the piece of `p`) is not
  excluded: the lifted radial segments of `𝔢(L′)` may leave every compact set of `L̃′`. »

The proof of `apex_reading_null_inj` (`GX/BBS/LinkDeterminesTimelike.lean`) runs in nine
numbered steps. Steps 1–6 use no hypothesis on the pieces:
1. the punctured cone `L̃ × ]0, δ[`, parametrised by `ℝ × ℝ` through `τ = coneHt δ`;
2. its lift `(S′, T′)` (`exists_lift_sheet`);
3. the local readings;
4. their uniqueness;
5. one reading `G` on the whole sheet: `hglob : ∀ x, dev′ x = G • dev x`;
6. `hdir`.

Step 7 gives three facts:
- the two limits along the segment over `s = 0`: `hdev′_lim` (`dev′ (0, r) → G • p`) and
  `hT′_lim` (`T′ (0, r) → 0`, from `φ(north) = north′`);
- the conjugacy `G ρ G⁻¹ = ρ′^{m₀}`;
- `G • p = p′ ∨ G • p = −p′` (`eq_or_eq_neg_of_smul_eq_of_null`).

Only then does it use `hreg` (same piece) to discard `−p′`. Step 9, `hdconst`, needs only
`hGq : tpMk p′ (G p) = 0`, that is `G p ∈ ℝ p′`. This holds in **both** cases. Then
`radial_const` gives `S′ (s, r) = S′ (s, 0)`: the lifted radial segments stay in one fibre. This
answers the tag's worry, « may leave every compact set ».

In the case `G • p = −p′`, along `r ↦ (0, r)`:
- `dev′ (0, r) = arcPt p′ (Δ′.vlift (S′ (0, 0))) (T′ (0, r))`, with a fixed vector, since `S′` is
  constant;
- `T′ (0, r) → 0`;
- so, by `continuousAt_arcPt p′ (Δ′.tpMk_vlift_ne _) 0` and `arcPt_zero`, `dev′ (0, r) → p′`;
- by `hdev′_lim` the same limit is `G • p = −p′`.

Hence `p′ = −p′` in `HS 2`, which is absurd. So **`G • p = p′` always**, for every pair of
light-like apices with `ρ ≠ 1` and HS-isomorphic germs. In opposite pieces this contradicts
`HS.region_smul` (`G` keeps the piece of `p`, and `p′` is in the piece of `−p`). That is
`false_of_germIso_opposite`. Its hypothesis `hc`, « neither developing map onto `ℝP̃¹` », gives
`ρ ≠ 1` through `exists_lift_onto_of_hol_eq_one`. It is used for nothing else.

This is N12 § 3, Step 2 in dimension 2. The radial half-plane there, `{s} × ]0, π[ × ]0, δ[`, is
the radial segment `{s} × ]0, δ[` here. The fixed-vector input (`G p ∈ ℝ p′`) is the same, and so
is the discreteness of the fibres of `Δ′.d` (`isLocalHomeomorph_d`). N12's « no radial
coordinate » confused the apex of `𝔢(L)`, whose radial coordinate is `t`, with the vertex of
`e(𝔢(L))`, whose radial coordinate is `r`.

Consequences:
- The converse of l.850–853 holds for **every** pair of apices. In opposite light-like pieces it
  holds vacuously, because there is no germ isomorphism. `germIso_north_iff` and
  `SingularHSStructure.germIso_iff_isIsoMoved` become sorry-free.
- The light-like piece (`∂ℍ²₊` or `∂ℍ²₋`) of an apex with non-trivial holonomy is a germ
  invariant. Future cuspidal and past cuspidal apices are never HS-isomorphic.
- N12 § 4's corollary, « Whether every HS germ isomorphism suspends is the HS question again »,
  is no longer needed.

### 3. The vertex of `bbslem:CTC`

**[p]** l.1032–1033: « Hence, we can extend the notion of causal curves, allowing them to cross an
interaction or a space-like singular line, or to go for a while along a time-like or a light-like
singular line. »

**[l]** `lean-gx/GX/BBS/FutPast.lean`, docstring of `SingularChartStructure.IsCurve`: « through an
interaction it only passes continuously ».

**[l]** `lean-gx/GX/BBS/CTCOnlyIf.lean`, SCOPE (a): « and at the vertex FutPast's curves only pass
continuously, so the
  trapping has no clause to run on. »

**[p]** l.1086–1087: « It follows that CCC in $e(\Sigma)$ avoid the future of $\bar{p}$. Similarly, they avoid the past
of $\bar{p}$: every CCC are entirely contained in the suspension $e(\dS^2_{\bar{p}})$ of the de
Sitter region of $\Sigma$. »

Notation:
- `O` is the vertex of `e(Σ)`, and `D` the de Sitter region of `Σ`;
- `ε = √Q` is the Lorentzian distance from `O` on `e(D)`, and `r` the suspension coordinate;
- they are related by `r = ε / √(liftQ σ)` (`CTCVertex`'s `fEps`); a neighbourhood basis of `O` is
  `{r < δ}`.

**3.1 Where a closed causal curve through `O` can go [r].** Let `γ` be a future causal curve of
`e(Σ)` (FutPast's `IsCurve (KLe κ)`) with `γ(s₀) = O`. Four cases:
- **Leaving into `e(cl ℍ⁺)`.** `γ` is trapped there (`eventually_kle_future`). The time function
  of the cone is the proper time from `O` (`Q(u)` in CTCOnlyIf, `x₀` at `κ < 0`). It is strictly
  monotone off the null ray and tends to its value at `O` only at `O`, so `γ` never returns to `O`.
- **Arriving from `e(cl ℍ⁻)`.** This is the time-reversed case (`eventually_kle_past`).
- **Leaving into `e(ℍ⁻)`.** This cannot happen even locally. Along `γ` on `]s₀, s₀ + η[` the
  proper time to `O` decreases strictly and tends to `0` at `s₀`, so it would be negative.
- **Arriving into `e(ℍ⁺)`.** Excluded for the same reason.

So a closed causal curve through `O`, with `O` crossed once, leaves `O` into `e(D)` and comes back
to `O` from `e(D)`. In between, it stays in `e(D)` together with the rays over the singular points
of `D`.

**3.2 The growth condition [r].** On `e(D)` the metric is `dε² + ε² g_D` at `κ = 0`, and
`dρ² + sinh²ρ g_D` at `κ = −1` (`ε = sinh ρ`). This is the « explicit form » the paper projects
with at l.1096–1100. For a causal curve over `σ` it gives `|d log ε| ≤ dτ_σ`, where `τ_σ` is the
de Sitter proper time of `σ`; at `κ = −1` the bound holds up to a factor tending to 1 at `O`. This
is the inequality behind CTCVertex's `kle_kStraight_of_minkQ_eq`, read backwards. Choosing
`log ε = c − τ` makes `γ` null.

Hence **a future causal curve of `e(D)` reaches `O` iff its projection `σ` satisfies
`τ_σ(s) + ½ log liftQ(σ(s)) → +∞` at that end**. This is `log r → −∞` with the fastest admissible
decrease of `ε`. A closed causal curve through `O` therefore exists iff some causal curve
`σ : ]0, 1[ → D` satisfies this growth condition **at both ends**. Then `γ` is
`s ↦ fEps (e^{c − |τ_σ(s) − τ_σ(s₁)|}) (σ s)`.

Two regimes:
- **(i) `σ` imprisoned in a compact part of `D`** (`liftQ` bounded below). The condition is
  infinite proper time. This is CTCVertex's « Moreover »: spiralling over a closed time-like curve
  of `Σ` does it. Without a CCC of `Σ`, it asks whether a causal curve imprisoned in a compact
  part of `D` with infinite proper time forces a closed causal curve. On a planar `D` (Σ an
  HS-sphere) one expects a Poincaré–Bendixson argument on the two null foliations of `D` to give
  one. It is not written here. The singular points of `D` (tachyons, Misner points) are
  singularities of those foliations, and they are the case to check.
- **(ii) `σ` tending to a photon circle `c`** (`liftQ → 0`). In `HS²` itself the condition fails,
  and exactly marginally. Along the de Sitter geodesic `u(τ) = (sinh τ, cosh τ, 0)`,
  `½ log liftQ = −τ + O(1)`, so `τ + ½ log liftQ` stays bounded. Equivalently, in Minkowski space a
  future causal curve has no future endpoint at `O` unless it is in `J⁻(O)`. Around a photon
  circle with holonomy (parabolic for a cusp, hyperbolic for a BTZ-like circle), the equivariant
  section `liftQ` is no longer comparable to its value in one development. Whether `σ` can gain
  proper time faster than `−½ log liftQ` while spiralling into `c` is the open question.

**3.3 The same question is l.1040–1042 at an interaction [r].** The radial geodesics give
`e(ℍ⁺) ⊆ I⁺(O)` (`klt_kStraight_smul`). A past-directed curve of `e(D)` reaching `O` (condition
(i) or (ii) at its past end) would put points of `e(D)` in `I⁺(O)`. That would make l.1040–1042,
« the local future of $x$ in $e(\Sigma_{x})$ [...] is the open domain $e(\HH^+_{x})$ » **[p]**,
false at interaction points under FutPast's reading. So under the reading of record,
T-bbs-ctc-vertex-curves and l.1040–1042 at interactions are one question. `chronFuture_vertex`
(FutPast) is proved only for `Σ = 𝔢(L)`, where the vertex is a line point and `LineClause` reads
it through `lineVal`, whose value at the vertex is `kBase` (`pageA_of_mem_O` in
`vertex_reading_lineVal`).

**3.4 Recommended reading: the vertex clause [r]** (DEC-213, factorisation and programme). It
reads « cross an interaction » (l.1032) as crossing from the past cone of the vertex to its future
cone. Every development of a vertex chart of `e(Σ)` sends `O` to `p₀ = kBase`. This is what
`LineClause` already does at the vertex of `𝔢(L)`, and what vertex germ rigidity (`h p₀ = p₀`)
makes model-independent.

The clause: in some local model `e(Σ)` at an interaction `x`, through `φ` with `φ x = O`, a pair
of parameters `s₁ < s₂` near `s₀`, one of them at `O`, satisfies `R(q₁, q₂)`, with `p₀` as the
developed value of `O`.

Grounds:
- one clause scheme for line points and interaction points (factorisation);
- 3.1 then closes at once, since a curve leaving `O` is in `e(ℍ⁺)` at once, and the vertex half
  of `bbslem:CTC`'s « only if » becomes « no CCC passes through an interaction vertex »;
- l.1040–1042 holds at interactions;
- curves avoiding interactions are unchanged, so every theorem of record about them stands.

The rival is the reading of record, continuity only. It is the more inclusive class of curves,
but it leaves l.1040–1042 open at interactions. If 3.2 (ii) admits a curve, it makes them false.

### 4. What would settle this entry

- § 1: `FutPastConverseAll.lean` compiled sorry-free, with an instance at a light-like parabolic
  line (the flip of `vertex_germ_rigidity_all_flip`, where only the new statements apply).
- § 2: `false_of_germIso_opposite` compiled sorry-free from the general `G • p = p′`. If the
  limit step fails, the gap is in `hT′_lim` (apex to apex) or in the continuity of `arcPt` at
  `t = 0`. A counterexample would be a germ isomorphism of a future cuspidal apex onto a past
  cuspidal one.
- § 3: either a proof that 3.2's growth condition fails at both ends when `Σ` has no CCC, which
  gives the vertex half of `bbslem:CTC` under the reading of record, or a `Σ` with a photon circle
  around which it holds, which is a finding against l.1040–1042 at interactions. Under the vertex
  clause (3.4) neither is needed, and the vertex half is a closer target.

---

## N14 (2026-11-29) — after `InteractionClause`: germ rigidity for a general Σ′ is not one dispatch; the push-off near a time-like line by chords; `bbsrem:ghnongh` without the extension lemma; the [BEE96] input restricted to a class

*The planner's entry, for roadmap targets T-bbs-vertex-germ-rigidity-general (new),
T-bbs-s6-pushoff-local (new), T-bbs-s6-ghnongh and T-bbs-s6-stable. **[l]** is a verbatim quote
of a strict lean-gx docstring or a tagged scaffold `sorry` at the hub's `HEAD` (df40e4b3), with
its file. **[p]** is a verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the
planner's reasoning, checked against the declarations it names but not compiled. No earlier
entry is edited.*

### Outcome

- **§ 1.** The `sorry` of `InteractionClauseOpen` needs germ rigidity at the vertex for a vertex
  germ isomorphism `e(Σ) → e(Σ′)` with `Σ` arbitrary. N12's method does **not** transfer as it
  stands. Its global reading `h` lives on the covering coordinates `kPt` of `e(𝔢(L))`, and a
  general `Σ` has no such cover in the library. Two partial results hold **[r]**. With `𝒮 = ∅`,
  also `𝒮′ = ∅`. Granted a global reading, `h⁻¹ e₀` is fixed by the holonomy of `Σ`. The
  residual case is a holonomy fixing a null vector, which is N12 § 2's parabolic winding again.
  It stays research: T-bbs-vertex-germ-rigidity-general (planner).
- **§ 2.** The push-off of l.2442–2444 has a local form near a time-like line that is proved by
  **chords** (plane sections of the quadric), with no winding estimate **[r]**. One chord runs in
  the page of `a`, from `a` in the past cone of the line point to a point just above it. Further
  chords run inside the future cone `e(ℍ⁺)`, where `kPolar` has a closed form. The local form is a
  closer target: T-bbs-s6-pushoff-local, `PushOffLocal.lean`.
- **§ 3.** `bbsrem:ghnongh` needs **no** extension lemma **[r]**. The witness is one time-like
  curve of `M*` from a line point `x₁` below `x` to `x`. It is inextensible in `M*` because both
  of its ends converge to singular points. T-bbs-s6-ghnongh is ready.
- **§ 4.** The input `BEE96StableTime` is to be assumed only in a form parametrised by a class
  `𝒦` of Causalities that carries its own domination **[r]**, recommended under DEC-213
  (factorisation). The printed class, smooth metrics with tangent domination, is named and not
  built.

### 1. Germ rigidity at the vertex for a general `Σ′`

**[l]** `lean-gx/scaffold/GXScaffold/BBS/InteractionClauseOpen.lean`, SCOPE (a): « A curve of
record reads its vertex clause in *some* local model `e(Σ′)` through an isomorphism `φ` of germs at
the vertices. To read it in the cone charts of `e(Σ)` one needs that the chart changes `g ∈ G₋₁`
of `φ` near the vertex fix `p₀` (vertex germ rigidity for a general `Σ′`; for `Σ′ = 𝔢(L)` it is
`vertex_germ_rigidity_all`). The cone charts of `e(Σ)` are not uniformly close to `p₀` near the
vertex (the lifts may be unbounded on a non-compact `Σ`), so the limit argument at the vertex does
not apply as it stands. »

**[l]** `lean-gx/GX/Singular/Suspension.lean`, docstring of `gens`: « The generators of the
topology of `def:topological_suspension`: the images of the open subsets of `{r > 0}` (the
quotient topology on `{r > 0}`) and the images of `Σ × [0, ε[`. »

**[l]** `lean-gx/GX/BBS/SingularAdS.lean`, docstring of `IsIso`: « a homeomorphism matching the
singular sets which reads, near every regular point and in any two charts, as an element of
`G`. »

**1.1 `𝒮 = ∅` forces `𝒮′ = ∅` [r].**
- The only generators of the topology that contain the vertex are the balls `Susp.ball ε`. So
  every neighbourhood of `O′`, `φ.target` among them, contains a ball `{r < ε′}`, which is
  uniform over all of `Σ′`.
- Let `s′ ∈ 𝒮′`. The points `[s′, r]`, `0 < r < ε′`, are singular in `e(Σ′)` and lie in
  `φ.target`.
- By the first clause of `IsIso`, their preimages are singular in `e(Σ)`. With `𝒮 = ∅` the
  singular set of `e(Σ)` is the vertex alone (`isInteraction_vertex`), so all these preimages
  equal `O`. That contradicts the injectivity of `φ`.
- So every germ isomorphism in the situation of `InteractionClauseOpen` lands in a `Σ′` with no
  singular point. Both sides are then regular off the vertex.

**1.2 What a global reading would give [r].**
- Suppose `φ` lifts to the universal covers of the punctured neighbourhoods,
  `Σ̃ × ]0, δ[ → Σ̃′ × ]0, δ′[`, with `D′ ∘ Ψ = h ∘ D` for a single `h ∈ G₋₁`. Here `D` is
  `Ξ_{−1}(r · lift)` along the cover. This is `vertex_reading_unit` for a general `Σ`.
- Then `h ρ(γ) = ρ′(φ_* γ) h`, as in `vertex_reading`. Since `ρ′ = diag(1, ·)` fixes `e₀`,
  `ν := h⁻¹ e₀` is fixed by every `ρ(γ)`.
- So `ν ∈ ℝ e₀ ⊕ Fix_𝕄(ρ(π₁ Σ))`.
- **If the holonomy of `Σ` fixes no non-zero vector of `𝕄`** (a non-elementary holonomy, for
  instance), then `ν = ±e₀`. The sign is fixed by the limit at the vertex along one radial ray,
  so `h p₀ = p₀`. No winding estimate is needed.
- **If it fixes a non-null vector `ℓ`** (a cyclic elliptic or hyperbolic holonomy, as in N12
  Step 1), then `ν = a e₀ + (0, b ℓ)`. Pinning `b = 0` needs the invariant `x₀`:
  - `x₀` is constant along the cone chart changes `diag(1, C)`;
  - `x₀ ∘ φ = ⟨D, ν⟩` up to sign tends to `1` uniformly on balls when `liftQ′` is bounded;
  - this gives `a = 1` and `Q(b ℓ) = 0`, hence `b = 0`.
- **If it fixes a null vector `m`** (parabolic, or trivial holonomy), the same invariant leaves
  `ν = e₀ + (0, c m)`, with `⟨lift, m⟩` bounded along `Σ̃`. This is N12 § 2's « winding with
  unbounded lifts », and N12 § 3 excluded it only through the radial half-planes of the
  covering coordinates of `𝔢(L)`. For a general `Σ` with parabolic holonomy the analogue would be
  a radial half-plane over a lift of a curve of `Σ` fixed by the holonomy. Whether such a curve
  exists is not settled here.

**1.3 Why this is not one dispatch.**
- Step 1.2 needs the developing map of the universal cover of a lifted singular HS-structure. The
  library has it only for the circles `L` (`DevData`, `kPt`, `kDev`), not for a general `Σ`.
- The residual parabolic case is open.
- The research target is T-bbs-vertex-germ-rigidity-general (planner). Its first deliverable is a
  further NOTES entry on the parabolic case. Its library piece is the developing map of
  `Σ̃ × ]0, δ[`.
- This is linked to N13 § 3.2 (ii). There, a curve of `e(D)` spiralling into a photon circle with
  parabolic holonomy is the open case of the vertex of `bbslem:CTC`. Here, an unpointed germ
  isomorphism would develop the vertex at `h⁻¹ p₀`, on the null line of `m`, which is again a
  parabolic photon circle.

**1.4 The recommended reading.** InteractionClauseOpen's `sorry` stays as it is, the open half of
l.1040–1042 at interactions for the curves of record. Restricting the witnesses of
`VertexClause` would not help. Pointedness of a witness is a relation between two models, and a
general `M` has no `p₀` of its own.

### 2. The push-off near a time-like line, by chords

**[p]** l.2442–2444: « Hence any time-like curve for $g_1$ can be slightly perturbed to a
time-like curve for $g'$ avoiding the singular lines. »

**Statement (local form) [r].** Take `κ = −1`, a time-like circle `L` (`Q(p) < 0`), any cone
angle `θ`, and a line point `z = singLine L c` of `e(𝔢(L))`. Then there is `ε > 0` with the
following property. Let `a, b` be regular points of `lineNbhd (−1) c ε` with
`a ∈ PastIn(z)` and `b ∈ FutIn(z)`; by `futIn_lineNbhd` these are
`centrePH(c)⁻¹(e(ℍ^∓))`. Then there is a curve `γ` with `Δ.IsCurve (−1) (KLt (−1)) γ` from `a` to
`b` that meets no singular point.

**Proof plan [r]**, in the centred model, where `z` is the vertex `O` and the line is the ray over
the two apices:

1. **Pages.** `a = pagePt σ_a α_a β_a`, with `β_a > 0`. It is developed in the 3-space
   `V_a = span(e₀, (0, p), (0, w(s_a)))`, whose quadric section is an AdS₂ slice containing the
   line. The half-page `β > 0` is `{q ∈ V_a ∩ X : ⟨q, n_a⟩ > 0}` for a normal `n_a`. A chord of
   two of its points, a positive combination normalised, stays in it. So it avoids the line, and
   it lifts at the fixed `s = s_a`.
2. **First chord.** Pick `y₁` in the page of `a`, in `e(ℍ⁺)`, at small Lorentzian distance `ε₁`
   from `O`. In AdS, `a ≪ p₀ ≪ y₁`. Write `a = cos ε_a e₀ + sin ε_a ν_a` with `ν_a` unit past
   time-like, and `y₁ = cos ε₁ e₀ + sin ε₁ ν₁` with `ν₁` unit future time-like. Then
   `kPolar(a, y₁) = cos ε_a cos ε₁ − sin ε_a sin ε₁ cosh d ≤ cos(ε_a + ε₁)`. This is `< 1`, and
   `> −1` for small radii. So the chord is time-like, and `KLt` holds along it.
3. **Chords inside `e(ℍ⁺)`.** For `x_i = cos ε_i e₀ + sin ε_i ν_i`, `ν_i ∈ ℍ²₊`,
   `kPolar(x₁, x₂) = cos(ε₂ − ε₁) + sin ε₁ sin ε₂ (cosh d − 1)`, where `d = d_{ℍ²}(ν₁, ν₂)`. The
   chord is time-like iff `sin ε₁ sin ε₂ (cosh d − 1) < 1 − cos(ε₂ − ε₁)`. For a fixed `ε₂` and a
   bounded `d`, this holds as soon as `ε₁` is small. So `y₁ ≪ b` by one chord when the developed
   segment `[ν₁, ν_b]` misses the apex and subtends an angle `< π` at it.
   - In a cone of angle `θ`, the lifts of `b` can be chosen at angular distance `≤ θ/2` from
     `y₁`. For `θ < 2π` (a massive particle) one chord suffices.
   - In general, `⌈θ/π⌉` chords do, through `y₁ ≪ y₂ ≪ … ≪ b` with increasing `ε_i`, each
     subtending `< π`.
4. **Lifting.** A chord inside `e(ℍ⁺)` is lifted to the covering coordinates through the angle
   of its `𝕄`-part around `p`. For a time-like `L`, `Δ.d` is a local homeomorphism
   (`isLocalHomeomorph_d`), hence monotone on `ℝ`. Its angle is a homeomorphism onto an interval
   of length `> π` around the chord's angles.
5. **Curve of record.** Each chord lies in the regular part, so `RegClause` holds in a cone chart
   (`IsCurve` at regular parameters). The pieces are joined at the regular points `y_i` by
   `IsCurve.concat` (SingularCausality § 4, `IsLocTrans` from `AdSLocTrans`).

**Weak points, to check first.**
- The sign conventions of `kPolar` and `kTime` in `KLt` for the chord formulas of steps 2–3.
- Step 4's lift for `θ ≥ 2π`. If it is too heavy, the target may state the massive case
  `θ < 2π` (the printed class of § 6), recording the general one as open, not claimed.

**The global form** (T-bbs-s6-pushoff) is this lemma at each passage of a chain curve through a
line, with the junctions read through `germ_independence_all` (FutPastConverseAll).

### 3. `bbsrem:ghnongh` by a curve between two line points

**[p]** l.2457–2461: « The regular part of a Cauchy surface in $M$ is not a Cauchy surface in
the regular part $M^\ast$, since causal curves can exit the regular region through a time-like
singularity. »

**Route [r].**
1. Let `x ∈ S ∩ A.sing`. By `IsParticleStructure`, `x` is read at the vertex of a time-like model
   through `φ` (`IsSingLinePointVia`). `IsSingLinePointVia.image_subset` gives `ε` with
   `φ⁻¹(e(ℍ⁻) ∩ {r < ε}) ⊆ A.chronPast x`.
2. `exists_line_relay` (TimelikeCausality § 3, with `b` = future) gives a line point `w` on the
   past side and a neighbourhood `N` of the vertex such that `w` is joined in the future
   direction to every point of `N`.
3. Take a regular `y ∈ N ∩ e(ℍ⁻) ∩ {r < ε}`.
4. **The two legs, both regular.**
   - From `w` to `y`: `y ∈ FutIn(w)`, which by `futIn_lineNbhd` at `w` is
     `centrePH⁻¹(e(ℍ⁺))`. So `y` is reached from `w` by the centred radial curve
     (`suspCone_subset_radial`), pulled back by `centrePH`.
   - From `y` to `x`: the radial curve of `φ`'s model.

   Concatenate them at `y` (`IsCurve.concat`), restrict to `]0, 1[` and read the result in `M`
   through `φ⁻¹` (`isCurve_of_model`).
5. **Inextensible in `W = A.singᶜ`.** The curve is a `CausalCurveIn W (Ioo 0 1)` (`curveOn_le`),
   and its two ends converge to `φ⁻¹ w` and `x`, both singular. A two-ended form of
   `inextensible_Iio_of_tendsto_not_mem` (lean-causal InextensiblePiece: the after-case there, and
   the before-case through `Inextensible.dual_reverse`) gives `Inextensible W (Ioo 0 1)`. It needs
   `[T2Space M]` only.
6. **No point on `S`.** Every point of the curve is `≪ x` in `adsParticleCausality hA`:
   - on the second leg by the radial curve;
   - on the first leg through `y`, by the transitivity of `lt`.

   `x ∈ S`, and `S` is achronal for that Causality (`IsCauchySurfaceFor`'s `C.IsAchronal S`). So
   the inextensible curve misses `S ∩ W`, and `¬ IsCauchySurfaceOn W (S ∩ W)`.

**Statement to take.**
- The core lemma: for every `x ∈ A.sing`, there is an inextensible causal curve of `W` all of
  whose points are `≪ x`. Its instance is the model `e(𝔢(L))` itself
  (`DevData.isParticleStructure`).
- The remark: for every `S` achronal for `adsParticleCausality hA` and meeting `A.sing`,
  `¬ IsCauchySurfaceOn W (S ∩ W)`. The `IsCauchySurfaceFor` form is a corollary.

**Weak point.** Step 4's matching of the relay's `DirJoin` (a curve inside a ball) with `FutIn`
on `lineNbhd`. If it fails, choose `w` and `y` directly: `y` on the radial past segment of `x`,
close to `x`, and `w = singLine c` with `c` on the past side, taken so close to the vertex that
`y ∈ centrePH(c)⁻¹(e(ℍ⁺))`. This works by `tendsto_centrePH` and the openness of `e(ℍ⁺)`
(`isOpen_suspCone`).

### 4. The [BEE96] input, restricted

**[l]** `lean-gx/GX/BBS/StableCausality.lean`, SCOPE (d): « **Before any theorem assumes it**, the
witness must be restricted (for example to the Causalities of smooth metrics dominating `g`
tangentially), or an OQ ruled. »

**[p]** l.2414–2415 (`bbsrem:stablecausal`): « Indeed, there is a smooth Lorentzian metric $g$
such that $g_0 \prec g \prec g'$, which is stably causal since $g$ is dominated by the achronal
metric $g'$. »

**Recommended reading [r]** (DEC-213, factorisation: one parametrised construction).

**The class.** A *stable class* `𝒦` on `M` has four parts:
- a predicate `mem` on Causalities;
- its own domination `dom g g′`, for `g` any Causality and `g′` in the class;
- `dom_le : dom g g′ → Dominates g g′`;
- interposition: `dom g₀ g′ → ∃ g ∈ 𝒦, dom g₀ g ∧ dom g g′`.

It also has three defined notions:
- `IsStablyCausalIn 𝒦 g` is `∃ g′ ∈ 𝒦, dom g g′ ∧ IsChronological g′`;
- the cited input is `BEE96StableTimeIn 𝒦`: every `g ∈ 𝒦` that is `IsStablyCausalIn 𝒦` has a
  time function, and the converse;
- the printed instance is the Causalities of smooth Lorentzian metrics with tangent domination.
  It is recorded and not built, so the input is never claimed for a class larger than [BEE96]'s.

`BEE96StableTime`, unrestricted, stays as stated and is never assumed.

**What it gives.**
- **`bbsrem:stablecausal`.** For every `𝒦` with `BEE96StableTimeIn 𝒦`, a `g₀` that is
  `IsStablyCausalIn 𝒦` has a time function. Take the interposed `g`, apply the input to it, and
  transfer the time function to `g₀`.
- **The transfer is the step to check.** It says that a time function of `g` is one of `g₀` when
  `Dominates g₀ g`. ETT's `IsTimeFunction` is a `StrongMorphism` to `timelikeLine`, which asks
  more than monotonicity. If the transfer fails in general, the conclusion is stated in the
  paper's sense (strictly increasing along causal curves, `IsTimeFunction.strictMonoOn`'s form),
  recorded as a SCOPE.
- **`bbslem:singstable`** (its first sentence) needs no input: both sides are relational. Its
  « Therefore » sentence takes the class.

### 5. What would settle this entry

- § 1: a developing map for `Σ̃ × ]0, δ[` and `h p₀ = p₀` for every holonomy, or a germ
  isomorphism with `h p₀ ≠ p₀`, which must have a holonomy fixing a null vector by 1.2.
- § 2: `PushOffLocal.lean` compiled sorry-free, with the instance `θ < 2π` and, if done,
  `θ ≥ 2π`.
- § 3: `GHNonGH.lean` compiled sorry-free, with the core lemma instantiated on `e(𝔢(L))`.
- § 4: a DEC row taking the class reading, or another restriction. Then T-bbs-s6-stable states
  its theorems over `𝒦`.

## N15 (2026-11-29) — after `PushOffLocal` and `GHNonGH`: the global push-off by a covering of the chain, the transfer of a time function through a stable class, a causality on ũAdS, and a gap in the extended curves of `bbslem:CTC`

*The planner's entry, for roadmap targets T-bbs-s6-pushoff (made ready), T-bbs-s6-stablecausal
(new), T-bbs-ads-cover-causality (new), T-bbs-ctc-singular and T-bbs-s6-closure-achronal.
**[l]** is a verbatim quote of a strict lean-gx or lean-causal declaration or docstring at the
hub's `HEAD` (5166eaa0), with its file. **[p]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The global push-off needs no new geometry **[r]**. Three inputs suffice. The local
  form is carried to `M` at every singular point by `futIn_ball_eq_all`, `exists_pushOff_vertex`
  and `isCurve_of_model`. The local futures and pasts are open there. Regular points are dense
  near a singular point. A finite covering of the chain's parameters then yields one regular
  time-like curve. T-bbs-s6-pushoff is ready, writing `PushOff.lean`.
- **§ 2.** The transfer of a time function from `g` to `g₀` in `bbsrem:stablecausal` is a theorem
  once the class's domination includes the relations on every open set **[r]**. This is the
  paper's own reason. The reading adds one field to DEC-270's `StableClass`. With it, DEC-270's
  fallback is not needed. T-bbs-s6-stablecausal is ready, writing `StableClass.lean`. It also
  takes the « obvious » half of `bbslem:singstable`.
- **§ 3.** ũAdS₃ is a regular singular κ-structure at `κ = −1`, so `regularCausality` gives it a
  Causality with no new estimate **[r]**. That is the missing item (ii) of T-bbs-ads-btz-lines.
  T-bbs-ads-cover-causality is ready, writing `AdSCoverCausality.lean`.
- **§ 4.** DEC-267 (d)'s extended curves of `Σ` read `fEps ε ∘ σ` at singular `σ`. But `liftQ`
  is set to `1` on `𝒮` by convention, so `fEps ε ∘ σ` need not be continuous where `σ` crosses
  `𝒮` **[r]**. T-bbs-ctc-singular is not made ready.

### 1. The global push-off

**[p]** l.2442–2444: « Moreover, we also have $g_1 \prec g'$ on $M^\ast$. Hence any time-like curve
for $g_1$ can be slightly perturbed to a time-like curve for $g'$ avoiding the singular lines. »

**[l]** `lean-gx/GX/BBS/PushOffLocal.lean`, SCOPE (b): « The global push-off of l.2442–2444 along a
chain curve and the junctions through `germ_independence_all` (T-bbs-s6-pushoff); light-like and
space-like lines; causal (`KLe`) curves; interactions. »

**[l]** `lean-gx/GX/BBS/FutPastConverseAll.lean`, docstring of `futIn_ball_eq_all`: « for every
local model `φ` at `x` and every small `ε`, in `U_ε = φ⁻¹{r < ε}` the local future of `x` is
`U_ε ∩ φ⁻¹(e(ℍ⁺(𝔢(L))))`, the local past `U_ε ∩ φ⁻¹(e(ℍ⁻(𝔢(L))))`. »

**Statement to take [r].** Let `κ = −1`, `hA : A.IsParticleStructure`, `U` open, and `a`, `b`
regular with `(adsParticleCausality hA).lt U a b`. Then there is one curve `γ` with
`A.IsCurve (KLt (−1)) γ`, `γ 0 = a`, `γ 1 = b`, and every `γ u` regular and in `U`.
- This is « x ≪ y in M* » of DEC-267 (c), read as a single curve.
- A chain of regular curves is one regular curve, since every junction is regular
  (`IsCurve.concat_klt_of_neg`). So the single-curve form is the chain form, and it is the one
  that `IsAchronalIn A.regOpens` (Achronal.lean) consumes.

**Step A, the local lemma in `M` (L\*) [r].** For every `z ∈ M` and every open `W ∋ z` there is an
open `V` with `z ∈ V ⊆ W` and three properties:
- `A.FutIn (KLt (−1)) V z` and `A.PastIn (KLt (−1)) V z` are open;
- the open set `V`, if `z` is regular, lies in `A.regOpens`;
- every regular `a ∈ A.PastIn V z` and every regular `b ∈ A.FutIn V z` are joined by a regular
  `KLt` curve inside `W`.

*Singular `z`.*
- `hA z` gives `φ` with `A.IsSingLinePointVia z Δ` and `Q(p) < 0`.
- `futIn_ball_eq_all` gives `V = U_δ` and the two sets as `φ.source ∩ φ⁻¹(suspCone … ∩ ball δ)`.
  These are open by `isOpen_suspCone` and the continuity of `φ`.
- `exists_pushOff_vertex` (ε with `φ⁻¹(ball ε) ⊆ W`) gives the curve in the model, regular and in
  `ball ε`.
- `isCurve_of_model` carries the curve back. The first clause of `IsIso` keeps it regular, exactly
  as in the proof of `pushOff_local`.

*Regular `z`.*
- Take `V` a regular chart neighbourhood inside `W ∩ A.regOpens`.
- The curves of `A.PastIn V z` and `A.FutIn V z` are then regular, and they are concatenated at
  the regular `z` (`IsCurve.concat_klt_of_neg`).
- The openness at a regular point is `lt_right_mem_nhds`. Alternatively, it is the chart image of
  the open `KLt` cone (`isOpen_klt_right`), cut by a chord (`hasChords_neg`).

**Step B, density [r].** In a particle structure every neighbourhood of a singular point contains
a regular point. Read it in `φ`: `exists_reg_page` gives a regular point of `e(ℍ^b)` at every
radius. GHNonGH's `exists_mem_hypPart_notMem_poles` is the same fact at the level of `ℍ^b`.

**Step C, the covering [r].**
1. Write the chain from `a` to `b` as curves `c₁, …, c_k` inside `U` (`TransGen (CurveJoin …)`).
2. For every piece `c_j` and every `t ∈ [0, 1]`, take `V_{j,t}` from (L\*) at `c_j(t)` with
   `W = U`. Continuity of `c_j` gives an open interval `J_{j,t}` with `c_j(J_{j,t}) ⊆ V_{j,t}`.
3. Take a finite subcover of each `[0, 1]` whose centres include `0` and `1`, and order all
   centres along the chain. The junctions of the chain are then centres, and so are `a` and `b`.
4. Between two consecutive centres `z_i = c_j(t_i)` and `z_{i+1} = c_j(t_{i+1})` of one piece, pick
   `s_i` in both intervals. By sub-arcs (`IsCurve.comp_affine`), `y_i = c_j(s_i)` lies in
   `A.FutIn V_i z_i ∩ A.PastIn V_{i+1} z_{i+1}`. This set is open by (L\*), so by Step B it
   contains a regular `w_i`. If either centre is regular, `y_i` already lies in a regular `V` and
   `w_i = y_i` will do.
5. At each centre `z_i`, (L\*) joins `w_{i−1}` to `w_i` by a regular curve. At `a` and `b`, the
   sub-arcs inside the regular `V`'s do it.
6. Concatenate at the regular `w_i` (`IsCurve.concat_klt_of_neg`, AdSLocTrans).

This route needs no `germ_independence_all` at the junctions, since (L\*) uses only the
single-curve sets at its own centre. It also needs no Lebesgue number: a finite subcover of
each piece suffices.

**Instance.** In `e(𝔢(L))` (`DevData.isParticleStructure`), take regular `a ∈ e(ℍ⁻)` and
`b ∈ e(ℍ⁺)` near the vertex, related by the radial chain through the vertex. Any cone angle works,
`3π` among them as in `exists_pushOff_instances`.

**Weak point.** Step A at a regular `z`, if `A.FutIn V z` is not open for the chart neighbourhood
chosen. The fix is to replace the single-curve set by the chain set
`{y | TransGen (CurveJoin … V) z y}`, which `lt_right_mem_nhds` makes a neighbourhood. At a
regular `z`, a chain inside a regular `V` is one curve (`transGen_curveJoin_iff`).

### 2. The transfer of a time function, and the « obvious » half of `bbslem:singstable`

**[p]** l.2413–2418: « Theorem~\ref{thm.stabletime} is still valid in this more general context.
Indeed, there is a smooth Lorentzian metric $g$ such that $g_0 \prec g \prec g'$, which is stably
causal since $g$ is dominated by the achronal metric $g'$. Hence there is a time function $T$ for
the metric $g$, which is still a time function for $g_0$ since $g_0 \prec g$: causal curves for
$g_0$ are causal curves for $g$. »

**[p]** l.2430–2431: « The fact that $(M^\ast, g_0)$ is stably causal as soon as $(M, g_0)$ is
stably causal is obvious. »

**[l]** `lean-causal/Causal/Morphism.lean`: « `defi:fonction_temps` (DEC-10): a **time function** is
a strong morphism to the timelike line `(ℝ, ≤, <)`. »

**The reading [r]** (DEC-213, definitional; it amends DEC-270 by one field). DEC-270's
`StableClass` gets the field
`dom_sub : dom g g′ → ∀ U x y, (g.le U x y → g′.le U x y) ∧ (g.lt U x y → g′.lt U x y)`.
- This is « causal curves for g₀ are causal curves for g » (l.2418), read on the relations of
  every open set.
- It holds for the printed class. StableCausality SCOPE (a) shows that tangent domination makes
  a `g`-causal curve inside `U` a `g′`-time-like curve inside `U`, on every open `U`.

**The transfer [r].** Let `IsTimeFunction g T` and `dom g₀ g`. Then `T` is a time function of
`g₀`:
- `continuous` and `isOpenMap` do not depend on the causality;
- `map_le` and `map_lt` compose `dom_sub` with those of `g` at the same `V = T⁻¹U`.

So DEC-270's fallback (« strictly increasing along causal curves ») is not needed.

**`bbsrem:stablecausal` [r].** For every `𝒦` with `BEE96StableTimeIn 𝒦` and every Causality `g₀`
with `IsStablyCausalIn 𝒦 g₀`, `g₀` has a time function:
1. interpose `g` between `g₀` and the witness `g′`;
2. `g` is `IsStablyCausalIn 𝒦` through `g′`;
3. the input gives a time function of `g`;
4. the transfer gives one of `g₀`.

The converse (« still valid » read as an equivalence for `g₀`) is not argued at l.2413–2418. It
is recorded as open, not claimed.

**The « obvious » half [r].** The restriction to an open `W` is lean-causal's
`(C.restrict W).toSubtype` (`Causal/Local.lean`, `GluingCausality.onOpen`). It preserves
chronology, `Dominates` (a basis of neighbourhoods inside `W`) and the inclusions of `dom_sub`.
- In the relational reading of DEC-259 (c): `IsStablyCausal g → IsStablyCausal g|W`, for
  every `W`.
- In the class reading: a class `𝒦*` on `W` and a restriction compatibility
  (`g′ ∈ 𝒦 → g′|W ∈ 𝒦*`, `dom g g′ → dom* g|W g′|W`) give
  `IsStablyCausalIn 𝒦 g₀ → IsStablyCausalIn 𝒦* g₀|W`.

The « if » half (l.2431–2444: `g″` near the lines, the gluing, the push-off) stays in
T-bbs-s6-stable.

**Instance.** On `ℝ`, take the class `{timelikeLine}` with `dom g g′ := g′ = timelikeLine ∧ dom_sub
∧ Dominates g g′`.
- Interposition is by `g := g′` (`dominates_timelikeLine_timelikeLine`).
- `BEE96StableTimeIn` holds by `bee96StableTime_timelikeLine`.
- `g₀ = lightlikeLine` is dominated: the same `le`, an empty `lt`, and
  `dominates_lightlikeLine_timelikeLine`.
- The theorem returns a time function of `lightlikeLine`. This is consistent with
  `lightlikeLine_isTimeFunction_id`.

### 3. A causality on ũAdS₃

**[l]** `lean-gx/GX/BBS/AdSCover.lean`, docstring of `AdSCover.IsCausalCurve`: « continuous, and
near every parameter its development `π ∘ γ` is monotone for the local causal relation `KLe (−1)`
of `X₋₁` (FutPast's `RegClause` read through the developing map `π`; `KLe` is `G₋₁`-invariant,
`kle_smul_iff`). »

**Route [r].**
1. `adsCoverChartedSpace` and `maximalAtlas_adsCover` make `AdSCover 2` a
   `SingularKStructure (−1)` with `sing = ∅`, its atlas the maximal atlas. `compatible` holds
   because the chart changes lie in `gxGroupoid`, and `support_eq` because every point has a
   chart.
2. Its curves of record are `AdSCover.IsCausalCurve`, for `KLe` by `kle_chart_iff` and for `KLt`
   by the same proof with `klt_smul_iff`.
3. `regularCausality (hasChords_of_nonpos …) rfl` is its Causality.
4. Then:
   - `θ` is non-decreasing for its `≤` on every open set (`monotoneOn_angle_of_isCausalCurve`
     along each curve of a chain);
   - `adsCentre n ≪ adsCentre (n + 1)` (`isCausalCurve_axis`);
   - `I⁺(𝒜_n) ∩ 𝒜_m = ∅` for `m < n` (`le_of_isCausalCurve_adsChart`).

This gives item (ii) of T-bbs-ads-btz-lines (« no Causality of ũAdS is built »). The futures
`I^±(c̃)` of a lifted geodesic are then the Causality's own `Iplus`/`Iminus` of a set.

### 4. The extended causal curves of `Σ` (DEC-267 (d)): the convention on `𝒮`

**[l]** `lean-gx/GX/BBS/CTCVertex.lean`, docstring of `liftQ`: « the Minkowski square of the lift of
`σ` in any lifted chart at `σ` (`liftQ_eq`: chart-independent, the lifts changing by `SO₀(1,2)`);
`1` on `𝒮`, where it is not used. »

**[r]** Under DEC-267 (d), `fEps ε ∘ σ` is used at the singular parameters of `σ`, where `liftQ`
takes the conventional value `1`.
- Near a singular point `s` of the de Sitter region, `liftQ` tends to the Minkowski square of a
  lift of the apex of the link at `s`. That limit is not `1` in general.
- So `fEps ε ∘ σ` can jump on the ray `e(s)` exactly where `σ` crosses `s`. A curve through `s`
  would then fail FutPast's continuity, and the extended curves would be empty through `𝒮`
  without anyone noticing.

**What a ready target needs.** One of two things, to be chosen with its grounds:
- **(i)** `liftQ` extended to `𝒮 ∩` (de Sitter region) by its limit, which needs the HS local
  model at `s` (HSSingularities);
- **(ii)** a reading of record that replaces `fEps` by any continuous positive radius `r` along `σ`
  with `[σ, r]` a FutPast `KLe` curve. This is weaker, and it is the paper's « projected along the
  radial directions » (l.1097).

The slide step at a ray (T-bbs-ctc-singular's evidence) is also still unconfirmed. This entry
settles neither.

### 5. What would settle this entry

- § 1: `PushOff.lean` compiled sorry-free. It must contain (L\*), the density lemma, the global
  push-off for every open `U`, and the instance in `e(𝔢(L))`.
- § 2: `StableClass.lean` compiled sorry-free, with the transfer, `bbsrem:stablecausal` for every
  `𝒦`, the restriction half and the instance on `ℝ`. A delegated DEC row amending DEC-270 by
  `dom_sub` is also needed.
- § 3: `AdSCoverCausality.lean` compiled sorry-free.
- § 4: a choice between (i) and (ii), then a closer on T-bbs-ctc-singular's rays part.

## N16 (2026-11-29) — after `PushOff`, `StableClass` and `AdSCoverCausality`: the conjugate geodesic `c₊` is the lift of the antipodal branch, not `X ∩ P^⊥`; the Cauchy embeddings of § 6.5 through lean-causal; what still stops `bbslem:singstable`'s « if » and the rays of `bbslem:CTC`

*The planner's entry, for roadmap targets T-bbs-ads-conjugate (new), T-bbs-s6-cauchy-embedding
(new), T-bbs-s6-closure-achronal, T-bbs-s6-stable, T-bbs-ctc-singular and T-bbs-ads-btz-lines.
**[l]** is a verbatim quote of a strict lean-gx or lean-causal declaration or docstring at the
hub's `HEAD` (f8c04d39), with its file. **[p]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** DEC-266 (c) reads `c₊` as `X ∩ P^⊥`. The paper defines `c₊` as the set of first
  conjugate points of `c`, and every time-like plane through `c` contains it. `X ∩ P^⊥` has
  neither property **[r]**. The reading consistent with the text is `c̃₊ = adsNegLift '' c̃`, the
  lift in `𝒜₁` of the antipodal branch `−c` of `X ∩ P`. `X ∩ P^⊥` is the focal geodesic of `c` at
  proper time `π/2`, which lies in the space-like plane between `𝒜₀` and `𝒜₁`. T-bbs-ads-conjugate
  is ready. It needs a delegated DEC row amending DEC-266 (c) on the grounds of the printed
  definition.
- **§ 2.** lean-causal already has `IsCauchyEmbedding`, `IsEMorphism` and
  `IsEMorphism.cauchy_plongement_toutes`. lean-gx already has `IsIso.isCurve`, `IsIso.symm` and
  `IsIso.image_futIn`. An isomorphism of singular κ-structures is therefore an abstract
  `𝕄≥0`-morphism of their Causalities, and `bbsrem:cauchy_embedding_image_cauchy` is lean-causal's
  lemma read through it **[r]**. T-bbs-s6-cauchy-embedding is ready.
- **§ 3.** The « if » of `bbslem:singstable` is not closer-sized under DEC-270 / DEC-272 (a)
  **[r]**. A member `g₁` of an abstract stable class has no curves of record, so `pushOff`, which
  moves the curves of `A`, does not apply to `g₁`'s curves.
- **§ 4.** Under DEC-272 (c) the slide step of T-bbs-ctc-singular is no longer needed **[r]**.
  What remains is the constancy of a closed causal curve of record contained in one singular ray.

### 1. The conjugate geodesic

**[p]** l.463–465: « If we consider $\uAdS_3$ as the union of infinitely many copies ${\mathcal A}_n \quad (n \in \Z)$ of the affine chart ${\mathcal A}(p)$
centered at $p$, with ${\mathcal A}_0 = {\mathcal A}(p)$, then the points conjugate to $p$ are precisely the centers of the ${\mathcal A}_n$, all representing the same element
in the interior of the hyperboloid. »

**[p]** l.467: « The center of ${\mathcal A}_1$ is  \textit{the first conjugate point $p^+$ of $p$ in the future.} »

**[p]** l.485–487: « The set comprising first conjugate points in the future of points in $c$ is a space-like geodesic $c_+$,
contained in the chart ${\mathcal A}_1$. Every time-like 2-plane containing $c$ contains
also $c_+$, and \textit{vice versa.} »

**[p]** l.1210–1213: « In each of these planes,
there is an open domain $P_i$ bounded by $c$ and another component $c_+$ of
$Q_1 \cap Q_2$ in the future of $c$ and which does not intersect another component
of $Q_1 \cap Q_2$. »

**[l]** `lean-gx/GX/BBS/AdSCover.lean`, module docstring: « the time rotations lift to `θ ↦ θ + α`
(`GX.adsRotLift`, `GX.adsCover_adsRotLift`), **`−1` to `(θ, y) ↦ (θ + π, −y)`**
(`GX.adsNegLift`, `GX.adsCover_adsNegLift`, its square `adsDeck 1`) »; and « `adsDeck m` sends
`𝒜_n` to `𝒜_{n+2m}` and the lift of `−1` sends it to `𝒜_{n+1}`; the centre
`GX.adsCentre n = (nπ, 0)` projects to `(−1)ⁿ p₀`. »

**[l]** `lean-gx/GX/BBS/AdSGeodesics.lean`, module docstring: « `GX.adsInst_spacelike`:
`c = X ∩ span(p₀, (0,(0,e₁)))`, the hyperbola `x₀² − y₁² = 1`, a space-like geodesic, whose
conjugate is `X ∩ span((0,(1,0)), (0,(0,e₂)))`, the hyperbola `t² − y₂² = 1` ».

**[l]** `lean-gx/GX/BBS/AdSCover.lean`, `not_mem_iUnion_adsChart_iff`:
`z ∉ ⋃ n, adsChart n ↔ (adsCover z : KAmb d).1 = 0`.

**Why `X ∩ P^⊥` is not `c₊` [r].**
- The points of `X ∩ adsInstPerp` are `(0, (t, s e₂))`, with first coordinate `0`. By
  `not_mem_iUnion_adsChart_iff`, their lifts lie in no `𝒜_n`. They lie on the lifted space-like
  plane `p₀^⊥` that separates the charts. This contradicts « contained in the chart
  ${\mathcal A}_1$ ».
- A time-like plane through `c` is `X ∩ V` with `V ⊇ P` of dimension 3. Then `V ∩ P^⊥` is a
  line, which meets `X` in at most two points. So no time-like plane through `c` contains
  `X ∩ P^⊥`. This contradicts « Every time-like 2-plane containing $c$ contains also $c_+$ ».
- `Q₁ ∩ Q₂ = X ∩ (V₁ ∩ V₂) = X ∩ P = c ∪ −c` in the quadric. Its components in `ũAdS` are the
  lifts of `c` and `−c`. This agrees with l.1210–1213 only if `c₊` is a lift of `−c`.
- By l.463–467, the first conjugate point of `z` is the lift of `−π(z)` with the next angle, which
  is `adsNegLift z` (its angle is `θ + π`, and it is the image of `𝒜_n` in `𝒜_{n+1}`). So
  `c̃₊ = adsNegLift '' c̃`. It projects onto `−c ⊆ X ∩ P` and lies in `𝒜₁` when `c̃ ⊆ 𝒜₀`
  (`adsNegLift_mem_adsChart_iff`).
- `X ∩ P^⊥` is still meaningful. For `x ∈ c` and a unit time-like normal `v ∈ P^⊥`, the geodesic
  `cos t · x + sin t · v` reaches `v ∈ X ∩ P^⊥` at `t = π/2`. So `X ∩ P^⊥` is the focal geodesic of
  `c` at proper time `π/2`, inside « the space-like 2-plane between ${\mathcal A}_0$ and
  ${\mathcal A}_1$ » (l.491). The theorems of AdSGeodesics § 5 are true of it. Only the name
  « conjugate » is wrong.

**The reading to record** (a delegated amendment of DEC-266 (c); grounds: the printed definition,
l.485, so not a reading the paper leaves open). Of record, `c₊` is the set of first conjugate
points, `adsNegLift '' c̃` for a lift `c̃` of `c`. `X ∩ P^⊥` is renamed the orthogonal (focal)
geodesic in the docstrings, and its declarations are kept.

**Instance.** Take `c̃` the lift in `𝒜₀` of the branch `a > 0` of `adsInst_spacelike`'s hyperbola
(`adsChartInv 0`). Then `c̃₊ ⊆ 𝒜₁` projects to the branch `a < 0`. The centre `adsCentre 0 ∈ c̃` has
`adsNegLift (adsCentre 0) = adsCentre 1` (`adsCentre (n+1)` is the image, by the docstring above),
and `adsCoverCausality_lt_adsCentre 0` relates them.

**What would settle it.** A compiled `AdSConjugate.lean` containing the following, with the
corrected docstrings of AdSGeodesics § 5:
- `z ≪ adsNegLift z` for `adsCoverCausality`;
- `π '' c̃₊ ⊆ X ∩ P`;
- `c̃₊ ⊆ 𝒜₁`;
- every time-like totally geodesic plane through `c` containing `c₊`, and conversely;
- `X ∩ P^⊥` lying on `{x₀ = 0}` at the instance.

### 2. Cauchy embeddings through lean-causal

**[p]** l.2582–2583: « An isometric embedding $i: (M, S) \to (M', S')$ is a Cauchy embedding if
$S'=i(S)$ is a Cauchy surface of $M'$. »

**[p]** l.2587–2588: « If $i: M \to M'$ is a Cauchy embedding then the image $i(S')$ of any Cauchy surface $S'$
of $M$ is also a Cauchy surface in $M'$. »

**[p]** l.2651: « $(M, S)$ is maximal if every Cauchy embedding $i: M \to M'$ into a singular AdS spacetime is onto, i.e. an isometric homeomorphism. »

**[l]** `lean-causal/Causal/CauchyExtension.lean`, docstring of
`IsEMorphism.cauchy_plongement_toutes`: « for an injective abstract morphism `φ : M → N` into a
causal Hausdorff spacetime, (i) some Cauchy surface of `M` has image a Cauchy surface of `N` iff
(ii) every one has. »

**[l]** `lean-gx/GX/BBS/FutPastLine.lean`, docstring of `IsIso.isCurve`: « **An isomorphism of
singular κ-structures carries the curves** (`IsIso.isCurve`; every `κ`, every `G_κ`-invariant `R`:
time-like and causal curves) ».

**Route [r].**
1. An isometric embedding is `i` with `hi : IsOpenEmbedding i` and
   `A.IsIso A′ hi.toOpenPartialHomeomorph`. Its source is `univ`.
2. For Causalities `C`, `C′` extending `A.precausality` and `A′.precausality`, `i` is
   `Causal.IsEMorphism C C′ i`:
   - continuity and openness come from `hi`;
   - `map_le` and `map_lt` hold because a chain of curves inside `V` goes by `IsIso.isCurve` to a
     chain inside every `U ⊇ i(V)`;
   - `locally` holds with `V = ⊤`: the relations of `V′` and of `i(V′)` agree, by `IsIso.symm`
     and `IsIso.isCurve` as in the `bwd` step of `IsIso.image_futIn`.
3. `bbsrem:cauchy_embedding_image_cauchy` is then `IsEMorphism.isCauchySurface_image`. It needs
   `T2Space M′` and `C′.IsCausal`, which are recorded as hypotheses (⚠). The space-likeness of
   `i(S′)` transports through the charts. The acausal clauses of `IsCauchySurfaceFor` (DEC-269 (a))
   for the image need curves to extend in `M′` (lean-causal's `CurvesExtend`,
   `IsCauchySurface.isAcausal`). Proving them is optional, and they are recorded otherwise.
4. Maximality is relative to a class `𝒫` of target structures. The printed instance is the § 6
   class at `κ = −1` (`IsParticleStructure`, no interaction, l.2276–2277). The grounds are
   factorisation: bbsprop:extension1 builds its extension inside that class.

**Instance.** The identity of the flat sheet with the slice `t = 0` (FlatSheet,
`sheetCausality_isCauchySurface_slice`, the instance of T-bbs-s6-cauchy-defs).

### 3. `bbslem:singstable`, the « if »

**[p]** l.2441–2444: « Moreover, we also have $g_1 \prec g'$ on $M^\ast$. Hence any time-like curve
for $g_1$ can be slightly perturbed to a time-like curve for $g'$ avoiding the singular lines. »

**[r]** In the paper, `g₁` is the glued smooth metric, and the curves pushed off are `g₁`'s.
`pushOff` (PushOff.lean) pushes off the curves of record of `A`, that is `g₀`'s. In the class
reading, `g₁` is an abstract `Causal.Causality` with no curves. A ready target needs a reading
that gives `𝒦`'s members near the lines a local form the push-off can read. One option is
members that are themselves singular κ-structures with wider cones: the paper's `g″` built
« using the local models around singular lines » (l.2433). The other is to carry the « if »
as a named cited input. This entry does not choose between them.

### 4. `bbslem:CTC` through the rays, under DEC-272 (c)

**[r]** Under DEC-272 (c) a closed causal curve `Γ = [σ, r]` of `e(Σ)` avoiding the vertex is its
own witness: `σ` is closed, and `r` is a continuous positive radius with `[σ, r]` a FutPast `KLe`
curve. The slide step to a fixed radius (T-bbs-ctc-singular's earlier evidence) is therefore not
needed. What remains is that `σ` is not constant:
- **σ constant at a regular point.** CTCOnlyIf's `false_of_cone` covers the future-causal and
  past-causal rays, null included. `eq_of_kle_smul` covers the de Sitter rays.
- **σ constant at a point `s ∈ 𝒮`.** `Γ` is a closed non-constant curve of record inside the
  singular line `e(s)`. It must be excluded through the line's local futures at non-vertex points
  (FutPastLine's `futIn_lineNbhd`). No declaration states this yet. It is the weak point.

### 5. What would settle this entry

- § 1: `AdSConjugate.lean` compiled sorry-free, as in § 1 above, and the delegated DEC row.
- § 2: `CauchyEmbedding.lean` compiled sorry-free: the morphism theorem, the two definitions, the
  remark (at least its lean-causal half) and the flat-sheet instance.
- § 3: a reading of `𝒦`'s members near the lines, or of the « if » as an input.
- § 4: a lemma excluding closed curves of record inside one singular line.

## N17 (2026-11-29) — after `ClosureAchronal`, `AdSConjugate` and `CauchyEmbedding`: the futures of ũAdS₃ through the conformal hemisphere; curves inside a singular ray; causal convexity of a Cauchy image through lean-causal; restriction to an open set; why the edgelessness of the closure and `bbslem:coincide` wait

*The planner's entry, for roadmap targets T-bbs-ads-cover-futures, T-bbs-ctc-line-curves,
T-bbs-s6-causalconvex, T-bbs-s6-restrict (new, ready), T-bbs-ads-btz-domain, T-bbs-s6-coincide,
T-bbs-s6-line-time (new, planned), and the refinements of T-bbs-ctc-singular,
T-bbs-ads-btz-lines, T-bbs-s6-extension and T-bbs-s6-closure-lemma. **[l]** is a verbatim quote
of a strict lean-gx or lean-causal declaration or docstring at the hub's `HEAD` (503f2e40), with
its file. **[p]** is a verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the
planner's reasoning, checked against the declarations it names but not compiled. No earlier entry
is edited.*

### Outcome

- **§ 1.** `bbslem:causalconvex` is lean-causal's convexity of a Cauchy inclusion, read through
  `IsCauchyEmbeddingFor`, once the chain Causality is shown causally arc-connected **[r]**.
- **§ 2.** The restriction of a singular κ-structure to an open set follows the pattern of
  `regChartedSpace`. With lean-causal's `isCauchySurfaceOn_timeSlab` it gives a non-surjective
  Cauchy embedding (the slab `|t| < 1` in the flat sheet) **[r]**.
- **§ 3.** The futures of ũAdS₃ reduce to one identity on the quadric. The polar form is at most
  `1` iff `cos Δθ ≤ ⟨Y_z, Y_w⟩`, `Y` the point of the open hemisphere. Hence
  `I⁺(z) = {d(Y_z, ·) < Δθ}`. The printed descriptions of l.473–478 seem to omit the lifted planes
  `θ = ±π/2` **[r]**.
- **§ 4.** A causal curve of record inside a singular ray is monotone in `r` with a sign fixed by
  the singular point. It reads in the canonical model through `IsIso.isCurve_model_all`, so
  N16 § 4's weak point has a route **[r]**.
- **§ 5.** The edgelessness of the closure is a separation statement, not a push-off statement.
  It stays planned behind a local time function near the line **[r]**.
- **§ 6.** `bbslem:coincide` has a rigidity route that avoids the exponential map. Its closedness
  step at singular points is unconfirmed **[r]**.

### 1. Causal convexity of the image of a Cauchy embedding

**[p]** l.2622–2624: « Let $i: M \to M'$ be a Cauchy embedding into a singular AdS spacetime. Then, the image of $i$ is
causally convex, i.e. any causal curve in $M'$ admitting extremities
in $i(M)$ lies inside $i(M)$. »

**[l]** `lean-causal/Causal/CExtConnexeSecondCountable.lean`, docstring of
`Causality.causallyConvexIn_of_isCauchySurfaceOn_of_secondCountable`:
« `Causality.causallyConvexIn_of_isCauchySurfaceOn` without `hext`, `M` second countable: a
Cauchy inclusion is causally convex. »

**[l]** `lean-gx/GX/BBS/SingularAdS.lean`, docstring of `GX.IsTopologicalManifold`: « a
Hausdorff space locally homeomorphic to `ℝⁿ`; no countability, no connectedness. »

**[l]** `lean-gx/GX/BBS/GHNonGH.lean`, docstring of `IsCurve.curveOn_Icc`: « **A sub-segment of
an `R`-curve is an ETT curve** ».

**Route [r].**
1. *Arc-connectedness.* Take a Causality `C` with `C.toPrecausality = A.precausality`, for any κ.
   `C.le U x y` is a `TransGen` chain of FutPast curves inside `U`. Each link is a lean-causal
   `CurveOn` by `IsCurve.curveOn_Icc`, with `R = KLe κ` or `R = KLt κ`. The links concatenate by
   `CurveOn.exists_concat`. Conversely, a `CausalCurveOn` relates its ends (`CausalCurveOn.le_of_le`).
   Together these give `C.CausallyArcConnected`.
2. *The lemma.* For `h : IsCauchyEmbeddingFor A B C D i S`:
   - `i` is an injective `IsEMorphism` (`IsIsometricEmbedding.isEMorphism`), with open image;
   - `i '' S` is a Cauchy surface of the image (`Causality.isCauchySurfaceOn_image_iff`) and of `N`
     (the clause);
   - so the lean-causal lemma, with `A` the image and `B = ⊤`, gives `D.CausallyConvexIn (range i) ⊤`.
3. *The printed form.* A causal curve of record of `B` with ends in the image relates `γ 0 ≤ γ s ≤ γ 1`.
   So every `γ s` lies in the diamond, hence in the image.
4. *Hypotheses.*
   - `[T2Space N]` is automatic in `particleTargets`.
   - `[SecondCountableTopology N]` is not implied by `IsTopologicalManifold` (quoted above). It is the
     convention DEC-190 uses to discharge `CurvesExtend`. Recommended: carry it as an instance
     hypothesis (⚠), not as a change to `IsTopologicalManifold`.
   - `D.IsCausal` (⚠) as in `IsCauchyEmbeddingFor.isCauchySurface_image`.
5. *Imports.* kb/0030 forbids `Causal.*` imports in BBS modules outside `GX/{BTZ,Lorentz}/`. If the
   lemma is not already in the import closure, it comes through a bridge under `GX/Lorentz/`.

### 2. Restriction to an open set

**[l]** `lean-gx/GX/BBS/CauchyEmbedding.lean`, SCOPE (b): « no instance of maximality (it needs
the maximal extension) and no non-surjective Cauchy embedding (it needs the restriction of a
structure to an open set, which the library does not have) ».

**[l]** `lean-causal/Causal/Flat/Examples.lean`, `isCauchySurfaceOn_timeSlab`:
`(minkowski d).IsCauchySurfaceOn (timeSlab d a b) {p | p.1 = c}` for `a < c < b`.

**Route [r].**
- `A.restrictOpens U` has `sing := Subtype.val ⁻¹' A.sing` and the charts `e.subtypeRestr`, as in
  `regChartedSpace`. Its compatibility is proved as in `hasGroupoid_reg`.
- The inclusion is `IsIso`: the change between a restricted chart and a chart of `A` is a change
  of charts of `A`. The inclusion is therefore an `IsIsometricEmbedding`.
- The slab: `U = timeSlab 2 (−1) 1` in `𝕄`, with the restricted `sheetStructure` and `S` the slice
  `t = 0` in `U`.
  - `S` is a Cauchy surface of `U` by `isCauchySurfaceOn_timeSlab`, through
    `isCauchySurfaceOn_image_iff` and `sheetCausality_eq_minkowski`.
  - The image of `S` is the sheet's slice, which is a Cauchy surface of record
    (`sheetStructure_isCauchySurfaceFor_slice`).
  - The inclusion misses `(2, 0)`.

This is the first Cauchy embedding that is not onto. It gives `bbslem:causalconvex` an instance
with a proper image, and it is the setting of `bbscor:bordgh`, whose boundary is `{t = ±1}`.

### 3. The futures of ũAdS₃

**[p]** l.472–474: « Finally, the future in ${\mathcal A}_0$ of $p$ is the interior of a convex cone based at $p$ (more precisely, the interior of
the convex hull in $\R P^3$ of the union of $p$ with the space-like 2-plane between ${\mathcal A}_0$ and ${\mathcal A}_1$). The future
of $p$ in $\uAdS_3$ is the union of this cone with all the ${\mathcal A}_n$ with $n>0$. »

**[p]** l.476–478: « In particular, one can give the following description of the domain $E(p)$,
intersection between the future of $p^-$ and the past of $p^+$:
its the union of ${\mathcal A}_0$, the past of $p^+$ in ${\mathcal A}_1$ and the future of $p^-$ in ${\mathcal A}_{-1}$. »

**[l]** `lean-gx/GX/BBS/AdSCoverCausality.lean`, SCOPE (b): « **(b) Not here**: that every point
of `𝒜_{n+1}` (not only its centre) is in the future of some point of `𝒜_n`; the futures of a
lifted geodesic (T-bbs-ads-btz-lines) ».

**[l]** `lean-gx/GX/BBS/AdSCover.lean`, `adsCoverMap`: « `π(θ, y) = (√(1 + |y|²) cos θ, √(1 + |y|²) sin θ, y)` »;
`adsChart n = {z | (n − 1/2)π < z.angle ∧ z.angle < (n + 1/2)π}`.

**The identity [r].** Write `r = √(1 + |y|²)` and `Y(θ, y) = (1, y)/r`, a unit vector of the open
hemisphere `{Y₀ > 0}`.
- From `adsCoverMap`, `kPolar (−1) (π z) (π w) = r r′ cos Δθ − ⟨y, y′⟩`, with `Δθ = θ_w − θ_z`.
  Also `⟨Y_z, Y_w⟩ = (1 + ⟨y, y′⟩)/(r r′)`.
- The tangent part `b − P a` has ambient form `1 − P²`. So it is causal iff `|P| ≤ 1`.
- `P ≤ 1` iff `cos Δθ ≤ ⟨Y_z, Y_w⟩`, that is `d(Y_z, Y_w) ≤ Δθ` for `0 ≤ Δθ < π`.
- The future clause is `sin Δθ > 0` (`adsTime_adsCover`).
- The clause `−1 < P` is a separate condition. At `z = (0, y)`, `w = (π/2 − ε, y)` with `|y|`
  large, `d = 0` while `P ≈ −|y|²`. So the identity holds near the diagonal only, and only there
  is it used: FutPast's clauses are window clauses.

Along a causal curve of record, `θ − d(Y_{z₀}, Y)` is then non-decreasing, by the windows and the
triangle inequality on `S²`. It is strictly increasing along time-like curves. Chains compose by
the same triangle inequality. Conversely, if `d(Y_z, Y_w) < Δθ`, the curve
`u ↦ (θ_z + uΔθ, minor great arc)` is time-like, because the open hemisphere is geodesically
convex. So `I⁺(z) = {w | d(Y_z, Y_w) < Δθ}`.

**Expected finding [r].**
- At `z = p̃₀`, `d(Y₀, ·) < π/2`. So the lifted plane `θ = π/2` lies in `I⁺(p̃₀)`. By AdSCover's
  `not_mem_iUnion_adsChart_iff` it lies in no `𝒜_n`.
- Read literally, « the interior of the convex hull » leaves that plane out. So the union of
  l.473–474 misses it, and the union of l.478 misses both planes `θ = ±π/2`.
- l.488–491 does list « the space-like 2-plane between ${\mathcal A}_0$ and ${\mathcal A}_1$ » as
  its third piece. So this is an imprecision of l.473–478, not of the geodesic version.

**What would settle it.** `AdSCoverFutures.lean` compiled, containing:
- the identity;
- the monotonicity of `θ − d(Y_{z₀}, Y)`;
- `I⁺(z)` and `J⁺(z) ⊆ {≤}`;
- the description at `p̃₀`, with a point of `{θ = π/2}` exhibited in `I⁺(p̃₀)`.

### 4. Curves inside a singular ray

**[l]** `lean-gx/GX/BBS/FutPast.lean`, docstring of `GammaLinkCircle.DevData.LineClause`: « It lets
a curve cross the line, or run along it (a time-like or light-like line), but not run along a
space-like line (two points of it are never related). »

**[l]** `lean-gx/GX/BBS/FutPastConverseAll.lean`, module docstring: « a curve of record is read in
every local model (`GX.SingularChartStructure.IsIso.isCurve_model_all`) ».

**[l]** `lean-gx/GX/BBS/SingularLinesType.lean`, docstring of
`LiftedSingularHSStructure.isSingLinePointVia_ray`: « `susp*(φ)` sends it onto the singular line
of `e(𝔢(L))` ».

**Route [r].** Let `γ` be a causal curve of record of `e(Σ)` with values in the ray
`{[s, r] | r > 0}`, `s ∈ 𝒮`.
1. Near a parameter, take the canonical model `ψ = Susp.posChart φ`. It sends `[s, r]` to
   `[±p̄, r]` (`IsLiftedIso.kSusp_isIso`), so `pageA ∘ ψ = ±r` on the ray.
2. `IsIso.isCurve_model_all` makes `ψ ∘ γ` a `DevData.IsCurve` on a window.
3. Both points of a pair lie on the line, so the `LineClause` gives
   `KLe κ (kStraight κ (±r₁ p)) (kStraight κ (±r₂ p))`.
4. CTCOnlyIf's lemmas decide this. `eq_of_kle_smul` gives `r₁ = r₂` when `Q(p) > 0`.
   `fst_le_of_kle_neg`, `eq_smul_of_kle` and `kle_future_core` give the order of `r₁, r₂` when `p` is
   causal, with the sign fixed by the apex and by the time orientation of `p`.
5. `antitoneOn_of_local` makes `r ∘ γ` monotone on `[0, 1]`. A closed `γ` therefore has `r`
   constant, and so is constant.

The sign must come from `s`. A direction chosen window by window is not enough:
`t ↦ min(t, 1/3, 1 − t)` is locally monotone at every point of `[0, 1]`, closed, and not constant.

**What would settle it.** `SingularLineCurves.lean` compiled, with a time-like and a space-like
instance. Then the rays part of T-bbs-ctc-singular is assembly: `σ` is closed (DEC-272 (c)) and
non-constant by CTCOnlyIf or by this file.

### 5. The edgelessness of the closure

**[p]** l.2338–2340: « In the regular case, closed edgeless locally achronal subsets are embedded locally Lipschitz surfaces.
More precisely, in the coordinates $(z,t)$ defined in section~\ref{sub.localcoord}, they are graphs
of $1$-Lipschitz maps defined on $D$. »

**[l]** `lean-gx/GX/BBS/ClosureAchronal.lean`, SCOPE (b): « a regular achronal set accumulating
at a particle (in `e(𝔢(L))`) is not built: the library has no time function on the model. »

**[r]**
- Take `x` in the closure, on a line. Its edge condition asks that every causal curve inside a
  small `U`, from `I⁻_U(x)` to `I⁺_U(x)`, meet `closure S`.
- `pushOff` and the openness of `I^±` give some regular time-like curves between these sets
  through points of `S`, but nothing about an arbitrary curve.
- What is needed is that `closure S ∩ U` separates `I⁻_U(x)` from `I⁺_U(x)`. The paper gets it
  from the graph form. Without a time function near the line there is no graph form to state.
- PushOffLocal's coordinates `(T, ρ, φ)` are the candidate. `klt_pushGr` gives one direction of
  the comparison. The other direction, and whether the coordinates cover the de Sitter part near
  the vertex (`PushAngle.exists_pt_eq` covers only the regular points of `e(ℍ^±)`), are the open
  points of T-bbs-s6-line-time.

### 6. `bbslem:coincide` without the exponential map

**[p]** l.2611–2612: « Since there is only a finite number of singular lines
in $M$, there is a time-like geodesic segment $[y, x]$, where $y$ lies in $S$, »

**[r]** Neither the exponential map nor the finiteness of the singular lines is in the library,
and the § 6 class does not assume finiteness. The rigidity route:
- **(a)** Let `g ∈ G_κ` fix pointwise an open piece of a space-like `C¹` surface of `X_κ`. The
  piece spans a subspace of dimension at least `3`. If the dimension is exactly `3`, the subspace
  is a space-like hyperplane, and `g` is `1` or the reflection in it. The reflection reverses the
  time orientation, so `g = 1`. Hence `i₁ = i₂` near the regular points of `S`.
- **(b)** The set of points near which `i₁ = i₂` is open. It is closed at regular points, because
  two elements of `G_κ` that agree on an open set are equal. At singular points the step is
  unconfirmed. The candidates are `germ_independence_all`, or density
  (`IsParticleStructure.exists_notMem_sing`) with continuity into a Hausdorff `N`.
- **(c)** Every component of `M` meets `S`, through an inextensible causal curve.

**What would settle it.** A closer's confirmation of (b) at a singular point, or a counterexample.

### 7. What would settle this entry

- § 1: `CauchyConvex.lean` compiled, with both forms and the flat-sheet instance.
- § 2: `RestrictOpen.lean`, with the slab Cauchy embedding not onto.
- § 3: `AdSCoverFutures.lean`, and the finding on l.473–478 recorded or refuted.
- § 4: `SingularLineCurves.lean`.
- § 5: a local time function near a time-like line, or a counterexample to the coverage.
- § 6: (b) at a singular point.

## N18 (2026-11-29) — after `AdSCoverFutures`, `SingularLineCurves` and `CauchyConvex`: the extended closed curves of `bbslem:CTC` need a closed radius; the domain between a lifted geodesic and its conjugate; `bbscor:bordgh` is not a property of every causally convex open set; `bbslem:coincide` at a singular point by the connectedness of the regular part

*The planner's entry, for roadmap targets T-bbs-ctc-singular (made ready, rays part),
T-bbs-ads-btz-domain (made ready), T-bbs-ctc-vertex and T-bbs-s6-bordgh (new, planned), and the
refinement of T-bbs-s6-coincide. **[l]** is a verbatim quote of a strict lean-gx declaration or
docstring at the hub's `HEAD` (fa39dd48), with its file. **[p]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[d]** is a verbatim quote of
`registers/DECISIONS.md`. **[r]** is the planner's reasoning, checked against the declarations
it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** Under DEC-272 (c) an extended *closed* causal curve of `Σ` must carry a closed radius
  (`r 0 = r 1`). With a free radius every `Σ` with a regular hyperbolic point would have one
  **[r]**. With it, the rays part of `bbslem:CTC` is assembly on `SingularLineCurves` **[r]**.
- **§ 2.** For the instance geodesic `c̃ = adsInstLift`, `E(c̃) = {0 < θ < π, |y₂| < r sin θ}`.
  Its three printed pieces (l.488–491) come out exactly, the lifted plane included **[r]**.
- **§ 3.** The printed proof of `bbscor:bordgh` calls it « a general property of causally convex
  open subsets ». The frontier covering fails for a Minkowski diamond. It holds once `i(M)`
  contains a Cauchy surface of `M′`, and the rest of the corollary is order-theoretic **[r]**.
- **§ 4.** The closedness step (b) of N17 § 6 at a singular point reduces to the connectedness of
  the regular part of small neighbourhoods **[r]**.
- **The question of l.473–478.** No ledger label covers it: the passage lies in
  `\subsection{…}\label{sub:backgroundads}` (l.379) before the first labelled environment after
  it, `bbsprop:classising` (l.531). The nearest labelled row using such a domain is
  `bbsrem:open_domain_intersection_future` (l.1379), and it is about `E(c)` for a geodesic `c`,
  not `E(p)`.

### 1. The extended closed curves of `bbslem:CTC`

**[d]** DEC-272 (c): « an extended causal curve of Σ through singular points is one with some
continuous positive radius r along σ such that [σ, r] is a FutPast KLe curve, the paper's
« projected along the radial directions » (l.1097), fEps its instance off 𝒮 ».

**[p]** l.1096–1099: « Conversely, if $e(\Sigma)$ has a CCC, it can be projected along the radial
directions on a surface corresponding to a fixed value of $t$, keeping it causal, as can be seen
from the explicit form of the metric on $e(\Sigma)$ above. It follows that, when $e(\Sigma)$ has a
CCC, $\Sigma$ also has one. »

**[l]** `lean-gx/GX/BBS/SingularLineCurves.lean`, docstring of `not_isClosedCurve_ray`: « **No
closed causal curve inside one singular ray** (CTCVertex's `IsClosedCurve`: closed, not
constant). »

**[l]** `lean-gx/GX/BBS/CTCOnlyIf.lean`, docstring of `exists_timelike_not_hasRegCCC`:
« **Instance: a time-like line** (every `κ`): `e(𝔢(L))`, `L` time-like, has no closed causal
curve in its regular part (its de Sitter part has none, `hasCCC_iff_misner`). »

**A free radius is too wide [r].**
- DEC-272 (c) defines the extended causal curves. It does not say what an extended *closed*
  causal curve is.
- Take `σ` closed only, with `r` free. Let `σ` be a small loop at regular points of the
  hyperbolic disc `ℍ⁺` of `Σ` around an apex.
- Over `ℍ⁺` the suspension is the future of the vertex. A curve `[σ, r]` there is future
  time-like as soon as `r` increases fast enough against the hyperbolic speed of `σ`.
- Then `[σ, r]` is a FutPast causal curve with `σ` closed and not constant, and it is not closed.
- This happens at `Σ = 𝔢(L)` with `L` time-like, whose de Sitter part has no closed causal curve
  (`GammaLinkCircle.DevData.not_hasCCC_of_timelike`, HSCausal). So under the free reading the
  extended notion would not restrict to `HasCCC` on `Σ ∖ 𝒮`.
- Recommended reading (definitional, DEC-213; an amendment of DEC-272 (c) for the master to
  record): an extended closed causal curve is a closed non-constant `σ` with a radius `r`,
  `r 0 = r 1`, such that `[σ, r]` is a FutPast `KLe` curve. Equivalently, `[σ, r]` is a closed
  causal curve of `e(Σ)` avoiding the vertex.

**The assembly [r]** (file `CTCSingular.lean`).
1. *The regular case.* Take `σ` valued in `Σ ∖ 𝒮`.
   - `[σ, r]` meets no point of `kSuspStructure_sing` (SingularAdS: `Susp.O ∪ Susp.mk '' (B.sing ×ˢ univ)`, by `rfl`).
   - It is closed, and non-constant because `σ` is. So it gives `HasRegCCC`, and
     `bbslem_CTC_onlyIf_reg` gives `HasCCC`.
   - Conversely `fEps 1 ∘ γ` is such a curve (`isClosedCurve_fEps`, `fEps_notMem_sing`).
2. *Off the vertex.* Let `Γ` be a closed causal curve of record avoiding `Susp.O`. Put
   `σ = Susp.dir ∘ Γ` (continuous where `r > 0`, `continuousAt_dir`) and `r = Γ.r`
   (`Susp.continuous_r`), so that `Γ = [σ, r]` (`mk_dir_r`).
   - If `Γ` meets no ray over `𝒮`, then 1 applies.
   - Otherwise a constant `σ ≡ σ₀` has `σ₀ ∈ 𝒮`, and `Γ` lies in `suspCone {σ₀}`, against
     `not_isClosedCurve_ray`. So `σ` is not constant.
3. *The « if ».* The curve `[σ, r]` itself is the closed causal curve.
4. *Through interactions.* `IsCurveV.isCurve` transfers the result to `IsClosedCurveV`.

What the closer should disclose: `σ` is not shown to avoid `ℍ^±` at its singular points. The
trapping argument `false_of_cone` needs regular cone charts along the whole curve.

**What would settle § 1.** `CTCSingular.lean` compiled with 1–4, and an instance: a curve through
a ray over a space-like or light-like apex, or the non-existence statement at a Misner line.

### 2. The domain between `c̃` and `c̃₊`

**[p]** l.487–491: « The intersection between the future of $c$ and the past of $c_+$ is the union of:
\begin{itemize}
\item a wedge between two light-like half-planes both containing $c$ in their boundary,
\item a wedge between two light-like half-planes both containing $c_+$ in their boundary,
\item the space-like 2-plane between ${\mathcal A}_0$ and ${\mathcal A}_1$. »

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean`, SCOPE (d): « **(d) Not here.** The futures of a lifted
space-like geodesic `c̃` (l.488–491; T-bbs-ads-btz-lines) and the domain of T-bbs-ads-btz-domain. »

**[l]** `lean-gx/GX/BBS/AdSConjugate.lean`, docstring of `adsInstLift`: « The lift in `𝒜₀` of the
branch `a > 0` of `c = X ∩ span(p₀, (0, (0, e₁)))`. »

**Computation [r].** By `adsInst_conjugate`, `c̃ = {(0, b e₀) | b ∈ ℝ}` and
`c̃₊ = adsNegLift '' c̃ = {(π, b e₀)}`. Write `w = (θ, y)` and `r = √(1 + |y|²)`.
- *The distance to the geodesic.* By `cos_adsSphDist`,
  `cos d(Y_{(0, b e₀)}, Y_w) = (1 + b y₁)/(√(1 + b²) r)`.
  - By Cauchy–Schwarz this is at most `√(1 + y₁²)/r`, with equality at `b = y₁`.
  - So the distance `δ(w)` from `Y_w` to the half great circle of `c` is attained, and
    `sin δ = |y₂|/r < 1`.
- *The future and the past.* By `adsCoverCausality_lt_iff_adsSphDist` at `U = ⊤`:
  - `w ∈ I⁺(c̃) ↔ δ(w) < θ ↔ 0 < θ ∧ (π/2 ≤ θ ∨ |y₂| < r sin θ)`;
  - `w ∈ I⁻(c̃₊) ↔ δ(w) < π − θ`.
- *The domain.* `E(c̃) = {0 < θ < π ∧ |y₂| < r sin θ}`. In the ambient coordinates
  `π w = (r cos θ, r sin θ, y)`, this is `{|y₂| < t}` over the slab `0 < θ < π`.
- *The pieces.*
  - `E ∩ 𝒜₀ = {x₀ > 0, |y₂| < t}`. This is the wedge between the half-planes `t = ±y₂`. Their
    normals `(0, 1, 0, ∓1)` are light-like, and both half-planes contain `c` (`t = y₂ = 0`).
  - `E ∩ 𝒜₁` is the same wedge over `x₀ < 0`, around `c₊`.
  - `E ∩ {θ = π/2}` is the whole lifted plane, since `r > |y₂|`.
  - Nothing else: `0 < θ < π` lies in `𝒜₀ ∪ {θ = π/2} ∪ 𝒜₁`.

So l.488–491 is exact as printed, unlike l.473–478: there the plane is listed. The general `c`
reduces to `adsInstLift` only by an isometry of `G₋₁` carrying `(p, c)` to `(p₀, adsInstLift)`,
which the library does not provide (AdSConjugate SCOPE (d)). The instance is the normalisation
of record, as in AdSCoverFutures.

**What would settle § 2.** `AdSDomainGeodesic.lean` compiled with the domain, the three pieces and
an instance on the boundary (`(π/4, (0, 1))`: `r sin θ = 1 = y₂`, not in `E`).

### 3. `bbscor:bordgh`

**[p]** l.2637–2639: « The boundary of the image of a Cauchy embedding $i: M \to M'$
is the union of two closed edgeless achronal subsets $S^+$, $S^-$ of $M'$,
and $i(M)$ is the intersection between the past of $S^+$ and the future of $S^-$. »

**[p]** l.2645–2646: « This is a general property of causally convex open subsets: $S^+$ (resp.
$S^-$) is the set of elements in the boundary of $i(M)$ whose past (resp. future) intersects
$i(M)$. The proof is straightforward and left to the reader. »

**A causally convex open set where it fails [r].** In Minkowski `2+1`, take
`U = I⁺(p) ∩ I⁻(q)`, with `p = (−1, 0)` and `q = (1, 0)`.
- `U` is open and causally convex.
- Take `x = (0, (1, 0))` on its rim. It lies on the light cones of `p` and of `q`.
- `u ≪ x` with `u ∈ U` would give `p ≪ x`, so `I⁻(x) ∩ U = ∅`. Likewise `I⁺(x) ∩ U = ∅`.
- So `x ∈ ∂U` lies in neither `S⁺` nor `S⁻`.

The corollary itself is not refuted. The diamond is not the image of a Cauchy embedding into
Minkowski space: it contains no Cauchy surface of it. What fails is the « general property »
of the proof.

**Route for a Cauchy image [r].** Let `U = i(M)` and `x ∈ ∂U`.
1. `S⁺ ∩ S⁻ = ∅`: `u ≪ x ≪ u′` with `u, u′ ∈ U` would put `x` in `U`
   (`causallyConvexIn_range`).
2. *Achronal.* Suppose `x ≪ x′` in `S⁺`. Then `I⁺(x) ∩ U = ∅` by 1. But `I⁺(x)` is an open
   neighbourhood of `x′ ∈ closure U` (`isOpen_lt_right`), so it meets `U`.
3. *Edgeless.* Let `u ∈ U` with `u ≪ x`, and take a neighbourhood `V ⊆ I⁺(u)` of `x`.
   - `y ≪ x` in `V` gives `y ∈ U`: `I⁺(y)` meets `U` near `x`, and `u ≪ y`, so convexity applies.
   - `z ≫ x` gives `z ∉ closure U`.
   - A curve from `y` to `z` inside `V` therefore has a first frontier point. It lies in
     `I⁺(u)`, so in `S⁺`.

   No local time function is needed, unlike the closure lemma of N17 § 5.
4. *Closed.* `S⁺ = ∂U ∩ I⁺(U)` is relatively open in `∂U`, and so is `S⁻`. Given 5, they
   partition `∂U`, so each is closed.
5. *The covering, the one step to confirm.* An inextensible causal curve through `x` meets
   `i(S)` at some `y ≠ x`, so `y ≤ x` or `x ≤ y`. To get `u ≪ x` with `u ∈ U` one needs a
   push-up `u ≪ y ≤ x ⇒ u ≪ x`. lean-causal's `Causality` has no such axiom. Only
   `lt_of_lt_of_le_of_cover` (ArcConnected) and `lt_of_lt_of_le_of_not_mem` (SingularFlat) hold,
   under hypotheses.
6. `U = I⁻(S⁺) ∩ I⁺(S⁻)` needs the same push-up, and a reading when `S^±` is empty (the
   printed « Each of $S^+$, $S^-$ might be empty », l.2642). The reading of record has to be fixed
   there.

**What would settle § 3.** The push-up for the § 6 class (from `pushOff` and the stable class), or
a counterexample at a singular line. Then `BordGH.lean` on the slab of T-bbs-s6-restrict.

### 4. `bbslem:coincide`, step (b) at a singular point

**[p]** l.2611–2612: « Since there is only a finite number of singular lines
in $M$, there is a time-like geodesic segment $[y, x]$, where $y$ lies in $S$, »

**[l]** `lean-gx/GX/BBS/PushOff.lean`, module docstring: « **Density** (§ 2)
`…IsParticleStructure.exists_notMem_sing`: every non-empty open set meets the regular part (`exists_reg_page` read through a vertex model). »

**[r]** Let `W` be the interior of `{i₁ = i₂}`.
- *Regular points.* `W ∩ M*` is open, and closed in `M*`. At `x ∈ closure W ∩ M*`, `i₁ x = i₂ x`
  by continuity into a Hausdorff `N`. Both maps are then read near `x` by elements of `G_κ` that
  agree on an open set, so they are equal.
- *A singular point.* Let `x ∈ closure W` be singular, and let `V` be a neighbourhood of `x` such
  that `V ∖ sing` is connected.
  - `W ∩ V ∖ sing` is non-empty by density, and clopen in `V ∖ sing` by the regular case.
  - So `i₁ = i₂` on `V ∖ sing`, and on `V` by density and continuity. Hence `x ∈ W`.
- *Where `V` comes from.* In a line model `e(𝔢(L))`, near a point of the line,
  `V ∖ sing` is a product of an open piece of `𝔢(L) ∖ 𝒮` with an interval of radii, connected when that piece is.
  No declaration of the library states it.

**What would settle § 4.** A lemma « every singular point of a particle structure has arbitrarily
small neighbourhoods with connected regular part ». Then step (b) holds and T-bbs-s6-coincide is
ready on T-bbs-s6-restrict.

### 5. What would settle this entry

- § 1: `CTCSingular.lean`.
- § 2: `AdSDomainGeodesic.lean`.
- § 3: the push-up for the § 6 class, or a counterexample.
- § 4: the connectedness of the regular part of small neighbourhoods of a singular point.

## N19 (2026-12-04) — after `CTCSingular`, `RestrictOpen` and `AdSDomainGeodesic`: the push-up of `bbscor:bordgh` is a carried hypothesis that lean-causal already names; the domain clause of `bbscor:bordgh` in a one-sided form; the connectedness of the regular part near a line point from `isConnected_suspCone_ball`; step (a) of `bbslem:coincide` by a determinant

*The planner's entry, for roadmap targets T-bbs-s6-bordgh (made ready), T-bbs-s6-regconnected and
T-bbs-s6-surface-rigidity (new, ready), T-bbs-s6-pushup (new, planned), and the refinement of
T-bbs-s6-coincide. **[l]** is a verbatim quote of a strict declaration or docstring of lean-causal
or lean-gx at the hub's `HEAD` (6de176b2), with its file. **[p]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** Step 5 of N18 § 3 (the push-up `u ≪ y ≤ x ⇒ u ≪ x`) is not an axiom of `Causality`,
  but lean-causal names it (`PushUp`, `LocallyPushUp`) and reduces it to local push-up on a cover
  under causal arc-connectedness, which every chain Causality of a singular κ-structure has.
  `bbscor:bordgh` is therefore closable now with `D.LocallyPushUp` carried, as DEC-274 (a)
  carries causality for `bbslem:causalconvex` **[r]**. Whether the § 6 class has it is T-bbs-s6-pushup.
- **§ 2.** The printed equality `i(M) = I⁻(S⁺) ∩ I⁺(S⁻)` is read as one inclusion that always
  holds and two one-sided inclusions; the equality follows when every point of `i(M)` has a future
  and a past leaving `i(M)` **[r]**.
- **§ 3.** Near a singular-line point read at the vertex, `ball ε ∖ sing` is
  `suspCone (poles)ᶜ ∩ ball ε`, connected by a declaration already in FutPastLine **[r]**.
- **§ 4.** An element of `G_κ` fixing a space-like `C¹` surface piece is `1` at every `κ`, by a
  determinant argument, with no use of time orientation **[r]**.

### 1. The push-up step of `bbscor:bordgh`

**[l]** `lean-causal/Causal/Properties.lean`, docstring of `PushUp`: « `defi:pushup`. "`M` has the
*push-up property* if for every open subset `U` of `M` and every `x ∈ U`,
`J^±_U(I^±_U(x)) ⊂ I^±_U(x)` and `I^±_U(J^±_U(x)) ⊂ I^±_U(x)`." »

**[l]** `lean-causal/Causal/ArcConnected.lean`, docstring of `lt_of_lt_of_le_of_cover`:
« `lem:pushup_local`, the one-step claim followed by concatenation, for the first form of
push-up: `y ≪ z` and `z ≤ x` imply `y ≪ x`. »

**[l]** `lean-causal/Causal/LocateExtension.lean`, docstring of `CausallyArcConnected.mem_Zplus_iff`:
« `rem:absolutely_minimal_topological_spacetime` without separation, under causal
arc-connectedness: `p ∈ Z⁺(M)` iff `I⁺(p) ≠ ∅`. »

**[l]** `lean-causal/Causal/CurvesExtendSecondCountable.lean`, docstring of
`IsCauchySurfaceOn.mem_Jplus_union_Jminus`: « **A Cauchy surface splits its open set**, on a T1,
second countable space: every point of `W` is in `J⁺(S, W) ∪ J⁻(S, W)`. »

**[l]** `lean-gx/GX/BBS/CauchyConvex.lean`, docstring of `causallyArcConnected`: « **The chain
Causality of a singular κ-structure is causally arc-connected** »

**The covering step [r].** Let `U = range i`, `x ∈ ∂U`. Then `x ∉ U` (`U` open).
1. `D.IsCauchySurface (i '' S)` is the last conjunct of the third clause of
   `IsCauchyEmbeddingFor`. By `mem_Jplus_union_Jminus` at `W = ⊤`, some `y ∈ i(S)` has
   `y ≤ x` or `x ≤ y`. Since `y ∈ U`, `y ≠ x`.
2. Say `y ≤ x`. If `I⁻(y) ≠ ∅`, then `y ∈ Z⁻` (`mem_Zminus_iff`), and `U` being a neighbourhood
   of `y` gives `u ∈ U` with `u ≪ y`.
3. With `D.LocallyPushUp`, `lt_of_lt_of_le_of_cover` (the cover: the push-up neighbourhoods; the
   arc-connectedness: `causallyArcConnected`) gives `u ≪ x`, so `x ∈ S⁺`. The case `x ≤ y` is the
   dual (`dual_locallyPushUp`, `dual_causallyArcConnectedOn`).

So the hypotheses of record are `D.LocallyPushUp` and `i '' S ⊆ D.Zminus ∩ D.Zplus`. Both hold at
the slab of T-bbs-s6-restrict, whose target causality is Minkowski's (`sheetCausality_eq_minkowski`,
`minkowski_pushUp`, `PushUp.locallyPushUp`). The other steps of N18 § 3 need neither.

**Is `LocallyPushUp` true for the § 6 class? [r]** Nothing in the library refutes it, and the
template that proved `e0_pushUp` for the BTZ model 𝔼₀ (`pushUpOn_of_chartIso`, GX.BTZ.LocalModel)
applies chart by chart. Two steps are not stated: push-up in a regular chart onto a piece of
`X_{−1}` (convexity of the piece matters), and push-up at a time-like line point. That is
T-bbs-s6-pushup; `bbscor:bordgh` closes relative to it.

### 2. The domain clause

**[p]** l.2637–2639: « The boundary of the image of a Cauchy embedding $i: M \to M'$
is the union of two closed edgeless achronal subsets $S^+$, $S^-$ of $M'$,
and $i(M)$ is the intersection between the past of $S^+$ and the future of $S^-$. »

**[p]** l.2642: « Each of $S^+$, $S^-$ might be empty, and is not necessarily connected. »

**[r]** Write `I^∓` for the chronological past and future of a set (lean-causal's `Iminus`, `Iplus`).
- *Always.* `I⁻(S⁺) ∩ I⁺(S⁻) ⊆ U`. If `x ≪ s⁺` and `s⁻ ≪ x` with `s^± ∈ closure U`, the open
  sets `I⁺(x)` and `I⁻(x)` meet `U`, and causal convexity (`causallyConvexIn_range`) puts `x` in `U`.
- *One-sided.* `U ∩ I⁻(Uᶜ) ⊆ I⁻(S⁺)`. Let `u ≪ z` with `u ∈ U` and `z ∉ U`. A chronal curve
  from `u` to `z` (arc-connectedness) has a first point `b ∉ U`. Then `b ∈ ∂U`, and `u ≪ b`
  (lean-causal's `ChronalCurveOn.exists_firstExit` pattern), so `b ∈ S⁺` and `u ≪ b`. The past
  form is dual.
- *The printed equality* follows for a `U` every point of which has its chronological future and
  past leaving `U`.
- When `S⁺ = ∅`, the one-sided inclusion says that no chronological future leaves `U`. This is the
  case l.2642 allows, and the printed equality would then make `U` empty. Reading « the past of »
  as `I⁻` (not `J⁻`) is the choice under which `U` open is consistent.
- Recommended reading (DEC-213 generalisation; for the master to record): the three inclusions
  are the statement of record, and the printed equality is a corollary under its hypothesis.

### 3. The regular part near a line point

**[l]** `lean-gx/GX/BBS/FutPast.lean`: `theorem sing_eq (κ : ℝ) : (Δ.liftedSusp.kSuspStructure κ).sing =
    Susp.O ∪ Susp.mk '' (BiSusp.poles L ×ˢ univ) := rfl`

**[l]** `lean-gx/GX/BBS/FutPastLine.lean`: `theorem isConnected_suspCone_ball {H : Set S} (hH : IsConnected H) {ε : ℝ≥0} (hε : 0 < ε) :
    IsConnected (suspCone H ∩ Susp.ball ε : Set (Susp S))`

**[l]** `lean-gx/GX/Singular/Suspension.lean`: `theorem exists_ball_subset_of_isOpen {t : Set (Susp S)} (ht : IsOpen t) {x : Susp S}
    (hx : x ∈ O) (hxt : x ∈ t) : ∃ ε > 0, ball ε ⊆ t`

**[r]**
- `Susp.ball ε ∖ sing = suspCone (poles)ᶜ ∩ Susp.ball ε`: the vertex and the rays over the
  poles are removed.
- `(poles)ᶜ` is the image of `L × (0, π)` under `BiSusp.mk`, so it is connected because `L` is a
  circle (`IsCircle L := Nonempty (L ≃ₜ Circle)`, RP1Circles).
- The balls form a basis at the vertex (`exists_ball_subset_of_isOpen`, no compactness).
- `IsIso`'s first clause (SingularAdS: `∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing`) carries
  the singular set back through `φ`.

So every point read at the vertex of some `e(𝔢(L))` has arbitrarily small open neighbourhoods
whose regular part is connected and non-empty. This holds for every link type and every `κ`.
`IsParticleStructure` supplies such a reading at every singular point. That settles N18 § 4.

### 4. Step (a) of `bbslem:coincide`

**[p]** l.2605–2608: « If $x'$, $y'$ are points in $M'$ sufficiently near to $S'$, say, in the
future of $S'$, then they are equal if and only if the intersections $I^-(x') \cap S'$ and
$I^-(y') \cap S'$ are equal. Apply this observation to $i_1(x)$, $i_2(x)$ for $x$ near $S$: we
obtain that $i_1$, $i_2$ coincide in a neighborhood of $S$. »

**[l]** `lean-gx/GX/BBS/KappaModel.lean`, `kGroup`: `carrier := {g | (∀ p, kForm κ (g p) = kForm κ p) ∧
    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → kMetric κ (g v) = kMetric κ v) ∧
    LinearMap.det (g : KAmb d →ₗ[ℝ] KAmb d) = 1 ∧ …`

**[r]** The route replaces the printed observation, which needs a local Cauchy-development
argument near `S′`, by linear algebra.
1. Let `f : D → X_κ` be `C¹` with a space-like differential at `d₀`, and `p = f d₀`.
   - `W = span f(D)` contains `p` and the 2-plane `T = im fderiv f d₀ ⊆ p^⊥`.
   - `p ∉ p^⊥`, since `kPolar κ p p = 1`. So `dim W ≥ 3`.
2. If `g ∈ G_κ` fixes `f(D)`, then `g = id` on `W`.
   - If `dim W = 4`, then `g = 1`.
   - Otherwise take `n ∉ W`. Then `g n = λ n + w` with `w ∈ W`, and `det g = λ`, so `λ = 1`.
3. `w = 0`.
   - *κ ≠ 0.* `W` is non-degenerate: `p` is a unit vector orthogonal to `T`, and `kForm κ`
     restricted to `T` is `κ · kMetric κ`, which is definite. Take `n ∈ W^⊥`. Then `g`
     preserves `kPolar κ` (`kPolar_map`), so `w ∈ W ∩ W^⊥ = 0`.
   - *κ = 0.* `T ⊆ {v₀ = 0}`. Take `n` with `n₀ = 0`, Minkowski-orthogonal to `T`.
     - `kForm 0` gives `w₀ = 0`, so `w ∈ T`.
     - The metric clause at `p` gives `minkB w t = 0` for every `t ∈ T`, so `w = 0` because `T`
       is space-like.
4. The future-preservation clause of `kGroup` is not used.
5. A 1-dimensional fixed set does not suffice: a spatial rotation about `p₀` in `kGroup 0 2` fixes
   a time-like line pointwise.

With `IsSpacelikeC1` (Achronal) as the source of `f`, two isometric embeddings agreeing on a
space-like surface agree near each regular point of it. The closedness steps of N17 § 6 (b)
(`kGroup_eq_of_eqOn`, and § 3 above at singular points) and step (c) (`mem_Jplus_union_Jminus`
and a connected causal curve) then assemble `bbslem:coincide`.

### 5. What would settle this entry

- § 1–2: `BordGH.lean` compiled, with the slab instance. Then `LocallyPushUp` for the § 6 class
  (T-bbs-s6-pushup), or a line point where it fails.
- § 3: `RegConnected.lean`.
- § 4: `SurfaceRigidity.lean`, with the κ = 0 identity instance.
- Then `Coincide.lean`.

## N20 (2026-12-04) — after `RegConnected`, `SurfaceRigidity` and `BordGH`: `bbslem:coincide` assembled against the strict names, with two steps the earlier routes left implicit; ũAdS₃ is a static spacetime over the gnomonic hemisphere, which gives push-up at regular points; what push-up still needs at a line point

*The planner's entry, for roadmap targets T-bbs-s6-coincide (made ready), T-bbs-ads-cover-static
(new, ready), T-bbs-s6-pushup-regular (new, planned) and the re-scoping of T-bbs-s6-pushup.
**[l]** is a verbatim quote of a strict declaration or docstring of lean-causal or lean-gx at the
hub's `HEAD` (a478718d), with its file. **[p]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** `bbslem:coincide` holds in a factorised form, for any two isometric embeddings that
  agree on a Cauchy surface of the source. The target's Cauchy clause is not needed. The earlier
  routes (N17 § 6, N18 § 4, N19 § 4) left two steps implicit. The first is open-set rigidity at
  an arbitrary point of `X_κ`; `kGroup_eq_of_eqOn` covers only `{x₀ > −1}`. The second is that a
  Cauchy surface has regular points near each of its singular points, which comes from
  edgelessness and push-off **[r]**.
- **§ 2.** The relations of `ũAdS₃` are those of lean-causal's static spacetime over the open
  hemisphere, read in the gnomonic coordinate. Static spacetimes have push-up in every open set, so
  `ũAdS₃` has it, and so has every regular chart of a singular AdS structure **[r]**.
- **§ 3.** At a time-like line point no route to `PushUpOn` is written. Three statements are
  missing **[r]**.

### 1. `bbslem:coincide`

**[p]** l.2600–2601: « Let $i_1: (M, S) \to (M', S')$, $i_2: (M, S) \to (M', S')$ two Cauchy
embeddings into the same marked globally hyperbolic singular AdS spacetime $(M', S')$. Assume that
$i_1$ and $i_2$ coincide on $S$. Then, they coincide on the entire $M$. »

**[p]** l.2610–2613: « Let now $x$ be any point in $M$. Since there is only a finite number of
singular lines in $M$, there is a time-like geodesic segment $[y, x]$, where $y$ lies in $S$, and
such that $[y, x[$ is contained in $M^\ast$ ($x$ may be singular). »

**[l]** `lean-gx/GX/BBS/VertexGermRigidity.lean`, docstring of `kGroup_eq_of_eqOn`: « **Rigidity
of `G_κ` on `X_κ`**: two elements agreeing on an open set of `X_κ` meeting `E_κ(p₀) = {x₀ > −1}`
are equal. »

**[l]** `lean-gx/GX/BBS/SurfaceRigidity.lean`, docstring of `kGroup_eq_one_of_eventuallyEq`:
« **An element of `G_κ` fixing pointwise, near `u₀`, the image of a map into `X_κ` whose
differential at `u₀` has rank `≥ d` is `1`.** »

**[l]** `lean-gx/GX/BBS/Achronal.lean`, docstring of `IsEdgeCond`: « **The edge condition at `x`
in `U`**: every curve of `Γc` in `U` from the `Γp`-past of `x` in `U` to its `Γp`-future in `U`
meets `S`. »

**[l]** `lean-gx/GX/BBS/PushOff.lean`, docstring of `IsPushNbhd`: « **A push-off neighbourhood of
`z` in `U`** (N15 § 1, step A): an open `V ∋ z` inside `U`, regular if `z` is, with open local
future and past at `z` if `z` is singular, such that every regular point of the local past of `z`
in `V` (or `z` itself) is joined to every regular point of the local future (or `z`), not both
equal to `z`, by a regular time-like curve inside `U`. »

**[l]** `lean-causal/Causal/CauchySeparation.lean`, docstring of
`IsCauchySurface.cover_of_t1_secondCountable`: « Step (1): in a T1, second countable space, every
point lies on an inextensible causal curve (the constant one, extended), which meets a Cauchy
surface `S` at a point comparable with it, so `M = J⁺(S) ∪ J⁻(S)`. »

**[r]** The statement of record: `κ = −1`, `A.IsParticleStructure`, `M` T1 and second countable
(DEC-274 (a)'s convention), `N` Hausdorff, `i₁`, `i₂` isometric embeddings with
`A.IsCauchySurfaceFor C S` and `EqOn i₁ i₂ S`; then `i₁ = i₂`. Let `W = interior {i₁ = i₂}`.

1. *Open-set rigidity.* If `g ∈ kGroup κ 2` fixes a non-empty open `O ⊆ X_κ`, take `q ∈ O` and
   `f(u) = (q + u)/√(kForm κ (q + u))` on `q^⊥ = {kPolar κ q u = 0}`, near `u = 0`. Then `f` is
   differentiable with values in `X_κ`, its differential at `0` is the inclusion of `q^⊥` (rank 3),
   and `g ∘ f = f` near `0`, so `g = 1` by `kGroup_eq_one_of_eventuallyEq`. The condition
   `x₀ > −1` of `kGroup_eq_of_eqOn` is not needed.
2. *Regular points of `S` near a singular one.* Let `s ∈ S ∩ sing` and `O ∋ s` open. The edge
   clause of `IsSpacelikeSurface` gives `U` with the edge condition at `s`, the past and future for
   `IsCurve (KLt κ)` and the joining curves `IsCurve (KLe κ)`. `exists_isPushNbhd` in
   `O ∩ interior U` gives `V`. At the singular `s`, `PastIn V s` and `FutIn V s` are open and
   non-empty (`futIn_ball_eq_all`, the cones over `ℍ^∓` in a small ball), so they hold regular
   points `a`, `b` (`exists_notMem_sing`). The regular time-like curve of `IsPushNbhd` from `a` to
   `b` lies in `O ∩ U` and is causal, so the edge condition puts one of its points in `S`. That
   point is regular and in `O`.
3. *`W` is clopen and contains `S`.* `S ∖ sing ⊆ W` is `eventuallyEq_of_eqOn_spacelikeC1` on
   `T = S ∩ singᶜ`.
   - At a regular `x ∈ closure W`, `i₁ x = i₂ x` (continuity, `N` Hausdorff). In one chart of `A`
     at `x` and one of `B` at `i₁ x`, the readings `g₁`, `g₂` agree on the open image of `W`, so
     `g₁ = g₂` by step 1 and `x ∈ W`.
   - At a singular `x ∈ closure W`, `exists_isConnected_reg_nhds` gives `V` with `V ∖ sing`
     connected. `W ∩ (V ∖ sing)` is non-empty (density) and clopen in `V ∖ sing` (the regular
     case), so `i₁ = i₂` on `V ∖ sing`, and on `V` by density and continuity.
   - With step 2, `S ⊆ closure (S ∖ sing) ⊆ W`.
4. *Every point.* `x ∈ J⁺(S) ∪ J⁻(S)` by `cover_of_t1_secondCountable`. A causal curve from a
   point of `S` to `x` (`causallyArcConnected`) has a connected image meeting `W`, so `x ∈ W`.

The paper's « finite number of singular lines » and exponential map are replaced by steps 2–3.
The target's Cauchy clause and its global hyperbolicity are not used. So the factorised form is
stronger than printed, and `bbslem:coincide` is its corollary. The paper's `x ∈ M` is any point:
step 4 needs `M = J⁺(S) ∪ J⁻(S)`, hence second countability. A delegated DEC row is to record
that reading (the report).

### 2. `ũAdS₃` as a static spacetime

**[p]** l.446–448: « One needs also to consider the universal covering $\uAdS_3$. It is
conformally isometric to $\D^2 \times \R$ equipped with the metric $ds^2_0 - dt^2$. »

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean`, docstring of `kle_adsCover_iff`: « **The causal
relation near the diagonal, through the hemisphere**: for `−1 < ⟨π z, π w⟩` and
`0 ≤ θ_w − θ_z < π`, `KLe (−1) (π z) (π w)` iff `d(Y_z, Y_w) ≤ θ_w − θ_z`. »

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean`, docstring of `adsSphDist_adsFutCurve_add`: « **The
distances add up along the great arc**: for `0 ≤ u₁ ≤ u₂`,
`d(Y_z, Y(u₂)) = d(Y_z, Y(u₁)) + d(Y(u₁), Y(u₂))`. »

**[l]** `lean-causal/Causal/Static.lean`, module docstring: « Push-up in every open set (`pushUp`):
a chronological curve followed by a causal one is re-timed inside a tube of the open set
(`staticLt_of_staticLt_of_staticLe`). »

**[l]** `lean-causal/Causal/Flat/IsomCausal.lean`, docstring of `eq_of_agree_on_basis`: « **Two
causalities absolutely minimal on every open set, which agree on every member of a basis of the
topology, are equal.** »

**[r]**
- Give `ℝ²` (the gnomonic coordinate `y` of `AdSCover 2`) the distance `adsSphDist`, the angle
  between `Y_y = (1, y)/√(1 + |y|²)` and `Y_{y′}`. This is the round metric of the open
  hemisphere. Its topology is the Euclidean one, and it is a geodesic space: the great arc is the
  gnomonic segment, and `adsSphDist_adsFutCurve_add` makes the distance additive along it, so the
  arc-length reparametrisation is a constant-speed geodesic.
- On `(a, b) × K`, with `K` open and Euclidean-convex in `y`, both causalities have explicit
  relations, `d ≤ Δθ` and `d < Δθ`. On the `ũAdS₃` side, the converse half
  (`adsSphDist_le_of_adsCoverCausality_le`) holds in every `U`, and the direct half needs only
  `adsFutCurve z w` inside `U`, which `(a, b) × K` contains. On the static side, the geodesic is
  that same segment.
- Geodesic balls of the hemisphere are convex in `y`: `d(Y_c, Y_y) < ρ` reads
  `√(1 + |y|²) < (1 + ⟨c, y⟩)/(cos ρ · √(1 + |c|²))`, a convex function below an affine one. So
  the sets `(a, b) × K` form a basis.
- Both causalities are absolutely minimal, so `eq_of_agree_on_basis` identifies them. Then
  `adsCoverCausality` has `PushUp`.
- At a regular point of any singular AdS structure, a chart lifted to `ũAdS₃` by a local section
  of the covering is a chart isomorphism, and `pushUpOn_of_chartIso` gives `PushUpOn` on its
  source. For targets without particles, this removes the push-up hypothesis of `bbscor:bordgh`.

### 3. Push-up at a line point: what is missing

**[l]** `lean-causal/Causal/ArcConnected.lean`, `PushUpOn`: `∀ U : Opens M, U ≤ W → ∀ ⦃x y z : M⦄,
    (C.lt U x y → C.le U y z → C.lt U x z) ∧ (C.le U x y → C.lt U y z → C.lt U x z)`

**[l]** `lean-causal/Causal/DeuxPushup.lean`, docstring of
`pushUpOn_of_causallyPlainOn_of_absolutelyMinimalOn`: « **Finding.** On a `T1` space, an
absolutely minimal, causally plain open subset has the push-up property. »

**[r]**
- `PushUpOn W` quantifies over every open `U ⊆ W`, so a statement about the cones of balls at a
  point does not give it directly.
- At regular points, § 2 avoids the difficulty by a chart onto a model that has `PushUp` in every
  open set. The vertex model `e(𝔢(L))` has no such statement.
- Three steps are missing:
  1. the local causal future of a line point, the `KLe` twin of `futIn_ball_eq_all`;
  2. `J⁺_V(w) ⊆ I⁺_V(w′)` for `w′` below `w` on the line, through the centring translations of
     TimelikeCausality;
  3. either `PushUp` of the chain causality of `e(𝔢(L))` itself, so that `pushUpOn_of_chartIso`
     applies, or `CausallyPlainOn` near the vertex.
- T-bbs-s6-pushup keeps these steps and stays planned. Its first question is which of the two
  forms in step 3 to prove.

### 4. What would settle this entry

- § 1: `Coincide.lean` compiled with the sheet and slab instances. Then `bbslem:coincide` is
  closed in the factorised reading.
- § 2: `AdSCoverStatic.lean` (`adsCoverCausality = ` the transported `staticCausality`, and
  `PushUp`), then `PushUpRegular.lean`.
- § 3: a statement of push-up in `e(𝔢(L))`, L time-like, or a line point where it fails.

### 5. The image remark and chronal neighbours (addendum, same run)

**[l]** `lean-gx/GX/BBS/CauchyEmbedding.lean`, module docstring, SCOPE (a): « The local clauses are
proved here along the isomorphism; closedness and the relational acausality of the image are
hypotheses (closedness follows from compactness of `S'`, which § 6.5 assumes of `S` only,
l.2578). »

**[l]** `lean-causal/Causal/Splitting.lean`, docstring of `Jplus_diff_eq_Iplus`: « **Target 3,
future side.** Let `U` be open, `S ∩ U` acausal in `U` (for `≤_U`) and a Cauchy surface of `U`,
`M` push-up, no point of `S ∩ U` chronologically related to itself in `U`. If every point of
`J⁺_U(S ∩ U) ∖ S` carries a chronal thread in `U`, then `J⁺_U(S ∩ U) ∖ S = I⁺_U(S ∩ U)`. »

**[r]**
- *Acausality of the image.* On a T1, second countable target, the relational acausality that
  `isCauchySurfaceFor_image` carries is discharged. Curves extend
  (`curvesExtend_of_t1_secondCountable`) and the chain Causality is arc-connected, so
  `isCauchySurfaceFor_image_of_curvesExtend` applies.
- *Closedness of the image.* This needs more. The classical argument takes p in the closure of `S`
  and an inextensible *time-like* curve through p, which meets `S` at some q. Then q ≪ p (or
  p ≪ q), and the open `I⁺(q)` meets `S` near p, against achronality.
  - lean-causal extends causal curves only. With q ≤ p alone, nothing follows.
  - The alternative is `J⁺(S) ∖ S = I⁺(S)`, which needs push-up (`Jplus_diff_eq_Iplus` above).
  - So T-bbs-s6-image-cauchy waits on T-bbs-s6-pushup, or on a chronal-extension lemma.
- *Chronal neighbours.* Every point of a particle structure at κ = −1 lies in `Zminus ∩ Zplus`.
  At a regular point, a short time-like geodesic `cos t · q + sin t · v` of `X₋₁` does it. At a
  singular point, `futIn_ball_eq_all` gives the cones over `ℍ^±` in every small ball, non-empty
  for a time-like link. This removes the hypothesis `hZ` of `IsCauchyEmbeddingFor.bordgh` for
  § 6 targets. It is T-bbs-s6-chronal-neighbours (ready).
- *What would settle this section:* `ChronalNeighbours.lean` compiled; then a chronal-extension
  lemma, or `PushUp` of the § 6 class, for the closedness.

## N21 (2026-12-04) — after `Coincide`, `AdSCoverStatic` and `ChronalNeighbours`: a Cauchy surface is closed once curves extend in order (no push-up); the slice θ = 0 of ũAdS₃ in its domain of dependence through a static lemma; push-up at regular points

*The planner's entry, for roadmap targets T-bbs-s6-image-cauchy (re-scoped, made ready),
T-bbs-s6-pushup-regular (made ready), T-bbs-ads-domain-cauchy (new, ready),
T-bbs-ads-slice-spacelike (new, planned) and T-bbs-ads-cauchy-record (new, planned).
**[l]** is a verbatim quote of a strict declaration or docstring of lean-causal at the pin of
lean-gx (`51cbb004`) or of lean-gx at the hub's `HEAD` (78186138), with its file. **[p]** is a
verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The closedness of `i(S′)` in `bbsrem:cauchy_embedding_image_cauchy` does not need
  push-up. N20 § 5 found the gap: lean-causal's `CurvesExtend` puts the points of a curve on an
  inextensible one, but says nothing about their order. The Zorn construction that proves it on a
  T1, second countable space does keep the order. With an *ordered* extension, the classical
  argument closes: every point of the closure that has chronal neighbours lies on `S` **[r]**.
- **§ 2.** The κ = −1 Cauchy surface of record (AUDIT-1 of T-bbs-s6-coincide) factors into three
  pieces. The first is a static lemma: the slice `t = 0` is a Cauchy surface of
  `{|t| < f(x)}` in `ℝ × X`, for `f` 1-Lipschitz with complete superlevel sets. The second is the
  space-like slice of ũAdS₃. The third is the assembly on the slab template **[r]**.
- **§ 3.** Push-up at regular points needs no new idea; the N20 § 2 route stands, and its
  dependencies are done.

### 1. A Cauchy surface is closed

**[p]** l.2587–2592: « If $i: M \to M'$ is a Cauchy embedding then the image $i(S')$ of any Cauchy
surface $S'$ of $M$ is also a Cauchy surface in $M'$. […] It follows that the intersection
$l \cap i(S')$ is non-empty and reduced to a single point: $i(S')$ is a Cauchy surface. »

**[l]** `lean-causal/Causal/CauchyExtension.lean`, the definition `CurvesExtend`:
« ∀ (c : ℝ → M) (a b : ℝ), a ≤ b → C.CausalCurveOn ⊤ c a b →
∃ (I : Set ℝ) (c' : ℝ → M), C.Inextensible ⊤ I c' ∧ c '' Icc a b ⊆ c' '' I ».

**[l]** `lean-causal/Causal/CurvesExtendSecondCountable.lean`, docstring of `tailFreeMor`:
« **The morphisms**: `f : I → I'` strictly monotone, onto a sub-interval, with `c' ∘ f = c`
(the `reparam` field of `Causality.StrictlyExtends`). »

**[l]** The same file, `exists_tailFree_retraction`, conclusion (excerpt): « `MapsTo ρ I I₀ ∧
MonotoneOn ρ I ∧ (∀ t ∈ I₀, ρ t = t) ∧ (∀ t ∈ I, c (ρ t) = c t)` ». The proof of
`exists_inextensible_of_t1_secondCountable` builds the extension as `f ⟨ρ t, _⟩` for a morphism
`f` into a maximal tail-free curve (`AbstractDev.exists_isMaximal_of_chainsInherit`,
`tailFreeMor_inextensible_of_isMaximal`, both public).

**[r]**
- *Ordered extension.* `φ := f ∘ ρ` is monotone on `I`. Its image `f(I₀)` is order-connected,
  and `γ (φ t) = c t`. So the same proof gives an inextensible `γ` over `J`, together with a
  monotone `φ : I → J`, `φ '' I` order-connected and `γ ∘ φ = c` on `I`.
- *Closedness.* Let `D` be causal and causally arc-connected on `N`, T1 and second countable. Let
  `S` be achronal, acausal and `D.IsCauchySurface S`, and let `p ∈ closure S` with
  `p ∈ D.Zminus ∩ D.Zplus`. Pick `a ≪ p ≪ b` and a chronal curve `c` over `[0, 2]` from `a`
  through `p = c 1` to `b`. Extend it in order to `γ`, `φ`. Let `q = γ τ ∈ S`.
  - (i) If `τ ∈ [φ 0, φ 2]`, then `τ ∈ φ '' [0, 2]`, so `q = c t`. For `t < 1`, `q ≪ p`
    (`CurveOn.rel_of_lt`), and the open `I⁺(q)` meets `S` near `p`, against achronality. For
    `t > 1` the argument is dual. Otherwise `q = p`.
  - (ii) If `τ < φ 0`, then `q ≤ a`. The open `I⁺(a)` contains `p`, so it meets `S` at some `s`.
    From `q ≤ a ≪ s` we get `q ≤ s`, hence `q = s` (acausal). Then `a ≤ q ≤ a`, so `a = q`
    (causal), and `q ≪ q`, against achronality.
  - (iii) If `τ > φ 2`, the argument is dual.

  Hence `p ∈ S`. Push-up is not used; N20 § 5 had it as the alternative route, and it is no
  longer needed.
- *The remark.* Every point of a particle structure at κ = −1 is in `Zminus ∩ Zplus`
  (`IsParticleStructure.mem_Zminus_inter_Zplus`). The image is achronal and acausal by
  `isCauchySurface_image`, `IsCauchySurface.isAcausal` and `IsIso.isAchronal_image`. So for a
  `T2`, second countable particle target with `D` causal, `isCauchySurfaceFor_image` holds with
  neither `hcl` nor `hac`. The `T2`, second countable reading is DEC-274 (a)'s convention.
  `D` causal is carried, as in `isCauchySurface_image`; the curation's second finding already
  records that the paper assumes it implicitly.

### 2. The slice θ = 0 of ũAdS₃ in its domain of dependence

**[l]** `lean-causal/Causal/Model/StaticCauchy.lean`, module docstring: « Slices:
`isCauchyTimeFunction_sub_const` (`t − t₀` is a Cauchy time function, `X` complete) and
`isCauchySurface_slice` (every slice `{t = t₀}` is a Cauchy surface, `theo:geroch` (ii)⇒(iii)) ».

**[l]** `lean-causal/Causal/Flat/Examples.lean`, docstring of `isCauchySurfaceOn_timeSlab`:
« **The horizontal slice `t = c` is a Cauchy surface of the slab `{a < t < b}`** (`a < c < b`;
ETT's `IsCauchySurfaceOn`, every inextensible causal curve of the slab). » Its proof extends a
curve at an end through `Causality.futureExtensible_of_tendsto_opens` and
`pastExtensible_of_tendsto_opens` (`Causal/Flat/Cosmological.lean`), which are stated for any
Causality with closed `J^±(x)`, strongly causal, causally arc-connected and causal.

**[r]**
- *The static lemma.* Let `X` be a geodesic metric space and `f : X → ℝ` 1-Lipschitz, with
  `{x | c ≤ f x}` complete for every `c > 0`. Put `U_f := {(t, x) | |t| < f x}`, which is open.
  Then `{t = 0} ⊆ U_f` is a Cauchy surface of `U_f` for `staticCausality X`.
  - *Meeting.* Let `γ` be an inextensible causal curve of `U_f` with `t > 0` all along it. The
    time is monotone along `γ` and `d(x(s), x(s′)) ≤ t(s′) − t(s)` (`staticLe.dist_le`).
  - So `f(x) − t` does not increase toward the past. The past tail stays in
    `{f ≥ f(x(s₁)) − t(s₁)}`, a complete set, and the spatial part is Cauchy.
  - The curve therefore has a past limit inside `U_f`, which contradicts inextensibility. The case
    `t < 0` is dual. Otherwise `t ∘ γ` vanishes somewhere, by the intermediate value theorem.
  - *Uniqueness* holds because a relation between two points of the slice forces equality
    (`staticLe.eq_of_fst_eq`).
  - Instances: `f ≡ 1` is the slab (cross-check against `isCauchySurfaceOn_timeSlab`), and
    `f = 1 − |x|` on Euclidean space is the diamond.
- *ũAdS₃.* Take `X = AdSHemi 2` and `f = π/2 − d(·, of 0)`. Its superlevel sets are closed round
  balls of radius `< π/2`, bounded in the gnomonic coordinate, hence compact. The domain is
  `{z | |θ_z| + d(Y_z, pole) < π/2}`, AUDIT-1's.
- *The transport.* `adsCoverCausality_iff_static` and `Causal.isCausalIso_iff` give
  `IsCausalIso adsCoverCausality (staticCausality (AdSHemi 2)) adsStaticHomeo`. Then
  `IsCausalIso.isCauchySurfaceOn_image_iff` carries the slice.
  `Causal.CausalIsoInvariance` is a lean-causal module that DEC-33's gate allows only under
  `GX/{BTZ,Lorentz}`, so the file goes to `GX/Lorentz/`.
  `Causality.isCauchySurfaceOn_iff_restrict_toSubtype` (`Causal.ErsEtaleMghd`) is not at the pin.
  The assembly uses the slab's route instead (`IsEMorphism.isCauchySurface_iff` of the
  inclusion).
- *The space-like slice* (independent of the above). The slice `{θ = 0}` of `adsCoverStructure`
  must be closed, edgeless (the angle along a curve from `I⁻_U(x)` to `I⁺_U(x)` crosses 0), and
  acausal for FutPast's curves (`adsSphDist_le_of_isCausalCurve`: `d ≤ Δθ = 0` along a causal
  curve with both ends on the slice, so the curve is constant).
  - It must also be `C¹` space-like in every chart of the maximal atlas. A chart is locally
    `g • π` (`maximalAtlas_adsCover`), and `π(0, y)` is `(√(1+|y|²), 0, y)` up to the convention
    of `kCircleHomeo`. Its differential `v ↦ (⟨y, v⟩/√(1+|y|²), 0, v)` has `kMetric (−1)`-norm
    `|v|² − ⟨y, v⟩²/(1+|y|²) > 0` for `v ≠ 0` (Cauchy–Schwarz), and `g` preserves `kMetric`.
    This is to be checked against the coordinates `GX.kCircleHomeo` actually uses.
- *The assembly.* It follows `slabStructure_isCauchySurfaceFor_slice`:
  `IsIso.isSpacelikeSurface_image`, `IsIso.isAchronalFor_image`, the regular relational clauses
  (`isAcausal_precausality`, `isAchronal_precausality`, `isLocTrans_kle_neg`) and the Cauchy
  property through the inclusion.
  - It gives the first κ = −1 term of `IsCauchySurfaceFor` and `IsGloballyHyperbolic`.
  - It also gives a κ = −1 instance of `IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor`, at
    `Subtype.val`.

### 3. Push-up at regular points

N20 § 2's route, unchanged; T-bbs-ads-cover-static and T-bbs-ads-cover-causality are done.
**[l]** `lean-causal/Causal/GXStructure.lean`, docstring of `ChartIso`: « The chart `e` is an
**isomorphism of topological spacetimes** from its source, with the causality `C`, onto its
target, with `D` (SCOPE (c)): for every open `U` in the source and all `x, y ∈ U`,
`x ≤_U y ↔ e x ≤_{e(U)} e y` and `x ≪_U y ↔ e x ≪_{e(U)} e y`. » The `locally` field of
`GX.SingularChartStructure.IsIso.isEMorphismOn` proves exactly these two iff's on `ψ.source`,
for `C`, `D` extending the precausalities **[r]**.

### 4. What would settle this entry

- § 1: `CauchyImageClosed.lean` compiled with the ordered extension, the closedness lemma, and
  `isCauchySurfaceFor_image` without `hcl`/`hac` for particle targets. If the ordered extension
  fails, look first at whether `f '' I₀` is order-connected.
- § 2: `StaticDomainCauchy.lean` (the static lemma and its ũAdS₃ transport) and `AdSSlice.lean`
  compiled, then the assembly.
- § 3: `PushUpRegular.lean` compiled.

## N22 (2026-12-04) — after `CauchyImageClosed`, `PushUpRegular` and `StaticDomainCauchy`: the space-like slice of ũAdS₃ checked against the coordinates of `kCircleHomeo`; the Cauchy surface of an open restriction factored out of the slab; a κ = −1 Cauchy embedding needs two nested domains, because ũAdS₃ is not globally hyperbolic

*The planner's entry, for roadmap targets T-bbs-ads-slice-spacelike (made ready),
T-bbs-s6-restrict-cauchy (new, ready), T-bbs-ads-cauchy-record (re-checked, still planned) and
T-bbs-ads-cauchy-embedding (new, planned). **[l]** is a verbatim quote of a strict declaration or
docstring of lean-gx at the hub's `HEAD` (dec6f365), or of lean-causal at the pin of lean-gx
(`51cbb004`), with its file. **[r]** is the planner's reasoning, checked against the declarations it
names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The `C¹` step of N21 § 2 holds in the coordinates the library actually uses. The
  differential of `y ↦ π(0, y)` has `kMetric (−1)`-norm `|v|² − ⟨y, v⟩²/(1+|y|²)`, as N21 guessed.
  Acausality and edgelessness reduce to two strict lemmas on the angle **[r]**.
- **§ 2.** The slab proof of `IsCauchySurfaceFor` uses nothing specific to the slab beyond its
  inputs. It factors into a lemma for every κ, plus a transport of `IsCauchySurfaceOn` to the opens
  of a restriction. lean-causal has that transport at the pin, in the `IsEMorphismOn` form **[r]**.
- **§ 3.** The instances of `isCauchySurfaceFor_image_of_isParticleStructure` and
  `bordgh_of_sing_eq_empty` that T-bbs-ads-cauchy-record was to give need a globally hyperbolic
  *target*. ũAdS₃ is not one, so the target must itself be a domain. Two nested static domains
  provide it **[r]**.

### 1. The space-like slice

**[l]** `lean-gx/GX/BBS/AdSCover.lean`, `kCircleHomeo`, its `toFun`:
« `toFun c := ⟨(adsRad c.2 * (c.1 : ℂ).re, (adsRad c.2 * (c.1 : ℂ).im, c.2)), by` ».

**[l]** `lean-gx/GX/BBS/KappaModel.lean`: « `def kMetric (κ : ℝ) (v : KAmb d) : ℝ := v.1 ^ 2 / κ + Causal.Flat.minkQ v.2` ».

**[l]** `lean-gx/GX/BBS/Achronal.lean`, docstring of `IsNontrivialOn`: « **A non-trivial curve** on
`[0, 1]`: not constant there. »

**[r]**
- *Coordinates.* At `θ = 0` the point is `(r, 0, y)`, `r = adsRad y = √(1+|y|²)`. Its differential
  in `y` is `v ↦ (⟨y, v⟩/r, 0, v)`. At `κ = −1`, `kMetric` gives `−⟨y, v⟩²/r² + |v|²`, which is
  `> 0` for `v ≠ 0` (Cauchy–Schwarz, `|y| < r`).
  - `kGroup` preserves `kMetric` on vectors `kPolar`-orthogonal to the base point
    (`KappaModel.lean` l.264–268). The differential is such a vector, being tangent to the quadric.
  - A chart of the maximal atlas is locally `g • π` (`maximalAtlas_adsCover`). So `f := g • (π ∘ mk 0)`
    on a small ball serves `IsSpacelikeC1` in every chart.
- *Acausal.* Take a causal curve of record with `θ = 0` at both ends. `monotoneOn_angle_sub_adsSphDist`
  (`AdSCoverFutures.lean` l.351), based at `γ s` on `[s, 1]`, gives `θ_s ≤ 0`. Based at `γ 0` on
  `[0, s]`, it gives `d(Y_{γ 0}, Y_{γ s}) ≤ θ_s`. So `θ_s = 0`, `d = 0` and `γ s = γ 0`. The curve
  is not `IsNontrivialOn`.
- *Edgeless.* A curve from `pastFor` to `futFor` of `x` (time-like curves) has `θ < 0` at its start
  and `θ > 0` at its end (`angle_lt_of_isCausalCurve_klt`, through `adsCoverStructure_isCurve_iff`).
  The intermediate value theorem then gives a crossing of the slice.

### 2. The Cauchy surface of an open restriction

**[l]** `lean-causal/Causal/CauchyExtension.lean` (pin `51cbb00`), docstring of
`IsEMorphismOn.isCauchySurfaceOn_image_iff`: « **Cauchy surfaces are transported** along a morphism
injective on `W`: `S ⊆ V` is a Cauchy surface of `V` iff `φ(S)` is a Cauchy surface of `φ(V)`. »

**[r]** `slabStructure_isCauchySurfaceFor_slice` (`RestrictOpen.lean` l.374–429) has five steps:
- the space-like surface, through `IsIso.isSpacelikeSurface_image`;
- FutPast's acausality, through `IsIso.isAchronalFor_image`;
- the relational clauses, through `isAcausal_precausality` / `isAchronal_precausality` and `sing = ∅`;
- the Causality clause, through `toPrecausality_restrict_toSubtype`;
- the Cauchy clause, through `IsEMorphism.isCauchySurface_iff` of the inclusion.

Each step is stated for an arbitrary κ, `A`, `C` and `U`. The slab enters only through its inputs.
The general lemma therefore carries `A.sing = ∅`, `IsLocTrans κ (KLe κ)`, `IsLocTrans κ (KLt κ)`,
`A.IsSpacelikeSurface S`, `A.IsAcausal S` and `C.IsCauchySurfaceOn U S`.

The transport to an open `W` of `U` is the quoted lemma at `V := W`, applied to the same
`IsEMorphism`. It is the form of the hub's `isCauchySurfaceOn_iff_restrict_toSubtype`
(`Causal/ErsEtaleMghd.lean`), which is not at the pin.

### 3. A κ = −1 Cauchy embedding

**[l]** `lean-gx/GX/BBS/PushUpRegular.lean`, SCOPE (c): « No Lean instance yet satisfies every
hypothesis of `IsCauchyEmbeddingFor.bordgh_of_sing_eq_empty` at κ = −1: `ũAdS₃` is not globally
hyperbolic, so it carries no Cauchy embedding, and only the new hypothesis `B.sing = ∅` is
instantiated (`adsCoverStructure`). »

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean`:
« `adsCoverCausality.IsCauchySurfaceOn adsStaticDomain {z | z.angle = 0}` ».

**[r]**
- *Target.* The record structure on `U = adsStaticDomain` (T-bbs-ads-cauchy-record).
- *Source.* Its restriction to `W = val ⁻¹' V`, with `V = {|θ| < min 1 (π/2 − d(Y, pole))}`.
- *The embedding.* `i = Subtype.val : W → U`, an isometric embedding by
  `isIsometricEmbedding_restrictOpens`.
- *The function.* `f = min 1 (π/2 − d)` is 1-Lipschitz and positive exactly where `π/2 − d` is.
  Its superlevel sets are closed balls of radius `< π/2` for `c ≤ 1`, and empty for `c > 1`, so
  they are complete.
  - The ũAdS₃ transport in `StaticDomainCauchy` uses `f` only through
    `isCauchySurfaceOn_staticDomain_self`, so it generalises to this `f` as stated.
  - § 2's transport then moves the result into the subtype `U`.
- *Not onto.* `mk (5/4)` of the pole is in `U` (since `5/4 < π/2`) and not in `V`.
- *Open point.* The causality of `(adsCoverCausality.restrict U).toSubtype` is needed by
  `bordgh_of_sing_eq_empty` and `causallyConvexIn_range`, from `adsParticleCausality_adsCover_isCausal`.
  The closer settles it first.

### 4. What would settle this entry

- § 1: `AdSSlice.lean` compiled. If the `C¹` clause fails, look first at the `fderiv` of
  `π ∘ mk 0` against `kCircleHomeo`'s `adsRad`.
- § 2: `RestrictCauchy.lean` compiled, with the slab re-derived from it.
- § 3: `AdSCauchyRecord.lean`, then `AdSCauchyEmbedding.lean`, compiled with the four instances.

## N23 (2026-12-04) — after `RestrictCauchy` and `AdSSlice`: the first κ = −1 Cauchy surface of record is one call; the ambient half of the κ = −1 Cauchy embedding, split off; what the line-point targets still lack

*The planner's entry, for roadmap targets T-bbs-ads-cauchy-record (made ready),
T-bbs-ads-static-domains (new, ready) and T-bbs-ads-cauchy-embedding (refined, still planned).
**[l]** is a verbatim quote of a strict declaration or docstring of lean-gx at the hub's `HEAD`
(f94265de), or of lean-causal at the pin of lean-gx (`51cbb00`), with its file. **[r]** is the
planner's reasoning, checked against the declarations it names but not compiled. No earlier entry
is edited.*

### Outcome

- **§ 1.** N22 §§ 2–3's route for T-bbs-ads-cauchy-record holds against the strict names that
  landed. Every hypothesis of the general lemma is a named declaration or `rfl` at ũAdS₃, so the
  target is generalised to every open `U` containing a slice in which it is Cauchy **[r]**.
- **§ 2.** The ambient half of T-bbs-ads-cauchy-embedding does not depend on the record surface. It
  becomes T-bbs-ads-static-domains: static domains `{|θ| < f}`, the sub-domain `V`, and the
  causality of restrictions. N22 § 3's « open point » is a two-line lemma for every Causality **[r]**.
- **§ 3.** T-bbs-ads-cauchy-embedding keeps the source and target clauses and the four instances,
  now written against the strict names **[r]**.
- **§ 4.** No route was found for push-up at line points, the line time function, edgelessness of
  the closure, the vertex clause of `bbslem:CTC`, or a first piece of gluing. None is made ready **[r]**.

### 1. The Cauchy surface of record of a domain of ũAdS₃

**[l]** `lean-gx/GX/BBS/RestrictCauchy.lean`:
« `theorem isCauchySurfaceFor_restrictOpens_of_sing_eq_empty [Nonempty U] (hsing : A.sing = ∅)` »,
with hypotheses « `(hle : IsLocTrans κ (KLe κ)) (hlt : IsLocTrans κ (KLt κ))` »,
« `(hC : C.toPrecausality = A.precausality) {S : Set M} (hSU : S ⊆ U)` » and
« `(hsp : A.IsSpacelikeSurface S) (hac : A.IsAcausal S) (hcs : C.IsCauchySurfaceOn U S) :` ».

**[l]** `lean-gx/GX/BBS/PushUpRegular.lean`, `adsCover_pushUpRegular_instance`:
« `adsCoverStructure.sing = ∅ ∧ adsCoverCausality.toPrecausality = adsCoverStructure.precausality ∧` »,
proved by « `⟨rfl, rfl, pushUpOn_regOpens rfl, pushUp_of_sing_eq_empty rfl rfl⟩` ».

**[l]** `lean-gx/GX/BBS/AdSSlice.lean`: « `def adsSlice (c : ℝ) : Set (AdSCover 2) := {z | z.angle = c}` ».

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean`, docstring of `adsSphDist_adsCentre_lt`:
« **`d(Y₀, ·) < π/2`**: the hemisphere is open. »

**[r]** Each hypothesis has a named source at `A := adsCoverStructure`, `C := adsCoverCausality`,
`S := adsSlice c`:
- `hsing` and `hC`: `rfl`.
- `hle`, `hlt`: `isLocTrans_kle_neg`, `isLocTrans_klt_neg` at `−1 < 0`.
- `hsp`, `hac`: `adsCoverStructure_isSpacelikeSurface_adsSlice c`, `adsCoverStructure_isAcausal_adsSlice c`.
- `[Nonempty U]`: `adsSlice_nonempty c` and `adsSlice c ⊆ U`.

So the lemma holds for every open `U ⊇ adsSlice c` with
`adsCoverCausality.IsCauchySurfaceOn U (adsSlice c)`, and `IsGloballyHyperbolic` follows as
`⟨_, _, h⟩`. The instance is `U = adsStaticDomain`, `c = 0`:
- `adsSlice 0 ⊆ adsStaticDomain` because `|0| = 0` and `adsSphDist_adsCentre_lt 0`;
- `hcs` is `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain` as stated, since `adsSlice 0` is
  `{z | z.angle = 0}` by definition.

The coincide corollary is `IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor` with
`IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure` and
`isIsometricEmbedding_restrictOpens`. Its `SecondCountableTopology` comes from `AdSCover 2`'s, as
`CauchyImageClosed.lean` obtains it, by `inferInstanceAs`.

### 2. Static domains of ũAdS₃, and the causality of a restriction

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean`, docstring of
`isCauchySurfaceOn_staticDomain_self`: « **The note's form (N21 § 2): the slice `t = 0` is a Cauchy
surface of `{|t| < f(x)}`**, `f` 1-Lipschitz with complete superlevel sets `{f ≥ c}`, `c > 0`. »

**[l]** lean-causal `Causal/Morphism.lean`, `LocalCausality.toSubtype`: « `le V x y := L.le (imageOpens V) x y` ».

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean`, docstring of `adsSphDist_le_of_adsCoverCausality_le`:
« **`J⁺_U(z) ⊆ {w | d(Y_z, Y_w) ≤ θ_w − θ_z}`**, every open `U`. »

**[r]**
- *Domains.* `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain` uses `π/2 − d(·, pole)` only
  through the opens identity `hW` and `isCauchySurfaceOn_staticDomain_self`. With
  `adsStaticDomainOf f := {z | |θ_z| < f (adsStaticHomeo z).2}`, the same proof gives the slice
  θ = 0 Cauchy in it for every `f` the static lemma accepts.
- *Sub-domain.* At `f₁ = min 1 (π/2 − d(·, pole))`:
  - `f₁` is 1-Lipschitz (`LipschitzWith.const_min` on `AdSHemi.lipschitzWith_pole`);
  - for `0 < c ≤ 1`, `{c ≤ f₁}` is the superlevel set of `AdSHemi.isComplete_superlevel_pole`, and
    for `c > 1` it is empty;
  - `V := adsStaticDomainOf f₁` is `≤ adsStaticDomain`, and `mk (5/4) 0` lies in the difference
    (`5/4 < π/2`, `5/4 ≥ 1`).
- *Causality of a restriction.* `(C.restrict U).toSubtype.le ⊤ x y` is `C.le (imageOpens ⊤) x y`.
  This gives `C.le ⊤ x y` by `le_mono`. So a causal `C` has causal restrictions, through
  `Subtype.ext`, for every space and every open `U`.
- *Causality of ũAdS₃.* `adsCoverCausality` is causal by the quoted bound applied both ways and
  `AdSHemi.adsSphDist_eq_zero_iff`. That is the argument of `adsParticleCausality_adsCover_isCausal`.

### 3. The Cauchy embedding, against the strict names

**[r]** Let `U := adsStaticDomain`, `A_U := adsCoverStructure.restrictOpens U`,
`C_U := (adsCoverCausality.restrict U).toSubtype`, `W := val ⁻¹' V` and `i := val : W → U`.
- *Isometric.* `isIsometricEmbedding_restrictOpens` at `A := A_U`.
- *Source.* `isCauchySurfaceFor_restrictOpens` at `A := A_U`, `C := C_U`, `U := W`, with:
  - `A_U.sing = ∅` (`restrictOpens_sing`);
  - `hC`, `hsp` and `hac` from § 1's statement at `U`;
  - `hcs` by `isCauchySurfaceOn_restrict_toSubtype_iff`, `imageOpens W = V` and
    `val '' (val ⁻¹' adsSlice 0) = adsSlice 0`, then § 2 at `f₁`.
- *Target.* `i '' (val ⁻¹' (val ⁻¹' adsSlice 0)) = val ⁻¹' adsSlice 0`, then § 1.
- *Instances.* The four, with `D.IsCausal` from § 2.

### 4. The line-point targets: no new route

**[r]** Since N20 § 3 and N22, no strict declaration has landed near a line point. The only new
files are `RestrictCauchy` and `AdSSlice`, both on regular structures.
- *Push-up at line points* (T-bbs-s6-pushup). N20 § 3's three missing pieces are unchanged: the
  `KLe` twin of `futIn_ball_eq_all`, `J⁺_V(w) ⊆ I⁺_V(w′)` along the line, and the passage from
  balls to `PushUpOn W`. So is its first question, `pushUpOn_of_chartIso` against the plainness route.
- *The line time function* (T-bbs-s6-line-time). It still turns on whether `PushAngle.pt` charts a
  whole neighbourhood of a line point, de Sitter part included.
- *The edgelessness of the closure* waits on the line time function (N17 § 5).
- *The vertex clause of `bbslem:CTC`* (T-bbs-ctc-vertex). The trapping clause at ray points is
  still absent.
- *The gluing of κ-structures* (T-bbs-ads-btz-lines (iii)). Its first piece, a quotient of a
  κ-structure by a properly discontinuous group of isometries, has no scoped statement. That is
  larger than one dispatch on what exists.

### 5. What would settle this entry

- § 1: `AdSCauchyRecord.lean` compiled.
- § 2: `AdSStaticDomains.lean` compiled, with `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain`
  re-derived from the general form. If `hW` resists, compare `adsStaticHomeo_apply` with
  `mem_staticDomain_self_iff` first.
- § 3: `AdSCauchyEmbedding.lean` compiled with the four instances.
- § 4: a scoping dispatch that writes one of the routes.

## N24 (2026-12-04) — after `AdSCauchyRecord` and `AdSStaticDomains`: the κ = −1 Cauchy embedding against the strict names, unsplit; quotients of singular chart structures through gx's push-forward atlas; no first piece of §§ 4–5

*The planner's entry, for roadmap targets T-bbs-ads-cauchy-embedding (made ready),
T-bbs-kstructure-quotient (new, ready), T-bbs-s45-hs-classification (new, planned umbrella) and
T-bbs-ads-btz-lines (refined). **[l]** is a verbatim quote of a strict declaration or docstring
of lean-gx at the hub's `HEAD` (43ff3c94), with its file and line. **[t]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** N23 § 3's route for T-bbs-ads-cauchy-embedding holds against the strict names, with
  one simplification and one missing three-line lemma. It is not split **[r]**.
- **§ 2.** The first piece of the gluing of κ-structures has a route: the gx paper's quotient
  machinery applies verbatim to `SingularChartStructure` on its regular part **[r]**.
- **§ 3.** §§ 4–5 have no closer-sized first piece on what exists; they get an umbrella **[r]**.
- **§ 4.** The line-point targets (push-up, line time, closure edgelessness, `bbslem:CTC` at the
  vertex) have no new route since N23 § 4, since nothing new landed near a line point **[r]**.

### 1. The Cauchy embedding

**[l]** `lean-gx/GX/BBS/RestrictCauchy.lean` l.207, l.210:
« `theorem isCauchySurfaceFor_restrictOpens_of_sing_eq_empty [Nonempty U] (hsing : A.sing = ∅)` »,
« `(hsp : A.IsSpacelikeSurface S) (hac : A.IsAcausal S) (hcs : C.IsCauchySurfaceOn U S) :` ».

**[l]** `lean-gx/GX/BBS/RestrictOpen.lean` l.122:
« `@[simp] theorem restrictOpens_sing : (A.restrictOpens U).sing = Subtype.val ⁻¹' A.sing := rfl` ».

**[l]** `lean-gx/GX/Lorentz/AdSStaticDomains.lean`:
« `theorem adsStaticSubdomain_le : adsStaticSubdomain ≤ adsStaticDomain := by` » and
« `theorem adsCoverCausality_restrict_isCausal (U : TopologicalSpace.Opens (AdSCover 2)) :` ».

**[l]** `lean-gx/GX/BBS/AdSCauchyRecord.lean`: « `theorem adsStaticDomain_isCauchySurfaceFor_adsSlice :` ».

**[r]**
- *Source clause, simplified.* N23 § 3 went through `isCauchySurfaceFor_restrictOpens` and an
  `IsAcausalIn` step. Its `_of_sing_eq_empty` form at `A := A_U` takes `hac : A_U.IsAcausal S`
  directly. That is the third field of `adsStaticDomain_isCauchySurfaceFor_adsSlice`. `A_U.sing`
  is `val ⁻¹' ∅ = ∅` by `restrictOpens_sing`.
- *The missing lemma.* `adsSlice 0 ⊆ adsStaticSubdomain`: `|0| < min 1 (π/2 − d(y, pole))`, from
  `adsSphDist_adsCentre_lt 0` and `adsSphDist_adsCentre_zero_eq_dist`. It gives `hSU`,
  `[Nonempty W]` and `val '' (val ⁻¹' adsSlice 0) = adsSlice 0`.
- *Generalisation.* State the embedding for opens `V ≤ U` of ũAdS₃ and `c` with `adsSlice c ⊆ V`
  and the slice Cauchy in both; the instance is `U = adsStaticDomain`, `V = adsStaticSubdomain`,
  `c = 0`.
- *Not split.* Each clause is one call of a named lemma and each of the four instances is one line,
  so the target is one dispatch. A split (embedding, then instances) is the fallback if the
  nested-subtype identities (`imageOpens W = V`) resist.

### 2. Quotients of singular chart structures

**[t]** l.1381–1383: « In other words, the regular part of $\mathcal{B}$ is isometric
to the quotient $E/\langle\gamma_{0}\rangle$. »

**[l]** `lean-gx/GX/Singular/Quotient.lean`, docstring of `pushAtlas`: « The charts of `N` in which
`π`, read on `W` against the charts of `A`, is near every point the restriction of an element of
`G`: the candidate structure on the quotient. » Docstring of `isLocalHomeomorphOn_orbitMk`: « On
the free points, the projection is a local homeomorphism. »

**[l]** `lean-gx/GX/BBS/SingularAdS.lean` l.136: « `support_eq : support atlas = singᶜ` ».

**[l]** `lean-gx/GX/BBS/AdSCoverCausality.lean` l.78:
« `atlas := (gxGroupoid (kGroup (-1) 2) (kModel (-1) 2)).maximalAtlas (AdSCover 2)` ».

**[l]** `lean-gx/GX/BBS/AdSCover.lean`: « Every deck transformation is a `(G₋₁, X₋₁)`-morphism. »
(docstring of `isGXMorphism_adsDeck`).

**[r]** For `Γ` acting on `M` by `A`-isomorphisms, properly discontinuously (the first half of
`IsProperlyDiscontinuous`) and freely on `A.singᶜ`:
- `W := A.singᶜ` is open and `W ⊆ support A.atlas` by `support_eq`.
- `orbitMk` is a local homeomorphism on `W` by `isLocalHomeomorphOn_orbitMk`.
- `HasDecks G A.atlas orbitMk W` is the second clause of `A.IsIso A (γ • ·)` at a regular point,
  with `orbitMk_smul`.
- The atlas `pushAtlas G A.atlas orbitMk W` is compatible by `pushAtlas_eventually` and
  `symm_trans_mem_gxGroupoid`. Its support is `orbitMk '' W` by `support_pushAtlas`, which equals
  `(orbitMk '' A.sing)ᶜ` because `A.sing` is `Γ`-invariant (the first clause of `IsIso`).

Freeness is asked only on the regular part, so cone quotients with fixed singular points are
included. The instance `ũAdS₃ / ⟨adsDeck 1⟩` uses the maximal atlas and
`IsGXMorphism.exists_smul_eq_of_mem_maximalAtlas`. The BTZ instance `E/⟨γ₀⟩` needs `γ₀`'s lift
to act on `E` freely and properly discontinuously; it is left to T-bbs-ads-btz-lines.

### 3. §§ 4–5

**[t]** l.1845: « This is a direct translation of \cite[Theorem 1.3]{cpt} ». l.2031: « By
Poincar\'e-Hopf index formula ». l.2044: « Hence, according to Poincar\'e-Bendixson Theorem: ».

**[r]** Every row of the layer rests on one of these: an index formula for line fields on
surfaces, Poincaré–Bendixson, length minimisation over a free homotopy class on a cone surface
(`bbsprop:hypdegree0`'s proof), or Schlenker's theorem. None is in the hub, and I found none in
the pinned mathlib, although no scoping dispatch has checked. The first object to state is the
pair of isotropic line fields of a de Sitter region. `bbsthm:converse` is a candidate named
cited input.

### 4. What would settle this entry

- § 1: `AdSCauchyEmbedding.lean` compiled with the four instances.
- § 2: `KQuotient.lean` compiled, with the `adsDeck` instance.
- § 3: a scoping dispatch that finds, or rules out, the surface-topology inputs in mathlib.

## N25 (2026-12-04) — after `AdSCauchyEmbedding` and `KStructureQuotient`: the static BTZ quotient on the new quotient; gluings of κ-structures already have their topology in lean-causal; the § 5 inputs scoped against the pinned mathlib; the classising assembly

*The planner's entry, for roadmap targets T-bbs-ads-btz-quotient (new, ready),
T-bbs-kstructure-glue (new, ready), T-bbs-classising-assembly (new, ready), T-bbs-ds-isotropic
(new, planned), and T-bbs-ads-btz-lines, T-bbs-s6-extension, T-bbs-s45-hs-classification
(refined). **[l]** is a verbatim quote of a strict declaration or docstring of lean-gx or
lean-causal at the hub's `HEAD` (cb3787cc), with its file and line. **[t]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[g]** is a verbatim quote of a register or ledger
field. **[r]** is the planner's reasoning, checked against the declarations it names but not
compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** `E/⟨γ₀⟩` has a route: the boost `γ₀` is already in the library and acts on `E` by a
  shift of a rapidity coordinate **[r]**.
- **§ 2.** The gluing that `bbsprop:extension2` needs has its topology in lean-causal already
  (`Causal.Gluing`, its Hausdorff criterion). Only the chart structure is missing **[r]**.
- **§ 3.** §§ 4–5: the pinned mathlib has none of the inputs. DEC-215 already names them, and
  the first object to build is the pair of isotropic line fields **[r]**.
- **§ 4.** The causal half of `bbsprop:classising` in an arbitrary `M` is an assembly of strict
  lemmas **[r]**.
- **§ 5.** No new route for the § 6 line-point targets or for `bbslem:CTC` at the vertex **[r]**.

### 1. The static BTZ black hole `E/⟨γ₀⟩`

**[t]** l.1372: « and glue the boundaries $P_{1}$, $P_{2}$ of $W$ by a hyperbolic element
$\gamma_{0}$ fixing every point in $c$. » l.1380: « Let $E$ be the open domain in $\uAdS_3$,
intersection between the future of $c$ and the past of $c_{+}$. »

**[l]** `lean-gx/GX/BBS/AdSDomainGeodesic.lean` l.314: « **In the ambient coordinates**
`π w = (x₀, t, y)`: `E(c̃) = {0 < θ < π, |y₂| < t}`. »

**[l]** `lean-gx/GX/BBS/HSModel.lean` l.794–795: « The boost of rapidity `ζ` along the spatial
coordinate `i` (lean-causal's `stdBoost`), as an element of `SO₀(1,d)`. »
`lean-gx/GX/BBS/KappaSuspension.lean` l.842: « `A ↦ diag(1, A)`, `SO₀(1,d) → G_κ`. »

**[l]** `lean-gx/GX/BBS/KStructureQuotient.lean` l.60–61: « Not here (roadmap SCOPE): a
`Causality` on the quotient, the identification of `ũAdS₃/⟨adsDeck 1⟩` with the quadric `X₋₁`,
the BTZ instance `E/⟨γ₀⟩`. »

**[r]** The geodesic of record is `c̃ = range adsGeodPt`, `adsGeodPt b = mk 0 (b • eSp 0)`. Its
projection is `X ∩ span(x₀, y₁)`. The orthogonal plane is `span(t, y₂)`, with one time-like and
one space-like direction. `γ₀ := kLinGroup (HS.boost 1 ζ)` fixes `x₀` (it is `diag(1, ·)`) and
`y₁` (the boost acts along index 1 only), so it fixes `c` pointwise. It mixes `t` and `y₂`
hyperbolically. For `ζ ≠ 0` these are exactly the printed « hyperbolic element[s] fixing every
point in $c$ » in the identity component. The converse (every such element is a boost) is not
needed and not asked. On `{0 < θ < π}` the angle is recovered from `(x₀, t)`, so `π` is
injective on `E`. Its image `{|y₂| < t}` is preserved by every boost of `span(t, y₂)`. On it,
`ρ = √(t² − y₂²) > 0` and the rapidity `φ = artanh(y₂/t)` are continuous, and `γ₀ⁿ` keeps
`(x₀, y₁, ρ)` and sends `φ` to `φ + nζ`. Consequences:

- **Freeness.** `γ₀ⁿ x = x` forces `nζ = 0`.
- **The disc clause.** It holds with `U = {|φ − φ(x)| < |ζ|/2}`.
- **The separation clause.** An orbit is determined by `(x₀, y₁, φ mod ζ)`.

`E ≅ {(x₀, y₁) | x₀² − y₁² < 1} × ℝ_φ ≅ ℝ³`, so the quotient is `ℝ² × S¹`, the printed « product
of the annulus by the real line » (l.1385–1386). The target makes that optional. Not part of
the target: the fundamental domain `W̄ ∖ P₁` (`P₁`, `P₂`, `W` are not built), the singular
spacetime `ℬ` (no route for the cut-and-paste), and the past component of a BTZ-like point
(l.1047–1049), which is the same kind of quotient at a point rather than along `c` (a later
candidate).

### 2. Gluings of singular chart structures

**[t]** l.2707–2708: « Define $\widehat{M}$ as the union of $(\widehat{M}_1, S_1)$ and
$(\widehat{M}_2, S_2)$, identified along their respective embedded copies of $(M', S')$, through
$\varphi:=\varphi_2 \circ \varphi_1^{-1}$, equipped with the quotient topology. »

**[g]** `papers/bbs/ledger/ledger.json`, `bbsprop:extension2`, `blocked_on`: « T-bbs-s6-extension
(planned): the gluing of two singular κ-structures along an open set and its Hausdorffness
(l.2683–2700), not in the library ».

**[l]** `lean-causal/Causal/Pushout.lean` l.87: « The gluing `(X ⊔ Y)/∼` of `X` and `Y` along `W`
(`defi:ppcm`), with the quotient topology. » `lean-causal/Causal/GluingHausdorff.lean`
l.314–315: « **Assertion 1, with no separation hypothesis**: the gluing is Hausdorff iff `X` and
`Y` are and there is no pair of corresponding boundary points. »

**[r]** The ledger's « not in the library » is true only of the chart structure. The topology
(the quotient, `ι₁` and `ι₂` open embeddings, Hausdorff iff there is no corresponding boundary
pair) is strict in lean-causal. The four-case transition argument is strict in lean-gx
(`GX.GluingTrans.liftPropOn_glueTransition_pair`, for a structure groupoid). What is missing is
`SingularChartStructure` on `Causal.Gluing j₁ j₂`, under the hypothesis that both `j_i` are
isomorphisms out of one structure `B` on `W`. That hypothesis is the paper's « embedded copies
of $(M', S')$ ». The structure is a free definitional choice (DEC-213). The paper's own
Hausdorffness argument (maximality excludes a corresponding pair, l.2708–2750) stays with
T-bbs-s6-extension.

### 3. §§ 4–5: the scoping N24 § 3 asked for

**[t]** l.2026–2027: « Future oriented isotropic directions defines two oriented line fields on
the regular part of $T$, defining two oriented foliations. »

**[g]** `registers/DECISIONS.md`, DEC-215: « Poincaré–Hopf (for the isotropic line fields of a
de Sitter region), Poincaré–Bendixson (for their leaves) and the classification of compact
surfaces with boundary are carried as NAMED CITED INPUTS, in an orbit package
orbit-surface-topology in the sense of DEC-211, imported by lean-gx as declared external
inputs; none is built in lean-gx ».

**[r]** Search of `lean-gx/.lake/packages/mathlib` (`fabf563a7c`), by name, in `Mathlib/`:

- **Absent.** No match for Poincaré–Hopf. « Bendixson » matches only Cantor–Bendixson
  (`Topology/Perfect.lean`). There is no winding number, no Jordan curve theorem, no index of a
  vector or line field, and no classification of surfaces. The only Euler characteristic is the
  homological one of `Algebra/Homology/EulerCharacteristic.lean`.
- **Present.** Integral curves of vector fields (`Geometry/Manifold/IntegralCurve/`), the
  fundamental groupoid, and singular homology with homotopy invariance.

The hub (lean, lean-causal, lean-gx and the other packages) has none of these inputs either. So
the answer to N24 § 3 is no. DEC-215 already makes the three surface-topology results named
cited inputs, in an orbit package that does not exist yet. Two inputs fall outside DEC-215:

- **Schlenker's Theorem 1.3** (`bbsthm:converse`, l.1845). This is a named cited input under
  DEC-213 by the same factorisation ground. Recording it is a delegated DEC row, needed only
  when that row is attempted.
- **`bbsprop:hypdegree0`'s length minimisation.** The paper proves it itself, so it is not a
  cited input.

Every DEC-215 input is stated over a line field or its leaves. So the first object is the
pair of isotropic line fields of the de Sitter part, which needs nothing absent. At `σ` with
`minkQ σ > 0`, the future null `n` with `⟨σ, n⟩ = 0` form two rays. They are separated by the
sign of `det(σ, n, u)`, `u` future time-like. This sign does not depend on `u`, because
`span(σ, n)` is degenerate and has no time-like vector. It is invariant under `lorentz 2`
(`det = 1`, future cone preserved). The leaf `{[σ + s n]}` stays in dS² because
`minkQ(σ + s n) = minkQ σ`. This is T-bbs-ds-isotropic. It is planned, not ready, only to keep
this plan at three ready targets.

### 4. The classising assembly

**[l]** `lean-gx/GX/BBS/FutPastConverseAll.lean` l.23–25: « per-type clauses (counts,
connectedness) are stated in the model only (`bbsprop_classising_spacetime`,
`bbsprop_classising_line`), and no assembly theorem states them in `M`: they reduce to the model
ones through `futIn_ball_eq_all`. »

**[r]** `futIn_ball_eq_all` writes the local future in `M` as
`φ.source ∩ φ⁻¹'(suspCone (Δ.hypPart true) ∩ ball ε)`, and `φ` maps it homeomorphically onto
`suspCone (Δ.hypPart true) ∩ ball ε`. `chron_count_line` and `bbsprop_classising_line` already
carry such a set through `nonempty_connectedComponents_image_symm`,
`nonempty_connectedComponents_suspCone_ball_equiv`, `isConnected_suspCone_ball`,
`hypPart_count` and `bbsprop_classising_futpast`. The assembly is the same chain with `φ.symm` in
place of `centrePH`. The row stays partial after it, for two reasons: the vertex half for `M`'s
curves of record (scaffold `InteractionClauseOpen`), and the curation of the link half (OQ-135).

### 5. Not ready

T-bbs-s6-pushup (at line points), T-bbs-s6-line-time, closure edgelessness
(T-bbs-s6-closure-lemma) and T-bbs-ctc-vertex are unchanged since N24 § 4. Nothing landed near
a line point or the vertex.

### 6. What would settle this entry

- § 1: `AdSBTZQuotient.lean` compiled, with `IsQuotientAction` and `IsProperlyDiscontinuous` for
  the action on `E`.
- § 2: `KStructureGlue.lean` compiled, with both instances (one Hausdorff, one not).
- § 3: a re-run of the name search on a later mathlib pin, and T-bbs-ds-isotropic compiled.
- § 4: `ClassisingAssembly.lean` compiled, its clauses matching `bbsprop_classising_line` one by
  one.

## N26 (2026-12-04) — after `AdSBTZQuotient`, `KStructureGlue` and `ClassisingAssembly`: the isotropic line fields made ready; the order of `bbsprop:extension1`'s proof; the homeomorphism type of `E/⟨γ₀⟩`; no route yet for the vertex half

*The planner's entry, for roadmap targets T-bbs-ds-isotropic (made ready),
T-bbs-s6-extension-order (new, ready), T-bbs-ads-btz-topology (new, ready), and T-bbs-s6-extension,
T-bbs-ads-btz-lines (refined). **[l]** is a verbatim quote of a strict declaration or docstring of
lean-gx at the hub's `HEAD` (286cfe28), with its file and line. **[t]** is a verbatim quote of
`papers/bbs/legacy/labeled/colI_v1.tex`. **[g]** is a verbatim quote of a register or curation
field. **[r]** is the planner's reasoning, checked against the declarations it names but not
compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** T-bbs-ds-isotropic is unchanged from N25 § 3 and its dependencies are done; it is
  made ready **[r]**.
- **§ 2.** The partial order of `bbsprop:extension1`'s proof is a corollary of `bbslem:coincide`
  and is one dispatch. The upper bound of a chain is not, and carries a second-countability point
  the paper does not discuss **[r]**.
- **§ 3.** The homeomorphism type of `E/⟨γ₀⟩` has an explicit route through the invariants
  already in `AdSBTZQuotient` **[r]**.
- **§ 4.** The vertex half of `bbsprop:classising` has no new route: nothing landed on the
  developing map of a lifted singular HS-structure's universal cover **[r]**.

### 1. The isotropic line fields

Nothing to add to N25 § 3. T-bbs-hs-model and T-bbs-photon-circles are done, so the target has
no open dependency. It is independent of §§ 2–3 below (different files, no shared declaration).

### 2. The order on extensions

**[t]** l.2661–2662: « We define on $\mathcal M$ the relation $(i_1, M_1, S_1) \preceq (i_2, M_2, S_2)$ if
there is a Cauchy embedding $i: (M_1, S_1) \to (M_2, S_2)$ such that $i_2 = i \circ i_1$. »
l.2668–2669: « Lemma~\ref{le.coincide} ensures ». l.2672–2674: « Now, any totally ordered subset
$A$ of $\overline{\mathcal M}$ admits an upper bound in $A$: the inverse limit
of (representants of) the elements of $A$. »

**[l]** `lean-gx/GX/BBS/Coincide.lean` l.335–337: « at κ = −1, for a particle structure
`A` on a T1, second countable `M` and any singular AdS structure `B` on a Hausdorff `N`, two
isometric embeddings agreeing on a Cauchy surface `S` of `A` (`IsCauchySurfaceFor`) are equal. »

**[g]** `papers/bbs/certificate/curation.toml`, `bbsprop:extension1`, `blocked_on`:
« T-bbs-s6-extension (planned): the inverse limit of a chain of Cauchy embeddings (Zorn) is not in
the library; inputs bbslem:coincide and bbscor:bordgh (both closed) ».

**[r]** Suppose `j : N₁ → N₂` and `j′ : N₂ → N₁` are Cauchy embeddings with `j ∘ i₁ = i₂` and
`j′ ∘ i₂ = i₁`. Then `j′ ∘ j` and `id` are isometric embeddings `N₁ → N₁` that agree on
`i₁(S)`, which is a Cauchy surface of `B₁`. When `B₁` is a particle structure on a T1, second
countable `N₁`, the coincide lemma gives `j′ ∘ j = id`. Dually `j ∘ j′ = id`. So `j` is onto,
and `IsIsometricEmbedding.surjective_iff` turns it into an isometric homeomorphism. This is the
whole content of « $\preceq$ is a partial order » on the quotient. Transitivity needs the
composition of isometric embeddings, which comes from `IsIso.trans`.

The class of extensions is a definitional choice (DEC-213): particle structures (« without
interaction », l.2656), T2 and second countable. These are exactly the coincide lemma's
hypotheses. The static pair of T-bbs-ads-cauchy-embedding is an instance with a strict inequality.

The upper bound of a chain is left with T-bbs-s6-extension. The « inverse limit » is in fact
the directed union along open embeddings. It is Hausdorff (two points lie in a common member).
It is second countable when the chain has countable cofinality. For an uncountable chain this
does not follow from the union alone. It would follow from the splitting `M ≅ S × ℝ`
(`bbscor:splitting`, T-bbs-s6-cauchy, not built), because `S` is fixed. This is a gap in the
proof's « straightforward verification » (`bbsrem:proof_above_sketchy_example`), not a
refutation of `bbsprop:extension1`. The class of extensions could instead drop second
countability, but then the coincide lemma, which needs it, no longer applies. So that closer
target should be specified only after T-bbs-s6-cauchy.

### 3. The homeomorphism type of `E/⟨γ₀⟩`

**[t]** l.1385–1386: « It is homeomorphic to the product of the annulus by the real
line. »

**[l]** `lean-gx/GX/BBS/AdSBTZQuotient.lean` l.68: « **(b) Optional, not done**: « homeomorphic
to the product of the annulus by the real line » ».

**[r]** On `E` we have `t² − y₂² = 1 − x₀² + y₁² > 0`. The map `(x₀, y₁, φ)` has the inverse
`adsLiftE(x₀, ρ cosh φ, (y₁, ρ sinh φ))`, with `ρ = √(1 − x₀² + y₁²)`. The point lies in `E`
because `|ρ sinh φ| < ρ cosh φ`. The map conjugates `γ₀` to `φ ↦ φ + ζ`. Both orbit maps are
open quotient maps (mathlib `isOpenMap_quotient_mk'_mul`, `IsOpenQuotientMap.prodMap`), so the
equivariant homeomorphism descends to
`E/⟨γ₀⟩ ≃ₜ {x₀² − y₁² < 1} × AddCircle ζ`. The strip `{x₀² − y₁² < 1}` is `]−1, 1[ × ℝ`
through `x₀/√(1 + y₁²)`. The printed « annulus × real line » is `(]−1, 1[ × S¹) × ℝ`.

### 4. Not ready

- **The vertex half of `bbsprop:classising`** (scaffold `InteractionClauseOpen`,
  T-bbs-vertex-germ-rigidity-general). N14 § 1 needs a developing map of a lifted singular
  HS-structure's universal cover times `]0, δ[`, and it needs the parabolic case. Neither has
  landed. The gluing of `KStructureGlue` does not supply either one.
- **The maximal common sub-extension of `bbsprop:extension2`** is Zorn on the same order as
  § 2. So it waits on § 2 and on the chain bound.
- **The global hyperbolicity of the gluing** (l.2752–2765) needs a Causality on the gluing.
  `KStructureGlue` gives only its precausality.

### 5. What would settle this entry

- § 1: `HSIsotropic.lean` compiled.
- § 2: `ExtensionOrder.lean` compiled, with antisymmetry up to isometry and the static instance.
  The second-countability point is settled by a proof of the chain bound under the splitting, or
  by a chain of extensions whose union is not second countable.
- § 3: `AdSBTZTopology.lean` compiled.

## N27 (2026-12-04) — after `AdSBTZTopology`, `ExtensionOrder` and `HSIsotropic`: Zorn for `bbsprop:extension1` factorised through lean-causal's abstract developments; a bounded chain of extensions has countable cofinality, so the residual hypothesis is exactly countable cofinality; the sequence bound through the family gluing; the fundamental domain `W̄ ∖ P₁` in the rapidity coordinate; the global isotropic foliations

*The planner's entry, for roadmap targets T-bbs-s6-extension-zorn (new, ready),
T-bbs-kstructure-family-glue (new, ready), T-bbs-ads-btz-fundamental (new, ready),
T-bbs-s6-extension-seq (new, planned), T-bbs-ds-isotropic-foliation (new, planned), and
T-bbs-s6-extension, T-bbs-ads-btz-lines (refined). **[l]** is a verbatim quote of a strict
declaration or docstring of lean-gx or lean-causal at the hub's `HEAD` (4d18d842), with its file
and line. **[t]** is a verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the
planner's reasoning, checked against the declarations it names but not compiled. No earlier entry
is edited.*

### Outcome

- **§ 1.** Zorn for `bbsprop:extension1` needs no new order theory. lean-causal's
  `Causal.AbstractDev` already has Zorn with chains split by cofinality, and lean-gx already
  instantiates it once (`GX.BTZMax`). Morphisms of extensions are unique by the coincide lemma.
  The chain bound splits into a bound for sequences and a hypothesis on chains of uncountable
  cofinality. That hypothesis is **exactly** « every chain of extensions has countable
  cofinality », because a chain with an upper bound in the class has countable cofinality. One
  dispatch **[r]**.
- **§ 2.** The bound for sequences is a family gluing. lean-causal's `Causal.CBG.FamilyGluing`
  has the topology (Hausdorff criterion, second countability for countable families). The
  singular structure on it generalises `KStructureGlue` from pairs to families. One dispatch. The
  sequence bound itself (Causality and Cauchy surface of the union) follows it **[r]**.
- **§ 3.** The fundamental domain `W̄ ∖ P₁` is explicit in the rapidity coordinate of
  `AdSBTZTopology`: the half-planes `P_i` are rapidity level sets, and `γ₀` shifts the rapidity
  by `ζ`. One dispatch **[r]**.
- **§ 4.** The global isotropic foliations are the equivalence relation generated by the plaques.
  The target is specified but left planned, to keep this wave at three.
- **§ 5.** Still without a route: `ℬ ≅ S² × ℝ` (the singular lines `c`, `c₊` of the cut-and-paste),
  the vertex half of `bbsprop:classising`, the maximal common sub-extension of
  `bbsprop:extension2` (it waits on §§ 1–2).

### 1. Zorn, factorised

**[t]** l.2672–2675: « Now, any totally ordered subset
$A$ of $\overline{\mathcal M}$ admits an upper bound in $A$: the inverse limit
of (representants of) the elements of $A$. By Zorn Lemma, we obtain that $\overline{M}$ contains a maximal
element. »

**[l]** `lean-causal/Causal/AbstractDev.lean` l.539–543: « **Zorn on the extension preorder, chains
split by cofinality** (the chain step shared with
`T-abs-curves-extend-second-countable`): if every sequence of extensions has an upper bound, and
every chain with no countable cofinal sequence has one, every development extends to a maximal
one. No coherence and no rigidity is asked: a chain of countable cofinality is bounded through a
cofinal increasing sequence, whose morphisms compose. »

**[l]** `lean-gx/GX/BTZ/MaxExtension.lean` l.66: « (two points lie in one member), second
countable from `RichardsInput`, globally hyperbolic by ». This is the precedent: a strict lean-gx
module (it imports `Causal.AbstractDev`) where Zorn on extensions is closed and second
countability of the union is a carried hypothesis.

**[l]** `lean-gx/GX/BBS/Coincide.lean` l.338–339: « theorem
IsIsometricEmbedding.eq_of_eqOn_isCauchySurfaceFor [T1Space M]
    [SecondCountableTopology M] [T2Space N] (hA : A.IsParticleStructure) {i₁ i₂ : M → N} ».

**[r]** *The developments.* Take `D = ExtensionFor P A C S` (in `Type (u+1)`), the carrier
`e ↦ e.N` (in `Type u`), and as morphisms `e₁ → e₂` the Cauchy embeddings `j` for `i₁(S)` with
`j ∘ i₁ = i₂`. Then AbstractDev's `Extends` is `ExtensionFor.Le`, and `MorphismsCompose` is
the preorder of `ExtensionOrder` (identity and `IsCauchyEmbeddingFor.comp`). `AbstractDev` asks
no universe relation between `D` and the carrier.

*Uniqueness.* Let `j, j′` be two morphisms `e₁ → e₂`. They are isometric embeddings that agree on
`i₁(S)`, and `i₁(S)` is a Cauchy surface of `B₁` for `D₁`. For `P ⊆ extensionTargets`, `N₁` is T2,
second countable and `B₁` is a particle structure, and `N₂` is T2. The coincide lemma above gives
`j = j′`. So `UniqueMorphisms` holds, hence `RigidEndomorphisms`
(`UniqueMorphisms.rigidEndomorphisms`), and a maximal development is inextensible
(`IsMaximal.isInextensible`). Inextensible means every Cauchy embedding out of it over `M` is an
isometric homeomorphism. That is `IsMaximalFor` through `isMax_iff_isMaximalFor`.

*A bounded chain has countable cofinality.* Let `c` be a chain of extensions with an upper bound
`Z` in `P ⊆ extensionTargets`, and let `g_α : N_α → Z` be the morphisms. Their images `O_α` are
open, because isometric embeddings are open partial homeomorphisms with source `univ`. They
increase along `c`, because `α ≤ β` gives `g_α = g_β ∘ j`. Fix a countable basis `ℬ` of `Z`. For
each `B ∈ ℬ` contained in some `O_α`, choose such an `α_B`. Suppose `{α_B}` is not cofinal in
`c`. Then some `α*` of `c` lies strictly above every `α_B`, since `c` is total. For `β ≥ α*`,
`O_β` is the union of the `B ∈ ℬ` it contains, so `O_β ⊆ ⋃ O_{α_B} ⊆ O_{α*} ⊆ O_β`. Let `j` be
the morphism `N_{α*} → N_β`. Then `g_β ∘ j = g_{α*}` with equal images and `g_β` injective, so
`j` is onto. `IsIsometricEmbedding.surjective_iff` makes `j` an isometric homeomorphism, so
`β ≤ α*` (`le_of_isIso`). Hence `α*` is a maximum of `c`, so `{α*}` is cofinal: a
contradiction. Only the second countability of `Z` is used, not the coincide lemma.

*Consequence.* The hypothesis on chains in `exists_isMaximal_of_sequences` is equivalent, for
`P ⊆ extensionTargets`, to `CountableCofinality`: every chain of `ExtensionFor P A C S` has a
countable cofinal subset. If `CountableCofinality` holds, the hypothesis is vacuous. If it fails
for a chain, the hypothesis bounds that chain, and the paragraph above gives countable
cofinality: a contradiction. So `bbsprop:extension1` follows from two statements. `SeqBound`
(every `Le`-increasing sequence has an upper bound) is § 2. `CountableCofinality` is not
supplied by the paper. Neither is assumed silently: the theorem carries both.

*What `CountableCofinality` amounts to.* An uncountable-cofinality chain that is strictly
increasing has a union that is not second countable. Topologically this can happen (`S` times
the long ray is an increasing union of copies of `S × ℝ`). It is excluded by a theorem of
Poincaré–Volterra type: a connected Hausdorff manifold with a continuous map with discrete fibres
into a second countable manifold is second countable (Forster, *Lectures on Riemann Surfaces*,
Lemma 23.2, for surfaces; not archived here, not checked against the source). It would apply to
the universal cover of the regular part through its developing map into `X̃_κ`. That route is a
lead only. It needs the singular lines as well, and `S ∩ sing` closed and discrete in a second
countable `S` is the first step there. This is the second-countability point of N26 § 2,
now located precisely: it is a gap in the « straightforward verification » of
`bbsrem:proof_above_sketchy_example`, not a refutation.

### 2. The bound for sequences: the family gluing

**[l]** `lean-causal/Causal/CBG/FamilyGluing.lean` l.44–45: « * Second countability:
`secondCountableTopology` for `I` countable and every `M i` second
  countable. »

**[l]** `lean-gx/GX/BBS/ExtensionOrder.lean` l.102–104: « * The order does not see the Causalities
beyond the Cauchy clause: `j` need not carry `D₁` to
  `D₂` (an `IsEMorphism` follows, `IsIsometricEmbedding.isEMorphism`), and two extensions with the
  same `(N, B, i)` and different `D` are equivalent. »

**[r]** An increasing sequence `N₀ → N₁ → …` of isometric embeddings is a `FamilyGlueData ℕ`. For
`m ≤ n`, take `U m n = ⊤` and the composite as `φ m n`. For `m > n`, take the range of the
composite and its inverse. `Glued` lives in `Type (max u 0) = Type u`, so the union is an
extension in the universe of `M` and no shrinking is needed. It is Hausdorff when every `N n` is.
The route is `t2Space_iff_isClosed_graph`: each pair gluing identifies all of `N m` into `N n`,
and the graph of a continuous map into a Hausdorff space is closed. It is second countable by
`secondCountableTopology`.

The singular structure on `Glued` is `KStructureGlue`'s construction with `I` pieces in place of
two: the atlas is the charts of every piece read through `ι i⁻¹`, and the singular set is the
union of the images. This generalises the pair gluing, and the pair gluing of `KStructureGlue` is
the case of two pieces. That is T-bbs-kstructure-family-glue.

The sequence bound proper (T-bbs-s6-extension-seq, planned) then needs a Causality on the union
for which `i(S)` is a Cauchy surface. Its first question comes from the quote above. The
morphisms of the order need not carry `D_n` to `D_{n+1}`, so `FamilyGlueData.causality`'s
hypothesis `CompatibleAlong` can fail. A Causality determined by the structure is needed. The
candidates are the chain causality of the glued structure's precausality (DEC-260) or a
restriction of the order to morphisms that carry the Causalities. Once it is chosen, the Cauchy
clause is lean-causal's directed-union argument (`Causality.isCauchySurfaceOn_sSup_of_directedOn`,
`lean-causal/Causal/MaximalZorn.lean`) on the opens `ι n (N n)` of the union.

### 3. The fundamental domain `W̄ ∖ P₁`

**[t]** l.1211–1213: « there is an open domain $P_i$ bounded by $c$ and another component $c_+$ of
$Q_1 \cap Q_2$ in the future of $c$ and which does not intersect another component
of $Q_1 \cap Q_2$. »

**[t]** l.1216–1219: « The union $c \cup c_+ \cup P_1 \cup P_2$ disconnects », then « $\uAdS_3$. One
of these components, denoted $W$, is contained in the future of $c$
and the past of $c_+$. Let $D$ be the other component, containing the future of
$c_+$ and the past of $c$. »

**[t]** l.1380–1382: « Observe that
$\overline{W} \setminus P_1$ is a fundamental domain for the action on $E$ of the group $\langle\gamma_{0}\rangle$ generated
by $\gamma_0$. »

**[r]** `AdSBTZTopology` writes `E ≃ₜ {x₀² − y₁² < 1} × ℝ` through `(x₀, y₁, φ)`, where `φ` is the
rapidity of `(t, y₂) = ρ (cosh φ, sinh φ)`, `ρ > 0`, and `γ₀ⁿ` is `φ ↦ φ + nζ`
(`adsBTZDomainHomeo_smul`). The subspaces containing the plane of `c` are `span(c, v)` with `v`
in the `(t, y₂)`-plane. They are time-like exactly when `v` is time-like there, that is
`v = ±(cosh φ, sinh φ)`, and light-like when `t = ±y₂`. The light-like ones are the half-planes
bounding the wedge `E ∩ 𝒜₀` (AdSDomainGeodesic). So a time-like totally geodesic plane `Q`
through `c̃` meets `E` in exactly one rapidity level set `P(φ)`, the side `ρ > 0`. That is the
paper's `P_i`, the open domain of `Q_i` between `c̃` and `c̃₊`. Hence:

- `γ₀` maps `P(φ)` onto `P(φ + ζ)`, so the gluing of `P₁` to `P₂` by `γ₀` asks `φ₂ = φ₁ + ζ`;
- `W = E ∩ {φ₁ < φ < φ₁ + ζ}`, its closure in `E` is `{φ₁ ≤ φ ≤ φ₁ + ζ}`, and
  `W̄ ∖ P₁ = {φ₁ < φ ≤ φ₁ + ζ}`, which meets every orbit of `φ ↦ φ + ζ` exactly once.

The component clause (l.1216–1219) needs the frontier of `W` in `ũAdS₃`. A frontier point
outside `E` is a limit of points of `W` along which `φ` stays bounded. On the closure of `E`,
`ρ → 0` there, so `x₀² − y₁² → 1`. By AdSDomainGeodesic's description of `E`, such a point is on
`c̃` or `c̃₊`. So the frontier lies in `c̃ ∪ c̃₊ ∪ P₁ ∪ P₂`. Since `W` is connected, it is a
component. This part of the route is the closer's first check. The gluing into `ℬ` (the lines
`c`, `c₊` adjoined) stays without a route.

### 4. The global isotropic foliations

**[t]** l.2026–2027: « Future oriented isotropic directions defines two oriented line fields
on the regular part of $T$, defining two oriented foliations. »

**[l]** `lean-gx/GX/BBS/HSIsotropic.lean` l.60–61: « * **(b) Not here.** The global foliation of
`Reg(T)` as an equivalence relation on `M`, generated by
  the plaques. »

**[r]** Let `x ∼_ε y` be the equivalence relation generated by « `x`, `y` lie in one `ε`-plaque
of one chart of `A` ». Its classes partition `A.regDeSitter`. Each plaque lies in one class,
so the trace of a class on a chart domain is a union of plaques, because the plaques partition
that domain (`isoPlaque_eq_of_mem`). Under an HS-isomorphism, plaques go to plaques through the
chart change (`exists_isoField_chart_change`). On `HS²` with its identity chart, the classes are
the `isoLeaf ε σ`. Nothing new is needed. The extension at the degree-2 space-like singular
points (l.2027–2028) is a statement in the charts of `𝔢(L)`, and it is not in this target.

### 5. What would settle this entry

- § 1: `ExtensionZorn.lean` compiled. It needs uniqueness of morphisms, the countable cofinality
  of bounded chains, and `bbsprop:extension1` under `SeqBound` and `CountableCofinality`, with an
  instance where both are proved. The lead of § 1 on `CountableCofinality` is settled by a
  second-countability theorem for the union of a chain of extensions, or by a strictly increasing
  chain of uncountable cofinality.
- § 2: `KStructureFamilyGlue.lean` compiled with the sequence instance. Then the Causality
  question of T-bbs-s6-extension-seq has to be answered.
- § 3: `AdSBTZFundamental.lean` compiled, the component clause included.
- § 4: the foliation file compiled when the target is dispatched.

## N28 (2026-12-04) — after `ExtensionZorn`, `KStructureFamilyGlue` and `AdSBTZFundamental`: the Causality of a union of extensions is forced, not chosen; the sequence bound split at the localisation of curves; no one-dispatch route to a maximal marked AdS domain; the other component `D` of the tachyon cut

*The planner's entry, for roadmap targets T-bbs-s6-extension-seq-union (new, ready),
T-bbs-ads-btz-other-component (new, ready), T-bbs-ds-isotropic-foliation (made ready, unchanged
scope, N27 § 4), T-bbs-s6-static-maximal (new, planned), and T-bbs-s6-extension-seq,
T-bbs-s6-extension, T-bbs-ads-btz-lines (refined). **[l]** is a verbatim quote of a strict
declaration or docstring of lean-gx or lean-causal at the hub's `HEAD` (859c50e6), with its file
and line. **[t]** is a verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the
planner's reasoning, checked against the declarations it names but not compiled. No earlier entry
is edited.*

### Outcome

- **§ 1.** N27 § 2's « first question » (which Causality the union of a sequence of extensions
  carries) has no freedom in it. The Cauchy clause of an extension pins the precausality of its
  Causality to the structure's, and a Causality is its precausality plus propositions. So the
  union's Causality is `adsTimelikeCausality` of the glued structure, and the morphisms of the
  order carry the Causalities automatically. No ruling is needed for it **[r]**.
- **§ 2.** The sequence bound is split at the localisation of curves. First (ready): the union of
  an increasing sequence of extensions, its forced Causality, and the fact that every causal
  relation of the union already holds in one member. Then (planned): the Cauchy clause through
  lean-causal's directed-union theorem, which asks antisymmetry of `≤` on the union. That
  antisymmetry follows from the members' causality, which `extensionTargets` does not contain.
  Carrying `D.IsCausal` in the class is a definitional choice with a precedent
  (`CauchyImageClosed`) **[r]**.
- **§ 3.** (c) of the caller's list: a genuine instance of `SeqBound ∧ CountableCofinality`
  through a maximal marked domain has no one-dispatch route. The static domain of `ũAdS₃` marked
  by `θ = 0` is the natural candidate. Its maximality among particle targets needs two statements
  the library does not have **[r]**.
- **§ 4.** The other component `D` of the tachyon cut (l.1218–1219) has a coordinate route in the
  hemisphere picture of `AdSCoverFutures` **[r]**.

### 1. The Causality of the union is forced

**[l]** `lean-gx/GX/BBS/CauchySurface.lean` l.99–101: « def IsCauchySurfaceFor (C : Causal.Causality M) (S : Set M) : Prop :=
  C.toPrecausality = A.precausality ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
    C.IsAcausal S ∧ C.IsAchronal S ∧ C.IsCauchySurface S »

**[l]** `lean-causal/Causal/Causality.lean` l.74–77: « A **causality** on `M` (`defi:causalite`): a precausality whose chronological relation is
contained in the causal one, axiom (c), and is open. -/
@[ext]
structure Causality (M : Type u) [TopologicalSpace M] extends Precausality M where »

The three further fields (l.78–83) are propositions: `le_of_lt`, `isOpen_lt_right`,
`isOpen_lt_left`.

**[l]** `lean-gx/GX/BBS/TimelikeCausality.lean` l.853–854: « theorem adsTimelikeCausality_toPrecausality (hA : A.HasTimelikeLines) :
    (A.adsTimelikeCausality hA).toPrecausality = A.precausality := rfl »

**[l]** `lean-gx/GX/BBS/ExtensionOrder.lean` l.102–104: « * The order does not see the Causalities
beyond the Cauchy clause: `j` need not carry `D₁` to
  `D₂` (an `IsEMorphism` follows, `IsIsometricEmbedding.isEMorphism`), and two extensions with the
  same `(N, B, i)` and different `D` are equivalent. »

**[r]** For an extension `e`, `e.isCauchy` contains `e.B.IsCauchySurfaceFor e.D (e.i '' S)`, whose
first clause is `e.D.toPrecausality = e.B.precausality`. Two Causalities with the same
precausality are equal, by `Causality.ext` and proof irrelevance on the three propositional
fields. So `e.D` is a function of `(N, B)`. For a particle structure, `IsParticleStructure.hasTimelikeLines`
gives `HasTimelikeLines`, and `e.D = e.B.adsTimelikeCausality _`. The « different `D` » of the
quote above cannot occur. Its first sentence is true, but it does not obstruct anything: every
isometric embedding is an `IsEMorphism` for these Causalities. N27 § 2's worry was that
`FamilyGlueData.causality` needs `CompatibleAlong`. That worry is moot, because the union's
Causality is not glued from the members' Causalities. It is the Causality of the glued structure,
`(seqGlue _).adsTimelikeCausality _`, with `HasTimelikeLines` from `IsParticleStructure.familyGlue`.
This is forced by the definition of record, not chosen. DEC-213 is not invoked.

### 2. The sequence bound, split at the localisation of curves

**[l]** `lean-causal/Causal/MaximalZorn.lean` l.93–96: « theorem isCauchySurfaceOn_sSup_of_directedOn [T2Space M] {𝒰 : Set (Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰)
    (hanti : ∀ ⦃x y : M⦄, C.le (sSup 𝒰) x y → C.le (sSup 𝒰) y x → x = y)
    (hU : ∀ U ∈ 𝒰, C.IsCauchySurfaceOn U S) : C.IsCauchySurfaceOn (sSup 𝒰) S := by »

**[l]** `lean-gx/GX/BBS/CauchyImageClosed.lean` l.61: « | `M'` causal (implicit in the paper's globally hyperbolic setting) | ⚠ carried `D.IsCausal`, as in `isCauchySurface_image` | »

**[r]** *Localisation.* Let `B` be a singular κ-structure on `N` and `𝒰` a directed family of opens
with `sSup 𝒰 = ⊤`. Then `B.precausality.le ⊤ x y` holds iff `B.precausality.le U x y` for some
`U ∈ 𝒰`, and likewise for `lt`. The relation is `TransGen (CurveJoin …)`
(`precausality_le_iff`), so a witness is finitely many curves. Each one has a compact image on
its parameter interval, so it lies in one member, and directedness gives one member for all of
them. This holds for every directed open cover; the sequence case is one instance. With
`𝒰 = {range ι n}`, the transfer through the isometric embedding `ι n`
(`IsIso.isCurve_symm_comp`, `transGen_curveJoin_symm`, as in `precausality_restrictOpens_le_iff`)
turns « `le (range ι n)` in the union » into « `le ⊤` in `N n` ».

*Consequences, all from the localisation.* (a) The union is causal if every member is. (b) `i(S)`
is acausal and achronal for the union's Causality, because it is so in every member and
`ι n ∘ i_n = i`. (c) `i(S)` is `B`-acausal, for FutPast's curves, by the same compactness. (d) `i(S)`
is a space-like surface by `IsIso.isSpacelikeSurface_image` through `ι 0`. This is
T-bbs-s6-extension-seq-union.

*The Cauchy clause.* Then `D.IsCauchySurfaceOn (range ι n) (i '' S)` is the member's Cauchy
surface carried through the isometric homeomorphism onto the open `range ι n`
(`RestrictCauchy.isCauchySurfaceOn_restrict_toSubtype_iff`, lean-causal's transport along a causal
isomorphism). The quote above then gives `D.IsCauchySurface (i '' S)`, once `hanti` holds. By (a),
`hanti` holds when every member is causal. `extensionTargets` does not ask this, and no theorem
of the hub derives causality from a Cauchy surface of a singular κ-structure. The paper's route
to it is `bbsprop:ghtime` (a Cauchy time function), which is T-bbs-s6-cauchy on T-bbs-s6-stable.
So T-bbs-s6-extension-seq proves `SeqBound` for the class `extensionTargets ∧ D.IsCausal`. It can
use `extensionTargets` itself only if the closer derives the members' causality. This class is a
definitional choice: the theorems of `ExtensionOrder` and `ExtensionZorn` are already stated for
any `P ⊆ extensionTargets`, and `CauchyImageClosed` carries `D.IsCausal` on the same grounds. It is
named for a delegated DEC row so that the maximality obtained (`IsMaximalFor` relative to the
causal class) is the one of record.

### 3. A maximal marked AdS domain: no one-dispatch route

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean` l.516–517: « **The domain `{|θ| + d(Y, Y₀) < π/2}` of `ũAdS₃`** (`Y₀` the pole over `y = 0`): the domain
of dependence of the slice `θ = 0` (N21 § 2). »

**[l]** `lean-gx/GX/BBS/ExtensionZorn.lean` l.76–77: « the obstruction is a maximality theorem for an explicit marked AdS
  domain (every Cauchy embedding of it into a Hausdorff, second countable particle structure onto) »

**[r]** Candidate: `(adsStaticDomain, θ = 0)`. If it is maximal for the class `P`, then
`seqBound_countableCofinality_of_isMaximalFor` gives both hypotheses for its extensions, and its
identity is the top. The usual Lorentzian argument has two steps, and neither is in the hub.

1. *No singular line in a target.* Let `i` be a Cauchy embedding into a particle target `N`. A
   singular point of `N` lies on a time-like singular line. If a maximal such line, as a causal
   curve of `D`, is inextensible, it meets `i(S)`. But `i(S)` is regular, since `ũAdS₃` has no
   singular point. So `N` would be regular. The inextensibility of a maximal singular line is not
   proved anywhere (FutPastLine and SingularLineCurves work at a line point, not along a whole
   line).
2. *Uniqueness of the development.* A regular AdS spacetime with a Cauchy surface isometric to `ℍ²`
   that contains `D(ℍ²)` must equal it. This is the uniqueness of the maximal globally hyperbolic
   development for constant curvature. It needs the splitting `N ≅ S × ℝ` (`bbscor:splitting`,
   T-bbs-s6-cauchy) and a developing map of a simply connected regular κ-structure into `ũAdS₃`
   that is injective on `N`. Neither is in lean-gx.

The cheap alternative is a contrived class whose extensions of the static base form finitely many
isometry classes. It still needs an isometric embedding of a connected domain of `ũAdS₃` into
`ũAdS₃` to be the restriction of an isometry, and the class it gives is not one the paper uses.
So no instance target is made ready. T-bbs-s6-static-maximal (planned) records steps 1–2 as the
route.

### 4. The other component `D`

**[t]** l.1216–1219: « The union $c \cup c_+ \cup P_1 \cup P_2$ disconnects », then « $\uAdS_3$. One
of these components, denoted $W$, is contained in the future of $c$
and the past of $c_+$. Let $D$ be the other component, containing the future of
$c_+$ and the past of $c$. »

**[l]** `lean-gx/GX/BBS/AdSCoverFutures.lean` l.657–658: « /-- **`I⁺(z) = {w | d(Y_z, Y_w) < θ_w − θ_z}`** in `ũAdS₃`. -/
theorem iplus_adsCover (z : AdSCover 2) : »

**[l]** `lean-gx/GX/BBS/AdSBTZFundamental.lean`, SCOPE (a): « the component `D`. » (under « Not here »).

**[r]** `c̃` lies in `{θ = 0}` and `c̃₊` in `{θ = π}`, and the closed hull `adsBTZWHull` lies in
`{0 ≤ θ ≤ π}`. So `I⁺(c̃₊) ⊆ {θ > π}` and `I⁻(c̃) ⊆ {θ < 0}`, through `iplus_adsCover` (the angle
increases strictly along a chronological relation). These two open slabs are path connected and
miss the cut and `W̄`. In hemisphere coordinates, with `d = d(Y, Y(c̃))` and `d < π/2` on the open
hemisphere, `E = {d < θ < π − d}`. So `ũAdS₃ ∖ Ē` has two pieces, a lower one `{θ < d}` and an
upper one `{θ > π − d}`, and they do **not** meet. They are joined through `E ∖ W̄`. Its two parts,
`{φ > φ₁ + ζ}` and `{φ < φ₁}`, are connected, because they are rapidity strips under
`adsBTZDomainHomeo`. Each reaches the light-like frontier of `E` off `c̃ ∪ c̃₊`, where the rapidity
tends to `±∞`, so those frontier points are outside the hull. Each such frontier half-plane
borders both the lower and the upper piece. So `D := ũAdS₃ ∖ (W̄ ∪ cut)` is connected. It is
then the second and last component: the complement of the cut is exactly `W ∪ D`, and
`frontier_adsBTZW_subset` makes `W` clopen there. It contains `I⁺(c̃₊) ∪ I⁻(c̃)`, and its closure
contains `P₁ ∪ P₂`, which the gluing of l.1222–1223 needs. The connectedness of `D` is the
closer's first check. If it fails, the closer proves the containments and discloses the
component count.

### 5. What would settle this entry

- § 1: the union target compiled with `D` defined as `adsTimelikeCausality` and the uniqueness
  `D' = D` for every Causality `D'` with `D'.toPrecausality = B.precausality`.
- § 2: the localisation lemma compiled for every directed open cover; then the Cauchy clause, and a
  DEC row fixing the causal class, or a proof that a Cauchy surface makes these spacetimes causal
  (which would make the class `extensionTargets` itself).
- § 3: either the inextensibility of a maximal time-like singular line together with MGHD
  uniqueness for regular κ = −1 structures, or a strictly increasing chain of extensions of
  uncountable cofinality (which would refute `CountableCofinality` for that class).
- § 4: `AdSBTZOtherComponent.lean` compiled, the connectedness included.

## N29 (2026-12-04) — after `ExtensionSeqUnion`, `AdSBTZOtherComponent` and `HSIsotropicFoliation`: the sequence bound closes under DEC-279 with no change to `ExtensionZorn`; the regular part of the tachyon spacetime as a pair gluing of `D` with a rapidity strip; the time orientation of the isotropic leaves, and why a closed oriented leaf is a CCC

*The planner's entry, for roadmap targets T-bbs-s6-extension-seq (made ready, refined),
T-bbs-ads-tachyon-regular (new, ready), T-bbs-ds-isotropic-orient (new, ready), and
T-bbs-ads-btz-lines (refined). **[l]** is a verbatim quote of a strict declaration or docstring of
lean-gx or lean-causal at the hub's `HEAD` (dac42e60), with its file and line. **[t]** is a
verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The Cauchy clause of the union of a sequence and `SeqBound` for DEC-279's class have a
  route made of existing lemmas. `ExtensionZorn` needs no change: its class is already a
  parameter `P` with `P ⊆ extensionTargets` as a hypothesis, and DEC-279's class satisfies it by
  `And.left` **[r]**.
- **§ 2.** The tachyon gluing of l.1222–1223 has a route for its regular part. Glue `D` to an open
  rapidity strip around `P₁` along the identity below `P₁` and `γ₀` above it. The two singular
  lines `c`, `c₊` are not built **[r]**.
- **§ 3.** The time orientation of the isotropic leaves (l.2041) is the causal order `DSLe` of
  `dS²` read in charts, because a leaf is a null geodesic. A chain of future-oriented arcs that
  returns to its start is a closed causal curve, so in a surface without CCC (l.2044) the
  oriented leaf relation is antisymmetric **[r]**.

### 1. The sequence bound under DEC-279

**[l]** `lean-causal/Causal/MaximalZorn.lean` l.93–96 (quoted in N28 § 2):
« theorem isCauchySurfaceOn_sSup_of_directedOn [T2Space M] {𝒰 : Set (Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰)
    (hanti : ∀ ⦃x y : M⦄, C.le (sSup 𝒰) x y → C.le (sSup 𝒰) y x → x = y)
    (hU : ∀ U ∈ 𝒰, C.IsCauchySurfaceOn U S) : C.IsCauchySurfaceOn (sSup 𝒰) S := by »

**[l]** `lean-causal/Causal/Properties.lean` l.95: « def IsCausal : Prop := ∀ ⦃x y : M⦄, C.le ⊤ x y → C.le ⊤ y x → x = y »

**[l]** `lean-causal/Causal/CauchyExtension.lean` l.364–368: « /-- **Cauchy surfaces are transported** along a morphism injective on `W`: `S ⊆ V` is a Cauchy
surface of `V` iff `φ(S)` is a Cauchy surface of `φ(V)`. -/
theorem isCauchySurfaceOn_image_iff (h : IsEMorphismOn C D W φ) (hinj : InjOn φ W)
    {V : Opens M} (hVW : V ≤ W) {U : Opens N} (hU : (U : Set N) = φ '' V) {S : Set M}
    (hS : S ⊆ V) : C.IsCauchySurfaceOn V S ↔ D.IsCauchySurfaceOn U (φ '' S) := by »

**[l]** `lean-gx/GX/BBS/ExtensionSeqUnion.lean` l.490–491: « /-- **The union is causal if every member is.** -/
theorem seqCausality_isCausal (hc : ∀ n, (e n).D.IsCausal) : (seqCausality he hP).IsCausal := by »

**[l]** `lean-gx/GX/BBS/ExtensionZorn.lean` l.410–413: « theorem exists_le_maximal
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    (hseq : SeqBound P A C S) (hcof : CountableCofinality P A C S) (e : ExtensionFor P A C S) : »

**[r]** Let `P N B D := extensionTargets N B D ∧ D.IsCausal` (DEC-279). The theorems of
`ExtensionZorn` are stated for any `P` with `hP`, and `hP` holds here by `And.left`. So the
caller's question has the answer « no change to `ExtensionZorn` ». For a monotone `e : ℕ → ExtensionFor P A C S`:

1. `𝒰 = range (seqData he).O` (or the opens `range ι n`) is directed with `sSup = ⊤`
   (`directedOn_range_ofSeq_O`, `sSup_range_ofSeq_O`).
2. `ι n` is an isometric embedding, hence an `IsEMorphism` (`isEMorphism_seqι`) injective on `⊤`.
   The member's `(e n).D.IsCauchySurface ((e n).i '' S)` is carried by the quote above (with
   `W = V = ⊤`, `U = range ι n`) to `seqCausality.IsCauchySurfaceOn (range ι n) (seqI '' S)`,
   using `seqι_comp_i`. If `IsEMorphismOn` is not what `isEMorphism_seqι` gives literally, the
   bridge is the one `RestrictCauchy` and `CauchyConvex` already use.
3. `hanti` is `seqCausality_isCausal`, since every member is causal by membership in `P`.
4. Then `seqCausality.IsCauchySurface (seqI '' S)`. With the clauses of `ExtensionSeqUnion`
   (acausal, achronal, `B`-acausal, space-like, and the precausality equal by definition), this is
   `IsCauchySurfaceFor`. So `seqI` and every `ι n` are Cauchy embeddings, the union is an element
   of `ExtensionFor P A C S` (`seqUnion_extensionTargets` and `seqCausality_isCausal` for `mem`),
   and `e n ≤` the union through `ι n`. That is `SeqBound P A C S`.
5. `exists_le_maximal` with `hseq` discharged gives `bbsprop:extension1` for DEC-279's class,
   modulo `CountableCofinality` alone.

This is one dispatch, `lean-gx/GX/BBS/ExtensionSeq.lean`. The instance is the static base: its
sequences are in the causal class (`adsStaticStepSeq_isCausal_mem`), and the union of
`adsStaticStepSeq` is now an upper bound in `ExtensionFor`.

### 2. The regular part of the tachyon spacetime

**[t]** l.1218–1223: « Let $D$ be the other component, containing the future of
$c_+$ and the past of $c$. Consider the closure of $D$, and
glue $P_1$ to $P_2$ by a hyperbolic isometry of $\uAdS_3$ fixing every point », then « in $c$ and $c_+$. The resulting spacetime % »

**[t]** l.1226–1227: « lines, still denoted by $c$, $c_+$, and is locally modeled on $\AdS_3$ on the complement of these lines. »

**[l]** `lean-gx/GX/BBS/AdSBTZOtherComponent.lean` l.485–487: « theorem adsBTZOther_inter_domain (φ₁ : ℝ) {ζ : ℝ} (hζ : 0 < ζ) :
    adsBTZOther φ₁ ζ ∩ adsGeodDomain =
      {w | w ∈ adsGeodDomain ∧ (adsRapidity w < φ₁ ∨ φ₁ + ζ < adsRapidity w)} := by »

**[l]** `lean-gx/GX/BBS/AdSBTZQuotient.lean` l.307–308: « theorem adsRapidity_adsBTZMap (ζ : ℝ) {w : AdSCover 2} (hw : w ∈ adsGeodDomain) :
    adsRapidity (adsBTZMap ζ w) = adsRapidity w + ζ := by »

**[l]** `lean-gx/GX/BBS/AdSBTZQuotient.lean` l.500–503: « /-- **Every `γ₀ⁿ` is an isomorphism of `E`**: in any two charts of the maximal atlas it reads as
an element of `G₋₁`. -/
theorem isIso_adsBTZStructure_smul (ζ : ℝ) (n : Multiplicative ℤ) :
    (adsBTZStructure ζ).IsIso (adsBTZStructure ζ) »

**[l]** `lean-gx/GX/BBS/KStructureGlue.lean` l.452–456: « /-- **The glued structure lives on a Hausdorff space iff `M₁`, `M₂` are Hausdorff and there is no
pair of corresponding boundary points.** -/
theorem t2Space_glue_iff (h₁ : B.IsIsoEmbedding A₁ j₁) (h₂ : B.IsIsoEmbedding A₂ j₂) :
    T2Space (Causal.Gluing j₁ j₂) ↔ T2Space M₁ ∧ T2Space M₂ ∧
      ∀ x y, ¬ (x ∈ frontier (range j₁) ∧ y ∈ frontier (range j₂) ∧ »

**[r]** *The isometry.* `γ₀ = adsBTZGamma ζ` (the boost `diag(1, B_ζ)`) fixes `c` pointwise
(`adsBTZGamma_fixes_geod`) and shifts the rapidity by `ζ`, so it sends `P₁ = P(φ₁)` onto
`P₂ = P(φ₁ + ζ)` (`adsBTZ_smul_halfPlane`). The hyperbolic isometries fixing `c` pointwise in the
identity component form the boost group of the time-like plane orthogonal to `c`, and only the
boost of rapidity `ζ` sends `P₁` onto `P₂`. Its lift `adsBTZMap ζ` is the one that fixes `c̃`. So
the printed « hyperbolic isometry » is `γ₀`, up to the normalisation already ruled at the
geodesic of record (DEC-275 (b)).

*The construction.* Take `0 < δ ≤ ζ` and the open strip `X = E ∩ {φ₁ − δ < φ < φ₁ + δ}`, and
`Y = X ∖ P₁ = Y⁻ ⊔ Y⁺` (the parts below and above `P₁`). Then `Y⁻ ⊆ D` by the first quote, and
`γ₀(Y⁺) ⊆ {φ₁ + ζ < φ < φ₁ + ζ + δ} ⊆ D` by the first two. Put `j₂ : Y → X` the inclusion and
`j₁ : Y → D` the identity on `Y⁻` and `γ₀` on `Y⁺`. Then `j₁` is injective (disjoint images),
an open embedding, and an isomorphism of the restricted structures, because `Y⁻`, `Y⁺` are
disjoint opens and `γ₀` is an isomorphism of `E` (third quote, restricted). `KStructureGlue.glue`
gives a regular (`sing = ∅`) AdS structure on `T = Gluing j₁ j₂`.

*Hausdorff.* By the fourth quote, we need that no pair `(x ∈ D, y ∈ X)` is a corresponding
boundary pair. Such a `y` lies in the frontier of `Y` in `X`, which is `P₁ ∩ X`. Points `w ∈ Y`
near `y` with `j₁ w` near `x` lie either in `Y⁻`, where `j₁ w = w → y ∈ P₁`, which is not in `D`,
or in `Y⁺`, where `j₁ w = γ₀ w → γ₀ y ∈ P₂`, which is not in `D`. Both contradict `x ∈ D`, by the
Hausdorffness of `ũAdS₃`. So `T` is Hausdorff.

*The printed picture.* `Φ : D ∪ P₁ ∪ P₂ → T` is `ι₁` on `D`, `ι₂` on `P₁`, and `ι₂ ∘ γ₀⁻¹` on
`P₂`. It should be continuous for the subspace topology of `ũAdS₃`, surjective, and identify
exactly `p ∈ P₁` with `γ₀ p ∈ P₂`. That is « the closure of `D`, `P₁` glued to `P₂` », minus
the lines `c`, `c₊`, which `D̄` contains (`adsBTZCut_subset_closure`) and which are not added.
Whether `Φ` is a quotient map is the closer's check. The same construction with `W` in place of
`D` (`γ₀` on the part below `P₁`, the identity above) gives the regular part of `ℬ`. Its
comparison with `E/⟨γ₀⟩` (`adsBTZ`) is not required.

*Not here.* The singular lines: a chart at a point of `c` in the tachyon spacetime is a centred
neighbourhood isomorphic to one of the vertex of `e(𝔢(L))`, `L` the degree-2 space-like link.
The tachyon link itself is `GX.exists_tachyon_wedge` (T-bbs-tachyon-links), but no chart of the
glued space at `c` is built. That would be a later target, after this one.

### 3. The time orientation of the isotropic leaves

**[t]** l.2026–2027: « Future oriented isotropic directions defines two oriented line fields
on the regular part of $T$, defining two oriented foliations. »

**[t]** l.2041: « Let $c: \R \to L$ be a parametrization of a leaf $L$ of $\cF_i$, increasing with respect to the time orientation. »

**[t]** l.2044: « By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: »

**[l]** `lean-gx/GX/BBS/HSIsotropic.lean` l.305–307: « /-- **The leaf clause**: `minkQ (σ + s n) = minkQ σ` for `n` null and orthogonal to `σ`. -/
theorem minkQ_add_smul_of_isIsoNull (hn : IsIsoNull σ n) (s : ℝ) :
    Causal.Flat.minkQ (σ + s • n) = Causal.Flat.minkQ σ := by »

**[l]** `lean-gx/GX/BBS/HSCausal.lean` l.162–164: « def DSLe (σ τ : HS 2) : Prop :=
  σ ∈ HS.piece 2 .deSitter ∧ τ ∈ HS.piece 2 .deSitter ∧
    Causal.Flat.IsFutureCausal (dsHat τ - dsHat σ) »

**[l]** `lean-gx/GX/BBS/HSIsotropicFoliation.lean` l.167–170: « def IsoArc (A : SingularHSStructure M) (ε : ℝ) (x y : M) : Prop :=
  ∃ e ∈ A.atlas, e x ∈ HS.piece 2 .deSitter ∧ ∃ (c : ℝ → M) (a b : ℝ),
    ContinuousOn c (uIcc a b) ∧ c a = x ∧ c b = y ∧
      ∀ t ∈ uIcc a b, c t ∈ e.source ∧ e (c t) ∈ isoLeaf ε (e x) »

**[r]** `dsHat` is invariant under positive rescaling. With the leaf clause above,
`dsHat [σ + s n] = (σ + s n) / √(Q σ)`. So `dsHat [σ + s' n] − dsHat [σ + s n] = (s' − s) n / √(Q σ)`.
`n = isoDir ε σ` has first coordinate `1` (`isoDir_fst`) and is null, so it is future light-like.
Hence `s ≤ s'` iff `DSLe [σ + s n] [σ + s' n]`. The leaf is a future null geodesic of `dS²`, and
its time orientation is `DSLe` restricted to it, a total order on the leaf. Read in charts:

- a *future arc* is an `IsoArc` with `a ≤ b` along which `t ≤ t'` gives `DSLe (e (c t)) (e (c t'))`;
- every `IsoArc x y` gives a future arc from `x` to `y` or from `y` to `x`. Pull back the segment of
  the leaf between `e x` and `e y` by `e.symm`; it lies in `e '' c([a, b]) ⊆ e.target` by
  connectedness;
- so `IsoLeafRel` is the equivalence relation generated by the oriented relation
  `IsoFutLeafRel = TransGen (future arcs)`;
- an HS-isomorphism reads in charts as elements of `SO₀(1,2)`, which preserve `DSLe`. So it
  preserves future arcs.

A closed chain `x → … → x` of future arcs, one of them non-constant, concatenates into a
non-constant periodic curve. At a junction, both pieces read in one chart near the junction
point, and `DSLe` is transitive (a sum of future causal vectors is future causal). So it is an
`IsFutureCausalCurve` with period 1, which is a CCC. Hence in a surface with `¬ A.HasCCC` (the
assumption l.2044 recalls), `IsFutLeafRel` is antisymmetric on `A.regDeSitter`, and every leaf is
totally ordered by its time orientation, the order l.2041 parametrises by. This is the first
input of `bbscor:Lclosed` that does not need Poincaré–Bendixson (DEC-215 names that as a cited
input). Whether every leaf is then homeomorphic to `ℝ` (an injective increasing parametrisation)
is not asked here.

*Not here.* The extension at degree-2 space-like singular points (l.2027–2028). It needs a chart
of `𝔢(L)` at its apex in which the leaves are straight, i.e. a continuous conjugation of the boost
holonomy on the two null half-lines. No route is written.

### 4. What would settle this entry

- § 1: `ExtensionSeq.lean` compiled with `SeqBound` for DEC-279's class and `bbsprop:extension1`
  modulo `CountableCofinality` alone.
- § 2: `AdSTachyonGlue.lean` compiled with `T` Hausdorff and regular, and `Φ` identifying exactly
  `P₁ ∋ p ~ γ₀ p ∈ P₂`; or a corresponding boundary pair, which would refute the Hausdorff
  argument above.
- § 3: `HSIsotropicOrient.lean` compiled with the CCC from a closed oriented chain; or a closed
  chain of future arcs that is not a CCC, which would show that the junction argument fails.

## N30 (2026-12-04) — after `ExtensionSeq`, `AdSTachyonGlue` and `HSIsotropicOrient`: `CountableCofinality` has an honest route, the paper's inverse limit for every chain followed by a Geroch-type second countability; quotients of HS-structures are `KStructureQuotient` as it stands; the totality of the leaf order is a continuation argument; the singular lines of § 3.7 are one wedge construction, with no chart route yet

*The planner's entry, for roadmap targets T-bbs-s6-extension-chain (new, ready),
T-bbs-s6-geroch-regular (new, ready), T-bbs-hs-quotient-misner (new, ready),
T-bbs-ds-isotropic-total (new, planned), T-bbs-s6-line-inextensible, T-bbs-s6-geroch-lines,
T-bbs-s6-countable-cofinality, T-bbs-ads-wedge-chart (new, planned), and T-bbs-s6-extension,
T-bbs-s6-static-maximal (refined). **[l]** is a verbatim quote of a strict declaration or docstring
of lean-gx or lean-causal at the hub's `HEAD` (c4ea76ff), with its file and line. **[t]** is a
verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** (a) of the caller's list. `CountableCofinality` has a route that uses no new mathematics
  beyond what lean-causal already proved for flat spacetimes. It has three parts. (i) The union of
  an arbitrary chain, which is the paper's « inverse limit », with `CountableCofinality`
  equivalent to the second countability of these unions (ready). (ii) Geroch's theorem for the
  regular part, through the developing map into `ũAdS₃ = ℝ × ℝ²` and lean-causal's core (ready).
  (iii) The singular lines, countably many because each meets the second countable Cauchy surface
  (planned: their global development is not built at κ = −1) **[r]**.
- **§ 2.** (c). `SingularHSStructure` and `SingularChartStructure (lorentz 2) (HS 2)` have the
  same fields and the same isomorphisms. So the quotient of an HS-structure is
  `KStructureQuotient` through a bridge, with nothing new to define. The Misner-type quotient of
  `{v > 0} ⊆ dS²` by a boost has a closed null leaf, and `hasCCC_of_isoFutArc_cycle` fires on
  it **[r]**.
- **§ 3.** (d). Totality under `T2Space M` is a fork/join continuation argument. The route is
  written; the target is held planned only to keep this plan at three ready lean-gx targets
  **[r]**.
- **§ 4.** (b). The tachyon lines, the Misner line of l.1349–1355 and ℬ's lines are one wedge
  construction. Its completed space is a first piece. The chart at a line point has no written
  route **[r]**.

### 1. `CountableCofinality`: the route

**[t]** l.2672–2674: « Now, any totally ordered subset
$A$ of $\overline{\mathcal M}$ admits an upper bound in $A$: the inverse limit
of (representants of) the elements of $A$. »

**[l]** `lean-gx/GX/BBS/ExtensionSeq.lean` l.64–66: « * **Not proved: `CountableCofinality`** (every chain of extensions has a countable cofinal subset).
  The paper does not supply it; it is a Poincaré–Volterra type statement (N27 § 1), not in the
  library. `bbsprop:extension1` stays partial. »

**[l]** `lean-gx/GX/BBS/ExtensionZorn.lean` l.239–243: « theorem mor_unique
    (hP : ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N)
      (D : Causal.Causality N), P N B D → extensionTargets N B D)
    {e₁ e₂ : ExtensionFor P A C S} {j j' : e₁.N → e₂.N} (hj : Mor e₁ e₂ j) (hj' : Mor e₁ e₂ j') :
    j = j' := by »

**[l]** `lean-causal/Causal/Flat/SecondCountable.lean` l.241–243: « /-- **The core theorem.** A preconnected Hausdorff space with a local homeomorphism into a
separable real normed space is second countable. -/
theorem secondCountableTopology_of_isLocalHomeomorph [NormedSpace ℝ E] [T2Space N] [PreconnectedSpace N] »

**[l]** the same file, l.78: « Separability alone of `M` is never used, and does not suffice (Prüfer surface): what is used is »

**[l]** `lean-causal/Causal/Remarks/SingularRowsSecondCountable.lean` l.39–41: « * **(d)** `isLindelof_component`; `existsUnique_mem_component_inter`: each component meets every
  Cauchy surface in exactly one point, being the range of an inextensible causal curve over `ℝ`
  (`SFALine.line`, `SFAMassiveLine.massive_line`). »

**[l]** `lean-gx/GX/BBS/Coincide.lean` l.100–101: « theorem kGroup_eq_of_eqOn_open {κ : ℝ} {g g' : kGroup κ 2} {V : Set (kModel κ 2)}
    (hV : IsOpen V) (hne : V.Nonempty) (h : ∀ q ∈ V, g • q = g' • q) : g = g' := by »

**[l]** `lean-gx/GX/BBS/AdSCover.lean` l.124: « def AdSCover (d : ℕ) : Type := ℝ × EuclideanSpace ℝ (Fin d) », and
l.303: « theorem isCoveringMap_adsCover : IsCoveringMap (adsCover (d := d)) := by »

**[l]** `lean-gx/GX/Structure/Developing.lean` l.454–457: « theorem developing_theorem [IsAnalyticAction G X] (hM : SemilocallySimplyConnected M) (x₀ : M) :
    letI := coverChartedSpace X hM x₀
    ∃ (dev : UniversalCover M x₀ → X) (hol : Deck (UniversalCover.proj M x₀) →* G),
      IsGXMorphism G X dev ∧ IsLocalHomeomorph dev ∧ »

**[r]** *Is there an honest route?* Yes. N27 § 1 named Poincaré–Volterra as « a lead only ».
lean-causal has since done the flat case in full. The core theorem above is Poincaré–Volterra for
local homeomorphisms into a separable normed space. `SingularRowsSecondCountable` adds the
singular lines through a Cauchy surface. Both transfer to κ = −1, and the route has three parts.

*(i) The inverse limit of a chain (ready, `ExtensionChain.lean`).* `mor_unique` makes the
morphisms of a chain unique, so they compose coherently and satisfy the cocycle condition. A chain
is then a `FamilyGlueData` indexed by itself. For `α ≤ β`, take `U α β = ⊤` and `φ = j_αβ`.
Otherwise take the range of `j_βα` and its inverse. This is `ofSeq` with `ℕ` replaced by the
chain. The glued space has the following properties:

- It is Hausdorff. In `familyGlue_t2Space_iff` the `φ`-side frontier is that of a full range,
  so it is empty.
- It is a particle structure.
- It carries the forced Causality (N28 § 1). That Causality is causal when the members are, by
  the localisation of N28 § 2, which ExtensionSeqUnion states for every directed family.
- `i(S)` is a Cauchy surface of it, by ExtensionSeq § 0 on the directed opens `range ι α`.

Only second countability is missing. If the union is second countable, the Lindelöf argument of
`exists_countable_cofinal_of_bounded` runs inside the union and gives a countable cofinal subset.
That argument needs only a second countable space receiving the chain by compatible open
embeddings, not an element of the class. Conversely, countable cofinality makes the union a
countable union of second countable opens. So `CountableCofinality` is equivalent to the second
countability of the union of every chain. That union is exactly the paper's inverse limit. The
union lives in `Type (u+1)`. Nothing in the equivalence asks it to be an element of
`ExtensionFor`, so the universe does not obstruct.

*(ii) The regular part (ready, `GerochRegular.lean`).* Take a connected, Hausdorff, regular
κ = −1 structure. `kGroup_eq_of_eqOn_open` is rigidity on every nonempty open set, and its case
`V = univ` is faithfulness. These give the `IsAnalyticAction` instance whose absence AdSGeodesics'
SCOPE (c) records (kb/0379 was written before Coincide proved the open-set form). The regular part
is then a `(G₋₁, X₋₁)`-manifold. It is semilocally simply connected, because composing its charts
with local inverses of the covering `adsCover` gives an atlas over the normed space `ℝ × ℝ²`.
`developing_theorem` gives `dev : M̃ → X₋₁`, a local homeomorphism. `M̃` is simply connected and
locally path connected, so `dev` lifts through `adsCover` to `AdSCover 2 = ℝ × EuclideanSpace ℝ
(Fin 2)`, and the lift is again a local homeomorphism. The core theorem makes `M̃` second
countable, and the open covering projection carries this down. This is
`Causal.secondCountableTopology_of_gx` with `ũAdS₃` in place of `𝐌ⁿ`.

*(iii) The singular lines (planned).* This part is
`SingularRowsSecondCountable.secondCountableTopology_of_isCauchySurface` at κ = −1. The only
causal input it uses is quoted above: each singular component is the range of an inextensible
causal curve, so it meets the Cauchy surface in exactly one point. At κ = −1 this is N28 § 3's
step 1. The same lemma serves T-bbs-s6-static-maximal. FutPastLine and SingularLineCurves have the
line locally. The global development, a connected Hausdorff 1-manifold made of the local line
pieces, is not written at κ = −1. It is T-bbs-s6-line-inextensible, and the E_{≥0} proof is the
template.

*Connectedness.* lean-causal's theorem asks `ConnectedSpace M`. The chain union need not be
connected. Each component of its regular part contains points of every inextensible time-like
curve through it, so it meets the Lindelöf surface `S`. Hence there are countably many
components, and (ii) applies to each one.

*What is missing, exactly.* Only (iii)'s global line development. Everything else is a port of a
proved flat argument, or bookkeeping on strict declarations. No reading is involved. The
statement proved is the classical one: second countability is proved, not assumed, as DEC-49 ruled
for the flat case.

### 2. Quotients of HS-structures, and a closed null leaf

**[l]** `lean-gx/GX/BBS/HSSuspension.lean` l.905–916 (`structure SingularHSStructure`), fields
« sing : Set M », « atlas : Set (OpenPartialHomeomorph M (HS 2)) », « compatible : ∀ e ∈ atlas, ∀ e' ∈ atlas,
    e.symm.trans e' ∈ gxGroupoid (Causal.Flat.lorentz 2) (HS 2) », « support_eq : support atlas = singᶜ ».

**[l]** `lean-gx/GX/BBS/SingularAdS.lean` l.130–136: « sing : Set M », « atlas : Set (OpenPartialHomeomorph M X) »,
« compatible : ∀ e ∈ atlas, ∀ e' ∈ atlas, e.symm.trans e' ∈ gxGroupoid G X », « support_eq : support atlas = singᶜ ».

**[l]** `lean-gx/GX/BBS/HSIsotropicOrient.lean` l.72–74: « No surface where (iv) fires is built: a Misner-type quotient with a closed null
  leaf needs a quotient HS-structure by a boost, not at hand in the library. »

**[t]** l.2044: « By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: »

**[r]** *The bridge.* The two structures agree field for field when `G = lorentz 2` and
`X = HS 2`. Their `IsIso` have the same text (HSSuspension l.923–927, SingularAdS l.154–158).
So `toChart` and `ofChart` are `⟨A.sing, A.atlas, A.compatible, A.support_eq⟩` both ways. Every
construction of the chart-structure layer then applies to HS-surfaces with no new definition:
`KStructureQuotient`'s quotient, `KStructureGlue`, `KStructureFamilyGlue` and `restrictOpens`.

*The instance.* Let `B_ζ` be the boost of `SO₀(1,2)` in the plane of `e₀, e₁`. It fixes `e₂` and
multiplies one null coordinate `v` by `e^ζ`. Let `Ω = {σ ∈ dS² : v(dsHat σ) > 0}`. `dsHat`
commutes with `B_ζ`, which preserves `Q`. So `Ω` is open and invariant, and `log v ∘ dsHat` is
equivariant with the translation by `ζ`. Hence `ℤ` acts on `Ω` freely and properly
discontinuously, and the quotient is a regular Hausdorff HS-surface. The points
`σ_s = (s/2, s/2, 1)`, `s > 0`, have `Q = 1` (space-like, in de Sitter). They lie on the null line
through `σ_1` in the direction `(1, 1, 0)`, which is null and orthogonal to every `σ_s`. They have
`v = s`. `B_ζ σ_s = σ_{e^ζ s}`. So the half-leaf closes into a circle in the quotient, and
`r ↦ [σ_{e^{ζr}}]` is 1-periodic, non-constant and future causal: a CCC. The isotropic leaf
through `σ_1` in `Ω` is exactly this half-leaf, because its continuation reaches `v = 0` at the
fixed point `[(0,0,1)] ∉ Ω`. Hence the oriented leaf relation has `x ≤ y ≤ x` with `x ≠ y`, and
`hasCCC_of_isoFutArc_cycle` fires. The signs depend on the library's signature and on which null
direction is future, and the closer fixes them against `Causal.Flat.minkQ` and `isoDir`. Nothing
printed is asserted or refuted. This is the surface analogue of the Misner identification of
l.1349–1361.

### 3. Totality of the leaf order under Hausdorffness

**[l]** `lean-gx/GX/BBS/HSIsotropicOrient.lean` l.63–66: « * **(b) Not proved: totality on a general leaf.** Two points of one leaf of `A` are joined by a
  zigzag of future arcs; comparing them needs that two future arcs leaving one point are nested
  (forward uniqueness of the leaf), which uses Hausdorff separation of `M` (a
  `SingularHSStructure` does not carry it) and a continuation argument across charts. »

**[t]** l.2041: « Let $c: \R \to L$ be a parametrization of a leaf $L$ of $\cF_i$, increasing with respect to the time orientation. »

**[r]** *Fork.* Let two future arcs leave `x`, with images `I₁` and `I₂`. Let `K ⊆ I₁` be the set of
points `w` such that the part of `I₁` from `x` to `w` lies in `I₂`. Then:

- `K` contains `x`.
- `K` is closed in `I₁`: `I₂` is compact, so it is closed in the Hausdorff `M`. This is the only
  use of `T2Space`.
- `K` is open in `I₁`. At `w ∈ K` that is not the end of `I₂`, both arcs read in one chart near
  `w`. A chart change is locally an element of `SO₀(1,2)`, which maps ε-leaves to ε-leaves and
  preserves `DSLe`. So both arcs continue from `w` along the same future half of `isoLeaf ε (e w)`.

If `I₂`'s end `z` is reached, the rest of `I₁` is a future arc from `z`. Otherwise `I₁ ⊆ I₂`, and
the rest of `I₂` is a future arc from `y`. *Join* is the same argument in reverse. A zigzag is then
straightened by strong induction on its length, with the four cases `a ≤ b ≤ c`, `a ≤ b ≥ c`,
`a ≥ b ≤ c` and `a ≥ b ≥ c`. On a non-Hausdorff surface a leaf can branch: take two copies of an
open set of `HS²` glued off a closed half-leaf. So the hypothesis is needed. That example is
optional in the target.

### 4. The singular lines of § 3.7: one wedge construction

**[t]** l.1228–1229: « Clearly, these singular lines are space-like singularities, isometric to the singularities associated to
a space-like $(\Gamma_p, \ell(p))$-circle $L$ of degree two. »

**[t]** l.1353–1355: « Glue its two boundary components
$S_1$, $S_2$ by an AdS-isometry fixing $c$ pointwise. The reader will easily convince himself that the resulting spacetime
contains a space-like line of degree $0$, \textit{i.e.} what we have called a Misner singular line. »

**[l]** `lean-gx/GX/BBS/AdSTachyonGlue.lean` l.64–65: « * **(a) Not here**: the singular lines `c`, `c₊` and a chart of the tachyon spacetime at a point of
  them (roadmap: not asked); a `Causality` on the glued space. »

**[r]** The tachyon (`D` side, degree 2), ℬ (`W` side) and the Misner spacetime of l.1349–1355 (the
side between `S₁` and `S₂`, degree 0) are one construction. Take a space-like geodesic `c̃`, two
half-planes bounded by it, a closed region they bound, and an isometry `γ` fixing `c̃` pointwise
with `γ P₁ = P₂`. Glue `P₁` to `P₂` by `γ` and keep `c̃`. `AdSTachyonGlue` does this off `c̃`, for
any region `Z` (`AdSTachyonData`). What is missing:

1. The completed space: the picture extended to `c̃ ⊆ Z̄`, with its Hausdorffness at the line.
   `γ` fixes the line, so a neighbourhood of `q ∈ c̃` is a wedge with its faces identified. This
   piece is routine.
2. The link at `q`: the circle of directions at `q` in the region, with the two face-directions
   identified by `dγ_q`. As an HS-circle this should be `exists_tachyon_wedge`'s data for the
   tachyon.
3. The chart: a vertex neighbourhood of `e(𝔢(L))` isomorphic to the glued wedge neighbourhood of
   `q`, compatibly with `γ`. It needs the exponential at `q` from directions to points, matched
   with the κ-suspension's cone charts. No route is written.

So T-bbs-ads-wedge-chart stays planned, to be split into (1)–(3) when (3) has a route.

### 5. What remains, with its blockers

- `bbsprop:extension1` unconditional for DEC-279's class: (i) and (ii) of § 1 (ready), then
  T-bbs-s6-line-inextensible (no written global route), T-bbs-s6-geroch-lines,
  T-bbs-s6-countable-cofinality.
- `bbsprop:extension2` and `bbsrem:uniqueness_maximal_globally_hyperbolic`: the maximal common
  sub-extension and its Hausdorffness argument (l.2708–2750), unchanged since N27.
- `bbscor:splitting`, `bbsprop:ghtime`: T-bbs-s6-cauchy on T-bbs-s6-stable, unchanged.
- The § 3.7 lines: § 4, no chart route.
- `bbscor:Lclosed`: totality (§ 3, route written), then Poincaré–Bendixson (DEC-215, a named cited
  input).
- OQ-175 is left to the author.

### 6. What would settle this entry

- § 1 (i): `ExtensionChain.lean` compiled with the chain union and the equivalence. A chain whose
  morphisms are not coherent would refute the use of `mor_unique`.
- § 1 (ii): `GerochRegular.lean` compiled. A connected Hausdorff regular AdS structure that is not
  second countable would refute the route, and it would contradict the core theorem through the
  lift.
- § 1 (iii): the global line development at κ = −1, or a component of `A.sing` in a particle
  structure that is not the range of an inextensible causal curve.
- § 2: `HSQuotient.lean` compiled with the CCC of the quotient; or an obstruction to proper
  discontinuity on `Ω`, which would refute the instance, not the bridge.
- § 3: `HSIsotropicTotal.lean` compiled; or two future arcs from one point of a Hausdorff surface
  whose images are not nested.
- § 4: a written chart route at a point of `c̃`.

## N31 (2026-12-04) — after `ExtensionChain`, `GerochRegular` and `HSQuotient`: the singular lines at κ = −1 need only a translation atlas, because lean-causal's line development is model-free; its chart lemma is the time-oriented proper time; the Lindelöf step of Geroch with no line; components of a chain union

*The planner's entry, for roadmap targets T-bbs-s6-line-proper-time (new, ready),
T-bbs-s6-geroch-sing (new, ready), T-bbs-ds-isotropic-total (made ready, unchanged),
T-bbs-s6-line-inextensible, T-bbs-s6-geroch-lines and T-bbs-s6-countable-cofinality (refined).
**[l]** is a verbatim quote of a strict declaration or docstring of lean-gx or lean-causal at the
hub's `HEAD` (3fcbfb48), with its file and line. **[r]** is the planner's reasoning, checked
against the declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** N30 § 1 (iii) said the global line development « is not written at κ = −1 ». It does
  not need to be written. lean-causal's development is model-free and asks only for a
  translation atlas of a closed set. At κ = −1 the atlas has one non-trivial lemma: chart changes
  at line points are translations of the time-oriented proper time. That lemma is ready, in
  `LineProperTime.lean`. The assembly stays planned on it **[r]**.
- **§ 2.** The part of Geroch's theorem that does not use the lines is ready, in
  `GerochSing.lean`: a connected particle structure has a connected regular part, and a Lindelöf
  singular set gives second countability. The chain union is not connected in general, and a
  route through its components is recorded **[r]**.
- **§ 3.** The totality of the leaf order is made ready unchanged (N30 § 3).
- No reading arises. θ is a definitional choice, and both Geroch statements are classical.

### 1. The line development at κ = −1

**[l]** `lean-causal/Causal/LineDevelopment.lean` l.28–30: « * `IsTranslationAtlas S V τ σ J`: charts `τ i : S ∩ V i → J i ⊆ ℝ`, `J i` open, with inverses
  `σ i`, covering `S`, whose transitions are translations near every point (`τ j = τ i + k` on
  `S`). »

**[l]** the same file, l.71–72: « * **Model-free.** The atlas is a datum; building it at the `E≥0`-manifolds (one application of
  the chart lemmas above per pair of charts) is left to the consumers. »

**[l]** the same file, l.889: « theorem exists_chronal_line [T2Space M] {C : Causality M} (hS : IsClosed S) »

**[l]** `lean-gx/GX/BBS/ParticleStructure.lean` l.162–164: « def SingularChartStructure.IsParticleStructure (A : SingularKStructure κ M) : Prop :=
  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData),
    A.IsSingLinePointVia x Δ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0 »

**[l]** `lean-gx/GX/BBS/VertexGermRigidityAll.lean` l.445: « (B • C.pt = C'.pt ∨ B • C.pt = -C'.pt) ∧ »,
with `B : Causal.Flat.lorentz 2`, and `lean-causal/Causal/Flat/Form.lean` l.130–131:
« /-- **`SO₀(1, d)`**: linear automorphisms of `Minkowski d` preserving `minkQ`, mapping the closed
future cone into itself, and of determinant `1`. -/ »

**[l]** `lean-gx/GX/BBS/TimelikeCausality.lean` l.36–37: « `…centrePH_singLine_zero` (the
  translation centring `singLine L c` sends the vertex to `singLine L (−c)`, `μ = c/2`); »

**[r]** *The atlas.* Let `A` be a particle structure at κ = −1. Index the atlas by `A.sing`, and
choose for each `x` a vertex reading `φ_x` into `e(𝔢(L_x))`. In the model the singular set is
`range (singLine L)` (`kSuspStructure_sing_eq`). So `A.sing ∩ φ_x.source` is carried onto an open
piece of the line. Composing with `singLine⁻¹` and a fixed parameter `θ_L` gives `τ_x`. Its image
`J_x` is open. It need not be connected, and `IsTranslationAtlas` does not ask it to be.

*The parameter.* `singLine L s` is `[p̄, s]` for `s > 0` and `[−p̄, −s]` for `s < 0`. Its developed
value is `Ξ_{−1}(s p)` in both cases (`lineVal_mk_pole`). At κ = −1 with `Q(p) < 0`, `kStraight`
is a stereographic map (`kStraightInv q = (2/(1 + x₀)) w`), so `Ξ_{−1}(s p)` runs along the
time-like geodesic through `p₀` in direction `p`. Its proper angle should be
`2 arctan(s √(−Q(p)) / 2)`; the closer fixes the normalisation. Put `θ_L = ε_p` times that angle,
where `ε_p = ±1` as `p` is future or past time-like. Two properties are then needed.

- *Centring.* `R_μ` (`kTrLin`) is a rotation in the plane of `e₀` and `p`, so it shifts the angle
  by a constant. `centrePH_singLine_zero` is the case `s = 0`. The general case is
  `θ(s) ↦ θ(s) − θ(c)` on the line.
- *Vertex germs.* `vertex_germ_rigidity_all` reads a vertex germ isomorphism as `diag(1, B)` on
  `vRegion δ`. The line is the limit `t → 0, π` of that region, so by continuity `ψ` sends
  `singLine L s` to `singLine L′ (±λ s)`, where `B p = ±λ p′` as vectors, `λ > 0` (`HS²` is a
  sphere of rays). `B` preserves `Q`, so `λ² Q(p′) = Q(p)` and the unsigned angle is preserved.
  `B` is orthochronous, so `p` and `±p′` have the same time orientation and `ε_{p′} · (±1) = ε_p`.
  Hence `θ` is preserved. The flip `L ↦ L⁻` is the instance of the minus sign: there `s ↦ −s`,
  and `θ` is still preserved.

A chart change `φ_y ∘ φ_x⁻¹` near a line point is centred on both sides, read at the vertex, and
uncentred. It is therefore a translation of `θ`, which is the `trans` field. This is
T-bbs-s6-line-proper-time.

*The rest.* `exists_chronal_line` needs the inverse charts to be chronal for
`adsParticleCausality` on segments. A segment of the time-like line of `e(𝔢(L))` is a time-like
curve of record, and `IsIso.isCurve` carries it. How that Causality's `lt` reads such a curve
through line points is the first check. The conclusion is a continuous chronal `γ : ℝ → M` onto
each component. It is inextensible, and a closed embedding when the Causality is causal. A
Cauchy surface then meets each component exactly once, as in `existsUnique_mem_component_inter`.
This is T-bbs-s6-line-inextensible, planned on the chart lemma.

### 2. Geroch without the lines, and the components of a chain union

**[l]** `lean-gx/GX/BBS/GerochRegular.lean` l.77–78: « * **(a) The regular part only.** The singular lines (N30 § 1 (iii), T-bbs-s6-geroch-lines) and the
  passage to the whole space of a singular structure are not here; nor is `CountableCofinality`. »

**[l]** `lean-gx/GX/BBS/RegConnected.lean` l.208–210: « theorem IsSingLinePointVia.hasBasis_isConnected_reg {L : Type} [TopologicalSpace L]
    {C : GammaLinkCircle L} {Δ : C.DevData} (h : A.IsSingLinePointVia x Δ) :
    (𝓝 x).HasBasis (fun V : Set M => IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing)) id := by »

**[l]** `lean-gx/GX/Singular/Suspension.lean` l.325–326: « /-- `rem:one_may_check_suspension`: the suspension of a second countable space is second
countable. -/ »

**[l]** `lean-causal/Causal/CurvesExtendSecondCountable.lean` l.1382–1384: « theorem exists_inextensible_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    {C : Causality M} {W : Opens M} {I : Set ℝ} {c : ℝ → M} (hc : C.CausalCurveIn W I c) :
    ∃ (J : Set ℝ) (γ : ℝ → M), C.Inextensible W J γ ∧ c '' I ⊆ γ '' J := by »

**[r]** *The regular part is connected.* Let `M` be connected and let the regular part split into
disjoint non-empty opens `U` and `V`. Send a singular point to `U` if it has a neighbourhood
whose regular part lies in `U`, and to `V` likewise. By the basis above every singular point goes
to one side. It cannot go to both: two such neighbourhoods contain a third whose regular part is
connected and non-empty, and that part would meet both `U` and `V`. Both enlarged sets are open,
so `M` would be disconnected. So `secondCountableTopology_regOpens_of_isConnected` applies with
no count of regular components. N30 § 1's « Connectedness » paragraph is not needed for connected
`M`.

*Lindelöf.* Every point has a second countable open neighbourhood: a chart source at a regular
point, and at a singular point the source of a vertex reading into `Susp (BiSusp L)`. That space
is second countable because `BiSusp L ≃ₜ HS 2` (`GammaLinkCircle.suspHomeomorph`). So if
`A.sing` is Lindelöf, `M = Reg ∪ Sing` is Lindelöf and second countable. This is
T-bbs-s6-geroch-sing. T-bbs-s6-geroch-lines only has to show that `A.sing` is Lindelöf: countably
many components through a second countable `S`, each the range of `γ : ℝ → M`.

*The chain union.* The members of DEC-279's class are not asked to be connected, so their union
need not be either. The route:

1. The union `N` is locally connected, so its components `K` are open.
2. With the restricted structure, `K` is a connected Hausdorff particle structure. When `K` meets
   `ι(i(S))`, the intersection is a Cauchy surface of `K`, so `K` is second countable by
   T-bbs-s6-geroch-lines. A `K` with no singular point is second countable by `GerochRegular`
   alone.
3. `K` meets `ι(i(S))`. `K` is second countable, so the lemma above extends a short causal curve
   of `K` to an inextensible one, and that curve meets the Cauchy surface.
4. The traces `K ∩ ι(i(S))` are disjoint opens of a second countable space, so there are countably
   many `K`.

The step to check first is that inextensibility and the Cauchy property pass from `N` to an open
component. This is recorded in T-bbs-s6-countable-cofinality, which stays planned.

### 3. Totality of the leaf order

N30 § 3's route stands as written, with nothing to add. `HSIsotropicOrient.lean`, its only
dependency, is strict. The target is made ready unchanged.

### 4. What remains, with its blockers

- `bbsprop:extension1` unconditional for DEC-279's class: T-bbs-s6-line-proper-time and
  T-bbs-s6-geroch-sing (ready), then T-bbs-s6-line-inextensible, T-bbs-s6-geroch-lines and
  T-bbs-s6-countable-cofinality (planned, each on the one before, routes written).
- `bbscor:Lclosed`: totality (ready), then Poincaré–Bendixson (DEC-215, a named cited input).
- `bbsprop:extension2`, `bbsrem:uniqueness_maximal_globally_hyperbolic`, `bbscor:splitting`,
  `bbsprop:ghtime`, and the § 3.7 lines are unchanged since N30 § 5.
- OQ-175 is left to the author.

### 5. What would settle this entry

- § 1: `LineProperTime.lean` compiled, with (iv) for every pair of time-like models. It would be
  refuted by a chart change at a line point of a particle structure that is not a translation of
  `θ`, for example a germ reversing time along the line. `B` orthochronous excludes that.
- § 2: `GerochSing.lean` compiled. It would be refuted by a connected particle structure with a
  disconnected regular part, which contradicts `hasBasis_isConnected_reg`.
- § 3: as N30 § 6.

## N32 (2026-12-04) — after `LineProperTime`, `GerochSing` and `HSIsotropicTotal`: the line development at κ = −1 split into an atlas and a chronal clause, both ready; the components of a particle structure; the isotropic foliations at a degree-2 space-like point as the last § 5 input before the cited ones

*The planner's entry, for roadmap targets T-bbs-s6-line-atlas, T-bbs-s6-line-chronal and
T-bbs-s6-particle-components (new, ready), T-bbs-ds-isotropic-spacelike (new, planned),
T-bbs-s6-line-inextensible, T-bbs-s6-geroch-lines, T-bbs-s6-countable-cofinality and
T-bbs-s45-hs-classification (refined). **[l]** is a verbatim quote of a strict declaration or
docstring of lean-gx or lean-causal at the hub's `HEAD` (068dd48c), or of the paper, with its
file and line. **[r]** is the planner's reasoning, checked against the declarations it names but
not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** N31 § 1 left one check open: how `adsParticleCausality`'s `lt` reads a time-like curve
  through line points. It is done. The line clause asks only that the developed values of the
  line be `KLt`-related, and those values are `(cos θ, sin θ e_p)`. So a segment of the line,
  parametrised by `θ`, is a chronal curve. T-bbs-s6-line-inextensible splits into the atlas
  (`LineAtlas.lean`) and the chronal clause (`LineChronal.lean`). Both are ready and share no
  definition. The assembly stays planned on them **[r]**.
- **§ 2.** The first two steps of N31 § 2's route for the chain union do not use the lines. A
  particle structure is locally connected. The Cauchy property and the Causality of record pass
  to a clopen component. Both are ready in `ParticleComponents.lean` **[r]**.
- **§ 3.** On the § 4–5 front, one piece is neither built nor a DEC-215 cited input: the
  extension of the isotropic foliations at space-like singular points of degree 2
  (l.2027–2028). It is a planned target, owner planner. Its route is not yet read against the HS
  model.
- No reading arises. `θ⁻¹` and the extended leaf relation are definitional choices (DEC-213). The
  restriction of a Cauchy surface to a clopen set is classical. OQ-175 is left to the author.

### 1. The chronal clause and the atlas

**[l]** `lean-gx/GX/BBS/TimelikeCausality.lean` l.841–842: « def adsTimelikeCausality (hA : A.HasTimelikeLines) : Causal.Causality M :=
  curveCausality (A.IsCurve (KLe (-1))) (A.IsCurve (KLt (-1))) A.isCurve_const »

**[l]** `lean-gx/GX/BBS/FutPast.lean` l.426, the second disjunct of `IsDevVal`:
« (y ∈ (Δ.liftedSusp.kSuspStructure κ).sing ∧ q = C.lineVal κ y) »

**[l]** `lean-gx/GX/BBS/SingularCausality.lean` l.323–325: « /-- **FutPast's time-like curves are ETT chronal curves.** -/
theorem IsCurve.curveOn_lt {γ : ℝ → M} (h : A.IsCurve (KLt κ) γ) {W : TopologicalSpace.Opens M}
    (hW : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ W) : Causal.CurveOn A.precausality.lt W γ 0 1 := »

**[l]** `lean-gx/GX/BBS/Achronal.lean` l.404–405: « time-like `L` (`Q(p) < 0`), the vertex `x` and `[p̄, 1]` are two distinct points of the singular
line joined by a time-like curve of the model along the line (DEC-255 (b)) »

**[l]** `lean-gx/GX/BBS/LineProperTime.lean` l.677–678: « ∃ k : ℝ, ∀ᶠ y in 𝓝 x, y ∈ (Δ.liftedSusp.kSuspStructure (-1)).sing →
      ψ y ∈ (Δ'.liftedSusp.kSuspStructure (-1)).sing ∧ C'.lineCoord (ψ y) = C.lineCoord y + k »

**[r]** *The chronal clause.* The `lt` of `adsTimelikeCausality` is the precausality's
`TransGen (CurveJoin (A.IsCurve (KLt (−1))) U)` (`adsTimelikeCausality_toPrecausality`, `rfl`).
`adsParticleCausality` is the same Causality. A curve that runs along the line has every point
singular, so only the line clause applies. At a line point the developed value is `lineVal` and
nothing else, since the chart disjunct of `IsDevVal` needs a regular point. `LineProperTime`
gives `lineVal (singLine L s) = (cos θ_p(s), sin θ_p(s) e_p)` with `e_p` future unit time-like. So
the clause reduces to one fact in `ℝ^{1,2}`: for `0 < b − a < π`,
`KLt (−1) (cos a, sin a e) (cos b, sin b e)`. The polar term is `cos(b − a) > −1`, and the tangent
part is `sin(b − a) · (−sin a, cos a e)`, future time-like. The line clause is local, so the bound
`b − a < π` only shrinks the window. `isCurve_of_model` carries the model curve into `M`, and
`IsCurve.curveOn_lt` makes it an ETT chronal curve over `[0, 1]`. An affine change of parameter
gives `[a, b]`. The parametrisation `s` with `θ ∘ s = id` is a hypothesis of the lemma, so that
`LineChronal.lean` and `LineAtlas.lean` define nothing in common.

*The atlas.* This is N31 § 1's construction, unchanged: one vertex reading per singular point,
with `τ = lineCoord ∘ φ_x` and `σ = φ_x⁻¹ ∘ singLine ∘ θ⁻¹`. `J_x` is open because `singLine` is
continuous and `θ` is an open embedding. The field `trans` is `exists_lineCoord_add`, applied to
`φ_x⁻¹ ; φ_y` at `φ_x z` and pulled back along `φ_x`. `Causal.LineDevelopment` is at lean-gx's
`Causal` pin, and GX/BBS modules already import strict `Causal.*` modules
(`RestrictCauchy.lean`, `TimelikeCausality.lean`), so no bridge is needed.

*The assembly* (T-bbs-s6-line-inextensible, planned on both): `exists_chronal_line` on
`S = A.sing` gives `hσ` from the chronal lemma at `s = θ⁻¹`. The Cauchy clause follows
`existsUnique_mem_component_inter`. The discreteness of `A.sing ∩ S` uses the development's
`local_onto` directly, as lean-causal's `countable_sing_inter` does through
`exists_line_development`.

### 2. The components of a particle structure

**[l]** `lean-causal/Causal/Cauchy.lean` l.73–74: « def IsCauchySurfaceOn (W : Opens M) (S : Set M) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c → ∃! x, x ∈ c '' I ∩ S »

**[l]** `lean-gx/GX/BBS/RestrictCauchy.lean` l.129–130: « theorem isCauchySurface_restrict_toSubtype_iff (T : Set U) :
    (C.restrict U).toSubtype.IsCauchySurface T ↔ C.IsCauchySurfaceOn U (Subtype.val '' T) := by »

**[r]** *Local connectedness.* At a regular point a chart lands in `kModel (−1) 2`, which is locally
path connected. `GerochRegular`'s `locPathConnectedSpace_of_isLocalHomeomorph_surjective` gives
this along `adsCoverNormed`. At a singular point, `hasBasis_isConnected_reg` gives open
neighbourhoods `V` with `V ∖ A.sing` connected. `A.sing` has empty interior
(`IsParticleStructure.interior_sing_eq_empty`), so `V ∖ A.sing` is dense in `V`, and `V` is
connected. Components are therefore open, hence clopen.

*Clopen restriction.* Let `K` be clopen and `c` a curve with values in `K`. An extension of `c` in
`M` is continuous on an interval and meets `K`, so it stays in `K`. Hence `c` is inextensible in
`K` iff it is inextensible in `⊤`. So `C.IsCauchySurface S` gives `C.IsCauchySurfaceOn K (S ∩ K)`,
and the transport above reads it in the subtype. The Causality of record of
`A.restrictOpens U` is `(adsParticleCausality.restrict U).toSubtype` for every open `U`: the two
have the same `toPrecausality` (`toPrecausality_restrict_toSubtype`), and the rest of a Causality
is propositional. What stays in T-bbs-s6-countable-cofinality is the step « `K` meets `ι(i(S))` »,
which uses the second countability of `K`, together with the count and the assembly.

### 3. The isotropic foliations at a degree-2 space-like point

**[l]** `papers/bbs/legacy/labeled/colI_v1.tex` l.2027–2028: « Since we assume that $\Sigma$ is causal, space-like singularities
have degree $2$, and these foliations extend continuously on sigularities (but not differentially) as regular oriented foliations. »

**[l]** `lean-gx/GX/BBS/HSIsotropicFoliation.lean` l.69: « * **(b) Not here.** The extension at degree-2 space-like singular points (l.2027–2028), the »

**[r]** In `𝔢(L)` the segments `𝔢(v)` through `p̄` are given by the cone charts (`suspChart`,
`suspSeg`). The gluing boost of a degree-2 space-like point fixes `p` and preserves both
isotropic foliations of `dS²`. So the expected picture is two `ε`-segments at `p̄` for each `ε`,
one future and one past, joined into one leaf. Two things are not yet read against the strict
declarations: which points of a degree-2 space-like `L` are `ε`-isotropic, and whether a
foliation chart at `p̄` has a route. The target is therefore planned, owner planner. After it,
every remaining input of `bbscor:de_sitter_region_homeomorphic` and `bbscor:Lclosed` is a DEC-215
cited input: Poincaré–Hopf, Poincaré–Bendixson and the classification of surfaces. The orbit
package `orbit-surface-topology` that DEC-215 names does not exist yet.

### 4. What remains, with its blockers

- `bbsprop:extension1` unconditional for DEC-279's class: `LineAtlas.lean`, `LineChronal.lean`
  and `ParticleComponents.lean` (ready, independent). Then T-bbs-s6-line-inextensible (the
  assembly), T-bbs-s6-geroch-lines and T-bbs-s6-countable-cofinality (planned, each on the one
  before).
- `bbscor:Lclosed`, `bbscor:de_sitter_region_homeomorphic`: T-bbs-ds-isotropic-spacelike
  (planned), then the DEC-215 cited inputs in an orbit package not yet created.
- `bbsprop:extension2`, `bbsrem:uniqueness_maximal_globally_hyperbolic`, `bbscor:splitting`,
  `bbsprop:ghtime`, the § 3.7 lines and the § 6 push-up and closure lemma are unchanged since N31
  § 4 and their own targets' evidence.
- OQ-175 is left to the author.

### 5. What would settle this entry

- § 1: `LineChronal.lean` and `LineAtlas.lean` compiled. § 1 would be refuted by a pair
  `a < b` close together on a time-like line of `e(𝔢(L))` whose developed values are not
  `KLt`-related. That would contradict `0 < sin(b − a)` for `0 < b − a < π`.
- § 2: `ParticleComponents.lean` compiled. § 2 would be refuted by a particle structure that is not
  locally connected at a line point, or by an inextensible curve of a clopen `K` that extends in
  `M`.
- § 3: the closer's reading of the degree-2 space-like link, and a foliation chart at `p̄`, or a
  disclosed reason why only (i)–(ii) hold.

## N33 (2026-12-04) — after `LineChronal`, `LineAtlas` and `ParticleComponents`: the assembly of the line development is ready under `GX/Lorentz`; the Lindelöf count of the lines is model-free topology; what is left of `CountableCofinality` is two short assemblies

*The planner's entry, for roadmap targets T-bbs-s6-line-inextensible (made ready, re-scoped),
T-bbs-s6-component-count (new, ready), T-bbs-s6-geroch-lines and T-bbs-s6-countable-cofinality
(refined, planned). **[l]** is a verbatim quote of a strict declaration or docstring of lean-gx,
lean-causal or mathlib, with its file and line (lean-causal at the hub's `HEAD` 4b3c1450 unless
lean-gx's `Causal` pin 51cbb004 is named; mathlib at `fabf563a`). **[r]** is the planner's
reasoning, checked against the declarations it names but not compiled. No earlier entry is
edited.*

### Outcome

- **§ 1.** N32 § 1 left the assembly planned on the atlas and the chronal clause. Both are now
  built, so the assembly is ready. Its file is `GX/Lorentz/LineInextensible.lean`: it applies
  `Causal.LineDevelopment`, and the DEC-33 gate allows that only under `GX/{BTZ,Lorentz}`. N32's
  claim that a `GX/BBS` module may import it was wrong, and the closer of T-bbs-s6-line-atlas
  corrected it. « Meets a Cauchy surface exactly once » is lean-causal's definition applied to an
  inextensible curve over `ℝ`. It needs no further Cauchy theory, so it is not split **[r]**.
- **§ 2.** The Lindelöf count in lean-causal's `E_{≥0}` proof uses the lines through three facts
  only. So it is stated once, model-free, in `GX/Topology/ComponentCount.lean`. That target is
  ready and independent of § 1. T-bbs-s6-geroch-lines becomes the assembly of the two **[r]**.
- **§ 3.** Two steps of T-bbs-s6-countable-cofinality are now a citation each: « a component
  meets the Cauchy surface » and the count of the components. The assembly stays planned on
  T-bbs-s6-geroch-lines **[r]**.
- No reading arises. The three new statements are topology or an application of lean-causal's
  definitions, and definitional choices are free (DEC-213). OQ-175 is left to the author.

### 1. The assembly of the line development

**[l]** `lean-gx/scripts/causal_import_gate.py` l.6: « Rules (DEC-33, BARBOT-INTERFACE.md): a module of `lean-gx` may import `Causal.*` only if it lives »

**[l]** `lean-causal/Causal/LineDevelopment.lean` l.889 and l.891:
« theorem exists_chronal_line [T2Space M] {C : Causality M} (hS : IsClosed S) » and
« (hσ : ∀ i a b, Icc a b ⊆ J i → C.ChronalCurveOn ⊤ (σ i) a b) {p : M} (hp : p ∈ S) : »

**[l]** `lean-gx/GX/BBS/LineAtlas.lean` l.164: « def J : Set ℝ := lineTheta R.pt '' {s | singLine R.L s ∈ R.φ.target} »

**[l]** `lean-gx/GX/BBS/LineChronal.lean` l.255: « theorem particle_chronalCurveOn_singLine {A : SingularKStructure (-1) M} »

**[l]** `lean-causal/Causal/Cauchy.lean` l.74: « ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c → ∃! x, x ∈ c '' I ∩ S »

**[r]** *The hypothesis `hσ`.* The atlas's inverse chart is `σ = φ⁻¹ ∘ singLine L ∘ θ⁻¹`
(`TimelikeLineChart.σ_eq`). Take `a < b` with `[a, b] ⊆ J`. Then `s = θ⁻¹` satisfies the three
hypotheses of `particle_chronalCurveOn_singLine`. It is continuous (`continuousOn_lineThetaInv`).
It has `θ (s u) = u` on `J` (`lineTheta_lineThetaInv_of_mem_J`). And `singLine L (s u) ∈ φ.target`:
`u = θ s₀` for some `s₀` with `singLine L s₀ ∈ φ.target` (the definition of `J`), and
`θ⁻¹ (θ s₀) = s₀` (`lineThetaInv_lineTheta`). For `b ≤ a`, `CurveOn` asks a relation only
between parameters `s < s′` of `Icc a b`, and there are none. So `exists_chronal_line` applies
to `S = A.sing`, which is closed (`isClosed_sing`). It gives, through every singular point, an
inextensible chronal `γ : ℝ → M` onto its component of `A.sing`.

**[r]** *Exactly once, and discreteness.* `C.IsCauchySurface Σ` applied to `γ` over `univ` gives
`∃! x, x ∈ range γ ∩ Σ`, i.e. the component meets `Σ` exactly once. `local_onto` at `t = 0` gives
an open `W ∋ p` with `A.sing ∩ W ⊆ γ '' Ioo (−1) 1 ⊆ range γ`. So `W ∩ Σ ∩ A.sing` is the one
point `p` when `p ∈ Σ`. This is lean-causal's argument (`countable_sing_inter`) word for word,
and it uses no model. The target therefore states it for any Causality and any closed set with
a chronal translation atlas, then specialises it. Its instance is the timeline with `Σ = {0}`.
The library has no globally hyperbolic particle structure with a singular point
(`GX/BBS/CauchySurface.lean` SCOPE), so the specialised form is disclosed as having no
non-vacuous instance yet.

### 2. The count, model-free

**[l]** `lean-causal/Causal/Remarks/SingularRowsSecondCountable.lean`, the three lemmas its count
rests on: l.203 « theorem exists_isOpen_inter_sing_subset [T2Space M] », l.216
« theorem isLindelof_component [T2Space M] », l.227 « theorem existsUnique_mem_component_inter [T2Space M] »

**[l]** `lean-gx/GX/BBS/GerochSing.lean` l.307–309: « theorem IsParticleStructure.secondCountableTopology_of_isLindelof_sing [T2Space M]
    [ConnectedSpace M] (hA : A.IsParticleStructure) (hL : IsLindelof A.sing) :
    SecondCountableTopology M := by »

**[l]** mathlib `Mathlib/Topology/Bases.lean` l.469–471: « theorem _root_.Set.PairwiseDisjoint.countable_of_isOpen [SeparableSpace α] {ι : Type*}
    {s : ι → Set α} {a : Set ι} (h : a.PairwiseDisjoint s) (ho : ∀ i ∈ a, IsOpen (s i))
    (hne : ∀ i ∈ a, (s i).Nonempty) : a.Countable := »

**[r]** Take `T ⊆ X` and `Σ` second countable. Suppose every component of `T` is Lindelöf, is a
neighbourhood in `T` of each of its points, and meets `Σ` exactly once. Then `T ∩ Σ` is
discrete in `Σ`, hence countable. Every component contains a point of `T ∩ Σ`, so there are
countably many components. So `T` is Lindelöf. None of this sees a Causality.
`GerochSing.lean` asks only `IsLindelof A.sing`, so with `T = A.sing` the conclusion of
T-bbs-s6-geroch-lines is § 1 plus this count plus l.307. The mathlib lemma above gives the count
of the components of a chain union too, applied in `Σ` to the traces `K ∩ Σ`. Those traces are
open in `Σ`, since each component `K` is open (`ParticleComponents.lean`). Witness of necessity:
on `ℝ` with the discrete topology, `T = univ` and `Σ = ∅` satisfy every hypothesis but the last,
and `T` is not Lindelöf.

### 3. What is left of `CountableCofinality`

**[l]** `lean-causal/Causal/CauchySeparation.lean` l.97–98 (l.93–94 at the pin): « theorem IsCauchySurface.cover_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (x : M) : x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S := »

**[r]** A nonempty component `K` of the chain union is second countable by
T-bbs-s6-geroch-lines. Its Causality of record has the Cauchy surface `K ∩ ι(i(S))`
(`ParticleComponents.lean` (iv)). So `K ∩ ι(i(S))` is nonempty: a point of `K` is in
`J⁺ ∪ J⁻` of it. That is one line, but it imports lean-causal, so the assembly goes to
`GX/Lorentz/CountableCofinality.lean`. The rest is ComponentCount (v), mathlib's
`secondCountableTopology_of_countable_cover`, and ExtensionChain's
`countableCofinality_iff_secondCountable`.

### What would settle this entry

- § 1: `LineInextensible.lean` compiled. The route fails if `particle_chronalCurveOn_singLine`'s
  target clause cannot be met on all of `J` (a point of `J` whose `θ⁻¹` leaves `φ.target`). The
  index `A.sing` is already accepted by `exists_development` (`exists_lineDevelopment`).
- § 2: `ComponentCount.lean` compiled, with its two instances.
- § 3: settled when T-bbs-s6-countable-cofinality closes. It would be refuted by a component of
  a chain union that misses `ι(i(S))`.

## N34 (2026-12-04) — after `LineInextensible` and `ComponentCount`: the Geroch statement for particle structures is an assembly and is ready; the component step of a chain union is split from it and ready; a globally hyperbolic particle structure with a singular point has no chart route yet

*The planner's entry, for roadmap targets T-bbs-s6-geroch-lines (made ready),
T-bbs-s6-chain-components (new, ready), T-bbs-s6-countable-cofinality (refined, planned) and
T-bbs-s6-gh-particle (new, planned, owner planner). **[l]** is a verbatim quote of a strict
declaration or docstring of lean-gx or lean-causal, with its file and line (lean-causal at
lean-gx's `Causal` pin 51cbb004). **[r]** is the planner's reasoning, checked against the
declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The three facts N33 § 2 asked of the lines are now strict declarations. So the
  Geroch statement for a connected Hausdorff particle structure with a second countable Cauchy
  surface is an assembly. It is ready, in `GX/Lorentz/GerochLines.lean` **[r]**.
- **§ 2.** The step « a component of the chain union meets the Cauchy surface », the count of the
  components, and the reduction of `bbsprop:extension1` for DEC-279's class to « every component
  of every chain union is second countable » need no Geroch input. They go to a new ready target,
  `GX/Lorentz/CauchyComponents.lean`, stated first for any Causality (DEC-213, generalisation).
  T-bbs-s6-countable-cofinality keeps only the application of § 1 to each component. The two
  ready targets are independent and write disjoint new files **[r]**.
- **§ 3.** A globally hyperbolic particle structure at κ = −1 with a singular point (the caller's
  question (c)) has no ready piece. The static candidate has routes for its metric and causal
  halves but none for the vertex reading at a line point. It is recorded as a planned target
  owned by the planner **[r]**.
- No reading arises: all new statements are topology or applications of strict declarations,
  and definitional choices are free (DEC-213). OQ-175 is left to the author.

### 1. The Geroch statement, assembled

**[l]** `lean-gx/GX/Lorentz/LineInextensible.lean` l.262, l.267, l.273:
« theorem isLindelof_connectedComponentIn [T2Space M] (hA : A.IsParticleStructure) (p : M) : »,
« theorem exists_isOpen_inter_sing_subset [T2Space M] (hA : A.IsParticleStructure) {p : M} »,
« theorem existsUnique_mem_component_inter [T2Space M] (hA : A.IsParticleStructure) {Sc : Set M} »

**[l]** `lean-gx/GX/BBS/GerochSing.lean` l.307–309: « theorem IsParticleStructure.secondCountableTopology_of_isLindelof_sing [T2Space M]
    [ConnectedSpace M] (hA : A.IsParticleStructure) (hL : IsLindelof A.sing) :
    SecondCountableTopology M := by »

**[r]** `ComponentCount.isLindelof` takes `ComponentsNhd T`, Lindelöf components and
`∃! x, x ∈ connectedComponentIn T p ∩ S`, with `[SecondCountableTopology S]` on the subspace. At
`T = A.sing` these are the three declarations above, in that order of use: l.267 (in the form
`ComponentsNhd`), l.262, l.273. So `IsLindelof A.sing`, and l.307 concludes. The converse is free:
a subspace of a second countable space is second countable. So the target states the iff for a
given Cauchy surface. An instance with a singular point needs § 3. Until then the hypotheses are
instantiated on the regular static base of `ExtensionOrder.lean` § 5, and the conclusion on
`e(𝔢(L))`.

### 2. The component step, without Geroch

**[l]** `lean-gx/GX/BBS/ParticleComponents.lean` l.241–243: « theorem isCauchySurface_restrict_toSubtype_of_isClosed {K : TopologicalSpace.Opens M}
    (hK : IsClosed (K : Set M)) {S : Set M} (hS : C.IsCauchySurface S) :
    ((C.restrict K).toSubtype).IsCauchySurface (Subtype.val ⁻¹' S) := by »

**[l]** `lean-causal/Causal/CauchySeparation.lean` l.93–94: « theorem IsCauchySurface.cover_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
    (hS : C.IsCauchySurface S) (x : M) : x ∈ C.Jplus ⊤ S ∪ C.Jminus ⊤ S := by »

**[l]** `lean-causal/Causal/Causality.lean` l.92: « def Jplus (U : Opens M) (A : Set M) : Set M := {y | ∃ x ∈ A, P.le U x y} »

**[l]** `lean-gx/GX/Topology/ComponentCount.lean` l.170–172: « theorem countable_of_pairwise_disjoint {S : Set X} [SecondCountableTopology S] {ι : Type*}
    {K : ι → Set X} (hd : Pairwise (Disjoint on K))
    (ho : ∀ i, IsOpen (Subtype.val ⁻¹' K i : Set S)) (hne : ∀ i, (K i ∩ S).Nonempty) : »

**[l]** `lean-gx/GX/BBS/ExtensionChain.lean` l.710–712: « theorem countableCofinality_iff_secondCountable :
    CountableCofinality P A C S ↔ ∀ (c : Set (ExtensionFor P A C S)) (hc : IsChain (· ≤ ·) c),
      SecondCountableTopology (chainData hP hc).Glued := by »

**[r]** Take any Causality `C` of a Hausdorff, locally connected `M`, with a Cauchy surface `Σ`
that is second countable as a subspace, and suppose every component is second countable. A
component `K` is clopen. By l.241 the restricted Causality has the Cauchy surface
`Subtype.val ⁻¹' Σ`. `K` is T1, second countable and non-empty, so l.93 puts a point of `K` in
`J⁺ ∪ J⁻` of that surface. By the definition of `Jplus` (and `Jminus`), the surface is then
non-empty, i.e. `K` meets `Σ`. The components, indexed by `ConnectedComponents M`, are pairwise
disjoint, and their traces are open in `Σ`. So l.170 makes them countably many, and mathlib's
`secondCountableTopology_of_countable_cover` concludes. Nothing here sees a κ-structure.
`IsParticleStructure.locallyConnectedSpace` (`ParticleComponents.lean` l.157) gives the κ = −1
form. For a chain, the union's Cauchy surface `ι α₀ ∘ α₀.i '' S` is the image, under the open
embedding `ι α₀`, of a subset of the second countable `α₀.N`, so it is second countable. Then
l.710 and `exists_maximal_cauchyEmbedding_causal_of_secondCountable` (l.755) reduce
`bbsprop:extension1` for DEC-279's class to « every component of every chain union is second
countable ». What is left for T-bbs-s6-countable-cofinality: for each component `K`,
`exists_component` makes it a connected Hausdorff particle structure whose Causality of record
has the Cauchy surface `Subtype.val ⁻¹' Σ`. That surface is second countable as a subspace of
`Σ`, so § 1 applies.

### 3. A globally hyperbolic particle structure with a singular point

**[l]** `lean-gx/GX/BBS/CauchySurface.lean` l.75: « a globally hyperbolic singular AdS spacetime with a particle (the library has none). »

**[l]** `lean-gx/GX/BBS/GHNonGH.lean` l.76–77: « closed chain of time-like curves through `x`), and the library has no time function on
  `e(𝔢(L))`; a globally hyperbolic singular AdS spacetime with a particle is not built either »

**[l]** `lean-causal/Causal/Model/Cone.lean` l.10: « # The flat cone `C_α` of angle `α` as a proper geodesic metric space »

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean` l.16: « > Let `X` be a geodesic metric space and `f : X → ℝ` 1-Lipschitz, with `{x | c ≤ f x}` complete »

**[l]** `lean-gx/GX/BBS/AdSCoverStatic.lean` l.433: « theorem adsCoverCausality_iff_static (U : TopologicalSpace.Opens (AdSCover 2)) (x y : AdSCover 2) : »

**[r]** *Inside `e(𝔢(L))`.* A Cauchy surface of a domain of the model needs a time function,
or at least a function that increases along the causal curves of record, which are chains of
FutPast curves through the vertex. The library has none (l.76–77). T-bbs-s6-line-time (planned)
would give one near a line point only, and it first has to settle whether its graph-cylinder
coordinates chart a whole neighbourhood. I found no route that avoids it.

**[r]** *The static particle.* In cylindrical coordinates about a time-like geodesic the AdS
metric is `−cosh²ρ dt² + dρ² + sinh²ρ dφ²`. With `σ = arctan(sinh ρ)` it equals
`cosh²ρ (−dt² + dσ² + sin²σ dφ²)`, for `σ ∈ [0, π/2)`. So the AdS massive particle of angle `α`
is conformal to the static `ℝ × H_α`, where `H_α` is the spherical cone of angle `α` and radius
`π/2`. At `α = 2π` this is `ũAdS₃ ≅ ℝ × AdSHemi 2` (l.433), and causality is conformally
invariant. Three pieces follow.
- (1) `H_α` as a geodesic metric space, as lean-causal builds `C_α` (l.10) but with the spherical
  law of cosines, so that `f = π/2 − d(·, apex)` meets l.16's hypotheses.
- Given (1), `isCauchySurfaceOn_staticDomain_self` gives the slice `t = 0` as a Cauchy surface of
  `{|t| < f}` for `staticCausality H_α`, with no further work.
- (3) The identification of that Causality with the Causality of record, via
  `causality_eq_of_toPrecausality_eq`: at regular points the local form of l.433 after a
  rotation about the pole; at line points through the reading of (2).
- (2) The structure itself has no written route. It needs a `SingularKStructure (−1)` on the
  domain that is a particle structure, i.e. at each point of `ℝ × {apex}` a vertex reading into
  `Susp (BiSusp L)` of the elliptic circle of angle `α`. Such a reading is the exponential at
  the line point from its link of directions. T-bbs-ads-wedge-chart's step (3) lacks the same
  thing at a space-like line.

So no piece is made ready: (1) and (3) would be dispatched before it is known whether (2) has a
route, and (2) might instead go through a family gluing of the translates of `e(𝔢(L))` along
the line. That alternative needs the translations as isomorphisms of vertex germs (the
germ-rigidity results); I have not checked it against the strict declarations. Recorded as
T-bbs-s6-gh-particle, planned, owner planner.

### 4. What remains, with its blockers

- T-bbs-s6-countable-cofinality: on T-bbs-s6-geroch-lines and T-bbs-s6-chain-components (both
  ready); then T-bbs-s6-extension's CountableCofinality input is discharged.
- T-bbs-s6-gh-particle: the vertex reading of § 3 (2); it would supply the κ = −1 instances
  with a singular point that `GerochLines`, `LineInextensible` (iv) and the particle form of
  `bbslem:coincide` lack.
- T-bbs-s6-line-time: whether PushOffLocal's coordinates chart a neighbourhood of a line point.
- T-bbs-ds-isotropic-spacelike: the ε-isotropic points of a degree-2 space-like `L`, not yet read
  against the strict declarations.
- T-bbs-ads-wedge-chart: the chart at a point of the glued line (§ 3 (2), space-like).

### 5. What would settle this entry

- § 1: `GerochLines.lean` compiled. It is refuted only if the three declarations' hypotheses
  differ from `ComponentCount.isLindelof`'s in a way that no rewriting bridges (the closer checks
  `ComponentsNhd` against l.267's form).
- § 2: `CauchyComponents.lean` compiled, with its instances. The route fails if
  `connectedComponent x`, as a subtype, does not carry the restricted Causality in the form
  l.241 states (an `Opens` coercion to bridge).
- § 3: a written route for the vertex reading of the static particle, or a construction of the
  particle spacetime from `e(𝔢(L))` whose charts come with it. It would be refuted by a proof
  that the Causality of record of a particle structure never has a Cauchy surface meeting the
  singular set; nothing known suggests one.

## N35 (2026-12-04) — after `GerochLines` and `CauchyComponents`: `bbsprop:extension1` is one assembly and is ready; `bbsprop:extension2` split along its proof into the maximal common sub-extension and the gluing (both ready), the Hausdorffness by maximality (no route yet) and the assembly

*The planner's entry, for roadmap targets T-bbs-s6-countable-cofinality (made ready, now carrying
`bbsprop:extension1` and `bbsrem:proof_above_sketchy_example`), T-bbs-s6-common-sub and
T-bbs-s6-extension-glue (new, ready), T-bbs-s6-glue-hausdorff (new, planned, owner planner),
T-bbs-s6-extension2 (new, planned), and T-bbs-s6-extension, T-bbs-s6-gh-particle (refined).
**[l]** is a verbatim quote of a strict declaration or docstring of lean-gx or lean-causal, with
its file and line (lean-gx at the hub's `HEAD` dc87a977; lean-causal at lean-gx's `Causal` pin
51cbb004, read in `lean-gx/.lake/packages/Causal`, unless « hub HEAD » is named). **[t]** is a
verbatim quote of `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names but not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The component hypothesis of `CauchyComponents` is discharged by `GerochLines` applied
  to each component, with nothing missing: connectedness, Hausdorffness, the particle structure
  and the Cauchy surface of a component are one strict declaration, the Causality of a chain union
  is the Causality of record by definition, and the trace of a second countable surface is second
  countable. So `bbsprop:extension1` for DEC-279's class is one assembly. It is ready, with
  `bbsrem:proof_above_sketchy_example` **[r]**.
- **§ 2.** The maximal common sub-extension of `bbsprop:extension2` is ready. It is realised as an
  open of the first extension, as lean-causal's `Pgcd` does, so that the bound of a chain stays
  in `Type u`. Its one new lemma is the particle form of `RestrictCauchy` **[r]**.
- **§ 3.** The gluing along any common sub-extension is globally hyperbolic once it is Hausdorff,
  through lean-causal's model-free `TwoPiece`. Hence two maximal extensions with a Hausdorff
  gluing are isomorphic. It is ready, independent of § 2 **[r]**. The Hausdorffness by maximality
  (l.2708–2750) has no written route. It is recorded, owned by the planner.
- **§ 4.** T-bbs-s6-gh-particle is unchanged. A second candidate is recorded **[r]**.
- No reading arises. The class and « maximal » are DEC-279's, the realisation of common
  sub-extensions in `e₁` is a definitional choice (DEC-213), and the Causality of a gluing is
  forced (N28 § 1). OQ-175 is left to the author.

### 1. `CountableCofinality`, and `bbsprop:extension1`

**[l]** `lean-gx/GX/BBS/ParticleComponents.lean` l.284–290:
« theorem IsParticleStructure.exists_component (hA : A.IsParticleStructure) (x : M) :
    ∃ K : TopologicalSpace.Opens M, (K : Set M) = connectedComponent x ∧ IsClosed (K : Set M) ∧
      ConnectedSpace K ∧ (T2Space M → T2Space K) ∧
      (A.restrictOpens K).IsParticleStructure ∧
      ∀ S : Set M, (A.adsParticleCausality hA).IsCauchySurface S →
        ((A.restrictOpens K).adsParticleCausality hA.restrictOpens).IsCauchySurface
          (Subtype.val ⁻¹' S) := by »

**[l]** `lean-gx/GX/Lorentz/GerochLines.lean` l.101–103:
« theorem secondCountableTopology_of_isCauchySurface [T2Space M] [ConnectedSpace M]
    (hA : A.IsParticleStructure) {S : Set M} (hS : (A.adsParticleCausality hA).IsCauchySurface S)
    [SecondCountableTopology S] : SecondCountableTopology M := »

**[l]** `lean-gx/GX/BBS/ExtensionChain.lean` l.376–377:
« def chainCausality : Causal.Causality (chainData hP hc).Glued :=
  (chainStructure hP hc).adsParticleCausality (chainStructure_isParticleStructure hP hc) »

**[l]** `lean-gx/GX/BBS/ExtensionSeq.lean` l.150–152:
« def causalExtensionTargets : ∀ (N : Type u) [TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B D => extensionTargets N B D ∧ D.IsCausal »

**[t]** l.2680–2683: « The proof above is sketchy: for example, we did not justify the fact that
the inverse limit is naturally a singular AdS spacetime. This is however a straightforward
verification, » (l.2682, a commented-out line, omitted) « the same as in the classical situation,
and is left to the reader. »

**[r]** The caller asked for four checks.
- *Connectedness per component.* `exists_component` gives `ConnectedSpace K` for the open
  `K = connectedComponent x`. `GerochLines` asks `[ConnectedSpace M]` of its space, here `K`.
- *The Cauchy surface restricted to a component.* `exists_component`'s last clause gives it, for
  the Causality of record of `A.restrictOpens K`, which is exactly the Causality `GerochLines`
  reads.
- *Second countability of the trace.* `Subtype.val ⁻¹' Σ ⊆ K` maps injectively and continuously
  into `Σ` by `x ↦ ⟨x.1, x.2⟩`. That map is an embedding, both topologies being induced from `M`,
  so the trace is second countable when `Σ` is.
- *DEC-279's class.* Its causal clause is the `hcaus` of `chainCausality_isCauchySurface`, and
  `chainCausality` is the Causality of record of `chainStructure` by definition (l.376–377). So no
  identification lemma is needed.

So `GerochLines` gives each component second countable. `CauchyComponents` (ii) makes `M` second
countable with no connectedness asked. That is Geroch for particle structures in full, the
generalisation the target states first. It applies to every chain union with the surface
`ι α₀ ∘ α₀.i '' S` (`secondCountableTopology_chainSurface`), and
`countableCofinality_iff_secondCountable` gives `CountableCofinality` for every causal class
`P ⊆ extensionTargets`. Then `exists_maximal_cauchyEmbedding_causal` is `bbsprop:extension1` with
no carried hypothesis.

`bbsrem:proof_above_sketchy_example` asserts that the inverse limit is « naturally a singular AdS
spacetime ». `ExtensionChain` gives the Hausdorff particle structure with its Cauchy surface, and
this step gives second countability, so the chain has an upper bound in the class
(`chains_bounded_of_seqBound_countableCofinality`). The verification is not straightforward,
though: it rests on a Geroch theorem (`GerochRegular`, `GerochLines`). The closer's docstring
records that as the remark's finding.

### 2. The maximal common sub-extension

**[t]** l.2703–2704: « Reasoning as in the previous proposition, we get that this set admits a maximal element:
there is a marked extension $(M', S')$ of $(M,S)$, and Cauchy embeddings $\varphi_i: M' \to \widehat{M}_i$ which cannot be simultaneously extended. »

**[l]** `lean-gx/GX/BBS/ExtensionChain.lean` l.58: « ✓ `chainData`, the union along the unique
morphisms; it lives in `Type (u + 1)` (the index is a set of extensions), so it is not an element
of `ExtensionFor`, and (iv) does not ask it »

**[l]** `lean-causal/Causal/CBG/Pgcd.lean` (hub HEAD) l.215–216: « an open `W ⊆ N₁` into which
the inclusion of `ι₁(M₀)` is a Cauchy inclusion, with a structure morphism `f` on `W` such that »

**[l]** `lean-gx/GX/BBS/RestrictCauchy.lean` l.151: « theorem isCauchySurfaceFor_restrictOpens [hne : Nonempty U] (hsing : A.sing ∩ U = ∅) »

**[l]** `lean-gx/GX/BBS/ExtensionSeq.lean` l.104–107: « theorem causality_isCauchySurfaceOn_sSup_of_directedOn [T2Space M] {𝒰 : Set (Opens M)}
    (h𝒰 : DirectedOn (· ≤ ·) 𝒰)
    (hanti : ∀ ⦃x y : M⦄, C.le (sSup 𝒰) x y → C.le (sSup 𝒰) y x → x = y)
    (hU : ∀ U ∈ 𝒰, C.IsCauchySurfaceOn U S) : C.IsCauchySurfaceOn (sSup 𝒰) S := by »

**[r]** « As in the previous proposition » would mean Zorn on the extensions `e'` below `e₁` and
`e₂`, with the chain union as bound. That union lives in `Type (u + 1)` (l.58), so it is no
member of `ExtensionFor` at universe `u`. Realising each common sub-extension as an open `W` of
`e₁.N` avoids this, as lean-causal's `IsCGHD` does. Then the order is inclusion. The map into
`e₂` is unique by the coincide lemma, so the maps of a chain agree, and the bound of a chain is
its union, with the directed Cauchy lemma above. Coincide needs `W` to carry a Cauchy surface of
record. `RestrictCauchy` proves that only without singular points (l.151). The particle form is
the one new lemma, and it is all pull-back:
- the space-like clause is local and the inclusion is an isometric embedding;
- the two acausality clauses hold because the curves and relations of `W` are curves and
  relations of `N`;
- the Cauchy clause is `isCauchySurface_restrict_toSubtype_iff`.

The printed form (an extension `e'` maximal among those below `e₁` and `e₂` with compatible
morphisms) is then the open read as an extension. Zorn is mathlib's
`zorn_subset_nonempty`-type statement on a set of opens, with `range e₁.i` as the non-empty base.

### 3. The gluing, and the Hausdorff step

**[t]** l.2708–2709: « The key point is to prove that
$\widehat{M}$ is Hausdorff. » l.2760–2761: « The conclusion is that $\widehat{M}$ is globally
hyperbolic, and that $\widehat{S}$
is a Cauchy surface in $\widehat{M}$. »

**[l]** `lean-gx/GX/BBS/KStructureGlue.lean` l.77: « * Not here: a `Causality` on the gluing, global hyperbolicity of `\widehat{M}` (l.2752–2765), and the »

**[l]** `lean-causal/Causal/CBG/Ppcm.lean` l.380–382: « theorem isCauchySurface [T2Space P] (h : D.TwoPiece A B) (hcaus : D.IsCausal) {S : Set P}
    (hSsub : S ⊆ A) (hSA : D.IsCauchySurfaceOn A S) (hSB : D.IsCauchySurfaceOn B S)
    (hac : ∀ x ∈ S, ∀ y ∈ S, D.le A x y → x = y) : D.IsCauchySurface S := by »
(at the hub's HEAD the section is hoisted to `Causal/TwoPiece.lean`, same full names).

**[l]** `lean-gx/GX/BBS/CauchyConvex.lean` l.159–161: « theorem IsCauchyEmbeddingFor.causallyConvexIn_range [T2Space N] [SecondCountableTopology N]
    (h : A.IsCauchyEmbeddingFor B C D i S) (hD : D.IsCausal) :
    D.CausallyConvexIn (range i) ⊤ := by »

**[l]** `lean-gx/GX/BBS/FlatSheet.lean` l.225: « theorem adsTimelikeCausality_absolutelyMinimalOn (B : SingularKStructure (-1) M) »

**[l]** `lean-causal/Causal/CBG/Geometry.lean` (hub HEAD) l.297: « singularFlatAxioms : ∀ {M : Type u} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] »

**[r]** *The gluing (T-bbs-s6-extension-glue).* `TwoPiece` asks four things of the gluing's
Causality of record, and each is in hand:
- absolute minimality on `⊤` (l.225);
- a cover by the two open pieces;
- the overlap causally convex in each piece. The overlap is `ι₁(range j₁)`, and `j₁` is a Cauchy
  embedding into a causal, Hausdorff, second countable `e₁`, so l.159–161 applies;
- agreement of the piece relations on the overlap, which follows from that convexity.

Lean-gx imports `Causal.CBG.Ppcm` only under `GX/Lorentz` (DEC-33), so the file goes there.
Under `T2Space` of the gluing, `isCauchySurface` gives the Cauchy clause and `isCausal` the
causality. The other clauses of `IsCauchySurfaceFor` are local, so they are read in a piece. The
gluing is then an extension above `e₁` and `e₂`. If both are maximal, both `ι_k` are onto, and
`antisymmRel_iff` gives the isomorphism. The pair form of `IsParticleStructure.familyGlue` is the
one new structural lemma. Nothing here uses maximality of the common sub-extension, so the
target is independent of § 2.

*The Hausdorffness (T-bbs-s6-glue-hausdorff).* lean-causal proves Sbierski's Thm 3.13 over a
`Causal.CBG.Geometry`. That structure has a field `singularFlatAxioms` (l.297), a flat bundle,
so it does not apply at κ = −1 as it stands. The paper's argument needs three things:
- an extension of `ψ` as an isometry near a corresponding point: at a regular point by chart
  continuation, at a line point by vertex germ rigidity;
- a corresponding pair minimal in `J⁻`, either by Sbierski's Lemma 3.9 or by the paper's
  maximal causal curve in `S⁺₁` (`BordGH`);
- Sbierski's Lemma 3.11, that the enlarged open is still a common sub-extension.

Which of lean-causal's `CorrespondingPoints` model-free core covers the second and third is the
first question. None of the three is written against the strict declarations yet. So the
target is planned, owned by the planner, and the assembly T-bbs-s6-extension2
(`bbsprop:extension2`) waits on it.

`bbsrem:uniqueness_maximal_globally_hyperbolic` stays in the umbrella. Its first claim (no
uniqueness with interactions) needs the § 7 surgery, and its last paragraph defers to colII.

### 4. T-bbs-s6-gh-particle

**[r]** Nothing in `GerochLines` or `CauchyComponents` reaches the vertex reading of N34 § 3 (2).
§ 1 does not need this instance: its hypotheses are instantiated on the regular static base, and
its conclusion holds for every chain. A second candidate for the next plan is a domain of
`e(𝔢(L))` itself, `L` time-like. That space is already a particle structure singular along a
line (`GerochSing` § 4). A time function on it could be the static time of ũAdS₃ about the
singular geodesic, read through rotation-invariant coordinates, which the elliptic holonomy
preserves. This is unchecked: the κ-suspension's coordinates must be read against the strict
declarations first. The target stays planned, owner planner.

### What would settle this entry

- § 1: `CountableCofinality.lean` compiled. The route fails only if `exists_component`'s Opens
  subtype and `connectedComponent x` as a set subtype cannot be identified (a `Homeomorph.setCongr`
  along `(K : Set M) = connectedComponent x` should do).
- § 2: `CommonSubExtension.lean` compiled. It is refuted if the space-like clause of
  `IsCauchySurfaceFor` does not pull back along an open inclusion at a singular point. That would
  be a non-local clause, and nothing in `IsSpacelikeSurface` suggests one.
- § 3: `ExtensionGlue.lean` compiled for the first target. The second is settled by a written
  route for the three steps, or refuted by two maximal extensions in DEC-279's class whose gluing
  along their maximal common sub-extension is not Hausdorff, which would make `bbsprop:extension2`
  false as printed.
- § 4: a check of the κ-suspension's coordinates for a static time.

## N36 (2026-12-04) — after `CountableCofinality`, `CommonSubExtension` and `ExtensionGlue`: the Hausdorffness of the gluing (l.2708–2750) is Sbierski's Thm 3.13 over an interface; what of lean-causal's route is model-free and what needs the κ-structure; the static chart of a time-like line as the one local lemma behind push-up, local time, slices and the static particle

*The planner's entry, for roadmap target T-bbs-s6-glue-hausdorff (research, owner planner), which
it carries out and splits: T-bbs-s6-corr-common-sub, T-bbs-s6-germ-ext-regular,
T-bbs-s6-cone-slice-regular and T-bbs-s6-spherical-cone (new, ready), T-bbs-s6-no-corresponding,
T-bbs-s6-germ-ext-line, T-bbs-s6-cone-slice-line and T-bbs-s6-cbg-causal-inputs (new, planned),
T-bbs-s6-extension2 (re-pointed), T-bbs-s6-line-time, T-bbs-s6-pushup and T-bbs-s6-gh-particle
(refined). **[l]** quotes a strict declaration of lean-gx at the hub's `HEAD` f81ae082, or of
lean-causal at lean-gx's pin 51cbb004 (read in `lean-gx/.lake/packages/Causal/lean-causal/`),
with file and line; « scaffold » marks a quote of `lean-causal/scaffold/` at the hub's `HEAD`.
**[t]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`. **[r]** is the planner's reasoning,
checked against the declarations it names, not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The printed proof (Zorn on causal curves in `S⁺₁`, then « By compactness of `l₁` »)
  needs the openness of the corresponding set along a curve, which it does not prove. Sbierski's
  route does not need it: a corresponding point minimal in `J⁻` (Lemma 3.9), a germ of `ψ` there
  (Lemma 3.8), a slice (Thm 3.6). That route is the one of record (proposed delegated reading
  **R1**, factorisation) **[r]**.
- **§ 2.** Of lean-causal's Thm 3.13, everything is model-free except four facts:
  - the causal calculus of a globally hyperbolic member (compact diamonds, Tarentin, push-up,
    compact `J⁺(S) ∩ J⁻(x)`), consumed through `KSide`;
  - the germ extension at a corresponding pair (A3);
  - the cone slice at a boundary point (B4);
  - injectivity of the enlarged map, which lean-causal gets from a time function.

  `singularFlatAxioms` enters only through push-up, Tarentin, causal arc-connectedness, chronal
  neighbours and `K⁻` density. At κ = −1 with `Sing = ∅` (no BTZ point), each of these is either
  in lean-gx already or is a consequence of push-up **[r]**.
- **§ 3.** The three model-free ports and the regular-point cases of A3 and B4 are closer-sized
  now. They are four ready targets, with the spherical cone (§ 5) **[r]**.
- **§ 4.** The assembly is a Thm 3.13 for common sub-extensions over a named interface. It
  includes the injectivity of the enlarged map, from the germs on both sides and the identity
  principle, with no time function. It waits on the three ports **[r]**.
- **§ 5.** At a line point, every missing local fact is a consequence of one lemma, **the static
  chart of a time-like line**: a causal isomorphism from a neighbourhood of a line point of
  `e(𝔢(L))` onto an open set of the static spacetime `ℝ × H_α`, with the line going to
  `ℝ × {apex}` (`H_α` the spherical cone of angle `α` and radius `π/2`). The missing facts are
  push-up, a local time function, the cone slice, and the instance of T-bbs-s6-gh-particle.
  The metric part, `H_α`, is ready. The chart is T-bbs-s6-line-time, re-scoped; its first
  question is unchanged **[r]**.
- **§ 6.** The causal inputs (compact diamonds and Tarentin) for DEC-279's class are a Geroch
  (iii)⇒(i) at κ = −1. lean-causal's engine for it is sorry-free but lives in the scaffold. This
  part is planned, owner planner **[r]**.
- **§ 7.** The frontier beyond `bbsprop:extension2`:
  - `bbsrem:uniqueness_maximal_globally_hyperbolic` needs § 7's surgery. That is a scope
    question.
  - The orbit package of DEC-215 is now a planned master target.
- Proposed readings: **R1** (§ 1, factorisation). A second one, on § 7's scope, is left as the
  question of a needs-ruling target. OQ-175 is untouched.

### 1. The printed argument, and the route of record

**[t]** l.2578: « From now we assume that $M$ is globally hyperbolic, admitting a compact Cauchy
surface $S$. » l.2465: « A singular AdS spacetime is globally hyperbolic if it admits a Cauchy
surface. »

**[t]** l.2716–2718: « Up to time reversal, we can assume that $x_1$ lies
in $S^+_1$: it implies that all the $\varphi_1(y_n)$ lies in $I^-(S^+_1)$, and that,
if $U_1$ is small enough, $U_1 \cap I^-(x_1)$ is contained in $\varphi_1(M')$. It is an open
subset, hence $\varphi$ extends to some AdS isometry $\overline{\varphi}$ between $U_1$ and $U_2$
(reducing the $U_i$ if necessary). »

**[t]** l.2732: « By compactness of $l_1$, this extension can be performed along the entire
$l_1$, »

**[r]** The printed proof has three steps.
- *The germ.* « $U_1 \cap I^-(x_1)$ is contained in $\varphi_1(M')$ » is lean-causal's
  `Kminus_inter_Jplus_subset_of_causallyConvexIn` (CorrespondingPoints.lean l.129), provided `x₁`
  has a neighbourhood inside `J⁺(S₁)`. That proviso is `KSide.separates`.
- *The minimal point.* « It is an open subset, hence φ extends » reads the isometry on one
  connected piece and extends it. That is A3.
- *The continuation.* Zorn gives a maximal past causal curve `l₁ ⊆ S⁺₁` and its endpoint `y₁`.
  Carrying the germ along `l₁` « by compactness » needs every point of `l₁` to correspond to a
  point of `S⁺₂`, and the germs to agree on overlaps. That is Sbierski's Lemma 3.8 (`C` open in
  `∂U`) together with `prop:C_connexe` (`C` closed), neither of which the paper proves.

Sbierski's Lemma 3.9 reaches a point with (3.10) directly: a `≤`-minimal point of the compact
`J⁺(S) ∩ J⁻(p₀) ∩ ∂U` corresponds to some point, by the cluster argument
(`IsCorrPair.exists_corresponds_of_le`). No continuation along a curve is needed. Lemma 3.11 then
gives the slice. Hence reading **R1**, below, on factorisation grounds: the route of record is
Sbierski's. The paper's continuation is recorded as a finding on the proof, not on the statement.

### 2. Anatomy of lean-causal's Thm 3.13: model-free, and what the geometry supplies

**[l]** `Causal/CBG/NoCorresponding.lean` l.396–399:
« theorem exists_extension (h : CGHDData 𝔊 s t U ψ S)
    (hC : (correspondingSet (U : Set M) ψ).Nonempty) :
    ∃ (U' : Opens M) (ψ' : M → N), U < U' ∧ 𝔊.IsMor s t U' ψ' ∧ EqOn ψ' ψ U ∧
      (𝔊.causality s).GloballyHyperbolicOn U' ∧ (𝔊.causality s).IsCauchySurfaceOn U' S := by »

**[l]** `Causal/CorrespondingPoints.lean` l.291–302 (the structure all of Lemma 3.9 consumes):
« structure KSide (C : Causality M) (S Sing : Set M) : Prop where
  pushUp : C.PushUp
  causal : C.IsCausal
  isClosed_Jplus : ∀ x, IsClosed (C.Jplus ⊤ {x})
  isClosed_Jminus : ∀ x, IsClosed (C.Jminus ⊤ {x})
  Kminus_reg : ∀ x ∉ Sing, C.Kminus ⊤ {x} = C.Iminus ⊤ {x}
  mem_Zminus : ∀ x ∉ Sing, x ∈ C.Zminus
  Kminus_sing : ∀ x ∈ Sing, C.Kminus ⊤ {x} = C.Jminus ⊤ {x} \ {x}
  Iminus_sing : ∀ x ∈ Sing, C.Iminus ⊤ {x} = ∅
  dense : ∀ x, C.Jminus ⊤ {x} ⊆ closure (C.Kminus ⊤ {x})
  separates : ∀ y ∈ C.Jplus ⊤ S \ S, C.Jplus ⊤ S ∈ 𝓝 y
  isCompact : ∀ x, IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {x}) »

**[l]** `Causal/CBG/Corresponding.lean` l.237–240 and l.249–251: « theorem kSide_future (s :
𝔊.Str M) (hG : (𝔊.causality s).GloballyHyperbolic) {S : Set M}
    (hS : (𝔊.causality s).IsCauchySurface S) :
    KSide (𝔊.causality s) S (𝔊.sing s 0) := by
  have h := 𝔊.singularFlatAxioms s » … « isClosed_Jminus := hG.isClosed_Jminus_singleton
h.tarentin
      Kminus_reg := fun x hx => h.pushUp.Kminus_eq_Iminus ((h.mem_Zminus_iff x).2 hx)
      mem_Zminus := fun x hx => (h.mem_Zminus_iff x).2 hx »

**[l]** `Causal/CompactMinimal.lean` l.115–117: « theorem exists_minimal_of_isCompact [T2Space M]
(hcaus : C.IsCausal)
    (hcl : ∀ x, IsClosed (C.Jminus ⊤ {x})) {K : Set M} (hK : IsCompact K) (hne : K.Nonempty) :
    ∃ p ∈ K, ∀ q ∈ K, C.le ⊤ q p → q = p := by »

**[l]** `Causal/CBG/FromModel.lean` l.2234–2236: « theorem isCauchySurfaceOn_sup_of_slice
[T2Space M] (hcaus : C.IsCausal) {S Γ : Set M}
    (hac : C.IsAcausal S) {A N : Opens M} (hA : C.IsCauchySurfaceOn A S)
    (hN : C.IsCauchySurfaceOn N Γ) (hΓ : Γ ⊆ A) : C.IsCauchySurfaceOn (A ⊔ N) S := by »

**[r]** The route, field by field. Its pieces are in four places:
- `CorrespondingPoints`, `CorrespondingSpacelike` and `CompactMinimal`: ETT layer, no model,
  importable under `GX/Lorentz` (DEC-33);
- `CBG/Corresponding` and `CBG/NoCorresponding`: Level A, over a `CBG.Geometry`;
- `CBG/FromModel`'s `section ModelFree`, `GermPiece` and `SliceGeneral`: statements over
  Causalities only, in a strict module that also builds Level B.

| step | lean-causal | model-free? | input at κ = −1, DEC-279's class |
|---|---|---|---|
| `IsCorrPair` of a CGHD | `CGHDData.isCorrPair` (Corresponding l.198) | the proof is: two morphisms, causal convexity of `U` and `ψ(U)`, causal arc-connectedness | lean-gx has every piece: `IsCommonSub.isCauchyEmbeddingFor`, `causallyConvexIn_range` (CauchyConvex l.159), `IsIsometricEmbedding.le_range_iff`/`lt_range_iff` (ExtensionGlue § 1), `causallyArcConnected` (CauchyConvex l.120) |
| the gluing is T2 iff `C = ∅` | `t2Space_gluing_iff` (NoCorresponding l.425) | yes (`Gluing`, `corresponds_iff_mem_gluingC`) | `t2Space_glue_iff` (KStructureGlue l.454): the same clause, unfolded |
| `KSide` future and past | `kSide_future`/`_past` (Corresponding l.237, l.262) | the derivation is, from push-up, Tarentin, GH, `Zminus`/`Zplus`, density, curves extending, compact `J⁺(S) ∩ J⁻(x)` | push-up: regular points done (`pushUpOn_regOpens`), line points T-bbs-s6-pushup; `Zminus`/`Zplus`: `IsSingLinePointVia.mem_Zminus` (ChronalNeighbours l.255) and its twins; curves extend: `curvesExtendOn_of_t1_secondCountable` (T1, second countable); density: the non-BTZ branch of `SingularFlatAxioms.K_densite_sing` (SingularFlat l.478–509) uses push-up and `Zminus`/`Zplus` only; **GH, Tarentin and the compactness are missing** (§ 6) |
| Lemma 3.9 | `exists_spacelike_corresponding` (NoCorresponding l.228) | yes, given `KSide`: minimal point + `exists_corresponds_of_le` + `K_monotone` | `K_monotone` with `Sing = ∅` is push-up (`q ≤ p₀`, `x ≪ q` ⇒ `x ≪ p₀`) |
| A3, germ at a corresponding pair | field `germExt_future`/`_past` (Geometry l.346, l.360); discharged at Level B by `germ_ext_reg` (FromModel l.1768) | the piece is model-free: `germ_exists_piece` (FromModel l.1583), `germ_tendsto_of_corresponds` (l.1718), `germ_exists_open_subset_connectedComponentIn` (l.1560); only « one element of `G` on a connected regular piece, extended » is the model | regular `p`, `q`: GX's `IsIsoEmbedding.exists_smul_eq` (KStructureGlue l.124) and `kGroup_eq_of_eqOn` (VertexGermRigidity l.228); line points: § 5 |
| A4, slice | field `slice_future`/`_past` (Geometry l.376, l.386); from B4 `coneSliceFuture`/`Past` (Geometry l.680, l.689) by `slice_future_of_cone` (FromModel l.2506) | the assembly is model-free (`isCauchySurfaceOn_sup_of_slice`, `extend_of_cauchy_nbhd`, `slice_assemble`) | regular points: a static cone slice through `exists_isIso_adsCover` (PushUpRegular l.164); line points: § 5 |
| the enlarged map is a morphism | `isMor_piecewise` (NoCorresponding l.159) | the sheaf law of `IsMor` | `IsIso` is local (`isIso_of_locally_eqOn`, CommonSubExtension l.156) |
| the enlarged map is injective | `IsCGHD.injOn` from the field `timeFunction` (Geometry l.319) | no | **replaced** (§ 4): germs from both sides and the identity principle, no time function |

So at κ = −1, with no BTZ point, `singularFlatAxioms` reduces to push-up, Tarentin and facts
lean-gx has. What has no strict form at κ = −1 is listed in §§ 5–6.

### 3. What is closer-sized now

**[l]** `lean-gx/GX/BBS/PushUpRegular.lean` l.164–165: « theorem exists_isIso_adsCover {x : M} (hx :
x ∉ A.sing) :
    ∃ ψ : OpenPartialHomeomorph M (AdSCover 2), x ∈ ψ.source ∧ ψ.source ⊆ A.singᶜ ∧ »

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean` l.304–306: « theorem
isCauchySurfaceOn_staticDomain [Causal.GeodesicSpace X] {g f : X → ℝ}
    (hg : LipschitzWith 1 g) (hf : LipschitzWith 1 f) (hfg : ∀ x, 0 < f x ↔ 0 < g x)
    (hcg : ∀ c : ℝ, 0 < c → _root_.IsComplete {x | c ≤ g x}) »

**[l]** `lean-gx/GX/BBS/KStructureGlue.lean` l.124–127: « theorem IsIsoEmbedding.exists_smul_eq (h :
B.IsIsoEmbedding A j) {w : W} (hw : w ∉ B.sing)
    {b : OpenPartialHomeomorph W X} (hb : b ∈ B.atlas) (hwb : w ∈ b.source)
    {e : OpenPartialHomeomorph M X} (he : e ∈ A.atlas) (hwe : j w ∈ e.source) :
    ∃ g : G, ∀ᶠ w' in 𝓝 w, e (j w') = g • b w' := by »

**[r]** Three targets, pairwise independent.

**(a) T-bbs-s6-corr-common-sub**, `GX/Lorentz/CommonSubCorrespond.lean`. It covers the rows
« IsCorrPair », « T2 iff `C = ∅` », « KSide » and « Lemma 3.9 » of the table.
- The `KSide` row takes the four missing facts as hypotheses: `D.GloballyHyperbolic`,
  `D.Tarentin`, `D.PushUp`, and the two compactnesses.
- Everything else is derived.
- It is the first piece of the interface of § 4.

**(b) T-bbs-s6-germ-ext-regular**, `GX/Lorentz/GermExtRegular.lean`: A3 when `p` and `q` are
both regular, past and future (the future form for `C.dual`, as `germ_ext_reg` does).
- `germ_exists_piece` with `Q`, `Q'` the sources of charts of `A₁` at `p` and of `A₂` at `q`
  gives a connected open piece `A`, with `ψ(A)` in the second chart.
- `ψ` reads on `A` as one `g ∈ G₋₁`. It does so locally by `exists_smul_eq`, and the element is
  locally constant by `kGroup_eq_of_eqOn`, so constant on the connected `A`.
- `φ := e_q⁻¹ ∘ (g • ·) ∘ e_p` is defined near `p`. `g • e_p(p) = e_q(q)` because
  `germ_tendsto_of_corresponds` gives `ψ → q` along `A` and `e_q` is continuous.
- `φ = ψ` on `O ∩ U` by the identity principle, on the component that
  `germ_exists_open_subset_connectedComponentIn` provides.
- The causal hypotheses of `germ_exists_piece` (GH and Tarentin of `D₂`, strong causality of
  `D₁`, push-up, closed `J⁺`, a `T ⊆ V` with `J⁺(T) ∈ 𝓝 q`) are carried, named as in
  lean-causal.

**(c) T-bbs-s6-cone-slice-regular**, `GX/Lorentz/ConeSliceRegular.lean`: B4 in the form of
`coneSliceFuture` and `coneSlicePast` (Geometry l.680–690), at a regular point of a singular
`(−1)`-structure, for every Causality extending its precausality. Read through
`exists_isIso_adsCover`, `IsIso.chartIso` and `adsStaticHomeo`, the construction is
`minkowski_coneSlice`'s (Flat/CBGSlice l.202) in the static `ℝ × AdSHemi 2`:
- `K` is a closed slice ball on the cone of `y`;
- `N` is the static domain over a slightly larger slice ball, shifted in time (a time
  translation is a causal automorphism of `staticCausality`);
- `Γ` is its slice, a Cauchy surface by `isCauchySurfaceOn_staticDomain`.

The compactness of the closed slice ball is `AdSHemi.isComplete_superlevel_pole`'s argument at a
general centre, or properness of small balls.

### 4. The interface, and injectivity without a time function

**[r]** **T-bbs-s6-no-corresponding**, `GX/Lorentz/NoCorresponding.lean`. It is a structure on
a class `P ⊆ causalExtensionTargets` with three groups of fields:
- **(K)**, for each member `(N, B, D)` with Cauchy surface `T`: `D.GloballyHyperbolic`,
  `D.Tarentin`, `D.PushUp`, and `IsCompact (J⁺(T) ∩ J⁻(x))` and `IsCompact (J⁻(T) ∩ J⁺(x))`;
- **(A3-line)**: the germ at a corresponding pair whose points are line points;
- **(B4-line)**: the cone slice at line points.

(b) and (c) discharge the regular cases. Type agreement (a regular point corresponds only to a
regular one) is part of A3-line (§ 5). The conclusions:
- **Thm 3.6** for common sub-extensions: if `W` has a corresponding pair, then `W` is not
  maximal.
- **Thm 3.13**: the maximal `W` of `exists_maximal_commonSub` has none.
- Its gluing is T2. With `exists_isIso_of_isMax_of_pairGlue_causal` this gives
  `bbsprop:extension2` for every class satisfying the interface.

The enlarged open `W' = W ⊔ N` is a common sub-extension, by three facts:
- *Cauchy of record:* `isCauchySurfaceOn_sup_of_slice`, then `IsCauchySurfaceFor.restrictOpens`
  (CommonSubExtension § 1).
- *Local isometry:* `ψ` on `W`, `φ` on `N`, glued by `isIso_of_locally_eqOn`.
- *Injectivity.* Let `p` be the slice point and `q` its partner. A3 applied to the inverse pair
  `(f(W), f⁻¹)` at `(q, p)` gives `φ'` near `q` with `φ' = f⁻¹` on `O' ∩ f(W)` and
  `φ'(q) = p`. Then `φ' ∘ φ` is a local isometry near `p`. It equals the identity on the open set
  `O ∩ W ∩ φ⁻¹(O')`, which is non-empty because `p ∈ closure W`. By the identity principle it is
  the identity on a connected neighbourhood `O₀ ⊆ φ⁻¹(O')` of `p`. Hence:
  - if `x ∈ O₀ ∖ W`, `y ∈ W` and `φ(x) = f(y)`, then `x = φ'(φ(x)) = f⁻¹(f(y)) = y ∈ W`, a
    contradiction;
  - on `O₀`, `φ` is injective since `φ' ∘ φ = id`.

  Taking the slice `N ⊆ O₀` makes the enlarged map injective. Sbierski's Lemma 3.3 and the field
  `timeFunction` are not needed. This is why the interface asks A3 at the pair `(q, p)` as well:
  it is the same field applied to the inverse common sub-extension.

**R1 (proposed delegated reading, factorisation; for the master to record).** The Hausdorff step
of `bbsprop:extension2` (l.2708–2750) is of record Sbierski's Thm 3.13 route: Lemma 3.9, the germ
of Lemma 3.8, the slice of Thm 3.6. It is not the printed continuation along a causal curve of
`S⁺₁` (l.2722–2737). It is proved for common sub-extensions over the named interface above, and
lean-causal's model-free core is reused. `bbsprop:extension2` is marked only when every field of
the interface holds for DEC-279's class, with no field carried. Grounds:
- factorisation: one Thm 3.13 over an interface, with the flat and κ = −1 cases as instances;
- the printed continuation needs `C` open and closed along a curve, which the paper does not
  argue (l.2732);
- the statement is unchanged.

### 5. Line points: the static chart of a time-like line

**[l]** `lean-causal/Causal/Static.lean` l.788 and l.873: « theorem pushUp : (staticCausality
X).PushUp := by »; « theorem globallyHyperbolic [ProperSpace X] : (staticCausality
X).GloballyHyperbolic := by ».

**[l]** `lean-gx/GX/BBS/PushOffLocal.lean` l.45–46 (module doc): « `…PushAngle.exists_pt_eq`
(every regular point of `e(ℍ^±)` near the vertex is such a point, with `ρ < ±T`). »

**[r]** AdS₃ in static coordinates about a time-like geodesic is
`−cosh²ρ dt² + dρ² + sinh²ρ dφ²`. Put `σ = arctan(sinh ρ)`, so that `dσ = dρ / cosh ρ` and
`sin σ = tanh ρ`. The metric becomes `cosh²ρ (−dt² + dσ² + sin²σ dφ²)`, with `σ ∈ [0, π/2[`.
Conformally, then, it is the static spacetime over the open hemisphere: GX's `AdSHemi 2` and
`adsStaticHomeo`. A massive particle of cone angle `α` replaces `φ ∈ ℝ/2πℤ` by `φ ∈ ℝ/αℤ`. The
space becomes `H_α`, the spherical cone of angle `α` and radius `π/2`, with distance given by the
spherical law of cosines, `cos d = cos σ₁ cos σ₂ + sin σ₁ sin σ₂ cos(min(δ, π))`, and
`d = σ₁ + σ₂` across `δ ≥ π`. The causal structure is conformally invariant, so
`staticCausality H_α` is the causality of the particle near its line. Every local fact missing
at a line point follows:
- **push-up** is `pushUpOn_of_chartIso` with `staticCausality.pushUp`. That answers the first
  question of T-bbs-s6-pushup: it is the chart route, with the static cone as the model that has
  push-up;
- **a local time function** is the static time `t`. That is T-bbs-s6-line-time's statement, and
  `t` is strictly increasing along `staticLe` with distinct ends;
- **the cone slice** is (c)'s construction over `H_α`, since `isCauchySurfaceOn_staticDomain` is
  stated for every geodesic `X`;
- **T-bbs-s6-gh-particle's instance** is `ℝ × H_α` itself, or its static domain over
  `π/2 − d(·, apex)`. Its step (2), « a vertex reading at a line point », is the same chart read
  backwards.

So one chart serves T-bbs-s6-pushup, -line-time, -cone-slice-line and -gh-particle. Its two parts:
- **`H_α` as a geodesic metric space** (T-bbs-s6-spherical-cone, ready). The template is
  lean-causal's `Causal/Model/Cone.lean`, a separation quotient of `ℝ≥0 × ℝ/αℤ` with an explicit
  distance, the planar law of cosines replaced by the spherical one. Also: complete superlevel
  sets of `π/2 − d(·, apex)`, closed balls of radius `< π/2` compact, and `H_{2π} ≅ AdSHemi 2`.
- **The chart** (T-bbs-s6-line-time, re-scoped; not ready). PushOffLocal's `(T, ρ, φ)` are
  cylindrical coordinates about the line's development, but `exists_pt_eq` reaches only the
  regular points of `e(ℍ^±)`, not the de Sitter part of the link. Cylindrical coordinates about
  a time-like geodesic are global in AdS. The open point is the page and angle section
  (`PushAngle`) over the de Sitter annulus of `𝔢(L)`. That is the line-time target's first
  question, unchanged, and it is now known to be the only one.

**A3 at line points** (T-bbs-s6-germ-ext-line, planned).
- *Type agreement.* Suppose `q` is a line point and `p` corresponds to it. The line of `N₂`
  below `q` is chronal (LineChronal), so its points near `q` lie in `I⁻(q) ∩ J⁺(T₂) ⊆ f(W)`
  (`Kminus_inter_Jplus_subset_of_causallyConvexIn`). Their preimages are singular points of `W`,
  and they converge to `p` (`germ_tendsto_of_corresponds` for the inverse pair). `A₁.sing` is
  closed, so `p` is a line point. The converse is symmetric.
- *The germ.* At a line point `a ∈ W` of the line through `p`, below `p`, `f` is a vertex-germ
  isomorphism, which develops as one `h` (`vertex_germ_rigidity_all`). Carrying it from `a` to
  `p` uses the translation atlas of the line (LineAtlas), or the static chart once built.
- Whether the translation atlas alone suffices is the first question. The target depends on
  germ-ext-regular for the regular part of the piece.

### 6. The causal inputs (K) for DEC-279's class

**[l]** scaffold `lean-causal/scaffold/CausalScaffold/GerochEquiv.lean` l.695–698: « theorem
globallyHyperbolic_of_isCauchySurface_of_isOpen (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hL : C.LocallyCausallyClosed)
    (hJm : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W))
    (hJp : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) {S : Set M} »

**[r]** DEC-279's class carries a Cauchy surface of record, T2, second countability and a causal
`D`. It does not carry compact diamonds, Tarentin or compact `J⁺(T) ∩ J⁻(x)`. This is the gap
between the paper's « globally hyperbolic » (l.2465: « admits a Cauchy surface ») and lean-causal's
`GloballyHyperbolic` (causal and compact diamonds), that is, Geroch's (iii)⇒(i).
- lean-causal's engine is sorry-free but in the scaffold, so strict lean-gx cannot import it.
  OQ-130 (a) is the open question of whether it holds without causal openness. It is not
  touched here.
- Its local inputs at κ = −1 are:
  - openness of `J^∓` of open sets (push-up and openness of `I^∓`);
  - local causal closedness (closedness of `staticLe` on small static boxes);
  - strong causality.
  Regular points read them through `exists_isIso_adsCover`, line points through § 5's chart.
- Two routes: graduating the engine into strict lean-causal (the ETT loop's lease, and a pin
  bump of lean-gx), or a lean-gx proof for particle structures.

Choosing between them, and splitting, is the planner's next job once § 5's chart exists. Hence
T-bbs-s6-cbg-causal-inputs, planned, owner planner, after T-bbs-s6-pushup and T-bbs-s6-line-time.
No reading is proposed to carry (K) in the class. That would narrow DEC-279's class below the one
for which `bbsprop:extension1` holds, and the maximal extension of record would no longer be
maximal for it.

### 7. The frontier beyond `bbsprop:extension2`

**[t]** l.2767–2769: « The uniqueness of the maximal globally hyperbolic AdS extension is no
longer true if
we allow interactions. Indeed, in the next section we will see how,
given some singular AdS spacetime without interaction, to define a surgery near a point in a
singular line, »

**[r]**
- `bbsrem:uniqueness_maximal_globally_hyperbolic`:
  - Its first claim is a non-uniqueness built by § 7's surgery (`surg:sec`, l.2942,
    `bbslem:surgery_key`). The ledger rows of § 7 are blocked on « §7 is AdS-specific: REVIEW §A
    row 48 reads it out of scope (a reading, not a ruling) » (`papers/bbs/certificate/
    curation.toml`).
  - Its second paragraph defers to colII.
  - It is a needs-ruling target, T-bbs-s6-uniqueness-remark. Its one question: is § 7 in the
    programme's scope? The master may take that question as delegated, on programme grounds.
- T-bbs-s6-gh-particle: its step (1) is T-bbs-s6-spherical-cone and its step (2) is § 5's chart.
  It now depends on both.
- §§ 4–5: DEC-215's orbit package `orbit-surface-topology` does not exist. Its three cited inputs
  are stated over the isotropic line fields with their degree-2 singular points, so they wait on
  T-bbs-ds-isotropic-spacelike. It becomes the planned master target T-bbs-orbit-surface-topology.

### What would settle this entry

- § 2–3:
  - (a): a compiled `CommonSubCorrespond.lean`. It would fail if the extension of `f : W → N₂` to
    a map `N₁ → N₂` (`IsCorrPair` takes `ψ : M → N`) does not keep `continuousOn` on `W`. It
    does, by `ContinuousOn.congr`.
  - (b): a compiled `GermExtRegular.lean`.
  - (c): a compiled `ConeSliceRegular.lean`. It is refuted if a time translation of
    `staticCausality` is not a causal automorphism, which `staticLe`'s definition (l.305) rules
    out.
- § 4: the assembly compiled. The injectivity argument is refuted only by a failure of the
  identity principle for κ-structures on a connected open set meeting a line, which
  RegConnected excludes.
- § 5: the metric of the spherical cone compiled; then a causal isomorphism from a neighbourhood
  of a line point of `e(𝔢(L))` into `ℝ × H_α`. It is refuted if the causal relation of record at
  a line point (FutPast's `KLe` at the vertex) differs from `staticLe` across the axis. That
  would make the particle's causality not conformally static, against the metric computation
  above.
- § 6: either the graduated engine with its local inputs at κ = −1, or a counterexample. The
  counterexample would be a member of DEC-279's class with a Cauchy surface of record and a
  non-compact diamond.

## N37 (2026-12-04) — after `CommonSubCorrespond`, `GermExtRegular` and `ConeSliceRegular`: the enlargement of a common sub-extension is one lemma over named germs and a named slice; the translation atlas alone does not carry a germ to a line point, and the static chart is not needed for it either; the graph-cylinder chart of a line point is separable from `H_α`

*The planner's entry (plan of 2026-12-04, BBS, thirtieth), for T-bbs-s6-no-corresponding,
T-bbs-s6-germ-ext-line and T-bbs-s6-line-time (refined), and the new targets
T-bbs-s6-common-sub-enlarge, T-bbs-s6-corr-type-agree, T-bbs-vertex-germ-suspension,
T-bbs-s6-line-germ-model and T-bbs-s6-line-cylinder-chart. **[l]** quotes a strict declaration of
lean-gx at the hub's `HEAD` a0f62683, or of lean-causal at lean-gx's pin (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line. **[r]** is the planner's
reasoning, checked against the declarations it names, not compiled. No earlier entry is edited.*

### Outcome

- **§ 1.** The three landed files fix the interface of N36 § 4 in Lean names. The enlargement
  step of Thm 3.6 (a common sub-extension with a corresponding pair is not maximal) needs no
  type information about the pair once the germ at `(p, q)`, the germ at the inverse pair
  `(q, p)` and a cone slice at `p` are named. It is one closer target,
  **T-bbs-s6-common-sub-enlarge**, ready. T-bbs-s6-no-corresponding keeps the interface, Thm 3.13
  and the assembly, planned on it **[r]**.
- **§ 2.** N36 § 4's injectivity argument applies the identity principle « on a connected
  neighbourhood `O₀` of `p` ». The strict identity principle asks a preconnected set *inside the
  regular part*. For a particle structure every point has arbitrarily small open neighbourhoods
  with connected, non-empty regular part (RegConnected), which closes the gap at line points too **[r]**.
- **§ 3. The question of T-bbs-s6-germ-ext-line: no.** The translation atlas does not carry a
  germ along a segment of the line. It records the singular set and its proper time only, and
  A3 asks for an isomorphism on an open set. The static chart is not needed either. The vertex
  readings of a particle structure, the centring translations of the model and
  `vertex_germ_rigidity_all` carry the germ, provided one model lemma holds: *a vertex germ
  isomorphism is, near the vertex, the suspension of a global lifted HS-isomorphism*. The atlas
  enters at one place, to show that the parameter shift along the line is zero, so that the
  extension sends `p` to `q` **[r]**.
- **§ 4.** Hence the split of T-bbs-s6-germ-ext-line:
  - type agreement, ready (**T-bbs-s6-corr-type-agree**);
  - the vertex germ as a suspension, every κ, ready (**T-bbs-vertex-germ-suspension**);
  - the line germ extension in the model, planned on it (**T-bbs-s6-line-germ-model**);
  - the transport to a corresponding pair of line points (the target itself, re-scoped).
  **[r]**
- **§ 5.** T-bbs-s6-line-time's first question (does PushOffLocal's `(T, ρ, φ)` chart a whole
  neighbourhood of a line point, de Sitter annulus included) does not involve `H_α`. It is
  **T-bbs-s6-line-cylinder-chart**, ready. The causal comparison with `staticCausality H_α` stays
  in T-bbs-s6-line-time **[r]**.
- No reading is proposed. OQ-175 is untouched. Five ready targets in lean-gx, pairwise
  independent and in five distinct new files: T-bbs-s6-spherical-cone,
  T-bbs-s6-common-sub-enlarge, T-bbs-s6-corr-type-agree, T-bbs-vertex-germ-suspension,
  T-bbs-s6-line-cylinder-chart.

### 1. The enlargement over named germs and a named slice

**[l]** `lean-gx/GX/Lorentz/CommonSubCorrespond.lean` l.575–583 (the corner point, from the named
causal inputs on both members):
« theorem IsCommonSub.exists_spacelike_of_pushUp {e₁ e₂ : ExtensionFor P A C S}
    {W : Opens e₁.N} (hW : IsCommonSub e₁ e₂ W) {f : W → e₂.N}
    (hf : (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f) »
with conclusion (l.587–589) « ∃ p ∈ Causal.CBG.correspondingSet (W : Set e₁.N) ψ,
      e₁.D.Jminus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jplus ⊤ (e₁.i '' S) = {p} ∨
      e₁.D.Jplus ⊤ {p} ∩ frontier (W : Set e₁.N) ∩ e₁.D.Jminus ⊤ (e₁.i '' S) = {p} ».

**[l]** `lean-gx/GX/Lorentz/GermExtRegular.lean` l.237–238 (the form of a germ):
« ∃ Φ : OpenPartialHomeomorph M N, p ∈ Φ.source ∧ Φ.source ⊆ A.singᶜ ∧ A.IsIso B Φ ∧
      Φ p = q ∧ EqOn Φ ψ (Φ.source ∩ U) ».

**[l]** `lean-gx/GX/Lorentz/ConeSliceRegular.lean` module doc (the form of a slice, lean-causal's
`coneSliceFuture` read on `(M, C)`): « K ⊆ O ∧
>   (∀ z ∈ K, z ∉ singY 0 ∧ z ≠ y ∧ causalityY.le O z y) ∧
>   ∀ V : Set Y, IsOpen V → K ⊆ V → ∃ (N : Opens Y) (Γ : Set Y), y ∈ N ∧ N ≤ O ∧
>     Γ ⊆ N ∧ Γ ⊆ V ∧ causalityY.IsCauchySurfaceOn N Γ ».

**[l]** lean-causal `Causal/CBG/FromModel.lean` l.2359–2362:
« theorem mem_of_le_of_mem_interior_Jplus_of_mem_Zminus (hconv : C.CausallyConvexIn (U : Set M) ⊤)
    (hSU : S ⊆ U) (hpU : p ∈ closure (U : Set M)) (hpush : C.PushUp)
    (hcorner : C.Jminus ⊤ {p} ∩ frontier (U : Set M) ∩ C.Jplus ⊤ S = {p}) {z : M}
    (hZz : z ∈ C.Zminus) (hz : z ∈ interior (C.Jplus ⊤ S)) (hzp : C.le ⊤ z p) (hne : z ≠ p) : »
and l.2264–2270, `extend_of_cauchy_nbhd` (« ∃ U' : Opens M, U < U' ∧ (U' : Set M) ⊆ U ∪ O ∧
C.GloballyHyperbolicOn U' ∧ C.IsCauchySurfaceOn U' S »).

**[l]** `lean-gx/GX/BBS/CommonSubExtension.lean` l.387–390: « def IsCommonSub (e₁ e₂ : ExtensionFor
P A C S) (W : Opens e₁.N) : Prop :=
  range e₁.i ⊆ W ∧ e₁.D.IsCauchySurfaceOn W (e₁.i '' S) ∧
    ∃ f : W → e₂.N, (e₁.B.restrictOpens W).IsIsometricEmbedding e₂.B f ∧
      ∀ x (hx : e₁.i x ∈ W), f ⟨e₁.i x, hx⟩ = e₂.i x »; l.156 `isIso_of_locally_eqOn`.

**[r]** The enlargement, in the setting of CommonSubCorrespond § 3 (κ = −1,
`P ⊆ causalExtensionTargets`, `e₁ e₂`, `W` with `IsCommonSub e₁ e₂ W`, `f`, `ψ`, `g` as there,
`T = e₁.i '' S`). Take a point `p ∈ correspondingSet W ψ` with the future corner
`J⁻(p) ∩ ∂W ∩ J⁺(T) = {p}`, and `q` with `Corresponds W ψ p q`. Take as named hypotheses:
- (G) a germ `Φ` at `(p, q)`, in GermExtRegular's form without the clause
  `Φ.source ⊆ A.singᶜ`;
- (G′) a germ `Φ'` at `(q, p)` for the inverse pair `(f(W), g)`;
- (S) a future cone slice at `p` for `e₁.D`, in the form above, without the regularity clause;
- `e₁.D.GloballyHyperbolic` and `e₁.D.PushUp`.

Then some `W' > W` has `IsCommonSub e₁ e₂ W'`. The past corner is the same for `D.dual`. Route:
1. *The slice inside the germ.* `J⁺(T) ∈ 𝓝 p` follows from the corner (`p ∈ J⁺(T) \ T`) and
   `Jplus_mem_nhds_of_isCauchySurface`, which CommonSubCorrespond's `kSide_of_pushUp` already
   uses for `separates`. Put `O := interior J⁺(T) ∩ Φ.source ∩ Φ⁻¹(Φ'.source) ∩ O₀`, with `O₀` of
   § 2. Apply (S) at `O`. Every `z ∈ K` lies in `W`, by `mem_of_le_of_mem_interior_Jplus_of_mem_Zminus`:
   `z ∈ Z⁻` holds for every point of a particle structure
   (`IsParticleStructure.mem_Zminus_inter_Zplus`, ChronalNeighbours l.310), which is why (S)
   needs no regularity clause. So `V := W ∩ O` contains `K`, and (S) gives `N ∋ p` with
   `N ≤ O` and a Cauchy surface `Γ ⊆ W` of `N`.
2. *Cauchy of record.* `extend_of_cauchy_nbhd` gives `W' := W ⊔ N`, `W < W'`, with `T` a Cauchy
   surface of `W'`. The inputs are global hyperbolicity, causal arc-connectedness of record
   (CauchyConvex l.120), and curves extending (`curvesExtendOn_of_t1_secondCountable`).
3. *The map.* `f' := ψ` on `W`, `Φ` on `N`. It is well defined because `Φ = ψ` on
   `Φ.source ∩ W`. It is locally an isomorphism, by `isIso_of_locally_eqOn` with the pieces `Ψ`
   of `exists_isIso_restrictOpens` (GermExtRegular § 3) and `Φ`. It is an open partial
   homeomorphism once injective, since it is a local homeomorphism.
4. *Injectivity* (§ 2): `Φ' ∘ Φ = id` on `O₀`. Let `x ∈ N \ W` and `y ∈ W` with `Φ x = f y`.
   Then `x = Φ'(Φ x) = Φ'(f y) = g(f y) = y ∈ W`, a contradiction, because `f y ∈ Φ'.source ∩ f(W)`.
   On `N`, `Φ` is injective because it is an open partial homeomorphism.
5. `f' ∘ e₁.i = e₂.i` holds on `W ⊇ range e₁.i`.

The corollary is Thm 3.6 in contrapositive form: if `Maximal (IsCommonSub e₁ e₂) W`, no
corresponding point carries (G), (G′) and (S) at its corner. That is
**T-bbs-s6-common-sub-enlarge**, new file `GX/Lorentz/CommonSubEnlarge.lean`, ready.
- Instance: `GX.adsStaticCommonSubStep_not_t2Space`'s pair (CommonSubCorrespond § 4): a
  corresponding pair `p = q` of the static domain through the image of the static base, with
  `f = val`, the germs the identity, and the slice that of ConeSliceRegular at the regular point
  `mk 1 0`. If the static domain's global hyperbolicity in lean-causal's sense is not at hand, the
  closer says so.
- What T-bbs-s6-no-corresponding keeps:
  - the interface as a structure on the class, with field groups (K), A3 and B4 at every point;
    the regular fields are discharged by `germExt_regular_future`/`_past` and
    `coneSliceFuture_of_notMem_sing`/`coneSlicePast_of_notMem_sing`; mixed pairs are excluded by
    type agreement (§ 4);
  - Thm 3.13 (the maximal `W` of `exists_maximal_commonSub` has empty `correspondingSet`), from
    `exists_spacelike_of_pushUp` and the enlargement;
  - T2 of the gluing (`IsCommonSub.t2Space_gluing_iff_of_causal`);
  - `bbsprop:extension2` over the interface (`exists_isIso_of_isMax_of_pairGlue_causal`).

### 2. The identity principle at a line point

**[l]** `lean-gx/GX/Lorentz/GermExtRegular.lean` module doc: « `IsIso.eqOn_of_isPreconnected`
(**the identity principle** for isomorphisms on a preconnected set of the regular part) ».

**[l]** `lean-gx/GX/BBS/RegConnected.lean` l.225–227: « theorem
IsParticleStructure.exists_isConnected_reg_nhds (hA : A.IsParticleStructure)
    (hx : x ∈ A.sing) {U : Set M} (hU : U ∈ 𝓝 x) :
    ∃ V ⊆ U, IsOpen V ∧ x ∈ V ∧ IsConnected (V \ A.sing) := by ».

**[r]** `Φ' ∘ Φ` and `id` are isomorphisms of `A₁` near `p` (`IsIso.trans`) that agree on
`W ∩ Φ.source ∩ Φ⁻¹(Φ'.source)`. That set is open, and it meets every neighbourhood of `p`
because `p ∈ closure W`. Take `O₀ ∋ p` open, inside `Φ.source ∩ Φ⁻¹(Φ'.source)`, with `O₀ \ sing`
connected:
- at a singular point, from `exists_isConnected_reg_nhds`;
- at a regular point, a connected chart ball (`kModel (−1) 2` is locally connected).

Two cases remain.
- *`O₀ \ sing` meets `W`.* `W ∩ O₀ \ sing` is open, and it is non-empty: `W ∩ O₀` is a non-empty
  open set, and `sing` has empty interior in a particle structure, since every neighbourhood of
  a singular point has a non-empty regular part. The identity principle on `O₀ \ sing` then gives
  `Φ' ∘ Φ = id` there. At the singular points of `O₀` the equality follows by continuity, because
  `O₀ \ sing` is dense in `O₀`.
- *It does not.* That is impossible: `W ∩ O₀` is open and non-empty, and it does not lie inside
  `sing`.

At no point does the argument use whether `p` is regular. N36 § 4's « which RegConnected excludes »
is this paragraph.

### 3. Does the translation atlas carry a germ to a line point?

**[l]** `lean-gx/GX/BBS/LineAtlas.lean` l.196 and l.235–236: « theorem continuousOn_τ : ContinuousOn
R.τ (A.sing ∩ R.V) »; « theorem exists_τ_add (R' : TimelikeLineChart A) :
    ∀ x ∈ A.sing ∩ R.V ∩ R'.V, ∃ k : ℝ, ∀ᶠ y in 𝓝 x, y ∈ A.sing → R'.τ y = R.τ y + k ».

**[l]** `lean-gx/GX/BBS/SingularAdS.lean` l.154–158: « def IsIso (A : SingularChartStructure G X M)
(B : SingularChartStructure G X N)
    (φ : OpenPartialHomeomorph M N) : Prop :=
  (∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing) ∧
    ∀ x ∈ φ.source, x ∉ A.sing → ∀ e ∈ A.atlas, x ∈ e.source → ∀ e' ∈ B.atlas, φ x ∈ e'.source →
      ∃ g : G, ∀ᶠ y in 𝓝 x, e' (φ y) = g • e y ».

**[l]** `lean-gx/GX/BBS/SingularLines.lean` l.1155–1159: « theorem
GammaLinkCircle.DevData.centrePH_spec (κ s : ℝ) : » … « singLine L s ∈ (Δ.centrePH κ s).source ∧
      Δ.centrePH κ s (singLine L s) ∈ (Susp.O : Set (Susp (BiSusp L))) ∧
      (Δ.liftedSusp.kSuspStructure κ).IsIso (Δ.liftedSusp.kSuspStructure κ) (Δ.centrePH κ s) ».

**[l]** `lean-gx/GX/BBS/VertexGermRigidityAll.lean` l.429–437 (`vertex_germ_rigidity_all`): a vertex
germ isomorphism yields « ∃ δ > 0, ∃ (B : Causal.Flat.lorentz 2) (m : ℤ) (Ψ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ),
      ContinuousOn Ψ (vRegion δ) ∧ » with « ψ (Δ.kPt x) = Δ'.kPt (Ψ x) ∧
        Δ'.kDev κ (Ψ x) = kLin (B : 𝕄 ≃ₗ[ℝ] 𝕄) (Δ.kDev κ x) », and `vRegion δ` is (VertexGermRigidity
l.254–255) « {x | 0 < x.2.1 ∧ x.2.1 < Real.pi ∧ 0 < x.2.2 ∧ x.2.2 < δ} »: every page, every angle,
radius below `δ`.

**[l]** `lean-gx/GX/BBS/LinkDeterminesDescent.lean` l.177–179: « **The descent**: a reading with `m = ±1`
descends to a homeomorphism `f : L ≃ₜ L′`, `f (E s) = E′ (ψ s)`, which is an isomorphism through `G`
(`IsIsoVia`). -/
theorem exists_isIsoVia_of_reading ». `lean-gx/GX/BBS/LinkDetermines.lean` l.266–268:
« theorem isIso_mapHomeo_move (Δ : C.DevData) {B : Causal.Flat.lorentz 2}
    {hB : B • C.pt = C'.pt} {φ : L ≃ₜ L'} (h : C.IsIsoVia C' B hB φ) : ».
`lean-gx/GX/BBS/SingularLinesType.lean` l.192–194: « **The suspension of a global lifted
HS-isomorphism is an isomorphism of κ-suspensions**, vertex included: `susp(f) : [σ, r] ↦ [f σ, r]`
(`GX.suspCongr`). -/
theorem IsLiftedIso.kSusp_isIso_congr ».

**[r]** The setting of A3 at line points: `p ∈ ∂U` and `q` corresponding, both line points (§ 4),
`ψ` an isomorphism on `U`. The vertex readings `φ_p`, `φ_q` of `IsParticleStructure` send `p`
and `q` to the vertices of `e(𝔢(L₁))` and `e(𝔢(L₂))`. A3 asks for an open partial homeomorphism
`Φ ∋ p` that is an isomorphism and agrees with `ψ` on `Φ.source ∩ U`.

- *What the atlas gives.* `τ` and `exists_τ_add` concern `A.sing ∩ V` only. They know the line
  and its proper time, and nothing off the line. An isomorphism is a datum on an open set: by the
  definition above, at regular points it is one element of `G` in charts. No statement about the
  singular set alone produces such a datum on the regular part of a neighbourhood of `p`, which
  `U` does not contain. So the answer to the target's question is **no**.
- *What the atlas does give* is the one number the route needs. Read `ψ` in `φ_p`, `φ_q` on the
  segment of the line below `p` that lies in `U`, which is non-empty (§ 4). There it shifts the
  line coordinate by a constant `k` (`exists_lineCoord_add`, the model form of `exists_τ_add`).
  On that segment the coordinates tend to `0` at `p` and, by `germ_tendsto_of_corresponds`, to
  `0` at `q`. So `k = 0`.
- *The germ, without the static chart.* Let `a = φ_p⁻¹(singLine s_a)` be a line point of `U`
  below `p`, close to `p`, and `Ψ₀ := φ_q ∘ ψ ∘ φ_p⁻¹` near `φ_p(a)`. Centring both sides
  (`centrePH`) makes `Ψ₀` a vertex germ, so `vertex_germ_rigidity_all` applies. If that vertex
  germ coincides near the vertex with `suspCongr f` for a global lifted HS-isomorphism `f`, then
  `F := centrePH₂⁻¹ ∘ suspCongr f ∘ centrePH₁` is an isomorphism, and its source is the source of
  the centrings. That source contains the vertex once `|θ(s_a)|` is small
  (`singLine_mem_centrePH_source_iff`, LineProperTime l.445). `F` agrees with `Ψ₀` near `φ_p(a)`,
  and so along the segment by § 2's identity principle. It shifts the line by the same `k = 0`, so
  `F(vertex₁) = vertex₂`. Then `Φ := φ_q⁻¹ ∘ F ∘ φ_p` near `p` is the germ, and `Φ = ψ` on
  `Φ.source ∩ U` by § 2 on the component that `germ_exists_open_subset_connectedComponentIn`
  provides.
- *The one missing model lemma.* A vertex germ isomorphism `ψ` coincides near the vertex with
  `suspCongr f` for some `f : BiSusp L ≃ₜ BiSusp L′` that is a lifted HS-isomorphism (or that
  composed with the flip, in the antipodal case). Its pieces are strict:
  - `vertex_germ_rigidity_all` gives `Ψ` on all pages and angles at small radius, with the radial
    clause and `m = ±1`;
  - read at one radius, that is a reading in the sense of `exists_isIsoVia_of_reading`, which
    gives `φ : L ≃ₜ L′` with `IsIsoVia` through `B`;
  - `isIso_mapHomeo_move` is the HS-isomorphism, and `kSusp_isIso_congr` its suspension;
  - equality with `ψ` near the vertex follows from equal developments at regular points
    (`eq_of_eventually_eq_smul_chart`) and continuity at the line.

  Two points the closer must check. First, `move` lands on `(Δ.move h).suspStructure`, not on
  `Δ'`'s. SuspIndependence (l.4: « the suspension `𝔢(L)` of a `(Γ_p, ℓ(p))`-circle does not depend on
  the developing data, up to an HS-isomorphism fixing the two apices ») bridges the two. Second, the
  radius is preserved, which `kLin` should give, since it acts on the `𝕄` part only.

**What would settle § 3.**
- *Settled by:* a compiled `VertexGermSuspension.lean`, then `LineGermModel.lean`.
- *Refuted if:* two vertex germ isomorphisms with the same development differ near the vertex.
  `vertex_germ_rigidity_all`'s `Ψ` excludes this on the regular part, and the line is closed
  with empty interior.

### 4. Type agreement, model-free

**[l]** lean-causal `Causal/CorrespondingPoints.lean` l.129–131: « theorem
Kminus_inter_Jplus_subset_of_causallyConvexIn [FirstCountableTopology M] {U : Opens M}
    (hU : C.CausallyConvexIn (U : Set M) ⊤) {S : Set M} (hSU : S ⊆ U)
    (hp : p ∈ closure (U : Set M)) : C.Kminus ⊤ {p} ∩ C.Jplus ⊤ S ⊆ U := by »; l.308 « theorem symm
(h : IsCorrPair C D U V ψ g) : IsCorrPair D C V U g ψ where ».

**[l]** lean-causal `Causal/CBG/FromModel.lean` l.1718–1725, `germ_tendsto_of_corresponds`:
« Tendsto ψ (𝓝[(U : Set M) ∩ C.Iminus ⊤ {p}] p) (𝓝 q) ».

**[l]** `lean-gx/GX/BBS/LineChronal.lean` l.229–236, `chronalCurveOn_top_singLine`: « (A.adsTimelikeCausality
hA).ChronalCurveOn ⊤ (fun u => φ.symm (singLine L (s u))) a b ».

**[r]** Model-free core. Let `Ψ` be an isomorphism on `U`, with `ψ = Ψ` there, so that `Ψ` maps
`sing` to `sing` on `U` by the first clause of `IsIso`. Assume `IsCorrPair` and
`Corresponds U ψ p q`, with the hypotheses of `germ_tendsto_of_corresponds` for the inverse pair
`(V, g)` at `(q, p)`.
- If `q ∈ closure (B.sing ∩ D.Iminus ⊤ {q})`, then the singular points of `V` near `q`, below
  `q`, are images of singular points of `U` (`Ψ.symm`). Those preimages tend to `p`, and
  `A.sing` is closed (`isClosed_sing`, SingularAdS l.148), so `p ∈ A.sing`.
- The same holds with the roles exchanged.

At κ = −1, for particle structures, the accumulation hypothesis at a singular `q` is the chronal
line below `q`. The vertex reading at `q` gives a time-like segment ending at `q` (LineChronal).
Its points lie in `I⁻(q)` for a Causality with the structure's precausality, and they are
singular. They lie in `V` near `q` by `Kminus_inter_Jplus_subset_of_causallyConvexIn`, with
`K⁻ = I⁻` from push-up and `Z⁻`.

Hence: at a corresponding pair, `p` is singular iff `q` is. That is
**T-bbs-s6-corr-type-agree**, new file `GX/Lorentz/CorrTypeAgree.lean`, ready. It also provides
the segment of the line below `p` inside `U` that § 3 uses. Instance: the model-free core at
lean-causal's `timelikeLine` (the instance CommonSubCorrespond § 4 already uses), or the reason
disclosed.

### 5. The cylinder chart of a line point, without `H_α`

**[l]** `lean-gx/GX/BBS/PushOffLocal.lean` l.704–707: « **The covering coordinates of an endpoint**: a
regular point `y` of `e(ℍ^b(𝔢(L)))` near the vertex is the point over some `x = (T, ρ, φ)`,
`ρ > 0`, with `|T|` and `ρ` controlled by the radius of `y`, and `ρ < T` (future, `b = true`) or
`ρ < −T` (past). -/
theorem exists_pt_eq » with the hypothesis « (hy : y ∈ suspCone (Δ.hypPart b)) ».

**[r]** In the graph chart `pushGr M = (√(1 + Q M), M)`, every point near `p₀` has a graph point
`M`. The points of `e(ℍ^±)` are those with `M` time-like. The de Sitter annulus is `M`
space-like, `ρ > |T|`, and the line is `ρ = 0`. Nothing in the graph chart singles out
time-like `M`. The restriction of `exists_pt_eq` comes from its hypothesis
`y ∈ suspCone (hypPart b)`, not from the chart. The page and angle section `PushAngle.ψ` is
defined for every page, since `surj : ∀ s, ∃ φ, ψ φ = s`.

So the first question of T-bbs-s6-line-time is a lemma about the model alone:
- every point near the vertex is `A.pt x`, de Sitter annulus included, and the line points are
  the limit `ρ → 0`;
- `A.pt x = A.pt x'` exactly when `T`, `ρ` agree and `φ` differ by the deck action of the
  holonomy;
- this descends to a homeomorphism from a neighbourhood of `{ρ = 0}` in the quotient onto a
  neighbourhood of the vertex.

That is **T-bbs-s6-line-cylinder-chart**, new file `GX/BBS/LineCylinderChart.lean`, ready. It
needs neither `H_α` nor lean-causal's static spacetime. T-bbs-s6-line-time keeps three things:
- the change `sinh ρ_s = ρ`, `sin t · cosh ρ_s = T` to static coordinates;
- the identification of the quotient with `ℝ × H_α`;
- the causal comparison of record against `staticLe`, which is N36 § 5's « refuted if ».

### What would settle this entry

- § 1–2: a compiled `CommonSubEnlarge.lean`.
  - *Refuted if:* the identity principle fails on `O₀ \ sing`. RegConnected excludes this for
    particle structures.
  - *Refuted if:* (S) cannot be met at a regular point without its regularity clause.
    `coneSliceFuture_of_notMem_sing` gives the stronger form, so this cannot happen.
- § 3: `VertexGermSuspension.lean`, then `LineGermModel.lean`.
  - *Refuted if:* a vertex germ isomorphism coincides near the vertex with no suspension. That
    would contradict `vertex_germ_rigidity_all`'s radial clause.
- § 4: a compiled `CorrTypeAgree.lean`.
- § 5: a compiled `LineCylinderChart.lean`.
  - *Refuted if:* some regular point of the de Sitter annulus, arbitrarily near the vertex, is
    over no `x`. That would contradict the graph chart covering a neighbourhood of `p₀` (the
    inverse `kStraightInv_pushGr`, PushOffLocal l.457).

## N38 (2026-12-04) — after `NoCorresponding`, `VertexGermSuspension` and `LineCylinderChart`: (K) on the static domain needs no `ProperSpace`, only causal convexity and compact superlevel sets; the compactness clause of (K) for every Cauchy surface is model-free from strict lean-causal; the global extension of a vertex germ keeps the whole line with factor `|c|` at the poles, not `1`; the static chart of a line point splits into a homeomorphism and a causal comparison

*The planner's entry (plan of 2026-12-04, BBS, thirty-first), for T-bbs-s6-line-germ-model and
T-bbs-s6-line-time (re-scoped), T-bbs-s6-cbg-causal-inputs (widened), T-bbs-s6-germ-ext-line and
T-bbs-s6-cone-slice-line (refined), and the new targets T-bbs-cauchy-slabs,
T-bbs-ads-static-domain-causal, T-bbs-ads-static-domain-member and T-bbs-s6-line-static-homeo.
**[l]** quotes a strict declaration of lean-gx at the hub's `HEAD` 3339a3a0, or of lean-causal at
lean-gx's pin (read in `lean-gx/.lake/packages/Causal/lean-causal/`), with file and line. **[a]**
quotes a campaign file of lean-gx. **[r]** is the planner's reasoning, checked against the
declarations it names, not compiled. No earlier entry is edited.*

### Outcome

- **§ 1. (K) for the static domain of `ũAdS₃`.** The obstruction the audit names is
  `ProperSpace X` in lean-causal's `staticCausality.globallyHyperbolic`. The static domain does
  not need it. It is causally convex in `ℝ × X`, and its diamonds lie in
  `[t(p), t(q)] × ({f ≥ c} ∪ {g ≥ c})` for some `c > 0`. Those superlevel sets are compact for
  `AdSHemi 2` and for `H_α`. Tarentin and push-up are local, and hold on every open subset of a
  static spacetime. One target, over every static domain of a geodesic space with compact
  superlevel sets: **T-bbs-ads-static-domain-causal**, ready. The instances are `ũAdS₃`'s
  `adsStaticDomain` (through `adsStaticHomeo`) and `H_α`'s **[r]**.
- **§ 2. « Every Cauchy surface » is model-free.** The compactness of `J⁺(T) ∩ J⁻(x)` for
  *every* Cauchy surface `T` assembles from four strict lean-causal lemmas, under named
  hypotheses: global hyperbolicity, Tarentin, causal arc-connectedness, a continuous time
  function, `J^∓` of open sets open, no past endpoint, and non-empty chronal cones. No
  Cauchy surface of record is needed. One target, **T-bbs-cauchy-slabs**, ready. Task 3's
  choice is to **widen** T-bbs-s6-cbg-causal-inputs to every Cauchy surface. Moving (K) onto
  extensions is not taken: it would put `S` into `NoCorrCausal` for no gain in proof, and it
  would narrow the interface (generalisation ground) **[r]**.
- **§ 3. A non-empty member.** With §§ 1–2, the static domain of `ũAdS₃` satisfies the whole of
  (K). It is then a non-empty member of `noSingTargets`, and the interface is witnessed
  non-vacuously. That is **T-bbs-ads-static-domain-member**, planned on both targets.
- **§ 4. The line germ in the model.** `exists_global_iso_of_vertex_germ`'s `Φ` replaces
  `suspCongr f`. The audit's « `ρ = 1` at the poles » is not right in general. The factor at
  the north pole is `|c|`, with `c` the constant of `vertex_germ_singLine` and
  `c² Q(p′) = Q(p)`. It equals `1` exactly when `Q(p′) = Q(p)`. The route does not need `1`: it
  needs `Φ (singLine L₁ s) = singLine L₂ (c s)` and `θ_{p₂}(c s) = θ_{p₁}(s)` for **every** `s`,
  which conicality gives from the germ statement near the vertex. `F(vertex) = vertex` then
  follows from uniqueness of limits in a T2 space: no line shift has to be computed.
  T-bbs-s6-line-germ-model is ready **[r]**.
- **§ 5. The static chart of a line point, split.** First, a homeomorphism from a neighbourhood
  of the vertex onto a neighbourhood of `(0, apex)` in `ℝ × H_α`, line to `ℝ × {apex}`. Its
  inputs are `lineCylHomeo`, the change to static coordinates and the period of the angle
  section. That is **T-bbs-s6-line-static-homeo**, ready. Second, the causal comparison: the
  same map is a `Causal.ChartIso` onto `staticCausality H_α`. That stays T-bbs-s6-line-time,
  planned on the first. Once the comparison exists, the cone slice at a line point is two
  strict lemmas of ConeSliceRegular, and push-up is one of lean-causal **[r]**.
- Four ready targets in lean-gx, pairwise independent, each in its own new file:
  - T-bbs-s6-line-germ-model;
  - T-bbs-s6-line-static-homeo;
  - T-bbs-ads-static-domain-causal;
  - T-bbs-cauchy-slabs.

  No reading of the paper is proposed. One alignment of plans (§ 2) may be recorded as a
  delegated ruling. OQ-175 is untouched.

### 1. (K) for the static domain of `ũAdS₃`, without `ProperSpace`

**[a]** `lean-gx/campaign/T-bbs-s6-no-corresponding/AUDIT-1.json`, findings[0].what: « A non-empty
candidate is one lemma away: the probe shows that the static domain of uAdS3 is in
causalExtensionTargets with sing = empty, and only (K) is missing. (K) is not in the library:
Static.globallyHyperbolic needs ProperSpace, AdSHemi is not proper, and there is no Geroch
(iii)=>(i). »

**[l]** `lean-causal/Causal/Static.lean` l.873: « theorem globallyHyperbolic [ProperSpace X] :
(staticCausality X).GloballyHyperbolic := by »; l.788 « theorem pushUp : (staticCausality
X).PushUp := by »; l.848 « theorem tarentin : (staticCausality X).Tarentin := by ».

**[l]** `lean-causal/Causal/CBG/Pgcd.lean` l.136–138: « theorem
Causality.globallyHyperbolic_toSubtype {M : Type*} [TopologicalSpace M] {C : Causality M}
    {W : Opens M} (h : C.GloballyHyperbolicOn W) :
    ((C.restrict W).toSubtype).GloballyHyperbolic := by ». `lean-causal/Causal/CauchyExtension.lean`
l.73–74: « def GloballyHyperbolicOn (W : Opens M) : Prop :=
  (∀ ⦃x y : M⦄, C.le W x y → C.le W y x → x = y) ∧ ∀ p q : M, IsCompact (C.diamond W p q) ».

**[l]** `lean-gx/GX/Lorentz/StaticDomainCauchy.lean` l.518–519: « def adsStaticDomain :
TopologicalSpace.Opens (AdSCover 2) :=
  ⟨{z | |z.angle| + adsSphDist (adsCentre 0) z < π / 2}, ». `lean-gx/GX/Lorentz/SphericalCone.lean`
l.380–381: « theorem isCompact_closedBall_apex [Fact (0 < α)] {R : ℝ} (hR : R < π / 2) :
    IsCompact (closedBall (apex : SphHemiCone α) R) := by ».

**[r]** Let `X` be a geodesic metric space and `f, g` 1-Lipschitz with `0 < f ↔ 0 < g`. Put
`W = {−g(x) < t < f(x)}`, the domain of `GX.staticDomain g f`. Let `p, q ∈ W`.

- *Causal convexity.* Let `z ∈ J_⊤(p, q)` with `t(z) ≥ 0`. Then
  `f(x_z) − t_z ≥ f(x_q) − d(x_z, x_q) − t_z ≥ f(x_q) − (t_q − t_z) − t_z = f(x_q) − t_q > 0`.
  So `f(x_z) > 0`, hence `g(x_z) > 0 ≥ −t_z`, and `z ∈ W`. If `t_z < 0`, the same estimate from
  `p` gives `g(x_z) + t_z ≥ g(x_p) + t_p > 0`. A causal curve of `ℝ × X` from `p` to `q` stays in
  `J_⊤(p, q) ⊆ W`. So `J_W(p, q) = J_⊤(p, q)`, which is closed (`isClosed_Jplus_top`,
  `isClosed_Jminus_top`).
- *Boundedness.* With `c = min(f(x_q) − t_q, g(x_p) + t_p) > 0`, the same estimate puts
  `J_W(p, q)` inside `[t_p, t_q] × ({f ≥ c} ∪ {g ≥ c})`. That set is compact when the superlevel
  sets of `f` and `g` above every `c > 0` are compact. Hence `GloballyHyperbolicOn W`, and the
  subtype is globally hyperbolic by `globallyHyperbolic_toSubtype`.
- *Compact, not complete.* The static Cauchy lemma asks only for complete superlevel sets.
  Compactness is the extra hypothesis here, and it is what replaces `ProperSpace`. For
  `AdSHemi 2` the superlevel sets of `π/2 − d(·, pole)` are closed round balls of radius
  `< π/2`. StaticDomainCauchy's proof of `isComplete_superlevel_pole` (l.480) already goes
  through their compactness. For `H_α` they are `isCompact_closedBall_apex`.
- *Tarentin, push-up.* Both are local in `ℝ × X`. Push-up is lean-causal's `pushUpOn W` (every
  `U ≤ W`), read on the subtype. For Tarentin, the small vertical diamond about `x ∈ W` whose ball
  lies in `W` is a diamond of `W`.
- *Transport to `ũAdS₃`.* `isCausalIso_adsStaticHomeo` and lean-causal's
  `IsCausalIso.globallyHyperbolicOn_iff` carry the static facts to
  `(adsCoverCausality.restrict adsStaticDomain).toSubtype`. StaticDomainCauchy's
  `adsCoverCausality_isCauchySurfaceOn_adsStaticDomain` already identifies `adsStaticDomain`
  with `staticDomain _ _` under `adsStaticHomeo`.

**What would settle § 1.** A compiled `GX/Lorentz/StaticDomainCausal.lean`.
- *Refuted if* a diamond of `W` is not closed in `W`. Causal convexity excludes this.

### 2. The compactness clause for every Cauchy surface, model-free

**[l]** `lean-gx/GX/Lorentz/NoCorresponding.lean` l.217–222: « def NoCorrCausal : Prop := » …
« D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧ ∀ T : Set N, D.IsCauchySurface T →
      (∀ x, IsCompact (D.Jplus ⊤ T ∩ D.Jminus ⊤ {x})) ∧
        ∀ x, IsCompact (D.Jminus ⊤ T ∩ D.Jplus ⊤ {x}) ».

**[a]** `lean-gx/campaign/T-bbs-s6-no-corresponding/AUDIT-1.json`, findings[1].fix: « Either widen
T-bbs-s6-cbg-causal-inputs to every Cauchy surface (from GH + Tarentin + T Cauchy), or restate (K)
with the compactness at T = e.i '' S on extensions (ExtensionFor P A C S) rather than on the
class. Record the choice in the roadmap block. »

**[l]** The four strict pieces at lean-gx's pin:
- `Causal/CurvesExtendSecondCountable.lean` l.1407–1409: « theorem
  IsCauchySurface.isAcausal_of_t1_secondCountable [T1Space M] [SecondCountableTopology M]
      {C : Causality M} {S : Set M} (hS : C.IsCauchySurface S) (hC : C.CausallyArcConnected) :
      C.IsAcausal S := »;
- `Causal/CauchySeparation.lean` l.283–286: « theorem
  IsCauchySurface.sigma_separe_of_nonemptyChronalCones [T2Space M]
      [SecondCountableTopology M] (hS : C.IsCauchySurface S) (hc : C.IsCausal)
      (hac : C.CausallyArcConnected) (hJ : C.NoPastEndpoint) (hI : C.NonemptyChronalCones) :
      IsClosed (C.Jplus ⊤ S) ∧ IsClosed (C.Jminus ⊤ S) ∧ »;
- `Causal/Flat/CBGCompact.lean` l.384–390: « theorem
  GloballyHyperbolic.isCompact_Jminus_inter_of_isCauchySurface [T2Space M]
      [LocallyCompactSpace M] (hT : C.Tarentin) (hG : C.GloballyHyperbolic)
      (hC : C.CausallyArcConnected) {τ : M → ℝ} (hτc : Continuous τ)
      (hτ : ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y)
      (hJo : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W)) {S : Set M}
      (hS : C.IsCauchySurface S) (hac : C.IsAcausal S) (hSp : IsClosed (C.Jplus ⊤ S))
      (hSm : IsClosed (C.Jminus ⊤ S)) (p : M) : IsCompact (C.Jminus ⊤ {p} ∩ S) := »;
- `Causal/Flat/CBG.lean` l.426–429: « theorem isCompact_Jplus_inter_Jminus_of_isCompact {M :
  Type*} [TopologicalSpace M]
      [T2Space M] {C : Causality M} (hT : C.Tarentin) (hG : C.GloballyHyperbolic) {S : Set M}
      (hSc : IsClosed (C.Jplus ⊤ S)) {p : M} (hK : IsCompact (C.Jminus ⊤ {p} ∩ S)) :
      IsCompact (C.Jplus ⊤ S ∩ C.Jminus ⊤ {p}) := ».

**[r]** Chained, these give `NoCorrCausal`'s compactness clause, both orientations (the past one
by `C.dual`), for **every** Cauchy surface of a spacetime with the following properties:
- T2, second countable, locally compact;
- globally hyperbolic, Tarentin, causally arc-connected;
- a continuous time function;
- `J^∓` of open sets open;
- `NoPastEndpoint` and `NonemptyChronalCones`.

The Cauchy surface enters only through `hS`. `SingularRowsDiamond.lean` assembles the same chain
for `SingularFlatAxioms` (l.140–160). The model-free form is not in the library. It is
**T-bbs-cauchy-slabs**, new file `GX/Lorentz/CauchySlabs.lean`. Its instance is Minkowski space
(`staticCausality` over `EuclideanSpace ℝ (Fin 2)`, proper, so `globallyHyperbolic` applies),
with `τ = t`.

The choice asked by the audit:
- **Widen** T-bbs-s6-cbg-causal-inputs to every Cauchy surface. Its burden becomes this
  lemma's hypotheses for DEC-279's class. The Cauchy surface of record is no longer special.
- Moving (K) onto extensions would make `NoCorrCausal` depend on `(A, C, S)`. It would also make
  the interface weaker than what the chain proves (generalisation ground). It is not taken.

`NoCorresponding`'s REPORT took the « every Cauchy surface » reading (question 1). This entry
aligns the plan with it, so no ruling is needed. If the loop wants the reading on record, a
delegated row would say: « `NoCorrCausal`'s compactness clause holds for every Cauchy surface
of a member (generalisation); the form at the Cauchy surface of an extension is its
corollary ».

**What would settle § 2.** A compiled `CauchySlabs.lean`.
- *Refuted if* a Cauchy surface of a globally hyperbolic, Tarentin, causally arc-connected
  spacetime with a time function fails to be acausal or to have closed `J^±`. The two strict
  lemmas above exclude this under their hypotheses.

### 3. A non-empty member of the interface

**[l]** `lean-gx/GX/Lorentz/NoCorresponding.lean` l.545 (`noSingTargets`) and l.571
(`noSingTargets_pEmpty`, « the only member proved is the empty space »).

**[r]** With §§ 1–2, `(adsCoverStructure.restrictOpens adsStaticDomain,
(adsCoverCausality.restrict adsStaticDomain).toSubtype)` meets every clause of `noSingTargets`.
It is in `causalExtensionTargets` with `sing = ∅`, which is the audit's probe, and it has
(K). The inputs § 2 asks for beyond § 1 are:
- the time function `z ↦ z.angle`;
- `J^∓` of open sets open, from the static `isOpen_setOf_staticLt` and push-up;
- causal arc-connectedness of the subtype;
- no past endpoint and non-empty chronal cones, which are static and local.

`noSingTargets_correspondingSet_eq_empty` then applies to extensions in that class with
non-empty carriers. That is **T-bbs-ads-static-domain-member**, new file
`GX/Lorentz/StaticDomainMember.lean`, planned on §§ 1–2. It is also the sing-free case of
T-bbs-s6-cbg-causal-inputs.

### 4. The line germ in the model, with the global rescaled suspension

**[l]** `lean-gx/GX/BBS/VertexGermSuspension.lean` l.890–903 (`exists_global_iso_of_vertex_germ`):
« ∃ (f : BiSusp L ≃ₜ BiSusp L') (Φ : Susp (BiSusp L) ≃ₜ Susp (BiSusp L')), » … « (∀ z, Susp.dir (Φ
z) = f (Susp.dir z) ∨ z ∈ (Susp.O : Set (Susp (BiSusp L)))) ∧
      ∀ᶠ z in 𝓝 x₀, ψ z = Φ z ». Its proof takes `Φ` to be
`(Susp.scaleHomeo hρ ha hlo hhi).trans (suspCongr f)` from `vertex_germ_eq_scaledSusp` (l.825).

**[l]** `lean-gx/GX/BBS/LineProperTime.lean` l.556–566 (`vertex_germ_singLine`): « ∃ c : ℝ, c ≠ 0 ∧ c
^ 2 * Causal.Flat.minkQ (C'.pt : 𝕄) = Causal.Flat.minkQ (C.pt : 𝕄) ∧
      ∃ N ∈ 𝓝 x₀, N ⊆ ψ.source ∧ ∀ s, singLine L s ∈ N →
        ψ (singLine L s) = singLine L' (c * s) ∧
        lineTheta (C'.pt : 𝕄) (c * s) = lineTheta (C.pt : 𝕄) s ».

**[a]** `lean-gx/campaign/T-bbs-vertex-germ-suspension/AUDIT-1.json`, advice_line_germ_model: « One
point the consumer will need is not exported: the radial factor equals 1 on the singular rays
(ρ(pole) = 1). So Φ sends singLine L₁ s to singLine L₂ (±s) with the same parameter. »

**[r]** `singLine L s = [north, s]` for `s > 0` (SingularAdS l.847). The rescaled suspension
sends it to `[f north, ρ(north) s]`. Near the vertex this equals `singLine L′ (c s)`. Hence:
- `f north` is `north` if `c > 0` and `south` if `c < 0`;
- `ρ(north) = |c|`, and likewise at the south pole.

So `ρ` equals `1` at the poles exactly when `Q(p′) = Q(p)`. The audit's claim, which rests on
« `B p = ±p′` as vectors », holds only then: `B` is Lorentz, so `Q(B p) = Q(p)`. What the route
needs holds in general. For **every** `s`, `Φ (singLine L₁ s) = singLine L₂ (c s)`, and
`θ_{p₂}(c s) = θ_{p₁}(s)`. The second identity holds for every `s` because both sides are
`ε · 2 arctan(·)` of the same argument once the sign is fixed near `0`. This is a short lemma of
the target, stated from `vertex_germ_eq_scaledSusp`, not from the exported `Φ`, whose radial form
is hidden.

Two simplifications of N37 § 3's route **[r]**:
- *`F(vertex) = vertex` without the line shift.* Put `F = centrePH₂⁻¹ ∘ Φ ∘ centrePH₁`. Suppose
  `F = Ψ₀` on the segment `{singLine L₁ s}` from `s_a` toward `0` (the identity principle on a
  neighbourhood with connected regular part, `IsIso.exists_isConnected_reg_subset`,
  RegConnected l.160). Then `Ψ₀ (singLine L₁ s) → vertex₂` by hypothesis, and
  `F (singLine L₁ s) → F vertex₁` by continuity. Uniqueness of limits in the T2 space
  `e(𝔢(L₂))` gives `F vertex₁ = vertex₂`. `exists_lineCoord_add` is not needed.
- *The vertex in `F`'s source.* `centrePH₁` must have the vertex in its source
  (`singLine_mem_centrePH_source_iff`, true for `|θ(s_a)|` small), and the image of the vertex
  under `Φ ∘ centrePH₁` must lie in `centrePH₂`'s target. By the line lemma, that image is the line
  point of proper time `−θ(s_a)`. The condition is again one of
  `singLine_mem_centrePH_source_iff`, at `c = s_b`, which holds for `|θ(s_a)|, |θ(s_b)|` small.

**What would settle § 4.** A compiled `GX/BBS/LineGermModel.lean`.
- *Refuted if* `ρ` at a pole differs from `|c|`. Conicality and `vertex_germ_singLine` together
  exclude this.

### 5. The static chart of a line point: homeomorphism, then causal comparison

**[l]** `lean-gx/GX/BBS/LineCylinderChart.lean`, module doc, SCOPE (a): « The quotient is not
identified here with `ℝ × H_α` or any named space: that, and the change `sinh ρ_s = ρ`,
`sin t cosh ρ_s = T` to static coordinates, stay in T-bbs-s6-line-time (N37 § 5). »
`lean-gx/GX/BBS/HSPositive.lean` l.133 (`GammaLinkCircle.coneAngle`) and l.178–179: « theorem
GammaLinkCircle.coneAngle_pos_of_timelike (hp : Causal.Flat.minkQ (C.pt : 𝕄) < 0) :
    0 < C.coneAngle := by ».

**[l]** `lean-gx/GX/Lorentz/ConeSliceRegular.lean` l.201 (`staticCausality_coneSlice`, every metric
geodesic weakly locally compact `X`) and l.356 « theorem coneSlice_of_chartIso {e :
OpenPartialHomeomorph M Y} (he : Causal.ChartIso C D e) ».

**[r]** The quadric check. The graph point is `(u, M)` with `u = √(1 + Q M)` and
`Q(M) = ρ² − T²`. Static coordinates about the line are
`u = cosh ρ_s cos t`, `T = cosh ρ_s sin t`, `ρ = sinh ρ_s`. Indeed
`−u² − T² + ρ² = −cosh²ρ_s + sinh²ρ_s = −1`. With `σ = arctan ρ`, the conformal static
coordinates of N36 § 5 are `(t, σ, φ)`, `t = arcsin(T / √(1 + ρ²))`, on `|t| < π/2`. They are
continuous in `(T, ρ, φ)`, constant on the fibres of `pt_eq_pt_iff` once the angle section has
period `α`, and on the line `t` is the proper time (`pt_sin_lineTheta`: `T = sin θ` at `ρ = 0`).

The split:
- **T-bbs-s6-line-static-homeo**, ready, new file `GX/Lorentz/LineStaticChart.lean` (DEC-33:
  `SphHemiCone` lives under `GX/Lorentz`). The homeomorphism from `Susp.ball ε` onto an open
  neighbourhood of `(0, apex)` in `ℝ × H_α` is `lineCylHomeo⁻¹` followed by `(t, σ, φ mod α)`.
  - Line points go to `ℝ × {apex}`, with `t = θ`.
  - Regular points go off the apex.
  - Its first question is the period. For the angle data `A`, `ψ φ′ − ψ φ ∈ ℤ` exactly when
    `φ′ − φ ∈ α ℤ`, with `α` the cone angle of record, `C.coneAngle` or its relation to the
    period stated. `nonempty_pushAngle` builds `ψ` as an order isomorphism with
    `ψ (φ + c′) = ψ φ + 1` (PushOffLocal l.360–364). Which normalisation `coneAngle` carries is
    to be checked there.
- **T-bbs-s6-line-time**, planned on it. The same map is a `Causal.ChartIso` from the Causality
  of record of `e(𝔢(L))` (near the vertex) onto `staticCausality (SphHemiCone α)`. The regular
  points go through `exists_isIso_adsCover`, `adsCoverCausality_iff_static` and a sector
  isometry of `H_α` with `AdSHemi 2`. The line points go through `TimelikeCausality`. That is the
  « refuted if » of N36 § 5.
- **T-bbs-s6-cone-slice-line** is then `coneSlice_of_chartIso` with `staticCausality_coneSlice`
  at `X = SphHemiCone α`, plus `WeaklyLocallyCompactSpace (SphHemiCone α)` from
  `isCompact_closedBall_apex` and local compactness off the apex. **T-bbs-s6-pushup** is
  `pushUpOn_of_chartIso` with `staticCausality.pushUp`.

**What would settle § 5.** A compiled `LineStaticChart.lean`, then the `ChartIso`.
- *Refuted if* the period of the angle section is not the cone angle. Then `H_α` would be the
  wrong space, and the chart would land in `H_{α′}`.

### What would settle this entry

- § 1: `StaticDomainCausal.lean` compiled, with instances at `adsStaticDomain` and `H_α`.
- § 2: `CauchySlabs.lean` compiled, with the Minkowski instance.
- § 3: `StaticDomainMember.lean`: a non-empty member of `noSingTargets`.
- § 4: `LineGermModel.lean`, with the line lemma `Φ (singLine L₁ s) = singLine L₂ (c s)` for
  every `s`.
  - *Refuted if* the factor at the poles is not `|c|`.
- § 5: `LineStaticChart.lean`, then T-bbs-s6-line-time's `ChartIso`.

## N39 (2026-12-04) — after `StaticDomainCausal`, `GermExtLine` and the regular half of `LineStaticCausal`: the line-point agreement of the static chart splits into a developed-value reading (two of its four steps are already in the library) and the two directions of the comparison; the cone slice at a line point cannot start before that agreement, but its transport to members can; Levin's time function at lean-gx's pin removes the time-function and local-compactness inputs of (K), so the member is ready and (K) for DEC-279's class reduces to GH, Tarentin and push-up

*The planner's entry (plan of 2026-12-05, BBS, thirty-second), for T-bbs-s6-line-time (re-scoped to
the assembly), the new targets T-bbs-s6-line-static-devrel, T-bbs-s6-line-static-forward and
T-bbs-s6-line-static-converse, T-bbs-ads-static-domain-member and T-bbs-s6-cone-slice-line (refined
and ready) and T-bbs-s6-cbg-causal-inputs (refreshed). **[l]** quotes a strict declaration of
lean-gx at the hub's `HEAD` 10af5c65, or of lean-causal at lean-gx's pin 51cbb004 (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line. **[a]** quotes a campaign file of
lean-gx. **[r]** is the planner's reasoning, checked against the declarations it names, not
compiled. No earlier entry is edited.*

### Outcome

- **§ 1. The line points of the static chart.** Of the four steps the closer of T-bbs-s6-line-time
  lists, step (i) and the curve half of step (iv) are existing lemmas applied with `φ` the
  identity: `IsIso.isCurve_model_all` and `isCurve_of_model`. Step (ii) is a reading of every
  developed value. It needs one lemma the library lacks: two charts of the lifted atlas differ by
  an element of `Γ_p`, not only of `SO₀(1,2)`. Steps (iii) and the graph half of (iv) are the two
  directions of the comparison. Split:
  - T-bbs-s6-line-static-devrel (ready): the developed relations at a line point in static
    coordinates, the curve packaging, and the common window;
  - T-bbs-s6-line-static-forward (planned on it): curves of record give static curves;
  - T-bbs-s6-line-static-converse (planned on it): static curves give curves of record;
  - T-bbs-s6-line-time: the assembly of `exists_isoNear_line` and the graduation of
    `LineStaticCausalLine` **[r]**.
- **§ 2. The cone slice at a line point.** It cannot use only the regular `ChartIso` and the KLe
  at the line. Its conclusion is a Cauchy surface of an open `N ∋ y`, and the relations `≤_N`
  run through the line. What can start now is its transport to every member of DEC-279's class,
  over one named hypothesis (the static chart at the vertex is a `ChartIso`), together with
  `WeaklyLocallyCompactSpace H_α`. T-bbs-s6-cone-slice-line is ready in that form, and line-time
  discharges the hypothesis **[r]**.
- **§ 3. The member.** lean-causal at lean-gx's pin has Levin's time function and local
  compactness from GH and Tarentin, both built. With `Z^±` (no singular point) and causal
  arc-connectedness (the precausality identity of `RestrictOpen`), every input of
  `isCompact_slabs_of_pushUp` holds on the static domain of `ũAdS₃`. T-bbs-ads-static-domain-member
  is ready. It carries the model-free reduction as its first file **[r]**.
- **§ 4. (K) with singular lines.** By § 3's reduction and `IsParticleStructure.mem_Zminus_inter_Zplus`,
  (K) for a member of DEC-279's class is GH, Tarentin and push-up. The time function is not an
  open input any more. GH stays the Geroch (iii)⇒(i) engine, still in lean-causal's scaffold. Tarentin
  and push-up are local through the two chart isomorphisms **[r]**.
- **§ 5. Two corrections to N38 § 5**, both from the closer's REPORT, the first worded as its
  audit asks:
  - the route through `exists_isIso_adsCover` does not give a static map, because its lift need
    not preserve the static coordinates;
  - `TimelikeCausality` does not compare anything with `staticLe` at the line points.
- Three ready targets in lean-gx, pairwise independent, each in new files:
  - T-bbs-s6-line-static-devrel;
  - T-bbs-ads-static-domain-member;
  - T-bbs-s6-cone-slice-line.

  No reading of the paper is proposed, and no delegated ruling is needed: § 2's hypothesis is a
  factorisation, discharged by a later target, not a reading. OQ-175 is untouched.

### 1. The line points of the static chart

**[a]** `lean-gx/campaign/T-bbs-s6-line-time/REPORT.json`, sorries[0].obstruction: « Needed: (i)
that clause carried into this model (germ_independence_all, not packaged for curves); (ii)
KLe(-1)(lineVal θ, dev z) ⟺ d(apex, x) ≤ t − θ in static coordinates: PROVED in the frame
(kle_lineVal_iff_static, both orders); what remains is the same for the other chart values g · dev
z, g ∈ Γ_p, i.e. that Γ_p fixes lineVal; (iii) for two regular parameters near a line parameter, a
split at the line parameters and the regular result; (iv) conversely, a 1-Lipschitz graph through
the apex as one curve of record of this model, its regular clause read through isIso_regChart. »

**[a]** `lean-gx/campaign/T-bbs-s6-line-time/AUDIT-1.json`, sorry_file.statement: « The four
listed steps (carry the clause into this model, Gamma_p-invariance of the comparison, split at line
parameters, converse construction of a curve of record) look like a correct and complete plan.
Unproved, so a plausibility judgement only; it does not graduate. »

**[l]** Step (i) exists. `GX/BBS/FutPastConverseAll.lean` l.422–426: « theorem
SingularChartStructure.IsIso.isCurve_model_all {A : SingularKStructure κ M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))}
    (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → M} (hγ : A.IsCurve R γ)
    (hS : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.source) : Δ.IsCurve κ R (φ ∘ γ) := by ».

**[l]** Its converse exists. `GX/BBS/FutPast.lean` l.1652–1655: « theorem
SingularChartStructure.isCurve_of_model {A : SingularKStructure κ M} {Δ : C.DevData}
    {φ : OpenPartialHomeomorph M (Susp (BiSusp L))} (hφ : A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ)
    {R : KAmb 2 → KAmb 2 → Prop} (hR : IsKInvariant κ R) {γ : ℝ → Susp (BiSusp L)}
    (hγ : Δ.IsCurve κ R γ) (hT : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ φ.target) : ».

**[l]** For step (ii). `GX/BBS/FutPastLine.lean` l.111–113: « /-- `Γ_p` fixes the development of
the singular line. -/
theorem kLin_lineVal (κ : ℝ) (A : GammaP C.pt) (z : Susp (BiSusp L)) :
    kLin ((A : Causal.Flat.lorentz 2) : 𝕄 ≃ₗ[ℝ] 𝕄) (C.lineVal κ z) = C.lineVal κ z := by ».
`GX/BBS/FutPast.lean` l.773–777: « /-- **Two charts at a regular point differ by `diag(1, A)`**,
`A ∈ SO₀(1,2)`. -/
theorem exists_kLin_of_mem_atlas {κ : ℝ} {e e' : OpenPartialHomeomorph (Susp (BiSusp L)) (kModel κ 2)}
    (he : e ∈ (Δ.liftedSusp.kSuspStructure κ).atlas) (he' : e' ∈ (Δ.liftedSusp.kSuspStructure κ).atlas)
    {y : Susp (BiSusp L)} (hy : y ∈ e.source) (hy' : y ∈ e'.source) :
    ∃ A : Causal.Flat.lorentz 2, (e' y : KAmb 2) = kLin (A : 𝕄 ≃ₗ[ℝ] 𝕄) (e y : KAmb 2) := by ».

**[r]** On step (i). The Causality of record `C'` of `e(𝔢(L))` is generated by
`(Δ.liftedSusp.kSuspStructure (−1)).IsCurve`. Its clause at a line parameter is read in *some*
local model. `isCurve_model_all` with `φ` the identity (`isIso_refl`, source `univ`) turns every
such curve into a model curve `Δ.IsCurve (−1) R`, whose `LineClause` is read in this model
through `IsDevVal`. `isCurve_of_model` with the identity goes back. Neither direction needs
`germ_independence_all` again: `isCurve_model_all` already applied it. So step (i) is a packaging
lemma, `A.IsCurve R γ ↔ Δ.IsCurve κ R γ` for `A` the model's own structure.

**[r]** On step (ii). A developed value of a regular point `z` is `e z` for some chart `e` of the
lifted atlas (`IsDevVal`, `GX/BBS/FutPast.lean` l.423). `kle_lineVal_iff_static` reads one value,
the frame value `diag(1, F) π(regChart z)`. The comparison carries over to every other value `q`
only if `q = kLin g (frame value)` with `g ∈ Γ_p`: then `KLe` is `G_{−1}`-invariant and
`kLin_lineVal` fixes the line value. `exists_kLin_of_mem_atlas` states the transition only in
`lorentz 2`. Its proof takes `g` from `Δ.liftedSusp.compatible`, the transition of the circle's
atlas. That transition lies in `Γ_p`, as in `IPm.lean` l.400's « ∃ A : GammaP C.pt ». The first
lemma of the target is therefore a `Γ_p` refinement of `exists_kLin_of_mem_atlas`. The frame
value must then be shown to be one developed value up to `Γ_p`, through `isIso_regChart`'s
construction from `eventually_kChart_lift`. Two line points are related by `KLe` (resp. `KLt`)
iff `θ₁ ≤ θ₂` (resp. `<`), for `|θ₂ − θ₁| < π`. This follows from `lineVal_eq_kLin` and
`klt_cos_sin_iff` (`GX/BBS/LineChronal.lean`).

**[r]** The window. Both directions need a neighbourhood `O` of the line point on which every
pair satisfies `|t − θ| < π/2`, the hypothesis of `kle_lineVal_iff_static`. One choice is the
preimage under the static chart of `(θ − η, θ + η) × B(apex, η)`, with `η ≤ π/8`, inside the
ball. Defining it once, in the developed-value file, lets the two directions state their halves of
`E0.IsoNear` on the same `O`. The assembly is then the conjunction.

**[r]** The forward direction (steps (iii)). Take a curve of record `γ` in `V ≤ O`, read as a
model curve.
- At a regular parameter, the regular `ChartIso` on `V ∖ 𝓛` bounds `d(x(s₁), x(s₂))` by
  `t(s₂) − t(s₁)`.
- At a pair with one parameter on the line, the developed-value reading gives the same bound.
- Two regular parameters with a line parameter between them are split there, and the triangle
  inequality joins the pieces.

So `t ∘ e ∘ γ` is non-decreasing and `x` is 1-Lipschitz in `t`. A pair with equal `t` is one point.
The static curve is the graph over `[t_a, t_b]`, defined through the intermediate value theorem.
For `≪`, a curve lying on the line is a 0-Lipschitz graph. Otherwise a small regular sub-arc is
`staticLt` by the regular `ChartIso`. `staticLt_of_staticLt_of_staticLe`
(`lean-causal/Causal/Static.lean` l.546) and its mirror l.637 join it to the rest.

**[r]** The converse direction (step (iv)). Take a `c`-Lipschitz graph in `e(V)`, `c ≤ 1`. Pulled
back, it is a model curve:
- its regular clause comes through `isIso_regChart` into `ũAdS₃`, whose static curves are curves
  of record (`adsCoverCausality_iff_static`);
- its line clause comes from the developed-value reading, strict when `c < 1`.

`isCurve_of_model` with the identity makes it a curve of record of `V`.

**What would settle § 1.** The three files compiled, and `exists_isoNear_line` proved from them
with no `sorry`.
- *Refuted if* a chart of the lifted atlas differs from the frame by an element of
  `SO₀(1,2) ∖ Γ_p` at some regular point near the line. Then some developed value would not be
  `KLe`-related to `lineVal`, and the `LineClause` would exclude curves through the line that the
  static chart counts as causal.

### 2. The cone slice at a line point

**[l]** `GX/Lorentz/CommonSubEnlarge.lean` l.114–117: « def ConeSliceFutureAt (C : Causal.Causality
M) (y : M) : Prop :=
  ∀ O : Opens M, y ∈ O → ∃ K : Set M, K ⊆ O ∧ (∀ z ∈ K, z ≠ y ∧ C.le O z y) ∧
    ∀ V : Set M, IsOpen V → K ⊆ V →
      ∃ (N : Opens M) (Γ : Set M), y ∈ N ∧ N ≤ O ∧ Γ ⊆ N ∧ Γ ⊆ V ∧ C.IsCauchySurfaceOn N Γ ».

**[l]** `GX/BBS/SingularLines.lean` l.1224–1227: « def SingularChartStructure.IsSingLinePointVia (A
: SingularKStructure κ M) (x : M) {L : Type}
    [TopologicalSpace L] {C : GammaLinkCircle L} (Δ : C.DevData) : Prop :=
  ∃ φ : OpenPartialHomeomorph M (Susp (BiSusp L)), x ∈ φ.source ∧
    φ x ∈ (Susp.O : Set (Susp (BiSusp L))) ∧ A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ».

**[l]** `GX/Lorentz/SphericalCone.lean` l.380–381: « theorem isCompact_closedBall_apex [Fact (0 <
α)] {R : ℝ} (hR : R < π / 2) :
    IsCompact (closedBall (apex : SphHemiCone α) R) := by ».

**[r]** Task 3's question: can the slice use only the regular `ChartIso` and the KLe at the line?
No. `ConeSliceFutureAt C' y` at a line point `y` asks for `C'.IsCauchySurfaceOn N Γ` with `y ∈ N`.
That is a statement about the chain relations `≤_N` on an open set containing line points. The
regular `ChartIso` says nothing about relations through the line. The KLe reading is about
developed values, not about chains of curves. The comparison of § 1 is exactly what links the two.

What does not wait is the rest of the target's route.
- `WeaklyLocallyCompactSpace (SphHemiCone α)`: a point at distance `r < π/2` from the apex lies in
  the open ball of radius `R ∈ (r, π/2)`, whose closure is compact by `isCompact_closedBall_apex`.
- The transport to a member. At `y ∈ B.sing`, `IsParticleStructure` gives `IsSingLinePointVia y
  Δ` with `Q(p) < 0`. `IsIso.chartIso` (`GX/BBS/PushUpRegular.lean` l.131) makes `φ` a `ChartIso`
  between Causalities of record. `chartIso_trans` composes it with a static chart at the vertex,
  and `coneSlice_of_chartIso` with `staticCausality_coneSlice` (ConeSliceRegular l.356, l.201)
  gives both slices.

The one missing fact is a `Prop` hypothesis: for every time-like `(Γ_p, ℓ(p))`-circle, some open
partial homeomorphism with the vertex in its source is a `ChartIso` from every Causality of record
onto `staticCausality H_α`. `exists_lineStaticChartIso`'s last clause is that hypothesis once its
`sorry` is gone, with angle data from `nonempty_pushAngle`. So T-bbs-s6-cone-slice-line is ready
over the hypothesis. T-bbs-s6-line-time's assembly proves the hypothesis.

**What would settle § 2.** A compiled `GX/Lorentz/ConeSliceLine.lean` giving `NoCorrSlice
causalExtensionTargets past true` for both `past` from the hypothesis, and line-time's corollary
discharging it.

### 3. The static domain as a member

**[a]** `lean-gx/campaign/T-bbs-ads-static-domain-causal/AUDIT-1.json`,
readiness_for_T-bbs-ads-static-domain-member: « The slab clause via
GX.CauchySlabs.isCompact_slabs_of_pushUp (or causalInputs_of_pushUp) additionally needs, on M =
↥adsStaticDomain and none of which is proved here: (1) instances T2Space, SecondCountableTopology,
LocallyCompactSpace for the subtype […]; (2) D.CausallyArcConnected […]; (3) a continuous time
function, τ = angle ∘ val, strictly increasing along ≤ between distinct points […]; (4) ∀ p, p ∈
D.Zplus and D.Zminus […]; (5) D.NoPastEndpoint and (6) D.NonemptyChronalCones on the subtype ».

**[l]** `lean-causal/Causal/LevinTimeFunction.lean` l.486–487: « theorem
locallyCompactSpace_of_globallyHyperbolic [T2Space M] (hT : C.Tarentin)
    (hG : C.GloballyHyperbolic) : LocallyCompactSpace M := »; l.502–505: « theorem
exists_timeFunction_of_secondCountable [T2Space M] [SecondCountableTopology M]
    (hT : C.Tarentin) (hG : C.GloballyHyperbolic) :
    ∃ τ : M → ℝ, Continuous τ ∧ (∀ x y, C.le ⊤ x y → τ x ≤ τ y) ∧
      ∀ x y, C.le ⊤ x y → x ≠ y → τ x < τ y := by ». Both are built at the pin (an olean under
`.lake/build/lib/lean/Causal/`). A `GX/Lorentz` module may import them (DEC-33).

**[l]** `GX/BBS/RestrictOpen.lean` l.220–222: « theorem toPrecausality_restrict_toSubtype {C :
Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) :
    ((C.restrict U).toSubtype).toPrecausality = (A.restrictOpens U).precausality := by ».
`GX/BBS/CauchyConvex.lean` l.120–121: « theorem causallyArcConnected {A : SingularKStructure κ M}
{C : Causal.Causality M}
    (hC : C.toPrecausality = A.precausality) : C.CausallyArcConnected := by ».

**[l]** `GX/BBS/ChronalNeighbours.lean` l.309–310: « `Z⁻ ∩ Z⁺` for every Causality `D` extending
`A.precausality`. -/
theorem IsParticleStructure.mem_Zminus_inter_Zplus (hA : A.IsParticleStructure) ».

**[r]** Against the audit's list:
- (1) T2 and second countability are inherited by a subspace of `AdSCover 2`
  (`AdSCover.lean` l.165; second countability as in `AdSCauchyRecord.lean`'s `inferInstanceAs`).
  Local compactness is `locallyCompactSpace_of_globallyHyperbolic`, from the GH and Tarentin of
  `adsStaticDomain_causalInputs`.
- (2) The two lemmas above: `toPrecausality_restrict_toSubtype` with `adsCoverCausality`'s
  precausality of record, then `causallyArcConnected`.
- (3) Levin's `τ`. No static time has to be transported.
- (4) `mem_Zplus_of_notMem_sing` and `mem_Zminus_of_notMem_sing` (ChronalNeighbours l.185, l.202),
  since the restriction has no singular point.
- (6) From (4), with `U = univ`.
- (5) From (4): if `J⁻(x) = {x}`, every point of `I⁻(x)` is `x`. So `x ≪ x`, and `I⁻(x) = {x}` is
  open, while the subtype has no isolated point. Alternatively, `x ≪ x` is excluded directly in a
  causal `D`. The closer chooses.

The reduction is model-free. On a T2, second countable spacetime, GH, Tarentin, push-up, causal
arc-connectedness, `Z^±` and no past endpoint give the conclusion of (K): Levin's `τ` and local
compactness feed `causalInputs_of_pushUp`. It belongs in its own file, so that § 4 reuses it.
- Membership: `causalExtensionTargets` (T2, second countable,
  `IsParticleStructure.restrictOpens adsCoverStructure_isParticleStructure`, `D.IsCausal`), the
  empty singular set and the precausality identity.
- Non-vacuity: a point of `adsStaticDomain` (the audit's probe `mk_five_fourths_mem_sdiff`).

**What would settle § 3.** A compiled `GX/Lorentz/StaticDomainMember.lean` with a non-empty member
of `noSingTargets` and `noSingTargets_correspondingSet_eq_empty` applied to it.

### 4. (K) for members with singular lines

**[r]** By § 3's reduction, (K) for a member of DEC-279's class needs four things beyond GH,
Tarentin and push-up:
- T2 and second countability, from the class;
- causal arc-connectedness, from `causallyArcConnected`;
- `Z^±`, from `mem_Zminus_inter_Zplus`;
- no past endpoint, from `Z^-` as in § 3.

So T-bbs-s6-cbg-causal-inputs is three statements: GH, Tarentin and push-up for every member. Its
old « remaining open input », a time function for the class (Geroch (i)⇒(ii)), is Levin's. Each
statement has its own source:
- Tarentin is local. At regular points it comes through `ũAdS₃`. At line points it comes through
  line-time's `ChartIso` and the static `tarentinOn`; `tarentinOn_of_isCausalIso` in
  `StaticDomainCausal` is the model for the transport.
- Push-up is T-bbs-s6-pushup.
- GH from a Cauchy surface is the Geroch (iii)⇒(i) engine. It is sorry-free only in lean-causal's
  scaffold (`GerochEquiv.lean` l.695), with strong causality and local causal closedness as local
  inputs.

GH is the one step with no closer-sized route yet. The target stays planner-owned and planned.

**What would settle § 4.** GH, Tarentin and push-up for every member, assembled with § 3's
reduction into `NoCorrCausal causalExtensionTargets`.

## N40 (2026-12-04) — after `LineStaticCausalLine` and `VertexStaticChart`: Tarentin and push-up are local and cross the static chart at line points, so both hold for every Causality of record of a particle structure; (K) over DEC-279's class as stated is false (ũAdS₃ is a member and is not globally hyperbolic), and must range over the members with a Cauchy surface of record; for those, global hyperbolicity needs lean-causal's engine graduated and a pin bump, and one input that is not local: strong causality

*The planner's entry (plan of 2026-12-05, BBS, thirty-third), for T-bbs-s6-pushup (re-scoped to
Tarentin and push-up, ready), the new targets T-bbs-s6-k-cauchy-class and T-bbs-s6-gh-local-inputs
(ready), T-bbs-s6-cauchy-strongly-causal (planned, planner), T-ett-geroch-engine-strict
(needs-ruling) and T-gx-causal-pin-bump-geroch (planned, master), and T-bbs-s6-cbg-causal-inputs
and T-bbs-s6-extension2 (refreshed). **[l]** quotes a strict declaration of lean-gx at the hub's
`HEAD` 19dac42f, or of lean-causal at lean-gx's pin 51cbb004 (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line; **[s]** quotes lean-causal's
scaffold at `HEAD` (`lean-causal/scaffold/`, unchanged since the pin: `git diff 51cbb004 HEAD`
on the file is empty). **[r]** is the planner's reasoning, checked against the declarations it
names, not compiled. No earlier entry is edited.*

### Outcome

- **§ 1. Tarentin and push-up at line points.** Both are local, and both cross a `ChartIso`.
  At a singular point of a particle structure the composite chart `φ ≫ e` of
  `ConeSliceLine.coneSlice_of_mem_sing` is a `ChartIso` onto `staticCausality H_α`. Every open set
  of a static spacetime is Tarentin and has push-up. So Tarentin and push-up hold for every
  Causality of record of a particle structure at κ = −1, with no Cauchy surface and no global
  hypothesis. T-bbs-s6-pushup is re-scoped to both, and is ready **[r]**.
- **§ 2. (K) over DEC-279's class is false as stated.** `NoCorrCausal causalExtensionTargets` asks
  global hyperbolicity of every member. The class carries no Cauchy surface, and `ũAdS₃` itself is
  a member that is not globally hyperbolic. So `exists_isIso_of_isMax_of_lineSlice`
  (GermExtLine) rests on a hypothesis no proof can discharge. N36 § 6's « DEC-279's class
  carries a Cauchy surface of record » is a slip: the extension carries it (`ExtensionFor.isCauchy`),
  not the class. The repair is a factorisation. Run the interface over the members that carry a
  Cauchy surface of record, and transfer the maximal extensions to it. The statement of
  `bbsprop:extension2` does not change. T-bbs-s6-k-cauchy-class is ready **[r]**.
- **§ 3. Global hyperbolicity, exactly what is missing.** After § 1 and § 2, (K) for the Cauchy
  class is GH of each member (`IsParticleStructure.causalInputs_of_levin`). lean-causal's engine
  needs seven inputs. Four are local or already in the library, and are T-bbs-s6-gh-local-inputs
  (ready) or existing lemmas. The other three are not:
  - the engine itself, which is in lean-causal's scaffold (a graduation, then a pin bump);
  - strong causality, which is global and has no route in the library. N36 § 6 and N39 § 4
    counted it among the local inputs, wrongly;
  - local causal closedness is local, but its definition is in the same scaffold file.
- **§ 4. The pin bump.** It is mechanical, with one precedent that broke nothing. It waits on a
  strict engine. That graduation writes in lean-causal, the ETT programme's package. Which loop
  writes it is the author's question.
- Three ready targets in lean-gx, pairwise independent, each in a new file:
  - T-bbs-s6-pushup (`GX/Lorentz/ParticleCausalLocal.lean`);
  - T-bbs-s6-k-cauchy-class (`GX/Lorentz/CauchyClass.lean`);
  - T-bbs-s6-gh-local-inputs (`GX/Lorentz/ParticleGHLocal.lean`).

  No reading of the paper is proposed. § 2 is a choice of the interface's class, and the printed
  statement is untouched. OQ-175 is untouched.

### 1. Tarentin and push-up at line points

**[l]** lean-causal `Causal/Properties.lean` l.116–117: « def Tarentin : Prop :=
  ∀ (x : M), ∀ U ∈ 𝓝 x, ∃ p ∈ U, ∃ q ∈ U, x ∈ C.openDiamond ⊤ p q ».

**[l]** `GX/Lorentz/StaticDomainCausal.lean` l.141–145: « theorem tarentinOn_of_isCausalIso {N :
Type*} [TopologicalSpace N] {D : Causal.Causality N}
    {e : M ≃ₜ N} (h : Causal.IsCausalIso C D e)
    (hD : ∀ y ∈ e.opensCongr W, ∀ U ∈ 𝓝 y, ∃ p ∈ U, ∃ q ∈ U,
      y ∈ D.openDiamond (e.opensCongr W) p q) :
    ∀ x ∈ W, ∀ U ∈ 𝓝 x, ∃ p ∈ U, ∃ q ∈ U, x ∈ C.openDiamond W p q := by ». Its l.162,
`staticCausality_tarentinOn`, proves the unfolded `TarentinOn W` for every open `W` of `ℝ × X`,
`X` any metric geodesic space.

**[l]** `GX/Lorentz/ConeSliceLine.lean` l.195–196: « have hφD : Causal.ChartIso C D φ :=
hφ.chartIso hC rfl
  have hΦ := E0.chartIso_trans hφD (he D rfl) », with `he` from `VertexStaticChartIso`, proved
outright as `GX/Lorentz/VertexStaticChart.lean` l.60 `vertexStaticChartIso`.

**[l]** `GX/BTZ/LocalModel.lean` l.430–432: « theorem pushUpOn_of_chartIso {Z : Type*}
[TopologicalSpace Z] {D : Causal.Causality Z}
    {e : OpenPartialHomeomorph X Z} (h : Causal.ChartIso C D e) (hD : D.PushUp) :
    C.PushUpOn (Causal.chartSource e) := by ». lean-causal `Causal/Static.lean` l.787–788: « /--
**Push-up in every open set** (`rem:pushup`, `defi:pushup`). -/
theorem pushUp : (staticCausality X).PushUp := by ». lean-causal `Causal/LadderLocal.lean`
l.257–258: « theorem CausallyArcConnected.pushUp_of_locallyPushUp (h : C.CausallyArcConnected)
    (hloc : C.LocallyPushUp) : C.PushUp := by ».

**[r]** Is Tarentin local? Yes, in the direction needed. For an open `W ∋ x`, `≤_W ⊆ ≤_M`
(`le_mono`). So `J_W(p, q) ⊆ J_M(p, q)`, and the interiors follow. Hence the unfolded `TarentinOn W`
at `x` gives Tarentin's clause at `x` for `M`. A cover of `M` by opens, each Tarentin as a
space, makes `M` Tarentin. Is it preserved by a `ChartIso`? Yes, on opens inside the source. Take
`W ≤ chartSource e`, `x ∈ W`, `N ∈ 𝓝 x`. Push `N ∩ W ∩ e.source` forward, an open neighbourhood
of `e x`. The model gives `p′, q′` there with `e x` in the interior of `J_{e(W)}(p′, q′)`. Pull
back `p = e.symm p′`, `q = e.symm q′`. On `W`, `ChartIso` identifies `≤_W` with `≤_{e(W)}`, so
`J_W(p, q) ⊇ e⁻¹(J_{e(W)}(p′, q′)) ∩ W`. That set is a neighbourhood of `x`, because `e` is
continuous on the open source. This is `tarentinOn_of_isCausalIso` with a partial homeomorphism in
place of a global one.

The sources, point by point:
- At a regular point: `exists_isIso_adsCover` and `IsIso.chartIso` give a `ChartIso` onto
  `adsCoverCausality`. Every open set of `ũAdS₃` is Tarentin, by `staticCausality_tarentinOn`
  carried through `isCausalIso_adsStaticHomeo` and `tarentinOn_of_isCausalIso`.
- At a line point: the composite `φ ≫ e` above, onto `staticCausality H_α`.

Push-up has the same shape, and the library already has both halves:
- `pushUpOn_of_chartIso` with `Causal.staticCausality.pushUp` (`SphHemiCone α` is a
  `Causal.GeodesicSpace`, `GX/Lorentz/SphericalCone.lean` l.662) gives `C.PushUpOn` on the source
  of `φ ≫ e`;
- with `exists_pushUpOn_of_notMem_sing` at regular points, that is `C.LocallyPushUp`;
- `pushUp_of_locallyPushUp` with `causallyArcConnected` gives `C.PushUp`.

Neither uses T2, a Cauchy surface or GH. The target factors the composite chart once, as a
lemma `exists_chartIso_static_of_mem_sing`, and reads both properties off it.

**What would settle § 1.** A compiled `GX/Lorentz/ParticleCausalLocal.lean` giving `C.Tarentin`
and `C.PushUp` for every `C` of record of a particle structure at κ = −1, with the elliptic local
model `e(𝔢(L))` (`exists_isMassiveParticleStructure`, singular set non-empty) as instance. *Refuted
if* a `ChartIso` fails to carry interiors of diamonds. That would need `e` not open on its source,
which an `OpenPartialHomeomorph` excludes.

### 2. (K) over DEC-279's class

**[l]** `GX/BBS/ExtensionOrder.lean` l.165–167: « def extensionTargets : ∀ (N : Type u)
[TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B _ => T2Space N ∧ SecondCountableTopology N ∧ B.IsParticleStructure ».
`GX/BBS/ExtensionSeq.lean` l.150–152: « def causalExtensionTargets : ∀ (N : Type u)
[TopologicalSpace N], SingularKStructure (-1) N →
    Causal.Causality N → Prop :=
  fun N _ B D => extensionTargets N B D ∧ D.IsCausal ».

**[l]** `GX/Lorentz/NoCorresponding.lean` l.217–222: « def NoCorrCausal : Prop :=
  ∀ (N : Type u) [TopologicalSpace N] (B : SingularKStructure (-1) N) (D : Causal.Causality N),
    P N B D → D.toPrecausality = B.precausality →
    D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp ∧ ∀ T : Set N, D.IsCauchySurface T → ».
`GX/Lorentz/GermExtLine.lean` l.490: « (hK : NoCorrCausal causalExtensionTargets.{u}) ».

**[l]** The member. `GX/BBS/ClosureAchronal.lean` l.175: « theorem
adsCoverStructure_isParticleStructure : adsCoverStructure.IsParticleStructure := by ».
`GX/Lorentz/AdSStaticDomains.lean` l.223: « theorem adsCoverCausality_isCausal :
adsCoverCausality.IsCausal := by ». `GX/BBS/AdSCover.lean` l.165: « instance : T2Space (AdSCover
d) := inferInstanceAs (T2Space (ℝ × EuclideanSpace ℝ (Fin d))) ». lean-causal
`Causal/Static.lean` l.681: « theorem le_top_iff : (staticCausality X).le ⊤ p q ↔ dist p.2 q.2 ≤
q.1 - p.1 := by ».

**[r]** `(AdSCover 2, adsCoverStructure, adsCoverCausality)` is in `causalExtensionTargets`:
- T2 by the instance;
- second countable as in `StaticDomainMember` l.86–87;
- a particle structure, with no singular point;
- `adsCoverCausality` causal;
- its precausality the one of record (`regularCausality_toPrecausality`, used so in
  `PushUpRegular`).

It is not globally hyperbolic. Through `isCausalIso_adsStaticHomeo` its diamonds are those of
`staticCausality (AdSHemi 2)`, whose `≤_⊤` is `dist ≤ Δt`. `AdSHemi 2` is the open hemisphere
(round metric, distances `< π`). So `J((0, o), (2π, o))` contains the slice `{π} × AdSHemi 2`, a
closed copy of a space homeomorphic to `ℝ²`, and is not compact. So `NoCorrCausal
causalExtensionTargets` is false, and every theorem with it as a hypothesis is vacuous as stated.

The theorems that use (K) apply it only to the targets of extensions: Thm 3.13 to `e₁.N`, `e₂.N`,
and `NoCorrInterface.of_line` to the members its germ field ranges over. Every target of an
extension carries a Cauchy surface of record. `ExtensionFor.isCauchy : A.IsCauchyEmbeddingFor B C
D i S` contains `B.IsCauchySurfaceFor D (i '' S)` (`GX/BBS/CauchyEmbedding.lean` l.549–551).

The repair is a class
`cauchyExtensionTargets N B D := causalExtensionTargets N B D ∧ B.IsGloballyHyperbolicFor D`
(`GX/BBS/CauchySurface.lean` l.105, « a Cauchy surface exists »). It comes with:
- the map `ExtensionFor causalExtensionTargets A C S → ExtensionFor cauchyExtensionTargets A C S`,
  identity on the data, whose `mem` comes from `isCauchy`;
- its inverse, which forgets;
- both monotone for the preorder of `ExtensionOrder`, so `IsMax` transfers.

Then `bbsprop:extension2` for DEC-279's class follows from `NoCorrInterface cauchyExtensionTargets`,
unchanged in statement. The germ and slice fields hold on the smaller class by monotonicity
(`noCorrSliceAll_causalExtensionTargets`, `noCorrGerm_line` with `hP` the projection).

This is not a narrowing of DEC-279's class. The extensions are the same objects, and only the
interface's quantifier is restricted to what Thm 3.13 uses. Alternatively, `NoCorrCausal` could
carry the Cauchy surface as a hypothesis. That does not work as it stands: `NoCorrGerm`'s members
are not given a Cauchy surface, so `of_line` would lose (K) on them. The class is the factorisation
that keeps every existing proof.

**What would settle § 2.** A compiled `GX/Lorentz/CauchyClass.lean` with:
- `not_noCorrCausal_causalExtensionTargets` (the `ũAdS₃` member);
- the transfer of maximal extensions;
- `bbsprop:extension2` for DEC-279's class from `NoCorrCausal cauchyExtensionTargets` and the slice
  fields already proved.

*Refuted if* `adsCoverCausality`'s diamonds are compact, which `le_top_iff` and the non-compactness
of the open hemisphere exclude.

### 3. Global hyperbolicity for the Cauchy class

**[s]** `lean-causal/scaffold/CausalScaffold/GerochEquiv.lean` l.695–700: « theorem
globallyHyperbolic_of_isCauchySurface_of_isOpen (hC : C.CausallyArcConnected)
    (hSC : C.StronglyCausal) (hL : C.LocallyCausallyClosed)
    (hJm : ∀ W : Set M, IsOpen W → IsOpen (C.Jminus ⊤ W))
    (hJp : ∀ W : Set M, IsOpen W → IsOpen (C.Jplus ⊤ W)) {S : Set M}
    (hS : C.IsCauchySurface S) (hSp : IsClosed (C.Jplus ⊤ S)) (hSm : IsClosed (C.Jminus ⊤ S)) :
    C.GloballyHyperbolic := by »; l.587: « variable [SecondCountableTopology M]
[LocallyCompactSpace M] [MetrizableSpace M] ». The sections `LocalClosedness` (l.101–187) and
`Engine` (l.191–715) are sorry-free, and the file imports only `Causal.Geroch` and
`Causal.CauchySeparation`, both strict at the pin.

**[s]** l.108–117: « def IsCausallyClosedOn (U : Opens M) : Prop :=
  closure {z : M × M | C.le U z.1 z.2} ∩ ((U : Set M) ×ˢ (U : Set M)) ⊆
    {z : M × M | C.le U z.1 z.2} » and « def LocallyCausallyClosed : Prop :=
  ∀ p : M, ∃ U : Opens M, p ∈ U ∧ C.IsCausallyClosedOn U ».

**[r]** For a member `(N, B, D)` of the Cauchy class, the engine's inputs, one by one:

| input | status |
|---|---|
| `CausallyArcConnected` | ✓ `GX/BBS/CauchyConvex.lean` l.120 `causallyArcConnected` |
| `J^∓(W)` open for open `W` | ✓ once push-up (§ 1): `GX/Lorentz/CauchySlabs.lean` l.123 `isOpen_Jminus_of_pushUp_of_mem_Zplus`, lean-causal `Causal/LemmaKBare.lean` l.287 `isOpen_Jplus_of_pushUp`, with `Z^±` (`mem_Zminus_inter_Zplus`) |
| `J^±(S)` closed | ✓ `IsCauchySurface.sigma_separe_of_nonemptyChronalCones` (strict), with `NonemptyChronalCones` from `Z^±` (`CauchySlabsLevin.nonemptyChronalCones_of_mem_Zplus_Zminus`) |
| `SecondCountableTopology` | ✓ the class |
| `LocallyCompactSpace`, `MetrizableSpace` | local: charts into `AdSCover 2` and into `ℝ × H_α` (`ConeSliceLine.locallyCompactSpace`); metrizable from T2, local compactness and second countability (Urysohn). **T-bbs-s6-gh-local-inputs** |
| `LocallyCausallyClosed` | local. A small open diamond of `ℝ × X` is causally convex, so its `≤_U` is `≤_⊤ ∩ U × U`, closed (`le_top_iff`); a `ChartIso` carries it. **T-bbs-s6-gh-local-inputs**, in the unfolded form, because the definition is in the scaffold |
| the engine | in lean-causal's scaffold: strict lean-gx cannot import it (`lean-gx/lakefile.toml`: « never `CausalScaffold.*` ») |
| `StronglyCausal` | **no route.** Not local: it asks every neighbourhood of `p` to contain one causally convex *in `M`*. Searched: lean-causal (pin and `HEAD`, strict and scaffold) and lean-gx have no theorem deriving it from a Cauchy surface; the engine and every repaired Geroch form carry it (`theo:geroch`'s « locally causally convex » read as `StronglyCausal`, DEC-7) |

The correction to N36 § 6 and N39 § 4 is the last row. Both listed strong causality with the
local inputs. It is global. In the Lorentzian proofs that a Cauchy surface gives global
hyperbolicity, strong causality is the step that uses limit curves. The engine's own chain
argument (`tendsto_of_mapClusterPt_of_chain`) assumes it rather than proving it. So GH for the
Cauchy class is three things:
- the engine made strict;
- the four local inputs;
- one research step, *a member of the Cauchy class is strongly causal*.

The last is T-bbs-s6-cauchy-strongly-causal, planned, owner planner. Its first question is whether
the engine's chain machinery (`exists_inextensible_above_chain`, which needs no strong causality)
gives a Cauchy-surface argument without limit curves.

**What would settle § 3.** GH for every member of the Cauchy class:
- the engine imported from strict lean-causal;
- strong causality proved;
- the local inputs of T-bbs-s6-gh-local-inputs.

*Refuted* by a member of the Cauchy class that is not strongly causal. Such a member would also
refute Geroch's (iii)⇒(i) for particle structures, which the paper uses at l.2465.

### 4. The pin bump

**[l]** `lean-gx/lakefile.toml` l.19–28: « # The ETT library (lean-causal), PINNED by commit of the
hub repository and cloned into
# .lake/packages/Causal, so gx's builds never touch lean-causal/.lake (which another campaign
# builds concurrently). Bump deliberately: edit `rev`, then `lake update Causal` only. » and « rev =
"51cbb004137887f5e7dbbe6b8655f5c05fb5c98e" ».

**[r]** The bump is a master, exclusive, tooling target, as T-gx-causal-pin-bump was (`c1d9a45`,
ca2ad78 → 51cbb00, « nothing broke »). It means:
- edit `rev` to a hub commit with the strict engine;
- run `lake update Causal`;
- rebuild lean-gx's 233 strict files;
- repair what breaks.

Since the pin, lean-causal has moved by 49 commits touching it, with
`55 files changed, 14127 insertions(+), 1204 deletions(-)` in `lean-causal/Causal` (`git diff
--stat 51cbb004 HEAD`). The risk is renamed or merged declarations that lean-gx uses. The graduation
is not mechanical either: it moves l.101–715 into a strict file, say
`lean-causal/Causal/GerochEngine.lean`, and leaves the scaffold importing it. It writes in the ETT
programme's package. Hence T-ett-geroch-engine-strict is needs-ruling, with one question: which
loop writes it. T-gx-causal-pin-bump-geroch is planned on it. Neither is urgent before
T-bbs-s6-cauchy-strongly-causal has a route, because the engine is useless to lean-gx without
strong causality.

**What would settle § 4.** A DEC row naming the loop. Then the strict file in lean-causal, and
lean-gx green at the new pin.

## N41 (2026-12-04) — after `ParticleCausalLocal`, `ParticleGHLocal` and `CauchyClass`: strong causality of a member of the Cauchy class has a route without limit curves; a failure of strong causality escapes every compact neighbourhood that lies in a locally strongly causal, causally closed open set, the escape propagates along the failure to the past (Tarentin, push-up), it cannot occur on the Cauchy surface, and the engine's chain machinery, read with « strong causality fails » as its property, carries it to the surface; the static chart gives every point such an open set; GH directly, without the engine, is still not worth writing

*The planner's entry (plan of 2026-12-05, BBS, thirty-fourth), for T-bbs-s6-cauchy-strongly-causal
(routed), the new targets T-bbs-sc-escape, T-bbs-sc-cauchy-step and T-bbs-s6-particle-local-sc
(ready), T-bbs-s6-cauchy-sc-assembly (planned) and the cleanup T-gx-particle-chart-dedup (ready,
exclusive). **[l]** quotes a strict declaration of lean-gx at the hub's `HEAD` eada711f, or of
lean-causal at lean-gx's pin 51cbb004 (read in `lean-gx/.lake/packages/Causal/lean-causal/`), with
file and line; **[s]** quotes lean-causal's scaffold at `HEAD`
(`lean-causal/scaffold/CausalScaffold/GerochEquiv.lean`); **[p]** quotes the paper
(`papers/bbs/legacy/labeled/colI_v1.tex`). **[r]** is the planner's reasoning, checked against
the declarations it names, not compiled. No earlier entry is edited.*

### Outcome

- **Searched, nothing to reuse.** No theorem of lean-causal (pin and `HEAD`, strict and scaffold)
  or of lean-gx concludes `StronglyCausal` from a Cauchy surface. The strict conclusions of
  `StronglyCausal` are: the static model, the timelike line, Galileo for `n = 0`, invariance under
  causal isomorphisms, and the lifting theorems of `Causal/StrongCausalityLifts.lean` (pin) and
  `Causal/StrongCausalityLiftsCurves.lean` (`HEAD` only). A lift needs a monotone map to a strongly
  causal space whose preimages form a neighbourhood basis. A time function into `ℝ` is not such a
  map, and none is at hand before GH anyway.
- **§ 1. Where the engine uses strong causality.** In two places only. (a) `exists_isOpen` turns
  local causal closedness of `≤_U` into closedness of the global `≤` near each point. (b)
  `tendsto_of_mapClusterPt_of_chain` makes a decreasing chain converge to its cluster points.
  Strong causality is global. The four inputs below replace it, and each is local or is a property
  of record.
- **§ 2. Escape at a fixed scale [r].** Take `W` open, with `≤_W` closed in `W × W` and
  `StronglyCausalOn W`. If strong causality fails at `y ∈ W`, it fails at the scale of every
  compact `N ⊆ W` with `y ∈ int N`. There are `a_n, b_n → y` with a causal curve from `a_n` to
  `b_n` that leaves `N`. Its first exit `e_n` and last re-entry `f_n` lie on `∂N`, and a
  subsequence converges to `e, f ∈ ∂N`. Local closedness then gives `y ≤ e` and `f ≤ y`.
- **§ 3. Propagation [r].** With Tarentin and `J^±` of open sets open, strong causality also
  fails at `f`, and dually at `e`.
- **§ 4. Not on the surface [r].** At a point `s` of an acausal `S` with `J^±(S)` closed,
  `e ∈ J⁺(S) ∖ S` and `f ∈ J⁻(S) ∖ S`. So `e_n ≤ f_n` joins `J⁺(S) ∖ J⁻(S)` to
  `J⁻(S) ∖ J⁺(S)`, which acausality forbids. Strong causality holds at every point of `S`.
- **§ 5. Off the surface [r].** Let `P` be the failure set, and take `y ∈ P ∩ (J⁺(S) ∖ S)`.
  § 2 and § 3 give `f ∈ P ∩ J⁺(S)` on `∂N` with `f ≤ y`, and § 4 puts `f` off `S`. That is a step
  of the engine's `exists_antitone_chain`, with the closure condition replaced by a hereditary
  predicate on balls. The chain has no limit. `exists_inextensible_above_chain` lays an
  inextensible causal curve above it, and that curve meets `S` above a chain point of
  `J⁺(S) ∖ S`, against acausality. The past side is the dual. So `P = ∅`.
- **§ 6. The BBS input [r].** At every point of a particle structure there are arbitrarily small
  such `W`:
  - `exists_staticChartIso` gives a static chart;
  - a vertical diamond is causally convex (`staticCausality_causallyClosedNear`);
  - the static model is strongly causal (`staticCausality.stronglyCausal`), and `StronglyCausalOn`
    crosses a `ChartIso`.
- **§ 7. GH without the engine.** Still no. § 5 already needs the engine's chain lemmas, so the
  strong-causality route waits on the same graduation and pin bump as GH. Proving GH in lean-gx
  would rewrite the rest of the engine.
- **Classical routes, why not.** Each of the three named in the brief fails here:
  - A time function from the Cauchy surface, by Geroch's splitting, needs a causal flow.
    lean-causal's `SingularSplitting` takes one as a hypothesis, and none is built for particle
    structures. The paper's own proof of `bbsprop:ghtime` perturbs smooth metrics, which the
    Causality framework has no counterpart for.
  - The domain-of-dependence proof uses limit curves.
  - The route taken here is the third: local strong causality from the static charts, plus a
    global no-almost-closed-curve argument that uses the engine's chain in place of limit curves.
- **Targets:**
  - ready: T-bbs-sc-escape (§ 2, model-free), T-bbs-sc-cauchy-step (§§ 3–4 and the `J⁺(S)` clause
    of § 5, model-free), T-bbs-s6-particle-local-sc (§ 6);
  - ready, exclusive: T-gx-particle-chart-dedup (the audit's cleanup);
  - planned: T-bbs-s6-cauchy-sc-assembly (§ 5), on the three and on T-gx-causal-pin-bump-geroch.

  No reading of the paper is proposed. OQ-175 and T-ett-geroch-engine-strict are untouched.

### 1. Where the engine uses strong causality

**[l]** lean-causal `Causal/Properties.lean` l.105–106: « def StronglyCausal : Prop :=
  ∀ (p : M), ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V ⊤ »; l.99–100: « def
CausallyConvexIn (V : Set M) (U : Opens M) : Prop :=
  V ⊆ U ∧ ∀ p ∈ V, ∀ q ∈ V, C.diamond U p q ⊆ V ».

**[s]** l.159–161: « theorem LocallyCausallyClosed.exists_isOpen (hL : C.LocallyCausallyClosed)
    (hSC : C.StronglyCausal) (hC : C.CausallyArcConnected) {N : Set M} (hN : N ∈ 𝓝 p) : »;
l.571–572: « theorem tendsto_of_mapClusterPt_of_chain (hSC : C.StronglyCausal) {z : ℕ → M}
    (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) {y : M} (hy : MapClusterPt y atTop z) : ». Every other
`hSC` of the section `Engine` is passed on to these two, or is `hSC.isCausal`.

**[r]** So the engine wants « `≤_M` closed near every point » (`hloc` in
`not_pastUnboundedAt_of_isCauchySurface`, l.600–605). Under causal arc-connectedness and local
compactness, that is equivalent to strong causality. One direction is `exists_isOpen`. For the
other:
- take a compact `K` near `p` on which `≤_M` is closed, and `W` open with `p ∈ W ⊆ K`;
- if no neighbourhood `V` of `p` has its hull `J⁺(V) ∩ J⁻(V)` inside `W`, take curves from
  `a_V ∈ V` through a point outside `W` back to `b_V ∈ V`;
- their first exits `e_V` from `W` cluster at some `e ∈ ∂W`;
- closedness on `K` gives `p ≤ e ≤ p`, so `e = p` by causality, which is impossible.

Nothing is gained by trading one hypothesis for the other: closedness of `≤_M` near `p` is
exactly the global information that strong causality carries. The rest of this entry proves
strong causality itself.

### 2. Escape at a fixed scale

**[l]** lean-causal `Causal/DiamondConfinement.lean` l.371–372: « def StronglyCausalOn (W : Opens
M) : Prop :=
  ∀ p ∈ W, ∀ U ∈ 𝓝 p, ∃ V ∈ 𝓝 p, V ⊆ U ∧ C.CausallyConvexIn V W »; `Causal/ArcConnected.lean`
l.127–130: « def CausallyArcConnectedOn (W : Opens M) : Prop :=
  ∀ U : Opens M, U ≤ W → ∀ p q : M,
    (C.le U p q ↔ ∃ c : ℝ → M, C.CausalCurveOn U c 0 1 ∧ c 0 = p ∧ c 1 = q) ∧ »;
`Causal/Inextensible.lean` l.626–628: « theorem le_of_causallyConvexIn (hC :
C.CausallyArcConnected) {V : Set M} {N : Opens M}
    (hV : C.CausallyConvexIn V ⊤) (hVN : V ⊆ N) {x y : M} (hx : x ∈ V) (hy : y ∈ V)
    (hxy : C.le ⊤ x y) : C.le N x y := by » (its proof reads a curve lying in `N` as one of `N`).

**[r]** Call an open `W` *good* if `closure {z | C.le W z.1 z.2} ∩ W ×ˢ W ⊆ {z | C.le W z.1 z.2}`
(the unfolded `IsCausallyClosedOn W`) and `C.StronglyCausalOn W`. Let `C` be causally
arc-connected.

*(2a) The local criterion.* Let `W` be good, `N ⊆ W` and `y ∈ W`. Suppose some `V₀ ∈ 𝓝 y` has
`J_M(a, b) ⊆ N` for all `a, b ∈ V₀`. Then strong causality holds at `y`. Proof:
- Given `U ∈ 𝓝 y`, `StronglyCausalOn W` gives `V' ∈ 𝓝 y`, `V' ⊆ U ∩ V₀`, causally convex in `W`.
- Take `x, z ∈ V'` and `u ∈ J_M(x, z)`. The curves `x → u → z` stay in `J_M(x, z) ⊆ N ⊆ W`,
  because every point `v` on them has `x ≤ v ≤ z`.
- So `x ≤_W u ≤_W z`, hence `u ∈ V'`, and `V'` is causally convex in `M`.

The failure is therefore witnessed at the scale of `N`, whatever the size of the neighbourhood
`U₀` that witnessed it.

*(2b) The escape.* Assume `M` first countable, `W` good, `N ⊆ W` compact, `y ∈ int N`, and strong
causality failing at `y`. By (2a), for `V_n` a basis at `y` inside `int N`, there are
`a_n, b_n ∈ V_n` and `c_n ∈ J_M(a_n, b_n) ∖ N`. Follow a curve from `a_n` to `c_n`:
- its first parameter on `∂N` gives `e_n`, with `a_n ≤_W e_n` (the arc up to it lies in `N`) and
  `e_n ≤ c_n`;
- following a curve from `c_n` to `b_n`, the last parameter on `∂N` gives `f_n`, with `c_n ≤ f_n`
  and `f_n ≤_W b_n`.

`∂N` is compact, so a subsequence has `e_n → e`, `f_n → f` in `∂N`. Local closedness on `W` gives
`y ≤_W e` and `f ≤_W y`, hence `y ≤ e` and `f ≤ y` with `e ≠ y ≠ f`, and `a_n ≤ e_n ≤ f_n ≤ b_n`.
The data `(a_n, b_n, e_n, f_n, e, f)` is the **escape at `y` through `N`**. The engine's
`exists_mem_frontier_of_le_of_notMem` (**[s]** l.219) finds a frontier point without the arc in
`N`. The first-exit form here needs the infimum of the exit parameters.

### 3. Propagation

**[l]** lean-causal `Causal/Properties.lean` l.116–117: « def Tarentin : Prop :=
  ∀ (x : M), ∀ U ∈ 𝓝 x, ∃ p ∈ U, ∃ q ∈ U, x ∈ C.openDiamond ⊤ p q »; l.80: « def openDiamond (U
: Opens M) (p q : M) : Set M := interior (C.diamond U p q) ». `Causal/LemmaKBare.lean` l.287–288:
« theorem isOpen_Jplus_of_pushUp (hpush : C.PushUp) (hZm : ∀ p : M, p ∈ C.Zminus) (V : Opens M) :
    IsOpen (C.Jplus ⊤ V) := by »; `GX/Lorentz/CauchySlabs.lean` l.123–124: « theorem
isOpen_Jminus_of_pushUp_of_mem_Zplus (hP : C.PushUp) (hZ : ∀ p, p ∈ C.Zplus)
    {W : Set M} (hW : IsOpen W) : IsOpen (C.Jminus ⊤ W) := ».

**[r]** Assume `M` is T2, `C` is Tarentin, `J⁺` of open sets is open, and there is an escape at
`y` with `f ≠ y`. Then strong causality fails at `f`. Proof:
- Take disjoint opens `O_f ∋ f` and `O_y ∋ y`, and any `V ∈ 𝓝 f` with `V ⊆ O_f`.
- Tarentin gives `r, r' ∈ V` with `f ∈ O := interior J(r, r')`.
- `J⁺(O)` is open, contains `y` (since `f ≤ y`), and lies in `J⁺(r)`.
- So for large `n`: `a_n ∈ J⁺(O)`, `a_n ∈ O_y`, hence `a_n ∉ V`; and `f_n ∈ V`.
- Then `r ≤ a_n ≤ f_n` with `r, f_n ∈ V` and `a_n ∉ V`, so `V` is not causally convex.

Since `V` was arbitrary, `O_f` witnesses the failure at `f`. The dual, with `J⁻` of open sets open
and `e`, gives failure at `e`. A Lorentzian reader recognises the classical fact that the failure
set of strong causality is a union of null geodesics, inextensible in both directions (Hawking and
Ellis, Prop. 6.4.6, not archived and not quoted). Here only one frontier point at each scale is
needed, never a curve.

### 4. Not on the surface

**[l]** lean-causal `Causal/CauchyExtension.lean` l.77: « def IsAcausal (S : Set M) : Prop := ∀ x
∈ S, ∀ y ∈ S, C.le ⊤ x y → x = y ». `Causal/CauchySeparation.lean` l.93:
« theorem IsCauchySurface.cover_of_t1_secondCountable [T1Space M] [SecondCountableTopology M] »,
l.283: « theorem IsCauchySurface.sigma_separe_of_nonemptyChronalCones [T2Space M] ».
`GX/BBS/CauchySurface.lean`, `IsCauchySurfaceFor` carries « `C.IsAcausal S ∧` ».

**[r]** Let `C` be causal, `S` acausal, `J^±(S)` closed and `M = J⁺(S) ∪ J⁻(S)`. Suppose there is
an escape at `s ∈ S` with `e ≠ s ≠ f`. Then:
- `J⁺(S) ∩ J⁻(S) = S`: from `σ ≤ x ≤ σ'` acausality gives `σ = σ'`, then causality `x = σ`.
- `s ≤ e` with `e ≠ s` puts `e ∈ J⁺(S) ∖ S`, so `e ∉ J⁻(S)`. Likewise `f ∈ J⁻(S)`, `f ∉ J⁺(S)`.
- Both sets are closed, so for large `n`: `e_n ∉ J⁻(S)`, hence `e_n ∈ J⁺(S)`; and `f_n ∉ J⁺(S)`,
  hence `f_n ∈ J⁻(S)`.
- Then `σ ≤ e_n ≤ f_n ≤ σ'` with `σ, σ' ∈ S`. So `σ = σ'` and `e_n = σ ∈ J⁻(S)`, a contradiction.

With § 2 at a good `W ∋ s`, strong causality holds at every point of `S`. This is the content of
the paper's « since $S$ is achronal, $l$ cannot be periodic » (**[p]** l.2494), made local.

### 5. Off the surface: the engine's chain

**[s]** l.366–371: « theorem exists_antitone_chain [MetrizableSpace M] {R : Set (M × M)}
    (hloc : ∀ p : M, ∃ K ∈ 𝓝 p, IsCompact K ∧ closure R ∩ (K ×ˢ K) ⊆ R) {P : Set M}
    (hstep : ∀ y ∈ P, ∀ N : Set M, IsCompact N → y ∈ interior N → closure R ∩ (N ×ˢ N) ⊆ R →
      ∃ z ∈ frontier N, (z, y) ∈ R ∧ z ∈ P) {x : M} (hx : x ∈ P) : »; l.530–533: « theorem
exists_inextensible_above_chain [T1Space M] [SecondCountableTopology M]
    (hC : C.CausallyArcConnected) (hcaus : C.IsCausal) {z : ℕ → M}
    (hz : ∀ k, C.le ⊤ (z (k + 1)) (z k)) (hne : ∀ k, z (k + 1) ≠ z k)
    (hlim : ∀ y, ¬ Tendsto z atTop (𝓝 y)) : ». lean-causal `Causal/Cauchy.lean` l.73–74: « def
IsCauchySurfaceOn (W : Opens M) (S : Set M) : Prop :=
  ∀ (I : Set ℝ) (c : ℝ → M), C.Inextensible W I c → ∃! x, x ∈ c '' I ∩ S ».

**[r]** `exists_antitone_chain` uses `hloc` only through the predicate
`g a s := IsCompact (closedBall a s) ∧ closure R ∩ (closedBall a s ×ˢ closedBall a s) ⊆ R`. The
proof needs two facts about `g`:
- it is hereditary under inclusion of balls (`hmono`);
- it holds at some radius at every point (`hpos`).

The **predicate form** asks those two facts of any `g`, and the same proof goes through. Take
`g a s := IsCompact (closedBall a s) ∧ ∃ W good, closedBall a s ⊆ W`. Hereditary is trivial.
`hpos` comes from local compactness and one good `W` at each point.

Now let `P = {y | strong causality fails at y} ∩ (J⁺(S) ∖ S)`. The step at `y ∈ P`, `N` an
admissible ball:
- the escape (§ 2) gives `f ∈ ∂N` with `f ≤ y`, `f ≠ y`;
- by § 3, strong causality fails at `f`;
- `a_n → y` and `J⁺(S) ∖ S = M ∖ J⁻(S)` is open, so for large `n`, `a_n ∈ J⁺(S)`, hence
  `f_n ∈ J⁺(S)` and `f ∈ J⁺(S)` (closed);
- by § 4, `f ∉ S`.

So `f ∈ P`. The chain `z_k ∈ P` decreases strictly and has no limit.
`exists_inextensible_above_chain` gives an inextensible `G` with every point above some `z_k`.
`G` meets `S` at `w`, so `z_k ≤ w` for some `k`. But `σ ≤ z_k ≤ w` with `σ, w ∈ S` forces
`z_k = w ∈ S`, a contradiction. Hence no point of `J⁺(S) ∖ S` fails. The dual covers
`J⁻(S) ∖ S`, using:
- `dual_isCauchySurfaceOn`, lean-causal `Causal/CauchyDual.lean` l.73;
- `dual_stronglyCausal`, `Causal/Properties.lean` l.195;
- `dual_stronglyCausalOn`, `Causal/DiamondConfinement.lean` l.396.

With § 4 and the cover, the theorem follows.

*Theorem (model-free, [r]).* Assume:
- `M` is T2, second countable, locally compact and metrizable;
- `C` is causal, causally arc-connected and Tarentin;
- `J^±` of open sets are open;
- every point has a good open `W`;
- `S` is an acausal Cauchy surface with `J^±(S)` closed.

Then `C.StronglyCausal`.

It strengthens the engine: the engine's `hSC` is replaced by local hypotheses and Tarentin. Its
natural home is lean-causal, beside the engine. **Sanity check** against the library's
counterexamples:
- The loop fan (`Causal/GHWithoutTarentin.lean`) is GH with a time function and not strongly
  causal. It is not Tarentin, and `≤_W` is not closed near the origin: the tents' initial arcs
  converge to a vertical arc on which the origin lies on no arc.
- Chronological Minkowski space is not locally causally closed
  (`chronoMinkowski_not_locallyCausallyClosed`, cited in **[s]** l.48).

Neither is a counterexample.

### 6. The BBS input: good open sets at every point

**[l]** `GX/Lorentz/ParticleGHLocal.lean` l.227–231: « theorem exists_staticChartIso (hA :
A.IsParticleStructure) (x : M) :
    ∃ (X : Type) (_ : MetricSpace X) (_ : Causal.GeodesicSpace X) (_ : LocallyCompactSpace X)
      (e : OpenPartialHomeomorph M (ℝ × X)), x ∈ e.source ∧
      ∀ C : Causal.Causality M, C.toPrecausality = A.precausality →
        Causal.ChartIso C (Causal.staticCausality X) e := by »; l.270–271, `causallyClosedNear_of_
isParticleStructure`, which gives every neighbourhood an open `U` with `≤_U` closed. lean-causal
`Causal/Static.lean` l.862: « theorem stronglyCausal : (staticCausality X).StronglyCausal := by »;
`Causal/DiamondConfinement.lean` l.380: « theorem stronglyCausalOn_top : C.StronglyCausalOn ⊤ ↔
C.StronglyCausal := », l.385, `StronglyCausalOn.mono`.

**[r]** In `ℝ × X` every open set is `StronglyCausalOn`: take `stronglyCausal`, then
`stronglyCausalOn_top`, then `mono`. A `ChartIso` carries `StronglyCausalOn` from
`chartImage e V` back to any open `V ≤ chartSource e`. Pull back a causally convex `V'` as
`e⁻¹(V') ∩ V`: a `W`-diamond maps into the image's diamond. This is
`tarentinOn_of_chartIso`'s pattern (`GX/Lorentz/ParticleCausalLocal.lean` l.93).

Apply `causallyClosedNear_of_isParticleStructure` to `N ∩ e.source`. The open `U` it returns lies
in the chart's source, so it is good. Every point of a particle structure at κ = −1 therefore has
arbitrarily small good open sets, for every Causality of record, with no T2, countability or
Cauchy hypothesis. In passing this proves lean-causal's `LocallyStronglyCausal` for particle
structures.

**The member's inputs to the theorem of § 5**, with their sources:

| input | source |
|---|---|
| T2, second countable | the class |
| locally compact | `ParticleGHLocal.locallyCompactSpace_of_isParticleStructure` |
| metrizable | `ParticleGHLocal.metrizableSpace_of_isParticleStructure` |
| causal | the class |
| causally arc-connected | `GX/BBS/CauchyConvex.lean` l.120 |
| Tarentin, push-up | `ParticleCausalLocal`; `J^±` of open sets open with `Z^±` (`IsParticleStructure.mem_Zminus_inter_Zplus`) |
| `S` | the Cauchy surface of record, acausal by `IsCauchySurfaceFor` |
| `J^±(S)` closed | `sigma_separe_of_nonemptyChronalCones` |
| good open sets | § 6 |

### 7. GH directly, without the engine

**[r]** N40 § 3 judged a lean-gx proof of GH from compact diamonds a duplicate of the engine. With
strong causality routed, the engine's remaining content is:
- `not_pastUnboundedAt_of_isCauchySurface`;
- `isClosed_Jplus_singleton_of_isCauchySurface`;
- the step lemmas, about l.191–715 of **[s]**.

Its chain lemmas are also what § 5 uses. So the strong-causality assembly and GH wait on the same
graduation (T-ett-geroch-engine-strict, the author's question) and the same pin bump
(T-gx-causal-pin-bump-geroch). A second GH proof in lean-gx would rewrite those 500 lines and
gain nothing on the critical path. Not proposed.

The model-free pieces of §§ 2–4 do not need the engine (their imports are strict at the pin), so
they can be written now:
- T-bbs-sc-escape: `GX/Lorentz/StrongCausalEscape.lean`;
- T-bbs-sc-cauchy-step: `GX/Lorentz/CauchyStrongStep.lean`, which takes the escape data as
  explicit hypotheses, so it is independent of the first;
- T-bbs-s6-particle-local-sc: `GX/Lorentz/ParticleLocalSC.lean`.

The assembly of § 5, `GX/Lorentz/CauchyStronglyCausal.lean`, waits on the pin bump.

### What would settle this entry

- **§ 2:** a compiled `StrongCausalEscape.lean`, with:
  - (2a) `stronglyCausalAt_of_forall_diamond_subset`;
  - (2b) the escape, for every compact `N` inside a good `W`.

  *Refuted* if (2a) fails. That needs a curve between two points of `V₀` that is not a curve of
  `W` although it lies in `N ⊆ W`, which `CausallyArcConnectedOn` (every `U ≤ ⊤`) excludes.
- **§ 3:** propagation compiled. *Refuted* by a T2 Tarentin space with `J⁺` of opens open where an
  escape's `f` keeps strong causality.
- **§ 4:** the contradiction compiled. *Refuted* by an escape at a point of an acausal surface
  whose `J^±` are closed and cover `M`.
- **§ 5:** the theorem compiled after the pin bump, and its corollary
  `StronglyCausal D` for every member of `cauchyExtensionTargets`. Then T-bbs-s6-cbg-causal-inputs
  is the engine applied, and `bbsprop:extension2` for DEC-279's class has no research step left.
  *Refuted* by a member of the Cauchy class that is not strongly causal. That would also refute
  `bbsdef:singular_ads_spacetime_globally`'s use at l.2465 together with Geroch's (iii)⇒(i).
- **§ 6:** a compiled `ParticleLocalSC.lean` with the elliptic local model as instance.

## N42 (2026-12-05) — after the static chart of a line point (`LineStaticCausalLine`, `VertexStaticChart`), `ParticleLocalSC` and the chart dedup: three BBS steps that do not wait on the Geroch engine; a static diamond about the vertex of `e(𝔢(L))` is a globally hyperbolic particle structure with a singular line; the closure lemma's edgelessness is the graph argument of l.2338–2361 read in the static chart, with no wedge and no `θ < 2π`; the curves of record of any particle structure cross the static chart both ways

*The planner's entry (plan of 2026-12-05, BBS, thirty-fifth), for T-bbs-s6-gh-particle and
T-bbs-s6-closure-lemma (re-planned) and the new targets T-bbs-s6-gh-particle-domain,
T-bbs-s6-closure-graph, T-bbs-s6-particle-static-curves (ready), T-bbs-s6-gh-particle-record
(planned). **[l]** quotes a strict declaration of lean-gx at the hub's `HEAD` f43aa0a0, or of
lean-causal at lean-gx's pin 51cbb004 (read in `lean-gx/.lake/packages/Causal/lean-causal/`), with
file and line; **[p]** quotes the paper (`papers/bbs/legacy/labeled/colI_v1.tex`). **[r]** is the
planner's reasoning, checked against the declarations it names, not compiled. The brief asked for
BBS work that does not depend on T-ett-geroch-engine-strict (the author's question); OQ-175 and
that target are untouched. No earlier entry is edited.*

### Outcome

- **§ 1. What the engine blocks.** Only the global theorems of the Cauchy class: strong
  causality of a member (T-bbs-s6-cauchy-sc-assembly) and GH of a member
  (T-bbs-s6-cbg-causal-inputs), both through `GerochEquiv`'s chain lemmas. Anything proved on
  one explicit domain, or locally at a line point, does not wait on it.
- **§ 2. A GH particle structure with a singular line [r].** The static chart of the vertex sends
  a ball of `e(𝔢(L))` onto an open set of `ℝ × H_α` containing `(0, apex)`. A small static
  diamond `D_c = {|t| < c − d(apex, ·)}` lies in that open set. Its preimage `M_c`, with the
  restricted structure and Causality, is causally isomorphic to `D_c`. So it is globally
  hyperbolic, Tarentin and push-up, and the slice `t = 0` is a lean-causal Cauchy surface.
  Its singular set is the segment of the line inside `M_c`, which is non-empty. This is the
  second candidate of N35 § 4, now without new mathematics. Ready:
  T-bbs-s6-gh-particle-domain.
- **§ 3. Its Cauchy surface of record [r].** For `IsCauchySurfaceFor`, the slice must also be a
  space-like surface of record and acausal for FutPast's curves:
  - the curve clauses follow from `staticLe_of_isCurve_kle` and the intermediate value theorem;
  - the `C¹` clause off the line follows from `isIso_regChart` and
    `adsCoverStructure_isSpacelikeC1_adsSlice`.

  Planned: T-bbs-s6-gh-particle-record, on § 2. It is the first member of the Cauchy class with
  a singular point.
- **§ 4. The closure lemma's edgelessness [r].** N17 § 5 asked for a separation statement at a
  line point and found none. The static chart gives one:
  - near a line point, `S ∩ M*` is the graph of a 1-Lipschitz function over a punctured ball of
    `H_α`;
  - the graph extends over the apex;
  - every causal curve from `I⁻_U(x)` to `I⁺_U(x)` crosses the extended graph, by the
    intermediate value theorem.

  The printed wedge (l.2352–2358) is the flat picture of the same cone. In the static form there
  is no wedge, and `θ < 2π` is not used. The lemma splits into:
  - a model-free graph lemma (ready: T-bbs-s6-closure-graph);
  - the curve bridge at every line point of a particle structure (ready:
    T-bbs-s6-particle-static-curves);
  - the assembly (T-bbs-s6-closure-lemma, planned on both).
- **§ 5. Not in reach, with reasons:**
  - T-bbs-s6-static-maximal: on T-bbs-s6-cauchy, through T-bbs-s6-stable;
  - T-bbs-s6-stable: the « if » needs the wider-cone Causality near the lines to belong to the
    class `𝒦`, which is a class axiom, not a chart fact;
  - T-bbs-s6-cauchy: `bbsprop:ghtime` by Levin needs GH of a member, so the engine;
  - T-bbs-ads-wedge-chart, T-bbs-ads-btz-lines: the static chart is for time-like lines only;
  - T-bbs-ctc-vertex-curves, T-bbs-vertex-germ-rigidity-general: `VertexGermSuspension` and
    `LineGermModel` are about the links `𝔢(L)` of lines, not about a general `Σ′`.

### 1. What the engine blocks

**[l]** `GX/Lorentz/CauchyClass.lean` l.134–136 defines the Cauchy class as
`causalExtensionTargets N B D ∧ B.IsGloballyHyperbolicFor D`. Its two global open inputs, strong
causality and GH of every member, are the two targets planned on T-gx-causal-pin-bump-geroch.
Nothing below quantifies over the class. Each statement is either about one explicit domain
(§§ 2–3) or local at a point (§ 4), so none of them needs `exists_antitone_chain` or
`globallyHyperbolic_of_isCauchySurface_of_isOpen`.

### 2. A static diamond about the vertex

**[l]** `GX/Lorentz/LineStaticCausalLine.lean` l.169–175 (docstring of
`…PushAngle.exists_lineStaticChartIso`):

> for every small `ε > 0`, an open partial homeomorphism
> `e` with source the ball `Susp.ball ε` about the vertex of `e(𝔢(L))`, onto an open neighbourhood
> of `(0, apex)` in `ℝ × H_α`, `α = C.coneAngle`, given by the static coordinates; the vertex to
> `(0, apex)`, the singular points exactly to `ℝ × {apex}`

and its statement ends (l.186–190) with `Causal.ChartIso C' (Causal.staticCausality (SphHemiCone
C.coneAngle)) e` for every Causality `C'` of record.

**[l]** `GX/Lorentz/StaticDomainCausal.lean` l.286–288 (`staticDomain_causalInputs`):

> **The causal inputs of a static domain**: the subtype
> `((staticCausality X).restrict W).toSubtype`, `W = {-g(x) < t < f(x)}`, is globally hyperbolic,
> Tarentin and push-up.

It takes `f`, `g` 1-Lipschitz, with every superlevel set `{c ≤ f}` and `{c ≤ g}` compact for
`c > 0` (l.289–291).

**[r]** The construction:
- Take `e` from `exists_lineStaticChartIso`. Its target is open and contains `(0, apex)`, so it
  contains a product `(−δ, δ) × B(apex, δ)`.
- For `0 < c ≤ min(δ, π/4)`, put `f = g = c − rad`. It is 1-Lipschitz, by
  `SphHemiCone.lipschitzWith_timeBound` shifted by a constant. Its superlevel set `{c′ ≤ f}` is
  the closed ball of radius `c − c′ < π/2` about the apex, which is compact
  (`SphHemiCone.isCompact_closedBall_apex`).
- `D_c = staticDomain g f` lies in `(−c, c) × B(apex, c)`, so inside the target.
- Put `M_c = e.source ∩ e⁻¹(D_c)`, an open set of `Susp (BiSusp L)`.
- `B := (Δ.liftedSusp.kSuspStructure (−1)).restrictOpens M_c` is a particle structure, by
  `GammaLinkCircle.DevData.isParticleStructure` (`GX/BBS/ParticleStructure.lean` l.282) and
  `IsParticleStructure.restrictOpens` (`GX/BBS/RestrictOpen.lean` l.255).
- Take `D := (C′.restrict M_c).toSubtype`, with `C′` a Causality of record.
- The chart restricted to `M_c` is a homeomorphism onto `D_c`. The `ChartIso` restricted to the
  opens of `M_c` is then an `IsCausalIso` of the two subtypes, by lean-causal's
  `isCausalIso_iff_chartIso` (`Causal/CausalIsoInvariance.lean` l.322) read on the subtype. This
  restriction lemma is not in the library, and it is the only new general lemma here.
- So `D` is globally hyperbolic (`IsCausalIso.globallyHyperbolic_iff`, l.396) and causal
  (`isCausal_iff`, l.377). It is Tarentin and push-up, either through the iso or directly by
  `GX/Lorentz/ParticleCausalLocal.lean`.
- The slice `T = {y | (e y).1 = 0}` is a lean-causal Cauchy surface of `D`. It is the transport
  of `isCauchySurfaceOn_staticDomain_self` (`GX/Lorentz/StaticDomainCauchy.lean` l.408–413).
  Complete superlevel sets come from compact ones, and `D_c` is symmetric, so `f = g`. The slice
  is acausal and achronal by `staticCausality_isAcausal_slice` (l.416–418).
- `B.sing` contains the vertex, since `(e y).2 = apex ↔ y ∈ sing`. So it is non-empty.
- `M_c` is T2 (`C.t2Space_suspSusp`). It is second countable as a subspace of `Susp (BiSusp L)`,
  which is second countable by `GammaLinkCircle.DevData.secondCountableTopology_geroch_sing` (`GX/BBS/GerochSing.lean`
  l.353–355). So
  `(M_c, B, D)` is in `causalExtensionTargets` (`GX/BBS/ExtensionSeq.lean` l.150–152).

What this instantiates:
- **[l]** `GX/Lorentz/LineInextensible.lean` l.63–65: « (iv) at `κ = −1` has no non-vacuous
  instance in the library. Its hypothesis `(A.adsParticleCausality hA).IsCauchySurface Σ` with
  `A.sing` nonempty asks a globally hyperbolic particle structure with a singular point ».
- **[l]** `GX/Lorentz/GerochLines.lean` l.64–65: « No instance of the hypotheses with `A.sing`
  non-empty ».

Both ask lean-causal's `IsCauchySurface` only, which § 2 gives. `M_c` is connected, as the
preimage of a diamond that is a union of vertical segments over a connected ball. The Causality
of record there is `adsParticleCausality` (`causality_eq_of_toPrecausality_eq`). Levin's
reduction `IsParticleStructure.causalInputs_of_levin` (`GX/Lorentz/CauchySlabsLevin.lean`)
then gives (K)'s data at `M_c`, as `adsStaticDomain_causalInputs_K` does for the regular member
(`GX/Lorentz/StaticDomainMember.lean` l.102–112).

File, DEC-33 (a Lorentzian module importing lean-causal): `lean-gx/GX/Lorentz/StaticParticleDomain.lean`.

### 3. The Cauchy surface of record of the diamond

**[l]** `GX/BBS/CauchySurface.lean` l.99–101:

> `C.toPrecausality = A.precausality ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧
>     C.IsAcausal S ∧ C.IsAchronal S ∧ C.IsCauchySurface S`

and `GX/BBS/Achronal.lean` l.290–291: « `IsClosed S ∧ A.IsEdgeless S ∧ A.IsLocallyAcausal S ∧
A.IsSpacelikeC1 (S ∩ A.singᶜ)` ».

**[r]** The clauses § 2 does not give:
- *`A.IsAcausal T` for FutPast's curves.* Take a non-trivial causal curve of record from `T` to
  `T`. **[l]** `GX/Lorentz/LineStaticForward.lean` l.251–255 (`staticLe_of_isCurve_kle`: « A
  causal curve of record gives a static causal curve ») makes `t ∘ e ∘ γ` non-decreasing, with
  `d(x(γ s₁), x(γ s₂)) ≤ t(γ s₂) − t(γ s₁)` (`dist_le_of_isCurve_kle`, l.204–208). With `t = 0`
  at both ends, `x` is constant too, so `γ` is constant because `e` is injective. Its window
  hypotheses (`hcos`, `|Δt| < π/2`) hold on `M_c` for `c ≤ π/4`.
- *Edgeless.* A point of `I⁻_U(y)` has `t < 0`, by the `ChartIso` and `staticLt` against
  `(0, x(y))`, and dually. The intermediate value theorem on `t ∘ e ∘ γ` then puts a point of
  `γ` on `T`.
- *Closed in `M_c`.* It is a preimage of `{t = 0}`.
- *`C¹` off the line.* **[l]** `GX/Lorentz/LineStaticCausal.lean` l.788–792:

  > **The sector chart is an isomorphism of singular AdS structures** onto its image in `ũAdS₃`

  and `regChart_apply` (l.694–696) sends `z` to `AdSCover.mk (t(z)) (…)`, so `T ∩ source` goes
  into `adsSlice 0`. **[l]** `GX/BBS/AdSSlice.lean` l.189–194 proves `adsSlice c` space-like
  `C¹` in every chart of `ũAdS₃`. `IsIso.isSpacelikeC1_image` (`GX/BBS/CauchyEmbedding.lean`
  l.366) moves the clause along an isomorphism. Here it is used for the inverse of the sector
  chart, which is an `IsIso` the other way: either a lemma `IsIso.symm` at κ (the HS form exists,
  `GX/BBS/HSApexDegree.lean` l.96), or the pointwise clause re-proved through `isIso_regChart`'s
  second field. That is the one step with a choice. Every regular point of the ball lies in a
  sector chart (`…exists_mem_regChart_source`, `GX/Lorentz/LineStaticDevRel.lean` l.513).

Then `(M_c, B, D)` is in `cauchyExtensionTargets` with `B.sing ≠ ∅`. That is the first singular
member of the Cauchy class, and the instance T-bbs-s6-cauchy-sc-assembly and
T-bbs-s6-cbg-causal-inputs will want for their corollaries. File:
`lean-gx/GX/Lorentz/StaticParticleCauchy.lean`. Planned on § 2's file, which defines `M_c`.

### 4. The closure lemma at a line point

**[p]** l.2338–2340: « In the regular case, closed edgeless locally achronal subsets are embedded
locally Lipschitz surfaces. More precisely, in the coordinates $(z,t)$ defined in
section~\ref{sub.localcoord}, they are graphs of $1$-Lipschitz maps defined on $D$. »
l.2352–2353: « The acausal subset is then the graph of a $1$-Lipschitz map $\varphi$ over the disk
minus the wedge. » l.2359–2360: « This extension over the entire $D \setminus \{ 0 \}$ is then
clearly $1$-Lipschitz. It therefore extends to $0$. »

**[l]** `GX/BBS/ClosureAchronal.lean` l.67–68: « **(a) Partial for the row**: the edgelessness of
the closure (l.2364, and the Lipschitz and Hölder discussion of l.2341–2361 that the paper calls
its proof) is not proved here. » Its core, `not_lt_of_mem_closure` (l.122–128): no two points of
`closure S` satisfy `x ≪_U y`, for `S ⊆ M*` achronal inside `U ∩ M*`, every open `U`, every cone
angle.

**[r] The argument in the static chart.** Take `x ∈ closure S` on a line, and `e` a static chart
at `x` with `e x = (t₀, apex)` (§ 4b). Let `D_r = {|t − t₀| < r − d(apex, ·)}` lie in its target,
put `U = e⁻¹(D_r)`, and let `S_r = e(S ∩ U)`.
- **(L)** For `p, q ∈ S_r`, `|t_p − t_q| ≤ d(x_p, x_q)`. Otherwise `p ≪ q` in `D_r`, because a
  static diamond is chronologically convex: along the straight static curve, `t_q − t(s) ≥
  d(x(s), x_q)` and `r − d(apex, ·)` is 1-Lipschitz. The `ChartIso` then gives `≪_U` between two
  points of `S`, which `not_lt_of_mem_closure` forbids. In particular `S_r` meets each vertical
  line at most once, so `S_r` is the graph of a 1-Lipschitz `f` over its projection
  `P ⊆ B(apex, r) ∖ {apex}`.
- **(O)** `P` is open. At `s ∈ S`, edgelessness in `M*` gives a `U_s` in which every causal curve
  from `I⁻(s)` to `I⁺(s)` meets `S`. The pulled-back vertical segments over points near `x_s`
  are such curves, time-like and off the line (§ 4b (iv)).
- **(C)** `P` is closed in `B(apex, r/2) ∖ {apex}`. By (L) and `(t₀, apex) ∈ closure S_r`,
  `|f − t₀| ≤ d(apex, ·)`, so over `B(apex, r/2)` the graph stays inside `D_r`. A limit of graph
  points over a point `p ≠ apex` is a point of `M*` in `closure S`, so it is in `S`, as `S` is
  closed in `M*`.
- **(K)** `B(apex, r/2) ∖ {apex}` is connected: it is the image of `(0, r/2) × ℝ/αℤ` in polar
  coordinates. So `P` is the whole punctured ball, and `f` extends to `f̄` over the apex with
  `f̄(apex) = t₀`. Then `closure S ∩ e⁻¹(D′)` is the graph of `f̄`, `D′` the diamond over
  `B(apex, r/2)`.
- **(E)** The edge condition at `x` in `U′ = e⁻¹(D′)`. A point `p ∈ I⁻_{U′}(x)` has
  `t_p < t₀ − d(apex, x_p) ≤ f̄(x_p)`. A point of `I⁺` has `t > f̄`. Along a causal curve `γ` of
  record in `U′` between them, `t − f̄ ∘ x` is continuous and changes sign, so `γ` meets the
  graph, which is `closure S`.

At regular points of `closure S` (in `S`, as `S` is closed in `M*`) the edge condition of `S` in
`M*` is the one in `M`, on a neighbourhood inside `M*`. With ClosureAchronal's achronality, the
closure is closed, edgeless and achronal. Nothing uses `θ < 2π`: the 1-Lipschitz bound is for the
metric of `H_α`, which is what (L) produces for every `α > 0`. Under DEC-213 (generalisation)
the statement of record is for `A.IsParticleStructure`, the massive form being a corollary, as
DEC-267 (a) already did for the achronality half. A DEC row is to be written by the master.

**§ 4a, model-free.** Steps (L)–(K) and the separation in (E), stated for:
- `X` a metric space, `a ∈ X`, `t₀ ∈ ℝ`, `r > 0`;
- `S′ ⊆ ℝ × X` a subset of the diamond off the vertical through `a`, relatively closed there;
- the Lipschitz bound (L) on `S′`, the openness (O) of its projection, `(t₀, a) ∈ closure S′`;
- the punctured ball `B(a, r/2) ∖ {a}` preconnected.

Conclusion: a 1-Lipschitz `f̄ : X → ℝ` with `f̄ a = t₀`, the graph equality, and the separation
for every continuous path in the small diamond. Plus the instance for `H_α`:
`SphHemiCone.isPreconnected_ball_diff_apex`.

File: `lean-gx/GX/Lorentz/StaticGraph.lean`. It imports `GX.Lorentz.SphericalCone` and
`GX.Lorentz.StaticDomainCausal` for the diamond's chronological convexity. It is model-free, but
in GX/Lorentz/ by DEC-33, since it states the convexity through lean-causal's
`staticCausality`.

**§ 4b, the curve bridge.** At every singular point `x` of a particle structure `A` at `κ = −1`,
put together what exists only in the model `e(𝔢(L))`:
- **(i)** `e = φ ≫ lineStaticChart`, with `φ` the vertex reading of `x`
  (`IsSingLinePointVia`, from `hA x hx`), `e x = (t₀, apex)`;
- **(ii)** the `ChartIso` from every Causality of record on a neighbourhood `U` of `x`;
- **(iii)** `e⁻¹(ℝ × {apex}) ∩ U = A.sing ∩ U`;
- **(iv)** every causal curve of record of `A` in an open `V ⊆ U` gives `staticLe` in `e(V)`
  between any two parameters (`staticLe_of_isCurve_kle` through
  `SingularChartStructure.IsIso.isCurve_model_all`, `GX/BBS/FutPastConverseAll.lean` l.422);
- **(v)** every static `c`-Lipschitz graph in `e(V)`, `c ≤ 1`, pulls back to a causal curve of
  record of `A`, time-like if `c < 1`. **[l]** `GX/Lorentz/LineStaticConverse.lean` l.200–203
  (`isCurve_lineStaticGraph`): « **A static graph in the image of the window is a curve of
  record of the model**: causal for `c ≤ 1`, time-like for `c < 1`. » It is carried by
  `IsIso.isCurve_symm_comp` (`GX/BBS/CauchyEmbedding.lean` l.296);
- in particular, a vertical segment over a point other than the apex is a time-like curve of
  record with values in `V ∩ A.regOpens`.

`U` is the preimage of a `lineWin` of radius `η ≤ π/4` (`GX/Lorentz/LineStaticDevRel.lean`
l.652), shrunk into `φ`'s source. File: `lean-gx/GX/Lorentz/ParticleStaticCurves.lean`.

The assembly, T-bbs-s6-closure-lemma, is then `lean-gx/GX/Lorentz/ClosureEdgeless.lean`. It
imports both files and `GX.BBS.ClosureAchronal`.

### 5. The other candidates

- **T-bbs-s6-static-maximal.** Its step (2) is MGHD uniqueness for regular κ = −1 structures with
  Cauchy surface ℍ², through `bbscor:splitting`. That is T-bbs-s6-cauchy, which waits on
  T-bbs-s6-stable. The static chart does not touch it. Still planned.
- **T-bbs-s6-stable.** The « if » needs a chronological Causality near the lines dominating
  `g₀` *in the class `𝒦`* (DEC-270, N16 § 3). The static chart supplies a candidate: the static
  Causality with cones of slope `λ < 1`, `t₂ − t₁ ≥ λ d`. Whether it lies in `𝒦` is a property
  of `𝒦`, not of the chart (`GX/BBS/StableClass.lean`). Not made ready.
- **T-bbs-s6-cauchy.** Its rows are `bbsrem:defined_cauchy_surfaces_smooth`, `bbsprop:ghtime` and
  `bbscor:splitting`.
  - `bbsprop:ghtime`'s « GH ⇒ time function » holds at § 2's domain by Levin
    (`exists_timeFunction_of_secondCountable`).
  - For a general member it needs GH, so the engine.
  - « time function ⇒ GH » is false as printed for causalities without a Cauchy surface. That
    is the paper's own reading, through stable causality, so it stays on T-bbs-s6-stable.
- **T-bbs-ads-wedge-chart, T-bbs-ads-btz-lines.** Every static-chart declaration assumes a
  time-like line (`minkQ (C.pt) < 0`, `GX/Lorentz/ConeSliceLine.lean` l.120–121). The tachyon
  and Misner lines are space-like, and their link has no static coordinates, so no step moves.
- **T-bbs-ctc-vertex-curves, T-bbs-vertex-germ-rigidity-general.**
  **[l]** `GX/BBS/VertexGermSuspension.lean` l.4 and its outcome speak of « a vertex germ
  isomorphism of `e(𝔢(L))` ». `LineGermModel.lean` is likewise about `e(𝔢(L₁))` into
  `e(𝔢(L₂))`. The sorry of `lean-gx/scaffold/GXScaffold/BBS/InteractionClauseOpen.lean` l.52 is
  at the vertex of `e(Σ)` for a general `Σ` with `𝒮 = ∅`, an interaction. Its open case is still
  N14 § 1's: a holonomy fixing a null vector. Not in reach.

### What would settle this entry

- **§ 2:** a compiled `StaticParticleDomain.lean`, with:
  - `(M_c, B, D) ∈ causalExtensionTargets`;
  - `B.sing.Nonempty`;
  - `D.GloballyHyperbolic ∧ D.Tarentin ∧ D.PushUp`;
  - `D.IsCauchySurface T`;
  - the instances of LineInextensible (iv) and GerochLines (i)–(iii) at `M_c`.

  *Refuted* if `D_c` cannot be put inside the chart's target, which contradicts the openness of
  `e.target`.
- **§ 3:** `B.IsCauchySurfaceFor D T`, hence `(M_c, B, D) ∈ cauchyExtensionTargets`. *Refuted* by
  a non-trivial causal curve of record from `T` to `T`, which (iv) excludes.
- **§ 4:** `StaticGraph.lean`, `ParticleStaticCurves.lean`, then `ClosureEdgeless.lean` proving
  `bbslem:closure_closed_edgeless_achronal` in full, every cone angle. *Refuted* by a particle
  structure with a closed edgeless achronal `S ⊆ M*` whose closure has an edge point on a line.
  By (E) that needs `P ≠` the punctured ball, against (K).

## N43 (2026-12-05) — after `StaticParticleDomain`, `StaticParticleCauchy`, `StaticGraph`, `ParticleStaticCurves` and `ClosureEdgeless`: § 6.3's « if » is still out of reach of the static chart (the class axiom stays, and relational domination carries no uniformity towards a line); § 6.4's `bbsprop:ghtime` has an engine-free half, the admissible measures of Geroch's (i)⇒(ii), which lean-causal's static and transfer lemmas give at every strongly causal particle structure; the hypothesis `hreg` of `StaticParticleCauchy` holds at every singular point of every particle structure, so every such point has arbitrarily small neighbourhoods in the Cauchy class; `bbscor:splitting`, `bbsrem:defined_cauchy_surfaces_smooth` and § 7's cylindrical neighbourhoods stay global

*The planner's entry (plan of 2026-12-05, BBS, thirty-sixth), for the new targets
T-bbs-s6-particle-measures, T-bbs-s6-particle-cauchy-local, T-gx-static-diamond-dedup (ready),
T-bbs-s6-ghtime-geroch, T-bbs-s6-cauchy-local-regular (planned), T-bbs-s6-ghtime (needs-ruling),
and the refined T-bbs-s6-stable and T-bbs-s6-cauchy. **[l]** quotes a strict declaration of
lean-gx at the hub's `HEAD` e8d91625, or of lean-causal at lean-gx's pin 51cbb004 (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line; **[p]** quotes the paper
(`papers/bbs/legacy/labeled/colI_v1.tex`). **[r]** is the planner's reasoning, checked against
the declarations it names, not compiled. The brief asked for BBS work that does not depend on
T-ett-geroch-engine-strict; that target and OQ-175 are untouched. No earlier entry is edited.*

### Outcome

- **§ 1. T-bbs-s6-stable stays planned [r].** The static chart gives the paper's `g″` as a
  relation (the static causality of `H_α` with its metric divided by `L > 1`), and that relation
  dominates `g₀` near the line. Two steps remain without a route:
  - membership of that `g″` in the class `𝒦` (DEC-270), which is a class axiom;
  - « `g′` dominates `g″` on `U` » (l.2436–2438). `g′` lives on `M*`, and the relational
    `Dominates` gives no uniform cone opening towards the line, so no fixed-slope `g″` is
    dominated by it.

  Not split.
- **§ 2. Admissible measures on a particle structure [r].** lean-causal already holds every
  piece:
  - the static measure lemmas, for any s-finite `ν` on `X`;
  - the transfer through a `ChartIso`;
  - the local-to-global gluing.

  So every T2, second countable, strongly causal particle structure at κ = −1 carries measures
  admissible in the past and in the future. Ready: T-bbs-s6-particle-measures
  (`GX/Lorentz/ParticleMeasures.lean`).
- **§ 3. `bbsprop:ghtime` [r].**
  - Levin's time function (`exists_timeFunction_of_secondCountable`) is not a Cauchy time
    function. Geroch's (i)⇒(ii) is one (`geroch_i_imp_ii`), with § 2's measures as its only
    non-local input.
  - « GH of record ⇒ lean-causal GH » is the engine's (T-bbs-s6-cbg-causal-inputs).
  - The engine-free half is planned: T-bbs-s6-ghtime-geroch (`GX/Lorentz/ParticleGeroch.lean`),
    on § 2. Its instance at the static diamond `M_c` is `bbsprop:ghtime` there, with
    lean-causal levels.
  - The row itself (T-bbs-s6-ghtime) needs one reading: levels of record or lean-causal levels.
    It is a question for the author.
- **§ 4. Cauchy-class neighbourhoods at every singular point [r].** The one hypothesis of
  `StaticParticleCauchy`'s general form, `hreg`, holds for the chart of
  `exists_particleStaticChart`. That chart is `φ ≫ lineStaticChart`, and its time is
  `regChart`'s angle. So every singular point of every particle structure has arbitrarily small
  open neighbourhoods `M` that are members of `cauchyExtensionTargets`, with the point on a
  Cauchy surface of record. Ready: T-bbs-s6-particle-cauchy-local. The regular points need a
  diamond about any centre of `ℝ × AdSHemi 2`, so that case is planned
  (T-bbs-s6-cauchy-local-regular).
- **§ 5. The diamond cleanup.** `sphDiamond α c` is `StaticGraph.staticDiamond apex 0 c`, and
  `lipschitzWith_sub_rad` is `lipschitzWith_diamondBound` at the apex. Both findings are from
  the audit of T-bbs-s6-gh-particle-domain. Ready: T-gx-static-diamond-dedup, one file, no
  statement changed.
- **§ 6. Not in reach, with reasons:**
  - `bbscor:splitting`: a global flow tangent to the lines;
  - `bbsrem:defined_cauchy_surfaces_smooth`: a smoothing;
  - § 7's `bbsdef:singular_spacetime_homeomorphic_neighborhood`: global slices homeomorphic to
    `S`, so after `bbscor:splitting`.

### 1. `bbslem:singstable`'s « if » and the static chart

**[p]** l.2433–2438: « On the other hand, using the local models around singular lines,
it is easy to construct an chronological Lorentzian metric $g''$ on a tubular neighborhood $U$
of the singular locus of $g_0$ (the fact that $g'$ is chronological implies that
the singular lines are not periodic). Actually, by reducing the tubular neighborhood $U$
and modyfing $g''$ therein, one can assume that
$g'$ dominates $g''$ on $U$. »

**[l]** `GX/BBS/StableCausality.lean` l.119–121:

> `def Dominates (g g' : Causal.Causality M) : Prop :=`
> `  ∀ x : M, ∀ W ∈ 𝓝 x, ∃ U : Opens M, x ∈ U ∧ (U : Set M) ⊆ W ∧`
> `    ∀ y z : M, g.le U y z → y ≠ z → g'.lt U y z`

**[r]** What the static chart gives:
- At a line point, `exists_particleStaticChart` (`GX/Lorentz/ParticleStaticCurves.lean` l.123)
  identifies `g₀` near `x` with `staticCausality H_α`.
- Put `g″_L := staticCausality` of `H_α` with its distance divided by `L > 1`, pulled back.
- For distinct `p ≤ q` in a diamond, `d ≤ Δt` and `Δt > 0`, so `d/L < Δt`. Hence `Dominates g₀
  g″_L` on the chart, by the chronological convexity of a static diamond
  (`StaticGraph.staticDomain_lt_iff`). `g″_L` is chronological on the chart because `t` is
  strictly increasing.

That is the first half of the sentence, a lemma-sized step. The second half is not:
- `g′` is any chronological Causality on `M*` with `Dominates (g₀|M*) g′`.
- At a regular point `y` near the line, `Dominates` gives a neighbourhood `U_y` on which `g₀`'s
  distinct causal pairs are `g′`-chronological. Nothing bounds how fast these neighbourhoods,
  or the cone opening they encode, shrink as `y` approaches the line.
- A fixed `L > 1` therefore need not be dominated by `g′` anywhere near the line. The paper's
  « modifying `g″` » is a pointwise choice of cone between `g₀`'s and `g′`'s. That needs a
  static causality whose slope varies with the point, which lean-causal does not have, and a
  quantitative form of domination, which DEC-259 (c)'s relational reading does not carry.
- The class reading adds membership of `g″` and of the glued `g₁` in `𝒦`. That is DEC-270's
  axiom, not a chart fact.
- lean-causal's `GluedCausality` (DEC-167) glues Causalities that agree on overlaps. `g″` and
  `g′` do not agree on `U ∩ M*`, so the gluing of l.2439–2440 is not an instance of it.

Recommendation: leave T-bbs-s6-stable planned. Its evidence now records these two obstacles. A
future route is a « cone-field » Causality (static, with slope a continuous function of the
point), which would also serve `bbsprop:ghtime`'s printed proof. That is a research line of its
own and is not proposed here.

### 2. Admissible measures on a particle structure

**[l]** `Causal/Model/MeasuresEAlpha.lean` l.30–37 (header):

> * **Every static `ℝ × X`** (`staticCausality X`, `X` a geodesic metric space):
>   `MinkowskiMeasure`'s reduction verbatim (`static_mesure_dieckmann_of`); the local form of
>   property 3. (`static_pos_past_inter`, `static_pos_future_inter`: `(J⁻(q) ∖ J⁻(p)) ∩ W` contains a
>   non-empty open set for every open `W ∋ q`); **null frontiers** by `ConeNull`'s vertical sections:
>   for `ν` any s-finite measure on `X`, the frontier of any `≪`-past or `≪`-future set, open or not,
>   is `dt ⊗ ν`-null (`static_prod_frontier_of_past`, `_of_future`); the class result
>   (`static_admissible_of_equiv`: `X` σ-compact, `ν` positive on open sets, every finite `μ` with
>   the null sets of `dt ⊗ ν` is admissible in the past and in the future); restriction to a causally

and l.284–289, `static_admissiblePastOn_restrict_of`, whose docstring reads: « a measure
absolutely continuous w.r.t. `dt ⊗ ν` and positive on non-empty open sets, restricted to a
causally convex open `V` on which it is finite, is admissible in the past on `V` ».

**[l]** `Causal/MeasureTransfer.lean` l.298–305 (`ChartIso.exists_admissiblePastOn`): from
`ChartIso C D e`, `C.CausallyArcConnected`, `C.StronglyCausal`, and model neighbourhoods
`D.CausallyConvexIn U' ⊤` carrying `D.AdmissiblePastOn U' μ`, it gives
`∃ U : Opens M, p ∈ U ∧ (U : Set M) ⊆ N ∧ U ≤ chartSource e ∧ C.CausallyConvexIn (U : Set M) ⊤ ∧
… ∃ ν : Measure M, C.AdmissiblePastOn U ν`.

**[l]** `Causal/MeasureLocal.lean` l.194–199 (`exists_admissiblePast_of_local`), under
`[R1Space M] [LindelofSpace M] [BorelSpace M]`: `(hac : C.CausallyArcConnected)`, `hloc` the
conclusion above at every `p`, and `(hK : ∀ p q : M, C.le ⊤ q p → C.Kminus ⊤ {q} ⊆ C.Kminus ⊤
{p})`, give `∃ μ : Measure M, C.AdmissiblePast μ`.

**[l]** `Causal/PushUp.lean` l.274 (`K_monotone`) gives `hK` from `C.IsCausal`, `C.PushUp`, a
BTZ set `S` and `Z^±` at every point. `GX/BBS/ChronalNeighbours.lean` l.310–311:
`IsParticleStructure.mem_Zminus_inter_Zplus (hA : A.IsParticleStructure) (hD :
D.toPrecausality = A.precausality) (x : M) : x ∈ D.Zminus ∩ D.Zplus`.

**[r]** The assembly, with `S = ∅` in `K_monotone` (its BTZ clauses vacuous):
- **(a) Model.** `X = SphHemiCone α` (singular points) or `AdSHemi 2` (regular points), each a
  locally compact metric geodesic space (`exists_staticChartIso`,
  `GX/Lorentz/ParticleGHLocal.lean` l.227), hence σ-compact once second countable.
  - For `ν`, the cheapest choice is a weighted sum of Dirac masses on a countable dense set. It
    is finite and positive on open sets. The null-frontier lemma asks only s-finiteness, so it
    does not need to see Lebesgue measure.
  - `μ = (dt ⊗ ν).toFinite` restricted to a small static diamond, which is causally convex
    (`StaticDomainCausal.staticDomain_causallyConvexIn`, `GX/Lorentz/StaticDomainCausal.lean`
    l.221).
- **(b) Transfer** at every point through `exists_staticChartIso`'s chart, by
  `ChartIso.exists_admissiblePastOn` / `…FutureOn` (l.298, l.339). They ask strong causality of
  `M`, which is the theorem's hypothesis.
- **(c) Gluing** by `exists_admissiblePast_of_local` / `exists_admissibleFuture_of_local`
  (l.194, l.267):
  - `hac` is `GX.SingularChartStructure.causallyArcConnected` (`GX/BBS/CauchyConvex.lean`
    l.120);
  - `hK` is `K_monotone` with `S = ∅`, `C.PushUp` from `pushUp_particle`
    (`GX/Lorentz/ParticleCausalLocal.lean` l.180), `C.IsCausal` from `StronglyCausal.isCausal`
    (`Causal/StrongCausality.lean` l.58, `T1`);
  - `R1Space` and `LindelofSpace` from T2 and second countability; `BorelSpace` by
    `borel M`.

The hypothesis « strongly causal » is the paper's own in ETT's `prop:mesure_admissible` (quoted in
MeasuresEAlpha's header: « Let $M$ be a strongly causal $\mass{\geq 0}$-manifold. Then $M$ carries
a measure $\mu_-$ admissible in the past and a measure $\mu_+$ admissible in the future. »). It
holds at every globally hyperbolic Tarentin member (`GloballyHyperbolic.stronglyCausal`). The
instance is the static diamond `M_c` (`diamondDomain_isGHParticle`,
`GX/Lorentz/StaticParticleDomain.lean` l.427). Unlike `E_0`'s BTZ lines (`mesure_unilaterale`),
particle lines put no obstruction on taking one measure for both directions. Whether one measure
does both is left to the closer and is not asked.

### 3. `bbsprop:ghtime`: Geroch's (i)⇒(ii) rather than the printed perturbation

**[p]** l.2479–2483 (the commented `%%` lines omitted): « Let $M$ be a singular AdS spacetime
without interaction and with singular » … « set reduced to massive particles. Assume that $M$ is
globally hyperbolic. Then $M$ admits a time function $T: M \to \RR$ such that every level
$T^{-1}(t)$ is a Cauchy surface. »

**[l]** `Causal/Geroch.lean` l.495–501:

> `theorem geroch_i_imp_ii [T2Space M] [FirstCountableTopology M] [BorelSpace M]`
> `    (hμp : C.AdmissibleFuture μp) (hμm : C.AdmissiblePast μm) (hT : C.Tarentin)`
> `    (hC : C.CausallyArcConnected) (hJm : ∀ p : M, C.Jminus ⊤ {p} ≠ {p})`
> `    (hJp : ∀ p : M, C.Jplus ⊤ {p} ≠ {p}) (hG : C.GloballyHyperbolic) :`
> `    ∃ T : M → ℝ, C.IsCauchyTimeFunction T ∧ ∀ x y, C.le ⊤ x y → x ≠ y → T x < T y :=`

and l.227–230, `IsCauchyTimeFunction.isCauchySurface`: the level `T ⁻¹' {0}` is a lean-causal
Cauchy surface under strict monotonicity, arc-connectedness, strong causality and `J^± ≠ {p}`.
Every level follows by shifting `T`, as `GX/BTZ/Spear.lean` l.2187–2191 already does.

**[l]** `Causal/LevinTimeFunction.lean` l.500–505: Levin's function is « monotone along `≤_M` and
strictly increasing on `x ≤ y`, `x ≠ y`. No measure is used. ». It has no limits at the ends of
inextensible curves, so it is not a Cauchy time function, and N42 § 5's « `bbsprop:ghtime` holds
at § 2's domain by Levin » holds only for the « time function » half.

**[r]** The printed proof perturbs `g₀` to a smooth `g′` (l.2511–2546). The κ-layer carries no
metric (DEC-262 (b)), and § 1 explains why a relational perturbation has no route. Geroch's
theorem applied to `g₀` directly needs, at a particle structure, these inputs:
- Tarentin (`tarentin_particle`);
- arc-connectedness (as in § 2);
- `J^±(p) ≠ {p}`. At a singular point, the line itself works: clause (v) of
  `exists_particleStaticChart` with the constant graph `g ≡ apex`, `c = 0 < 1`, a time-like
  curve of record. At a regular point, a time-like curve of `ũAdS₃` through `exists_isIso_adsCover`;
- the measures of § 2;
- lean-causal GH.

Only the last is not local. It is T-bbs-s6-cbg-causal-inputs (the engine). The rest is
T-bbs-s6-ghtime-geroch, planned on § 2.

The reading left: the paper's Cauchy surfaces are space-like (l.2451: « A space-like surface $S$
is a Cauchy surface if it is acausal and intersects every inextendible causal curve in $M$. »),
read as `IsCauchySurfaceFor` under DEC-269 (a). Geroch's levels are lean-causal Cauchy surfaces,
not smooth ones. The paper's own remark l.2470–2473 (« We defined Cauchy surfaces as smooth
objects for further requirements in this paper, » … « i.e. singular spacetimes admitting a
non-smooth Cauchy surface also admits a smooth one. ») concerns the existence of one smooth
surface, not the smoothness of every level. So `bbsprop:ghtime` with lean-causal levels is weaker
than printed. Whether that form is of record, with the smooth levels left to
`bbsrem:defined_cauchy_surfaces_smooth`, is the author's (T-bbs-s6-ghtime, needs-ruling). The
instance at `M_c` makes the question concrete. There `t/(c − rad)` is an explicit Cauchy time
function whose levels `t = λ(c − rad)`, `|λ| < 1`, are 1-Lipschitz graphs with a cone point at the
apex. A past-inextensible causal curve keeps `c − rad − t` bounded below, so it reaches the lower
boundary away from the rim. These levels are `C¹` space-like off the line, but they are not
`adsSlice`s, so their record clause is a new lemma.

### 4. `hreg` at every singular point

**[l]** `GX/Lorentz/StaticParticleCauchy.lean` l.71–73 (SCOPE (c)):

> * **(c) `hreg` in § 2** is a hypothesis of the general form only; at the vertex of `e(𝔢(L))` it is
>   proved (`exists_mem_regChart_source`, `isIso_regChart`, `regChart_apply`). At a singular point of
>   an arbitrary particle structure (`exists_particleStaticChart`) it is not supplied here.

and l.231–234, its form: `∀ y ∈ e.source, y ∉ A.sing → ∃ Γ : OpenPartialHomeomorph N (AdSCover
2), A.IsIso adsCoverStructure Γ ∧ y ∈ Γ.source ∧ ∀ z ∈ Γ.source, z ∈ e.source → (Γ z).angle =
(e z).1`.

**[l]** `GX/Lorentz/ParticleStaticCurves.lean` l.158–165: the chart is
`set ls := P.lineStaticChart h hT`, `set W := P.lineWin h hT (φ x) (Real.pi / 4)`,
`set e := (φ.trans ls).restrOpen s hs`, with `φ` the vertex reading of `x` and
`s = (φ.source ∩ φ ⁻¹' W) ∩ interior N`.

**[r]** For a regular `y ∈ e.source`:
- `φ y` is a regular point of `ls.source`, by clause (iii) and the model's `hsing`.
- `exists_mem_regChart_source` (`GX/Lorentz/LineStaticDevRel.lean` l.513) gives a sector chart
  `Γ₀ = P.regChart …` with `φ y ∈ Γ₀.source`.
- `Γ := φ ≫ Γ₀`, restricted to `φ.source`, is an `IsIso` onto `ũAdS₃` (`IsIso.trans`,
  `GX/BBS/SingularLines.lean` l.1195, with `isIso_regChart` and `φ`'s own `IsIso`).
- `(Γ z).angle = (ls (φ z)).1 = (e z).1` by `regChart_apply` (`GX/Lorentz/LineStaticCausal.lean`
  l.694–696). No time shift is needed: `e x = (0, apex)` holds because `ls` sends `Susp.O` to
  `(0, apex)`.

That is exactly the proof at the vertex (StaticParticleCauchy l.387–397), composed with `φ`. So
`exists_particleStaticChart` gains a clause (vii), `hreg`. Then:
- `exists_sphDiamond_subset` (StaticParticleDomain l.298) puts a small `D_c` inside `e.target`;
- `diamondDomain_cauchyExtensionTargets` (StaticParticleCauchy l.298) applies;
- `x ∈ T ∩ B.sing` follows from `e x = (0, apex)` and clause (iii).

**Statement of record proposed** (DEC-213, generalisation): for `A.IsParticleStructure` at
κ = −1, `x ∈ A.sing` and `N ∈ 𝓝 x`, there are an open `M' ⊆ N` with `x ∈ M'` and `T ⊆ M'` with
`x ∈ T ∩ B.sing` such that, for every Causality `C'` of record, `(M', B, D)` lies in
`cauchyExtensionTargets` and `B.IsCauchySurfaceFor D T`, where `B = A.restrictOpens M'` and
`D = (C'.restrict M').toSubtype`.
- `diamondDomain_isGHParticle` carries `[T2Space N] [SecondCountableTopology N]` as section
  variables (StaticParticleDomain l.418). The closer may keep them.
- Deriving both on `M_c` from the homeomorphism onto `D_c ⊆ ℝ × H_α` would drop them. That is
  preferred if cheap, since a particle structure need not be Hausdorff.

The regular points (T-bbs-s6-cauchy-local-regular, planned):
- The regular chart of `exists_staticChartIso` is `ψ ≫ adsStaticHomeo` into `ℝ × AdSHemi 2`,
  whose time is the angle (`adsStaticHomeo_apply`, `GX/BBS/AdSCoverStatic.lean` l.271–272), so
  `hreg` there is `Γ = ψ`.
- The point is not at the pole, and the round hemisphere's isometries fix the pole. So the
  diamond must be `StaticGraph.staticDiamond a t₀ r` about an arbitrary `(t₀, a)`, and the
  diamond lemmas of StaticParticleDomain §§ 3–4 must hold for any metric geodesic `X` whose
  small closed balls are compact.
- That is a generalisation of § 5's file, hence planned after it.

Together the two give a fundamental system of Cauchy-class neighbourhoods at every point, which
is local global hyperbolicity of record.

### 5. The diamond cleanup

**[l]** `lean-gx/campaign/T-bbs-s6-gh-particle-domain/AUDIT-1.json`, second finding: « Redundancy
within the wave: sphDiamond α c = GX.StaticGraph.staticDiamond apex 0 c (proved by the audit
probe). There is no name clash. SphHemiCone.lipschitzWith_sub_rad is lipschitzWith_timeBound
shifted by a constant (or StaticGraph's lipschitzWith_diamondBound at a = apex). »

**[r]** `SphHemiCone.rad x` is `dist apex x` (`GX/Lorentz/SphericalCone.lean` l.331), so
`lipschitzWith_sub_rad c` is `StaticGraph.lipschitzWith_diamondBound apex c`
(`GX/Lorentz/StaticGraph.lean` l.99) up to unfolding `rad`.
- `staticDiamond apex 0 c` is `staticDomain (c − d) (c − d)` with the same bounds (l.107–109,
  `r − t₀ = t₀ + r = c`). So defining `sphDiamond α c := StaticGraph.staticDiamond apex 0 c`
  keeps `mem_sphDiamond` true by `mem_staticDiamond` and `sub_zero`.
- StaticParticleDomain imports `GX.Lorentz.StaticDomainCausal`, as StaticGraph does, so
  importing StaticGraph adds no cycle.
- No statement changes, and StaticParticleCauchy and ClosureEdgeless build unchanged.

The checklist wording (third finding of the same audit) goes with it. The cleanup touches one
file, so it can share a wave with § 4's target if that target uses `sphDiamond` only through its
lemmas.

### 6. What stays global

- **`bbscor:splitting`.**
  - **[p]** l.2562–2565: « Consider also a future oriented time-like vector field $Y$ on a
    tubular neighborhood $U$ of the singular locus: using a partition of unity as in the proof
    of Lemma~\ref{le.singstable}, we can construct a smooth time-like vector field $Z = aY + bX$
    on $M$ tangent to the singular lines. »
  - **[l]** `Causal/Splitting.lean` l.131 `structure IsCausalFlow (φ : Flow ℝ M)`, the input of
    `IsCausalFlow.exists_isCauchySplitting` (l.306).
  - **[r]** The static charts give local flows tangent to the lines (time translation), but not
    a global flow. Gluing flows needs the partition of unity of vector fields, and the κ-layer
    has no tangent bundle. Not in reach.
- **`bbsrem:defined_cauchy_surfaces_smooth`.** A smoothing of a lean-causal Cauchy surface into
  one of record. No smoothing exists in the hub. Not in reach.
- **§ 7, `bbsdef:singular_spacetime_homeomorphic_neighborhood`.**
  - **[p]** l.3020–3025: « Let $M$ be a singular spacetime homeomorphic to $S\times\mathbb R$
    and let $p\in M$. A neighborhood $U$ of $p$ is said to be {\bf cylindrical} if » … « there
    are two disjoint closed spacelike slices $S_-, S_+$ homeomorphic to $S$ ».
  - **[r]** The static chart gives the local cylinder `{|t| < a, rad < r}`, `a < r`, whose lids
    `∂U ∩ I^±(p)` are the space-like disks `t = ±a`. The slices `S_±` must be global and
    homeomorphic to `S`, so the definition is about `M ≈ S × ℝ`, which is `bbscor:splitting`.
    Not in reach. It becomes a candidate when T-bbs-s6-cauchy-local-regular and a splitting
    exist.
- **T-bbs-s6-static-maximal**: unchanged (N42 § 5).

### What would settle this entry

- **§ 1:** a relational proof of « `g′` dominates a modified `g″` near the line » from
  `Dominates (g₀|M*) g′` alone would refute the obstacle. A counterexample is the expected
  outcome: a `g′` on `M*` whose domination neighbourhoods shrink faster than any fixed-slope
  static cone near the line.
- **§ 2:** a compiled `ParticleMeasures.lean`, with `∃ μ, C.AdmissiblePast μ` and
  `∃ μ, C.AdmissibleFuture μ` for every strongly causal T2 second countable particle structure,
  and the instance at `M_c`. *Refuted* if `K_monotone`'s `Z^±` clauses fail at a line point,
  which `mem_Zminus_inter_Zplus` excludes.
- **§ 3:** `ParticleGeroch.lean`: a strict Cauchy time function for every lean-causal GH particle
  structure, every level a lean-causal Cauchy surface, and `bbsprop:ghtime` at `M_c`. Then the
  author's answer on the levels.
- **§ 4:** `ParticleCauchyLocal.lean`, with Cauchy-class neighbourhoods inside every
  neighbourhood of every singular point. *Refuted* only if `φ ≫ regChart` is not an `IsIso`,
  against `IsIso.trans`.
- **§ 5:** `lake build GX` green with `sphDiamond` defined through `staticDiamond` and
  `lipschitzWith_sub_rad` gone.

## N44 (2026-12-05) — after `ParticleGeroch` and `CauchyLocalRegular`: the chart-diamond cleanup, with one hypothesis to weaken so that no strict statement is lost; § 7's first lemma, `bbslem:spacetime_particle_corresponding_singular`, is engine-free: `M(S)` is conformally the static spacetime `ℝ × S` over the hyperbolic cone surface, its Fuchsian chart into the static model `ℝ × H_α` is an exact law-of-cosines identity, and its global hyperbolicity is lean-causal's static theorem for a proper `S`; the definitions of record of § 6.4 gain an instance with a particle; what else is open waits on the author or has no route

*The planner's entry (plan of 2026-12-05, BBS, thirty-seventh), for the new targets
T-gx-chart-diamond-dedup and T-bbs-s7-hyp-cone (ready), T-bbs-s6-gh-record-instances (ready,
master), T-bbs-s7-fuchsian-chart and T-bbs-s7-fuchsian-spacetime (planned), and the refined
T-bbs-s6-uniqueness-remark and T-bbs-s6-static-maximal. **[l]** quotes a strict declaration of
lean-gx at the hub's `HEAD` f1e6c100, or of lean-causal at lean-gx's pin (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line; **[p]** quotes the paper
(`papers/bbs/legacy/labeled/colI_v1.tex`). **[r]** is the planner's reasoning, checked against
the declarations it names, not compiled. The brief asked for BBS work that does not depend on
T-ett-geroch-engine-strict, T-bbs-s6-ghtime or OQ-175; those three are untouched. No earlier
entry is edited.*

### Outcome

- **§ 1. The chart-diamond cleanup [r].** `CauchyLocalRegular` §§ 1–2 generalise
  `StaticParticleDomain` §§ 3–4 and `StaticParticleCauchy` § 2, as its audit found. The strict
  singular-case lemmas allow `c = π/2`, where `closedBall apex (π/2)` is all of `H_α` and is not
  compact. So the general lemmas must take the superlevel form of compactness, not
  `IsCompact (closedBall a r)`, or the strict statements cannot be re-derived as instances
  without weakening them. The general lemmas must also move up the import chain, because
  `CauchyLocalRegular` imports `StaticParticleCauchy` through `ParticleCauchyLocal`. Ready:
  T-gx-chart-diamond-dedup, exclusive in lean-gx.
- **§ 2. The definitions of record of § 6.4 [r].** `bbsdef:singular_ads_spacetime_globally`,
  `bbsdef:space_like_surface_cauchy_surface` and `bbsrem:ghnongh` are closed and marked
  (DEC-269 (a), DEC-271). Nothing is left to close. Their curated instances are those of the
  flat sheet at κ = 0. Since T-bbs-s6-gh-particle-record, the definition of record has an
  instance at κ = −1 with a singular point on the Cauchy surface. Ready:
  T-bbs-s6-gh-record-instances (master, curation only).
- **§ 3. `bbslem:spacetime_particle_corresponding_singular` [r].**
  - `h = −dt² + cos²t μ = cos²t (−ds² + μ)` with `tan t = sinh s`. So `M(S)` is conformal to the
    static spacetime `ℝ × S` over the hyperbolic cone surface `(S, μ)`. Its causality is
    lean-causal's `staticCausality S`, which is globally hyperbolic as soon as `S` is proper,
    with no engine.
  - At the cone point, the chart into the static model of the particle (`ℝ × H_α`, conformal
    to AdS over the round hemisphere) is an explicit rotation-equivariant map. It is a causal
    isomorphism by an exact identity between the hyperbolic and the spherical laws of cosines.
  - What is missing is the hyperbolic cone `HypPlaneCone α` as a metric space. Ready:
    T-bbs-s7-hyp-cone. Planned on it: T-bbs-s7-fuchsian-chart, then T-bbs-s7-fuchsian-spacetime
    (the lemma).
- **§ 4. The surgery and `bbsrem:uniqueness_maximal_globally_hyperbolic` [r].** These are not in
  reach. The Fuchsian chart of § 3 is also the paper's normal evolution `n_t` at a point of the
  ray of `e(Σ)` (l.2856–2858), so the isometry `F` of l.2896–2902 is factorised through it. But
  the neighbourhood `Ω_ε` (l.2878–2895) is asserted, not built, and the non-uniqueness needs two
  non-isomorphic maximal extensions, which waits on bbsprop:extension2's assembly and hence on
  the engine.
- **§ 5. Not in reach, unchanged, with reasons.** These are T-bbs-s6-static-maximal (§ 5
  below), § 3.7's wedge charts, T-bbs-s6-stable, bbscor:splitting and
  bbsrem:defined_cauchy_surfaces_smooth. No ledger row's `blocked_on` names a file that now
  exists as the missing piece. The files it names are prerequisites, cited as built.

### 1. The chart-diamond cleanup

**[l]** `GX/Lorentz/StaticParticleDomain.lean` l.377–380 (`diamondDomain_causal`):

> `theorem diamondDomain_causal {C' : Causal.Causality N}`
> `    (he : Causal.ChartIso C' (Causal.staticCausality (SphHemiCone α)) e) {c : ℝ}`
> `    (hc : c ≤ Real.pi / 2) (hD : (sphDiamond α c : Set (ℝ × SphHemiCone α)) ⊆ e.target) :`

and `GX/Lorentz/CauchyLocalRegular.lean` l.208–212 (`chartDiamond_causal`):

> `theorem chartDiamond_causal {C' : Causal.Causality N}`
> `    (he : Causal.ChartIso C' (Causal.staticCausality X) e) {a : X} {r : ℝ}`
> `    (hK : IsCompact (closedBall a r))`
> `    (hD : (StaticGraph.staticDiamond a 0 r : Set (ℝ × X)) ⊆ e.target) :`

**[l]** `GX/Lorentz/SphericalCone.lean` l.382: `theorem isCompact_closedBall_apex [Fact (0 < α)]
{R : ℝ} (hR : R < π / 2)`. This is strict: the radius `π/2` is excluded, since `σ < π/2`.

**[l]** `GX/Lorentz/CauchyLocalRegular.lean` l.117–118: `isCompact_superlevel_diamondBound (hK :
IsCompact (closedBall a r)) {c : ℝ} (hc : 0 < c) : IsCompact {x : X | c ≤ r - dist a x}`. This is
the only use of `hK` that the audit's reading of § 2 shows. `StaticParticleDomain` l.277–278
(`SphHemiCone.isCompact_superlevel_sub_rad`, `c ≤ π/2`, `0 < c'`) gives the same superlevel sets
at `c = π/2`. `StaticDomainCausal` already takes superlevel compactness as its hypothesis
(l.373, l.386–387: `fun _ hc => …isCompact_superlevel…`).

**[r]** Re-deriving `diamondDomain_causal` at `c = π/2` from `chartDiamond_causal` would need
`IsCompact (closedBall apex (π/2))`, which is false. So the cleanup does two things:
- It states the general §§ 1–2 lemmas under `hK' : ∀ c' > 0, IsCompact {x | c' ≤ r − d(a, x)}`.
  That is a strengthening of the general lemmas. The `closedBall` form is kept as a one-line
  corollary through `isCompact_superlevel_diamondBound`, so `CauchyLocalRegular` § 4 is
  unchanged.
- It derives the strict `sphDiamond` / `diamondDomain` lemmas as instances at `X = SphHemiCone α`,
  `a = apex`, `r = c`, `hK'` from `isCompact_superlevel_sub_rad`.

Placement. `CauchyLocalRegular` imports `ParticleCauchyLocal`, which imports
`StaticParticleCauchy`, which imports `StaticParticleDomain`. The general lemmas therefore move
into the strict files they generalise:
- § 1 (the diamond about any centre) and the causal, connectedness and T2/countability lemmas of
  § 2 go into `StaticParticleDomain` §§ 3–4.
- The slice lemmas, `chartDiamond_isCauchySurfaceFor` and `chartDiamond_cauchyExtensionTargets`
  go into `StaticParticleCauchy` § 2, under the same names.

`CauchyLocalRegular` keeps §§ 3–5. The strict names that other files use stay, with unchanged
statements, as instances or abbreviations: `sphDiamond`, `diamondDomain`, `diamondSlice`,
`exists_sphDiamond_subset`, `zero_apex_mem_sphDiamond`, `diamondDomain_*`. The users are
`ClosureEdgeless` (l.417–499), `ParticleCauchyLocal` (l.89–105), `ParticleMeasures`,
`ParticleGeroch` and `StaticParticleCauchy` § 3.

### 2. The definitions of record of § 6.4 have an instance with a particle

**[l]** `papers/bbs/certificate/curation.toml`, row `bbsdef:singular_ads_spacetime_globally`:
`decls = [ …, "GX.sheetStructure_isGloballyHyperbolic", "GX.sheetStructure_isGloballyHyperbolicFor"]`,
with the note « instance the slice of the flat sheet, a non-instance ». The flat sheet is κ = 0.

**[l]** `GX/Lorentz/StaticParticleCauchy.lean` l.425 (`exists_staticParticleCauchy_instance`): for
the elliptic circle of cone angle `π`, `x ∈ T ∩ ((…kSuspStructure (-1)).restrictOpens M).sing ∧
cauchyExtensionTargets M … ∧ (…).IsCauchySurfaceFor (…) T`. `GX/Lorentz/CauchyLocalRegular.lean`
l.546: `hasBasis_cauchyLocal`.

**[r]** `IsCauchySurfaceFor` at κ = −1 with a singular point gives `IsGloballyHyperbolicFor` at
by definition (`GX/BBS/CauchySurface.lean` l.105: `def IsGloballyHyperbolicFor (C : Causal.Causality M) : Prop := ∃ S, A.IsCauchySurfaceFor C S`). So the marked definitions are
inhabited where the paper uses them: a singular **AdS** spacetime with a particle crossing the
Cauchy surface. The rows stay closed and marked. Adding the instance declarations is curation, so
a master target with no Lean.

### 3. `M(S)` is the static spacetime over the hyperbolic cone surface

**[p]** l.2791–2794: « Let $S$ be a hyperbolic surface with one cone point $p$ of angle
$\theta$.   Denote by $\mu$ the corresponding » … « singular hyperbolic metric on $S$. »;
l.2796–2799: « Let us consider the Lorentzian metric on $S\times (-\pi/2,\pi/2)$ given by » …
« h= -{\rm d}t^2\ + \cos^2t \ \mu »; l.2803–2807: « $M(S)$ is an $AdS$ spacetime with a particle
corresponding to the singular line $\{p\}\times(-\pi/2,\pi/2)$.  The corresponding cone angle is
$\theta$. Level surfaces $S\times\{t\}$ are orthogonal to the singular locus. »; l.2817:
« F:S\times (-\pi/2,\pi/2)\ni(x,t)\mapsto \cos t x +\sin t n\in AdS_3\,. »

**[l]** lean-causal `Causal/Static.lean` l.873: `theorem globallyHyperbolic [ProperSpace X] :
(staticCausality X).GloballyHyperbolic`. `GX/Lorentz/SphericalCone.lean` l.693:
`isCauchySurfaceOn_staticDomain_timeBound` (the slice `t = 0` is a Cauchy surface of
`{|t| < π/2 − d(apex, x)}` in `ℝ × H_α`). `GX/Hyperbolic/Plane.lean` l.470: `def hypDist (z w :
PoincareDisc) : ℝ := dist (toUHP z) (toUHP w)`, with mathlib's `UpperHalfPlane.cosh_dist`
(used at l.478). `GX/Hyperbolic/Plane.lean` l.2968: `exists_hypGeodesic`.

**[r]** The conformal reading.
- With `tan t = sinh s` (`s ∈ ℝ`, `cos t = 1/cosh s`, `dt = cos t ds`):
  `h = cos²t (−ds² + μ)`.
- Causality is conformally invariant, so the causal structure of `M(S)` is that of the static
  `ℝ × S` over the metric space `(S, d_μ)`, which is lean-causal's `staticCausality S`.
- If `S` is complete, it is proper (a complete locally compact length space, by Hopf–Rinow; the
  hub has this for `(G, X)`-surfaces, `GX/Hyperbolic/Plane.lean`'s
  `IsHyperbolicMetric.completeSpace_iff`). Then `M(S)` is globally hyperbolic by `Static.lean`
  l.873, with no Geroch engine. Every level `{s} × S` is a lean-causal Cauchy surface.
- So `M(S)` is the first **global** member of the Cauchy class with a particle, with a compact
  Cauchy surface when `S` is closed. Every member so far (static diamonds, local
  neighbourhoods) has been a small domain.

**[r]** The chart at the cone point. In `ℝ^{2,2}`, take `p = (1, 0, 0)`, `n = (0, 1, 0)` and
`x = (cosh r, 0, sinh r e^{iφ})` at distance `r` from `p` on the plane `S = n^⊥`.
- Then `F(x, t) = (cos t cosh r, sin t, cos t sinh r e^{iφ})`.
- In the static coordinates `(τ, R, φ)` of AdS, `P = (cosh R cos τ, cosh R sin τ, sinh R e^{iφ})`,
  and in their conformal form `tan σ = sinh R`, this reads:
  - `tan τ = sinh s / cosh r`,
  - `tan σ = sinh r / cosh s`,
  - `φ` unchanged.
- The map `Ψ : (s, (r, φ)) ↦ (τ, (σ, φ))` commutes with the rotations, so it is defined on the
  cones of every angle `α`. On the cone the angle `φ ∈ ℝ/αℤ` enters both laws only through
  `min(δ, π)`.

Exactness of the causal relation. For two points:
- `⟨P₁, P₂⟩ = −cosh d_hyp / (cosh s₁ cosh s₂) − tanh s₁ tanh s₂`, so `⟨P₁, P₂⟩ ≥ −1` iff
  `cosh d_hyp ≤ cosh(s₂ − s₁)`, iff `d_hyp ≤ |s₂ − s₁|`.
- `⟨P₁, P₂⟩ = (−cos Δτ + sin σ₁ sin σ₂ cos δ)/(cos σ₁ cos σ₂)`, so `⟨P₁, P₂⟩ ≥ −1` iff
  `cos Δτ ≤ cos d_sph`. With `|Δτ| < π` on the domain `{|τ| < π/2 − σ}` and `d_sph ≤ π`, that is
  iff `d_sph ≤ |Δτ|`.

So `d_hyp ≤ |Δs| ⟺ d_sph ≤ |Δτ|`, with the cosine of `min(δ, π)` on both sides. Across
`δ ≥ π` both laws give the sum of the radii.
- The time orientation is kept: `∂_s(sinh s / cosh r) = cosh s / cosh r ≥ |sinh s| sinh r /
  cosh² r = |∂_r(sinh s / cosh r)|`, so `τ` increases along `staticLe` pairs.
- `Ψ` is therefore a causal isomorphism `staticCausality (HypPlaneCone α) ≅ (staticCausality
  (SphHemiCone α)).restrict {|τ| < π/2 − σ}`. The target domain is exactly the one of
  `isCauchySurfaceOn_staticDomain_timeBound`, and `{s = 0}` goes to `{τ = 0}`.
- At `α = 2π`, composed with `sphHemiConeTwoPiIso` (SphericalCone l.805) and `adsStaticHomeo`
  (`GX/BBS/AdSCoverStatic.lean` l.263), it is the paper's `F` onto `adsStaticDomain`
  (`GX/Lorentz/StaticDomainCauchy.lean` l.518, « the domain of dependence of the slice
  `θ = 0` »).

The κ-structure of `M(S)`. Its charts are:
- at a regular point, `F ∘ (id × ψ)` for an isometric chart `ψ` of `S` into `ℍ²`;
- at `(s, p)`, `lineStaticChart⁻¹ ∘ Ψ_θ ∘ (id × ψ_p)`, for `ψ_p` an isometric chart of a
  neighbourhood of `p` onto a ball of the cone `HypPlaneCone θ`, and `exists_particleStaticChart`'s
  chart of `e(𝔢(L))` with `L` elliptic of angle `θ`.

The compatibility on overlaps is the `regChart` computation of N43 § 4 read through `Ψ`. That is
the part with no written route yet, hence planned and not ready.

What is missing first is the metric space `HypPlaneCone α`: polar coordinates `(r, φ)`, `r ≥ 0`,
`φ ∈ ℝ/αℤ`, `cosh d = cosh r₁ cosh r₂ − sinh r₁ sinh r₂ cos(min(δ, π))`, the directions of `r = 0`
identified.
- No hyperbolic cone exists in the hub. `GX/Singular/Quotient.lean`'s `ConePoint` is flat,
  `SphHemiCone` is spherical, and `GX.HypCone` (`GX/BBS/HSFutPast.lean` l.207) is an unrelated
  predicate on `𝕄`, so the name is taken.
- `SphericalCone.lean` (815 lines, one dispatch) is the template. Its triangle inequality unfolds
  two sectors onto the sphere. Here they unfold onto `ℍ²`, where mathlib's `UpperHalfPlane`
  metric (`cosh_dist`) supplies the triangle inequality.
- The factorised alternative is one cone `KCone κ α` over the three laws of cosines, with
  `ConePoint` and `SphHemiCone` its cases κ = 0 and κ = 1. That would refactor two strict files,
  so it is left as a later cleanup.

Readings for the lemma's target (T-bbs-s7-fuchsian-spacetime). All of them are free or delegable
under DEC-213, and they are proposed, not taken:
- **(a)** S any complete hyperbolic cone surface, with any discrete set of cone points and any
  angles (generalisation). The printed « one cone point » is a corollary.
- **(b)** The time `s ∈ ℝ` in place of `t ∈ (−π/2, π/2)`, a homeomorphism (`t = gd s`).
- **(c)** « Level surfaces orthogonal to the singular locus ». The κ-layer carries no metric
  (DEC-262 (b)), so the clause is read as: each level `{s} × S` is a space-like surface of record
  through the line, a Cauchy surface of record, and in the static chart at a line point the
  image of `{s = s₀}` is the graph `τ = arctan(sinh s₀ / cosh r)`, symmetric under the rotations
  about the line. Orthogonality in the smooth sense is that symmetry. A reading of this kind is
  the master's to take as a delegated ruling or leave.

### 4. The surgery and the non-uniqueness remark

**[p]** l.2856–2858: « The past normal evolution $n_t:D_\epsilon\rightarrow e(\Sigma)$ is
well-defined for $t\leq\epsilon$. »; l.2878–2880: « Notice that the interaction point is in the
closure of $U_\epsilon$. It is possible to contruct a neighborhood $\Omega_\epsilon$ of the
interaction point $p_0$ such that ».

**[r]**
- At `p_ε` on the ray `r` of `e(Σ)`, off the vertex, `exists_particleStaticChart`
  (`GX/Lorentz/ParticleStaticCurves.lean` l.131) gives the static chart. The normal evolution of
  the disk `D_ε` orthogonal to `r` is `Ψ` centred at `p_ε`. So `U_ε`, `Δ_ε` and the isometry `F`
  of l.2896–2902 are compositions of two static charts with `Ψ`.
- `Ω_ε` is asserted with no construction. It needs a foliation by achronal disks near the
  vertex, where no static chart exists. Its route is the research step after `M(S)`.
- `bbsrem:uniqueness_maximal_globally_hyperbolic`'s first claim needs two non-isomorphic maximal
  extensions of a common initial datum: `M(S)` and the surgered `M̂`, each extended maximally.
  That waits on bbsprop:extension2's assembly (T-bbs-s6-extension2), hence on the engine, and on
  an isomorphism invariant (the number of interactions).
- T-bbs-s6-uniqueness-remark stays planned. It gains a dependency on
  T-bbs-s7-fuchsian-spacetime.

### 5. The rest, re-examined

- **T-bbs-s6-static-maximal.** § 3's `Ψ` at `α = 2π` identifies `adsStaticDomain` with the
  static `ℝ × ℍ²`. That is a clean model for step (2), but step (2) is MGHD uniqueness for a
  regular target with Cauchy surface `ℍ²`. Without bbscor:splitting (no global flow, N43 § 6)
  the target's simple connectivity is not available, and the other route is Sbierski's interface
  (K), which is the engine's. Not in reach. Its evidence is refined.
- **§ 3.7 (T-bbs-ads-wedge-chart).** The chart at a point of a space-like line has no route
  (N30 § 4). The static chart is for time-like lines, so it does not help. Unchanged.
- **T-bbs-s6-stable.** This needs the cone-field Causality of N43 § 1. Unchanged.
  `bbscor:splitting` and `bbsrem:defined_cauchy_surfaces_smooth`: unchanged (N43 § 6).
- **Ledger rows.** Every open row of `papers/bbs/ledger/ledger.json` whose `blocked_on` names a
  Lean file names it as a built prerequisite. Examples are bbsrem:open_domain_intersection_future
  (AdSBTZQuotient, AdSBTZTopology, AdSBTZFundamental), bbsrem:kind_singularity_appears_several
  (KStructureQuotient, KStructureGlue, AdSTachyonGlue) and bbsprop:extension2 (CauchyClass,
  ParticleCausalLocal, ParticleGHLocal, and GerochEquiv in lean-causal's scaffold). None is
  unblocked by a file built since N43.

What remains of § 6 waits on the author:
- T-ett-geroch-engine-strict: who graduates the engine. Behind it sit
  T-gx-causal-pin-bump-geroch, T-bbs-s6-cauchy-sc-assembly, T-bbs-s6-cbg-causal-inputs,
  T-bbs-s6-extension2 and T-bbs-s6-uniqueness-remark's second half.
- T-bbs-s6-ghtime: the levels of `bbsprop:ghtime`.
- OQ-175: bbsrem:stablecausal and the « Therefore » of bbslem:singstable.

Outside these, the engine-free BBS work is § 1's cleanup, § 2's curation and § 3's three steps.

### What would settle this entry

- **§ 1:** `lake build GX` green, with the strict `diamondDomain_*` and `sphDiamond` lemmas
  derived from the general `chartDiamond_*` ones, no strict statement changed, and
  `CauchyLocalRegular` without §§ 1–2. *Refuted* if a general lemma's proof uses a closed ball of
  radius `r` itself, not only superlevel sets at positive levels. In that case `c = π/2` must be
  kept as a separate case.
- **§ 2:** the two rows' curated decls including `GX.exists_staticParticleCauchy_instance`, the
  ledger rebuilt, the badges unchanged.
- **§ 3:**
  - `HypPlaneCone.lean`: a geodesic proper metric space, isometric to `ℍ²` at `2π`;
  - then `Ψ` compiled as a causal isomorphism. *Refuted* if `d_hyp ≤ |Δs|` and `d_sph ≤ |Δτ|`
    differ at a pair across the apex, which both laws' `min(δ, π)` excludes;
  - then `M(S)` a particle structure with `staticCausality S` as a Causality of record.
- **§ 4:** a construction of `Ω_ε`, or a reason it fails near the vertex.

## N45 (2026-12-05) — after `HypPlaneCone` and `FuchsianChart`: the route to `bbslem:spacetime_particle_corresponding_singular` under DEC-288; a hyperbolic cone surface of record is a singular `(G_n, S_n)`-structure, `G_n` the stabiliser of the normal `n` in `G₋₁` and `S_n = n^⊥ ∩ AdS₃`, so that the charts of `M(S)` are the normal evolution `F` itself and their changes are linear; the cone points cross into `e(𝔢(L))` through `Ψ_θ`, a time rotation and the line static chart; the Causality of record is `staticCausality S` by agreement on a basis; the hub has elliptic circles of cone angle `π` and `3π` only; « complete » needs a geodesic metric for `staticCausality S` to exist

*The planner's entry (plan of 2026-12-05, BBS, thirty-eighth), for the new targets
T-bbs-elliptic-every-angle and T-bbs-s7-cone-surface (ready), T-bbs-s7-fuchsian-kstructure,
T-bbs-s7-fuchsian-particle, T-bbs-s7-fuchsian-causality and T-bbs-s7-fuchsian-levels (planned),
and the refined T-bbs-s7-fuchsian-spacetime (the label, needs-ruling). **[l]** quotes a strict
declaration of lean-gx at the hub's `HEAD` 6762c764, or of lean-causal at lean-gx's pin (read in
`lean-gx/.lake/packages/Causal/lean-causal/`), with file and line; **[p]** quotes the paper
(`papers/bbs/legacy/labeled/colI_v1.tex`); **[d]** quotes `registers/DECISIONS.md`. **[r]** is the
planner's reasoning, checked against the declarations it names, not compiled.
T-ett-geroch-engine-strict, T-bbs-s6-ghtime and OQ-175 are untouched. No earlier entry is
edited.*

### Outcome

- **§ 1. The cone-surface layer [r].** Of the two options of the brief, an atlas with changes in
  `PSL₂ℝ` and a metric space locally isometric to cones, the one of record is an atlas, and the
  metric is a separate compatible datum (the hub's DEC-84 precedent). The model is not `ℍ²` in
  the upper half-plane but the plane `S_n = n^⊥ ∩ AdS₃ ⊆ ℝ^{2,2}` of FuchsianChart, and the
  group is the stabiliser `G_n` of `n` in `kGroup (-1) 2`. A cone point is the same pattern as
  `IsSingLinePointVia`: an `IsIso` onto a neighbourhood of the apex of `HypPlaneCone α`, which
  carries its own structure of sector charts. Orientation is forced: `kGroup` has determinant 1.
  Ready: T-bbs-s7-cone-surface.
- **§ 2. `M(S)` as a singular κ-structure [r].** The charts are `F ∘ (id × e)`. Since
  `F(s, g x) = g F(s, x)` for `g ∈ G_n`, compatibility is one line, and `F` is a homeomorphism of
  `ℝ × S_n` onto `{P ∈ AdS₃ : |P_t| < 1}` with an explicit inverse. Planned:
  T-bbs-s7-fuchsian-kstructure.
- **§ 3. The cone points [r].** The line static chart covers only a neighbourhood of the vertex,
  so `(s₀, p)` needs a time rotation (`adsRotLift`). The overlap computation is that `Ψ` commutes
  with the sector maps of both cones, together with `isIso_regChart` and
  `adsCoverMap_fuchsAdSChart`. Every cone angle `θ > 0` needs an elliptic circle of cone angle
  `θ`, which the hub does not have. Ready: T-bbs-elliptic-every-angle. Planned:
  T-bbs-s7-fuchsian-particle.
- **§ 4. The Causality of record [r].** The Causality of record is `staticCausality S`. This
  follows from `eq_of_agree_on_basis` (both sides are absolutely minimal) over boxes inside the
  charts. Global hyperbolicity holds under `[ProperSpace S]`. Planned:
  T-bbs-s7-fuchsian-causality.
- **§ 5. The levels, and DEC-288 (c) [r].**
  - Every level is a Cauchy surface of `staticCausality S` once `S` is complete. Properness is
    not needed, by the tail argument of `isCauchySurfaceOn_staticDomain`.
  - Being a space-like surface of record is an explicit `C¹` computation at regular points. It
    is not a transport of `adsSlice`: for `s₀ ≠ 0` the level is equidistant, not totally
    geodesic.
  - Planned: T-bbs-s7-fuchsian-levels.
- **§ 6. The label, and the one question [r].** `Causal.staticCausality S` needs
  `Causal.GeodesicSpace S`. A complete cone surface is geodesic by Hopf–Rinow–Cohn-Vossen, which
  is not in mathlib at the pin. T-bbs-s7-fuchsian-spacetime is therefore `needs-ruling`, with one
  question.
- **§ 7. Instances [r].**
  - The single cone point is cheap: `HypPlaneCone θ`, every `θ > 0`.
  - No closed cone surface is cheap. Each needs a gluing or a cocompact group that the hub does
    not have.

### 1. The hyperbolic cone surface of record

**[p]** l.2791–2794: « Let $S$ be a hyperbolic surface with one cone point $p$ of angle
$\theta$.   Denote by $\mu$ the corresponding » … « singular hyperbolic metric on $S$. »;
l.2810–2811: « First we show that $h$ is an $AdS$ metric. The computation is local, so
we can assume $S=\mathbb H^2$. »

**[d]** DEC-288 (a): « S is any complete hyperbolic cone surface with any discrete set of cone
points, the printed « one cone point » a corollary (generalisation) ». The author's instruction
(`.claude/skills/atlas-team/SKILL.md`, « Focus and delegated rulings »): « Definitional
choices are essentially free since we are building a theory. »

**[l]** `GX/BBS/SingularAdS.lean` l.127–137 (`SingularChartStructure G X M`: `sing`, `atlas`,
`compatible : ∀ e ∈ atlas, ∀ e' ∈ atlas, e.symm.trans e' ∈ gxGroupoid G X`, `support_eq :
support atlas = singᶜ`). `GX/BBS/KappaModel.lean` l.264–268:

> `def kGroup (κ : ℝ) (d : ℕ) : Subgroup (KAmb d ≃ₗ[ℝ] KAmb d) where`
> `  carrier := {g | (∀ p, kForm κ (g p) = kForm κ p) ∧`
> `    (∀ p ∈ kModel κ d, ∀ v, kPolar κ p v = 0 → kMetric κ (g v) = kMetric κ v) ∧`
> `    LinearMap.det (g : KAmb d →ₗ[ℝ] KAmb d) = 1 ∧`

`GX/Lorentz/FuchsianChart.lean` l.1075–1079:

> `noncomputable def hypPlanePt (P : HypPlaneConePoint (2 * π)) : KAmb 2 :=`
> `  (cosh P.r, (0, sinh P.r • Complex.orthonormalBasisOneI.repr (AddCircle.toCircle P.θ : ℂ)))`
> …
> `noncomputable def adsNormalVec : KAmb 2 := (0, (1, 0))`

`GX/Hyperbolic/Plane.lean` l.3332–3338 (`structure IsHyperbolicMetric (m : MetricSpace Y) :
Prop`, with fields `topology_eq`, `length` and `local_isometry : ∀ y : Y, ∃ V ∈ 𝓝 y, ∀ a ∈ V,
∀ b ∈ V, @dist Y m.toDist a b = hypDist (chartAt PoincareDisc y a) (chartAt PoincareDisc y b)`).
That is the DEC-84 precedent: the atlas is data and the metric is compatible with it.

**[r]** Of the two options, the atlas carries the κ-structure and the metric carries the
causality. They meet at one place only: the agreement of § 4.
- **A metric alone** (« locally isometric to cones ») would make the κ-charts of `M(S)` come
  from local isometries into `ℍ²`. Their changes are then isometries of `ℍ²`, and turning them
  into elements of `G₋₁` needs the rigidity of local isometries of `ℍ²` (not in the hub). It
  also needs an orientation, because an orientation-reversing isometry of `ℍ²`, extended by
  `n ↦ n`, has determinant `−1` and is not in `kGroup`, l.267.
- **An atlas alone** has no metric, and `Causal.staticCausality S` needs one.

So the definition of record is data and a compatibility, as in DEC-84:

- **The model.**
  - `S_n := {x ∈ kModel (-1) 2 | kPolar (-1) x adsNormalVec = 0}`: both sheets of
    `n^⊥ ∩ AdS₃`. Taking both sheets saves a component argument. The charts land in the sheet
    of `(1, 0, 0)`, which `hypPlanePt` parametrises.
  - `G_n := {g ∈ kGroup (-1) 2 | g adsNormalVec = adsNormalVec}`. This is a subgroup of
    `kGroup`, acting on `S_n` by restriction (`MulAction`, `ContinuousConstSMul`, since it is
    linear).
  - The hyperbolic distance on `S_n` is `cosh d(x, y) = −kPolar x y`
    (`kPolar_hypPlanePt`, FuchsianChart l.1111).
- **The model cone** `hypConeStructure α : SingularChartStructure G_n S_n (HypPlaneCone α)`,
  with `sing = {apex}`.
  - Its atlas is the sector charts `(r, φ) ↦ hypPlanePt (r, φ − φ₀)` on the open sectors
    `{0 < r, ‖φ − φ₀‖ < δ}`, `δ ≤ min(α/4, π/2)`.
  - On such a sector the cone distance is the hyperbolic one: the angle difference is `≤ 2δ ≤ π`
    and `angDist` is the representative difference. So each sector chart is isometric.
  - The changes are rotations of the `y`-plane fixing `(1,0,0)` and `n`, which lie in `G_n`.
  - Template: `SphHemiCone.sector`, `sectorMap`, `sectorPH` (`GX/Lorentz/LineStaticCausal.lean`
    l.216, l.231, l.404, with `angRep` l.90 and `SphHemiCone.dirOf` l.169).
  - `HypPlaneCone.lean` has no sector chart and no `dirOf` (its 9 occurrences of « sector » are
    in the triangle inequality and the geodesic).
- **A hyperbolic cone structure on `S`** `Σ`. It has:
  - `toStr : SingularChartStructure G_n S_n S`;
  - `cone : ∀ p ∈ toStr.sing, ∃ α > 0, ∃ φ : OpenPartialHomeomorph S (HypPlaneCone α), p ∈ φ.source ∧ φ p = apex ∧ toStr.IsIso (hypConeStructure α) φ`.

  This is the 2-dimensional analogue of `IsSingLinePointVia` (`GX/BBS/SingularLines.lean`
  l.1224) and of `IsIso` (`SingularAdS.lean` l.154). The cone points are then closed (`isClosed_sing`, l.148) and
  discrete (each cone chart's `sing` is one point). A cone point of angle `2π` is a marked point,
  as on the line of `e(𝔢(L))` (DEC-226 (a)).
- **A compatible metric** `Σ.IsConeMetric` (a `Prop`, for `[MetricSpace S]`). Every point has a
  neighbourhood on which the distance is the model distance read in one chart: an atlas chart at
  a regular point, `φ` at a cone point. No length clause is included; where the causality needs
  one, `[Causal.GeodesicSpace S]` supplies it, and with the local clause it makes `d` the length
  metric.

This is more general than the printed « surface with one cone point ». There is no completeness,
no connectedness, any discrete singular set, any angles, and no metric where none is used. §§ 2–3
need only `Σ`; §§ 4–5 add the metric. Orientability is not a restriction of record: a
non-orientable `S` gives an `M(S)` whose charts cannot change in `kGroup` (det 1, l.267), so it
is not a singular AdS spacetime in the hub's sense (`IsSingularAdSSpacetime`, `SingularAdS.lean`
l.788) whatever `S` is.

Placement (DEC-33). The file uses `kModel`, `kGroup` (`GX/BBS/KappaModel.lean`, which imports
`GX.BBS.HSModel` and through it lean-causal) and FuchsianChart. So it goes to
`lean-gx/GX/Lorentz/HypConeSurface.lean`, beside `HypPlaneCone.lean`, and **not** under
`GX/Hyperbolic/`, which stays free of lean-causal (DEC-33: « waves 1–4 stay independent of
it »).

Instances:
- `HypPlaneCone α`, `α > 0`, with `φ = refl` (the printed one cone point), and its compatible
  metric;
- `S_n` itself (no cone point), through the identity chart.

### 2. `M(S)` as a singular κ = −1 structure

**[p]** l.2813–2818: « Let $n$ be the normal direction to $S$ then we can » … « F:S\times
(-\pi/2,\pi/2)\ni(x,t)\mapsto \cos t x +\sin t n\in AdS_3\,. » … « The map $F$ is a
diffeomorphism onto an open domain of $AdS_3$ ».

**[l]** `GX/Lorentz/FuchsianChart.lean` l.1124–1130 (`adsCoverMap_fuchsAdSChart`):

> `    adsCoverMap (fuchsAdSChart (s, HypPlaneCone.mk P)) =`
> `      cos (arctan (sinh s)) • hypPlanePt P + sin (arctan (sinh s)) • adsNormalVec := by`

**[r]** The normal evolution in time `s` (DEC-288 (b)) is
`F(s, x) = cos(arctan sinh s) • x + sin(arctan sinh s) • n = (x + sinh s • n) / cosh s`.
- It maps `ℝ × S_n` into `kModel (-1) 2`: `⟨F, F⟩ = (−1 − sinh² s)/cosh² s = −1`.
- Its image is `{P ∈ AdS₃ : |P_t| < 1}`, where `P_t = P.2.1` is the `n`-coordinate (so
  `⟨P, n⟩ = −P_t`). The inverse is `s = artanh P_t`, `x = (P − P_t n)/√(1 − P_t²)`, and
  `⟨x, x⟩ = (−1 + P_t²)/(1 − P_t²) = −1`.
- So `F` is an `OpenPartialHomeomorph (ℝ × S_n) (kModel (-1) 2)` with source `univ`, and a
  homeomorphism onto an open set. This is the paper's « diffeomorphism onto an open domain »,
  read topologically.

`fuchsKStructure Σ : SingularKStructure (-1) (ℝ × S)`:
- `sing = ℝ ×ˢ Σ.sing`;
- `atlas = {((refl ℝ).prod e).trans F | e ∈ Σ.atlas}`.

Compatibility: if `e' = g • e` near `x` with `g ∈ G_n`, then
`F(s, e' y) = F(s, g e y) = g F(s, e y)`, because `g` is linear and `g n = n`. So the change is
`(g : kGroup (-1) 2)`, near every point, by one `filter_upwards`.

Functoriality, which is what « the computation is local » means in Lean: if
`ψ : OpenPartialHomeomorph S S'` is a `Σ.toStr.IsIso Σ'.toStr ψ`, then
`(refl ℝ).prod ψ` is a `(fuchsKStructure Σ).IsIso (fuchsKStructure Σ') _`. Both conditions of
`IsIso` read through `F` with the same `g`.

The comparison at `2π`, off the apex line, uses the model cone's sector charts `c` of § 1. The
chart `F ∘ (id × c)` of `fuchsKStructure (hypConeSurface (2π))` and
`adsCoverMap ∘ fuchsAdSChart ∘ (id × sectorMap)` agree by `adsCoverMap_fuchsAdSChart`. So
`fuchsAdSChart` restricted to `ℝ × (HypPlaneCone (2π) ∖ {apex})` is an `IsIso` onto
`adsCoverStructure`. The maximal atlas of `adsCoverStructure` is read through `adsCover`
(`adsCover_rel_iff_chart`, `GX/BBS/AdSCoverCausality.lean` l.92). One file:
`lean-gx/GX/Lorentz/FuchsianStructure.lean`.

### 3. The cone points are particles of the printed angle

**[p]** l.2829–2837: « Since the statement is local, it is
sufficient to prove it for $P$. » … « evolution can be extended to a map on the whole
$P\times(-\pi/2,\pi/2)$ sending $\{p_0\}\times (-\pi/2,\pi/2)$ onto » … « the singular line. This
map is a diffeomorphism of $P\times (-\pi/2,\pi/2)$ with an open domain of $\mathcal P_\theta$. »

**[l]** `GX/BBS/SingularCausality.lean` l.1185–1189 (`HasTimelikeLines`):

> `  ∀ x ∈ A.sing, ∃ (L : Type) (_ : TopologicalSpace L) (C : GammaLinkCircle L) (Δ : C.DevData)`
> `    (φ : OpenPartialHomeomorph M (Susp (BiSusp L))), x ∈ φ.source ∧`
> `      A.IsIso (Δ.liftedSusp.kSuspStructure κ) φ ∧ Causal.Flat.minkQ ((C.pt : HS 2) : 𝕄) < 0`

with `isParticleStructure_iff_hasTimelikeLines` (`GX/BBS/ParticleStructure.lean` l.234: « an
open-subset reading at a singular point composes with the centring translation along the line
into a vertex reading with the same `Δ` »). `GX/Lorentz/LineStaticCausal.lean` l.670–675:

> `def regChart : OpenPartialHomeomorph (Susp (BiSusp L)) (AdSCover 2) :=`
> `  ((A.lineStaticChart h hT).trans ((OpenPartialHomeomorph.refl ℝ).prod`
> `    (SphHemiCone.sectorPH C.coneAngle (2 * Real.pi) φ₀ δ hδα hδ2))).trans`

and l.791 (`isIso_regChart : (Δ.liftedSusp.kSuspStructure (-1)).IsIso adsCoverStructure (A.regChart h hT φ₀ δ hδα hδ2)`).
`GX/BBS/AdSCover.lean` l.471 (`def adsRotLift (α : ℝ) (z : AdSCover d) : AdSCover d := mk (z.angle + α) z.space`)
and l.483 (`isGXMorphism_adsRotLift`, through `kRotElt α : kGroup (-1) d`).
`GX/Lorentz/FuchsianChart.lean` l.548–549 (`fuchsMap α p = (fuchsTime p.1 (HypPlaneCone.rad p.2), fuchsSpace p.1 p.2)`).

**[r]** At a cone point `(s₀, p)` of `M(S)`, with `ψ_p` the cone chart of angle `θ`:
- `(refl ℝ).prod ψ_p` is an `IsIso` onto `fuchsKStructure (hypConeSurface θ)` (§ 2,
  functoriality). So the model `M(HypPlaneCone θ)` is the only case.
- In the model, take `Φ := fuchsChart θ ≫ T_{−τ₀} ≫ (lineStaticChart)⁻¹`, restricted to where
  it is defined. Here `τ₀ = fuchsTime s₀ 0 = arctan(sinh s₀)` and `T_c` is the time translation
  of `ℝ × SphHemiCone θ`.
- The translation is needed: `lineStaticChart` has source `Susp.ball ε` (LineStaticCausal
  l.610), so its target is a window about `(0, apex)` and misses `(τ₀, apex)` for large `|s₀|`.
- `Φ (s₀, apex)` lies on the line, which `HasTimelikeLines` allows. The centring translation
  then gives the vertex reading.

`IsIso` of `Φ`. The singular sets match: `fuchsMap_apex` (l.1048), with `rad = 0` iff apex on
both cones, and clause (iii) of the static chart. At a regular point it is enough to compose with
`regChart` (an `IsIso` onto `adsCoverStructure`) and check against one chart of each side,
because `IsIso` composes (`IsIso.trans`, `GX/BBS/SingularLines.lean` l.1195) and the maximal
atlas is read through `adsCover`:
- `regChart ∘ Φ = adsStaticHomeo⁻¹ ∘ (id × twoPiIso) ∘ (id × sphSector) ∘ T_{−τ₀} ∘ fuchsMap θ`.
- The sector maps change only the angle and keep the radius, on both cones
  (`SphHemiCone.rad_sectorMap`, l.234; the hyperbolic one by § 1's construction). `fuchsMap`
  acts on the radius and time only and keeps the angle (`fuchsSpace`, l.511, through
  `fuchsPt`). So `(id × sphSector) ∘ fuchsMap θ = fuchsMap (2π) ∘ (id × hypSector)` on the
  sector.
- `T_{−τ₀}` read through `adsStaticHomeo⁻¹` is `adsRotLift (−τ₀)`, whose projection is
  `kRotElt (−τ₀) ∈ kGroup`.
- So `adsCover ∘ regChart ∘ Φ = kRot(−τ₀) ∘ F ∘ (id × hypPlanePt ∘ hypSector)`, which is
  `kRotElt(−τ₀)` times the chart of `M(HypPlaneCone θ)` (§ 2).

The circle. `IsParticleStructure` needs a `GammaLinkCircle` of cone angle `θ` with a time-like
point, for **every** `θ > 0`. The hub has only:
- `exists_elliptic_pi` (`GX/BBS/SingularLines.lean` l.1429), with holonomy `δ`;
- `HSCheminsing.exists_mass_neg` (`3π`, `δ³`).

Their recipe generalises:
- `GTilde.rot (2θ)` (`GX/BBS/GTilde.lean` l.94, `rot_apply : rot φ t = t + φ / (2 * π)`,
  `angle_rot`, l.194) satisfies `t < rot(2θ) t`.
- `linkCover p θ₀ (t + θ/π) = ρ_θ • linkCover p θ₀ t` (`linkCover t = (linkHomeomorph p θ₀).symm (exp(π i t))`,
  `GX/BBS/HSSingularities.lean` l.1369–1370), where `ρ_θ ∈ Γ_p` is the rotation of `T_p` by
  `θ`. The half-turn `gammaHalfTurn` (`GX/BBS/IPm.lean` l.1798) is the case `θ = π`.
- Then `exists_gammaLinkCircle_quotient_of_forall_lt` (`GX/BBS/QuotientCircle.lean` l.765) and
  `GammaLinkCircle.coneAngle_eq` (`GX/BBS/HSPositive.lean` l.138) give cone angle
  `angle(rot 2θ)/2 = θ` (DEC-217: a link's angle is twice its cone angle).

That is its own small file, `lean-gx/GX/BBS/EllipticAngle.lean`. It sits beside
`SingularLines` and needs no Lorentzian import. Ready: T-bbs-elliptic-every-angle.

With that circle, the files are:
- `lean-gx/GX/Lorentz/FuchsianParticle.lean`: the model is a particle structure of cone angle
  `θ` along `ℝ × {apex}`; then every `fuchsKStructure Σ` is one, with the cone angle of `Σ` at
  each line. The cone angle is an invariant of the point by `coneAngle_eq_of_timelike`
  (ParticleStructure l.136), which is the printed « The corresponding cone angle is $\theta$ ».
- `IsSingularAdSSpacetime` (`IsTopologicalManifold 3` and the `e(Σ)` reading at singular
  points) in the same file. Locally `M(S)` is homeomorphic to an open subset of `kModel (-1) 2`
  (regular points) or of `e(𝔢(L))` (cone points). So no homeomorphism `HypPlaneCone θ ≃ ℝ²` is
  needed.

### 4. `staticCausality S` is the Causality of record

**[l]** lean-causal `Causal/Flat/IsomCausal.lean` l.123–127:

> `theorem eq_of_agree_on_basis {C₁ C₂ : Causality M} (B : Set (Opens M))`
> `    (hB : ∀ V : Opens M, ∀ x ∈ V, ∃ O ∈ B, O ≤ V ∧ x ∈ O)`
> `    (h₁ : ∀ V : Opens M, C₁.AbsolutelyMinimalOn V) (h₂ : ∀ V : Opens M, C₂.AbsolutelyMinimalOn V)`
> `    (hagree : ∀ O ∈ B, ∀ x y, (C₁.le O x y ↔ C₂.le O x y) ∧ (C₁.lt O x y ↔ C₂.lt O x y)) :`

`GX/BBS/PushUpRegular.lean` l.127–134 (`IsIso.chartIso`: « An isomorphism of singular
κ-structures is a chart isomorphism (`Causal.ChartIso`, every κ) of any Causalities `C`, `D`
extending `A.precausality`, `B.precausality` »). `GX/BBS/FlatSheet.lean` l.211
(`precausality_absolutelyMinimalOn`). lean-causal `Causal/Static.lean` l.648 (`def
staticCausality [GeodesicSpace X] : Causality (ℝ × X)`), l.770 (`causallyArcConnected`), l.873
(`theorem globallyHyperbolic [ProperSpace X] : (staticCausality X).GloballyHyperbolic`).
`GX/Lorentz/FuchsianChart.lean` l.1212 (`chartIso_fuchsAdSChart`), l.1008 (`chartIso_fuchsChart`).
The same argument already runs for `ũAdS₃` (`adsCoverCausality_iff_static`,
`GX/BBS/AdSCoverStatic.lean` l.433).

**[r]** For `Σ` with a compatible metric, `[Causal.GeodesicSpace S]` and
`hA : (fuchsKStructure Σ).IsParticleStructure` (§ 3), the claim is
`(fuchsKStructure Σ).adsParticleCausality hA = Causal.staticCausality S`.
- Both sides are absolutely minimal on every open set: `precausality_absolutelyMinimalOn` and
  `causallyArcConnected.absolutelyMinimalOn`.
- The basis is the open `O ⊆ (a, b) × V`, with `V` a ball on which the chart at its centre is
  isometric.

At a regular centre, `Γ := (id × hypPlanePt⁻¹ ∘ e) ≫ fuchsAdSChart`.
- **κ side:** `Γ` is an `IsIso` onto `adsCoverStructure` (§ 2). `IsIso.chartIso` turns it into
  a `ChartIso` from the Causality of record onto `adsCoverCausality`.
- **Static side:** `id × (isometry of V)` is a `ChartIso` of static causalities on
  `ℝ × V`-boxes, because a curve inside the box is 1-Lipschitz on one side iff on the other.
  Then `chartIso_fuchsAdSChart` applies.
- The two `ChartIso`s share their target, so `C₁.le O ↔ C₂.le O`, and the same for `≪`.

At a cone centre, `Γ := (id × ψ_p) ≫ Φ` into `e(𝔢(L))`.
- **κ side:** `IsIso.chartIso` onto the model's Causality of record.
- **Static side:** the isometry `ψ_p`, then `chartIso_fuchsChart`, the time translation (a
  static `ChartIso` by definition), and the `ChartIso` of `lineStaticChart` from every
  Causality of record. The last must be the one for the **same** chart as § 3's `Φ`, not the
  existential `VertexStaticChartIso` (`GX/Lorentz/ConeSliceLine.lean` l.118). The lemma behind
  `vertexStaticChartIso` (`GX/Lorentz/VertexStaticChart.lean` l.60), read for `A.lineStaticChart h hT`,
  is the one to quote.

Hence:
- every Causality `C` of record equals `staticCausality S`, since a `Causality` is its
  precausality together with proofs;
- `C` is globally hyperbolic under `[ProperSpace S]` by Static.lean l.873;
- `C.IsCausal` holds, because `staticCausality` is causal (time increases strictly along
  non-constant causal curves).

The file is `lean-gx/GX/Lorentz/FuchsianCausality.lean`.

### 5. The levels, and DEC-288 (c)

**[d]** DEC-288 (c): « the levels {s = const} are space-like surfaces and Cauchy surfaces of
record, and in the static chart at a line point they are graphs invariant under the rotations
about the line ».

**[l]** `GX/BBS/CauchySurface.lean` l.99–101 (`IsCauchySurfaceFor C S : C.toPrecausality =
A.precausality ∧ A.IsSpacelikeSurface S ∧ A.IsAcausal S ∧ C.IsAcausal S ∧ C.IsAchronal S ∧
C.IsCauchySurface S`). `GX/BBS/Achronal.lean` l.290–291 (`IsSpacelikeSurface S := IsClosed S ∧
A.IsEdgeless S ∧ A.IsLocallyAcausal S ∧ A.IsSpacelikeC1 (S ∩ A.singᶜ)`).
`GX/Lorentz/StaticDomainCauchy.lean` l.304–311 (`isCauchySurfaceOn_staticDomain`: for `f, g`
1-Lipschitz with complete superlevel sets the slice `{p | p.1 = 0}` is a Cauchy surface of `{-g < t < f}`).
`GX/BBS/AdSSlice.lean` l.255 (`adsCoverStructure_isSpacelikeSurface_adsSlice`);
`GX/BBS/CauchyEmbedding.lean` l.445 (`IsIso.isSpacelikeSurface_image`).

**[r]**
- **Cauchy (lean-causal sense).** Let `γ` be an inextensible causal curve of `staticCausality S`
  whose time is bounded below. Its space part is 1-Lipschitz in time, so it is Cauchy as the
  time decreases. If `S` is complete it converges, and the curve extends. That is the tail
  argument of `isCauchySurfaceOn_staticDomain`, with no domain bound. So the time runs over all
  of `ℝ`, the intermediate value theorem gives a crossing, and `staticLe.eq_of_fst_eq` gives
  uniqueness. Only **completeness** is needed, not properness.
- **Space-like surface of record.**
  - *Regular part.* `adsSlice` does not transport: for `s₀ ≠ 0` the level
    `{⟨P, n⟩ = −tanh s₀}` is an equidistant surface of the totally geodesic `S_n`, not a
    totally geodesic one. The `C¹` clause is explicit instead. Parametrise the sheet by
    `y ∈ ℝ²` as `(√(1+|y|²), 0, y)`. Then `f(y) = (√(1+|y|²), 0, y)/cosh s₀ + tanh s₀ n`, so
    `df(v) = (⟨y,v⟩/√(1+|y|²), 0, v)/cosh s₀` and
    `kMetric (df v) = (|v|² − ⟨y,v⟩²/(1+|y|²))/cosh² s₀ > 0` for `v ≠ 0`.
  - *Closed, edgeless, locally acausal.* These follow from the static side, where the level is a
    Cauchy surface of an open set about each point.
- **The rotation-invariant graph.** In the chart `fuchsChart θ ∘ (id × ψ_p)` the level `s₀` is
  `{(fuchsTime s₀ (rad x), fuchsSpace s₀ x)}`. Its time depends on `rad` only, so it is the
  graph of `σ ↦ arctan(sinh s₀ / cosh r(σ))` over the image, invariant under the rotations of
  `SphHemiCone θ` about the apex, which keep `rad`.

The file is `lean-gx/GX/Lorentz/FuchsianLevels.lean`.

### 6. The label, and the question it leaves

**[l]** `GX/Lorentz/CauchyClass.lean` l.134–136 (`cauchyExtensionTargets N B D :=
causalExtensionTargets N B D ∧ B.IsGloballyHyperbolicFor D`); `GX/BBS/ExtensionOrder.lean`
l.165–167 (`extensionTargets … := T2Space N ∧ SecondCountableTopology N ∧ B.IsParticleStructure`).
lean-causal `Causal/Static.lean` l.114 (`class GeodesicSpace (X : Type u) [PseudoMetricSpace X] : Prop`).

**[r]** The printed lemma has three clauses: an AdS spacetime, a particle along the line, and
cone angle `θ`. All three hold for **every** hyperbolic cone structure, with no metric (§§ 2–3).
So they are Lean ≥ paper with no hypothesis.

DEC-288 (c) adds the levels as Cauchy surfaces of record. Those need a Causality, and
`staticCausality S` needs `[GeodesicSpace S]`. DEC-288 (a) says « complete ». For the length
metric of a cone surface, completeness implies geodesic and proper by Hopf–Rinow–Cohn-Vossen (a
complete locally compact length space is proper and geodesic). Neither mathlib at the pin nor
the hub has it: the hub's Hopf–Rinow is for `(G, X)`-surfaces through developing maps
(`IsHyperbolicMetric.completeSpace_iff`, `GX/Hyperbolic/Plane.lean` l.4127), with no cone points.

So the label's Cauchy clause can be stated as either:
- **(i)** `[CompleteSpace S] [Causal.GeodesicSpace S]`, with HRCV as a named cited input
  relating it to « complete »; or
- **(ii)** after a build of HRCV for locally compact length spaces, which is a research target
  of its own (Arzelà–Ascoli and midpoints, a few hundred lines) that nothing in BBS needs
  otherwise.

That is the one question of T-bbs-s7-fuchsian-spacetime. Membership in the Cauchy class also
needs `SecondCountableTopology (ℝ × S)`. It follows from `[ProperSpace S]`, or else is taken as a
hypothesis, as `extensionTargets` already takes it.

### 7. Instances

- **One cone point.**
  - `HypPlaneCone θ`, every `θ > 0`. It is proper (`instProperSpace`, `HypPlaneCone.lean` l.433)
    and geodesic (`instGeodesicSpace`, l.675), hence complete.
  - So `M(HypPlaneCone θ)` is the printed case, with every clause of the label.
  - The instances `θ = π`, `3π` are cheap. Every `θ` follows once T-bbs-elliptic-every-angle is
    done.
- **A closed cone surface.** None is cheap. The double of a hyperbolic triangle of angles
  `a, b, c` (a sphere with three cone points `2a, 2b, 2c`) needs a gluing of metric spaces along
  geodesic boundaries. A closed hyperbolic surface needs a cocompact Fuchsian group, and the hub
  has neither (`grep` finds no cocompact group in `lean-gx/GX`). It is recorded as not cheap,
  with no target.

### What would settle this entry

- **§ 1:**
  - `HypConeSurface.lean` compiled: `G_n` acts on `S_n`, the sector charts of `HypPlaneCone α`
    are compatible with changes in `G_n` and isometric, and `HypPlaneCone α` with `φ = refl` is
    an instance.
  - *Refuted* if a change of sector charts is not in `G_n`, for instance if `kGroup`'s
    time-orientation clause excluded the rotations of the `y`-plane (it should not: they fix the
    `(x₀, t)`-plane).
- **§ 2:** `F` an `OpenPartialHomeomorph` with target `{|P_t| < 1}`, and
  `fuchsKStructure Σ` with linear changes.
- **§ 3:**
  - `EllipticAngle.lean`: a time-like circle of every cone angle `θ > 0`.
  - `FuchsianParticle.lean`: `IsParticleStructure` and `IsSingularAdSSpacetime` of
    `fuchsKStructure Σ`.
  - *Refuted* if `Ψ` fails to commute with the sector maps at the representative cut
    (`angRep`'s interval `[−α/2, α/2)`), which a sector of half-width `≤ α/4` avoids.
- **§ 4:** `adsParticleCausality hA = staticCausality S` compiled. *Refuted* if the static side
  of a box at a cone point needs curves leaving the ball where `ψ_p` is isometric; the box
  `(a, b) × V` with `b − a` smaller than the radius keeps them in.
- **§ 5:** the levels `IsCauchySurfaceFor` under `[CompleteSpace S]`.
- **§ 6:** the ruling, then the label's statement as an assembly.

## N46 (2026-12-05) — after `FuchsianCausality`: DEC-290's upper field costs no generality; it goes into the definition of record as a field over an unoriented layer, not by restricting the model to the upper sheet

*The planner's entry (plan of 2026-12-05, BBS, thirty-ninth), for the new target
T-bbs-s7-cone-upper (ready) and the refined T-bbs-s7-fuchsian-levels and
T-bbs-s7-fuchsian-spacetime (planned). **[l]** quotes a strict declaration of lean-gx at the hub's
`HEAD` fcb31af0, with file and line; **[d]** quotes `registers/DECISIONS.md`; **[a]** quotes
`lean-gx/campaign/T-bbs-s7-fuchsian-causality/AUDIT-1.json`. **[r]** is the planner's reasoning,
checked against the declarations it names, not compiled. T-ett-geroch-engine-strict,
T-bbs-s6-ghtime and OQ-175 are untouched. No earlier entry is edited.*

### Sources

- [d] DEC-290: « until GX/Lorentz/HypConeSurface.lean carries the field, IsUpper is an explicit
  hypothesis ».
- [a] « The only use of IsUpper is in case (i), where hypPlaneInv needs the upper sheet; cases (ii)
  and (iii) are upper by construction. » and « the strict GX.hypSnConeStructure (both sheets,
  HypConeSurface l.810) is NOT IsUpper ».
- [l] `GX/BBS/KappaModel.lean` l.140–144: `def kTime (κ : ℝ) (p v : KAmb d) : ℝ := if κ ≤ 0 then
  p.1 * v.2.1 - v.1 * p.2.1 else v.2.1` and `def IsKFuture (κ : ℝ) (p v : KAmb d) : Prop :=
  kMetric κ v ≤ 0 ∧ 0 ≤ kTime κ p v`; l.268, a clause of `kGroup`: `(∀ p ∈ kModel κ d, ∀ v,
  kPolar κ p v = 0 → IsKFuture κ p v → IsKFuture κ (g p) (g v))`.
- [l] `GX/Lorentz/HypConeSurface.lean` l.465: `def hypUpper : Set HypSn := {z | 0 < (z : KAmb 2).1}`;
  l.423, `hypPlaneEmb_fst_pos`.

### Outcome

- **§ 1. `G_n` preserves each sheet of `S_n` [r].** At `x ∈ S_n`, `n` is tangent
  (`kPolar x n = 0`), and `kTime x n = x₀ · 1 − 0 · x_t = x₀`, with `|x₀| ≥ 1` on `S_n`. For
  `g ∈ G_n` (`g n = n`), the time clause of `kGroup` sends `IsKFuture x n` to
  `IsKFuture (g x) n`, so `x₀ > 0 ⇒ (g x)₀ > 0`. Applied to `−n`, which is future at a point of
  the lower sheet, it sends the lower sheet into itself. This uses `kMetric n ≤ 0` (`n` time-like),
  which the closer checks. FuchsianCausality.lean's SCOPE already states the conclusion without
  proving it.
- **§ 2. The field excludes only time reverses [r].**
  - The sheet of `e x`, for an atlas chart `e` at a regular point `x`, does not depend on the
    chart, since chart changes are locally in `G_n` (§ 1). It is locally constant on `S ∖ sing`.
  - Near a cone point it is the upper sheet: the cone clause `IsIso (hypConeStructure α) φ` makes
    the atlas charts agree, up to `G_n`, with sector charts, and these are upper
    (`hypPlaneEmb_fst_pos`).
  - So a connected `S` with a cone point is upper. This is not built, and the field makes it
    unnecessary.
  - A lower structure with no cone point is the flip, by `x ↦ −x` on `S_n`, of an upper structure
    on the same `S`. The flip commutes with every linear `g`, so the changes of charts are the
    same elements of `G_n`, and by `isIso_timeFlip_lowerUpper` its `M(S)` is the time reverse.
  - So DEC-290's field is a normalisation of the time orientation and costs no surface.
- **§ 3. Field over an unoriented layer, not a restricted model [r].**
  - Restricting the model to `hypUpper` would retype `HypSn`, `hypPlaneOPH` (then a
    homeomorphism), the `G_n` action (which needs § 1 as a lemma) and the normal evolution
    `normalEvol : ℝ × HypSn → kModel (-1) 2`, across four strict files.
  - It would also make the lower-plane counterexample unstatable as a cone structure.
  - The field keeps every map. The current structure becomes `UnorientedHypConeStructure`
    (non-record). `HypConeStructure` extends it by `upper`.
  - `fuchsK` and the particle results are stated on the unoriented layer, which is more general
    (DEC-213), and the record structure inherits them by dot notation. `eq_staticCausality` and
    its corollaries drop `IsUpper` on the record. The lower plane stays as the unoriented
    counterexample.
  - The record instance with no cone point is `hypPlaneUpperStructure`, moved from
    FuchsianCausality.lean. It replaces `hypSnConeStructure`, which charts both sheets.
- **§ 4. The levels and the label.**
  - T-bbs-s7-fuchsian-levels now depends on T-bbs-s7-cone-upper, so that FuchsianLevels.lean is
    written once against the record definition. Its clause « Cauchy for every Causality of
    record » goes through `eq_staticCausality` (FuchsianCausality.lean l.324). DEC-289 makes its
    hypotheses `[CompleteSpace S] [Causal.GeodesicSpace S]` of record.
  - The label's assembly, T-bbs-s7-fuchsian-spacetime, names the landed declarations (l.413,
    l.419, l.441, l.479 of FuchsianParticle.lean; l.324–372 of FuchsianCausality.lean).

### What would settle this entry

- **§ 1:** a lemma `x ∈ hypUpper → g • x ∈ hypUpper` for `g ∈ hypGn`. *Refuted* if `kMetric (-1) n`
  is positive, that is if `n` is not time-like, which would contradict the normal evolution's
  target `{|P_t| < 1}`.
- **§ 2:** not to be built. *Refuted* by a structure with a cone point and a lower atlas chart
  meeting the cone chart's source.
- **§ 3:** T-bbs-s7-cone-upper compiled with:
  - `eq_staticCausality` free of `IsUpper` on `HypConeStructure`;
  - `adsParticleCausality_ne_staticCausality_lowerPlane` unchanged on the unoriented layer;
  - every strict file building.

## N47 (2026-12-05) — after `FuchsianSpacetime`: § 7's surgery begins with cylindrical neighbourhoods of a point on a particle of `M(S)`, which are engine-free; two independent steps (small balls about a cone point are discs; the static cylinder computations), then the definition of record; the printed « open retract » is impossible in a Hausdorff spacetime; Lemma `surgery-key` itself waits on `TheoremMTheta`'s graduation and on a properness that `IsIotaPrime` does not carry

*The planner's entry (plan of 2026-12-05, BBS, fortieth), for the new targets
T-bbs-s7-cone-ball and T-bbs-s7-static-cylinder (ready), T-bbs-s7-regular-ball,
T-bbs-s7-cylindrical and T-bbs-s7-surgery-key (planned). **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration of lean-gx or
lean-causal at the hub's `HEAD` 5f1370ac, with file and line; **[s]** quotes the scaffold.
**[r]** is the planner's reasoning, checked against the declarations it names, not compiled.
T-ett-geroch-engine-strict, T-bbs-s6-ghtime and OQ-175 are untouched. No earlier entry is
edited.*

### Sources

- [p] l.3019–3029 (`bbsdef:singular_spacetime_homeomorphic_neighborhood`): « Let $M$ be a
  singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. A neighborhood $U$ of
  $p$ is said to be {\bf cylindrical} if […] $U$ is topologically a ball; […]
  $\partial_\pm C:=\partial U\cap I^\pm(p)$ is a spacelike disk; […] there are two disjoint
  closed spacelike slices $S_-, S_+$ homeomorphic to $S$ such that $S_-\subset I^-(S_+)$ and
  $I^\pm(p)\cap S_\pm= \partial_\pm C$. »
- [p] l.3031–3040 (`bbsrem:itemize_spacelike_slice_through`): « If a spacelike slice through $p$
  exists then cylindrical neighborhoods form a fundamental family of neighborhoods. » and « There
  is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. »
- [p] l.3054–3055: « Take an open deformation retract $M'\subset M$ with spacelike boundary such
  that $\partial_\pm C\subset\partial M'$. »
- [p] l.2950–2956 (`bbslem:surgery_key`): « Suppose that the circle of photons $C_+$ bounding the
  future hyperbolic part of $\Sigma$ carries an elliptic structure of angle $\theta$. Then
  $e(\Sigma)\setminus (I^+(p_0)\cup I^-(p_0))$ embeds in $\mathcal P_\theta$ ».
- [p] l.3005–3008: « The map $d|_{\tilde C_+}$ is the developing map for the projective structure
  of $C_+$. By the hypothesis, we have that $d|_{\tilde C_+}$ is a homeomorphism, so it is proper.
  Since the diagram is commutative and the fact that $\iota_L$ and $\iota'_L$ are both proper one
  easily proves that $d$ is proper. »
- [s] `lean-gx/scaffold/GXScaffold/Interaction/TheoremMTheta.lean`, SCOPE (c): « It holds in the
  model (`GX.modelAnnulus_isIotaPrime`). » and the sentence before it: « Properness and
  submersion are not used. »; SCOPE (d): « Lemma `surgery-key` itself (`d` proper, the embedding
  in `𝒫_θ`) » is listed as not formalized.
- [l] `lean-gx/GX/Lorentz/HypConeSurface.lean` l.784–789, `IsConeMetric`: « ∀ x : S, ∃ V ∈ 𝓝 x,
  (∃ e ∈ A.atlas, V ⊆ e.source ∧ ∀ a ∈ V, ∀ b ∈ V, dist a b = hypSnDist (e a) (e b)) ∨ (∃ (α : ℝ)
  (_ : Fact (0 < α)) (φ : OpenPartialHomeomorph S (HypPlaneCone α)), V ⊆ φ.source ∧
  A.toSingularChartStructure.IsIso (hypConeStructure α) φ ∧ ∀ a ∈ V, ∀ b ∈ V, dist a b = dist
  (φ a) (φ b)) »; l.726, `hypConeStructure_sing`: « (hypConeStructure α).sing =
  {HypPlaneCone.apex} := rfl ».
- [l] `lean-gx/GX/BBS/SingularAdS.lean` l.136: « support_eq : support atlas = singᶜ »; l.156, the
  first clause of `IsIso`: « (∀ x ∈ φ.source, φ x ∈ B.sing ↔ x ∈ A.sing) ».
- [l] `lean-causal/Causal/Static.lean` l.426: « theorem staticLt_univ_iff [GeodesicSpace X] :
  staticLt univ p q ↔ dist p.2 q.2 < q.1 - p.1 ».
- [l] `lean-gx/GX/Lorentz/HypPlaneCone.lean` SCOPE: « Not proved here: that a non-apex point has a
  neighbourhood isometric to a hyperbolic disc. »

### Outcome

**§ 1. Where § 7 can start [r].**
- Lemma `surgery-key` is HS² geometry: the de Sitter part `D` of `Σ` develops onto the de Sitter
  part of `Σ_θ`. Its only Lean is `GX.DSAnnulus` in the scaffold module `TheoremMTheta`, whose
  graduation is the author's question T-3p1-theta-graduate. So it is not a closer target now.
- `bbscor:hs_sphere_lemma_surgery_key_spacetime` and `bbsprop:example` rest on it.
- `bbsprop:pp` (l.3243) is not part of the surgery: it is § 7.3's BTZ construction over a convex
  core (« By~\cite{bks,bb_hand}, there exists a face $F$ of the past boundary of $K$ that
  contains $l_2$ », l.3264–3265). Its curation note groups it with the surgery by mistake; the
  master may re-point it.
- What is engine-free and needs no HS-sphere is the other half of the corollary: the cylindrical
  neighbourhood of a point `p` on a particle of an AdS spacetime `M ≅ S × ℝ`, and the slab `M'`.
  `M(S)` (`GX.HypConeStructure.spacetime_particle_corresponding_singular`, FuchsianSpacetime.lean
  l.207) is the instance of record: every point of a cone line lies on the level `{s₀} × S`,
  which is a space-like slice of record.

**§ 2. Cylinders in a static spacetime [r].** Let `X` be a geodesic metric space, `C` its static
causality, `p = (s₀, x)`, `δ > 0`, and `U = (s₀ − δ, s₀ + δ) × B(x, δ)`.
- By `staticLt_univ_iff`, `I⁺(p) = {(s, y) | d(x, y) < s − s₀}`.
- `∂U ∩ I⁺(p) = {s₀ + δ} × B(x, δ)`. Indeed a point of `∂U` has `s ≤ s₀ + δ` and
  `d(x, y) ≤ δ`. If it lies in `I⁺(p)` then `d(x, y) < s − s₀ ≤ δ`, so `y ∈ B(x, δ)`. Being
  outside `U`, it has `s = s₀ + δ` (`s ≤ s₀ − δ` is excluded by `s > s₀`). Conversely, a point
  `(s₀ + δ, y)` with `d(x, y) < δ` is a limit of points `(s₀ + δ − ε, y)` of `U`.
- With `S₊ = {s₀ + δ} × X`, `I⁺(p) ∩ S₊ = {s₀ + δ} × B(x, δ)` by the same formula. The past is
  the time reverse.
- `S₋ ⊆ I⁻(S₊)`: `(s₀ − δ, y) ≪ (s₀ + δ, y)` since `0 < 2δ`.
- The `U` for `δ > 0` form a basis of `𝓝 p` (product of a basis of `ℝ` and the metric balls).
- Nothing here uses the cone structure. In `M(S)` every Causality of record is
  `staticCausality S` (`eq_staticCausality`, FuchsianCausality.lean l.378), and the levels are
  space-like Cauchy surfaces of record (`isCauchySurfaceFor_level`, FuchsianLevels.lean l.318).

**§ 3. The printed « open retract » is impossible [r].**
- In a Hausdorff space the range of a retraction `r` is `{z | r z = z}`, which is closed. So an
  open retract is clopen, and an open set whose frontier is non-empty is never a retract.
- `M'` with boundary `S₋ ∪ S₊ ≠ ∅` is therefore not a retract of `M`. Every singular AdS
  spacetime of record is Hausdorff.
- The use at l.3054 needs only that `M'` is open, that its frontier is `S₋ ∪ S₊`, and that
  `M' ≅ S × ℝ` so that the glued `M̂` is again a product. The reading proposed: the closure
  `M̄' = [s₀ − δ, s₀ + δ] × S` is a retract of `M` (indeed a strong deformation retract, by the
  clamp `s ↦ projIcc s`), and `M'` is the open slab, homeomorphic to `S × ℝ`. That is the
  smallest correction under which the paper's construction goes through.
- This is a corrected form of a remark. The refutation (`T2Space`, a non-closed open set is not
  a retract) is pure topology, so it is proved first and the corrected form is recorded by the
  restatement loop.

**§ 4. Small balls about a cone point are discs [r].**
- « `U` topologically a ball » and « `∂±C` a disk » need `B(x, δ) ≅ ℝ²` for small `δ`.
- At a cone point `x`, `IsConeMetric`'s first disjunct is impossible: an atlas chart's source
  avoids `sing` (`support_eq`). In the second disjunct the cone chart `φ` sends `x` to the apex,
  because `IsIso` matches the singular sets and `(hypConeStructure α).sing = {apex}`.
- `φ` is an isometry on a neighbourhood `V` of `x`. For `δ` small, `B(x, δ) ⊆ V` and
  `B(apex, δ) ⊆ φ(V)`. Then `φ` maps `B(x, δ)` onto `B(apex, δ)`: `d(φ y, apex) = d(y, x)`.
- In `HypPlaneCone α`, the polar map `x ↦ rad x · e^{2πi·dirOf x/α}` is a continuous bijection
  onto `ℂ` (continuous off the apex by `continuousAt_dirOf`, and at the apex since its modulus is
  `rad`). It is proper, because the preimage of a closed disc is a closed ball about the apex,
  which is compact (`isCompact_closedBall_apex`). So it is a homeomorphism, and it sends
  `B(apex, δ)` onto the Euclidean disc of radius `δ`, which is homeomorphic to `ℂ`.
- At a regular point the same holds through the chart into the upper sheet, but it needs balls of
  `S_n` about an arbitrary point. They are transported to the apex of `HypPlaneCone (2π)` by an
  element of `G_n` and `hypPlaneInv`. That is a second step, which depends on the first.

**§ 5. Lemma `surgery-key` [r].**
- After the graduation, the route has one gap. The paper's properness of `d` uses the properness
  of `ι'_L`, and `IsIotaPrime` names `ι'_L` without it.
- Two ways close it: a named hypothesis `IsIotaPrime` plus properness (held by the model, which
  is to be checked), or the construction of `ι'_L` from the strict left isotropic foliation
  (`GX/BBS/HSIsotropicFoliation.lean`). The second is research.
- Either way the target waits on T-3p1-theta-graduate.

**§ 6. The definition of record (for T-bbs-s7-cylindrical) [r].** These are definitional
choices (DEC-213). For a singular κ-spacetime `M` with a Causality `C` of record, a base type
`Σ₀` and `p ∈ M`, an open `U ∋ p` is **cylindrical** if:
- `U ≃ₜ ℝ³`, the reading of « topologically a ball » already used for `e(Σ)` (`suspHomeoR3`,
  SingularAdS.lean l.759);
- `∂±C := frontier U ∩ C.Iplus/Iminus ⊤ {p}` is `≃ₜ ℂ` and contained in a space-like surface of
  record. A space-like surface of record is closed (Achronal.lean l.290), so an open disc is a
  subset of one;
- there are disjoint `S±`, each a space-like surface of record homeomorphic to `Σ₀`, with
  `S₋ ⊆ C.Iminus ⊤ S₊` and `C.Iplus ⊤ {p} ∩ S₊ = ∂₊C`, and dually.

### What would settle this entry

- **§ 2:** `StaticCylinder.lean` compiled. *Refuted* if `∂U ∩ I⁺(p)` contained a point of the
  side `d(x, y) = δ`. That would need `δ < s − s₀ ≤ δ`.
- **§ 3:** the general lemma compiled, with the slab of `ℝ × X` (`X` non-empty) as instance.
  *Refuted* only by a non-Hausdorff spacetime of record, which DEC-288 (a) and
  `isSingularAdSSpacetime_fuchsK_iff` exclude.
- **§ 4:** `HypConeBall.lean` compiled. *Refuted* if a cone chart of `IsConeMetric` could send a
  cone point off the apex, which `IsIso`'s first clause forbids.
- **§ 5:** properness of `ι'` in `modelAnnulus`, or a regular annulus with `IsIotaPrime` and a
  non-proper `ι'` whose `d` is not injective.
- **§ 6:** the author's or a delegated DEC row on the corrected second bullet of
  `bbsrem:itemize_spacelike_slice_through`.

## N48 (2026-12-05) — after `Cylindrical` and `HypConeBallRegular`: the statement of record of `bbsrem:itemize_spacelike_slice_through` is the paper's general one, not its `M(S)` case; the `M(S)` case is completed at every point without marking the row; the general form splits into a local half (static cylinders at every point of a particle structure, whose first input is that balls about the apex of `SphHemiCone α` are discs) and a global half (a push-off of the slice, which is § 6.4's splitting and waits on T-bbs-s6-ghtime); the rest of § 7 has no new route

*The planner's entry (plan of 2026-12-05, BBS, forty-first), for the new targets
T-bbs-s7-itemize-every and T-bbs-s7-sph-cone-ball (ready), T-bbs-s7-local-cylinder,
T-bbs-s7-cylindrical-general, T-bbs-s7-surgery-cor and T-bbs-s7-pp (planned). **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration of lean-gx at the
hub's `HEAD` e283ab2e, with file and line; **[h]** quotes the hub's standing instructions
(`CLAUDE.md`). **[r]** is the planner's reasoning, checked against the declarations it names, not
compiled. T-ett-geroch-engine-strict, T-bbs-s6-ghtime, T-3p1-theta-graduate and OQ-175 are
untouched. No earlier entry is edited.*

### Sources

- [p] l.3020–3021 (`bbsdef:singular_spacetime_homeomorphic_neighborhood`): « Let $M$ be a
  singular spacetime homeomorphic to $S\times\mathbb R$ and let $p\in M$. »
- [p] l.3035–3036 (`bbsrem:itemize_spacelike_slice_through`): « If a spacelike slice through $p$
  exists then cylindrical neighborhoods form a fundamental family of neighborhoods. »
- [p] l.3043–3047 (`bbscor:hs_sphere_lemma_surgery_key_spacetime`): « Given an $AdS$ spacetime
  $M$ homeomorphic to $S\times\mathbb R$ containing a particle of angle $\theta$, let us fix a
  point $p$ on it and suppose that a spacelike slice through $p$ exists. »
- [p] l.3069–3070 (`bbsprop:example`): « Then a subset of $M$ is obtained by a surgery on a
  spacetime without interaction. »
- [p] l.2554–2556 (`bbscor:splitting`): « If $(M, g_0)$ is globally hyperbolic, there is a
  decomposition $M \approx S \times \RR$ where every level $S \times \{ \ast \}$ is a Cauchy
  surface, and very vertical line $\{ \ast \} \times \RR$ is a singular line or a time-like line. »
- [p] l.3196–3199: « In \cite{barbtz1,barbtz2, bks} it is proved that there exists a convex domain
  $\Omega$ in $\AdS_{3,+}$ invariant under the action of $\pi_1(S)$ and the quotient
  $M=\Omega/\pi_1(\Sigma)$ is a strongly causal manifold homeomorphic to $S\times\mathbb R$. »
- [p] l.3262–3263 (proof of `bbsprop:pp`): « By~\cite{bks,bb_hand}, there exists a face $F$ of
  the past boundary of $K$ that contains $l_2$. »
- [h] `CLAUDE.md`, « Rules that are gates »: « **Lean ≥ paper, never Lean < paper.** A Lean
  declaration narrower than the paper statement is never its anchor. »
- [l] `lean-gx/GX/Lorentz/Cylindrical.lean`, SCOPE: « The remark is proved in `M(S)` only, with its
  static cylinders and level slices; a general singular spacetime is not treated. »
- [l] `Cylindrical.lean` l.318, `itemize_spacelike_slice_through_of_forall_ball`, hypothesis
  « (hball : ∀ x : S, ∃ R₀ > 0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ)) »;
  `HypConeBallRegular.lean` l.359–360, `forall_exists_ball_homeomorph_complex`: « (x : S) : ∃ R₀ >
  0, ∀ R, 0 < R → R ≤ R₀ → Nonempty (ball x R ≃ₜ ℂ) ».
- [l] `lean-gx/GX/Lorentz/ParticleGHLocal.lean` l.234–237 (docstring of
  `exists_separableStaticChartIso`): « every `x` lies in the source of an open partial
  homeomorphism `e : M → ℝ × X`, `X` a locally compact, separable metric geodesic space
  (`SphHemiCone α` or `AdSHemi 2`), which is a `Causal.ChartIso` from every Causality of record
  onto `staticCausality X`. »
- [l] `lean-gx/GX/Lorentz/LineStaticChart.lean` l.14: « Line points go to `ℝ × {apex}`, with
  `t = θ`. »
- [l] `lean-gx/GX/Lorentz/SphericalCone.lean` l.382: « theorem isCompact_closedBall_apex [Fact (0 <
  α)] {R : ℝ} (hR : R < π / 2) : IsCompact (closedBall (apex : SphHemiCone α) R) »; l.810:
  « theorem sphHemiConeTwoPiIso_apex : sphHemiConeTwoPiIso SphHemiCone.apex = AdSHemi.of 0 ».
- [l] `lean-gx/GX/Lorentz/StaticGraph.lean`, title: « near a point of the vertical line of a static
  diamond, a closed achronal set with open projection is the graph of a 1-Lipschitz function,
  extended over the line, which separates the diamond ».

### Outcome

**§ 1. The statement of record is the general one [r].** Decided under the delegation (DEC-213,
generalisation and programme ambitions); no new reading is taken, since it is the paper's own
statement.
- The definition is printed for « a singular spacetime homeomorphic to $S\times\mathbb R$ », and
  the remark's hypothesis « If a spacelike slice through $p$ exists » is vacuous in `M(S)`, where
  every point lies on a level. A hypothesis the author would not write for `M(S)` alone shows that
  the remark is meant for a general `M`.
- Its two consumers are general: the corollary takes « an $AdS$ spacetime $M$ homeomorphic to
  $S\times\mathbb R$ containing a particle of angle $\theta$ », and `bbsprop:example` runs the
  surgery backwards in an arbitrary $\hat M$.
- Marking the row on the `M(S)` form would anchor it on a narrower declaration, which the hub's
  rule forbids. The `M(S)` form is therefore an instance, and the row stays partial. The
  one-line composition the ledger asks for is still worth a declaration. It is the every-point
  form in `M(S)`, together with its Cauchy-slice reading for complete `S` (Cylindrical's SCOPE:
  « not built here »): T-bbs-s7-itemize-every.
- This is a recommendation for the master. The curation's `blocked_on` for the row
  (« the every-point assembly in M(S) […] one line, to plan ») assumed that the assembly marks the
  row. Under this section it does not.

**§ 2. The general form: a local half and a global half [r].**
- *Local half.* At every point `x` of a particle structure at κ = −1, the static charts of
  `exists_separableStaticChartIso` land in `ℝ × SphHemiCone α` at a line point and in
  `ℝ × AdSHemi 2` at a regular point. A line point goes to `ℝ × {apex}`; this is to be checked for
  the vertex static chart that `exists_separableStaticChartIso` composes, since LineStaticChart
  states it for `lineStaticHomeo`. A regular point can be recentred to `ℝ × {AdSHemi.of 0}` by an
  isometry of ũAdS₃ (`exists_adsLift`, AdSGeodesics.lean l.940).
- Through `sphHemiConeTwoPiIso` (an isometry sending the apex to `AdSHemi.of 0`), both cases need
  only that balls about the apex of `SphHemiCone α` are discs. That is the analogue of
  `HypConeBall`'s polar homeomorphism, with the radius `tan (rad x)`: the map
  `x ↦ tan(rad x) · e^{2πi·dirOf x/α}` is a continuous bijection `SphHemiCone α → ℂ`. It is
  proper because the preimage of the closed disc of radius `ρ` is `closedBall apex (arctan ρ)`,
  which is compact since `arctan ρ < π/2`. It sends `ball apex R` onto the disc of radius
  `tan R` for `R < π/2`, and for `R ≥ π/2` the ball is everything, because `rad x < π/2`
  (`rad_lt`). This is T-bbs-s7-sph-cone-ball, ready, independent of T-bbs-s7-itemize-every.
- Then small static cylinders in the chart give open `U ∋ x`, `U ≃ₜ ℝ³`, whose caps are discs for
  the chart's causality. These are « local cylinders »: the futures are `C.Iplus V {x}`, `V` the
  chart source, not `C.Iplus ⊤ {x}`. One more lemma is needed there. `StaticCylinder` computes the
  caps for `staticCausality X` over `univ`, while `ChartIso` gives the futures relative to the
  chart image `W`, so the static futures in `W` must agree with the `univ` formula on a cylinder
  whose causal diamond lies in `W`. This is T-bbs-s7-local-cylinder, planned on the ball target.
- *Global half.* The definition of record asks for disjoint space-like surfaces `S₋, S₊ ≃ₜ T`
  with `S₋ ⊆ I⁻(S₊)` and `I^±(p) ∩ S± = ∂±C`. A local bump of the slice `S₀` cannot supply both,
  since a local bump up and a local bump down agree with `S₀` off the bump and so meet. `S±` must
  therefore be global push-offs of `S₀`, which is what a splitting `M ≈ S × ℝ` with space-like
  levels gives (`bbscor:splitting`, T-bbs-s6-cauchy, which rests on bbsprop:ghtime,
  T-bbs-s6-ghtime, needs-ruling, the author's).
- Two further conditions appear. The cap equality is global, so it needs `I⁺(p) ∩ S₀ = ∅`, that
  is `S₀` achronal, and it needs the global future of `p` to agree near `p` with the chart's.
  Without strong causality at `p`, points returning arbitrarily close to `p` above `S₀` break that
  agreement. Both hold when `S₀` is a Cauchy surface of record of a member of the Cauchy class
  (T-bbs-s6-cauchy-sc-assembly for strong causality).
- The reading proposed for « a spacelike slice through $p$ » is therefore a Cauchy surface of
  record through `p` of a globally hyperbolic singular AdS spacetime of record. A weaker form
  (achronal, strongly causal at `p`, with a global push-off) is to be examined when the target is
  specified. Near `p`, `S₀` is a 1-Lipschitz graph in the static chart (StaticGraph), and the
  push-offs are graphs `f ± δχ` there. Whether `C¹` space-likeness of record survives the bump at
  a line point is open. This is T-bbs-s7-cylindrical-general (planned, planner), and it marks the
  row.

**§ 3. The rest of § 7, and the other BBS rows [r].**
- `bbscor:hs_sphere_lemma_surgery_key_spacetime`: rests on `bbslem:surgery_key`
  (T-bbs-s7-surgery-key, on the author's T-3p1-theta-graduate) and on the general form of § 2. It
  is planned as T-bbs-s7-surgery-cor. `bbsprop:example` is its converse and comes after it; no
  target yet.
- `bbsrem:causally_regular_hs_sphere_containing`: its Lean is the scaffold `TheoremMTheta`, so it
  waits on T-3p1-theta-graduate. No change.
- `bbsprop:pp` (§ 7.3): BTZ-type singularities over the convex core of a quotient
  `Ω/π₁(S)`. Every step is cited: the domain Ω (« In \cite{barbtz1,barbtz2, bks} it is proved »),
  the face `F` (« By~\cite{bks,bb_hand} »), and the injectivity of the normal evolution
  (\cite{bb_wick}). The hub has no convex core, no limit set, no dual plane, and no gluing of
  κ-structures (T-bbs-ads-btz-lines, item (iii)).
- Under DEC-213 (factorisation, as DEC-215 and DEC-289) the cited existence results become named
  cited inputs. That is the master's delegated call. Even then, the quotient and the local model
  `M(γ₁, γ₂)` at a BTZ-type line are missing. T-bbs-s7-pp is planned, owner planner, not
  closer-sized.
- § 3.7 (T-bbs-ads-wedge-chart, T-bbs-ads-btz-lines), §§ 4–5 W4 (T-bbs-s45-hs-classification on
  T-bbs-ds-isotropic and DEC-215's orbit package), T-bbs-ctc-vertex-curves (N13 § 3, two regimes
  open) and T-bbs-vertex-germ-rigidity-general (N14 § 1, the parabolic case): their evidence names
  the missing piece in each, and nothing landed since that supplies one. No change.

### What would settle this entry

- **§ 1:** a later DEC row of the author reading the remark as `M(S)`-only. That would let
  T-bbs-s7-itemize-every mark the row. Otherwise the row is marked only by
  T-bbs-s7-cylindrical-general.
- **§ 2, local half:** `SphConeBall.lean` compiled. *Refuted* if `tan ∘ rad` failed to be
  proper, which would need a closed ball `closedBall apex r` with `r < π/2` to be non-compact;
  `isCompact_closedBall_apex` says otherwise.
- **§ 2, global half:** a singular AdS spacetime of record with an achronal space-like surface
  of record through `p` that has no pair of disjoint push-offs `S±` with `S₋ ⊆ I⁻(S₊)`. That would
  show the Cauchy reading is needed, not just convenient. Or a proof from the splitting.
- **§ 3, `bbsprop:pp`:** a DEC row on the cited inputs, and a gluing of κ-structures in lean-gx.

## N49 (2026-12-05) — after `CylindricalEvery`, `SphConeBall` and `LocalCylinder`: two BBS routes that wait on no ruling; a closed hyperbolic cone surface is the double of a hyperbolic triangle, built like the spherical one and without gluing metric spaces, and its first piece (the triangle and the isometries of `S_n` the double needs) is ready; at a space-like singular point of degree `2k` each isotropic direction is developed by exactly `k` points of the link, so in degree `2` the isotropic leaf germs at the apex are two, one future and one past

*The planner's entry (plan of 2026-12-05, BBS, forty-second), for the new targets
T-bbs-hyp-triangle and T-bbs-ds-isotropic-apex-dirs (ready), T-bbs-hyp-triangle-double and
T-bbs-big-bang-sphere (planned), and the refinement of T-bbs-ds-isotropic-spacelike. **[p]**
quotes `papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration of lean-gx or
lean-causal at the hub's `HEAD` d5f6f780, with file and line. **[r]** is the planner's reasoning,
checked against the declarations it names, not compiled. T-ett-geroch-engine-strict,
T-bbs-s6-ghtime, T-3p1-theta-graduate and OQ-175 are untouched. No earlier entry is edited.*

### Sources

- [p] l.2231–2233 (`bbsrem:easy_construct_singular_hyperbolic`): « It is easy to construct
  singular hyperbolic spheres, \textit{i.e.} Big Bang or Big Crunch: take for example the double
  of a hyperbolic triangle. The existence of interactions of a white hole with black hole is
  slightly less obvious. »
- [p] l.2026–2028: « Future oriented isotropic directions defines two oriented line fields on the
  regular part of $T$, defining two oriented foliations. Since we assume that $\Sigma$ is causal,
  space-like singularities have degree $2$, and these foliations extend continuously on
  sigularities (but not differentially) as regular oriented foliations. »
- [p] l.840: « Finally, observe that the extremities of the arcs $i^\pm(\ell(p))$ are precisely
  the fixed points of $\Gamma_p$. »
- [l] `lean-gx/GX/Lorentz/FuchsianSpacetime.lean` l.91: « **A closed cone surface** instance is not
  built (N45 § 7: it needs a gluing or a cocompact group). »
- [l] `lean-gx/GX/BBS/HSIsotropicFoliation.lean` l.69–70, SCOPE: « **(b) Not here.** The extension
  at degree-2 space-like singular points (l.2027–2028) ».
- [l] `lean-gx/GX/Lorentz/HypConeSurface.lean` l.117–118: « def hypGn : Subgroup (KAmb 2 ≃ₗ[ℝ]
  KAmb 2) := kGroup (-1) 2 ⊓ MulAction.stabilizer (KAmb 2 ≃ₗ[ℝ] KAmb 2) adsNormalVec »;
  `FuchsianChart.lean` l.1079: « noncomputable def adsNormalVec : KAmb 2 := (0, (1, 0)) ».
- [l] `lean-gx/GX/BBS/KappaModel.lean` l.140–141: « def kTime (κ : ℝ) (p v : KAmb d) : ℝ := if κ ≤ 0
  then p.1 * v.2.1 - v.1 * p.2.1 else v.2.1 »; l.393–394: « theorem kLin_mem_kGroup (κ : ℝ) {A :
  Causal.Minkowski d ≃ₗ[ℝ] Causal.Minkowski d} (hA : A ∈ Causal.Flat.lorentz d) : kLin A ∈ kGroup κ
  d »; l.353: « kLin A p = (p.1, A p.2) ».
- [l] `lean-gx/GX/Spherical/TroyanovTriangle.lean` l.24–25: « The double: `GX.SphTriangle.TriDouble`
  (`𝕊²` as a space), its fold onto the triangle `GX.SphTriangle.fold`, the cone charts
  `GX.SphTriangle.Φ` (`C_{θ_i} ⊇ V_i → TriDouble`) ».
- [l] `lean-gx/GX/BBS/HSSingularities.lean` l.1368: « (`GX.linkCover_add_one`), so one turn of
  `ℓ(p)` is `δ²` »; l.1391–1392: « theorem linkCover_eq_linkCover_iff (θ : TpHS p ≃ₗ[ℝ] ℂ) {s t :
  ℝ} : linkCover p θ s = linkCover p θ t ↔ ∃ n : ℤ, t = s + 2 * n ».
- [l] `lean-gx/GX/BBS/HSRemarkReadings.lean` l.485: « In degree `k ≠ 0`, `D` is onto »
  (`GammaLinkCircle.IsLiftedDev.range_eq_univ`, l.486).
- [l] `lean-gx/GX/BBS/PositiveDeflection.lean` l.129–132, `IsLiftedDev.factor_lifts`: « ∃ ρ :
  GammaP C.pt, ∀ t, linkCover C.pt θ (g t) = ρ • linkCover C.pt θ t ».
- [l] `lean-gx/GX/BBS/HSIsotropic.lean` l.294–296, `isoDir_lorentz`: « ∃ c : ℝ, 0 < c ∧ (A :
  Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) (isoDir ε σ) = c • isoDir ε ((A : Causal.Minkowski 2
  ≃ₗ[ℝ] Causal.Minkowski 2) σ) ».
- [l] `lean-gx/GX/BBS/IPm.lean` l.2391–2393: « theorem GammaLinkCircle.IsDevAlong.preimage_iPlus (hd
  : C.IsDevAlong E d) : d ⁻¹' GX.iPlus C.pt = E ⁻¹' C.iPlusL := hd.preimage_eq fun A _ =>
  smul_mem_iPlus_iff A ».

### Outcome

**§ 0. What is not in reach, unchanged [r].** Every § 6–7 target named in the dispatch was
re-read against the files landed since N48. § 6 (`T-bbs-s6-stable`'s « if », `T-bbs-s6-cauchy`,
`T-bbs-s6-static-maximal`, `T-bbs-s6-uniqueness-remark`, `bbscor:splitting`) still waits on the
engine or on a cone-field Causality (N43 §§ 1, 6). § 3.7 (`T-bbs-ads-wedge-chart`,
`T-bbs-ads-btz-lines`) still has no chart at a space-like line: every static-chart declaration
assumes a time-like line, and `LocalCylinder` changes nothing there. `T-bbs-ctc-vertex-curves`
and `T-bbs-vertex-germ-rigidity-general` keep N14 § 1's open parabolic case. The remaining piece
of `bbslem:CTC` that the curation names (CTCSingular SCOPE (a): the de Sitter conclusion when the
curve meets a ray over `𝒮`) needs the trapping of l.1076–1078 read at a ray over a time-like or
light-like singular point. There the curve of record is read in an arbitrary local model `φ`
(`SingularChartStructure.IsCurve`, FutPast.lean l.474), while the time function is `Q`
relative to the vertex of `e(Σ)`. Relating the two needs a line-germ comparison that is not
written. It is not proposed here. Two routes remain, both new and both free of the author's
questions.

**§ 1. A closed hyperbolic cone surface: the double of a hyperbolic triangle [r].**
- The paper names the construction (l.2232). N45 § 7 recorded it as « not cheap », on the ground
  that it « needs a gluing of metric spaces along geodesic boundaries ». That ground does not hold
  for the structure of record. `HypConeStructure` is a chart structure, and its metric is a
  separate datum (`IsConeMetric`, DEC-289). The spherical double `TroyanovTriangle` (and
  `TroyanovPolygon`) builds the analogous `(SO(3), 𝕊²)` cone sphere from charts alone: `𝕊²` as the
  double of a disc, a fold, and polar cone charts. Its hyperbolic analogue is the same
  construction with `S_n`'s upper sheet for `𝕊²`.
- In the Klein picture the hyperbolic triangle is a Euclidean triangle in the unit disc, so the
  disc homeomorphism (the gauge rescaling of `TroyanovTriangle`'s `eK`) applies unchanged.
- The isometries. The double's chart changes are products of two reflections in the sides, as in
  the spherical case (`R_i σ_{i+2} R_i⁻¹ = ρ`, `R_i σ_{i+1} R_i⁻¹ = rot(2α_i) ρ`, TroyanovTriangle
  l.51–52, l.507). They must lie in `G_n`. The library has only the rotations `snRot` in `G_n`
  (HypConeSurface l.601). Every element of `SO₀(1,2)` of the `(x₀, y)`-plane enters `G_n` in one
  step, as follows.
  - Let `τ` be the swap `(x₀, (t, y)) ↦ (t, (x₀, y))` of `KAmb 2`, and `A ∈ Causal.Flat.lorentz 2`
    acting on `(t, y)`. Then `τ ∘ kLin A ∘ τ` acts as `A` on `(x₀, y)` and fixes `t`, hence fixes
    `adsNormalVec = (0, (1, 0))`.
  - It is in `kGroup (−1) 2`. `kForm (−1) = x₀² + t² − ‖y‖²` and `kMetric (−1)` are symmetric in
    `x₀ ↔ t`. The determinant is that of `kLin A`. `τ` reverses `kTime (−1)`:
    `kTime (τp) (τv) = t v₀ − v_t x₀ = −kTime p v`. So `τ` sends future vectors to past ones,
    `kLin A` (in `kGroup` by `kLin_mem_kGroup`) keeps the past cone, being linear and keeping the
    future one, and `τ` brings it back.
  - So `A ↦ τ (kLin A) τ` is a group morphism `lorentz 2 →* hypGn`, and `snRot c` is its value at
    `minkSpaceRot` (both fix `x₀` and `t`).
  - A reflection `σ_n` in a unit space-like `n` preserves `minkQ`, has determinant `−1`, and keeps
    the future cone: it fixes a future time-like `u ∈ n^⊥`, so `⟨σ_n v, u⟩ = ⟨v, u⟩ < 0`. A product
    of two such reflections is therefore in `lorentz 2`.
- The triangle, from its angles `α_i > 0` with `Σ α_i < π`. Take unit space-like normals `n_k`
  with `⟨n_i, n_j⟩ = −cos α_k`: put `n_1`, `n_2` in the space plane, solve for the space part of
  `n_3`, and fix its time part from `minkQ n_3 = 1`. Then `t_3² = b² + c² − 1`, positive exactly
  under the hyperbolic condition. Hence `T = {z ∈ ℍ²₊ : ∀ k, 0 ≤ ⟨n_k, z⟩}`, with vertices
  `v_i ∈ ℍ²₊` and angle `α_i` at `v_i`. This is the analogue of `exists_sphTriangle`
  (TroyanovTriangle l.558).
- This first piece, the group and the triangle, is one dispatch: **T-bbs-hyp-triangle**, ready.
  The double is the second: **T-bbs-hyp-triangle-double**, planned on it. It is a
  `HypConeStructure` on a compact T2 space homeomorphic to `𝕊²`, with three cone points of
  angles `2α_i`. With it, `M(D(T))` is a particle structure with three particles and a singular
  AdS spacetime (FuchsianParticle `fuchsK_isParticleStructure`, `isSingularAdSSpacetime_fuchsK`).
  That is the first instance of § 7's lemma with more than one particle, and the first closed one.
- The cone metric of the double (`IsConeMetric`, geodesic, hence the Cauchy class through
  `FuchsianSpacetime`) is not asked of the double target; it is a later step.
- The double also reaches `bbsrem:easy_construct_singular_hyperbolic`'s first sentence once it is
  read as a singular HS-surface. The upper sheet of `S_n` maps to `ℍ²₊ ⊂ HS²` by `τ`, and a cone
  point of angle `2α` reads as the apex of `𝔢(L)`, `L` elliptic of that angle
  (`exists_elliptic_coneAngle`, EllipticAngle). That bridge is **T-bbs-big-bang-sphere**, planned,
  owner planner. The row's second sentence, the white hole–black hole interaction of l.2233–2253,
  is a cut-and-glue on the quotient `Σ_m`. It has no route yet, so the row is not marked by these
  targets alone.

**§ 2. The isotropic directions at a space-like apex [r].**
- Let `C` be a `(Γ_p, ℓ(p))`-circle at `p ∈ dS²` with an oriented lifted developing pair
  `C.IsLiftedDev θ E D (δ^{2k} g)`, `k ≥ 1`, `g x₀ = x₀` (degree `2k`).
  - `D` is onto (`range_eq_univ`), so some `s₀` has `D s₀ = x₀`, and then
    `D (s₀ + 1) = δ^{2k} (g x₀) = x₀ + 2k` (`GTilde.delta_zpow_apply`).
  - `D` is an increasing homeomorphism of `[s₀, s₀ + 1)` onto `[x₀, x₀ + 2k)`. That interval holds
    exactly `k` lifts of every direction of `ℓ(p)` (`linkCover_eq_linkCover_iff`: one turn is `2`).
  - `E` is a bijection of `[s₀, s₀ + 1)` onto `L` (`IsPeriodicCover`).
- Read on `L`, this needs a `Γ_p`-invariant set of directions, through `IsDevAlong.preimage_eq` as
  for `iPlusL`.
  - Take `isoLinkDirs ε p = {dirOf p (isoDir ε p), dirOf p (−isoDir ε p)}`, the two directions at
    `p` along the `ε`-isotropic line.
  - Each of the two points is fixed by every `A ∈ Γ_p`: `isoDir_lorentz` at `σ = p = A p` gives
    `A (isoDir ε p) = c • isoDir ε p` with `c > 0`, and linearly the same for `−isoDir`. These are
    the extremities of l.840.
- Conclusion: `C.isoL ε := {x | chartAt x x ∈ isoLinkDirs ε C.pt}` has exactly `2k` points, `k`
  developing onto the future direction and `k` onto the past one. In degree `2` there are exactly
  two, one future and one past. That is item (i) of T-bbs-ds-isotropic-spacelike at the link.
- Its HS² half: for `0 < t < π/2`, `arcPt p w t ∈ isoLeaf ε p` iff
  `dirOf p w ∈ isoLinkDirs ε p`.
  - `arcPt p w t = [cos t · p + sin t · w]`, and `isoLeaf ε p = {[p + s n]}`. So for
    `w = ±isoDir ε p` the arc is the half-leaf with `s = ± tan t`.
  - Conversely `tpMk p` of a point of the leaf is a multiple of `tpMk p n`.
  - So the segments of `𝔢(L)` over the points of `C.isoL ε` develop onto the `ε`-leaf of `p`,
    and no other segment does.
- This is **T-bbs-ds-isotropic-apex-dirs**, ready, independent of § 1 (another file, another
  layer).
- Left in T-bbs-ds-isotropic-spacelike: (ii) the leaf relation of `𝔢(L)` extended by the apex;
  (iii) a foliation chart at the apex.
- (iii) has a route in degree `2`, not written here beyond its idea. In null coordinates `(u, v)`
  at `p` the holonomy is the boost `(u, v) ↦ (λu, λ⁻¹v)`, which fixes both null lines. Gluing a
  sector across a space-like ray by it gives the leaf-constant coordinate `v′ = v` before the cut
  and `λ^{∓1} v` after it. `v′` is continuous and not differentiable at the null line, which is
  the printed « continuously (but not differentially) ».

### What would settle this entry

- **§ 1, first piece:** `HypTriangle.lean` compiled, with the morphism into `hypGn`, the reflection
  products in `lorentz 2`, and `exists_hypTriangle` at `α = (π/4, π/4, π/4)`. *Refuted* if
  `τ ∘ kLin A ∘ τ` failed the time-orientation clause of `kGroup`. That would need a future causal
  `v` at `p` with `kTime (τp) (τv) ≠ −kTime p v`, against the definition (KappaModel l.140–141).
- **§ 1, the double:** a `HypConeStructure` on the double with `T2Space`, `CompactSpace` and a
  homeomorphism to `𝕊²`. *Refuted* if a chart change across a side is not a product of two
  reflections; the spherical file shows it is (TroyanovTriangle l.51–52).
- **§ 2:** `HSIsotropicApex.lean` compiled, with `ncard (C.isoL ε) = 2k` at
  `exists_spacelike_degree_two_mul` (`k = 1`, both signs) and at the `k = 2` cover. *Refuted* by a
  degree-`2` link with a point developing onto a null direction twice in one period. That would
  contradict `D (s₀ + 1) = x₀ + 2` with `D` strictly increasing.

## N50 (2026-12-05) — after `HypTriangle`, `HSIsotropicApex` and `HypTriangleDouble`: the distance of the double is explicit and is a cone metric in two steps; a hyperbolic cone structure is a singular HS-structure through the swap `τ`, its cone points being apices of elliptic suspensions in a second step; the leaves ending at a space-like apex are whole leaves of the regular part

*The planner's entry (plan of 2026-12-05, BBS, forty-third), for the new targets
T-bbs-hyp-double-dist, T-bbs-hyp-cone-hs and T-bbs-ds-isotropic-apex-leaf (ready),
T-bbs-hyp-double-cone-metric and T-bbs-hyp-cone-hs-apex (planned), and the refinements of
T-bbs-big-bang-sphere and T-bbs-ds-isotropic-spacelike. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration or docstring of
lean-gx or lean-causal at the hub's `HEAD` 3c0c9d0c, with file and line. **[r]** is the planner's
reasoning, checked against the declarations it names, not compiled. T-ett-geroch-engine-strict,
T-bbs-s6-ghtime, T-3p1-theta-graduate and OQ-175 are untouched. No earlier entry is edited.*

### Sources

- [p] l.2187–2189 (`bbsthm:thierry` (3)): « There is no de Sitter region, and only one hyperbolic
  region, which is a singular hyperbolic sphere - if the time-like region is a future one, the
  singularity is called a Big Bang; if the time-like region is a past one, the singularity is a
  Big Crunch. »
- [p] l.2232–2233: « It is easy to construct singular hyperbolic spheres, \textit{i.e.} Big Bang
  or Big Crunch: take for example the double of a hyperbolic triangle. »
- [l] `lean-gx/GX/Lorentz/HypTriangleDouble.lean` l.63–66, SCOPE (a): « **(a) No metric.** The
  cone metric of the double (`IsConeMetric`, a geodesic distance, hence the Cauchy class of
  `M(D(t))` through `GX.Lorentz.FuchsianSpacetime` and the `M(S)` forms of
  `bbsrem:itemize_spacelike_slice_through` in `GX.Lorentz.CylindricalEvery`) is not built »;
  l.69–70, SCOPE (b): « the reading of « Big Bang or Big Crunch » as an HS-surface (the bridge
  `S_n ⊃ ℍ²₊ → HS²`) is T-bbs-big-bang-sphere ».
- [l] `lean-gx/GX/Lorentz/HypConeSurface.lean` l.780–782 (`IsConeMetric`): « every point has a
  neighbourhood on which the distance is the model distance read in one chart, an atlas chart (the
  distance `GX.hypSnDist` of `S_n`) or a cone chart (the distance of `HypPlaneCone α`) ».
- [l] `lean-causal/Causal/Static.lean` l.111–112: « A **geodesic** metric space: any two points
  `x, y` are joined by a map `g` on `[0, 1]` with `d(g s, g s') = |s − s'| · d(x, y)`. »
- [l] `lean-gx/GX/Lorentz/FuchsianSpacetime.lean` l.36–37: « « complete » is stated in Lean as
  [CompleteSpace S] [Causal.GeodesicSpace S] (and [ProperSpace S] where lean-causal's global
  hyperbolicity is used) ».
- [l] `lean-gx/GX/BBS/HSSuspension.lean` l.1455–1458 (`IsSingularHSSurface`): « every point of `𝒮`
  has a neighbourhood HS-isomorphic to an open subset of the suspension `𝔢(L)` of a
  `(Γ_p, ℓ(p))`-circle `L`. »
- [l] `lean-gx/GX/BBS/HSIsotropicApex.lean` l.68–69, SCOPE (c): « **(c) Not here.** Items (ii) and
  (iii) of `T-bbs-ds-isotropic-spacelike`: the leaf relation extended by the apex and a foliation
  chart at the apex. »

### Outcome

**§ 1. The cone metric of the double [r].**
- No spherical template. No file of `GX/Spherical` puts a metric on a Troyanov double (the only
  `dist` there is `S3Model.lean` l.154, an invariance of the round metric). So the metric is new
  work, not a port.
- The distance is explicit because `T` is convex. Let `f` be the fold and `d` the hyperbolic
  distance of `ℍ²₊`.
  - On one closed sheet the distance is `d(f y, f y')`.
  - Between the sheets it is `min over e ∈ ∂T of d(f y, f e) + d(f e, f y')`. A path between the
    sheets crosses `∂T` first at `z₁` and last at `z₂`; folded, its length is at least
    `d(f y, z₁) + d(z₁, z₂) + d(z₂, f y') ≥ d(f y, z₁) + d(z₁, f y')`, and the right-hand side is
    realised by two segments, which stay in `T` because `T` is cut out by linear inequalities on
    the hyperboloid.
  - `∂T` is the fold of the equator `{height = 0}` of `HypDouble = 𝕊²`, which is compact, so the
    minimum is attained and continuous in `(y, y')`.
- The metric axioms are elementary. The triangle inequality splits by the signs of the three
  heights and uses only the triangle inequality of `ℍ²` and `d ∘ f ≤ dist`.
- The metric must induce the topology of record. Continuity of the distance on `𝕊² × 𝕊²` plus
  compactness make the identity a homeomorphism, and `MetricSpace.replaceTopology` keeps the
  existing topology definitionally, so `coneStructure` needs no transport.
- Geodesics: one sheet, the hyperboloid arc `(sinh((1−s)D) z + sinh(sD) w)/sinh D`, already in
  the library for `HypPlaneCone`; across the sheets, two legs through a minimising boundary point.
  Proper and complete come from compactness.
- That is one dispatch: **T-bbs-hyp-double-dist**, ready.
- The local isometry is the second: **T-bbs-hyp-double-cone-metric**, planned on it.
  - Off the vertices, `compare` already reads every atlas chart as `g ∘ devK k`. What remains is
    that the distance is `d(devK k ·, devK k ·)` on a small ball: on one sheet by definition,
    across side `k` by the reflection `σ_k`, which fixes side `k`.
  - At `v_i` the minimum over the two sides through `v_i` is the law of cosines with angle
    `θ + θ'` or `2α_i − θ − θ'`, capped at `π` (where the vertex itself is the minimiser,
    `r + r'`). This is the distance of `HypPlaneCone (2α_i)` in polar coordinates about `v_i`.
    The library's `hypLaw_add_le` is exactly this unfolding inequality.
  - Then `FuchsianSpacetime`, `FuchsianCausality` and `CylindricalEvery` apply to `M(D(t))`:
    compact Cauchy slices, global hyperbolicity, the Cauchy class. That is the first closed
    member of the Cauchy class with three particles.

**§ 2. The Big Bang sphere: the bridge `S_n → HS²` [r].**
- `G_n ≅ SO₀(1,2)`. `hypGnOfLorentz` is injective; it is also onto.
  - An element `g` of `G_n` fixes `n` and keeps the form, so it keeps `n^⊥ = {t = 0}`.
  - Its restriction there keeps `minkQ` and has determinant `det g = 1`.
  - It maps a point of the upper sheet to the upper sheet: by `kGroup`'s time clause at
    `p ∈ S_n` with `v = n`, where `kTime p n = x₀`. So it is orthochronous and lies in
    `lorentz 2`, and `τ (restriction) τ = g`.
- `S_n → HS²`, `x ↦ [x₀, y]`, is an equivariant open embedding of both sheets onto
  `ℍ²₊ ∪ ℍ²₋`. Antipodal points go to opposite rays, so the map is injective on both sheets.
- So every hyperbolic cone structure gives a singular HS-structure with the same singular set.
  For a structure of record (upper, DEC-290) every chart value is future time-like. Hence there
  is no de Sitter point and only the future hyperbolic region: the Big Bang reading of
  l.2187–2189. This is **T-bbs-hyp-cone-hs**, ready, independent of § 1.
- The cone points. `IsSingularHSSurface` asks each singular point to be an apex of some `𝔢(L)`.
  - At the pole `p`, the elliptic circle `L` of cone angle `θ` (`exists_elliptic_coneAngle`) has
    developing map the covering of `ℓ(p)` and holonomy a rotation.
  - The polar point `(r, φ)` of `HypPlaneCone θ` goes to `BiSusp.mk (E(ψ φ)) (arctan (tanh r))`.
    The ray `cosh r · p + sinh r · u` equals `cos t · p + sin t · u` exactly when
    `tan t = tanh r`, so the sector chart and the cone chart agree up to one element of `Γ_p`.
  - Then the double is a singular HS-surface homeomorphic to `𝕊²`, three elliptic apices, no de
    Sitter region: a Big Bang. This is **T-bbs-hyp-cone-hs-apex**, planned on
    T-bbs-hyp-cone-hs (it is an isomorphism of the structure that target defines).
  - T-bbs-big-bang-sphere becomes the umbrella of the two. The second sentence of the row
    (l.2233–2253) still has no route.

**§ 3. The leaves at a space-like apex [r].**
- Item (ii) of T-bbs-ds-isotropic-spacelike in the model `𝔢(L)`, `p ∈ dS²`.
  - In a cone chart the point over `σ` at height `t` is `[cos t · p + sin t · W σ]`.
  - When `σ ∈ isoL ε`, `W σ = c n + λ p` with `c > 0`. Here `λ` does not depend on the chart,
    since `Γ_p` fixes `p` and scales `n` positively. So the point is
    `[(cos t + λ sin t) p + c sin t · n]`.
  - It lies on the `ε`-leaf of `p` for `0 < t < t*`, where `cos t* + λ sin t* = 0`. At `t*` it
    is the null point `[n]`. Beyond, it is on the leaf of `−p`.
  - So the regular de Sitter points developing onto the leaf of `p` are `#(isoL ε)` initial
    segments of radial segments.
- Each is a whole leaf. An arc from it stays in one chart on the leaf of `p`, so its directions
  stay in the finite set `isoL ε`. The arc is connected, so it stays over one `σ`.
- With the apex adjoined to these leaves, the extended relation is an equivalence relation. Its
  class at the apex is the apex and those leaves: in degree `2`, two leaves, one future and one
  past. The relation is a definitional choice (DEC-213). This is
  **T-bbs-ds-isotropic-apex-leaf**, ready, independent of §§ 1–2.
- Item (iii), the foliation chart, stays in T-bbs-ds-isotropic-spacelike. Its boost route
  (N49 § 2) needs the cut-and-glue description of degree-2 `𝔢(L)` read against the cone charts,
  which is not written.
- T-bbs-ds-isotropic-total is done (9c3654d2). Nothing of it is left.

### What would settle this entry

- **§ 1, first step:** `HypTriangleDoubleMetric.lean` compiled, with `MetricSpace`,
  `ProperSpace` and `Causal.GeodesicSpace` instances on `t.HypDouble` inducing its topology of
  record, at `α = (π/4, π/4, π/4)`. *Refuted* by two points on opposite sheets whose distance is
  not realised through `∂T`. That would need a shortest path crossing `∂T` more than once that is
  shorter than its folded two-segment replacement, against the folding inequality.
- **§ 1, second step:** `t.coneStructure.IsConeMetric` compiled. *Refuted* at a vertex if the
  distance across the two sides were not the cone distance of angle `2α_i`.
- **§ 2:** `HypConeHS.lean` compiled, with `hypGnOfLorentz` onto and the toHS of the double
  having an empty `regDeSitter`. *Refuted* by an element of `G_n` exchanging the sheets. That
  would contradict `kGroup`'s time clause at `v = n`.
- **§ 3:** `HSIsotropicApexLeaf.lean` compiled, with the apex class equal to the apex and two
  leaves on both degree-2 instances. *Refuted* by a leaf of the regular part meeting two
  radial segments over distinct isotropic points.

## N51 (2026-12-05) — after `HypTriangleDoubleMetric`, `HypConeHS`, `HypTriangleDoubleCone`, `HypConeHSApex` and `HSIsotropicApexLeaf`: `bbsthm:thierry` is reached from below by its cases, not its proof; two pieces wait on no ruling and on each other not at all, the BTZ-like HS-sphere `𝔢(L)` (the paper's `Σ_m`, the instance of case (2)) and the three regions of § 5's opening; the white hole–black hole sentence has a route, a quadrilateral of `dS²` with two side pairings; item (iii) of the isotropic foliations stays planned

*The planner's entry (plan of 2026-12-05, BBS, forty-fourth), for the new targets
T-bbs-btz-hs-sphere and T-bbs-hs-regions (ready), T-bbs-thierry-cases, T-bbs-thierry-realised,
T-bbs-wbh-kite and T-bbs-apex-degree-zero (planned), and the refinements of
T-bbs-s45-hs-classification and T-bbs-ds-isotropic-spacelike. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration or docstring of
lean-gx at the hub's `HEAD` e7a56fb4, with file and line. **[r]** is the planner's reasoning,
checked against the declarations it names, not compiled. T-ett-geroch-engine-strict,
T-bbs-s6-ghtime, T-3p1-theta-graduate and OQ-175 are untouched. No earlier entry is edited.*

### Sources

- [p] l.1875–1877: « \item \textit{Hyperbolic regions:} They are the connected components
  of  the open subset $\HH^2(\Sigma)$ of $\Sigma$
  corresponding to the time-like regions $\HH^2_\pm$ of $\HS^2$. »
- [p] l.1884–1886: « \item \textit{De Sitter regions:} They are the connected components
  of  the open subset $\dS^2(\Sigma)$ of $\Sigma$
  corresponding to the time-like regions $\dS^2$ of $\HS^2$. »
- [p] l.1866–1868: « a photon is a point corresponding in every
  HS-chart to points in $\partial\HH^2_\pm$. Observe that a photon might be singular,
  \textit{i.e.} corresponds to a light-like singularity (a massless particle or an extreme
  BTZ-like singularity). »
- [p] l.2184–2185 (`bbsthm:thierry` (2)): « \textit{Interaction of black holes or white holes: }
  There is no past or no future hyperbolic region, and every de Sitter region is a
  either a disk containing a unique BTZ-like singularity, or a disk with an extreme BTZ-like
  singularity removed. »
- [p] l.2219–2220 (its proof): « If there is no future hyperbolic region, but one past hyperbolic
  region, and at least one de Sitter region,
  then there cannot be any annular de Sitter component »
- [p] l.2234: « Consider the HS-surface $\Sigma_{m}$ associated to the BTZ black hole
  $\mathcal{B}_{m}$. »
- [p] l.2246–2253: « These rays admit a first intersection point $\bar{q}'$ in the past of
  $\bar{q}$. […] If $\bar{q}'$ is well-chosen, $l'_{1}$ and $l'_{2}$ have the same proper time.
  Then we can glue one to the other by a hyperbolic isometry. The resulting spacetime is as
  required an interaction between a BTZ black hole corresponding to $\bar{p}$ with a white hole
  corresponding
  to $\bar{q}'$ - it contains also a tachyon of positive mass corresponding to $\bar{q}$. »
- [l] `lean-gx/GX/BBS/HSClassification.lean` l.78–80, SCOPE (a): « **(a) Not formalized:** the
  causal clauses (local futures of `e(Σ)`, § 3.6); that the BTZ-like
  and cuspidal / extreme BTZ-like types occur (Misner, space-like and light-like do:
  `exists_hasType_listed`) ».
- [l] `lean-gx/GX/BBS/HSCausal.lean` l.1200: « **A BTZ-like `𝔢(L)` has no CCC**: `btzTime` is a
  time function on its de Sitter region. »
- [l] `lean-gx/GX/BBS/HSApexDegree.lean` l.65–66, SCOPE (a): « The apex reading needs the
  developing map of `L′` onto `ℝP̃¹` (degree `≠ 0`); in degree
  `0` the lifted radial segment may leave every compact set of `L̃′`, and `G p = p′` is not
  proved. »
- [l] `lean-gx/GX/BBS/PositiveEvery.lean` l.707: « **Two links at `p̄` of one point: one at a
  time-like point, the other too.** » (`SingularHSStructure.IsApexLink.minkQ_lt_zero`).
- [l] `lean-gx/GX/BBS/PositiveEvery.lean` l.77: « In degree `0` at a space-like or light-like `p′`
  every clause is vacuous. »

### Outcome

**§ 1. What the new material unlocks for `bbsthm:thierry` [r].**
- The theorem's proof needs `bbsprop:hyphyp` and the classification of de Sitter regions, which
  need Poincaré–Hopf and Poincaré–Bendixson (DEC-215's orbit package, not created) and the
  length minimisation of `bbsprop:hypdegree0` (not covered by DEC-215, no route). None of that
  moved. So neither implication of the classification is closer-sized.
- What moved is the other direction: the cases are realised. Case (3) is the double
  (`HypConeHSApex`). Case (1) is the regular `HS²` itself: one de Sitter annulus `dS²` between the
  discs `ℍ²₋` and `ℍ²₊`; it is causal (`not_hasCCC_ofHSSurface_hs2`, HSIsotropicOrient l.524) and
  positive (`isPositive_ofHSSurface`, HSPositive l.615). Case (2) is `𝔢(L)` for a BTZ-like `L`
  (§ 2). Case (4) is the white hole–black hole sentence (§ 3).
- None of these can be *stated* as a case yet. The library has no hyperbolic region, de Sitter
  region or photon set of a singular HS-surface: only `regDeSitter` (HSIsotropic l.632), the
  photons of the regular part (`IsPhoton`, PhotonCircles l.1368) and `hsRegion` (l.1353). So the
  first piece is § 5's opening itself (§ 4 below), then the case predicates, then the instances.
- The case predicates need two readings, both definitional (DEC-213), none the author's:
  - « disk », « annulus »: an open region homeomorphic to `ℝ²`, resp. to `Circle × ℝ`; the
    de Sitter region of case (2) includes its BTZ-like point, which is a point of `dS²(Σ)`.
  - Case (2) read with the proof's « and at least one de Sitter region » (l.2219), and with one
    hyperbolic region present. Read literally, (2) holds of a Big Bang (no future or no past
    region, every one of zero de Sitter regions a disk) and of case (4), so the printed
    « mutually exclusive » would fail. With the proof's clause it holds.

**§ 2. The BTZ-like HS-sphere [r].**
- HSClassification SCOPE (a): the BTZ-like types are not known to occur. They are built like
  Misner (`exists_misner`, HSAntipodal l.1360). Take `p ∈ dS²`, `(A, g)` from
  `exists_gammaP_lift_fixed` (HSSingularities l.3249; `A ≠ 1`, `g` hyperbolic with a fixed point),
  and `t₀` with `linkCover p θ t₀ ∈ dsFutureDirs p` (non-empty: `isConnected_dsFutureDirs`, IPm
  l.893) in place of Misner's space-like direction. Swap `g` for `g⁻¹` if needed so that
  `t₀ < g t₀`. Then `exists_gammaLinkCircle_quotient_of_lt_apply` (QuotientCircle l.745) gives a
  circle whose lifted developing map is `ψ`, with range the component `J` of `{x < g x}` at `t₀`.
- The image of `J` is `dsFutureDirs p = iPlus p` (`iPlus_of_deSitter`, IPm l.2079).
  - Into: `J` holds no fixed point of `g`, so (`fixed_iff_null`, HSSingularities l.1779) no null
    direction. The image is connected and meets `dsFutureDirs`, which is clopen in the non-null
    directions. That is Misner's argument with the other sign.
  - Onto: the component of `linkCover⁻¹(dsFutureDirs p)` at `t₀` is connected and has no fixed
    point, so it lies in `J`; it maps onto `dsFutureDirs p`, a connected and simply connected arc
    over which the covering is trivial.
- So `C.HasType .btzPast`. With `dsPastDirs` it is `.btzFuture`.
- Its suspension is the instance of case (2).
  - `IsSingularHSSurface` (`DevData.isSingularHSSurface`, HSSuspension l.1474) and `≃ₜ 𝕊²`
    (`suspHomeomorph` l.1430, `hs2HomeomorphSph2`, HSModel l.1397).
  - No CCC: `not_hasCCC_of_btz` (HSCausal l.1201) with `ε = 1`. Its `hS` holds because
    `C.iPlusL = univ` (`HasType.iPlusL_iMinusL`, HSClassification l.734).
  - No singularity of degree `≥ 4`: a link of degree `≥ 4` at either apex would give `C`, or its
    antipode, that degree (`IsApexLink.degree_eq`, HSApexDegree l.929), against degree `0`.
  - Positive (`DevData.isPositive_iff`, PositiveEvery l.1065): `C.IsPositive`'s time-like and
    light-like clauses are vacuous at `p ∈ dS²`. Its space-like clause asks `f = δᵏ g'` with `g'`
    fixing a point and `k ≥ 2`, which cannot happen when `f` itself fixes a point.
- This is the paper's `Σ_m` (l.2234–2242) up to time orientation: `U` is a lune from `p` to `−p`,
  and `𝔢(L)` of `L` of type `.btzFuture` is `(U/⟨γ₀⟩) ∪ {p̄, −p̄}`. That identification is not
  asked; the target says « the BTZ-like HS-sphere ».
- That is one dispatch: **T-bbs-btz-hs-sphere**, ready.

**§ 3. The white hole–black hole sentence (l.2233–2253): a quadrilateral [r].**
- The printed construction is a cut and a glue inside `Σ_m`: two time-like segments `l′₁`, `l′₂`
  from `q̄` to `q̄′`, the outer part removed, `l′₁` glued to `l′₂` by a hyperbolic isometry.
- Read in `HS²` it is a polygon with side pairings.
  - `U` is a lune: every point of `U` lies on an open half great circle from `p` to `−p` inside
    `U`. So the kept region `R ∋ p̄` cut along the segment `[p̄, q̄]` develops onto a quadrilateral
    `Q = (p, q, q′, γ₀q)` of `dS²`, all four sides time-like.
  - The pairings are `γ₀ ∈ Γ_p`, `[p, q] → [p, γ₀q]`, and `h ∈ Γ_{q′}`, `[q′, q] → [q′, γ₀q]`.
    `h` is the boost fixing `q′` that moves one time-like direction to the other; it maps `q` to
    `γ₀q` exactly when the two sides have the same proper time, the printed « well-chosen ».
  - The vertex classes: `{p}` (a BTZ-like link, the wedge at `p` glued by `γ₀`), `{q′}` (a
    BTZ-like link of the other time orientation, glued by `h`), `{q, γ₀q}` (two wedges glued: the
    tachyon).
  - No hyperbolic point: `Q ⊂ dS²`. So the quotient is a sphere in case (4).
- The quotient of `Q` by its pairings is a singular HS-structure built from charts alone, as
  `HypTriangleDouble` built the double: interior charts, half-disc charts across a side through
  the pairing, cone charts at the three vertex classes.
- Pieces, each later one dispatch: (a) the data `p, q, q′, γ₀, h` with equal proper times,
  explicit in `HS²`; (b) the quotient space, T2, `≃ₜ 𝕊²`; (c) the singular HS-structure and the
  three links (two BTZ-like, one space-like of degree `2`); (d) causal and positive (the
  tachyon's sign, l.2253 « a tachyon of positive mass »).
- Not split here. **T-bbs-wbh-kite**, planned, owner planner. A notes entry writes (a)–(d)
  before any of them is ready.

**§ 4. The three regions of § 5's opening [r].**
- For `A : SingularHSStructure M`, `b : Bool` (`hypPiece b`, HSClassification l.129):
  - `A.hypPart b`: the regular points read in `hypPiece b` (by one chart, equivalently every
    chart, `region_eq_hsRegion`, PhotonCircles l.1357), and the singular points with a link at
    `p̄` (`IsApexLink`, HSPositive l.572) whose point is in `hypPiece b`.
  - `A.dsPart`: `regDeSitter`, and the singular points with a link at `p̄` at a point of `dS²`.
  - `A.photonPart`: the rest.
- Link independence at a time-like singular point: every link at `p̄` is time-like
  (`IsApexLink.minkQ_lt_zero`, PositiveEvery l.708), on the same side, through the move
  `B • p′ = p` of `exists_transfer` (PositiveEvery l.336; free at a time-like `p′`) and
  `HS.region_smul` (HSModel l.489). Hence `hypPart true`, `hypPart false` and `dsPart` are
  pairwise disjoint.
- What is not known: whether a degree-`0` singular point could have a space-like link and a
  light-like one (HSApexDegree SCOPE (a)). The definition takes `dsPart` first, so the three sets
  partition `M` by construction. That is a definitional choice (DEC-213), disclosed. The question
  itself is **T-bbs-apex-degree-zero**, planned, owner planner. Its likely route: the holonomy of
  the punctured germ is conjugated by the move, and hyperbolic and parabolic elements of `Γ_p`
  are not conjugate.
- Openness: `hypPart b` and `dsPart` are open. At regular points through the charts and the open
  pieces. At a singular point, the regular points of `𝔢(L)` near `p̄` read, in the cone charts, as
  `g • arcPt p w t` with `g ∈ Γ_p` and `t` small (`eventually_chart_lift'`, HSApexDegree l.329).
  `g` fixes `p`, and `arcPt p w t → p` uniformly over the compact set of directions. So they lie
  in the open piece of `p`, and an HS-isomorphism of germs moves chart values by elements of
  `SO₀(1,2)`.
- The regions are the connected components of `hypPart b` and `dsPart`.
- Instances: `ofHSSurface (HS 2)` (`hypPart b = HS.piece 2 (hypPiece b)`, `dsPart` the de Sitter
  piece, `photonPart` the two boundaries); the suspension of a time-like elliptic `L`
  (`exists_elliptic_coneAngle`, EllipticAngle l.181), with `p̄ ∈ hypPart true` and `−p̄ ∈ hypPart
  false`; a degree-2 space-like `L` (`exists_spacelike_degree_two_mul`, HSDegree l.1096), with
  `p̄ ∈ dsPart`.
- That is one dispatch: **T-bbs-hs-regions**, ready, independent of § 2 (another file, no import
  between them).
- After it: **T-bbs-thierry-cases** (planned): the predicates of cases (1)–(4) in the readings of
  § 1, pairwise exclusive, and `HS²` in case (1). For that, `ℍ²₊ ≃ₜ ℝ²` (the Klein disc) and
  `dS² ≃ₜ ∂ℍ²₊ × ]−1, 1[` (from `iotaChart`, PhotonCircles l.1052, and `rp1ToBdPlus`).
- Then **T-bbs-thierry-realised** (planned, in `GX/Lorentz` because the double is there): the
  double in case (3), and the BTZ-like HS-sphere of § 2 in case (2). Its de Sitter regions are the
  two cones `{t < t*(x)} ∪ {±p̄}`, discs.

**§ 5. Item (iii) of T-bbs-ds-isotropic-spacelike [r].**
- No closer-sized route yet. N49 § 2's boost idea, made precise:
  - On the punctured cone at a degree-2 space-like apex, the developing map covers a punctured
    disc about `p` once, with one seam ray, chosen space-like, where the null coordinates jump by
    the boost `(u, v) ↦ (λu, λ⁻¹v)`.
  - The leaf label `a` is `u` before the seam and `u/λ` after it. Each `ε`-leaf `u = c` meets the
    seam once, so `a` is constant on the leaves and continuous.
  - The transverse coordinate must be interpolated, `b = v · λ^{χ}` with `χ` a continuous
    function of the direction, from `1` after the seam to `0` on the leaf through `p̄`. It is
    strictly monotone along each leaf, so `(a, b)` is injective.
- Continuity at `p̄`, openness and the time orientation of DEC-280 (b) are each a real step.
  Nothing written settles their size. It stays in the planned target, with this sketch.

**§ 6. The rest of BBS [r].** Re-read against N49 § 0: unchanged. `bbsprop:hypdegree0`,
`bbsprop:hyphyp`, `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed` and `bbsrem:pospos`
wait on the orbit package or on length minimisation on cone surfaces. § 6 waits on the engine.
§ 7 waits on T-3p1-theta-graduate and T-bbs-s6-ghtime. § 3.7 has no chart at a space-like line.

### What would settle this entry

- **§ 2:** `HSBTZSphere.lean` compiled, with `HasType .btzPast` and `.btzFuture` at
  `isoBasePt`, and the suspension a causal, positive singular HS-surface `≃ₜ 𝕊²`. *Refuted* if
  the component `J` mapped onto a proper sub-arc of `dsFutureDirs p`. That would need a fixed
  point of `g` over a time-like direction, against `fixed_iff_null`.
- **§ 3:** a notes entry with the data `(p, q, q′, γ₀, h)` explicit, equal proper times
  checked. *Refuted* if no boost of `Γ_{q′}` maps `[q′, q]` to `[q′, γ₀q]` for any choice of
  `q′`. That would contradict the intermediate value theorem along the two printed rays.
- **§ 4:** `HSRegions.lean` compiled: the three sets pairwise disjoint and covering, `hypPart b`
  and `dsPart` open, and the three instances. *Refuted* by a time-like singular point with links
  on both sides, against `exists_transfer` and `HS.region_smul`.
- **§ 5:** a foliation chart at the apex of `exists_spacelike_degree_two_mul` (`k = 1`), or a
  proof that `(a, b)` is not open at `p̄`.

## N52 (2026-12-05) — after `HSBTZSphere`, `HSRegions`, `HSThierryCases` and `ThierryRealised`: the white hole–black hole quadrilateral is the double of a de Sitter triangle with three time-like sides, so case (4) needs no quotient and its data are rational; its tachyon is positive only in the paper's convention; the degree-`0` question of `HSApexDegree` SCOPE (a) has a holonomy route that does not need the apex reading; the cuspidal and extreme BTZ-like types are built like the BTZ-like ones; the Big Crunch is the antipode of the Big Bang

*The planner's entry (plan of 2026-12-05, BBS, forty-fifth), for the new targets T-bbs-wbh-data,
T-bbs-cusp-extreme-types, T-bbs-thierry-crunch (ready), T-bbs-wbh-double, T-bbs-wbh-circles,
T-bbs-wbh-apex, T-bbs-wbh-realised, T-bbs-thierry-extreme-realised (planned), and the refinement
of T-bbs-wbh-kite (split) and T-bbs-apex-degree-zero (its closer-sized part split off as
T-bbs-apex-degree-zero-holonomy, ready). **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration or docstring of
lean-gx at the hub's `HEAD` 8e11520a, with file and line. **[r]** is the planner's reasoning; the
numbers of § 1 were checked in exact rational arithmetic (a throwaway script, not kept), nothing
here is compiled. OQ-175, OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime and
T-3p1-theta-graduate are untouched. No earlier entry is edited.*

### Sources

- [p] l.2246–2251: « These rays admit a first intersection point $\bar{q}'$ in the past of
  $\bar{q}$. Let $l'_{1}$, $l'_{2}$ be the subintervalls in respectively $l_{1}$, $l_{2}$ with
  extremities $\bar{q}$, $\bar{q}'$: their union is a circle disconnecting the singular point
  $\bar{p}$ from the boundary of the de Sitter component. Remove the component of
  $\Sigma \setminus (l'_1 \cup l'_2)$ adjacent to this boundary. If $\bar{q}'$ is well-chosen,
  $l'_{1}$ and $l'_{2}$ have the same proper time. Then we can glue one to the other by a
  hyperbolic isometry. The resulting spacetime is as required an interaction between a BTZ black
  hole corresponding to $\bar{p}$ with a white hole corresponding to $\bar{q}'$ - it contains also
  a tachyon of positive mass corresponding to $\bar{q}$. » (line breaks of the source dropped)
- [p] l.1218–1220: « One of these components, denoted $W$, is contained in the future of $c$ and
  the past of $c_+$. Let $D$ be the other component, containing the future of $c_+$ and the past
  of $c$. Consider the closure of $D$, and »
- [p] l.1235: « On the other hand, a similar reasoning shows that the space-like singular line
  $c_+$ is \textit{negative}. »
- [p] l.915: « In other words, the singularity is positive if and only if for every $x$ in $I^+$
  we have $gx \geq x$. »
- [p] l.884: « If $I=i^+(\ell(p))$, then $L=i^+(L)$ and $i^-(L)=\emptyset$. The singularity is
  then called a \textit{future cuspidal singularity}. »; l.887–888: « If $I=i^-(\ell(p))$, then
  $L=i^-(L)$ and $i^+(L)=\emptyset$. The singularity is then called a \textit{extreme BTZ-like
  future singularity}. »
- [l] `lean-gx/GX/BBS/HSThierryCases.lean` l.262–263: « **Case (4), a white hole with a black
  hole** (l.2191–2192): no hyperbolic region, a past and a future BTZ-like singularity, extreme or
  not (at least one of each: the inclusive reading). »
- [l] `lean-gx/GX/Lorentz/ThierryRealised.lean` l.105–108, SCOPE (c): « The second alternative of
  case (2) (a disc with an extreme BTZ-like point removed) is not realised here: the extreme
  BTZ-like types are not shown to occur (`GX.BBS.HSBTZSphere` SCOPE (c)). The Big Crunch side of
  case (3) (a double charted in `ℍ²₋`) is not built (`GX.Lorentz.HypConeHSApex` SCOPE (d)). »
- [l] `lean-gx/GX/BBS/HSClassification.lean` l.78–79, SCOPE (a): « **(a) Not formalized:** the
  causal clauses (local futures of `e(Σ)`, § 3.6); that the BTZ-like and cuspidal / extreme
  BTZ-like types occur »
- [l] `lean-gx/GX/BBS/HSApexDegree.lean` l.65–66, SCOPE (a): « The apex reading needs the
  developing map of `L′` onto `ℝP̃¹` (degree `≠ 0`); in degree `0` the lifted radial segment may
  leave every compact set of `L̃′`, and `G p = p′` is not proved. »; its proof of `apex_reading`
  (l.561) uses the hypothesis `hD₀u : range D₀ = univ` only after the comment of l.677, « -- 7. the
  radial segment over `s = 0`: `G C.pt = C.pt′` »; steps 1–5 (l.570–676) end with « -- 5. one
  reading on the connected sheet » (l.657).
- [l] `lean-gx/GX/BBS/HSRegions.lean` l.75–78, SCOPE (a): « A singular point is in `dsPart` as soon
  as one link at `p̄` is at a point of `dS²`. Whether a degree-`0` point could also have a link at
  a light-like point is not known »
- [l] `lean-gx/GX/BBS/HolonomyBridge.lean` l.271: « A library-negative tachyon is positive in the
  paper's convention. » (`GX.GammaLinkCircle.IsSpacelikeNegative.isPositiveGlue`, l.272)

### Outcome

**§ 1. The quadrilateral is a double [r].**
- N51 § 3 read the construction as a quadrilateral `Q = (p, q, q′, γ₀q)` of `dS²` with the side
  pairings `γ₀ ∈ Γ_p` and `h ∈ Γ_{q′}`. Take the reflection `s` of `ℝ^{1,2}` that fixes `p` and
  `q′` and swaps `q` with `γ₀q` (it exists once `q′` is chosen on the axis of symmetry, which is
  also what makes the two glued sides of equal proper time, the printed « well-chosen »). Then
  `Q = T ∪ s T` with `T = (p, q, q′)`, and with `σ_e` the reflection in the side `e` of `T`:
  `γ₀ = s ∘ σ_{[p,q]}` and `h = s ∘ σ_{[q′,q]}`, while `s = σ_{[p,q′]}`. Read through `s` on the
  second half, the three side pairings become « glue each side of `T` to itself »: `Q/⟨γ₀, h⟩` is
  the double of `T`.
- So case (4) is built exactly like `HypTriangleDouble`: a sphere `Sph2` with a fold onto `T`, no
  quotient and no gluing of spaces. What changes is the model: `T` is a projective triangle of
  `dS²` with three time-like sides, the reflections are `minkRefl` in space-like unit normals
  (`lean-gx/GX/Lorentz/HypTriangle.lean` l.245, and `minkRefl_mul_mem_lorentz` l.362 for the chart
  changes), and the Klein disc is replaced by the affine chart `x = 1`.
- **Explicit data** (coordinates `mink3 t x y`, `lean-gx/GX/BBS/PhotonCircles.lean` l.143, `minkQ`
  of signature `(−, +, +)`):
  - vertices `v₀ = p = (0, 1, 0)` (`isoBasePt`), `v₁ = q = (−25/32, 5/4, 7/32)`,
    `v₂ = q′ = (−4/3, 5/3, 0)`, each with `minkQ = 1`;
  - inward unit normals (side `i` opposite `v_i`): `n₀ = (−5/4, 1, −5/4)`, `n₁ = (0, 0, 1)`,
    `n₂ = (7/24, 0, −25/24)`, each with `minkQ = 1`; `B(n_j, v_i) = 0` for `j ≠ i`, and
    `B(n₀, v₀) = 1`, `B(n₁, v₁) = 7/32`, `B(n₂, v₂) = 7/18`;
  - Gram at the vertices: `B(n₁, n₂) = −25/24` at `p`, `B(n₂, n₀) = 5/3` at `q`,
    `B(n₀, n₁) = −5/4` at `q′`;
  - the sides are time-like: `B(p, q) = 5/4`, `B(q, q′) = 25/24`, `B(p, q′) = 5/3` (proper times
    `log 2`, `log (4/3)`, `log 3`), and since every `B(v_i, v_j) ≥ 1`, every non-zero non-negative
    combination of the `v_i` has `minkQ > 0`: `T ⊂ dS²`, and `T` lies in `{x > 0}`;
  - the causal order: the `t`-coordinates of `p − q`, `q − q′`, `p − q′` are `25/32`, `53/96`,
    `4/3`, all positive, so `q′ ≺ q ≺ p` (`DSLe`, `lean-gx/GX/BBS/HSCausal.lean` l.162);
  - `γ₀ = σ₁σ₂` is the boost `HS.boost 1 (log (16/9))` (`lean-gx/GX/BBS/HSModel.lean` l.796:
    matrix columns `(337/288, 0, 175/288)`, `(0, 1, 0)`, `(175/288, 0, 337/288)`), it fixes `p`,
    and `γ₀ q = σ₁ q = (−25/32, 5/4, −7/32)`; `h = σ₁σ₀` fixes `q′` and `h q = γ₀ q`.
- **The vertex types (prediction).** At `p` the wedge of `T` is a wedge of past time-like
  directions (both other vertices are in the past of `p`), glued by `γ₀`: a BTZ-like future
  singularity, `.btzFuture`, the printed black hole. At `q′` it is a wedge of future time-like
  directions: `.btzPast`, the printed white hole. At `q` the wedge runs from the future direction
  towards `p` to the past direction towards `q′` through space-like directions; doubled, it
  crosses the four null directions once each: a space-like link of degree `2`, the printed
  tachyon. The sign of the Gram entry tells them apart (`< −1` at the BTZ-like vertices, `> 1` at
  the tachyon).
- **OQ-176 [r].** The realisation needs only « at least one of each » (`ThierryWhiteBlack`), so it
  does not wait on OQ-176. It has exactly one point with a BTZ-like link of each orientation as
  far as the three vertices go (the tachyon's links have degree `2`, so no BTZ-like link there:
  `IsApexLink.degree_eq`, `lean-gx/GX/BBS/HSApexDegree.lean` l.929; regular points have no apex
  link: `IsApexLink.mem_sing`, `lean-gx/GX/BBS/HSRegions.lean` l.191). What « exactly one » would
  add is that `p̄` has no `.btzPast` link and `q̄′` no `.btzFuture` link, a statement about two
  degree-`0` links at one point, which is § 3's territory and not proved by it. So the instance
  stands under both readings once § 3's sign question is settled; the target asks « at least
  one » and states « exactly one » only if it comes free.
- **The split** (each one dispatch, in `lean-gx/GX/Lorentz`, GX modules only, DEC-33):
  - (a) **T-bbs-wbh-data**, ready: the structure of a de Sitter triangle with time-like sides,
    the reflections, the vertex holonomies in `Γ_{v_i}`, `T ⊂ dS²`, the kite reading, the
    instance above.
  - (b) **T-bbs-wbh-double**, after (a): the double `Sph2` with its fold onto `T`, the three side
    charts (`fold` on the upper sheet, `σ_k ∘ fold` on the lower, on
    `U_k = {B(n_{k+1}, fold) > 0, B(n_{k+2}, fold) > 0}`), the singular HS-structure with
    `sing` the three vertices. Unlike `HypTriangleDouble`, no vertex chart is needed for the
    structure: three side charts cover the regular part, and their changes are `1` on the upper
    sheet and `σ_lσ_k` on the lower one.
  - (c1) **T-bbs-wbh-circles**, after (a), beside (b): the three `(Γ_{v_i}, ℓ(v_i))`-circles,
    each the quotient of the doubled wedge by `g_i = σ_{i+1}σ_{i+2}`, with their types and signs.
  - (c2) **T-bbs-wbh-apex**, after (b) and (c1): the polar maps at the vertices, `IsApexLink`,
    `IsSingularHSSurface`.
  - (d) **T-bbs-wbh-realised**, after (c2): case (4), causal, positive of record.

**§ 2. The tachyon is positive in the paper's convention only [r].**
- Doubling a convex wedge gives less than a full turn: the developed image of one period of the
  link at `q̄` is a full turn minus the past wedge between the directions towards `q′` and towards
  `γ₀⁻¹q′`. With `f = δ² g` the lifted holonomy (`D(s + 1) = f(D s)`, `D` increasing), this says
  `g x₀ < x₀` at the start `x₀` of the period. A boost of `Γ_q` moves the future and the past arcs
  of `ℓ(q)` in the same direction (its four fixed null directions alternate attracting and
  repelling, and the two time-like arcs are opposite). So `g x < x` on `I⁺`: the library's
  `IsPositive` fails, the link is `IsSpacelikeNegative`, hence `IsPositiveGlue`
  (`HolonomyBridge.lean` l.272), the positivity of record (DEC-250 (b)). That matches l.2251,
  « a tachyon of positive mass ».
- The same computation applies to every wedge link with a removed time-like wedge, future or
  past. The line `c` of l.1218–1220 (removed wedge in its future) and the line `c₊` (removed wedge
  in its past, l.1219) are both deficits, so both should have one sign; l.1235 calls `c₊`
  negative. This is an observation, not a target: § 3.7 has no chart at a space-like line, and the
  wedge-link reading of DEC-258 (a) is stated for the removed wedge `[a, b]` without asking where
  it lies. If T-bbs-wbh-circles finds the kite's tachyon `IsPositiveGlue`, a row on l.1235 should
  follow.

**§ 3. Degree `0` (T-bbs-apex-degree-zero) [r].**
- The question: can a degree-`0` singular point have a link at `p̄` at a point of `dS²` and another
  at a light-like point? The apex reading cannot be used, but its first five steps can: on the
  lifted punctured cone `ℝ × ℝ` an HS-isomorphism of apex germs reads as one `G ∈ SO₀(1,2)`
  (`apex_reading` l.570–676 never uses `hD₀u`).
- Periodicity then gives the holonomies: the point `(s + 1, r)` of the sheet is the point
  `(s, r)`, so its lift in the covering of `𝔢(L′)` moves by an integer `m`, and
  `G ∘ Δ.hol = Δ′.hol^m ∘ G` on an open set of `HS²` (`vlift_add_one`,
  `lean-gx/GX/BBS/HSSuspension.lean` l.1099), hence as elements (`isAnalyticAction_hs`,
  `lean-gx/GX/BBS/HSModel.lean` l.301).
- `G Δ.hol G⁻¹ = Δ′.hol^m` fixes `G p` and `p′`. A non-trivial element of `SO₀(1,2)` fixes no
  2-plane pointwise (it would fix the plane and act with determinant `1` on the quotient line; the
  form forces the translation part into `P ∩ P^⊥`, and then to `0`). So if `G p ≠ ±p′`, then
  `Δ.hol = 1`, which a degree-`0` circle excludes (its lifted holonomy has a fixed point and is not
  `1`, so it is not a deck translation of `linkCover`).
- Hence `G p = ±p′`: the two links are both at points of `dS²` or both at light-like points. In
  particular `dsPart`'s precedence in `HSRegions` is a theorem. Whether `G p = p′` (and so whether
  a `.btzFuture` point can have a `.btzPast` link) still needs the radial segment; it is not asked.
- One dispatch: **T-bbs-apex-degree-zero-holonomy**, ready; the sign of `G p` stays in
  T-bbs-apex-degree-zero, planned.

**§ 4. Cuspidal and extreme BTZ-like types [r].**
- They are built like `exists_hasType_btz` (`lean-gx/GX/BBS/HSBTZSphere.lean` l.182), at a
  light-like `p`:
  - take `A = GammaP.nullBoost hp 1 ≠ 1` (`lean-gx/GX/BBS/HSDegree.lean` l.309) and a lift `g` with
    a fixed point (`exists_lift_fixed`, l.1045), parabolic (`isParabolic_iff_ne_one_of_lift`,
    l.841);
  - take a lift `t₀` of a direction in `iPlus p` (resp. `iMinus p ∖ tangentDirs p`), not fixed by
    `g`, and swap `g` for `g⁻¹` so that `t₀ < g t₀`;
  - apply `exists_gammaLinkCircle_quotient_of_lt_apply` (`lean-gx/GX/BBS/QuotientCircle.lean`
    l.745);
  - the degree-`0` light-like trichotomy (`bdPlus_degree_zero_iff`,
    `lean-gx/GX/BBS/HSClassification.lean` l.350, and `bdMinus_degree_zero_iff` l.365) then reads
    off the type from the arc containing `t₀`.
- Their suspensions: a singular HS-surface `≃ₜ 𝕊²` (`DevData.isSingularHSSurface`), positive in
  both readings (degree `0` light-like: every clause vacuous; `isPositive_of_fixed`,
  `lean-gx/GX/BBS/HSLinkRemarks.lean` l.1024). That is **T-bbs-cusp-extreme-types**, ready.
- After it, the suspension of an extreme BTZ-like circle should be case (2)'s second alternative:
  - near `p̄` the segments leave `p ∈ ∂ℍ²₊` into `dS²` (directions in `i⁻`), cross the light
    cone once, and reach `−p̄`, a cusp (l.941: « if $\bar{p}$ is a future cuspidal singularity,
    then $-\bar{p}$ is a past extreme BTZ-like singularity », read backwards);
  - so one de Sitter region, an annulus about the photon `p̄`, which with `p̄` is a disc
    (`IsHoleRegion`'s second alternative), and one past hyperbolic region.
  - Causality needs a time function as `btzTime` was for the BTZ-like sphere; the crossing angle
    depends on the direction (`tan t = −2B(p, w)/Q(w)`), to be normalised as
    `exists_thierry_reparam` did.
- **T-bbs-thierry-extreme-realised**, planned, after T-bbs-cusp-extreme-types.

**§ 5. The Big Crunch [r].**
- `−1` is central in `GL(ℝ³)`, so composing every chart of a singular HS-structure with
  `negHomeomorph` (`lean-gx/GX/BBS/HSModel.lean` l.627) leaves every chart change unchanged: the
  antipodal structure `A⁻` (same space, same singular set).
- It swaps `hypPart true` and `hypPart false` (`neg_mem_hypMinus_iff`, l.493), fixes `dsPart`,
  reverses causal curves (`dsHat (−σ) = −dsHat σ`, so a CCC of `A⁻` reversed in time is one of
  `A`), and keeps degrees.
- A link `C` of `x` for `A` gives a link of `x` for `A⁻` with point `−p` and developing lift
  `−vlift`. This is not `GammaLinkCircle.antipode` (`lean-gx/GX/BBS/HSAntipodal.lean` l.237), which
  keeps `vlift` and is the link at `−p̄` through the flip. It is that circle composed with the
  antipodal map of the link, so it reverses the time orientation of the link (`.timelike b a ↦
  .timelike (!b) a`, `.btzPast ↔ .btzFuture`).
- The double's links are time-like elliptic, and the cone angle is unchanged, so `A⁻` of the double
  is a causal positive singular HS-sphere in case (3) with `b = false`: a Big Crunch. That closes
  `ThierryRealised` SCOPE (c)'s Big Crunch sentence and `HypConeHSApex` SCOPE (d).
- **T-bbs-thierry-crunch**, ready. It is independent of §§ 1–4: another file, and nothing
  imported between them.

**§ 6. The rest of BBS [r].** Re-read against N51 § 6: unchanged.
- `bbsprop:hypdegree0`, `bbsprop:hyphyp`, `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed`
  and `bbsrem:pospos` wait on the orbit package or on length minimisation on cone surfaces.
- Item (iii) of T-bbs-ds-isotropic-spacelike keeps N51 § 5's sketch and no route.
- § 6 waits on the engine (T-ett-geroch-engine-strict, T-bbs-s6-ghtime), and § 7 on
  T-3p1-theta-graduate.
- Outside the author's questions, the closer-sized work is §§ 1–5.

### What would settle this entry

- **§ 1:** `DSTriangle.lean` compiled with the instance of § 1, every identity by `norm_num`.
  *Refuted* if `σ₁σ₂ ≠ HS.boost 1 (log (16/9))` (a sign convention of `stdBoost` other than the
  one `boost_apply_timeUnit`, `lean-gx/GX/BBS/HSModel.lean` l.799, states); the data would then be
  re-signed, not the route.
- **§ 2:** T-bbs-wbh-circles proving the tachyon link `IsSpacelikeNegative`. *Refuted* if it is
  `IsSpacelikePositive`: then l.2251 is false in the convention of record and a restatement
  candidate, and the realisation of case (4) would be positive only in the library's sense.
- **§ 3:** `HSApexDegreeZero.lean` compiled with `G p = ±p′` for two degree-`0` links. *Refuted* by
  an HS-isomorphism of apex germs between a BTZ-like and a cuspidal suspension.
- **§ 4:** both light-like degree-`0` types at both signs, at a point of `∂ℍ²₊` and of `∂ℍ²₋`.
- **§ 5:** the antipodal double proved `IsBigBangCrunch false`, causal and positive.

## N53 (2026-12-05) — after `HSApexDegreeZero`, `HSCuspExtreme`, the de Sitter double and `ThierryCrunch`: `bbsthm:thierry` and the W4 rows re-read, still no implication of closer size; three pieces that wait on no ruling and on each other not at all, the BTZ-like gauge (the spiral of l.2029–2030), the label pair `dS² ≅ ∂ℍ²₊ × ∂ℍ²₊ ∖ 𝔇` (l.2106) and the regular HS-torus of `bbsrem:pospos`; item (iii) of the isotropic foliations has a route through the label pair; the degree-`0` sign question is moot; l.1235 against `IsWedgeLink.spacelike`

*The planner's entry (plan of 2026-12-05, BBS, forty-sixth), for the new targets T-bbs-btz-gauge,
T-bbs-ds-label-pair, T-bbs-pospos-torus (ready), T-bbs-btz-spiral, T-bbs-ds-isotropic-apex-chart,
T-bbs-pospos-surgery, T-bbs-photon-apex (planned), the refinement of T-bbs-ds-isotropic-spacelike,
T-bbs-s45-hs-classification, T-bbs-orbit-surface-topology and T-bbs-ads-wedge-chart, and
T-bbs-apex-degree-zero dropped as moot. **[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`;
**[l]** quotes a strict declaration or docstring of lean-gx at the hub's `HEAD` a42f3ce9, with file
and line. **[r]** is the planner's reasoning; nothing here is compiled, and the computations of
§§ 3–5 were done by hand, not checked by a script. OQ-175, OQ-176, T-ett-geroch-engine-strict,
T-bbs-s6-ghtime and T-3p1-theta-graduate are untouched. No earlier entry is edited.*

### Sources

- [p] l.2215–2216: « If the future hyperbolic region and the past hyperbolic region is not empty,
  there must be a de Sitter annulus connecting one past hyperbolic component to a future
  hyperbolic component. »; l.2223: « It follows that there is only one past hyperbolic component: »
- [p] l.2029–2031: « Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of
  each of these foliations spiral around $x$. They thus define two singular oriented foliations
  $\cF_{1}$, $\cF_{2}$, where the singularities are precisely the BTZ-like singularitie,
  \textit{i.e.} hyperbolic time-like ones, and have degree $+1$. » (line breaks of the source
  dropped)
- [p] l.2106: « Recall that $\dS^2$ is naturally identified with $\R\PP^1 \times \R\PP^1 \setminus
  \kD$, where $\kD$ is the diagonal. »
- [p] l.2127: « Hence the foliation $\cF'_{2}$ admits two compact leaves. »
- [p] l.2162–2164: « In Proposition~\ref{pro.hyphyp} the positivity hypothesis is necessary.
  Indeed, consider a regular HS-surface made of one annular past hyperbolic region connected to
  one annular future hyperbolic region by two de Sitter regions isometric to the region $T' =
  W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}. »
- [p] l.2169–2171: « But if the surgery is performed in the negative way, with a sufficiently big
  parabolic element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
  foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de
  Sitter region, which is therefore causal. »
- [p] l.1866–1867: « \textit{Photons:} a photon is a point corresponding in every HS-chart to
  points in $\partial\HH^2_\pm$. Observe that a photon might be singular, »
- [p] l.1235: « On the other hand, a similar reasoning shows that the space-like singular line
  $c_+$ is \textit{negative}. »
- [l] `lean-gx/GX/BBS/HSThierryCases.lean` l.91–93, SCOPE (a): « The theorem itself (that a
  singular causal positive HS-sphere is in one of the cases, and has at most one hyperbolic
  region of each sign) is not stated as proved: it needs `bbsprop:hyphyp` and the classification
  of the de Sitter regions (N51 § 1). »
- [l] `lean-gx/GX/BBS/HSApexDegreeZero.lean` l.70–72, SCOPE (a): « The sign `G p = p′` is proved
  for *some* `G ∈ SO₀(1,2)` (`IsApexLink.isIsoMoved`, from the strict LinkDetermines chain), not
  for the particular `G` of (1); for that `G`, `G p = ±p′` is what (3) gives. »
- [l] `lean-gx/GX/BBS/PhotonCircles.lean` l.1048–1051 (docstring of `iotaChart`): « `σ ↦ (ι_ε σ,
  t(σ))` is a homeomorphism `dS² ∪ ∂ℍ²± ≃ₜ ∂ℍ²₊ × [−1, 1]`, so `ι_ε` is the projection of
  `∂ℍ²₊ × [−1, 1]`: its fibres, the closed leaves, are arcs `t ↦ leafPtHS u t` from `−u ∈ ∂ℍ²₋`
  (`t = −1`) to `u ∈ ∂ℍ²₊` (`t = 1`) through `dS²` (`|t| < 1`). »
- [l] `lean-gx/GX/BBS/HSQuotient.lean` l.39–42: « `log v ∘ dsHat` is equivariant with the
  translation by `ζ` (`GX.DSMisner.logV_smul`), so the action is free and properly discontinuous
  (`…smul_free`, `…smul_disc`, `…properlyDiscontinuousSMul`, `…isProperlyDiscontinuous`). »
- [l] `lean-gx/GX/BBS/HSCheminsing.lean` l.414–417 (docstring of
  `GX.GammaLinkCircle.IsWedgeLink.spacelike`): « at `p ∈ dS²`, a wedge with no direction fixed by
  `h` and a time-like end gives a space-like singularity of degree `2` which is **negative** in
  the library's convention (`g < id` on the time-like directions), not positive, and positive in
  the gluing-map convention. »
- [l] `lean-gx/GX/BBS/PositiveDeflection.lean` l.73: « **(c) Not claimed.** `c₊`'s negativity
  (l.1235–1237) is outside the labels' spans. »

### Outcome

**§ 1. `bbsthm:thierry` re-read [r].** No implication is closer-sized; what each suggested
reduction would need:
- *At most one hyperbolic region of each sign.* The paper has no separate proof: the first
  sentence comes out of the case analysis (l.2215–2216, l.2223), which runs through
  `bbsprop:hyphyp` and the shape of the de Sitter regions. A direct proof would need separation on
  the sphere (a de Sitter annulus between two regions of one sign disconnects it), that is Jordan or
  Schoenflies, which neither the pinned mathlib nor the hub has (T-bbs-s45-hs-classification, N25
  § 3) and which DEC-215's list does not name.
- *The photon set is a finite union of circles and points* (`HSRegions` SCOPE (b)). There is a
  local route, below; it gives finitely many components on a compact surface, not circles. That a
  compact connected component which is locally an arc is a circle is the classification of compact
  1-manifolds, also absent and also not on DEC-215's list. Local structure at a light-like apex
  `p̄` of `𝔢(L)`, with `y = cos t · p + sin t · w`:
  - `Q(y) = sin t (2 cos t · B(p, w) + sin t · Q(w))` since `Q(p) = 0`, so the photons near `p̄` lie
    over the directions where `tan t = −2B(p, w)/Q(w)` is small and positive, i.e. near the tangent
    directions (`B(p, w) = 0`, where `Q(w) > 0`), on the side `B(p, w) < 0`;
  - so each point of `L` developing onto a tangent direction carries one photon arc ending at `p̄`,
    and there are none in degree `0` (the developed images of the cuspidal and extreme BTZ-like
    types miss `tangentDirs p`, HSClassification l.142–149) and `2k` in degree `2k` (two tangent
    directions, each `Γ_p`-fixed, each developed by `k` points:
    `GX.GammaLinkCircle.IsLiftedDev.ncard_chartFiber`, `lean-gx/GX/BBS/HSIsotropicApex.lean`
    l.511). A cuspidal or extreme BTZ-like point is then an isolated photon, a light-like point of
    degree `2` lies on two photon arcs: the paper's « circles and points ».
  - Not sized: the arc is a graph `t = τ(s)` on one side of the point `s*`, with `τ(s) → 0` as
    `s → s*`, and the photon set near `p̄` is exactly these graphs. Planned:
    **T-bbs-photon-apex**.
- *De Sitter regions are discs or annuli in a restricted setting.* Without Poincaré–Hopf no general
  route; the restricted instances are the realised cases (N51, N52) and the torus of § 5, whose
  two de Sitter regions are the annuli `T′` of l.2163–2164.

**§ 2. The W4 rows [r].** Unchanged against N52 § 6, with what is now nearer:
- `bbscor:de_sitter_region_homeomorphic`: Poincaré–Hopf (DEC-215) over two singular foliations
  whose singular points are the BTZ-like points with index `+1`. The *spiral* that makes them
  singular points of index `+1` (l.2029–2031) is § 3; the index itself (a winding number) is not
  in the library.
- `bbscor:Lclosed`: Poincaré–Bendixson (DEC-215), the absence of CCC (`HSIsotropicOrient`), and
  the local behaviour of leaves at the BTZ-like points (§ 3), at degree-`2` space-like points
  (item (iii), § 6) and at extreme BTZ-like points (not proposed; at a light-like `p` the vector `p`
  is fixed by `Γ_p` but `B(dsHat y, p)` tends to `0` at `p̄` rather than to `1`, so § 3's gauge has a
  light-like twin, not sized).
- `bbsprop:hypdegree0`: length minimisation on cone surfaces, no route.
- `bbsprop:hyphyp`: `bbsprop:hypdegree0`, `bbscor:Lclosed`, the regularisation surgery and the
  model `T′ = W/⟨γ₀⟩` (l.2104–2127); the model is § 5, the label pair of l.2106 is § 4.
- `bbsrem:pospos`: an existence claim; its first sentence's surface is § 5, its surgery is planned
  (T-bbs-pospos-surgery, no route for « every leaf of the new foliation $\cF_{2}$ … joins the two
  boundary components »).
- `bbsrem:theorem_despite_terminology_inspired`: an informal remark; its one mathematical sentence
  (« in what is called a Big Bang, the spacetime is entirely contained in the future of the
  singularity ») is about the spacetime `e(Σ)`, § 3.6's local future, not § 5.

**§ 3. The BTZ-like gauge [r].** Let `C` be of type `.btzFuture` (developed image `i⁻(ℓ(p))`,
`p ∈ dS²`, HSClassification l.138–139) and write `p̂ = dsHat p`, `ŷ = dsHat y` (`Q = 1`).
- *Invariance.* `Γ_p` fixes the vector `p` (`GammaP`, `lean-gx/GX/BBS/RP1Circles.lean` l.1724) and
  `dsHat (g • y) = g ŷ` (`dsHat_smul`, `HSCausal.lean` l.179), so `β(y) = B(ŷ, p̂)` is
  `Γ_p`-invariant. Every chart of `𝔢(L)` at a regular point of small height reads
  `g • arcPt p (vlift s) t` with `g ∈ Γ_p` (`eventually_chart_lift'`, `HSApexDegree.lean` l.329), so
  `β` descends to a chart-independent function on the regular points near `p̄`.
- *It measures the height.* Write `w = (B(p, w)/Q(p)) p + w′` with `w′ ⊥ p`, `Q(w′) < 0` (the
  direction is time-like). Then `y = a p + b w′` with `a = cos t + sin t · B(p, w)/Q(p)`,
  `b = sin t`, and `β = a √Q(p) / √(a² Q(p) + b² Q(w′))`, which is `> 1` for `b ≠ 0` and `→ 1` as
  `t → 0`. Over a period `s ∈ [0, 1]` (compact) the comparison is uniform: `β − 1` and the height
  `ht` define the same punctured neighbourhoods of `p̄`.
- *Along a leaf it is affine.* `dsHat (isoCurve ε σ s) = (σ + s n)/√Q(σ)`, `n = isoDir ε σ`
  (`dsHat_isoCurve`, `HSIsotropicOrient.lean` l.122), so `β` is affine in `s`, of slope
  `B(n, p̂)/√Q(σ)`. If `ŝ = σ̂ − p̂` is past time-like (the case of every regular point near `p̄`
  for `.btzFuture`), then `B(n, p̂) = −B(n, ŝ) < 0` (`n` future null, `ŝ` past time-like): `β`
  decreases strictly along the future leaf and reaches `1` at a finite parameter `s*`, where
  `ŷ − p̂` becomes null, **not** at `p`. In `𝔢(L)` that is height `0`: the leaf reaches `p̄` while
  its point in `L` runs to an end of the lifted arc (the direction of `ŷ − p̂` tends to a null
  direction, an end of `i⁻(ℓ(p))`). That is the printed spiral.
- `.btzPast` is the same with time reversed (`β` increases along future leaves, the leaf leaves
  `p̄` in the past).
- One dispatch for the gauge, its invariance, the uniform comparison and the monotonicity along
  future arcs: **T-bbs-btz-gauge**, ready. The leaf followed to `p̄` (a parametrised leaf ray
  through charts, its convergence, its winding) after it: **T-bbs-btz-spiral**, planned.

**§ 4. The label pair [r].** For `σ = (t, x, y)` in `closedDS` with `x² + y² = 1` and
`s = √(1 − t²)`, `nullDir ε σ = (1, t x + ε s y, t y − ε s x)` (`nullDir`, `lean-gx/GX/BBS/PhotonCircles.lean` l.661–664), i.e.
`ι_ε σ` is the unit vector `(x, y)` rotated by `−εα`, `α = arccos t ∈ [0, π]`. So:
- `(ι₁ σ, ι₋₁ σ) = (R_{−α} v, R_{α} v)`, `v = (x, y)`: on `dS²` (`|t| < 1`, `α ∈ (0, π)`) this is
  a bijection onto the pairs of distinct points of `∂ℍ²₊`, `v` the mid-point and `2α ∈ (0, 2π)` the
  angle from the first to the second. That is l.2106, in `HS²` and with `∂ℍ²₊` for `ℝP¹`.
- `σ ↦ −σ` (`α ↦ π − α`, `v ↦ −v`) swaps the two labels; `SO₀(1,2)` acts diagonally
  (`iota_smul`, PhotonCircles l.859).
- On the `ε`-leaf over `u` (`leafPtHS ε u t`, `iota_leafPtHS` l.1074) the other label is `u`
  rotated by `2ε arccos t` (the sign to be fixed by the computation): it turns monotonically as
  `t` increases, i.e. along the future leaf.
- One dispatch: **T-bbs-ds-label-pair**, ready.

**§ 5. The regular HS-torus of `bbsrem:pospos` [r].** With `B_ζ = HS.boost 1 ζ` (fixing `e₁`, and
`n± = [(1, 0, ±1)] ∈ ∂ℍ²₊`):
- `Ω = HS² ∖ (closure (leafOver 1 n₊) ∪ closure (leafOver 1 n₋))`, the complement of two
  disjoint closed arcs (`closure_leafOver`, PhotonCircles l.1201), open and `B_ζ`-invariant.
- `F(σ) = log((x₀ + x₂)/(x₀ − x₂))` on `ℍ²±` (both factors of one sign there) and
  `F(σ) = F(ι₁ σ)` on `Ω ∩ closedDS` (`ι₁ σ ∉ {n±}`, so `x₀ = 1`, `x₂ ≠ ±1`). The two formulas agree
  on `∂ℍ²±` (`iota_of_mem_bdPlus` l.895, `iota_of_mem_bdMinus` l.906: `ι₁(−u) = u`, and the ratio
  is even), so `F` is continuous, and `F(B_ζ σ) = F(σ) + 2ζ` (`dsMisnerV_boost`, HSQuotient l.338,
  and its twin for `x₀ − x₂`). As `log v ∘ dsHat` for `DSMisner`, this gives a free and properly
  discontinuous `ℤ`-action, and `F⁻¹[0, 2ζ]` is closed in `HS²` (`F → ±∞` at the removed arcs and
  at `±n±`), hence compact: the quotient is a closed regular HS-surface.
- Its parts: `ℍ²±/ℤ` (one hyperbolic region of each sign), and `dS² ∩ Ω` splits into
  `W_I = {ι₁ σ ∈ I}` and `W_J = {ι₁ σ ∈ J}`, `I, J` the two arcs `x₁ > 0`, `x₁ < 0` of
  `∂ℍ²₊ ∖ {n±}`: two de Sitter regions, each the `T′ = W/⟨γ₀⟩` of l.2106–2111.
- The closed leaves: `e₁` lies on `leafOver 1 n₋` (`ι₁ e₁ = (1, 0, −1)`), so it is removed and the
  `1`-isotropic leaf of `e₁`, `s ↦ [(s, 1, s)]` (`dsMisnerLeaf`, HSQuotient l.583), is cut into
  two `B_ζ`-invariant halves (`boost_one_smul_dsMisnerLeaf` l.601), one in each of `W_I`, `W_J`;
  likewise the leaf of `−e₁`. So each de Sitter region carries two closed isotropic leaves, the
  « two compact leaves » of l.2127, and the torus has CCC (as `dsMisnerQuotient_hasCCC`, l.741).
- One dispatch: **T-bbs-pospos-torus**, ready. The negative surgery of l.2165–2171 after it:
  **T-bbs-pospos-surgery**, planned, owner planner, no route for its causality.

**§ 6. Item (iii), the chart at a degree-`2` space-like apex [r].** In degree `2` a period
`[s₀, s₀ + 1)` of the lifted link develops onto one full turn of directions starting at
`D s₀ = x₀`, which can be taken to be the future `(−ε)`-isotropic direction (`Γ_p`-fixed;
exactly one point of `L` develops onto it, `existsUnique_isoL_of_degree_two`,
`HSIsotropicApex.lean` l.588). On the slit neighbourhood of `p` the pair of § 4 is a chart. Across the
seam (the `(−ε)`-half-leaf from `p` over `x₀`) the gluing is the holonomy `g ∈ Γ_p`:
- the `(−ε)`-label is `g`-invariant on the seam (it is `ι_{−ε}`'s value at `p`, fixed by `Γ_p`), so it
  is continuous as it stands;
- the `ε`-label is continuous once it is replaced by `g⁻¹ • ι_ε` on the quadrant that follows the
  seam: on the `ε`-leaf of `p`, where that quadrant meets the one before it, `ι_ε = ι_ε p` is
  `g`-fixed;
- the two quadrants adjacent to the seam have `(−ε)`-labels on opposite sides of `ι_{−ε} p`, and
  `g⁻¹` preserves the side of `ι_ε p`, so the twisted pair is injective.
- The result, `(twisted ι_ε, ι_{−ε})` into `∂ℍ²₊ × ∂ℍ²₊`, is a homeomorphism of a neighbourhood of
  `p̄` onto an open set, carrying `ε`-leaves to `{u} × ·`, continuous and not differentiable along
  the `ε`-leaf of `p` (the printed « continuously (but not differentially) », l.2028).
- After T-bbs-ds-label-pair: **T-bbs-ds-isotropic-apex-chart**, planned (continuity at `p̄`,
  through `exists_ht_lt_region`, and the openness of the image are the steps not yet sized).

**§ 7. Degree `0` (T-bbs-apex-degree-zero) [r].** Its two claims are proved:
- « same piece »: `IsApexLink.region_eq_all`;
- « `G p = p′` »: `IsApexLink.isIsoMoved`, for some move `B` with `B p₁ = p₂`, with
  `IsApexLink.linkType_eq` (`HSApexDegreeZero.lean` l.312–333).
The residue, `G p = p′` for the particular `G` of `exists_conj_hol`, is not canonical (that `G` is
one reading of the germ isomorphism among those differing by the centraliser) and serves no row.
Dropped as moot under DEC-213's standing instruction (a definitional choice: « the move » is any
move).

**§ 8. l.1235 [r].** N52 § 2 asked for a row if the kite's tachyon came out `IsPositiveGlue`; it
did (`dsKite_linkCircle_q`, `lean-gx/GX/Lorentz/DSTriangleCircles.lean`). `IsWedgeLink.spacelike`
needs only a time-like end of the removed wedge, future or past. At `c` (l.1218: `W` in the future
of `c`) and at `c₊` (`W` in the past of `c₊`) the removed wedge is bounded by the traces of the
time-like planes `P₁`, `P₂`, so both links should be positive of record, and l.1235's « $c_+$ is
negative » should be false in the convention of record (DEC-250 (b), DEC-258 (a)), as l.1232's « $c$
is positive » is true. This waits on the wedge chart (the link of `c₊` read in ũAdS₃); it is
added to T-bbs-ads-wedge-chart's evidence, and there is no new target.

**§ 9. What would settle this entry.**
- **§ 3:** `HSBTZGauge.lean` compiled with the strict decrease of the gauge along a non-trivial
  future arc at every point of the band, both `ε`, at the BTZ-like sphere of
  `exists_btz_hsSphere_isoBasePt`. *Refuted* if a regular point near `p̄` of a `.btzFuture`
  suspension reads outside the past time-like cone of `p` in some chart.
- **§ 4:** `HSLabelPair.lean` compiled with the homeomorphism onto the off-diagonal. *Refuted* if two
  points of `dS²` share both labels (then the off-diagonal must be cut by `σ ↦ −σ`).
- **§ 5:** `HSTorusModel.lean` compiled with the compact quotient, its two de Sitter regions and
  its CCC. *Refuted* if `F` is not continuous at a photon of `∂ℍ²₋` (the parity of the ratio).
- **§ 6:** the twisted pair proved continuous at `p̄` and open; *refuted* if `g⁻¹` reverses the side of
  `ι_ε p` (then the twist goes on the other quadrant).
- **§ 8:** the wedge chart giving `c₊` a link that satisfies `IsWedgeLink.spacelike`'s hypotheses,
  then l.1235 a restatement candidate; *refuted* if the removed wedge at `c₊` has no time-like end.

## N54 (2026-12-05) — after `HSLabelPair`, `HSBTZGauge`, `HSTorusModel`, `HSBTZSpiral` and `HSIsotropicApexChart`: two closer steps that wait on no ruling and on each other not at all, the time orientation of the apex chart across its seam and through `p̄` (completing item (iii)), and the sense of the BTZ-like spiral (the two isotropic foliations turn in opposite senses); the photon apex stays planned, and its « circles » input is recommended under DEC-213 as an extension of DEC-215's list; l.1235 and the W4 rows unchanged

*The planner's entry (plan of 2026-12-05, BBS, forty-seventh), for the new targets
T-bbs-ds-apex-chart-orientation and T-bbs-btz-spiral-sense (ready) and the refinements of
T-bbs-ds-isotropic-spacelike, T-bbs-photon-apex and T-bbs-orbit-surface-topology. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes a strict declaration or docstring of lean-gx at
the hub's `HEAD` 4cc8dd5f, with file and line; **[d]** quotes `registers/DECISIONS.md`. **[r]** is the
planner's reasoning; nothing here is compiled. OQ-175, OQ-176, T-ett-geroch-engine-strict,
T-bbs-s6-ghtime and T-3p1-theta-graduate are untouched. No earlier entry is edited.*

**Correction to N53 § 6 [r].** N53 § 6 put the twist on the `ε`-label (« replaced by `g⁻¹ • ι_ε` »).
The closer found, and `HSIsotropicApexChart` SCOPE (a) records, that at the `(−ε)`-isotropic seam the
`ε`-label is constant and the `(−ε)`-label jumps: the twist of record is `ρ` on the `(−ε)`-label over
the quadrant `[s₀, s₁)`. N53 § 6's « refuted if `g⁻¹` reverses the side » is moot; N53 § 9's
settling clause for § 6 is met in the corrected form, except the time orientation (§ 1 below).

### Sources

- [p] l.2025–2028: « Future oriented isotropic directions defines two oriented line fields on the
  regular part of $T$, defining two oriented foliations. Since we assume that $\Sigma$ is causal,
  space-like singularities have degree $2$, and these foliations extend continuously on
  sigularities (but not differentially) as regular oriented foliations. » (line breaks of the source
  dropped)
- [p] l.2028–2031: « Besides, in the neighborhood of every BTZ-like singularity $x$, the leaves of
  each of these foliations spiral around $x$. They thus define two singular oriented foliations
  $\cF_{1}$, $\cF_{2}$, where the singularities are precisely the BTZ-like singularitie,
  \textit{i.e.} hyperbolic time-like ones, and have degree $+1$. » (line breaks dropped)
- [p] l.1866–1868: « \textit{Photons:} a photon is a point corresponding in every HS-chart to points
  in $\partial\HH^2_\pm$. Observe that a photon might be singular, \textit{i.e.} corresponds to a
  light-like singularity (a massless particle or an extreme BTZ-like singularity). » (line breaks
  dropped)
- [l] `lean-gx/GX/BBS/HSIsotropicApexChart.lean` SCOPE (c): « **(c) Orientation at a seam.** Along a
  future `ε`-leaf the first factor is `bdAngle ∘ F ∘ G`, `F` increasing, `εG` increasing, for one of
  two `F` (the two sides of the `ε`-seam, where both agree); that they glue into one increasing
  function across the seam crossing is argued, not formalized. »
- [l] same file, docstring of `GX.GammaLinkCircle.DevData.IsApexRadius.eventually_periodLabel_isoCurve`
  (l.1941–1945): « near every regular point `x` of the tube, along the future `ε`-leaf through `x`
  read in a chart `e`, the `ε`-label is `bdAngle (F (G s))` with `F` strictly increasing and `ε G`
  strictly increasing, for one of two `F` (the two sides of the seam of the `ε`-label, where they
  agree). »
- [l] `lean-gx/GX/BBS/HSBTZSpiral.lean` SCOPE (a): « Which end (the sense of turning) is not
  determined here. »; SCOPE (b): « The index `+1` of the singular foliations (a winding number) »
  is « Not here ».
- [l] `lean-gx/GX/BBS/HSIsotropicApex.lean` l.88–89 (docstring of `GX.isoLinkDirs`): « **The
  `ε`-isotropic directions at `p`**: the two directions `[± isoDir ε p]` of `ℓ(p)` along the
  `ε`-isotropic line through `p`. »; l.177, docstring of `GX.disjoint_isoLinkDirs` (l.178): « **The two labels are
  disjoint.** »
- [d] DEC-215: « Poincaré–Hopf (for the isotropic line fields of a de Sitter region),
  Poincaré–Bendixson (for their leaves) and the classification of compact surfaces with boundary are
  carried as NAMED CITED INPUTS, in an orbit package orbit-surface-topology in the sense of DEC-211,
  imported by lean-gx as declared external inputs; none is built in lean-gx », and its status
  column: « delegated (DEC-213): decided by Claude on generality / factorisation /
  conceptual-distinction grounds; the author may reverse it by a later DEC row ».

### Outcome

**§ 1. The time orientation of the apex chart [r].** `eventually_periodLabel_isoCurve` gives, near each
point of a future `ε`-leaf, the first factor `Φ₁` of the chart as `bdAngle (F_i (G s))` for `i = 1`
*or* `2`, pointwise in `s`; the two branches `F₁ ∘ G`, `F₂ ∘ G` (up to `ℤ`, the period of `bdAngle`)
are both strictly increasing in the direction `ε`. What is missing is a single real-valued function.
- *A lift at the apex.* `Φ` is continuous with `Φ₁ p̄ = ι_ε p` (`apexLabelPair_apexNorth`); `bdAngle`
  is `rp1ToBdPlus ∘ RP1.proj` and `RP1.proj` a covering (`GX.RP1.isCoveringMap_proj`,
  `RP1Circles.lean` l.386), so on the preimage `U′` of a small arc about `ι_ε p` there is a continuous
  `Θ` with `bdAngle ∘ Θ = Φ₁`.
- *Along an arc.* On a future arc `c : [a, b] → U′`, `f = ε Θ ∘ c` is continuous and, at every `t`,
  `f t ∈ (ε F₁ ∘ G + ℤ) ∪ (ε F₂ ∘ G + ℤ)` near `t` (after reparametrising the arc by the leaf
  parameter, which the `DSLe` clause of `IsoFutArc` makes monotone). Near `t` only the branches
  through `(t, f t)` come close (the others are a positive distance away, the family being locally
  finite), each is strictly increasing, so `f` is locally strictly increasing at every point where
  the leaf parameter moves, hence monotone on `[a, b]`, strictly when `c a ≠ c b`. This is the seam
  crossing: no case analysis on which side of the seam a point lies.
- *Through `p̄`.* The class of `p̄` is `{p̄} ∪ apexSeg ε`, its two halves `t ↦ [σ±, t]` over the future
  and the past `ε`-isotropic points of `L`, future-directed (`isoFutArc_of_chartFiber_future`) and
  past-directed (`…_past`, `HSIsotropicApexLeaf.lean` l.799, l.831). By the arc step on each half and
  continuity of `Θ` at `p̄`: `ε Θ [σ₋, t] < ε Θ p̄ < ε Θ [σ₊, t′]` for small `t, t′ > 0`. So the
  apex leaf is oriented through `p̄`, which is what « regular oriented foliations » (l.2028) adds to
  the chart.
- One dispatch: **T-bbs-ds-apex-chart-orientation**, ready. With it, item (iii) of
  T-bbs-ds-isotropic-spacelike is complete up to « not differentially », which no row needs.

**§ 2. The sense of the spiral [r].** In `exists_cone_lift` the leaf toward `p̄` is
`γ r = isoCurve ε σ₀ (−κ v(r))`, `v(r) ↗ V = spiralEnd`, and `Δ.d (S r) = dirOf p (γ r)`. Let
`y = isoCurve ε σ₀ (−κ V)`.
- `dsGauge p y = 1` (`dsGauge_isoCurve'`, l.196, at `u = −κV`), so `Q(ŷ − p̂) = 0` (`minkQ_dsHat_sub`,
  l.172) and `B(ŷ − p̂, p̂) = 1 − 1 = 0`: `ŷ − p̂` is a null vector of the Lorentzian plane `p̂^⊥`, a
  multiple of `isoDir ε p` or of `isoDir (−ε) p`, and nonzero (`isoCurve_ne_of_cone`, l.269).
- It is not on the `ε`-line: then `y ∈ isoLeaf ε p`, and `σ₀ ∈ isoLeaf ε y` (the leaves are the
  fibres of `ι_{−ε}`, `mem_isoLeaf_iff_dsLabel`, `HSLabelPair.lean` l.405), so `σ₀ ∈ isoLeaf ε p`
  and `σ̂₀ − p̂` would be null, while the band makes it `κ`-time-like. So `y` is on the
  `(−ε)`-isotropic line of `p`, on its `κ` half (the limit of `κ`-time-like `γ̂ − p̂` is `κ`-causal),
  and `dirOf p y = dirOf p (κ • isoDir (−ε) p)`.
- Hence `Δ.d (S r) → dirOf p (κ • isoDir (−ε) p)` (`continuousOn_dirOf`, `IPm.lean` l.207, at `y`,
  `y ≠ ±p`). In the flat picture: in the past cone of a point of `ℝ^{1,1}`, a null line of one family
  ends, going to the future, on the boundary ray of the other family.
- *Opposite senses.* If `S → +∞` continuously and `f ∘ S → ℓ`, then `f → ℓ` at `+∞` (every large
  `x` is `S r` for some large `r`, by intermediate values). The two foliations give limits in
  `isoLinkDirs (−ε) p` and `isoLinkDirs ε p`, disjoint (`disjoint_isoLinkDirs`), so the lifts for
  `ε` and for `−ε` cannot run to the same end: **the two isotropic foliations spiral around `p̄` in
  opposite senses**, whatever the band points. Which end each one takes depends on the orientation
  of `Δ` and is not a property of the surface; the intrinsic statement is the limit direction.
- The index `+1` of l.2031 is a winding number and stays with Poincaré–Hopf in orbit-surface-topology;
  the sense is what an index computation would read off, but not more.
- One dispatch: **T-bbs-btz-spiral-sense**, ready.

**§ 3. The photon apex and the classification of compact 1-manifolds [r].** No split is ready:
N53 § 1's local description at a light-like apex is « not sized », and re-reading it against
`HSClassification.lean` (l.120–160) adds one doubt. The image of a degree-`0` light-like type is
`iPlus p`, `iMinus p` or `iMinus p \ tangentDirs p`: open sets whose closures meet `tangentDirs p` (the
extreme BTZ-like images are written with the tangent directions removed). N53 § 1's photon equation
`tan t = −2B(p, w)/Q(w)` has small positive solutions for directions `w` near a tangent direction on
the side `B(p, w) < 0`, so whether `p̄` is isolated in the photon part in degree `0` depends on which
side of `tangentDirs p` the image approaches from, uniformly in `w`. That has to be computed per type
before a target is written. The question the dispatcher raised: whether « a compact connected
Hausdorff space locally homeomorphic to `ℝ` is homeomorphic to the circle » may enter as a named
cited input.
- It is the one-dimensional case of what DEC-215 already carries (the classification of compact
  surfaces with boundary), for the same use (reading the shape of the parts of a singular
  HS-surface), and DEC-215 was itself taken under DEC-213's delegation.
- **Recommendation**: it falls under the delegation; a DEC row may add it to DEC-215's list in
  orbit-surface-topology, not built in lean-gx. It changes no target's status today: the photon
  part's local structure (finitely many components, each locally a point or an arc) comes first, and
  that is the unsized step above.

**§ 4. What else was looked at [r].**
- *The torus's regions as annuli* (`HSTorusModel` SCOPE (b); DEC-293 reads « annulus » as homeomorphic
  to `Circle × ℝ`). The hyperbolic regions are `ℍ²±/⟨B_ζ⟩`, and `(F, x₁)` straightens `ℍ²` (for fixed
  `x₁`, `x₀² − x₂² = 1 + x₁²`, the ratio given by `F`), so `ℍ²±/⟨B_ζ⟩ ≅ ℝ/2ζℤ × ℝ` should be direct.
  For `W_I` the boost-invariant transverse coordinate is the cross-ratio of
  `(ι₁ σ, ι₋₁ σ; n₊, n₋)`, which has a pole where `ι₋₁ σ = n₊`; a chart-free formula is not written.
  Not proposed this plan.
- *l.1235 and T-bbs-ads-wedge-chart*: no route for the chart (the exponential from the link of a
  point of `c̃` to the wedge); unchanged from N53 § 8.
- *The W4 rows*: unchanged from N53 § 2; the two targets above feed `bbscor:Lclosed` and
  `bbscor:de_sitter_region_homeomorphic` through orbit-surface-topology, not directly.
- *T-bbs-pospos-surgery*: still no route for « every leaf of the new foliation … joins the two
  boundary components ».

**§ 5. What would settle this entry.**
- **§ 1:** `HSIsotropicApexOrient.lean` compiled with the lift `Θ` at `p̄`, monotone along every
  future `ε`-arc in `U′`, at an arc crossing the seam `{[E s₀, t]}`, and the strict inequalities
  through `p̄`. *Refuted* if at the instance a future arc crossing the seam has `ε Θ` decreasing
  somewhere (then `F₁`, `F₂` are not both increasing, against `exists_strictMono_bdAngle_smul`).
- **§ 2:** `HSBTZSpiralSense.lean` compiled with `Δ.d ∘ S → dirOf p (κ • isoDir (−ε) p)` and the
  opposite ends. *Refuted* if `y` lies on the `ε`-line of `p` (then both foliations share a limit
  direction and may turn the same way).
- **§ 3:** the degree-`0` side computation per type; a DEC row for the 1-manifold input, if the author
  or the loop under DEC-213 writes one.

## N55 (2026-12-05) — after `HSBTZSpiralSense` and `HSIsotropicApexOrient`: what is left of § 5, sized; two closer steps that wait on no ruling and on each other not at all, the photon apex in degree `0` (isolated, the side of the tangent directions does not matter) and the four regions of the regular HS-torus as annuli (a boost-invariant transverse coordinate exists: the `e₁`-coordinate of `dsHat`); a route for the causality of `bbsrem:pospos`'s negative surgery (the first-return map is a Möbius map whose fixed points enter the exit interval); « not differentially » has no statement of record; the W4 rows stay out of closer reach even with DEC-215's inputs named

*The planner's entry (plan of 2026-12-05, BBS, forty-eighth), for the new targets
T-bbs-photon-apex-zero and T-bbs-pospos-torus-annuli (ready) and T-bbs-photon-apex-arcs (planned),
and the refinements of T-bbs-photon-apex, T-bbs-pospos-surgery, T-bbs-ads-wedge-chart and
T-bbs-orbit-surface-topology. **[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`; **[l]** quotes
a strict declaration or docstring of lean-gx at the hub's `HEAD` 7fac3da6, with file and line; **[d]**
quotes `registers/DECISIONS.md`. **[r]** is the planner's reasoning; nothing here is compiled. The
Möbius computation of § 3 was checked numerically by a throwaway script at `ζ = 1`, `z₀ = 1` (not
archived); the rest was done by hand. OQ-175, OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime
and T-3p1-theta-graduate are untouched. No earlier entry is edited.*

### Sources

- [p] l.1866–1868: « \textit{Photons:} a photon is a point corresponding in every HS-chart to points
  in $\partial\HH^2_\pm$. Observe that a photon might be singular, \textit{i.e.} corresponds to a
  light-like singularity (a massless particle or an extreme BTZ-like singularity). » (line breaks of
  the source dropped)
- [p] l.2028: « these foliations extend continuously on sigularities (but not differentially) as
  regular oriented foliations. »
- [p] l.2031–2032 and l.2036: « By Poincar\'e-Hopf index formula we immediatly get: »; « Every de
  Sitter region is homeomorphic to the  annulus, the disk or the sphere. » (line break dropped)
- [p] l.2136–2139: « We consider the first return $f'$ map from $L'_{1}$ to $L'_{1}$ along future
  oriented leaves of $\cF'_{2}$: it is defined on an interval $]-\infty, x_{\infty}[$ of $L'_{1}$,
  where $-\infty$ corresponds to the end of $L'_{1}$ accumulating on $C$. It admits two fixed points
  $x_{1} < x_{2} < x_{\infty}$, corresponding to the two compact leaves of $\cF'_2$. The former is
  attracting and the latter is repelling. » (line breaks dropped)
- [p] l.2165–2171: « Pick up a photon $x$ in the past boundary of one of these de Sitter components
  $T$, and let $L$ be the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in
  the future to a point $y$ in the future boundary component. Cut along $L$, and glue back by a
  parabolic isometry fixing $x$ and $y$. The main argument in the proof above is that if this surgery
  is performed in the positive way, so that $x$ and $y$ become positive tachyons, then the resulting
  spacetime still admits two CCC, leaves of the foliation $\cF_{2}$. But if the surgery is performed
  in the negative way, with a sufficiently big parabolic element, the closed leaves of $\cF_{2}$ in
  $T$ are destroyed, and every leaf of the new foliation $\cF_{2}$ in the new singular surface joins
  the two boundary components of the de Sitter region, which is therefore causal. » (line breaks
  dropped)
- [l] `lean-gx/GX/BBS/HSTorusModel.lean`, SCOPE (b) of the module docstring: « that the regions are
  homeomorphic to annuli and the quotient to the torus; an isometry `D_I ≅ T′` with the `T′` of an
  abstract `Σ`; that the closed curves are leaves of the quotient's foliation `isoFolLeaf` in full »
  (bold markers dropped).
- [l] `lean-gx/GX/BBS/PhotonCircles.lean` l.937–938: « The point at height `t` of the `ε`-leaf ending
  at `u = (1, p, q)`: `(t, t p − ε s q, t q + ε s p)`, `s = √(1 − t²)` » (docstring of `GX.leafPt`).
- [l] `lean-gx/GX/BBS/HSClassification.lean` l.142–149: `PairType` at `.cuspidal true`,
  `.cuspidal false`, `.extremeBTZ true`, `.extremeBTZ false`: the developed image is `iPlus p`,
  `iMinus p`, `iMinus p \ tangentDirs p`, `iPlus p \ tangentDirs p`.
- [l] `lean-gx/GX/BBS/HSRegions.lean` l.107–108 (`exists_ht_lt_region`, l.105): « ∃ δ : ℝ, 0 < δ ∧ δ < Real.pi
  ∧ ∀ q : BiSusp L, BiSusp.ht q < δ → q ∉ BiSusp.poles L → ∀ e ∈ Δ.suspAtlas, q ∈ e.source → e q ∈
  HS.piece 2 P ».
- [d] DEC-293: « « disk » is an open region homeomorphic to ℝ² and « annulus » one homeomorphic to
  Circle × ℝ ».
- [d] DEC-215: « Poincaré–Hopf (for the isotropic line fields of a de Sitter region),
  Poincaré–Bendixson (for their leaves) and the classification of compact surfaces with boundary are
  carried as NAMED CITED INPUTS ».

### Outcome

**§ 1. The photon apex [r].** N54 § 3 left one doubt: the degree-`0` light-like images have closures
meeting `tangentDirs p`, and near a tangent direction on the side `B(p, w) < 0` the photon equation
`tan t = −2B(p, w)/Q(w)` has small positive solutions. The doubt dissolves once the height is read
the way `exists_ht_lt_region` reads it.
- *Degree `0`.* Every chart of `𝔢(L)` at a regular point of height `t` reads
  `g • arcPt p (Δ.vlift s) t` with `g ∈ Γ_p` and, after `Int.fract`, `s ∈ [0, 1]`. At `Q(p) = 0`,
  `Q(cos t p + sin t w) = sin t (2 cos t B(p, w) + sin t Q(w))`. A light-like degree-`0` developed
  image avoids `tangentDirs p` (it is `{B(p, ·) < 0}` or `{B(p, ·) > 0}`,
  `IsLiftedDev.null_degree_zero`, HSSingularities.lean l.2754), so `s ↦ B(p, Δ.vlift s)` has no zero,
  and on the compact `[0, 1]` its absolute value is `≥ c > 0`; with `|Q(Δ.vlift s)| ≤ K` there,
  `Q ≠ 0` for `t < δ` with `tan δ < 2c/K`. `g` keeps the sign of `Q`. So no regular point of
  height `< δ` is a photon, and `p̄` (a singular photon: its links are all at light-like points,
  `IsApexLink.region_eq_all`) is isolated in the photon part. The photons near `p` in `HS²` that
  worried N54 lie over directions near the ends of the image, which the parabolic holonomy carries out
  of every compact period: in `𝔢(L)` they are far from `p̄`. The side never enters. One dispatch:
  **T-bbs-photon-apex-zero**, ready.
- *Degree `≥ 1`.* The developing map is onto, so a period contains points `s*` developing onto a
  tangent direction (one per point of `L` over each of the two tangent directions,
  `IsLiftedDev.ncard_chartFiber`, HSIsotropicApex.lean l.511). Near `s*`, `B(p, Δ.vlift s)` changes
  sign (`tangentDirs p` are simple zeros of `B(p, ·)` on the circle of directions and `Δ.d` is a local
  homeomorphism), so the photons of small height near `s*` are the graph `t = τ(s)`,
  `tan τ = −2B/Q`, on the one side where `B < 0`, with `τ(s) → 0` as `s → s*`; away from the `s*` the
  degree-`0` bound applies. That is N53 § 1's picture, now with a proof plan; what is not written is
  the statement of record (the photon part near `p̄` *equal* to `{p̄}` and the graphs, each graph with
  `p̄` an arc). Planned on the degree-`0` file (the `Q` identity, the compact-period bound):
  **T-bbs-photon-apex-arcs**.
- *Globally* (« a finite union of circles and points »): after both, the photon part of a compact
  singular HS-surface is closed, locally a point or an arc at every point (at a regular photon a chart
  reads `∂ℍ²±`), hence has finitely many components; « circles » is then the classification of
  compact 1-manifolds, which the author has deferred (the DEC row is to come when a target needs it).
  T-bbs-photon-apex keeps that global part, planned.

**§ 2. The four regions of the regular HS-torus are annuli [r].** N54 § 4 found the hyperbolic case
direct and the de Sitter case without a boost-invariant transverse coordinate. There is one:
- `B_a = HS.boost 1 a` fixes `e₁` (`boost_one_snd_zero`, HSTorusModel.lean l.125) and preserves `Q`,
  so `σ ↦ σ₁/√|Q(σ)|` is `B_a`-invariant on `ℍ²±` and on `dS²` (on `dS²` it is `(dsHat σ).2 0`,
  HSCausal.lean l.158, with `dsHat_smul` l.179), while `hsTorusF (B_a σ) = hsTorusF σ + 2a`
  (`hsTorusF_boost`, l.494).
- On `dS²`, along the `1`-leaf over `u = (1, X, Y)`, `leafPt 1 u t = (t, tX − sY, tY + sX)`,
  `s = √(1 − t²)`, `Q = 1 − t²` (`minkQ_leafPt`, PhotonCircles.lean l.996), so
  `(dsHat σ).2 0 = X t/√(1 − t²) − Y`: strictly monotone in `t ∈ (−1, 1)` and onto `ℝ`, since `X ≠ 0`
  on `W_I ∪ W_J`. With `hsTorusPhi (θ, t)` (l.849): `Ψ(hsTorusPhi (θ, t)) =
  (log((1 + sin θ)/(1 − sin θ)), cos θ · t/√(1 − t²) − sin θ)`, a homeomorphism of
  `(−π/2, π/2) × (−1, 1)` onto `ℝ²`, and of `(π/2, 3π/2) × (−1, 1)` for `W_J`.
- On `ℍ²±`, `Ψ σ = (hsTorusF σ, σ₁/√(−Q σ))` is a homeomorphism onto `ℝ²`, inverse
  `x₀ ± x₂ = √(1 + r²) e^{±f/2}`, `x₁ = r` (then the sign of the sheet and the normalisation).
- In both cases `Ψ(n • σ) = Ψ σ + (2nζ, 0)`, so each region `orbitMk '' S` is
  `ℝ²/(2ζℤ × 0) ≅ AddCircle (2ζ) × ℝ ≅ Circle × ℝ`; the subspace topology on `orbitMk '' S` is the
  quotient one because the quotient map of a group action is open and `S` is saturated and open.
- One dispatch: **T-bbs-pospos-torus-annuli**, ready. It completes the ⚠ « annular » of
  HSTorusModel's checklist and gives § 3 its coordinates.

**§ 3. A route for the causality of the negative surgery (`bbsrem:pospos`) [r].** In the projective
coordinate `z = sign(X) e^{F/2}` on `∂ℍ²₊` (`n₋ ↦ 0`, `n₊ ↦ ∞`, `I = (0, ∞)`; `B_a` acts by
`z ↦ eᵃ z`), a point of `dS²` is its label pair `(z₁, z₂) = (z(ι₁ σ), z(ι₋₁ σ))` off the diagonal
(N53 § 4, `HSLabelPair`); the leaves of `𝓕₁` (fibres of `ι₁`) are `z₁ = const`, those of `𝓕₂` are
`z₂ = const`.
- *The return map before surgery.* Take the cut leaf `L = {z₁ = z₀}` in `W_I`. The `𝓕₂`-leaf
  `z₂ = c` starting on `L` goes once around `W_I/⟨B_ζ⟩` (`z₁` from `z₀` to `e^ζ z₀`) unless it meets
  the diagonal first, i.e. unless `c ∈ E = [z₀, e^ζ z₀]` (then it ends on a photon). Back on `L` the
  label is `e^{−ζ} c`. So the first-return map is the restriction of the Möbius map `S(z) = e^{−ζ} z`
  to `ℝP¹ ∖ E`, an interval of `L`; its fixed points `0`, `∞` are the two compact leaves (l.2138:
  « two fixed points $x_{1} < x_{2} < x_{\infty}$ »).
- *After surgery.* Gluing back by a parabolic `P_λ` fixing `u₀ = z⁻¹(z₀)` (which fixes `x = −u₀` and
  `y = u₀` in `HS²`, and maps `𝓕₂`-leaves to `𝓕₂`-leaves since it acts diagonally on labels) makes
  the return map `R_λ = P_λ ∘ S` on `ℝP¹ ∖ E`. With `P_λ` written `w ↦ w + λ` in
  `w = 1/(z − z₀)`: as `|λ| → ∞`, `P_λ → z₀` off `z₀`, so the two fixed points of `R_λ` tend to `z₀`
  and to `S⁻¹(z₀) = e^ζ z₀`, the two ends of `E`. For one sign of `λ` they approach from outside `E`
  (closed leaves survive: at `ζ = z₀ = 1`, `λ = −1000` gives fixed points `0.999` and `2.721`); for
  the other they enter `E` (at `λ = 5`, fixed points `1.33` and `2.05`, both in `(1, e)`; at
  `λ = 1000`, `1.001` and `2.716`), with an elliptic range in between (there, from about `λ = 0.3` to about `λ = 4`; `λ = 3` is elliptic, `λ = 5` is not).
- *Causality.* When `R_λ` is hyperbolic with both fixed points in the interior of `E`, every orbit of a
  point of `ℝP¹ ∖ E` converges to the attracting one, so it enters `E` in finitely many steps: every
  future `𝓕₂`-leaf ends on the future photon boundary; the backward orbits converge to the repelling
  fixed point, also in `E`, so every leaf comes from the past boundary. That is « every leaf of the new
  foliation $\cF_{2}$ […] joins the two boundary components ». The elliptic range is why the paper
  needs « sufficiently big ».
- *Which sign is « negative ».* Fixing it needs the convention of record for the two new singular
  points (DEC-232's `IsPositiveGlue` at a light-like point); the paper calls them « tachyons », but `x`
  and `y` are photons, so they become light-like singular points, not tachyons. A reading of record
  will be needed (a definitional one, under DEC-213, when the target is split).
- *Not ready.* The surgered surface is not built: `SingularHSStructure` (HSSuspension.lean l.905) is
  not a `SingularChartStructure`, so `KStructureGlue`'s pair gluing does not apply as it stands, and
  the two new singular points need links. Split when T-bbs-pospos-torus-annuli lands: (a) the regular
  part, a pair gluing of the torus cut along `L` (as `AdSTachyonGlue`), (b) the return-map lemma
  above, pure `PSL(2, ℝ)` on `ℝP¹`, (c) the links at `x`, `y`, (d) the assembly. T-bbs-pospos-surgery
  stays planned, owner planner, now with a route.

**§ 4. « not differentially » (l.2028) [r].** A singular HS-surface of record has charts at regular
points only (`SingularHSStructure`, DEC-281); there is no differentiable structure at `p̄`, so « the
foliation is not differentiable at `p̄` » has no statement of record. What can be said (and
HSIsotropicApexChart's chart already shows) is that the label-pair chart at `p̄` is a homeomorphism
that does not extend the HS-charts of the regular part in a `C¹` way across the seam; nothing in § 5
uses it. Recommendation: the clause is read as informal, by a DEC row under DEC-213 (§ 8); no target.

**§ 5. The W4 rows, with DEC-215's inputs named [r].** The question put: would carrying Poincaré–Hopf
(or another input) as a named cited input make one W4 row an assembly a closer can do?
- `bbscor:de_sitter_region_homeomorphic`. A named Poincaré–Hopf must be stated over a compact
  surface with boundary (or a closed one) with a line field and indices. The region `T` is open; its
  closure in `Σ` is not known to be a surface with boundary: that needs the photon part to be circles
  (§ 1, after the 1-manifold input), a collar at each photon circle, and the extreme BTZ-like points
  (isolated photons, § 1) are boundary *points*, not boundary circles. Moreover the isotropic leaves
  end **tangentially** on the photon circles (the `ε`-leaf over `u` lies on the projective line
  `P(u^⊥)`, tangent to the conic at `[u]`; `leafPt_eq`, PhotonCircles.lean, `t u + s m_ε(u)` with
  `m_ε(u) ⊥ u`), so the line fields extend to the boundary as its tangent field: the form of
  Poincaré–Hopf needed is the one for fields tangent to the boundary, not the usual outward one, and
  the index `+1` at a BTZ-like point is a winding number the library does not define. Each of these is a
  research step; a cited input that took them as hypotheses would be the corollary itself, which is
  not a factorisation. Not closer-sized.
- `bbscor:Lclosed`: Poincaré–Bendixson over the same compact surface; same obstruction.
- `bbsprop:hyphyp`: needs `bbscor:Lclosed` and `bbsprop:hypdegree0` (length minimisation, the paper's
  own proof, not a cited input). Not closer-sized.
- `bbsthm:converse`: « a direct translation of \cite[Theorem 1.3]{cpt} »; as a named cited input it
  would mark the row as cited, as `bbsthm:stabletime` is, but its statement needs convex polyhedra of
  `HS³`, the induced HS-structure on their boundary and the lengths of closed space-like geodesics of
  the de Sitter part; none exists. Not closer-sized.
- What does move: § 1 and § 2 are inputs of the first item (the boundary points, and the annulus as
  the model region of `bbsprop:hyphyp`'s proof).

**§ 6. The wedge chart (T-bbs-ads-wedge-chart) [r].** A route candidate, not yet checked against
`AdSBTZ`'s coordinates. At a point `O` of `c̃`, the half-planes `P₁`, `P₂` through `c̃` are, in the
link of `O`, two half great circles from `p` to `−p` (`p` the direction of `c̃`), and the closed region
between them is radially the cone over the lune between those half circles; `γ` fixes `O` and acts on
the link by an element of `Γ_p`. The lune glued by `dγ` is `𝔢(L)` for the wedge circle `L` of
`IsWedgeLink`, and the κ-suspension's own radial map (the vertex chart of `e(Σ)`) is the « exponential
from the link to the wedge » that N53 § 8 lacked: the glued wedge near `O` should be isomorphic to a
vertex neighbourhood of `e(𝔢(L))`, with `c̃` near `O` going to the singular line through the vertex.
Every point of `c̃` is such an `O` (the stabiliser of `c̃` contains the translations along it, which
commute with `γ`). What is to be checked before a split: that `AdSTachyonGlue`'s rapidity coordinate
is the angle parameter of that lune, so that the vertex chart is compatible with `j₁`, `j₂`. No status
change.

**§ 7. What else in BBS waits on no ruling [r].** Re-read against the roadmap at 7fac3da6: § 6 waits on
the Geroch engine's graduation (T-ett-geroch-engine-strict) or on T-bbs-s6-ghtime and OQ-175; § 7 on
T-3p1-theta-graduate; T-bbs-vertex-germ-rigidity-general, T-bbs-ctc-vertex-curves and
T-bbs-hcausal-sphere are research with no route written; T-bbs-ads-btz-lines and l.1235 wait on § 6
above. Nothing else is closer-sized.

**§ 8. Recommended DEC row (under DEC-213).**
- « BBS § 5.2 (l.2027–2028), « extend continuously on sigularities (but not differentially) »: the
  parenthesis has no statement of record. A singular HS-surface carries charts at its regular points
  only (DEC-281), so differentiability at a singular point is undefined; the clause is read as an
  informal remark, and the isotropic foliations at a degree-2 space-like point are complete of record
  with items (i)–(iii) of T-bbs-ds-isotropic-spacelike. Delegated (DEC-213): a definitional choice. »

**§ 9. What would settle this entry.**
- **§ 1:** `HSPhotonApexZero.lean` compiled with `p̄` isolated in the photon part at the four
  degree-`0` light-like types. *Refuted* if a regular point of small height over `[0, 1]` reads in
  `∂ℍ²±`.
- **§ 2:** `HSTorusAnnuli.lean` compiled with the four homeomorphisms onto `Circle × ℝ` at `ζ = 1`.
  *Refuted* if `(dsHat σ).2 0` is not strictly monotone along some `1`-leaf of `W_I`.
- **§ 3:** the return-map lemma proved for `S` and `P_λ` on `ℝP¹`, with an explicit `λ₀` beyond which
  both fixed points lie in the interior of `E`; *refuted* if for every `λ` of one sign `R_λ` keeps a
  fixed point outside `E`.
- **§ 6:** the vertex chart of `e(𝔢(L))` matched with `AdSTachyonGlue`'s pieces near a point of `c̃`;
  *refuted* if the rapidity strips are not radial at `O`.

## N56 (2026-12-05) — after `HSPhotonApexZero`, `HSTorusAnnuli` and `HSPhotonApexArcs`: the photon part of a compact singular HS-surface split into three, two of them ready (the regular photons with the topology of the assembly; the singular photons of degree `0` and `2` through their links) and the global « circles and points » waiting on one delegated DEC row for the 1-manifold input; `bbsrem:pospos`'s surgery split, its return-map lemma ready (explicit thresholds `tanh(ζ/4)`, `coth(ζ/4)`) and its regular part waiting on one delegated reading; the wedge chart's radial check passes, the chart itself still has no closer-sized first piece

*The planner's entry (plan of 2026-12-05, BBS, forty-ninth), for the new targets
T-bbs-photon-regular-local, T-bbs-photon-singular-local and T-bbs-pospos-return-map (ready),
T-bbs-photon-global and T-bbs-pospos-regular (needs-ruling, both delegated under DEC-213), and the
refinements of T-bbs-photon-apex, T-bbs-pospos-surgery, T-bbs-ads-wedge-chart and
T-bbs-orbit-surface-topology. **[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of
the source dropped); **[l]** quotes or names a strict declaration of lean-gx at the hub's `HEAD`
e0e9da64, with file and line; **[d]** quotes `registers/DECISIONS.md`. **[r]** is the planner's
reasoning; nothing here is compiled. The algebra of § 4 was done by hand and checked against N55 § 3's
numerical values (`ζ = z₀ = 1`: `λ = 5` gives `1.328`, `2.046`). OQ-175, OQ-176,
T-ett-geroch-engine-strict, T-bbs-s6-ghtime, T-3p1-theta-graduate and l.2028's « not
differentially » are untouched. No earlier entry is edited.*

### Sources

- [p] l.1861: « In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected
  positive causal HS-surface. »
- [p] l.1866–1868: « \item \textit{Photons:} a photon is a point corresponding in every HS-chart to
  points in $\partial\HH^2_\pm$. Observe that a photon might be singular, \textit{i.e.} corresponds to
  a light-like singularity (a massless particle or an extreme BTZ-like singularity). »
- [p] l.1116 (`bbsdef:Hcausal`): « A singular HS-surface is causal if it admits no singularity of
  degree $\geq 4$ and no CCC. »
- [p] l.2165–2167: « Pick up a photon $x$ in the past boundary of one of these de Sitter components
  $T$, and let $L$ be the leaf of $\cF_{1}$ accumulating in the past to $x$. Then $L$ accumulates in
  the future to a point $y$ in the future boundary component. Cut along $L$, and glue back by a
  parabolic isometry fixing $x$ and $y$. »
- [p] l.2167–2168: « if this surgery is performed in the positive way, so that $x$ and $y$ become
  positive tachyons, then the resulting spacetime still admits two CCC, leaves of the foliation
  $\cF_{2}$. »
- [p] l.2168–2171: « But if the surgery is performed in the negative way, with a sufficiently big
  parabolic element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
  foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter
  region, which is therefore causal. »
- [p] l.1228–1229: « Clearly, these singular lines are space-like singularities, isometric to the
  singularities associated to a space-like $(\Gamma_p, \ell(p))$-circle $L$ of degree two. »
- [l] `lean-gx/GX/BBS/HSCausal.lean` l.219–223: `LinkType.IsHighDegree` is `4 ≤ k` at
  `.spacelike _ k`, `.lightlike _ _ k`, `.trivialHolonomy k`, and `False` otherwise; l.275:
  `def IsCausal : Prop := (∀ x ∈ A.sing, ¬ A.HasHighDegreeAt x) ∧ ¬ A.HasCCC`.
- [l] `lean-gx/GX/BBS/HSPhotonApexArcs.lean`, SCOPE (b) of the module docstring: « The transfer of
  the arc picture (4)(d) and of the interval (6) to an arbitrary singular HS-structure through a link
  `IsApexLink` is not formalized; only the non-isolation (7) is. » SCOPE (d): « The global statement
  (« a finite union of circles and points », T-bbs-photon-apex) is not claimed. »
- [l] `lean-gx/GX/BBS/HSClassification.lean` l.971: « At a non-time-like `p`, the regular link
  `ℓ(p)` has type `trivialHolonomy 2`. » (docstring of `GX.hasType_regular`, l.972).
- [l] `lean-gx/GX/BBS/HSSingularities.lean` l.1455–1458: `GammaLinkCircle.IsLiftedDev` carries
  `StrictMono D` and `∀ s, D (s + 1) = f (D s)`.
- [l] `lean-gx/GX/BBS/HSQuotient.lean` l.22: « **(i) The bridge.** `GX.SingularHSStructure.toChart`,
  `GX.SingularHSStructure.ofChart`, mutually » (the docstring item continues on l.23).
- [l] `lean-gx/GX/BBS/AdSBTZQuotient.lean` l.279–280: `adsRapidity w = Real.log (((adsCoverMap
  w).2.1 + w.space 1) / ((adsCoverMap w).2.1 - w.space 1)) / 2`; `lean-gx/GX/BBS/AdSGeodesics.lean`
  l.1005: `def adsInstP : Submodule ℝ (KAmb 2) := kSpan ((0 : ℝ), eSp 0)`.
- [d] DEC-281: « the quotient of a singular HS-structure by a group of HS-isomorphisms is
  SingularChartStructure.quotient (GX/BBS/KStructureQuotient.lean) through the field-for-field
  identification of SingularHSStructure M with SingularChartStructure (lorentz 2) (HS 2) M, so the
  (G, X) quotient, pair and family gluings apply to HS-structures unchanged ».
- [d] DEC-215: « Poincaré–Hopf (for the isotropic line fields of a de Sitter region),
  Poincaré–Bendixson (for their leaves) and the classification of compact surfaces with boundary are
  carried as NAMED CITED INPUTS ».
- [d] DEC-216: « « topological surface » = Hausdorff and locally homeomorphic to ℝ² »
  (`GX.IsTopologicalSurface`, `lean-gx/GX/BBS/HSModel.lean` l.1428, field `t2Space`).

### Outcome

**§ 1. The regular photons, and the topology of the assembly [r].** At a regular photon `x` a chart
`e` of `A` reads the photon part as `e⁻¹(∂ℍ²₊ ∪ ∂ℍ²₋)` (`mem_photonPart_iff_of_notMem_sing`,
HSRegions.lean l.322). `∂ℍ²₊` and `∂ℍ²₋` are disjoint and closed in `HS 2`, each `≃ₜ ℝP¹`
(`rp1ToBdPlus`, `rp1ToBdMinus`, PhotonCircles.lean l.387, l.602), and `RP1.proj` is injective and
open on an interval of length `< 1`: so `x` has an open neighbourhood whose photon part is an embedded
`ℝ`. The topology of the global statement needs no input up to the last step: let `P` be closed in a
compact Hausdorff `X`, every point of `P` isolated in `P` or with an open `U` such that `U ∩ P` is the
range of an embedding of `ℝ`. A point of an embedded open interval is not isolated, so the isolated
points `F` form an open subset of `P` which is also closed in `P` (a limit of isolated points has no
interval neighbourhood, and is not isolated either), hence compact and discrete: finite. `P ∖ F` is
compact, locally `ℝ`, locally connected, so its components are open and finitely many. One dispatch:
**T-bbs-photon-regular-local**, ready, with HS² as instance (photon part `∂ℍ²₊ ∪ ∂ℍ²₋`,
`photonPart_ofHSSurface_hs2`, HSRegions.lean l.608: no isolated point, two components).

**§ 2. The singular photons [r].** A singular photon `x` of a singular HS-surface has a link `C` at
`p̄` (`hasApexLinks`, HSRegions.lean l.625) with `C.pt` light-like (`photon_sing_lightlike`, l.637).
The light-like types are `.cuspidal b`, `.extremeBTZ b`, `.lightlike b c k` and `.trivialHolonomy k`
(PairType, HSClassification.lean l.134: the other types have `C.pt` time-like or de Sitter).
- `.lightlike b c k`: `k` is even and `≥ 2` (`HasType.degree_even`, l.711).
- `.trivialHolonomy k`: `D` is strictly increasing and `D (s + 1) = D s + k`, so `k ≥ 1`;
  `IsLiftedDev.even_of_nonneg` (HSSingularities.lean l.2478) with `g = 1` makes `k` even.
- So with no singularity of degree `≥ 4` (the first clause of `IsCausal`, which is all the global
  statement needs; the CCC clause is not used) the type is one of `.cuspidal b`, `.extremeBTZ b`
  (isolated: `IsApexLink.photon_isolated_of_cuspExtreme`, HSPhotonApexZero.lean l.340),
  `.lightlike b c 2` or `.trivialHolonomy 2`. In both degree-`2` cases `B(p, w(·))` has two zeros in a
  period: the first by `ncard_zeros_of_lightlike` (HSPhotonApexArcs.lean l.878), the second by the
  same count with `g = 1` (`IsLiftedDev.ncard_chartFiber`, HSIsotropicApex.lean l.511, asks only for a
  fixed point of `g`). Then `photon_interval_of_ncard_two` (l.949) gives an embedded `]−1, 1[` through
  `p̄` equal to the photon part near `p̄`.
- What is missing is the transfer through `φ` (HSPhotonApexArcs SCOPE (b)), and both halves of it
  are in the library's own proofs: regular points as in `IsApexLink.photon_not_isolated_of_lightlike`
  (l.1095; the chart change is in `SO₀(1,2)`, which preserves `∂ℍ²±`), and on `{ht < δ}` the only
  singular point is `x ↦ p̄`, as in `IsApexLink.photon_isolated_of_cuspExtreme`.
- `.trivialHolonomy 2` at a light-like `p` is the type of the regular link `ℓ(p)` (`hasType_regular`):
  a point declared singular with a regular link. It has to be covered, since nothing in
  `IsSingularHSSurface` forbids it; it gives the interval, as it should.
One dispatch: **T-bbs-photon-singular-local**, ready; independent of § 1 (its conclusion is stated in
the explicit form, no definition shared).

**§ 3. The global statement, and the input it needs [r].** With § 1 and § 2, the photon part `𝒫` of a
compact singular HS-surface with no singularity of degree `≥ 4` is closed (`isClosed_photonPart`,
HSRegions.lean l.474), so § 1's topology applies: `𝒫 = F ⊔ N`, `F` finite, `N` with finitely many
components, each compact, connected, Hausdorff (DEC-216) and locally `ℝ`. « Circles » is then the
classification of compact connected 1-manifolds, which is not in mathlib and which DEC-215's list does
not name. As N54 § 3 recommended, it is carried as a named cited input in the form of
`GX.BTZLine.CountableLinesInput` (GX/BTZ/RichardsSplit.lean): a hypothesis `Prop`, never an axiom,
universe-polymorphic, `GX.CompactOneManifoldInput.{u} : Prop := ∀ (X : Type u) [TopologicalSpace X]
[T2Space X] [CompactSpace X] [ConnectedSpace X], (∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty
(U ≃ₜ ℝ)) → Nonempty (X ≃ₜ Circle)`. It is true (compactness gives second countability, and
`ConnectedSpace` gives non-emptiness). It is a factorised proof in DEC-213's sense (a result of a
theory the hub does not cover, carried as a named cited input), so the ruling is delegated; the DEC row
is § 6 (a). The assembly is then one short file: **T-bbs-photon-global**, needs-ruling on that row
and planned after § 1 and § 2. The hypothesis is weaker than the paper's (no positivity, no
connectedness, no CCC clause), which `Lean ≥ paper` allows.

**§ 4. `bbsrem:pospos`, the return map [r].** N55 § 3's lemma has explicit thresholds. In the affine
coordinate `z` of `ℝP¹` (`RP1.mk (z + i)`), `S = diag(e^{−ζ/2}, e^{ζ/2})` acts by `z ↦ e^{−ζ} z`, and
the parabolic fixing `z₀` with `w ↦ w + λ` in `w = 1/(z − z₀)` is
`P_λ = [[1 + λz₀, −λz₀²], [λ, 1 − λz₀]]` (determinant `1`, trace `2`). Write `a = e^{−ζ}`.
- `tr(P_λ S) = 2 cosh(ζ/2) − 2λz₀ sinh(ζ/2)`; so `R_λ = P_λ S` is hyperbolic iff `λz₀ < tanh(ζ/4)`
  (trace `> 2`) or `λz₀ > coth(ζ/4)` (trace `< −2`), elliptic strictly between. At `ζ = z₀ = 1`:
  `tanh(1/4) ≈ 0.245`, `coth(1/4) ≈ 4.08`, matching N55 § 3's « from about `λ = 0.3` to about
  `λ = 4` ».
- The finite fixed points solve `f(z) = λa z² + ((1 − a) − λz₀(1 + a)) z + λz₀² = 0` (for `λ ≠ 0`
  the point `∞` is not fixed: `R_λ(∞) = (1 + λz₀)/λ`). `f(z₀) = (1 − a) z₀ > 0` and
  `f(e^ζ z₀) = (e^ζ − 1) z₀ > 0` for every `λ`; the discriminant is
  `(1 − a)² (λ²z₀² − 2λz₀ coth(ζ/2) + 1)`, whose roots in `λz₀` are `tanh(ζ/4)`, `coth(ζ/4)`.
- *Destruction*, `λz₀ > coth(ζ/4)`: `λ > 0`, two real roots, and the vertex
  `z* = z₀(1 + a)/(2a) − (1 − a)/(2λa)` lies in `(z₀, e^ζ z₀)` (since `λz₀ > 1` and `λ > 0`); with `f > 0`
  at both ends, both fixed points lie in the open interval. A hyperbolic orbit converges to the
  attracting fixed point forwards and to the repelling one backwards, so every point of `ℝP¹ ∖ E`
  enters `E = [z₀, e^ζ z₀]` in finitely many steps both ways.
- *Survival*, `λz₀ < tanh(ζ/4)`: for `λ < 0`, `f` is concave and positive at both ends of `E`, so
  both roots lie outside `E`; for `0 < λz₀ < tanh(ζ/4) < 1` the vertex is `< z₀` and `f` increases on
  `E`, so both roots are `< z₀`; for `λ = 0`, `R = S` fixes `0` and `∞`.
- The check: `ζ = z₀ = 1`, `λ = 5`: `1.8394 z² − 6.2073 z + 5 = 0`, roots `1.328` and `2.046`, both
  in `(1, e)`.
One dispatch, pure `SL(2, ℝ)` on `ℝP¹`: **T-bbs-pospos-return-map**, ready. Which sign of `λ` is
the printed « negative way » is not decided here (§ 5).

**§ 5. `bbsrem:pospos`, the surgered surface [r].** N55 § 3 found that `SingularHSStructure` is not a
`SingularChartStructure`, so `KStructureGlue` would not apply; that was wrong: DEC-281 identifies them
field for field and HSQuotient.lean (l.108, l.117) carries the bridge, so the pair gluing
`SingularChartStructure.glue` (KStructureGlue.lean l.284) and its Hausdorff criterion
`t2Space_glue_iff` (l.454) apply to HS-structures unchanged. No gluing infrastructure is missing.
- *(a) The regular part.* `u₀` in the arc `I`, `ℓ` the open leaf `leafOver 1 u₀ ∩ dS²` from
  `x = −u₀` to `y = u₀`, `P ≠ 1` in `SO₀(1,2)` fixing `u₀`. `M₁` = the torus minus the image `K` of
  `closure ℓ` (compact, so closed). The strip `V = {σ ∈ dS² : ι₁ σ ∈ J}`, `J` a short arc of `I`
  about `u₀`, and `V ∖ ℓ = V₋ ⊔ V₊` by the side of `ι₁ σ`; `P` fixes `u₀` and preserves the
  orientation of `ℝP¹`, so it maps a short right-hand arc at `u₀` into `J` on the same side, and
  `ι₁ (P σ) = P (ι₁ σ)` (`iota_smul`, PhotonCircles.lean l.859). `j₂` the inclusion `V ∖ ℓ → V`,
  `j₁ = π` on `V₋` and `π ∘ P` on `V₊` (with `V₊` shrunk). Hausdorff: a sequence of `V ∖ ℓ`
  converging in `V` to a point of `ℓ` has `j₁`-images converging to a point of `K`, which is not in
  `M₁` (`P ℓ = ℓ`). This is « cut along `L`, and glue back by `P` » read as a pair gluing, the reading
  DEC-280 (a) took for the tachyon of l.1218–1227; for this remark it has no row, so the target waits
  on one delegated DEC row (§ 6 (b)): **T-bbs-pospos-regular**, needs-ruling.
- *(c) The points `x`, `y`.* Going once around `x` in the surgered surface the holonomy is the regular
  one composed with `P`, so the link at `x` has a lifted holonomy `δ² g` with `g` parabolic: type
  `.lightlike b c 2` (a massless particle), never a tachyon (`x ∈ ∂ℍ²₋` is light-like, and a tachyon
  is a space-like singularity). The printed « positive tachyons » (l.2167–2168) is therefore a
  misnomer, and « positive » can be read through `LinkType.lightlike`'s own `positive` flag
  (`∀ x, x ≤ g x`, HSClassification.lean l.156–159), which then fixes which sign of `λ` is the
  « negative way ». That reading replaces a printed word, so it is a restatement question when (c) is
  split; it is not asked now. Planned inside T-bbs-pospos-surgery, with (d) the assembly (the return
  map of § 4 read on the surgered surface; the hyperbolic regions annuli).

**§ 6. Recommended DEC rows (under DEC-213).**
- (a) « BBS § 5 opening (l.1866–1868, « the photons a finite union of circles and points »;
  T-bbs-photon-global): the classification of compact connected 1-manifolds (a compact connected
  Hausdorff space every point of which has an open neighbourhood homeomorphic to ℝ is homeomorphic to
  the circle) is carried as a NAMED CITED INPUT, the hypothesis GX.CompactOneManifoldInput of lean-gx,
  never an axiom (as GX.BTZLine.CountableLinesInput, GX/BTZ/RichardsSplit.lean), added to DEC-215's
  list and moved into orbit-surface-topology when that package exists; a statement resting on it is
  reported as resting on a cited input. Delegated (DEC-213): a factorised proof. »
- (b) « BBS bbsrem:pospos (l.2165–2167, « Cut along $L$, and glue back by a parabolic isometry fixing
  $x$ and $y$ »; T-bbs-pospos-regular): the surgered surface off x and y is read, of record, as the
  pair gluing (SingularChartStructure.glue through DEC-281's bridge) of the torus minus the closed leaf
  with a strip about the leaf, along the identity on one side of the leaf and the parabolic P on the
  other, as DEC-280 (a) read the tachyon of l.1218–1227; x and y are added by links in a later step.
  Delegated (DEC-213): one parametrised construction. »

**§ 7. The wedge chart (T-bbs-ads-wedge-chart) [r].** N55 § 6 asked whether the rapidity strips are
radial at a point `O` of `c̃`. They are, for every geodesic from `O`: `c̃` lies over the plane
`adsInstP` (AdSGeodesics.lean l.1005) on which both linear forms `t ± y₂` of `adsRapidity`
(AdSBTZQuotient.lean l.279–280, `t = (adsCoverMap w).2.1`, `y₂ = w.space 1`) vanish, and a geodesic
from `O` in the ambient space is `a(s) O + b(s) v`, so `(t + y₂)/(t − y₂)` is constant along it
(`= (t + y₂)(v)/(t − y₂)(v)`). So `E` near `O` is the cone over the lune of directions whose normal
part is future time-like, with the rapidity as the lune's angle; `γ₀` acts on that lune as the boost
of the normal plane. The route of N55 § 6 stands. What is still not sized is the chart itself: an
isomorphism from a vertex neighbourhood of `e(𝔢(L))` (with its singular line) onto a neighbourhood of
`O` in a completed space that does not yet exist. The natural order is to *define* the completion by
the chart (glue AdSTachyonGlue's space with a neighbourhood of the singular line of `e(𝔢(L))` along
an isomorphism of their regular parts), which needs that isomorphism first, between the regular part
of `e(𝔢(L))` near the vertex and the strip-glued wedge near `O`: two gluings matched piece by piece
through the κ-suspension's charts. That is not one dispatch, and no smaller piece is useful alone (the
radial lemma above is a few lines inside it). No status change.

**§ 8. Anything else in BBS [r].** Re-read at e0e9da64 against the ledger's open rows: the W4 rows
(`bbsthm:converse`, `bbsprop:hypdegree0`, `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed`,
`bbsprop:hyphyp`, `bbsthm:thierry`) are as N55 § 5 left them; § 6 and § 7 wait on the author's
targets named in the preamble; T-bbs-vertex-germ-rigidity-general, T-bbs-ctc-vertex-curves and
T-bbs-hcausal-sphere still have no written route. Nothing else is closer-sized. Once § 3 is in,
`bbscor:de_sitter_region_homeomorphic`'s first missing input (the photon part as circles and points)
exists; the collars and the tangential Poincaré–Hopf of N55 § 5 remain.

**§ 9. What would settle this entry.**
- **§ 1:** `HSPhotonRegular.lean` compiled, with HS²'s photon part shown to have two components and
  no isolated point. *Refuted* if a regular photon has no interval neighbourhood in some chart.
- **§ 2:** `HSPhotonSingular.lean` compiled, with the four light-like types of degree `≤ 2` covered
  and the three instances. *Refuted* if a `.trivialHolonomy k` circle at a light-like point has odd
  `k` or `k ≤ 0`.
- **§ 3:** the DEC row (a), then `HSPhotonGlobal.lean` with HS² (two circles) and a cuspidal
  `𝔢(L)` (`p̄`, `−p̄` isolated). *Refuted* if a compact singular HS-surface with no singularity of
  degree `≥ 4` has a photon part with infinitely many isolated points.
- **§ 4:** `PosposReturnMap.lean` compiled with both thresholds; *refuted* if for some
  `λz₀ > coth(ζ/4)` a fixed point of `R_λ` lies outside `(z₀, e^ζ z₀)`.
- **§ 5:** the DEC row (b), then `HSPosposGlue.lean` compiled, Hausdorff, with an instance at
  `ζ = z₀ = 1`, `λ = 5`.

## N57 (2026-12-05) — after `HSPhotonRegular`, `HSPhotonSingular`, `HSPhotonGlobal`, `PosposReturnMap` and `HSPosposGlue`: `bbsrem:pospos`'s pieces (c) and (d) sized for both signs of `λ`; the destruction threshold is `tanh(ζ/4)`, not `coth(ζ/4)`, and its proof is one lift argument (ready); the link at the photon `x` is `ℝ/⟨δ² g⟩` with a cut-open chart onto `HS² ∖ closure ℓ`, and `y` is the antipodal apex of the same suspension (ready); the completion and the leaf-level return map planned; the surgered region is `d̃S²/⟨γ̃⟩` with `γ̃` fixed-point free, hence causal; the wedge chart and the W4 rows unchanged

*The planner's entry (plan of 2026-12-05, BBS, fiftieth), for the new targets
T-bbs-pospos-threshold and T-bbs-pospos-link (ready), T-bbs-pospos-complete and
T-bbs-pospos-leaf-return (planned), and the refinements of T-bbs-pospos-surgery,
T-bbs-ads-wedge-chart and T-bbs-s45-hs-classification. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** quotes or names
a strict declaration of lean-gx at the hub's `HEAD` 600b69e8, with file and line; **[d]** quotes
`registers/DECISIONS.md`. **[r]** is the planner's reasoning; nothing here is compiled. The numerical
check of § 2 was run by the planner in Python (double precision, 300 sample points, at most 3000
iterations). OQ-175, OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime, T-3p1-theta-graduate,
l.2028's « not differentially » and the sign of the « negative way » (l.2168) are untouched: every
statement below is made for both signs of `λ`. No earlier entry is edited.*

### Sources

- [p] l.2167–2168: « The main argument in the proof above is that if this surgery is performed in
  the positive way, so that $x$ and $y$ become positive tachyons, then the resulting spacetime still
  admits two CCC, leaves of the foliation $\cF_{2}$. »
- [p] l.2168–2171: « But if the surgery is performed in the negative way, with a sufficiently big
  parabolic element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
  foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter
  region, which is therefore causal. »
- [p] l.2136: « We consider the first return $f'$ map from $L'_{1}$ to $L'_{1}$ along future
  oriented leaves of $\cF'_{2}$: »
- [p] l.2138: « It admits two fixed points $x_{1} < x_{2} < x_{\infty}$, corresponding to the two
  compact leaves »
- [l] `lean-gx/GX/BBS/PosposReturnMap.lean` l.553–554: `theorem destruction {ζ z₀ l : ℝ} (hζ : 0 < ζ)
  (hz₀ : 0 < z₀)` / `(hl : (Real.tanh (ζ / 4))⁻¹ < l * z₀) :`; l.650: `theorem survival {ζ z₀ l : ℝ}
  (hζ : 0 < ζ) (hz₀ : 0 < z₀) (hl : l * z₀ < Real.tanh (ζ / 4)) :`; l.57: « **(b) Not decided.**
  Which sign of `λ` is the printed « negative way » (N56 § 5 (c)). »
- [l] `lean-gx/GX/BBS/HSPosposGlue.lean` l.95: « **(c) Not here.** The points `x`, `y` and their
  links; the foliations `𝓕₁`, `𝓕₂` of the surgered » (the item continues on l.96–97).
- [l] `lean-gx/GX/BBS/RP1Circles.lean` l.1724–1725: `def GammaP : Subgroup (Causal.Flat.lorentz 2)
  where` / `carrier := {A | (A : Causal.Minkowski 2 ≃ₗ[ℝ] Causal.Minkowski 2) p = p}`.
- [l] `lean-gx/GX/BBS/GammaPElements.lean` l.495–496: « at a light-like `p`, an element `ρ ≠ 1` of
  `Γ_p` fixes a direction iff it is one of the two tangent directions. »
- [l] `lean-gx/GX/BBS/HSLinkRemarks.lean` l.170–171: `def SourceFirst (x : HS 2) (w : 𝕄) (src :
  Bool) : Prop :=` / `∀ v : 𝕄, Causal.Flat.minkB (x : 𝕄) v = 0 → vol3 x w v < 0 → (FutureSide w v ↔
  src = true)`.
- [l] `lean-gx/GX/BBS/BiSuspQuotient.lean` l.268–270: « **The cone chart of `𝔢(L)` over a chart `c`
  of the maximal atlas of `L`**, with its canonical lift: a chart of `suspAtlas Δ`
  (`cone_mem_suspAtlas`). »
- [l] `lean-gx/GX/BBS/HSSingularities.lean` l.1369–1370: `def linkCover (θ : TpHS p ≃ₗ[ℝ] ℂ) (t :
  ℝ) : Link p :=` / `(linkHomeomorph p θ).symm (Circle.exp (π * t))` (period `2`); l.1455–1458:
  `IsLiftedDev` carries `StrictMono D` and `∀ s, D (s + 1) = f (D s)`.
- [d] DEC-296: « the surgered surface off x and y is read, of record, as the pair gluing
  (SingularChartStructure.glue through DEC-281's bridge) of the torus minus the closed leaf with a
  strip about the leaf, along the identity on one side of the leaf and the parabolic P on the other,
  as DEC-280 (a) read the tachyon of l.1218–1227; x and y are added by links in a later step ».
- [d] DEC-295 (the 1-manifold input, used in § 8 only as the state of the photon part).

### Outcome

**§ 1. Can (c) and (d) be stated without the sign of l.2168? [r]** Yes. Every piece below is stated
in the parameter `λ` of the parabolic (`PosposGlue.parab λ`, or `Pospos.P z₀ λ` in the return-map
frame), for both signs: the link's positivity flag is given as an explicit function of the sign of
the null rotation (§ 3), the destruction regime as an inequality `λz₀ > tanh(ζ/4)` in the
return-map frame (§ 2). Which sign the paper calls « negative » is then a dictionary entry the author
can add afterwards; nothing waits on it. What does need care is the frame: the return map read on
`HSPosposGlue`'s surface is `B_ζ^{∓1} P^{±1}` up to conjugation (§ 5), so « destruction for
`λ > 0` in `PosposReturnMap`'s frame » may be destruction for `λ < 0` in `HSPosposGlue`'s; T-bbs-
pospos-leaf-return fixes that, and only then can the remark's « in the negative way » be compared
with the library's flag.

**§ 2. The threshold is `tanh(ζ/4)` [r].** `PosposReturnMap` proves destruction for
`λz₀ > coth(ζ/4)` and survival for `λz₀ < tanh(ζ/4)`. The elliptic range between, and the two
parabolic values, are covered by one argument that needs no fixed point.
- *The end map.* `S` sends `e^ζ z₀` to `z₀` and `P_λ` fixes `z₀`, so `R_λ` maps the right end of
  `E = [z₀, e^ζ z₀]` to its left end, for every `λ`.
- *The lift.* Take a lift `[α, β]` of `E` in `ℝ` (`β − α < 1`) and the lift `h` of `R_λ` that sends
  the end of `[α, β]` over `e^ζ z₀` to the end over `z₀`. If `h(x) = x` with `x` over a point of `E`,
  strict monotonicity of `h` against the end map forces `x` to be both ends: impossible. So a fixed
  point of `h` lies over a fixed point of `R_λ` outside `E`.
- *No fixed point outside `E` above `tanh`.* For `λz₀ > tanh(ζ/4)`: `λ > 0`, so `∞` is not fixed; the
  discriminant `(1 − e^{−ζ})² (λ²z₀² − 2λz₀ coth(ζ/2) + 1)` is negative strictly between `tanh(ζ/4)`
  and `coth(ζ/4)`; at and above `coth(ζ/4)` the roots of `f` lie in `(z₀, e^ζ z₀)` (the vertex
  lies there once `λz₀ > 1`, and `f > 0` at both ends). Hence `h` has no fixed point and `h − id`
  has a constant sign.
- *Entry.* An orbit of a point of the complement lift that never meets the lift of `E` is monotone
  (the sign of `h − id`) and bounded (it cannot jump over the lift of `E`: `h` is increasing and
  maps the ends as above), so it converges, and its limit is a fixed point of `h`: a contradiction.
  Backwards with `h⁻¹`. So every `w ∉ E` enters `E` in finitely many steps both ways.
- *Below and at `tanh`.* For `λz₀ < tanh(ζ/4)` survival gives a fixed point outside `E`; at
  `λz₀ = tanh(ζ/4)` the double root is outside `E` by `quad_pos` (valid below `coth`). A fixed point
  never enters `E`: a closed leaf survives.
- *The check* (`ζ = z₀ = 1`, `tanh(1/4) ≈ 0.2449`, `coth(1/4) ≈ 4.083`): for
  `λ ∈ {0.25, 0.3, 0.5, 1, 2, 3, 4, 4.08, 4.1, 5}` every sample point outside `E` enters `E` both ways
  (worst `43` steps at `λ = 0.25`, `1` step from `λ = 3` on); for `λ ∈ {0.2, 0.24, −1}` some never do.
  At `λ = 1` (elliptic, trace `2e^{−1/2}`): `R • ∞ = 2 ∈ [1, e]`, `R⁻¹ • ∞ = 0`, `R⁻² • ∞ = e/2`.
So the printed « sufficiently big » is, in this frame, exactly `λz₀ > tanh(ζ/4)`; T-bbs-pospos-
threshold (ready).

**§ 3. The link at `x` and its cut-open chart [r].** The cut of l.2167 is along
`ℓ = leafOver 1 u₀ ⊂ P(u₀^⊥)`, and `P(u₀^⊥)` is the projective line tangent to the photon circles at
`u₀` and `−u₀`. So the cut direction `σ₀` at `x = −u₀` is a *tangent* direction, and every
`γ ∈ Γ_x ∖ {1}` fixes it (GammaPElements l.495–496). That is what makes the surgery well defined at
`x`, and it settles the shape of the link:
- the lift `g` of `γ` with a fixed point fixes every lift `t₀` of `σ₀`; `L = ℝ/⟨δ² g⟩` (lifted
  holonomy `δ² g`, `g` parabolic) has type `.lightlike b _ 2`, the flag being `∀ t, t ≤ g t` or its
  reverse, i.e. the sign of the null-rotation parameter `s` of `γ = nullBoost s` (in the oriented
  frame). Both signs occur; which flag is « positive way » is not asked.
- with `D(s₀) = t₀`, `D` maps `]s₀, s₀ + 1[` onto `]t₀, t₀ + 2[` (`D(s₀ + 1) = g(t₀) + 2`), where
  `linkCover` (period `2`) is injective: a chart `c` of `L` with source `L ∖ {E s₀}` and target
  `ℓ(x) ∖ {σ₀}`. The cone chart over `c` (BiSuspQuotient l.268–270) is an HS-chart of `𝔢(L)` whose
  source is `𝔢(L)` minus the closed meridian over `E s₀` and whose target is `HS²` minus
  `suspSeg x σ₀`, the closed half great circle from `x` to `−x` in the direction `σ₀`, which is
  `closure ℓ` (`ℓ ∪ {±u₀}`).
- `−x = u₀ = y`: the other singular point is the antipodal apex of the same `𝔢(L)`, with link
  `C.antipode` of type `.lightlike true _ 2`. One suspension carries both.
- The existing cut-glue link (`IsCutGlueLink`, HSLinkRemarks) is not reused: its side rule
  `SourceFirst` quantifies over `v ∈ x^⊥` with `vol3 x w v < 0`, and at a light-like `x` with `w`
  tangent, `x^⊥ = span(x, w)`, so `vol3 x w v = 0` and the rule is vacuous for both values of `src`.
- `HSPosposGlue` allows any `P` fixing the *ray* of `u₀` (its checklist: « weakened: any
  `P ∈ SO₀(1,2)` with `P u₀ = u₀` »). A boost fixing that ray scales the vector `u₀` by `e^a ≠ 1`,
  so it is not in `Γ_x` (the vector stabiliser), nor conjugate into any `Γ_p` (the eigenvalue on the
  fixed null vector is a conjugacy invariant); such a surgery does not complete to a singular
  HS-surface at `x`. The completion needs `P` parabolic, as l.2167 prints.
One dispatch: T-bbs-pospos-link (ready), independent of § 2.

**§ 4. The completion [r].** With § 3, `x` and `y` are added by one pair gluing, as DEC-296 foresaw
(« x and y are added by links in a later step »): DEC-296's `Space` (regular, the torus minus
`{x, y}`) glued with an open neighbourhood `N` of the closed meridian of `𝔢(L)` along
`j₁ : N ∖ {p̄, −p̄} → Space`. Off the meridian `j₁` reads the cut-open chart; across the open meridian
it reads the chart over `L` minus the direction opposite to `σ₀`, whose chart change with the
cut-open chart is an element of `Γ_x`, which must be `P` on the side `F > F₀` (this decides whether
the link's lifted holonomy is `δ² g` for the lift of `P` or of `P⁻¹` in `HSPosposGlue`'s convention).
Hausdorff by `t2Space_glue_iff` (nets converging to an apex leave every compact of `Space`); compact
(the image of the torus minus a neighbourhood of `K` and of a compact sub-neighbourhood of the
meridian). No polar map is needed, unlike `DSTriangleApex`. T-bbs-pospos-complete, planned after
§ 3; no ruling.

**§ 5. The return map on the surgered surface [r].** By the label pair (`HSLabelPair`), the cut leaf
is `{dsOfPair 1 (u₀, v)}` and the transverse `1`-leaves are the fibres of `ι₋₁`. Assume `F` increases
along future `1`-leaves (to be checked: `dsLabel_isoCurve_eq_rot` rotates `ι₁` positively, and
`F = kLog ∘ Im` of the label increases with the angle on the arc `I`). The future `1`-leaf from
`dsOfPair 1 (u₀, v)` enters `V₊`, where `ι₂ σ = ι₁ (π (P σ))`; in the torus it continues as the leaf
with `ι₋₁ = P v`, `F` running over `]F₀, F₀ + 2ζ[`, and comes back to the cut leaf from the side
`F < F₀` at `dsOfPair 1 (u₀, B_ζ⁻¹ P v)`, provided `P v` is not met by `ι₁` on the way, i.e. `v`
off `P⁻¹` of the arc from `u₀` to `B_ζ u₀`. So the return map is `B_ζ⁻¹ P` (if `F` decreases:
`B_ζ P⁻¹`), conjugate by `P` to `P B_ζ⁻¹`, to be matched with `Pospos.R` through `slUpper_conj_eq`.
The statement is three `IsoFutArc` steps; it is planned (T-bbs-pospos-leaf-return) until the
direction of `F` is checked, because it decides the sign of `λ` in the conjugate.

**§ 6. Why the surgered region is causal: a model [r].** For `λz₀ > tanh(ζ/4)` (in the return-map
frame) the surgered de Sitter region `D′` is the band `{F₀ ≤ F ≤ F₀ + 2ζ}` of `W_I` with its two
boundary leaves glued by `γ′ = B_ζ P` (or its inverse). Developing it band by band along a lift
`γ̃′` of `γ′` to `ℝP̃¹` normalised by the band (it sends the lift of `u₀` to the lift of `B_ζ u₀`),
the bands `γ̃′ⁿ Ũ` chain along the orbit of `ũ₀`. By § 2's lift argument `γ̃′` has no fixed point
exactly above `tanh(ζ/4)`, so the orbit is unbounded both ways and `D′ ≅ d̃S²/⟨γ̃′⟩`, `d̃S²` the
strip `{ũ < ṽ < ũ + 1}` of `ℝP̃¹ × ℝP̃¹` (ũ, ṽ the lifted labels). Along a future causal curve of
`dS²` the future footprint on `∂ℍ²₊` shrinks: one label moves forward and the other backward
(`ũ` up, `ṽ` down, `ṽ − ũ` from `1` at the past boundary to `0` at the future one). A closed causal
curve of `D′` lifts to a curve from `p̃` to `γ̃′ᵐ p̃`; `m = 0` is impossible (`ṽ − ũ` strictly
decreases), and for `m ≠ 0` the fixed-point-free `γ̃′ᵐ` moves both labels the same way: impossible.
So `D′` is causal, every `1`-leaf `{ṽ = c}` runs from the past boundary to the future one, and no leaf
is closed: the printed conclusion of l.2169–2171. Below `tanh(ζ/4)`, `γ̃′` fixes the lifts of its
fixed points and `{ṽ = fixed point}` closes up: the two compact leaves of l.2127 survive. This is the
route for (d) itself, which stays in T-bbs-pospos-surgery (owner planner): the identification
`D′ ≅ d̃S²/⟨γ̃′⟩` is a developing-map statement on a glued space, larger than one dispatch, and the
library has no `d̃S²` yet. The remark's « with a sufficiently big parabolic element » is
`λz₀ > tanh(ζ/4)`, sharp.

**§ 7. The wedge chart (T-bbs-ads-wedge-chart) [r].** §§ 3–4 are the « completion by the chart »
that N56 § 7 found missing for the wedge, one dimension down: the suspension cut along a meridian is
identified with the model cut along a half-line by one cone chart over the link minus a point, and
the completion is a pair gluing along it. For the wedge, the analogue is a κ-suspension chart of
`e(𝔢(L))` over `𝔢(L)` minus a meridian, i.e. § 3's cut-open chart at a de Sitter point lifted one
dimension. No split now: it reuses T-bbs-pospos-complete's pattern once that lands. No status change.

**§ 8. The W4 rows after `HSPhotonGlobal` [r].** The photon part of a compact singular HS-surface
with no singularity of degree `≥ 4` is finitely many points and circles (DEC-295's input). For
`bbscor:de_sitter_region_homeomorphic` the next missing inputs are a collar of each photon circle (a
neighbourhood split by the circle into a de Sitter side and a hyperbolic side; the local charts give
it near each photon, not globally) and Poincaré–Hopf for line fields tangent to the boundary (N55
§ 5); `bbscor:Lclosed` needs Poincaré–Bendixson on the compactified region; `bbsprop:hyphyp` both,
and `bbsprop:hypdegree0`. None is one dispatch; T-bbs-s45-hs-classification stays planned.
`bbsrem:pospos` advances through §§ 2–6. Nothing else in BBS outside the author's questions is
closer-sized (as N56 § 8).

**§ 9. Rulings.** None needed for the two ready targets (both state both signs and claim no printed
word). The sign of l.2168 remains the author's question, and is sharpened, not asked: once
T-bbs-pospos-leaf-return fixes the frame, the « negative way » can be read either as the library's
light-like flag of § 3 or as the regime of § 2; the author decides whether those coincide with the
printed word.

### What would settle this entry

- **§ 2:** `PosposThreshold.lean` compiled, with the instance at `λ = 1`. *Refuted* if for some
  `tanh(ζ/4) < λz₀ ≤ coth(ζ/4)` a point outside `E` never enters `E`.
- **§ 3:** `HSPosposLink.lean` compiled: type `.lightlike false _ 2` at `x` with both flags realised
  (`λ = ±5`), the cut-open chart onto `HS 2 ∖ closure (leaf baseU)`. *Refuted* if the chart's target
  is not the complement of `closure ℓ`.
- **§ 4:** `HSPosposComplete.lean`: a compact singular HS-surface with `sing = {x, y}` and apex links
  of degree `2`.
- **§ 5:** the direction of `F` along future `1`-leaves, then `IsoFutLeafRel` from a point of the cut
  leaf to its image under the return map.
- **§ 6:** an HS-isomorphism of the surgered region with `d̃S²/⟨γ̃′⟩`, or directly no closed causal
  curve in it for `λz₀ > tanh(ζ/4)`; *refuted* by a closed `1`-leaf there.

## N58 (2026-12-05) — after `PosposThreshold`, `HSPosposLink`, `HSPosposComplete` and `HSPosposLeafReturn`: the two surgered surfaces are one, by a map read off the uniform cut chart (ready); the causality of the surgered de Sitter region has an explicit time function `φ(ũ) − φ(ṽ)`, `φ` conjugating the lifted holonomy to a translation, so (d) splits into two independent pieces of real analysis and `dS²` geometry (ready) and an assembly (planned); the remark's surgery in one region leaves the other region's closed leaves, so the counterexample to `bbsprop:hyphyp` needs the surgery in both

*The planner's entry (plan of 2026-12-05, BBS, fifty-first), for the new targets
T-bbs-pospos-iso, T-bbs-ds-label-causal and T-bbs-pospos-conjugacy (ready) and T-bbs-pospos-causal
(planned), and the refinement of T-bbs-pospos-surgery. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** quotes or names
a strict declaration of lean-gx at the hub's `HEAD` 13ab9bc3, with file and line; **[a]** quotes
`lean-gx/campaign/T-bbs-pospos-complete/AUDIT-1.json`. **[r]** is the planner's reasoning; nothing
here is compiled. OQ-175, OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime, T-3p1-theta-graduate,
l.2028's « not differentially » and the sign of the « negative way » (l.2168) are untouched: every
statement below is made in the parameter `λ` of `PosposGlue.parab λ`, for the regime the library
proved, without naming either sign « negative ». No earlier entry is edited.*

### Sources

- [p] l.2162–2164: « consider a regular HS-surface made of one annular past hyperbolic region
  connected to one annular future hyperbolic region by two de Sitter regions isometric to the region
  $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}. »
- [p] l.2168–2171: « But if the surgery is performed in the negative way, with a sufficiently big
  parabolic element, the closed leaves of $\cF_{2}$ in $T$ are destroyed, and every leaf of the new
  foliation $\cF_{2}$ in the new singular surface joins the two boundary components of the de Sitter
  region, which is therefore causal. »
- [p] l.2058 (`bbsprop:hyphyp`): « Let $\Sigma$ be a positive, causal singular HS-surface. »
- [a] finding 1: « No global HS-isomorphism is proved between completed minus {xBar, yBar} and
  GX.PosposGlue.Space. » and its fix: « add a follow-up target proving the HS-isomorphism completed
  minus {xBar, yBar} = PosposGlue.Space, using the closer's sketch (Causal.Gluing.desc with iota2 o
  chi'^-1 near the leaf and iota1 o pi o q off it) ».
- [l] `lean-gx/GX/BBS/HSPosposComplete.lean` l.1150–1163 (in `twist`, l.1134): `obtain ⟨δ, hδ, hδ',
  hDm, hDp⟩ := exists_delta h s₀` … `set c' := locChart h hab hab' hD with hc'_def` … `set χ' :=
  Δ.cone c' hc' with hχ'`: the chart `χ'` is built from `s₀` and `δ` only, before `t₀` is used.
- [l] `lean-gx/GX/BBS/HSCausal.lean` l.162–164: `def DSLe (σ τ : HS 2) : Prop :=` / `σ ∈ HS.piece 2
  .deSitter ∧ τ ∈ HS.piece 2 .deSitter ∧` / `Causal.Flat.IsFutureCausal (dsHat τ - dsHat σ)`;
  l.462 `dsTime_mono` (its proof uses `Causal.Flat.minkB_le_zero_of_isFutureCausal`).
- [l] `lean-gx/GX/BBS/HSLabelPair.lean` l.672–674: at `dsPt35 = [(3/5, 1, 0)]`, `dsLabel 1 … =
  mink3 1 (3 / 5) (-(4 / 5))` and `dsLabel (-1) … = mink3 1 (3 / 5) (4 / 5)`; l.647–649: at
  `isoBaseDS = [(0, 1, 0)]` the labels are `mink3 1 0 (-1)` and `mink3 1 0 1`.
- [l] `lean-gx/GX/BBS/HSPosposLeafReturn.lean` l.977–978: `frameC * ((boostSL1 ζ)⁻¹ * slUpper (-(2 *
  l))) * frameC⁻¹ = (Pospos.R ζ 1 (-l))⁻¹`.
- [l] `lean-gx/GX/BBS/PosposThreshold.lean` l.233–238 (`exists_pow_smul_mem_arc`: `hend : g •
  RP1.proj a = RP1.proj b`, `hfix : ∀ w ∉ RP1.proj '' Icc a b, g • w ≠ w`); l.360–361
  (`R_smul_ne_of_notMem_E … (hl : Real.tanh (ζ / 4) < l * z₀) {w : RP1} (hw : w ∉ E ζ z₀) : R ζ z₀ l
  • w ≠ w`).

### Outcome

**§ 1. The two surgered surfaces are one [r].** DEC-296's `PosposGlue.Space` glues `M₁` (the torus
minus the closed leaf) with the strip `V ⊇ ℓ` along `W = V ∖ ℓ` by `j₁ = π ∘ q` (`q` the identity on
`V₋`, `P` on `V₊`); `HSPosposComplete`'s `CutChart.Space` glues the same `M₁` with `N ⊇ meridian`
along `N ∖ meridian` by `π ∘ χ`. The map `Φ : PosposGlue.Space → CutChart.Space` is
`Causal.Gluing.desc` of `ι₁` on `M₁` and, on `V`, `σ ↦ ι₁ (j₁ σ)` off `ℓ`, `σ ↦ ι₂ (χ'.symm σ)` on
`ℓ`. The quoted lines show that `twist`'s chart `χ'` does not depend on the meridian point: one cone
chart over `locChart h` on `]s₀ − δ, s₀ + δ[` has the whole open meridian in its source and sends it
onto `ℓ` (`range_suspMap_mk`, as in `twist`'s `hz0ℓ`). Near the meridian `twist` says `χ = χ'` on
`F < F₀` and `χ = P χ'` on `F > F₀`, which is `q ∘ χ'`: so `Φ` agrees with `ι₂ ∘ χ'.symm` on a
neighbourhood of `ℓ` in `V`, and is continuous and a local HS-isomorphism there; off `ℓ` it is
`ι₁ ∘ j₁`. Injective (`ι₁` is, and the meridian is not in the gluing domain), with range the complement
of `{x̄, ȳ}` (a point `ι₂ n`, `n ∈ N`, is `ι₁ (j₁ n)` off the meridian and `Φ (χ' n)` on the open
meridian). `IsIso` by locality (the ten-line HS form of `isIso_of_locally_eqOn`,
CommonSubExtension.lean l.156, which is stated for `SingularKStructure`). The consequence that makes
it worth a dispatch: `leafReturn` transported to the completed surface by `IsIso.isoFutLeafRel_map`
(HSIsotropicOrient.lean l.471), so the leaf-level results and the singular points live on one
surface. T-bbs-pospos-iso (ready). No ruling: [a] already judged the presentation a definitional
choice; this proves the two presentations isomorphic.

**§ 2. Why the surgered region is causal: a time function [r].** N57 § 6 routed (d) through
`D′ ≅ d̃S²/⟨γ̃′⟩`, a developing map on a glued space. A cheaper object does the same work. In
`PosposGlue`'s presentation the surgered de Sitter region `D′` is the band `B = {F₀ < F < F₀ + 2ζ}`
of `W_I` (one chart of `M₁`: `F` depends on `ι₁` only, so `M₁ ∩ W_I` is exactly the band, with no
wrapping) together with the part of `V` over `W_I`, glued along `V₋ → B` by `B_ζ` (top) and
`V₊ → B` by `P` (bottom). Write `ũ`, `ṽ` for lifts of the labels `ι₁`, `ι₋₁` to `ℝ`, chosen on `B`
with `ũ ∈ ]U₀, U₁[` (`U₀` over `u₀`, `U₁ = B̃U₀` over `B_ζ u₀`) and `ṽ ∈ ]ũ, ũ + 1[`, and on `V`
about `U₀`. Let `G̃ = B̃ ∘ P̃⁻¹` (`P̃` the lift of `P` fixing `U₀`), so `G̃ U₀ = U₁ > U₀`. If `G̃` has
no fixed point, there is a continuous strictly increasing `φ` with `φ ∘ G̃ = φ + 1` (linear on
`[U₀, U₁]`, extended along the orbit; the orbit is unbounded both ways because a bounded monotone
orbit converges to a fixed point, the argument of `PosposThreshold`'s `exists_iterate_mem_Icc_add_one_of_lift`).
Put `ψ = φ(ũ) − φ(ṽ)` on `B` and `ψ = φ(B̃ũ) − φ(B̃ṽ)` on `V`. On `V₋` this is `ψ_B ∘ B_ζ` by
definition; on `V₊`, `φ(B̃ t) = φ(G̃ P̃ t) = φ(P̃ t) + 1`, so the two `+1` cancel and it is `ψ_B ∘ P`.
So `ψ` is one function on `D′`. Along a future causal step of `dS²` the label arc shrinks: `ũ` does
not decrease and `ṽ` does not increase (§ 3), with equality of both only at the same point. So `ψ` is
strictly increasing along future causal curves of `D′`, and a closed causal curve in `D′` is
impossible (the argument of `not_hasCCC_of_timeFunctionOn`, HSCausal.lean l.326, with a function on
the surface instead of one on `HS²`). The hypothesis « `G̃` has no fixed point » is the destruction
regime: `G̃` is conjugate (by `P̃` and the lift of `frameC`) to the lift of `Pospos.R ζ 1 (−λ)` that
sends one end of the lift of `E` to the other (the frameC line above), and that lift has no fixed
point exactly when `R` has none outside `E` (the end map and strict monotonicity, as in
`exists_pow_smul_mem_arc`), i.e. for `−λ > tanh(ζ/4)` (`R_smul_ne_of_notMem_E`). Below the threshold
the fixed point of `R` outside `E` gives a closed `1`-leaf (survival), which is a closed causal curve:
the dichotomy is sharp at the level of causality too.

So (d)'s causality is three pieces. Two are independent of each other and of § 1:
- *(i) the label arc shrinks along causal steps* (§ 3): T-bbs-ds-label-causal (ready);
- *(ii) the conjugacy*: for an increasing homeomorphism `h` of `ℝ` with `h > id`, a continuous
  strictly increasing `φ` with `φ ∘ h = φ + 1`; and, for the lift `h` of `Pospos.R ζ z₀ λ` with
  `h(ptLift(e^ζ z₀)) = ptLift z₀`, `h > id` when `λz₀ > tanh(ζ/4)`: T-bbs-pospos-conjugacy (ready);
- *(iii) the assembly* (`ψ` on `D′`, its monotonicity in every chart, no CCC in `D′`):
  T-bbs-pospos-causal (planned, after (i) and (ii)).

**§ 3. The label arc [r].** For `σ ∈ dS²` let `A(σ) = {n ∈ ∂ℍ²₊ | 0 ≤ minkB (dsHat σ) n}`. If
`DSLe σ τ` then `dsHat τ − dsHat σ` is future causal and `n` is future null, so
`minkB (dsHat τ − dsHat σ) n ≤ 0` (the inequality `dsTime_mono` uses), hence `A(τ) ⊆ A(σ)`. The
boundary of `A(σ)` in `∂ℍ²₊` is `σ^⊥ ∩ ∂ℍ²₊ = {ι₁ σ, ι₋₁ σ}`, so `A(σ)` is a closed arc between the
two labels. The check at `isoBaseDS = [(0, 1, 0)]`: `dsHat = (0, 1, 0)`, `A = {cos 2πt ≥ 0} =
bdPt '' [−1/4, 1/4]`, from `ι₁ = (1, 0, −1) = bdPt(−1/4)` to `ι₋₁ = (1, 0, 1) = bdPt(1/4)`: the arc
runs positively from `ι₁` to `ι₋₁`. At `dsPt35 = [(3/5, 1, 0)]`: `dsHat = (3/4, 5/4, 0)`,
`dsHat − (0, 1, 0) = (3/4, 1/4, 0)` is future time-like, so `DSLe isoBaseDS dsPt35`, and
`A = {cos 2πt ≥ 3/5}`, from `ι₁ = (1, 3/5, −4/5)` to `ι₋₁ = (1, 3/5, 4/5)`, strictly inside: both
labels moved, `ι₁` forward and `ι₋₁` backward, as N57 § 6 predicted. In lifts: with `ι₁ σ = bdPt a`,
`ι₋₁ σ = bdPt b`, `a < b < a + 1`, and `DSLe σ τ`, there are `a ≤ a′ < b′ ≤ b` with `ι₁ τ = bdPt a′`,
`ι₋₁ τ = bdPt b′`; `a = a′ ∧ b = b′` forces `σ = τ` (`dsLabelHomeo` is injective).

**§ 4. One region or both [r].** The remark surgers one de Sitter component `T` (« one of these de
Sitter components $T$ »). The other component is untouched and keeps its two closed `𝓕₂`-leaves
(N53 § 5, `HSTorusModel` (4)), which are closed causal curves. So the surface of l.2168–2171 is not
causal as a whole, and is not a counterexample to `bbsprop:hyphyp`, whose hypothesis is
« a positive, causal singular HS-surface » (l.2058), until the same surgery is made in the second
component too. The printed claim itself (« the de Sitter region, which is therefore causal ») is
about the region, and T-bbs-pospos-causal states it for the region. The whole-surface form is a
reading: under DEC-213 (generality, programme ambitions) the statement of record of the necessity
claim is « with the surgery made in each de Sitter component », which costs no new mathematics (the
second cut is the image of the first under the swap of the two components, if the torus has one, or
the same construction at a point of `∂ℍ²₊` over `J`). It is not asked now: no ready target depends on
it. It will be a delegated DEC row when T-bbs-pospos-surgery's remaining piece (the counterexample
assembled) is split; the text proposed is in this entry's § 6.

**§ 5. Nothing else of closer size [r].** As N57 § 8: the W4 rows wait on the collars of the photon
circles and on Poincaré–Hopf / Poincaré–Bendixson; the wedge chart reuses T-bbs-pospos-complete's
pattern one dimension up and is not split; § 6–§ 7 wait on T-bbs-s6-ghtime and
T-3p1-theta-graduate (the author's). « Every `𝓕₂`-leaf joins the two boundary components » is not
split either: once (iii) holds, `ψ` is strictly monotone along each `1`-leaf of `D′`, so no leaf is
closed, but « joins the boundary components » needs the ends of a leaf to accumulate on the photon
circles, a properness statement that waits on the collars above.

**§ 6. Rulings.** None for the three ready targets (each states the library's regime in `λ` and
claims no printed word). The sign of l.2168 stays the author's. Proposed text of the later delegated
row (§ 4), not to be recorded until the counterexample is split: « BBS bbsrem:pospos (l.2160–2171),
the necessity of positivity in bbsprop:hyphyp: the surface of record is the regular HS-torus with the
parabolic surgery of DEC-296 made in each of its two de Sitter components (the printed surgery in one
component leaves the other's closed leaves, so the surface is not causal); the region-level claim of
l.2170–2171 is stated for the surgered component. »

### What would settle this entry

- **§ 1:** `HSPosposIso.lean` compiled: an HS-isomorphism from `PosposGlue.Space` onto
  `CutChart.Space ∖ {x̄, ȳ}` restricting to the identity of `M₁`, and `leafReturn` on the completed
  surface. *Refuted* if `twist`'s chart cannot be taken independent of the meridian point.
- **§ 2–§ 3:** `HSLabelCausal.lean` (nested label arcs, both instances) and `PosposConjugacy.lean`
  (`φ`, and `h > id` above `tanh(ζ/4)`) compiled; then `HSPosposCausal.lean`: no closed causal curve
  in `D′` for `λ < −tanh(ζ/4)`. *Refuted* by a closed causal curve in `D′` in that regime.
- **§ 4:** the second component of the surgered torus carrying a closed `1`-leaf (it is untouched, so
  `HSTorusModel` (4) restricted to it).

## N59 (2026-12-05) — after `HSLabelCausal`, `PosposConjugacy`, `HSPosposIso` and `HSPosposCausal`: what is left of `bbsrem:pospos`, sized; two closer steps that wait on no ruling and on each other not at all, the closed leaves of the other regime (a fixed point of the return map gives a CCC through the cut leaf: the « positive way » half of l.2167–2169, in `λ`) and the involution of the HS-torus swapping its two de Sitter regions (the printed « two de Sitter regions isometric », and the transport of the surgery to the second region); the surgery in both components waits on one delegated reading; « every leaf joins the two boundary components » has a future half on the cut leaf and no past half yet; the wedge chart's two-dimensional half is already generic

*The planner's entry (plan of 2026-12-05, BBS, fifty-second), for the new targets
T-bbs-pospos-survival and T-bbs-pospos-torus-swap (ready) and T-bbs-pospos-both (needs-ruling,
delegated), and the refinement of T-bbs-pospos-surgery and T-bbs-ads-wedge-chart. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** quotes or names
a strict declaration of lean-gx at the hub's `HEAD` 19a4b8ed, with file and line; **[a]** quotes
`lean-gx/campaign/T-bbs-pospos-causal/{REPORT,AUDIT-1}.json`. **[r]** is the planner's reasoning;
nothing here is compiled. OQ-175, OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime,
T-3p1-theta-graduate, l.2028's « not differentially » and the sign of the « negative way » (l.2168)
are untouched: every statement below is made in the parameter `λ` of `PosposGlue.parab λ`, without
naming either sign « positive » or « negative ». No earlier entry is edited.*

### Sources

- [p] l.2162–2164: « consider a regular HS-surface made of one annular past hyperbolic region
  connected to one annular future hyperbolic region by two de Sitter regions isometric to the region
  $T' = W/\langle\gamma_{0}\rangle$ appearing in the proof of Proposition~\ref{pro.hyphyp}. »
- [p] l.2167–2169: « The main argument in the proof above is that if this surgery is performed in
  the positive way, so that $x$ and $y$ become positive tachyons, then the resulting spacetime still
  admits two CCC, leaves of the foliation $\cF_{2}$. »
- [p] l.2058 (`bbsprop:hyphyp`): « Let $\Sigma$ be a positive, causal singular HS-surface. »
- [a] REPORT notes: « Not built: the contrast (a closed 1-leaf in D' for l >= -tanh(zeta/4)) and the
  whole-surface form with the surgery in both components (N58 sec. 4, a later delegated reading). »
- [a] AUDIT-1 finding 1 (minor): « region is not shown connected, so it is not shown to be an element
  of (Surf).dsRegions. »
- [l] `lean-gx/GX/BBS/HSPosposLeafReturn.lean` l.658 `leafReturn` (conclusion `IsoFutLeafRel 1
  (ι₂ (ℓV v)) (ι₂ (ℓV (B_ζ⁻¹ P v)))`); its proof ends (l.909–912) `rw [E2] at A1` … `exact
  SingularHSStructure.isoFutLeafRel_trans A1 (SingularHSStructure.isoFutLeafRel_trans A2 A3)`, where
  `E2` (l.787) rewrites the end of `A1` to `bandMap … (bandPt …)`, and `bandMap` (l.463) is
  `Causal.Gluing.ι₁ (j₁ hζ hu₀) (j₂ hζ hu₀ hP) ⟨orbitMk … , …⟩`.
- [l] `lean-gx/GX/BBS/HSIsotropicOrient.lean` l.748: `theorem hasCCC_of_isoFutLeafRel (h₁ :
  A.IsoFutLeafRel ε x y) (h₂ : A.IsoFutLeafRel ε y x) (hne : x ≠ y) : A.HasCCC`.
- [l] `lean-gx/GX/BBS/PosposThreshold.lean` l.476 `survival_orbit` (`l * z₀ ≤ Real.tanh (ζ / 4)` →
  a fixed point `w ∉ E ζ z₀` of `R ζ z₀ l`); `lean-gx/GX/BBS/PosposReturnMap.lean` l.650 `survival`
  (`l * z₀ < Real.tanh (ζ / 4)` → two distinct fixed points, both outside `E`).
- [l] `lean-gx/GX/BBS/HSPosposLeafReturn.lean` l.1211 `leafReturn_frame`: the return label is
  `(Pospos.R ζ 1 (-l))⁻¹ • frameC • rp1ToBdPlus.symm v`.
- [l] `lean-gx/GX/BBS/HSModel.lean` l.787: `def rot (R : SpecialOrth (EuclideanSpace ℝ (Fin d))) :
  Causal.Flat.lorentz d`; `lean-gx/GX/BBS/HSTorusModel.lean` l.213 `hsTorusX σ = (nullDir 1 σ).2 0`,
  l.937/l.941 `hsTorusWI`/`hsTorusWJ` (`0 < hsTorusX`, `hsTorusX < 0`), l.447 `hsTorusF = log P −
  log M`.
- [l] `lean-gx/GX/BBS/HSPosposLink.lean` l.317 `cone_cutChart`; the module docstring (l.42–43) says « The
  chart part holds for any circle and any `s₀` with `f (D s₀) = D s₀ + 2` ».

### Outcome

**§ 1. The other regime: closed leaves through the cut leaf [r].** For `λ ≥ −tanh(ζ/4)`,
`survival_orbit` at `R ζ 1 (−λ)` (the frame of `leafReturn_frame`) gives a fixed point `w ∉ E ζ 1`.
Write `w = frameC • rp1ToBdPlus.symm v`. The return label of `v` is `R⁻¹ w = w`, so
`B_ζ⁻¹ P v = v` (`frameC` and `rp1ToBdPlus` are bijections). The exit condition of
`leafReturn_frame` holds: in the frame `P` reads `C B̃ C⁻¹ · R⁻¹` (`frameC_conj_return`, l.977), so
`frameC • (P v)` is `C B̃ C⁻¹ • w`, and `C B̃ C⁻¹` sends `E ζ 1 = pt '' [1, e^ζ]` onto
`pt '' [e^{−ζ}, 1]` (`B_ζ` is `z ↦ e^{−ζ} z` in this coordinate, HSPosposGlue's `kLog_mk_im`); `w ∉ E`
gives the exit condition. So `leafReturn` gives `IsoFutLeafRel 1 p p` for `p = ι₂ (ℓV v)`. That
relation alone is empty (it holds by reflexivity too); what makes it a CCC is the point `q` at the
end of the first arc `A1`, which the proof rewrites into `range ι₁` (`E2`, `bandMap`). `p` lies on
the cut leaf, which is disjoint from `W` (`leaf_disjoint_W`, HSPosposGlue l.426), so `p ∉ range ι₁`
(`Causal.Gluing.ι₁_eq_ι₂_iff`, lean-causal/Causal/Pushout.lean l.152) and `q ≠ p`. Then
`hasCCC_of_isoFutLeafRel (p → q) (q → p) (p ≠ q)`. The closer needs `leafReturn` with its midpoint
exposed: the proof is there (l.658–912), its statement hides `q`. With `survival` (strict inequality)
there are two such `v`, so two CCCs through two distinct points of the cut leaf. This is the
« positive way » sentence of l.2167–2169 for the regime `λ > −tanh(ζ/4)`, stated in `λ` (which sign
is « positive » is the author's), and with `ccc_avoids_region` it gives a sharp dichotomy: some CCC
meets `D′` iff `λ ≥ −tanh(ζ/4)`. At the threshold itself `R` is parabolic, with one fixed point and
one CCC. Instance `ζ = 1`, `λ = 1` (`posposThreshold_survival_instance`'s first conjunct is
`R 1 1 (−1)`). T-bbs-pospos-survival (ready). No ruling: it is stated in `λ`, and the printed
« leaves of the foliation $\cF_{2}$ » is HSTorusModel SCOPE (a)'s reading (`isoLeaf 1`), already of
record.

**§ 2. The torus involution [r].** The rotation `R_π = HS.rot (−1)` (`(t, x₁, x₂) ↦ (t, −x₁, −x₂)`,
`−1 ∈ SO(2)`) lies in `SO₀(1,2)` and conjugates `B_ζ = HS.boost 1 ζ` to `B_{−ζ} = B_ζ⁻¹`, because the
boost mixes `t` with `x₂` and `R_π` negates `x₂`. So it normalises `⟨B_ζ⟩`, preserves `Ω` (it swaps
`P` and `M`: `|x₀ ± x₂|` on `ℍ²±`, `1 ± Y` on `dS² ∪ ∂ℍ²±`) and descends to an involution `τ` of
`Ω/⟨B_ζ⟩` with `τ (n • σ) = n⁻¹ • τ σ` upstairs. In every quotient chart it reads as `R_π`, so it is
an HS-automorphism of `hsTorusQuotient` (source `univ`). It satisfies `hsTorusX ∘ R_π = −hsTorusX`
and `hsTorusF ∘ R_π = −hsTorusF` (`ι₁` is equivariant, HSLabelPair's `dsLabel_smul` l.352, and
`R_π (1, X, Y) = (1, −X, −Y)`). So `τ` swaps `D_I` and `D_J`, fixes each hyperbolic region (`R_π`
fixes the poles), and sends PosposGlue's closed leaf `K ζ u₀` to the closed leaf over `R_π u₀`,
whose `X` is negative. What it settles: half of HSTorusModel's ⚠ « isometric to the region `T′` »,
since `D_J` is now isometric to `D_I = W_I/⟨B_ζ⟩`. What it enables: the second surgery of § 3 is the
`τ`-transport of the first, so nothing about `X < 0` has to be proved again. T-bbs-pospos-torus-swap
(ready). No ruling.

**§ 3. Both components [r].** N58 § 4 stands: a CCC lies in the de Sitter part (the proof of
`ccc_avoids_of_localTime`, HSPosposCausal l.122, covers each point of the curve by `D ∪ D′`), so the
singly surgered surface is not causal, because its untouched region `regionMinus` still contains the
`τ`-image of a closed loop. The surface of record for the necessity claim is the torus with the
surgery `(u₀, P_λ)` in `D_I` and `(R_π u₀, R_π P_λ R_π⁻¹)` in `D_J`. A route that keeps the symmetry
is a family gluing over `Fin 3` (KStructureFamilyGlue l.277 `familyGlue`, l.411
`familyGlue_t2Space_iff`, l.309 `isIso_familyGlue_ι`): the torus minus `K ∪ τK`, the strip `V`, and
the strip `R_π V`, with overlaps `W`, `R_π W` and `∅`. Each pair is PosposGlue's pair or its
`τ`-transport, restricted to an open set, and `τ` with the swap `1 ↔ 2` of the pieces is an
automorphism of the result. Causality of the whole surface for `λ < −tanh(ζ/4)` then follows. A CCC
meets one of the two surgered regions, since the de Sitter part is their union. It stays in that
region, which is clopen in the de Sitter part. An open sub-surface around the region is
HS-isomorphic to an open sub-surface of `PosposCausal.Surf`, directly for the first region and
through `τ` for the second. `isClosedCausalCurve_val` and `isClosedCausalCurve_symm_comp`
(HSPosposCausal l.1091, l.1146) carry the curve over, and `ccc_avoids_region` refutes it. This needs
the delegated reading of N58 § 6, sharpened with `τ` (§ 6 below): T-bbs-pospos-both (needs-ruling,
delegated). Still after it, and not split: the completion at the four apices (HSPosposComplete's
cut chart twice, by `τ`), the regions (each surgered region an annulus adjacent to an annular
hyperbolic region, AUDIT-1 finding 1's connectedness included), and the counterexample statement
itself. That statement is sign-free (∃ a causal singular HS-surface, a de Sitter component that is
an annulus with no BTZ-like point, adjacent to a hyperbolic region that is not a disk). It does not
need the sign of l.2168: by `bbsprop:hyphyp` any such surface is non-positive.

**§ 4. « Every leaf joins the two boundary components » [r].** The future half on the cut leaf is
within reach: for `λ < −tanh(ζ/4)`, `destruction_iff` (PosposThreshold) gives for every `w ∉ E` an
`n` with `R^n w ∈ E`. Iterating `leafReturn` `n` times brings the future `1`-leaf from `ℓV v` to a
point whose twisted label `P v_n` lies in the exit arc. There the leaf runs in the band to the photon
`π(P v_n)` of the future circle, which is a regular photon unless `P v_n` is an end of the exit arc
(then the leaf ends at an apex). The past half has no such lemma. Going to the past, the leaf leaves
`W_I` through the removed leaves over `n±` (`ι₁ → n₋`), and where it accumulates in the quotient is
the collar question of N58 § 5. A time-reversing symmetry would transport the future half, but `−id`
is not in `SO₀(1,2)` and swaps the labels `ι₁ ↔ ι₋₁`, so it does not preserve the `1`-foliation. Not
split: a future-only target would not settle the sentence, and the statement of record (ends
accumulating on the two circles) waits on the collars.

**§ 5. The wedge chart and the W4 rows [r].** `cone_cutChart` is stated for any circle with
`f (D s₀) = D s₀ + 2`. So the two-dimensional half of the wedge chart, `𝔢(L)` minus a meridian onto
`HS²` minus a half great circle for the space-like link of a tachyon line, needs no new lemma once
the space-like link's lifted holonomy is written as `δ² g` with `g` fixing the cut direction. The
missing piece is three-dimensional: `kConeChart` (SingularAdS.lean l.624) over that cut chart, as a
chart of `kSuspStructure (−1)` (l.702) with source `e(𝔢(L))` minus the cone over the meridian, then
matched with AdSTachyonGlue's strip. `kConeChart` takes a `LiftedChart` of a lifted singular
HS-structure, and `𝔢(L)` has to be presented as one first. Not split: no line of the library yet
says that `Δ.suspStructure` is a `LiftedSingularHSStructure`. That is the first thing to check when
T-bbs-ads-wedge-chart is next split. The W4 rows are unchanged since N57 § 8: collars of the photon
circles, Poincaré–Hopf and Poincaré–Bendixson.

**§ 6. Rulings.** None for the two ready targets. One delegated row for T-bbs-pospos-both, proposed
text (N58 § 6 with the involution named): « BBS bbsrem:pospos (l.2160–2171), the necessity of
positivity in bbsprop:hyphyp, under DEC-213: the surface of record is the regular HS-torus
hsTorusQuotient with DEC-296's parabolic surgery made in each of its two de Sitter components, the
second being the image of the first under the involution τ of the torus induced by the rotation by π
of the space plane (so with the parabolic τ P_λ τ⁻¹). The printed surgery in one component leaves
the other component's closed leaves, so that surface is not causal. The region-level claim of
l.2170–2171 is stated for each surgered component. This row does not decide which sign of λ is the
printed « negative way » (l.2168). » The sign of l.2168 stays the author's.

### What would settle this entry

- **§ 1:** `HSPosposSurvival.lean` compiled. For `λ ≥ −tanh(ζ/4)`, a CCC of `PosposCausal.Surf`
  through a point of the cut leaf; two distinct base points for `λ > −tanh(ζ/4)`; the instance
  `ζ = 1`, `λ = 1`. *Refuted* if, at a fixed point `v`, every chain of `leafReturn` stays at `p`,
  which the proof's `E2` already excludes.
- **§ 2:** `HSTorusSwap.lean` compiled. `τ` is an HS-automorphism and an involution, `τ (D_I) = D_J`,
  and `τ K(u₀)` is the closed leaf over `R_π u₀` with `X < 0`. *Refuted* if `R_π B_ζ R_π⁻¹ ≠ B_ζ^{±1}`
  in the library's coordinates (i.e. `HS.boost 1` is not along `x₂`).
- **§ 3:** a DEC row recording § 6's text; then the doubly surgered surface with no CCC for
  `λ < −tanh(ζ/4)`.

## N60 (2026-12-05) — after `HSTorusSwap`, `HSPosposSurvival` and DEC-297: the surface of record is the τ-double of DEC-296's surgered surface, a pair gluing of two copies of one open set and not a family gluing over `Fin 3`; three closer steps that wait on no ruling and on each other not at all (the τ-double, the regions of the surgered surface, the future ends of the leaves through the cut leaf); the past half of « every leaf joins the two boundary components » has a route after all; `H̄` is defined at l.1941; the wedge chart's lifted structure already exists

*The planner's entry (plan of 2026-12-05, BBS, fifty-third), for the refinement of T-bbs-pospos-both
(ready), the new targets T-bbs-pospos-regions and T-bbs-pospos-leaf-future (ready),
T-bbs-pospos-leaf-past, T-bbs-pospos-both-causal, T-bbs-pospos-both-complete,
T-bbs-pospos-both-regions (planned, closer) and T-bbs-pospos-counterexample (planned, planner), and
the refinement of T-bbs-pospos-surgery and T-bbs-ads-wedge-chart. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** quotes or names
a strict declaration of lean-gx (or lean-causal) at the hub's `HEAD` 5d71e1d5, with file and line;
**[a]** quotes `lean-gx/campaign/T-bbs-pospos-causal/AUDIT-1.json`; **[d]** quotes
`registers/DECISIONS.md`. **[r]** is the planner's reasoning; nothing here is compiled. OQ-175,
OQ-176, T-ett-geroch-engine-strict, T-bbs-s6-ghtime, T-3p1-theta-graduate, l.2028's « not
differentially », the « positive tachyons » of l.2168 and the sign of the « negative way » (l.2168)
are untouched: every statement below is made in the parameter `λ` of `PosposGlue.parab λ`, without
naming either sign. No earlier entry is edited.*

### Sources

- [p] l.2058–2062 (`bbsprop:hyphyp`): « Let $\Sigma$ be a positive, causal singular HS-surface. Let
  $T$ be a de Sitter component of $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of
  photons $C$. If the completion $\bar{H}$ of $H$ is not homeomorphic to the disk, then either $T$
  is a disk containing exactly one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the
  disjoint union of $C$ and one extreme BTZ-like singularity. »
- [p] l.1941–1942 (`bbsprop:hypdegree0`): « Let $\bar{H}$ be the open domain in $\Sigma$ comprising
  $H$ and all cuspidal singularities contained in the closure of $H$. »
- [p] l.2162: « In Proposition~\ref{pro.hyphyp} the positivity hypothesis is necessary. »
- [p] l.2170–2171: « every leaf of the new foliation $\cF_{2}$ in the new singular surface joins the
  two boundary components of the de Sitter region, which is therefore causal. »
- [d] DEC-297: « the surface of record is the regular HS-torus hsTorusQuotient with DEC-296's
  parabolic surgery made in each of its two de Sitter components, the second being the image of the
  first under the involution τ of the torus induced by the rotation by π of the space plane
  (GX.TorusSwap.swap_spec), so with the parabolic τ P_λ τ⁻¹. »
- [a] finding 1: « region is not shown connected, so it is not shown to be an element of
  (Surf).dsRegions. »
- [l] `lean-gx/GX/BBS/HSPosposCausal.lean` l.79–82 (SCOPE (0)): « its connectedness (so that it is a
  single element of `dsRegions`) is not proved: it is a union of components. »
- [l] `lean-gx/GX/BBS/HSPosposGlue.lean` l.466: `def V (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ : HS 2))
  (hP : P • (u₀ : HS 2) = u₀) : Opens (HS 2)`; l.533 `def M₁ (hζ : 0 < ζ) (hu₀ : 0 < hsTorusX (u₀ :
  HS 2)) : Opens (Tor ζ)`. Every construction of the file takes `hu₀ : 0 < hsTorusX u₀`.
- [l] `lean-gx/GX/BBS/HSTorusSwap.lean` l.516 `swap_spec`, whose clause for `u₀` reads
  `swap '' PosposGlue.K ζ u₀ = PosposGlue.K ζ (rotPi • u₀) ∧ hsTorusX ((rotPi • u₀ : HS.piece 2
  .bdPlus) : HS 2) < 0`; l.268 `isIso_swapIso`; l.235 `swap_swap`.
- [l] `lean-gx/GX/BBS/KStructureFamilyGlue.lean` l.210: `def IsFamilyIso (D :
  Causal.CBG.FamilyGlueData I M)`, over lean-causal's `FamilyGlueData`, whose pieces are glued along
  opens `U i j ⊆ M i` (`lean-causal/Causal/CBG/FamilyGluing.lean` l.168–181).
- [l] `lean-gx/GX/BBS/KStructureGlue.lean` l.284 `def glue`, l.365 `isIsoEmbedding_glue_ι₁`, l.454
  `t2Space_glue_iff`; `lean-causal/Causal/Pushout.lean` l.187 `def desc {Z : Type*} (g₁ : X → Z)
  (g₂ : Y → Z) (h : ∀ w, g₁ (j₁ w) = g₂ (j₂ w))`.
- [l] `lean-gx/GX/BBS/HSPosposLeafReturn.lean` l.92–93 (SCOPE (c)): « That the return is defined
  *only* off the exit arc (for `P v` in the open arc the leaf ends on the photon `P v` before
  returning) »; l.1211 `leafReturn_frame`.
- [l] `lean-gx/GX/BBS/PosposThreshold.lean` l.485–486 (`destruction_iff`): « every point outside `E`
  enters `E` both ways iff `λz₀ > tanh(ζ/4)`. »
- [l] `lean-gx/GX/BBS/SingularAdS.lean` l.447–449: « **`𝔢(L)` as a lifted singular HS-structure**:
  singular set the apices `p̄, −p̄`, lifted cone charts `liftedAtlas`. » `def liftedSusp :
  LiftedSingularHSStructure (BiSusp L)`; l.456 `theorem toSingular_liftedSusp :
  Δ.liftedSusp.toSingular = Δ.suspStructure`.
- [l] `lean-gx/GX/BBS/HSTorusAnnuli.lean` l.752 `def hsTorusDSHomeo (b : Bool) : hsTorusDS ζ b ≃ₜ ℝ
  × ℝ`, l.645 `hsTorusF_hsDSPt (b : Bool) (p : ℝ × ℝ) : hsTorusF (hsDSPt b p) = p.1`.

### Outcome

**§ 1. DEC-297's surface is a τ-double [r].** The route of N59 § 3 (and of T-bbs-pospos-both's
title) was a family gluing over `Fin 3`: the torus minus `K ∪ τK`, the strip `V` and the strip
`R_π V`. Checked against the files, it has two costs that the target did not name. First, the second
strip cannot come from `PosposGlue`: every definition there takes `0 < hsTorusX u₀` (Sources), and
`swap_spec` says `hsTorusX (R_π u₀) < 0`. So `R_π V` would be a τ-transported strip with its own
embedding of structures. Second, `ccc_avoids_region` lives on `PosposGlue.Space` (`PosposCausal.Sp`),
and a sub-gluing of the family is not that space, so the causality would also need an isomorphism.

A smaller presentation needs neither. Let `τK = swap '' K = K ζ (R_π u₀)`. It lies in `M₁` (`K` lies
over `X > 0`, `τK` over `X < 0`) and is compact (the image of `isCompact_K` by `swap`). So
`O := Sp ∖ i₁ '' τK` is open in the Hausdorff `Sp`. Let `M₀ = (K ∪ τK)ᶜ`, with `swap '' M₀ = M₀`.
Then define

  `S₂ := Causal.Gluing k₁ k₂`, with `k₁ = i₁ ∘ incl` and `k₂ = i₁ ∘ incl ∘ swap`, both `M₀ → O`.

These are two copies of the same open set `O`, glued along the torus part by `τ`. Both maps are
embeddings of structures: `i₁` is one (`isIsoEmbedding_glue_ι₁`), and so is `swap` (`isIso_swapIso`).
In copy 1 the strip of `O` sits in `D_I`, glued by `P_λ`. In copy 2 a torus point `m` stands for
`swap m` of copy 1 (`ι₁ (k₁ w) = ι₂ (i₁ (swap w))`). So copy 2's strip sits in `D_J`, glued by
`τ P_λ τ⁻¹`. Off the two cut leaves, `S₂` is the torus minus `K ∪ τK`, which is DEC-297's surface;
clause (5) of the target proves this, so the presentation is a definitional choice and not a reading.

Hausdorff: `t2Space_glue_iff`. In `O`, `range k₁ = range k₂ = i₁ '' M₀`, and its complement is the
cut leaf `i₂ '' ℓ`, because `i₂ '' W = i₁ '' (j₁ '' W)` and `j₁ '' W` lies over `X > 0` (`VPlus`
asks `P σ` in the strip). Suppose two boundary points could not be separated. Then some `w ∈ M₀`
would have `i₁ w` and `i₁ (swap w)` both in the open `i₂ '' V`, so `w` and `swap w` would both lie
over `X > 0`, which `X ∘ R_π = −X` forbids.

The symmetry is `T = Causal.Gluing.desc ι₂ ι₁`. It is compatible because
`ι₂ (k₁ w) = ι₂ (k₂ (swap w)) = ι₁ (k₁ (swap w)) = ι₁ (k₂ w)` (`swap_swap`). It is the swap of the two
copies, so it is an HS-automorphism and an involution, and it is `τ` on the torus part.

The causality then needs no new mathematics. Set `D′_I = ι₁ '' region` and `D′_J = ι₂ '' region =
T '' D′_I`. A CCC of `S₂` has its chart values in `dS²`, so it lies in `D′_I ∪ D′_J`. These sets are
open and disjoint (a point of `regionMinus ∩ O` is identified with a point of `ι₂ '' region`), so the
curve stays in one of them, and after `T` it lies in `D′_I ⊆ range ι₁`. It is then a CCC of `Surf`
restricted to `O` (`isClosedCausalCurve_restrictTo`, `isClosedCausalCurve_symm_comp`), so a CCC of
`Surf` (`isClosedCausalCurve_val`) that meets `region`, against `ccc_avoids_region`. The converse uses
`exists_ccc_cutLeaf`, carried by `ι₁`. So `S₂` is causal iff `λ < −tanh(ζ/4)`: sharp, on the whole
surface.

The completion at the four apices is the same double, taken on `D.Space ∖ Φ (i₁ '' τK)`
(`pospos_complete_iso`). It is compact because each copy minus a neighbourhood of `τK` over `X < 0`
is compact and the two cover, and its singular set is the two apices of each copy.

Sizing: T-bbs-pospos-both (ready) is the double, its symmetry and the two regions with their cover
of the de Sitter part. The causality (T-bbs-pospos-both-causal), the completion
(T-bbs-pospos-both-complete) and the regions (T-bbs-pospos-both-regions) are planned after it. They
can run side by side, since none uses another.

**§ 2. The regions of the surgered surface [r].** [a] finding 1 is answered without the double.
`region` is already clopen in the de Sitter part (`isOpen_region`, `isOpen_regionMinus`,
`disjoint_region`, `cover_region`); what is missing is that it is connected.

`j₁` sends `V₋` into the band (shift by `B_ζ`) and `V₊` into the band (`VPlus` asks it). So
`region = i₁ '' (band part) ∪ i₂ '' ℓ`. The band part is the image of
`]F₀, F₀ + 2ζ[ × ℝ` in the coordinates `(F, τ)` of `hsTorusDSHomeo true` (Sources), hence connected.
Each point of the cut leaf is a limit of points of `i₂ '' V₋`. Then:
- `regionMinus` is `i₁` of the annulus `D_J` (`hsTorusDJAnnulus`);
- `dsRegions = {region, regionMinus}`;
- the hyperbolic regions are the torus's, through `i₁`.

T-bbs-pospos-regions (ready). That `region` is itself an annulus is not asked. In those coordinates
it is `[F₀, F₀ + 2ζ] × ℝ` with its two edges glued by the action of `P_λ` on the cut leaf. That is a
mapping torus of an increasing homeomorphism of `ℝ`, so an annulus. Writing the homeomorphism needs
`P_λ`'s action on `τ` along `ℓ`, and an isotopy to the identity that agrees with `j₁` on `V₊`. No
route is written for that, and no target needs it before the counterexample (§ 4).

**§ 3. Both halves of « every leaf joins the two boundary components » [r].** *Future half.* In the
frame of `leafReturn_frame`:
- the exit condition for `v` (`P_λ v ∈ exitArc`) is `w ∈ E ζ 1` for `w = frameC • rp1ToBdPlus.symm v`,
  because `S_ζ` sends `E ζ 1 = pt '' [1, e^ζ]` onto `pt '' [e^{−ζ}, 1]` (`frameC_mul_boostSL1`,
  `S_smul_pt`);
- the return is `w ↦ R⁻¹ w`, with `R = Pospos.R ζ 1 (−λ)`.

So `destruction_iff` (its `R⁻¹` clause, Sources) gives, for `λ < −tanh(ζ/4)`, a first `n` with
`P_λ v_n ∈ exitArc`. Iterated `leafReturn` (with `isoFutLeafRel_trans`) carries the leaf from
`ι₂ (ℓV v)` to `ι₂ (ℓV v_n)`. From there it goes into `V₊`, is twisted by `P_λ`, and runs in the band
on the leaf over `P_λ v_n` to the photon `P_λ v_n` (SCOPE (c) of `HSPosposLeafReturn`, Sources). That
photon is a regular point of `Sp` read in `∂ℍ²₊`, unless `P_λ v_n` is an end of the exit arc. The one
new lemma is the limit `pairPt (bdPt t) w → w` as `t` increases to the angle of `w`: the inverse of
the label pair extends continuously to the diagonal on that side. No collar is needed, because the
end is an explicit point. T-bbs-pospos-leaf-future (ready).

*Past half: a correction to N59 § 4.* N59 § 4 said the past leaf « leaves `W_I` through the removed
leaves over `n±` », so that where it accumulates is a collar question. In the surgered surface this
is not so. Along a past `1`-leaf, `F` decreases without bound (`hsTorusF_isoCurve_lt`). In the
quotient it therefore crosses the cut leaf at every turn. Each crossing is `leafReturn` read
backwards: `w = B_ζ⁻¹ P_λ v`, i.e. `v = P_λ⁻¹ B_ζ w`, and this is defined while
`B_ζ w ∉ exitArc`, i.e. while `R w′ ∉ E` in the frame. `destruction_iff`'s `R` clause ends the
backward orbit. At the last label `w` (with `B_ζ w` in the exit arc), the leaf through `ι₂ (ℓV w)`
does not come from the cut leaf. Going back through `V₋` into the band, it comes from the other end of
its half great circle, the past photon `−B_ζ w` of `∂ℍ²₋`. The past half uses the same limit lemma,
from the other side. T-bbs-pospos-leaf-past (planned, after the future half).

On the doubly surgered surface both halves transport through `ι₁` and `T`, as the causality does.
The sentence as printed, about « the two boundary components » of the region, then needs the region's
boundary circles. In `S̄₂` these are explicit images of the torus's photon circles. That assembly
stays under the umbrella T-bbs-pospos-surgery.

**§ 4. The counterexample's statement [r].** [p] l.2162 claims that positivity is necessary. With
§ 1, a sign-free witness is `S̄₂` for `λ < −tanh(ζ/4)`, with `T = D′_I` and `H` either hyperbolic
region:
- `S̄₂` is causal;
- its four singular points have link type `.lightlike _ _ 2`, and `LinkType.IsBTZLike` holds only for
  `.btzPast`, `.btzFuture` and `.extremeBTZ _` (`HSLinkRemarks.lean` l.1042);
- so neither alternative of the conclusion of [p] l.2058–2062 holds.

The type of the apices is `PosposLink.pospos_link`'s and is not the question of « positive
tachyons », which concerns the printed name. Two phrases of the hypothesis have no statement of
record. « adjacent to a hyperbolic region $H$ along a circle of photons $C$ » has none in the
library. « the completion $\bar{H}$ » is not defined at l.2058–2062, but [p] l.1941–1942 defines
`H̄` as the open domain comprising `H` and the cuspidal singularities in its closure. `S̄₂` has no
cuspidal point, so on that reading `H̄ = H ≅ AddCircle × ℝ`, and « not homeomorphic to the disk »
needs an invariant separating the open annulus from the plane. Whether the pinned mathlib has one
(simple connectivity of the plane against a non-trivial loop of the annulus) is not checked here.
T-bbs-pospos-counterexample (planned, owner planner).

**§ 5. The wedge chart, the collars and the W4 rows [r].** N59 § 5 said « no line of the library yet
says that `Δ.suspStructure` is a `LiftedSingularHSStructure` ». That was wrong: `liftedSusp` and
`toSingular_liftedSusp` (Sources) say exactly that, and `LineGermModel.lean` l.221 already uses
`Δ.liftedSusp.kSuspStructure κ`. So the three-dimensional cut chart needs no new lemma:
- by `chart_image_liftedAtlas` (`SingularAdS.lean` l.400), the cone chart of `cone_cutChart` is the
  chart of some `a ∈ Δ.liftedAtlas`;
- `kConeChart (−1) a` is a chart of `Δ.liftedSusp.kSuspStructure (−1)`;
- its source is the cone over `𝔢(L)` minus the meridian, off the vertex (`kConeChart_source`
  l.627), and its target is the κ-cone over `HS² ∖ 𝔢(σ₀)` minus the vertex (`kConeChart_target`
  l.638).

What is left is the analogue, one dimension up, of `HSPosposComplete`'s `twist`: on
`AdSTachyonGlue`'s strip, the cut chart and the gluing map (the identity below `P₁`, `γ₀` above) must
agree near the cut. This needs `dγ₀` at a point of `c̃` to be the wedge link's holonomy `g`, with `g`
fixing the cut direction. Not split: that identification is not yet written at line level.
T-bbs-ads-wedge-chart's evidence records this.

The collars of the photon circles of a general compact singular HS-surface still have no route.
§ 3 avoids them for `bbsrem:pospos`, whose photon circles are explicit. The W4 rows are unchanged
since N57 § 8.

**§ 6. Rulings.** None for the three ready targets: each is stated in `λ`, claims no printed word,
and the τ-double is DEC-297's surface by its clause (5). No delegated DEC row is proposed. The
readings of § 4 (« adjacent … along a circle of photons », « the completion $\bar{H}$ » as the `H̄`
of l.1941–1942) are not formal findings. They will be proposed under DEC-213 when
T-bbs-pospos-counterexample's prerequisites land and the definitions are drafted. The sign of
l.2168, the « positive tachyons », « not differentially » (l.2028), OQ-175 and OQ-176 stay the
author's.

### What would settle this entry

- **§ 1:** `HSPosposBoth.lean` compiled: `S₂` Hausdorff and regular, `T` an involutive
  HS-automorphism exchanging `D′_I` and `D′_J`, the cover of the de Sitter part, and the clause (5)
  decomposition. Then T-bbs-pospos-both-causal: `S₂` causal iff `λ < −tanh(ζ/4)`. *Refuted* if
  `j₁ '' W` meets `τK`, which would make `range k₁ ≠ range k₂`.
- **§ 2:** `HSPosposRegions.lean` compiled: `dsRegions = {region, regionMinus}`, `region` connected,
  the hyperbolic regions annuli. *Refuted* if `i₂ '' ℓ` is not in the closure of `i₂ '' V₋`.
- **§ 3:** `HSPosposLeafEnds.lean` compiled, with the photon end `q ∈ regPiece .bdPlus` at `ζ = 1`,
  `λ = −1`; then the past half. *Refuted* (past half) if the backward return at a label with
  `B_ζ w ∉ exitArc` fails to be `leafReturn` read backwards.
- **§ 5:** the wedge chart's next split writes `dγ₀` at a point of `c̃` as the holonomy of the wedge
  link.

## N61 (2026-12-22) — after `HSPosposBoth`, `HSPosposRegions` and `HSPosposLeafEnds`: the four pieces N60 left waiting are ready, two of them with a corrected step (the past exit condition, the neighbourhood that separates the completed double); « every leaf » reduces to the leaves through the cut leaf; the « in other words » of `bbsdef:Hcausal` is false for closed surfaces and for HS-spheres, by the quotient of the HS-torus by its own involution; the regular part of `ℬ` compared with `E/⟨γ₀⟩`

*The planner's entry (plan of 2026-12-22, BBS, fifty-fourth), for T-bbs-pospos-both-causal,
T-bbs-pospos-both-regions, T-bbs-pospos-both-complete and T-bbs-pospos-leaf-past (refined, ready),
the new targets T-bbs-pospos-leaf-cover, T-bbs-hcausal-pillow and T-bbs-ads-btz-regular-part
(ready), T-bbs-pospos-leaf-every, T-bbs-pospos-both-assembly, T-bbs-hcausal-pillow-sphere and
T-bbs-ads-btz-space (planned), and the refinement of T-bbs-hcausal-sphere. **[p]** quotes
`papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** quotes or names
a strict declaration of lean-gx at the hub's `HEAD` fded464c; **[d]** quotes
`registers/DECISIONS.md`. **[r]** is the planner's reasoning; nothing here is compiled. OQ-175,
OQ-176, the sign of the « negative way » (l.2168), the « positive tachyons » and « not
differentially » (l.2028) are untouched. No earlier entry is edited; § 1 corrects N60 § 3 and § 4
completes N60 § 1.*

### Sources

- [p] l.2169–2171: « every leaf of the new foliation $\cF_{2}$ in the new singular surface joins the
  two boundary components of the de Sitter region, which is therefore causal. »
- [p] l.1120–1125: « In other words, a singular HS-surface is causal if the following singularity
  types are excluded: » « space-like or light-like singularities of degree $\geq 4$, » « Misner
  singularities. »
- [p] l.1382–1383: « In other words, the regular part of $\mathcal{B}$ is isometric to the quotient
  $E/\langle\gamma_{0}\rangle$. »
- [p] l.1387–1388: « this follows that $\mathcal{B}$ is homeomorphic to the product of a 2-sphere
  with the real line in which $c_+$ and $c$ can be naturally considered respectively as the future
  singularity and the past singularity. »
- [d] DEC-231: « (e) the « in other words » of bbsdef:Hcausal is the statement for SINGULAR LINES
  (isCausalLine_iff): a singular line is causal iff its link's suspension is; the version for closed
  HS-surfaces and HS-spheres is a distinct statement, recorded as an open target. »
- [l] `GX/BBS/HSPosposLeafEnds.lean` l.203 `mem_exitArc_parab_iff`: `P_λ u ∈ exitArc ζ baseU ↔
  (R ζ 1 (−λ))⁻¹ • frameC • u ∈ E ζ 1`; l.314 `coe_pairPt_eq`, for `t ∈ Ioo (α − 1) α`; l.282
  `pairVec_ne_zero`, for all `t`.
- [l] `GX/BBS/HSPosposBoth.lean` l.214 `TauDouble.t2Space`, whose hypotheses are an open
  `N ⊇ frontier (range k)` with `k w ∈ N → k (σ w) ∉ N`, for any Hausdorff `Y`.
- [l] `GX/BBS/HSTorusModel.lean` l.1465 `hsTorusQuotient_spec`: compact, Hausdorff, `sing = ∅`, …,
  `HasCCC ∧ ¬ IsCausal`. `GX/BBS/HSTorusSwap.lean` l.516 `swap_spec`.
- [l] `GX/BBS/HSCausal.lean`, checklist: « closed surfaces undecided, an open target ».
- [l] `GX/BBS/AdSTachyonGlue.lean`, module docstring: « the regular part of `ℬ`; its comparison with
  `adsBTZ` is not asked ».

### Outcome

**§ 1. The past half: the exit condition is at the label itself [r].** Write `B = B_ζ`. The backward
step is `w ↦ P⁻¹ B w`, and it is `leafReturn` at `P⁻¹ B w`, so it is defined while `B w ∉ exitArc`.
Put `u = P⁻¹ B w` in `mem_exitArc_parab_iff`: `B w ∈ exitArc` iff `R⁻¹ C P⁻¹ B w ∈ E`. Since
`C B⁻¹ P C⁻¹ = R⁻¹` (`frameC_conj_return`), `R⁻¹ C P⁻¹ B w = C w`. So the step is blocked exactly when
`C w ∈ E ζ 1`. N60 § 3 wrote « while `R w′ ∉ E` », one step late. This is the mirror of the correction
that T-bbs-pospos-leaf-future made for the future half, where the condition is `R⁻¹ C v ∈ E`.

Destruction still holds: `C (P⁻¹B)ⁿ v = Rⁿ C v`, and the `R` clause of `destruction_sharp` gives the
first `n`, which is `0` when `C v ∈ E`. Checked numerically at `ζ = 1`, `λ = −1` on 20000 labels. An
instance with one real step: `v = [1 : −1]`, `C v = ∞ ∉ E 1 1`, then `P⁻¹Bv = [3 : −1]`, whose frame
label is `2 ∈ [1, e]`.

At the exit, the leaf over `B w = bdPt α` comes from the photon `−(B w)` of `∂ℍ²₋`. No new limit is to
be computed: `pairVec α t = (cos π(α−t), cos π(α+t), sin π(α+t))` is continuous on `ℝ` and equals
`−bdPt α` at `t = α − 1`. The exceptional end is `B w = u₀`. The end `B u₀` of the arc is excluded by
`w ≠ u₀`; for the future half it was the other way round.

**§ 2. The causality of `S₂` [r].** As N60 § 1. The converse needs one more line than its scope said:
`exists_ccc_cutLeaf` gives `γ 0 ∈ region`, and the whole curve stays in `region` by the clopen
argument, after which it lies in `O` and lifts.

**§ 3. The regions of `S₂` [r].** The torus's hyperbolic part lies in `M₀` (it misses `K`, and `τ`
preserves it), and `τ` sends it to itself, so the two copies share one hyperbolic region of each
sign. « Adjacent » (l.2059) has no definition in the library. The target proves the checkable fact
instead: the closures of `D′_I` and of the hyperbolic region of each sign share a regular photon,
explicitly the classes of `B_{ζ/2} u₀` and of `−B_{ζ/2} u₀`.

**§ 4. The completed double [r].** `Φ` is not needed to define it: `Φ ∘ i₁ = D.ι₁`, so
`k_Y = D.ι₁` on `M₀`, for any cut chart `D`. The separation needs care. The neighbourhood `D.N` of the
closed meridian that `HSPosposComplete` uses is cut out by the band `|F − F₀| < ζ`. That band contains
hyperbolic points, and `τ` maps it to itself (`F ∘ R_π = −F`, `F₀ = 0`). So `k w` and `k (τ w)` can
both lie in `D.N`, and it does not separate. A smaller neighbourhood does: `K` and `τK` are disjoint
compacts, so there is an open `U ⊇ K` with `U ∩ τU = ∅`. The set `{m ∉ U}` is compact inside `M₁`, so
its image is closed, and `N` = the complement of that image is open, contains the meridian, and meets
the torus part only over `U`. The same `U` gives compactness: `C₀ = D.Space ∖ D.ι₁(τU)` is compact and
the two copies of it cover the double.

**§ 5. « Every leaf » [r].** The two halves start from a point of the cut leaf, so they say nothing of
a leaf that misses it. None does. A point of `region` off the cut leaf is `pairPt (bdPt t) (bdPt β)`
over the band, with `t₀ < t < t₂` (the angles of `u₀` and `B u₀`, both in `]−1/4, 1/4[`) and
`t < β < t + 1`. If `β ≤ t₂`, then `β − 1 < t₀` and the past leaf reaches `t₀`. If `β > t₂`, the future
leaf reaches `t₂`. Either way it meets the cut leaf (T-bbs-pospos-leaf-cover, for every `λ`). With the
two halves this gives the printed sentence for every leaf, except that the leaves whose last label is
an end of the arc run to the apices `x̄`, `ȳ` (T-bbs-pospos-leaf-every). The collars of the photon
circles (N58 § 5) are not needed.

**§ 6. The « in other words » of `bbsdef:Hcausal` is false for closed surfaces and for spheres [r].**
*Closed surfaces.* The regular HS-torus is compact, has no singular point, so none of an excluded
type, and has a closed causal curve. This is strict already (`hsTorusQuotient_spec`).

*Spheres.* Let `S = (Ω/⟨B_ζ⟩)/τ`, with `τ` the involution induced by `R_π`. A fixed class `[σ]` has
`R_π σ = B_ζⁿ σ`. On `dS² ∪ ∂ℍ²±` this gives `X(σ) = 0`, which `Ω` excludes. So `σ` is time-like, and
`B_{nζ/2} σ = ± pole`. Hence `τ` has exactly four fixed points, the classes of `± pole` and
`± B_{ζ/2} pole`. Near each of them `τ` is a rotation by `π`, so `S` is a singular HS-surface with four
cone points of angle `π`. `0 = 2χ(S) − 4` gives `χ(S) = 2`: `S` is a sphere. Its singular points are
time-like, so no excluded type occurs, and it is positive, since `π < 2π`. But `τ` exchanges the two
de Sitter regions, so one of them, `D_I`, embeds in `S` with its closed causal curves. So `S` is an
HS-sphere, positive, with no singularity of an excluded type, and not causal.

What `S` is: two particles of cone angle `π` in each hyperbolic disc, whose total holonomy is the
hyperbolic `B_ζ` (the product of two half-turns). Its regions are those of case (1) of `bbsthm:thierry`,
one hyperbolic disc of each sign and one de Sitter annulus. It contradicts neither `bbsthm:thierry` nor
`bbsprop:hyphyp`, which assume causality; it shows that this assumption is not a condition on the
singularity types. The statement of record, for singular lines, is unchanged (DEC-231 (e)).
T-bbs-hcausal-pillow proves everything but `S ≃ₜ 𝕊²`, which is T-bbs-hcausal-pillow-sphere.

**§ 7. What the counterexample to `bbsprop:hyphyp` still needs.** The facts about `S̄₂` are one closer
target, T-bbs-pospos-both-assembly. The statement of record needs three definitional choices, proposed
here [r] and not decided:
- « adjacent to a hyperbolic region `H` along a circle of photons `C` » (l.2059): `C` is a connected
  component of `photonPart`, homeomorphic to `Circle`, contained in `closure T ∩ closure H`. In `S̄₂`
  the photon circles contain the light-like apices, and `photonPart` includes them.
- « the completion `H̄` » (l.2060): the `H̄` of l.1941–1942, `H` with the cuspidal singularities of its
  closure; in `S̄₂` it is `H`.
- « homeomorphic to the disk »: homeomorphic to `ℝ²` (`GX.IsOpenDisk`, DEC-293).

**§ 8. `ℬ` [r].** Both sides of l.1382–1383 are strict: `(adsTachyonW φ₁ hδ h2δ).glued` and `adsBTZ`.
The comparison is the map induced by `w ↦ [w]` on `W` and on the strip. It is compatible because the
gluing map is `γ₀` below `P₁` and the identity above, and bijective because the rapidities of `W` and
of the strip meet modulo `ζ` exactly on the overlap when `2δ ≤ ζ`. The sentence of l.1387–1388 is
topological. As a statement about the quotient space of the closure of `W` in `ũAdS₃`, it does not need
the charts at `c`, `c₊`: `(u, y, φ) ∈ [−1, 1] × ℝ × [φ₁, φ₁ + ζ]` maps properly onto that closure and
onto `𝕊² × ℝ` with the same fibres.

**§ 9. Targets re-read and not moved.** T-bbs-ads-wedge-chart (the holonomy of `dγ₀` at a point of `c̃`
is not written), T-bbs-s6-stable (no member of `𝒦` near the lines with a form the push-off reads;
DEC-307 and DEC-310 only give the metrics a home), T-bbs-s45-hs-classification and
T-bbs-orbit-surface-topology (collars, Poincaré–Hopf with tangency at the boundary, Poincaré–Bendixson),
T-bbs-ctc-vertex-curves and T-bbs-vertex-germ-rigidity-general (open mathematics). T-bbs-layer-home is
an umbrella; its two real blockers are now among its dependencies.

**§ 10. Rulings.** None is needed for the seven ready targets. To be settled under DEC-213 before their
targets move: the three choices of § 7, and, for T-bbs-ads-btz-space, that the space `ℬ` of record for
l.1387–1388 is the topological quotient of the closure of `W` by `p ∼ γ₀ p` on `P₁`, an extension of
DEC-280 (a) to the two lines.

### What would settle this entry

- **§ 1:** `HSPosposLeafPast.lean` compiled, with the instance `v = [1 : −1]`.
- **§§ 2–4:** `HSPosposBothCausal.lean`, `HSPosposBothRegions.lean`, `HSPosposBothComplete.lean`
  compiled. § 4 is *refuted* if a point of the closed meridian lies in the closure of the image of
  `{m ∉ U}`.
- **§ 5:** `HSPosposLeafCover.lean` compiled. *Refuted* by a point of `region` whose leaf never meets
  the cut leaf.
- **§ 6:** `HSTorusPillow.lean` compiled, then the homeomorphism with `𝕊²`. *Refuted* if `τ` has a
  fixed point other than the four, or if the loop in `D_I` becomes constant in `S`.
- **§ 8:** `AdSBTZRegularPart.lean` compiled, with the instance `φ₁ = 0`, `ζ = 1`, `δ = 1/2`.

## N62 (2026-12-23) — after `HSPosposBothAssembly`, `HSPosposLeafEvery`, `AdSBTZSpace` and `HSTorusPillowSphere`: the statement of record of the counterexample to `bbsprop:hyphyp`, one dispatch; what `bbsrem:pospos` still lacks in the library's `λ` is that the closed causal curves of the positive way are leaves; the geodesic `c` passes through the base point `p₀` of the κ-cone, so `dγ₀` there is `B_ζ` itself and one cone chart covers the whole line of `ℬ`; the boundary of a disc or annulus region is counted by its ends, so the printed proof of `bbsthm:thierry` needs no Jordan curve theorem

*The planner's entry (plan of 2026-12-23, BBS, fifty-fifth), for T-bbs-pospos-counterexample
(statement fixed, ready, now a closer target), the new targets T-bbs-pospos-closed-leaves,
T-bbs-ads-btz-line-chart, T-bbs-region-frontier and T-bbs-photon-sides (ready),
T-bbs-ads-btz-singular, T-bbs-ads-tachyon-line and T-bbs-thierry-assembly (planned), and the
refinement of T-bbs-pospos-surgery, T-bbs-ads-btz-lines, T-bbs-ads-wedge-chart and
T-bbs-s45-hs-classification. **[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of
the source dropped); **[l]** quotes or names a strict declaration of lean-gx at the hub's `HEAD`
bc9395f4; **[m]** names a declaration of the pinned mathlib (fabf563a), found by grep; **[d]** quotes
`registers/DECISIONS.md`. **[r]** is the planner's reasoning; nothing here is compiled. OQ-175,
OQ-176, OQ-179 and the sign of the « negative way » (l.2169) are untouched. No earlier entry is
edited; § 3 completes N59 § 5 and N60 § 5, § 4 corrects N53 § 1.*

### Sources

- [p] l.2058–2062: « Let $\Sigma$ be a positive, causal singular HS-surface. Let $T$ be a de Sitter
  component of $\Sigma$ adjacent to a hyperbolic region $H$ along a circle of photons $C$. If the
  completion $\bar{H}$ of $H$ is not homeomorphic to the disk, then either $T$ is a disk containing
  exactly one BTZ-like singularity, or the boundary of $T$ in $\Sigma$ is the disjoint union of $C$
  and one extreme BTZ-like singularity. »
- [p] l.1862: « In all this {section} $\Sigma$ denotes a closed (compact without boundary) connected
  positive causal HS-surface. »
- [p] l.1941–1942: « Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal
  singularities contained in the closure of $H$. »
- [p] l.2167–2169: « The main argument in the proof above is that if this surgery is performed in the
  positive way, so that $x$ and $y$ become positive tachyons, then the resulting spacetime still
  admits two CCC, leaves of the foliation $\cF_{2}$. »
- [p] l.1375–1377: « Observe that every point of $\mathcal{B}$ lies in the past of the singular line
  corresponding to $c_+$ and in the future of the singular line corresponding to $c$. It follows
  easily that $c$ is a BTZ-like past singularity, and that $c_+$ is a BTZ-like future singularity. »
- [p] l.2068–2069: « Let $C'$ be the other connected boundary component of $T$, \textit{i.e.}
  its future boundary. »
- [p] l.2215–2217: « If the future hyperbolic region and the past hyperbolic region is not empty,
  there must be a de Sitter annulus connecting one past hyperbolic component to a future hyperbolic
  component. By Proposition \ref{pro.hyphyp} these hyperbolic components are disks: we are in the
  causally regular case. »
- [l] `GX/BBS/HSPosposBothAssembly.lean`: `Assembled`, `IsAdjacentAlong`, `Assembled.adjacent`,
  `pospos_both_assembly`. `GX/BBS/HSThierryCases.lean`: `IsOpenDisk`, `IsBTZLikeAt`,
  `IsExtremeBTZLikeAt`. `GX/BBS/HSPosposSurvival.lean`, SCOPE (a): « that the CCC *is* a closed leaf
  is not stated as a separate lemma ».
- [l] `GX/BBS/AdSBTZSpace.lean`: `quotientFibreHomeo`, `adsBTZSphereMap`, `adsBTZSpaceRegularHomeo`.
  `GX/BBS/AdSDomainGeodesic.lean` l.97: `adsGeodPt b := mk 0 (b • eSp 0)`. `GX/BBS/AdSBTZQuotient.lean`
  l.91: `adsBTZGamma ζ := kLinGroup (-1) 2 (HS.boost 1 ζ)`. `GX/BBS/KappaVertex.lean`: `kStraight`,
  `kStraight_lorentz`. `GX/BBS/SingularLines.lean`: `isSingLinePointVia_singLine`,
  `IsIso.isSingLinePointVia`.
- [m] `Circle.isCoveringMap_exp` (Analysis/SpecialFunctions/Complex/Circle.lean l.453),
  `IsCoveringMap.existsUnique_continuousMap_lifts` (Topology/Homotopy/Lifting.lean l.421),
  `SimplyConnectedSpace.ofContractible`, `RealTopologicalVectorSpace.contractibleSpace`,
  `LocallyConvexSpace.toLocPathConnectedSpace`.

### Outcome

**§ 1. The counterexample, statement of record [r].** For `ζ > 0` and `λ < −tanh(ζ/4)`, one surface
`(M, A)` (the `Sbar D hζ` of `pospos_both_assembly`) such that:
- `A` satisfies l.1862 without « positive »: singular HS-surface, compact, Hausdorff, connected,
  causal (`A.IsCausal`);
- for **every** `T ∈ A.dsRegions`, every sign `b` and every `H ∈ A.hypRegions b` there is a `C` with
  `IsAdjacentAlong A T H C`; `H̄` is not homeomorphic to `ℝ²`; and neither alternative of l.2061–2062
  holds: not (`IsOpenDisk T` and exactly one `x ∈ T` with `A.IsBTZLikeAt x`), and no `x ∉ C` with
  `A.IsExtremeBTZLikeAt x` and `frontier T = insert x C`. In fact no point of `M` is `IsBTZLikeAt` or
  `IsExtremeBTZLikeAt`, so both alternatives fail in any reading of « exactly one »;
- `A.IsPositive` and `¬ A.IsPositiveGlue`, in the same conclusion.

The hypotheses and the conclusion are two named predicates, so that the theorem is read against
l.2058–2062 clause by clause. With the convention of record the surface is a causal one without
positivity for which the conclusion fails; with the literal reading of l.896 and l.919–921 it has
every printed hypothesis. Which of the two the author means is OQ-179; the theorem says both facts and
the file must claim neither « necessary » nor « false as printed ».

*`H̄`.* `hypCompletion A H = H ∪ {x ∈ closure H | some link at p̄ of x has type .cuspidal b}` (l.1941–
1942, DEC-314 (b)). On `S̄₂` every link at a singular point is `.lightlike _ _ 2`
(`Assembled.not_isBTZLike`, first clause), so `H̄ = H`. That `H̄` is « the open domain » in general
needs the punctured neighbourhood of a cusp to be hyperbolic, which is part of § 5's second target.

*An annulus is not a disc.* The library has no such statement; its `SimplyConnectedSpace` instances
are for models and for the punctured sphere (GX/Branched/Universality.lean l.1104), and `π₁` of the
circle is not in mathlib. The cheapest route is the lift: a homeomorphism `e : ℝ² ≃ₜ Circle × ℝ`
gives `f = fst ∘ e`, which lifts through `Circle.exp` to `F : ℝ² → ℝ` ([m], `ℝ²` contractible and
locally path connected). Then `G z = F (e⁻¹ (z, 0))` is a continuous section of `Circle.exp`, and
`t ↦ G(exp t) − t` is continuous with values in `2πℤ`, so constant, while `G(exp 0) = G(exp 2π)`. No
fundamental group, no removal of a compact set, no Brouwer. The integer-valued step is
`GX.int_valued_eq_of_isPreconnected` (GX/Topology/PortlyExamples.lean l.251) [l]. One general file,
and the counterexample after it, in one dispatch: the assembly has every other fact. Splitting off
the lemma would cost a wave for some sixty lines.

**§ 2. What `bbsrem:pospos` still lacks [r].** Sentence by sentence, in the library's `λ`: the
surface of l.2162–2164 (`hsTorusQuotient_spec`, `hsTorusQuotient_regions_annuli`); the surgery and
its two points (DEC-296, HSPosposComplete); l.2169–2171 (`destruction_iff`, `region_leaf_every`,
`region_leaf_every_completed` by DEC-316, `ccc_avoids_region`), on the whole surface by DEC-297
(`both_isCausal_iff`). For l.2168–2169 the strict library has two closed causal curves *starting at*
two distinct points of the cut leaf (`exists_two_ccc_cutLeaf`, `λ > −tanh(ζ/4)`), not « leaves of the
foliation $\cF_{2}$ »: neither that a curve's image is a whole leaf nor that the two leaves differ. That
is the one mathematical clause left besides l.2162 (§ 1).

Route. A band point is a label pair `(t, b)`; the future 1-leaf from `ℓpt v` crosses the band with
fixed label `b = P v`, comes back at `B u₀` with label `B⁻¹ P v = v`. So put
`S_v = {ℓpt v} ∪ {band points with ι₋₁ = B v}`. In a chart at any of its points the 1-arcs keep `ι₋₁`
(`chart_rel_torus`, `chart_rel_strip`), so `S_v` is stable under `IsoFutArc` in both directions; with
`leaf_to_band_lt`/`band_to_leaf_of_lt` (HSPosposLeafCover) it is exactly the leaf. It is the image of
a closed interval, so compact, and it is a loop. Two fixed labels `v₁ ≠ v₂` give disjoint sets.
So `λ > −tanh(ζ/4)` gives two closed leaves, the printed clause. That there are no others is not
printed; it follows from `region_leaf_cover` and from the fact that a periodic label of the return map
is a fixed one, `R ζ 1 (−λ)` being hyperbolic there. Target: **T-bbs-pospos-closed-leaves**. After it and § 1, the
row is complete up to the author's two questions (the sign of l.2169, OQ-179), and
T-bbs-pospos-surgery can be marked done.

**§ 3. The lines `c` and `c₊` of `ℬ`: `dγ₀` at a point of `c̃` [r].** The step that has held the wedge
chart since N30 is immediate at one point, and one point is enough.
- *The point.* `c = {(x₀, (t; y₁, y₂)) = (√(1 + b²), (0; b, 0))}` and `b = 0` is the base point
  `p₀ = (1, 0)` of `X₋₁`: `adsCover (adsGeodPt 0) = kBase 2`. The isometry `γ₀ = diag(1, B_ζ)` is in the
  stabiliser of `p₀`, on which `kLorentz` is the identification with `SO₀(1,2)`; its differential at
  `p₀` is `B_ζ` read in `T_{p₀} = ℝ^{1,2}` (`kTangentEquiv_kLin`). So `dγ₀ = B_ζ ∈ Γ_p`,
  `p = [(0; 1, 0)]` the direction of `c`, and `Ξ(B_ζ u) = γ₀ Ξ(u)` for the cone map
  `Ξ = kStraight (−1)` (`kStraight_lorentz`).
- *The wedge is a cone at `p₀`.* `Ξ(u) = (·, m u)` with `m > 0`. Hence, with
  `n(φ) = (cosh φ; 0, sinh φ)`: the image `{|y₂| < t}` of `E` in `{x₀ > −1}` is `Ξ{|u₂| < u_t}`; the
  half-plane `P(φ)` is `Ξ{a p + b n(φ) : b > 0}`, the cone over a half great circle from `p` to `−p`;
  the rapidity of `Ξ(u)` is that of `u`. (Checked numerically on 20000 vectors.) This is the check
  N55 § 6 asked for.
- *One chart for the whole line.* `Ξ` maps `ℝ^{1,2}` homeomorphically onto `{x₀ > −1}`, which contains
  all of `c`. So the cone chart at `p₀` reads every point of `c`, and no translation along `c` has to be
  matched. That every point of the singular line of `e(𝔢(L))` is a singular-line point with link
  `𝔢(L)` is strict (`isSingLinePointVia_singLine`).
- *For `ℬ` no cut is needed.* The directions between `P₁` and `P₂` through `W` are future time-like;
  their `⟨B_ζ⟩`-saturation is the whole arc `i⁺(ℓ(p))`, so the link is `L = i⁺(ℓ(p))/⟨B_ζ⟩`, of degree
  `0`, type `.btzPast` (l.873–874), as `exists_gammaLinkCircle_quotient_of_lt_apply` builds it. The map
  `[[E s, t], r] ↦ [Ξ(r (cos t p + sin t w(s)))]` is well defined because
  `w(s + 1) = B_ζ^{±1} w(s)`, and it is a homeomorphism of `susp(𝔢(L))` onto
  `{[q] ∈ ℬ : x₀(q) > −1}`.
- *`c₊`.* It lies over `x₀ ≤ −1` and contains `−p₀`. The map `−Ξ` (`−id ∈ G₋₁`, `neg_mem_kGroup`)
  sends the past cone `{|u₂| < −u_t}` onto `E ∩ {x₀ < 1}`: the same construction with
  `i⁻(ℓ(p))/⟨B_ζ⟩`, type `.btzFuture`. One construction with a sign `η = ±1` (DEC-214).
- *Two dispatches.* The homeomorphisms: **T-bbs-ads-btz-line-chart** (ready). Then the singular
  κ-structure on `ℬ` with singular set `c ∪ c₊`, `IsSingularAdSSpacetime`, and the types of the two
  lines: **T-bbs-ads-btz-singular** (planned). « It follows easily » (l.1376) is not the argument
  followed: the type is read on the link.
- *The tachyon.* The same fundamental domain the other way round: a period of `L` develops from
  `n(φ₁ + ζ)` through the space-like and past directions to `n(φ₁)`, the lune complementary to `W`, and
  the two faces are glued by `B_ζ`. The lifted holonomy is `δ² g` with `g` a lift of `B_ζ^{±1}` with
  fixed points (the data of `exists_tachyon_wedge`, at `p`), degree `2`. The quotient-map argument is
  the one of the first dispatch with the other lune: **T-bbs-ads-tachyon-line** (planned). It also
  gives the link of `c₊` in the tachyon spacetime, on which l.1235 is to be read (N53 § 8).

**§ 4. `bbsthm:thierry` and `bbsprop:hyphyp`, the smallest honest next step [r].** N53 § 1 said that a
proof of « at most one hyperbolic region of each sign » needs separation on the sphere. It does not,
once the paper's own inputs are granted: the ends of the regions suffice.
- *Ends.* Let `U` be open in a compact Hausdorff space. If `U ≃ₜ ℝ²` then `frontier U` is the
  decreasing intersection of the closures of `U ∖ K_n`, `K_n` the closed balls; each is compact and
  connected, so `frontier U` is non-empty and connected. If `U ≃ₜ Circle × ℝ`, `frontier U` is the
  union of two such sets, one for each end. For a region of an HS-surface the frontier lies in the
  photon part. That is the unproved « the other connected boundary component of $T$ » of l.2068, and
  the reason why a disc region has one circle of photons. Target: **T-bbs-region-frontier**.
- *Sides.* Near a photon the points of `dS²(Σ)` lie in one de Sitter region, and those of `ℍ²(Σ)` in
  one hyperbolic region, when no singularity of degree `≥ 4` occurs. At an apex of degree `2`: with
  `B`, `Q` and `τ` of HSPhotonApexArcs, the de Sitter points of small height are those with
  `2 cos t B + sin t Q > 0`; over `B ≥ 0` they are joined to each other at fixed height, over `B < 0`
  one goes up to a height `δ′` above the arc `t = τ(s)` and then along that height to the zero of `B`,
  `τ` being `< δ′` between. The hyperbolic points form a set over the one interval `B < 0` whose fibres
  are intervals starting at `0`. A regular photon is the same with the regular link
  (`regular_susp`). At an isolated photon a punctured neighbourhood lies in one region, hyperbolic for
  a cusp and de Sitter for an extreme BTZ-like point. By connectedness each circle of photons is then
  in the closure of exactly one region of each kind. This is a collar as far as the regions are
  concerned, not a homeomorphism with an annulus. Target: **T-bbs-photon-sides**.
- *The printed proof of the theorem.* Grant, for `Σ`: (I1) every de Sitter region is an annulus without
  BTZ-like point, a disc with exactly one, or `Σ` with exactly two (l.2036–2038 with Poincaré–Hopf);
  (I2) `bbsprop:hyphyp`; (I3) every de Sitter region has a past end and a future end
  (`bbscor:Lclosed`). If some de Sitter annulus has circles at both ends, (I2) makes `H̄₁`, `H̄₂`
  discs, their frontiers are connected, and `H̄₁ ∪ C₁ ∪ T ∪ C₂ ∪ H̄₂` is open and closed; (I3) gives
  the two signs: case (1). Otherwise every de Sitter region touches at most one hyperbolic region, and
  `Σ` connected leaves one hyperbolic region (case (2) or (3)) or none (case (4)). So l.2214–2229 is an
  assembly over (I1)–(I3) and the two targets above: **T-bbs-thierry-assembly** (planned). It would not
  mark the row; it isolates what is missing to the three inputs.
- *A step missing in print.* (I2) gives discs `H̄`, and l.2217 says « these hyperbolic components are
  disks ». If `H̄` contains a cusp, `H` is not a disc. The conclusion is still right, by the argument of
  `bbsprop:hyphyp` and not by its statement: with a cusp the circle `C` is parabolic or hyperbolic of
  degree `0`, and the fixed label of its holonomy is again a closed leaf. This is a gap in the
  deduction, not a refutation; in the assembly, case (1) comes out for `H̄`.
- *`bbsprop:hyphyp` itself.* After the two targets, the first paragraph of its proof (l.2066–2070) is
  covered. The next step is the model `T′ = W/⟨γ₀⟩` for a regular annulus (l.2104–2116), which needs
  the completeness of the leaves, that is `bbscor:Lclosed`. The length minimisation of
  `bbsprop:hypdegree0` is unmoved.

**§ 5. A tool noted, not proposed [r].** `GX.mem_connectedComponentIn_compl_union_of_disjoint`
(GX/Topology/PortlyExamples.lean l.275) is Janiszewski's lemma for disjoint closed sets, in a simply
connected space. Its proof gives, for `U`, `V` open and connected covering a normal space on which maps
to the circle lift, that `U ∩ V` is connected. With `V` a connected neighbourhood of a circle of
photons `C` containing no other photon, `V ∖ C` is the disjoint union of its hyperbolic and de Sitter
points, so `C` separates an HS-sphere. No Schoenflies, no collar. No step of § 4 uses it, so there is
no target.

**§ 6. A true replacement for the « in other words » of `bbsdef:Hcausal` [r].** What the proof of
`bbsthm:thierry` uses is l.2044, « By assumption, $T$ contains no CCC », for each de Sitter region. For a
closed surface the exclusion of the types of l.1122–1124 is necessary, and the missing condition is
global: no closed leaf of `𝓕₁` or `𝓕₂` in an annular de Sitter region. That this is sufficient is what
the first-return map suggests, but it needs `bbscor:Lclosed`. Nothing is proposed; DEC-231 (e) stands.

**§ 7. Targets re-read and not moved.** T-bbs-s6-stable, T-bbs-orbit-surface-topology,
T-bbs-ctc-vertex-curves, T-bbs-vertex-germ-rigidity-general and T-bbs-layer-home: the reasons of N61
§ 9 are unchanged, no strict file since bearing on them. `bbsrem:kind_singularity_appears_several`
(Matschull's spacetimes) stays in T-bbs-ads-btz-lines: after § 3 it still needs a gluing with three
singular lines, two of them particles.

**§ 8. Choices.** None is needed by the five ready targets. For the planned ones, proposed and not
decided:
- T-bbs-ads-btz-singular: the singular AdS structure of record on `ℬ` is the one with singular set
  `c ∪ c₊` whose charts are those of the glued `W` carried by `adsBTZSpaceRegularHomeo`, an extension of
  DEC-315.
- T-bbs-thierry-assembly: that BBS's own unproved statements (I1)–(I3) may be explicit hypotheses of an
  unmarked theorem, and that case (1) is read for `H̄`.

### What would settle this entry

- **§ 1:** `HSHyphypNonPositive.lean` compiled at `ζ = 1`, `λ = −1`. *Refuted* if some point of `S̄₂` has a
  link of a cuspidal or BTZ-like type.
- **§ 2:** `HSPosposClosedLeaves.lean` compiled at `ζ = 1`, `λ = 1`. *Refuted* if a future 1-arc from
  `S_v` leaves `S_v`.
- **§ 3:** `AdSBTZLineChart.lean` compiled at `φ₁ = 0`, `ζ = 1`, both signs. *Refuted* if the map is not
  injective off the poles, that is, if two directions of one period differ by a power of `B_ζ`.
- **§ 4:** `HSRegionFrontier.lean` and `HSPhotonSides.lean` compiled, with `HS²` as instance. The second
  is *refuted* by an apex of degree `2` with points of two de Sitter regions in every neighbourhood.

## N63 (2026-12-23) — after `HSHyphypNonPositive`, `HSPosposClosedLeaves`, `AdSBTZSingular`, `HSRegionFrontier` and `HSPhotonSides`: the implication to `bbsthm:thierry` needs two lemmas, the connected graph of regions and the filled annulus, and gives case (4) with exactly one hole of each sign; `bbscor:Lclosed` does not need Poincaré–Bendixson, causality and the second isotropic foliation replace it; `bbsrem:pospos` read clause by clause; the tachyon's two lines have one sign, so l.1233 and l.1235 are not both true in either convention; a general `c` costs one isometry

*The planner's entry (plan of 2026-12-23, BBS, fifty-sixth). Ready: the new targets
T-bbs-region-graph, T-bbs-annulus-fill, T-bbs-leaf-not-trapped, T-bbs-pospos-leaf-closure, and
T-bbs-pospos-normalisation, T-bbs-pospos-single-completed (refined). Planned: T-bbs-thierry-assembly
and T-bbs-ads-tachyon-line (refined), and the new T-bbs-leaf-ends-regular, T-bbs-ads-tachyon-space,
T-bbs-ads-tachyon-singular, T-bbs-ads-general-geodesic, T-bbs-ads-general-btz, T-bbs-ads-btz-metric.
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]**
quotes or names a strict declaration of lean-gx at the hub's `HEAD` 1b58a0c4. **[r]** is the
planner's reasoning; nothing here is compiled. OQ-175, OQ-176, OQ-179 and the sign of the « negative
way » (l.2169) are untouched. No earlier entry is edited; § 1 completes N62 § 4, § 2 corrects N62 § 2,
§ 4 corrects N62 § 4 and N25 § 3.*

### Sources

- [p] l.2215–2217: « If the future hyperbolic region and the past hyperbolic region is not empty,
  there must be a de Sitter annulus connecting one past hyperbolic component to a future hyperbolic
  component. By Proposition \ref{pro.hyphyp} these hyperbolic components are disks »
- [p] l.2221–2222: « Hence, the closure of each de Sitter component is a closed disk. It follows that
  there is only one past hyperbolic component »
- [p] l.2044: « By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: »
- [p] l.2166: « Then $L$ accumulates in the future to a point $y$ in the future boundary component. »
- [p] l.1221–1223: « glue $P_1$ to $P_2$ by a hyperbolic isometry of $\uAdS_3$ fixing every point in
  $c$ and $c_+$. »
- [p] l.1235: « On the other hand, a similar reasoning shows that the space-like singular line $c_+$
  is \textit{negative}. »
- [l] `GX/BBS/HSCheminsing.lean` l.414–416, docstring of `IsWedgeLink.spacelike`: « a wedge with no
  direction fixed by `h` and a time-like end gives a space-like singularity of degree `2` which is
  **negative** in the library's convention ».
- [l] `GX/BBS/HSPosposLeafEvery.lean`, SCOPE (d): « Not here. That a leaf has no other accumulation
  point ».
- [l] `GX/BBS/HSTorusModel.lean`, checklist, row « isometric to the region `T′ = W/⟨γ₀⟩` »: « the
  isometry with an abstract `T′` is not stated ».

### Outcome

**§ 1. `bbsthm:thierry` from its three inputs [r].** `A` is a compact connected singular HS-surface
without photon of degree `≥ 4`. The inputs, as predicates on `A`:

- `DSShapes` (I1): each de Sitter region is an open annulus with no BTZ-like point, an open disc with
  exactly one, or the whole surface with exactly two.
- `HyphypHolds` (I2): for `T`, `H` adjacent along `C`, `H̄` is an open disc or `HyphypConcl A T C`.
- `DSEnds` (I3): each de Sitter region `T` contains a point of type `.btzPast` or has a frontier photon
  in `bdPart A false`, and contains a point of type `.btzFuture` or has a frontier photon in
  `bdPart A true`. An extreme BTZ-like point of sign `b` is in `bdPart A b` (`extremeBTZ_germ`), so it
  is covered.

*The argument, checked.*
1. *Frontiers.* An annular `T` has frontier `C ⊔ C'`, two components of the photon part, each an
   isolated extreme BTZ-like point or a component of the non-isolated photons (`annulus_frontier`,
   `isolated_photon_sides`). A disc `T` has one such component (`IsRegion.disk`,
   `component_subset_closure`). ✓
2. *Two circles.* Let both ends of an annular `T` be non-isolated. `component_sides` gives signs
   `b`, `b'` and hyperbolic sides `H`, `H'`. (I3), with no BTZ-like point in `T`, gives `b ≠ b'`. In
   (I2) the second alternative is excluded, `C'` not being a point; the first by
   `not_isOpenDisk_of_isOpenAnnulus`. So `H̄`, `H̄'` are discs with frontiers `C`, `C'`
   (`frontier_hypCompletion_disk_eq`). ✓, but `IsAdjacentAlong` asks for `C ≃ₜ Circle`: this is
   `photonPart_global`, under `CompactOneManifoldInput` (DEC-295). N62 did not list that hypothesis.
3. *Nothing else.* `{T, H, H'}` is closed under adjacency, so it is every region: T-bbs-region-graph.
   Case (1), for `H̄`. ✓
4. *Otherwise* each de Sitter region has at most one circle in its frontier. If one has none, it is
   `M` up to its BTZ-like ends: case (4). By (I1) it then has exactly two ends, BTZ-like points inside
   or extreme ones in the frontier, and (I3) makes one past and one future. ✓
5. *If each has exactly one circle*, the family `{H} ∪ {T : T adjacent to H}` is closed under
   adjacency, so there is one hyperbolic region in all. Each `T` is a disc with one BTZ-like point, or
   an annulus with one extreme end, `IsHoleRegion` by T-bbs-annulus-fill: case (2). With no de Sitter
   region at all: case (3). ✓

*What is used.* Not that `Σ` is a sphere, not the CCC clause of `bbsdef:Hcausal`, not positivity.
Positivity is needed only to have (I2). In the convention of record (I2) is `bbsprop:hyphyp`. In the
literal reading it does not follow from the printed hypotheses: the surface of
`hyphyp_statement_of_record` is `IsPositive`, closed, connected and causal, and (I2) fails on it.

*OQ-176.* Step 4 gives exactly one past and one future singularity, extreme or not. So the assembly
can state the exact form and the inclusive one. Which is the printed one stays the author's.

*Instances of the three predicates.*

| surface | (I1) | (I2) | (I3) | case |
|---|---|---|---|---|
| `HS²` | `dS²` an annulus, no singular point | both `H̄` discs | `∂ℍ²₋`, `∂ℍ²₊` | (1) |
| suspension of a BTZ-like circle | two discs, one BTZ-like point each | `H` an annulus; first alternative, for both discs | the point, and the circle, of the other sign | (2) |
| suspension of an extreme circle | an annulus | `H̄` a disc | the extreme point, and the circle, of the other sign | (2) |
| double of a hyperbolic triangle | no de Sitter region | the same | the same | (3) |

`S̄₂` satisfies neither (I2) nor « each `H̄` a disc ». `btz_hyphyp` treats one pair `(T, H)`; the other
disc is the same statement at the antipodal apex.

**§ 2. `bbsrem:pospos`, clause by clause [r].** « Strict » is in the library's `λ`.

| lines | clause | state |
|---|---|---|
| 2162 | positivity is necessary | strict on `S̄₂` (DEC-297); its wording is OQ-179 |
| 2162–2163 | a regular HS-surface, one annular region of each sign | strict (`hsTorusQuotient_spec`, `hsTorusQuotient_regions_annuli`) |
| 2163 | « connected to […] by two de Sitter regions » | regions strict; adjacency on the torus **missing** → single-completed (A) |
| 2163–2164 | « isometric to the region $T' = W/\langle\gamma_{0}\rangle$ » | only by construction, **not stated** → (A) |
| 2165 | « one of these de Sitter components » | strict (`swap_spec`) |
| 2165 | a photon `x`, the leaf from it | only `u₀ = baseU` for the conclusions, **missing** → normalisation |
| 2166 | `L` runs to `y` in the future boundary component | `closure_leafOver` in `HS²`; on the torus **missing** → (A) |
| 2167 | a parabolic isometry fixing `x` and `y` | the gluing for every `P` fixing `u₀`; the conclusions for `parab λ` only, **missing** → normalisation |
| 2168 | « positive tachyons » | light-like of degree 2 (finding); sign strict on `S̄₂`, on one surgery **missing** → (B) |
| 2168–2169 | two CCC, leaves | strict, on the completed surface too |
| 2169 | « the negative way » | the author's |
| 2169–2170 | closed leaves destroyed | strict before completion (`compactLeaves_eq_empty`); after it **missing** → (B) |
| 2170–2171 | « every leaf […] joins the two boundary components » | ends strict (DEC-316); the components as circles **missing** → (B); continuity and one limit point **missing** → leaf-closure |
| 2171 | the region is causal | strict |

The audit of T-bbs-pospos-closed-leaves had all of these but l.2163–2164's isometry and l.2166. After
the three targets nothing mathematical is left in the row.

*The normalisation.* `hsTorusF (B_a σ) = hsTorusF σ + 2a`, and on `∂ℍ²₊ ∩ {X > 0}` the function
`hsTorusF` is injective and onto `ℝ`. So `u₀ = B_a baseU`, `a = hsTorusF u₀ / 2`. The stabiliser of the
ray `u₀` in `SO₀(1,2)` is the affine group: it contains hyperbolic elements, and `PosposGlue` accepts
them. The printed « parabolic » must therefore be a hypothesis; it gives
`B_a⁻¹ P B_a = parab λ`, `λ ≠ 0`. `B_a` commutes with `B_ζ`, and the strips are defined by `hsTorusF`
and `hsTorusX`, so it induces the isomorphism on both pieces of the gluing. The pair `(B_ζ u₀,
B_ζ P B_ζ⁻¹)` has the same `λ`: the threshold is a function of the photon of the torus.

**§ 3. The tachyon of l.1218–1237 [r].** The space first: closure `D` with `p ∼ γ₀ p` on `P₁`, which is
l.1220–1223 as printed. Then one chart along each line, as for `ℬ`, with the other lune: a period of
the link runs from rapidity `φ₁ + ζ` through the space-like and the opposite time-like directions back
to rapidity `φ₁`. The singular structure last; it needs the analogue of DEC-317.

*The sign.* Let `g` be the factor of the lifted holonomy `δ² g`. At `c` the removed lune is in the
future directions, at `c₊` in the past ones. The chart at `c₊` is `−Ξ`, and `−id ∈ G₋₁` preserves both
orientations. In both cases one period ends on `P₁` and the next begins on `P₂`, one lune further along
the oriented circle, so `g` moves the time-like directions backwards. A boost moves the future and the
past time-like directions in the same sense of the circle, hence `g x < x` on both arcs, for both lines.
(Checked numerically at `φ₁ = 0.3`, `ζ = 1`; it is what `IsWedgeLink.spacelike` says, whose hypothesis
is one end in `dsFutureDirs ∪ dsPastDirs`.) Thus:

| | literal, `IsPositive` | of record, `IsPositiveGlue` |
|---|---|---|
| `c`, printed positive (l.1229, l.1233) | negative | positive |
| `c₊`, printed negative (l.1235) | negative | positive |

One of the two sentences fails in each convention: OQ-179 decides which, not whether. The reason given
in print, that `L₁` becomes a right extremity at `c₊` (l.1236–1237), would need the glueing to act in
the opposite sense at `c₊`, but the removed domain is also on the other side. Neither line is in a
labelled statement.

**§ 4. `bbscor:Lclosed` without Poincaré–Bendixson [r].** N25 § 3 and N62 § 4 take (I3) to wait on a
theorem absent from the hub. For isotropic foliations causality does its work, because the leaves of
the other foliation are transversals on which the time order is a causal order.

*Lemma.* `ε² = 1`, `M` Hausdorff. If a non-empty compact set `K` of regular de Sitter points is stable
under the future `ε`-leaves, `A` has a closed causal curve.
*Proof.* Take `K₀ ⊆ K` minimal among the non-empty compact stable sets. For `w ∈ K₀` the closure of the
future half-leaf of `w` is stable (short leaf arcs vary continuously in a chart), so it is `K₀`. Take
`z ∈ K₀`, `z'` a little later on its `ε`-leaf, and the `(−ε)`-arc `τ` through `z'` in a chart. The
future half-leaf of `z'` comes near `z`, at `y ≥ z'`, and from `y` meets `τ` at `w ≥ y`, near `z'`.
- `w = z'`: then `z' ≤ y ≤ z'` along the leaf, `y ≠ z'`: a CCC.
- `w` before `z'` on `τ`: `z' → y → w` along the `ε`-leaf, then `w → z'` along `τ`: a CCC.
- `w` after `z'` on `τ`: the future half-leaf of `w` also comes near `z`, hence meets `τ` at `w₂` as
  near `z'` as wished, so before `w`. Then `w → w₂ → w` is a CCC. ∎

No planarity, no index, no return map. It is consistent with the torus of l.2162, whose closed leaves
are such sets `K`, and with an irrational foliation, whose returns are on both sides of `z'`.

*Consequence.* On a compact causal `Σ` a half-leaf cannot stay in a compact set of regular de Sitter
points: its closure meets a photon or a singular point. What is left of `bbscor:Lclosed` is local.
Near a regular photon of `∂ℍ²₊` the future arc of a point ends on the photon circle inside the chart.
Near one of `∂ℍ²₋` the past arc does; a future half-leaf from `p` that comes back near such a photon
at `q_n` would have `p` on the short past arc of `q_n`, for each `n`, which is impossible. That gives (I3) for
a region whose closure has no singular point (T-bbs-leaf-ends-regular). The singular points of l.2050–2052
need the same two statements at the light-like points of degree 2, the BTZ-like and extreme ones, and
the passage through a space-like point of degree 2, which `HSIsotropicApexLeaf` describes.

*The shapes (I1).* For `T` without BTZ-like or extreme point, once every leaf has a past end on a circle
`C`, the map « past end » fibres `T` over `C` with the leaves as fibres. `T` is connected, so there is
one `C`, and an oriented line bundle over a circle is an annulus. The index formula would not be
needed there. The regions with a BTZ-like point are the true remainder, and so are the light-like
points on `C`, where the two structures of l.1923–1926 differ. No target yet: the fibration needs (I3)
at every singular type first. The regular annulus of the model, `D_I = W/⟨γ₀⟩`, is no test of (I3): it
has closed leaves, so it is not causal.

*Effect on DEC-215.* Its cited input Poincaré–Bendixson becomes unnecessary for `bbscor:Lclosed` if the
lemma compiles. DEC-215 is not contradicted; it only names what may be cited.

**§ 5. `bbsrem:open_domain_intersection_future`, a general `c` [r].** Cheap: one element of `G₋₁`.
Transitivity on the points of `X₋₁`, then `SO₀(1,2)`, the stabiliser of `p₀`, on the unit space-like
directions; then `exists_adsLift`. The library has no transitivity statement; it is a computation. The
pointwise stabiliser of `c` is the one-parameter group of boosts of `P^⊥`: `−1` on `P^⊥` fails the
fourth clause of `kGroup` (it sends future tangent vectors at `p₀` to past ones). The rotation by `π`
of `(y₁, y₂)` maps `c` to itself and conjugates `B_ζ` to `B_{−ζ}`, which settles `ζ < 0`. After the
transport the row lacks the metric of [BTZ]. In coordinates `r² = t² − y₂²` and `φ` the rapidity, the
metric is `−(r² − 1)dτ² + dr²/(r² − 1) + r²dφ²` for `r > 1`, by hand; the comparison needs the source,
which is not archived.

**§ 6. What is ready, and why not more.** Six closer targets, pairwise independent, in new files.
T-bbs-ads-tachyon-space and T-bbs-ads-general-geodesic lack no dependency and are written to be
dispatched; they stay planned so that the wave stays on `bbsthm:thierry` and `bbsrem:pospos`.

**§ 7. Choices for the master or the author.** None for the six ready targets.
- T-bbs-ads-tachyon-singular: the analogue of DEC-317 for the tachyon spacetime.
- T-bbs-ads-btz-metric: what « precisely » a static BTZ black hole is read as, `E` having two exteriors
  and the region between the two singularities.
- For the author, once § 3 is compiled: the signs of `c` and `c₊`. One of l.1233 and l.1235 is to be
  corrected, in either answer to OQ-179.

### What would settle this entry

- **§ 1:** `HSRegionGraph.lean` and `AnnulusFill.lean` compiled, then the assembly. *Refuted* by a
  connected singular HS-surface, no photon of degree `≥ 4`, with a proper family of regions closed
  under adjacency.
- **§ 2:** the three files compiled. The normalisation is *refuted* if `B_a` does not map
  `VPlus ζ baseU (parab λ)` onto `VPlus ζ u₀ P`.
- **§ 3:** `AdSTachyonLine.lean` compiled for both signs. *Refuted* if the wedge link at `c₊` is
  `IsPositive`.
- **§ 4:** `HSLeafNotTrapped.lean` compiled. *Refuted* by a Hausdorff singular HS-surface without CCC
  that contains a compact set of regular de Sitter points stable under the future `1`-leaves.
- **§ 5:** `AdSGeneralGeodesic.lean` compiled, with `adsBTZGamma (−1)` conjugate to `adsBTZGamma 1`.

## N64 (2026-12-23) — after `HSThierryAssembly`, `HSPosposLeafClosure` and `AdSGeneralGeodesic`: the ends of the leaves at the three singular kinds of end are one property, a sink, proved three times independently (ready); `bbscor:Lclosed` with space-like points of degree 2 is not a local matter, as N63 § 4 said: a leaf closed through a tachyon is no closed causal curve of record, and the corollary then needs positivity of record or that such leaves be excluded; the shapes of the de Sitter regions follow from the ends by a fibration over a circle, BTZ-like points included, without the index formula; the de Sitter half of `bbsprop:hyphyp` for a region without singular point needs neither regularisation nor positivity, and what is left is `bbsprop:hypdegree0`

*The planner's entry (plan of 2026-12-23, BBS, fifty-seventh). Ready: T-bbs-leaf-sink-btz,
T-bbs-leaf-sink-lightlike, T-bbs-leaf-sink-extreme, T-bbs-line-foliation, T-bbs-apex-flow-box (new) and
T-bbs-ads-tachyon-space (as N63 wrote it). Planned, new: T-bbs-leaf-ends-no-tachyon,
T-bbs-ds-region-annulus, T-bbs-ds-region-shapes, T-bbs-leaf-trapped-extended,
T-bbs-tachyon-cycle-positive, T-bbs-lclosed-tachyon-cycle, T-bbs-leaf-ends-general,
T-bbs-ds-annulus-full-turn, T-bbs-hypdegree0, T-bbs-pospos-other-component, T-bbs-pospos-gamma-general.
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped); **[l]** names a
strict declaration of lean-gx at the hub's `HEAD` 1eba32e7. **[r]** is the planner's reasoning; nothing here
is compiled. OQ-175, OQ-176, OQ-179 and the sign of l.2168–2169 are untouched. No earlier entry is edited;
§ 2 corrects N63 §§ 1 and 4, § 3 completes N63 § 4.*

### Sources

- [p] l.2022–2024: « We recall that $\Sigma$ is assumed to be positive, \textit{i.e.} that all non-time-like
  singularities of non-vanishing degree have degree $2$ and are positive. This last feature will be
  essential in our study (cf. Remark~\ref{rk:pospos}). »
- [p] l.2027–2028: « Since we assume that $\Sigma$ is causal, space-like singularities have degree $2$, and
  these foliations extend continuously on sigularities (but not differentially) as regular oriented
  foliations. »
- [p] l.2044: « By assumption, $T$ contains no CCC. Hence, according to Poincar\'e-Bendixson Theorem: »
- [p] l.1032–1033, of singular AdS manifolds: « Hence, we can extend the notion of causal curves, allowing
  them to cross an interaction or a space-like singular line, or to go for a while along a time-like or a
  light-like singular line. »
- [p] l.2142–2144: « since all light-like singularities and tachyons in $T \cup C$ are positive,
  \textit{the deviation of $f$ with respect to $f'$ is in the past direction,} »
- [p] l.2108–2109: « Besides, as affine lines, they are complete affine lines, meaning that they still
  develop onto the entire geodesic »
- OQ-139 (a), as taken by DEC-231: « Causal curves of a singular HS-surface live in the regular de Sitter
  region and do not pass through singular points (l.1032–1033 concerns AdS, not Σ). »
- [l] `GX.LeafEndsRegular` (`FutureEnd`, `ConvergesTo`, `futureEnd_of_mem_closure`, `notMem_closure_past`),
  `GX.LeafNotTrapped` (`closure_halfLeaf_meets_of_region`, `exists_recurrent`, `exists_flowBox`),
  `GX.GammaLinkCircle.DevData.IsGaugeBand.spiral_btzFuture`, `…apexChart`, `…ApexChartData.apexOrientation`,
  `GX.PhotonSides.photonB_pos_of_extremeBTZ`, `GX.ThierryAssembly` (`DSShapes`, `HyphypHolds`, `DSEnds`).

### Outcome

**§ 1. One property for three kinds of end [r].** The two local lemmas at a regular photon `y` (a future
half-leaf that accumulates at `y` converges to it; a past one does not accumulate there) use one fact:

> *(sink)* for every `V ∈ 𝓝 x`, every regular de Sitter point `q` near `x` has a future half-leaf contained
> in `V` which converges to a point `z ∈ V` outside `A.regDeSitter`.

If `x` is in the closure of the future half-leaf of `p`, some such `q` is on it, the half-leaf converges to
`z`, its closure adds only `z`, so `x = z`. If `x` is in the closure of a past half-leaf of `p`, take
`V = {p}ᶜ`: `p` would be on a half-leaf contained in `V`. The proof is that of the strict
lemmas. The property holds at three kinds of points; the past is dual.

| point | why | `z` |
|---|---|---|
| type `.btzFuture` | the spiral: the gauge `B(ŷ, p̂)` decreases to `1` along every leaf | `x` |
| light-like at `∂ℍ²₊`, degree `≥ 1` | the arc `[σ + s n]` stays near `p` and turns by less than a half-turn around it, so it lifts to `𝔢(L)` | `x` or a regular photon |
| `.extremeBTZ true` | the light-like gauge `B(ŷ, p)`, invariant by `Γ_p` as `p` is fixed, decreases to `0` at a finite parameter; it bounds the height, since `B(p, w)` has a positive minimum on a period | `x` |

In the third line, `β(y)² = sin t · B(p,w)² / (2 cos t B(p,w) + sin t Q(w))` for `y = [cos t p + sin t w]`.
Nothing uses the sign of the light-like point: OQ-179 does not matter. For a region whose singular points
are all BTZ-like this gives the corollary (T-bbs-leaf-ends-no-tachyon), hence (I3) for such regions.

**§ 2. Through a space-like point of degree 2 [r].** *Correction of N63 § 4.* « What is left of
`bbscor:Lclosed` is local » is wrong when `T` has such points, and N63 § 1's « Positivity is needed only to
have (I2) » is wrong for the same reason: (I3) uses it too, or an extended notion of closed causal curve.

*The obstruction.* Continue the leaves through the tachyons, as l.2027–2028. The proof of N63 § 4 then has
one more case: the return is exactly `w = z′`, a closed leaf through a singular point `x`. That is not a
closed causal curve of record (OQ-139 (a)), and it need not have one near it. Let `h` be the return map on a
`(−ε)`-arc through a point `y₀` of such a leaf. `h(v) ≤ v` gives a closed causal curve, so without one
`h(v) > v` for `v ≠ y₀` near `y₀`: the cycle attracts from the past side and repels on the future side. Then
leaves spiral to it, and their limit set is neither empty nor a BTZ-like singularity.

*It occurs.* In `D_I = W/⟨B_ζ⟩`, with the label `z` of the cut leaf `{z₁ = 1}`, the return map is
`z ↦ e^{−ζ} z`. Put a tachyon at the point `z = 0`, on the attracting closed leaf, by cutting along the
future half-leaf from it; the gluing fixes the labels `0` and `1`. The new return map is unchanged for
`z ∈ ]0, 1[`, which is the past of `z = 0`, and is `m e^{−ζ} z / (1 + (m − 1) e^{−ζ} z)` in its future. For
`m ≥ e^ζ` its only fixed point is `z = 0`, and it moves every other point where it is defined to the future.
(By hand: the other fixed point of the Möbius map is `(m − e^ζ)/(m − 1)`, in `[0, 1[`. Checked numerically
at `ζ = 1` for `m = 1.01 e` and `5`; for `m = 0.99 e` it fails near `0`.) The same surgery in `D_J` should
give a closed causal surface; that no closed causal curve exists there is argued, not proved.

*Why it is not a counterexample in the convention of record.* The deviation is to the future: the tachyon is
negative of record, and `IsPositive` read literally. A record-positive one deviates to the past
(l.2142–2144), so the multipliers satisfy `μ₊ < μ₋`, while the absence of closed causal curves needs
`μ₋ ≤ 1 ≤ μ₊`. So:

| hypothesis on `T`, no closed causal curve of record | the corollary with tachyons |
|---|---|
| positive in the convention of record | holds (expected; T-bbs-tachyon-cycle-positive) |
| no leaf closed through a tachyon either (l.1032–1033 read on `Σ`) | holds (expected; T-bbs-leaf-ends-general) |
| neither | fails on the surface above (T-bbs-lclosed-tachyon-cycle) |

This agrees with l.2022–2024, and adds a passage to the evidence of OQ-179: under the literal reading, with
curves that avoid the singular points, `bbscor:Lclosed` is false as `bbsprop:hyphyp` is. Not to be reported
as a fact before it is compiled.

*Steps.* The flow box at the apex (T-bbs-apex-flow-box, ready): two coordinates, one constant along each
foliation, both increasing to the future. It gives the passage beside `x`: from `(a, 0)` to `(a′, b)`,
`b > 0`, by a regular causal chain. With it the recurrence proof gives: closed causal curve, or closed leaf
through a tachyon (T-bbs-leaf-trapped-extended).

**§ 3. The shapes (I1) without the index formula [r].** N63 § 4 kept the regions with a BTZ-like point as
« the true remainder ». They are not harder. Remove from `T` its BTZ-like points; what remains, `T°`, is
connected. Being a leaf whose past end is `e`, for a circle `e = Z`, an extreme point or a `.btzPast` point,
is an open condition by the sink property, so there is one past end for all of `T°`, and one future end.

- `e` a circle: the leaves are in bijection with its points, also at a light-like point of degree 2.
- `e` an isolated point: the leaves are in bijection with the closed curve `{gauge = c}` around it, which
  each leaf crosses once, the gauge being strictly monotone.

So `T°` is foliated by oriented lines with leaf space a circle, hence `T° ≃ₜ Circle × ℝ`
(T-bbs-line-foliation, ready, pure topology), and each BTZ-like point fills one end: no such point, an
annulus; one, a disc; two, the sphere, one past and one future. That is `DSShapes`, with (I3) as its input and
not the other way round. DEC-215's two cited theorems, Poincaré–Bendixson and Poincaré–Hopf, would both be
unnecessary. With tachyons the same holds for the continued leaves, the boxes at the apices being those of § 2.

*The topological lemma.* The openness of the order on the fibre product is a hypothesis; on a surface it is
`flow_near`. The function increasing along the leaves is a sum of the ramps of countably many boxes, cut off
by functions of the leaf. No complete flow is needed.

**§ 4. (I2) in the convention of record [r].** What holds of `bbsprop:hyphyp` without any convention: the
case where `closure T` has no singular point. Let `Z` be the past circle, `D : ℝ → ℝ` its developing map,
lifted. Follow the `ε`-leaf from `e(a)`; the `(−ε)`-leaves that cross it start on `Z` too, at `e(b)`, and
their label `D(b)` runs over a whole turn, because the `ε`-leaf is a whole leaf of `dS²` (l.2108–2109). So
`D` is onto, and `Z` is not of degree `0` (T-bbs-ds-annulus-full-turn). If `H̄` is not a disc,
`bbsprop:hypdegree0` says that it is. No regularisation, no return map, no quotient `W/⟨γ₀⟩`. In the regular
torus `D` is not onto, and closed causal curves exist: the hypothesis is used.

Positivity enters `bbsprop:hyphyp` at three places: the cone angles in `bbsprop:hypdegree0` (the time-like
clause, the same in both conventions), the light-like points on `C`, where the two structures of
l.1923–1926 differ by parabolics, and the tachyons in `T`. The last two are planned in the convention of
record only, once the regular case is in; no target yet.

*`bbsprop:hypdegree0`* has nothing in the hub (T-bbs-hypdegree0, planner). Only « of degree `0` » is used. If
that is proved when `H`, and not `H̄`, is not a disc, then in case (1) of `bbsthm:thierry` a cusp in `H̄` is
impossible, and the printed case (1) (l.2181–2182) follows, not only the one for `H̄`.

*What separates the hub from `bbsthm:thierry`, in the order of work.*

| step | targets | convention |
|---|---|---|
| (I3), no tachyon | the three sinks (ready), T-bbs-leaf-ends-no-tachyon | none |
| (I1), no tachyon | T-bbs-line-foliation (ready), T-bbs-ds-region-annulus, T-bbs-ds-region-shapes | none |
| (I3) and (I1), tachyons | T-bbs-apex-flow-box (ready), T-bbs-leaf-trapped-extended, T-bbs-tachyon-cycle-positive, T-bbs-leaf-ends-general | of record |
| (I2), `closure T` regular | T-bbs-ds-annulus-full-turn, T-bbs-hypdegree0 | cone angles only |
| (I2), in general | not planned | of record |

**§ 5. The other targets [r].** *`bbsrem:pospos`.* T-bbs-pospos-general is split in three. Part (3), the
model for every hyperbolic `γ₀`, is small and also serves the printed proof of `bbsprop:hyphyp`; parts (1) and
(2) transport known facts by `Θ` and by the involution. None adds a fact; each is worth a dispatch only when
nothing on `bbsthm:thierry` is ready. After them the row waits on the author only.

*AdS.* T-bbs-ads-tachyon-space is ready. The singular structure of `ℬ` for the general data is transported in
one step, by `carry` along `Normal.spaceHomeo`; what has to be proved is that it does not depend on the
normal form. The source for T-bbs-ads-btz-metric is Phys. Rev. Lett. 69 (1992) 1849, arXiv:hep-th/9204099.

**§ 6. Choices for the master or the author.** None for the six ready targets.
- **(a)** For T-bbs-ads-tachyon-singular and T-bbs-ads-general-btz, a delegated row extending DEC-280 (a),
  DEC-315 and DEC-317: *the space of the tachyon spacetime (l.1220–1223) is the quotient of the closure of `D`
  in `ũAdS₃` by `p ∼ γ₀ p` on `P₁`; its singular AdS structure of record has singular set `c ∪ c₊` and, off
  it, the charts of the glued `D` (`GX.adsTachyonD`) carried by the homeomorphism of the regular parts; the
  types of the points of `c` and `c₊` are read on their links, and both conventions of sign are stated. For
  the general data of `GX.AdSBTZData` the structure of record on `ℬ` is the one whose singular set is
  `c ∪ c₊` and for which the class map of `E` is locally an isomorphism.* Grounds: definitional, and one
  construction for `W` and `D`.
- **(b)** For T-bbs-leaf-ends-general, a delegated row: *two notions are defined, the closed causal curves of
  the regular part (OQ-139 (a), of record) and the closed leaves continued through space-like points of degree
  2 (l.2027–2028). `bbscor:Lclosed` is proved with « no curve of either kind », and separately, for
  `IsPositiveGlue`, with the first alone.* Ground: a conceptual distinction. It can wait for the two targets
  before it.
- **For the author, once T-bbs-lclosed-tachyon-cycle is compiled:** whether « CCC » at l.2044 includes a
  closed leaf through a tachyon. Not to be asked before.

### What would settle this entry

- **§ 1:** the three files compiled. *Refuted* by a point of one of the three kinds near which a future
  half-leaf leaves a small neighbourhood.
- **§ 2:** `HSLeafExtended.lean` compiled, and the surface of T-bbs-lclosed-tachyon-cycle. The obstruction is
  *refuted* if that surface has a closed causal curve for every `m ≥ e^ζ`.
- **§ 3:** `LineFoliation.lean`, then `HSRegionShapes.lean`. *Refuted* by a de Sitter region of a compact
  causal singular HS-surface, without tachyon, that is none of the three shapes.
- **§ 4:** `HSAnnulusFullTurn.lean` compiled. *Refuted* by a region without singular point in its closure and
  without closed causal curve whose past circle has degree `0`.

## N65 (2026-12-23) — after `HSAnnulusFullTurn`, `HSRegionShapes` and `AdSTachyonLine`: `bbsprop:hypdegree0` has a proof without shortest loops, without a metric on `H` and without a cited theorem, by the geodesics that end at one photon and by re-charting `H` at its cone points one at a time; it is split in five, three of them ready; the annulus without singularity on which the printed proof rests does not exist for some `H`, though the proposition holds there; `bbsthm:thierry` for a surface without tachyon then needs the circles through a light-like point, whose two `ℝP¹`-structures are planned; the two light-like lines of l.1429 should have one sign, like the space-like ones

*The planner's entry (plan of 2026-12-23, BBS, fifty-eighth). Ready: T-bbs-hyp-complete, T-bbs-hyp-exp-disc,
T-bbs-cone-recut, T-bbs-ds-side-structure (new), T-bbs-ads-general-btz, T-bbs-ads-tachyon-singular; for the
master T-bbs-curation-debts. **[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the
source dropped); **[l]** names a strict declaration of lean-gx at the hub's `HEAD` 410dd0fd. **[r]** is the
planner's reasoning; nothing here is compiled. OQ-175, OQ-176, OQ-179, OQ-187 and the sign of l.2168–2169 are
untouched. No earlier entry is edited; § 5 completes N64 § 4, § 6 corrects a remark made after N64 § 3.*

### Sources

- [p] l.1941–1943: « Let $\bar{H}$ be the open domain in $\Sigma$ comprising $H$ and all cuspidal singularities
  contained in the closure of $H$. Assume that $\bar{H}$ is not homeomorphic to the disk. Then, as a
  $\R\PP^1$-circle defined by the hyperbolic side, the circle $C$ is hyperbolic of degree 0. »
- [p] l.1947–1949: « The proposition will be proved if we find an annulus in $H$ bounded by $C$ and a simple
  closed geodesic in $H$ containing no singularity. »
- [p] l.2005–2007: « On the other hand, there is $\alpha>0$ such that any essential loop in $A'(R+\epsilon)$
  contained in the $\alpha$-neighborhood of $c(R+\epsilon)$ has length $\geq l(R+\epsilon) > l(R)$. It follows
  that $c_\epsilon$ is disjoint from $c(R+\epsilon)$, and thus, is actually a geodesic loop. »
- [p] l.1923–1926: « If $C$ contains no light-like singularity, the $\R\PP^1$-structures from the hyperbolic and
  de Sitter sides coincide. But it is not necessarily true if $C$ contains light-like singularities. Actually,
  the holonomy from one side is obtained by composing the holonomy from the other side by parabolic elements,
  one for each light-like singularity in $C$. »
- [p] l.2077–2079, of the de Sitter side: « we can glue the two copies of $L_{x}$ in the boundary of $T^\ast$ by
  an isometry fixing their common point $x$. For the appropriate choice of this glueing map, we obtain a new
  $\dS^2$-spacetime where $x$ has been replaced by a regular point »
- [p] l.1425–1429: « Glue the boundaries $P_1$ and $P_2$ of the component $D$ of
  $\uAdS_3 \setminus (P_1 \cup P_2)$ containing the future of $c$ by an isometry of $\uAdS_3$ fixing every point
  in $c$ (and in $c_+$) […] The line $c$ is called \textit{positive,} and $c_+$ is \textit{negative.} »
- [l] `GX.RegionShapes.thierry_of_hyphyp`, `GX.AnnulusFullTurn.not_degreeZero_of_adjacent`, `CircleOfDegreeZero`,
  `circleOfDegreeZero_iff`, `isDev_iff`, `GX.AnnulusSides.dsRegion_other_boundary_component`,
  `GX.GammaLinkCircle.IsWedgeLink.lightlike`.

### Outcome

**§ 1. What the printed proof uses, and a step of it that fails [r].** It uses: lengths of absolutely continuous
loops; Ascoli and semi-continuity (l.1959); free homotopy classes; the annulus bounded by two disjoint simple
closed curves (l.1966–1970); no closed hyperbolic annulus between two geodesics (Gauss–Bonnet, or the holonomy).
No uniformization, no convex core. Mathlib and the hub have none of the first three for a surface with cone
points.

*The annulus of l.1947–1949 does not always exist.* Let `H` be the complete hyperbolic annulus with core geodesic
`c₀` of length `l₀`, with one cone point `X` of angle `2π − ε` at distance `d > 0` from `c₀`, on the side of `C`.
The geodesic loop at `X` has on the side of `c₀` the angle `α < π`, `cot(α/2) = sinh d · tanh(l₀/2)`. An annulus
bounded by `C` and a closed geodesic `c` of `H`, without singularity, would make `c` enclose `c₀` and `X` (`c` cannot cross `c₀`:
one of the two bigons would have no singularity). By
Gauss–Bonnet the annulus between `c₀` and `c` has area `ε`; it contains the one between `c₀` and the loop at `X`,
of area `π − α`. So `ε ≥ π − α`: for `0 < ε < π − α` there is none. Checked numerically at `l₀ = 2`, `d = 1`
(`π − α = 83.66°`): the axis of the holonomy of `C` leaves `X` on the side of `C` for `ε = 10°, …, 83°` and on the
other side from `84°` on. The trace stays `> 2` for all tested `ε`, up to `200°`: **the proposition is not
contradicted**, only the step. The step that fails is l.2006–2007: `c_ε` can follow the obstacle `c(R + ε)` for a
while and leave it near `X`; it is not contained in the `α`-neighbourhood and not disjoint from `c(R + ε)`.
Not to be reported as a fact before T-bbs-hypdegree0-printed-step is compiled.

**§ 2. A proof of « of degree 0 » [r].** Data: `A` a singular HS-surface on `M` (Hausdorff, not assumed compact),
`H` a hyperbolic region of sign `b` **with compact closure**, every singular point of `H` of cone angle `≤ 2π`
(both `IsPositive` and `IsPositiveGlue` give it: `< 2π`, or `= 2π` when the link is regular), `Z ⊆ closure H` a
circle of photons. A *hyperbolic-side pair* `(E, D)` for `Z`: `E : ℝ → Z` a periodic covering, `D : ℝ → ℝ`
continuous, and near each `a` a map `k` from a neighbourhood of `D(a) ∈ ∂ℍ²_b` in the closed disc `closure ℍ²_b`
to `H ∪ Z`, injective, an HS-map inside, with `k(D(a′)) = E(a′)`. If `Z` has no singular point this is a
developing pair (`isDev_iff`). It exists too at a light-like point, where it is the structure « from the hyperbolic
side » of l.1898–1905. An *HS-map* `j` from an open set of `HS²` to `M` is a continuous map to the regular part that
the charts of `A` read, near each point, as an element of `SO₀(1,2)`.

> **Theorem.** If `D` is onto, `H` is an open disc, `frontier H = Z`, and `H̄ = H`.

So if `H̄` is not a disc, or if `H` is not a disc, or if `closure H` contains a cusp or a second circle, `D` is not
onto: `Z` is of degree `0`. The form for `H` and not only for `H̄` is what N64 § 4 wished for case (1).

*Step 0, completeness* (T-bbs-hyp-complete). Let `c : [0,1] → ℍ²_b` be continuous and `ℓ : [0,1[ → H ∖ 𝒮` be read by
the charts as `G • c`, `G ∈ SO₀(1,2)` locally constant. Then `ℓ` converges at `1`, to a point of `H`. *Proof.* `ℓ`
accumulates at some `y ∈ closure H`. The hyperbolic oscillation of `c` on `[t, 1[` tends to `0`, and is bounded by
`1` near `1`. If `y` is regular, or a cone point (the distance to the apex changes by at most the oscillation), `ℓ`
converges to `y ∈ H`. If `y` is a photon: at distance `≤ 1` from a sequence of `ℍ²` that tends to `p ∈ ∂ℍ²` one still
tends to `p`; at a cusp use instead the gauge `β_p(σ) = |B(σ, p)|/√(−Q(σ))`, invariant by `Γ_p`, which changes by a
factor at most `e^{±1}` and bounds the height, the directions of a period being compact in the time-like side. So `ℓ`
stays near `y`, converges to it, and there `G` is constant up to `Γ_p`: `G • c(t) → p`, although `c(1) ∈ ℍ²`.

*Step 1, the first cone point* (T-bbs-hyp-first-cone). Fix a regular photon `z = E(a) ∈ Z` and a chart `e` at `z`,
`p = e(z)`. For `c ∈ ]0, ∞]` let `B_c = {σ ∈ ℍ²_b : β_p(σ) < c}`. For small `c`, `e⁻¹` is defined near `p` and,
continued along the geodesics ending at `p`, gives an HS-map `j : B_c → H ∖ 𝒮`: outside a neighbourhood of `p` the
horocycle is compact. Take the largest `c`. By step 0 each boundary point `σ` of `B_c` has a limit `lim j` in `H`; if
all are regular, `j` extends beyond, again by compactness away from `p`. So either `c = ∞`, or some `X` with
`β_p(X) = c` has `lim_X j = x ∈ H ∩ 𝒮`.

> In the second case `j` is injective on the geodesic `[X, p[`.

If `j(P₁) = j(P₂)` with `β_p(P₁) < β_p(P₂)`, some `g ∈ SO₀(1,2)` has `g P₂ = P₁` and `j ∘ g = j` near `P₂`. The segment
`[P₂, X]` has length `r = log(c/β_p(P₂))`, so on `g[P₂, X]`, `β_p ≤ e^r β_p(P₁) < c`: it lies in `B_c`, and `j ∘ g = j`
along `[P₂, X[`. At `X`, `j(gX) = x`: but `j(B_c)` is regular. No surgery and no shortest path is used, only « first ».
By compactness (`Set.InjOn.exists_mem_nhdsSet`) `j` is then injective on a thin closed sector at `X` around `[X, p]`,
continued a little beyond `∂ℍ²_b`.

*Step 2, no cone point* (T-bbs-hyp-exp-disc). Suppose `c = ∞`, and `D` onto. Let `u` run over `∂ℍ²_b ∖ {p}` from the
side of `D(a)⁺`, `u = D(s)`. The set of the `s` for which `j ∪ (D(s) ↦ E(s))` is continuous at `D(s)` and agrees there with
the map `k` at `s` is open; it is closed, because at a limit `s*` the map `k` at `s*` and `j` agree on an arc of
the circle, so on a half-disc. As `D` is onto, `u` reaches `p` from the other side, at some `s = a′` with
`|D(a′) − D(a)| = 1` and `E(a′) = E(a)`. So `j` extends to `J : closure ℍ²_b → H ∪ Z`, continuous, with
`J(∂ℍ²_b) = Z`. Its image is compact, so `j(ℍ²_b) = J(closure ℍ²_b) ∩ H` is closed in `H`; it is open; so it is `H`, and
`frontier H = Z`. *`J` is injective on `ℍ²_b`:* if `j(P₁) = j(P₂)`, some `g ∈ SO₀(1,2)` has `g P₁ = P₂`, `j ∘ g = j`
near `P₁`, hence everywhere. `g` has a fixed point `w` in the closed disc, by the classification
(`trichotomy`, `GX/BBS/RP1Circles.lean`); `J ∘ g = J` and `J` is injective near `w`; so `g = 1` near `w`, so `g = 1`. Hence
`H ≃ ℍ²_b`. Completeness is not used here, nor covering theory, nor Brouwer.

*Step 3, removing a cone point* (T-bbs-cone-recut, T-bbs-cone-recut-circle). Suppose step 1 stops at `x`, of angle
`θ ≤ 2π`. This is l.2077–2079 on the hyperbolic side, but **without cutting the space**. Let `S` be the thin sector at `X`
around `[X, p]`, of angle `α < θ`, seen in `Σ` by `j`. In polar coordinates at `X`, let `h` be a homeomorphism from the arc
`[0, α]` onto `[0, α + 2π − θ]`, the identity near `0` and the translation by `2π − θ` near `α`. Keep the charts off
`j(S)`; on `j(S)` replace `j⁻¹` by `(r, φ) ↦ (r, h(φ))`. Near the two sides nothing has changed but a rotation about
`X`; around `x` the total angle is `θ + (2π − θ) = 2π`, so `x` is regular. The stretching preserves the distance to `X`, so
also `ℍ²_±`, `∂ℍ²_±` and `dS²`: it is defined on the lune of `HS²`, a little beyond `∂ℍ²_b`. Where the sector is
truncated, in `dS²(Σ)`, a compact arc `K` is removed from `M`. The result is a singular HS-surface on the open set
`M ∖ K ⊇ closure H`, with the same `H`, the same photons there, and one cone point less.

*The circle.* Take `D` increasing. The new pair is `(E, D′)`, with `D′ = D` on one side of the sector and `D′ = ρ ∘ D` on
the other, `ρ ∈ G̃` the lift of the rotation of angle `2π − θ` about `X` with `ρ(y) ≥ y`. If `D(s + 1) = f(D(s))`,
then `D′(s + 1) = f′(D′(s))` with **`f′ = ρ ∘ f ≥ f`**. So `D` onto (that is `f(y) > y` for all `y`) gives `D′` onto.

*End.* `H ∩ 𝒮` is finite. After as many steps, step 1 finds no cone point and step 2 applies. `H`, `closure H` and
`Z` have not changed as sets. ∎

*Checks.* On `HS²`, trivial. On the regular HS-torus `D` is not onto. On the suspension of an elliptic circle one step
gives `HS²`. On a disc with two cone points of angle `< π` far apart, `H` is a disc and `Z` can have degree `0`: the
converse is false and not claimed. With one cone angle `> 2π`, `ρ(y) < y` and the proof stops, as it should. An independent
check in `G̃`: with canonical lifts, `f_Z` is conjugate to `δ ∏ (c_j δ⁻¹) ∏ (f_i⁻¹ δ⁻¹) ∏ ([A, B]~ δ⁻²)`, and each other
end or handle gives a point with `f_Z(y) ≤ y`; this needs a presentation of `π₁(H)`, which the hub does not have.

**§ 3. « Hyperbolic » and not only « of degree 0 » [r].** Not needed by `bbsprop:hyphyp`. If `f` is parabolic with a fixed
point, `f(y) ≥ y`. If `H` has a cone point of angle `< 2π`, one re-charting gives `f′(y) > y`, `D′` onto, and `H` is a disc.
If not, `j` is defined on `ℍ²_b` and `H` is `ℍ²/⟨f⟩`, a disc with a cusp removed: `H̄` is a disc
(T-bbs-hypdegree0-hyperbolic). This is the only place where `H̄` differs from `H`.

**§ 4. The split.** « HS-map » and « hyperbolic-side pair » are defined in full in each title, so the three ready targets do
not depend on one another; the master keeps one copy at graduation.

| target | status | refuted by |
|---|---|---|
| T-bbs-hyp-complete (step 0) | ready | a photon in `closure H` reached along a curve of `ℍ²` of finite length |
| T-bbs-hyp-exp-disc (step 2) | ready | `D` onto and `j` on all of `ℍ²_b`, with `H` not a disc |
| T-bbs-cone-recut (step 3, the structure) | ready | a chart change across a side of the sector outside `SO₀(1,2)` |
| T-bbs-hyp-first-cone (step 1) | planned | a first cone point whose geodesic to `z` crosses itself |
| T-bbs-cone-recut-circle (step 3, `f′ ≥ f`) | planned | a sector with `f′(y) < f(y)` for some `y` |
| T-bbs-hypdegree0 (the theorem) | planned | an `H` that is not a disc beside a circle with `D` onto |

No classical theorem has to be cited, so no ruling is needed. For « `Z` homeomorphic to the circle » DEC-295 stays.

**§ 5. What is left of (I2) [r].** `thierry_of_hyphyp` needs `HyphypHolds A`, for `Σ` compact, without closed causal curve,
no photon of degree `≥ 4`, singular points in `dS²(Σ)` BTZ-like. Let `T` be adjacent to `H` along `C`. By
`GX.RegionShapes.dsShapes`, `T` is a disc with one BTZ-like point, and the conclusion holds; or an annulus without
singular point inside. By `dsRegion_other_boundary_component` its other end is one extreme BTZ-like point, and the conclusion
holds; or a second circle `C′`. **Only the last case needs an argument**: neither a BTZ-like nor an extreme end does. There are
two sub-cases.

1. *No singular photon on `C ∪ C′`.* Then `closure T ∩ 𝒮 = ∅`; `not_degreeZero_of_adjacent` and § 2 make `H` a disc.
   With no singular point on any circle of photons, this proves (I2) with cone angles `≤ 2π` as the only positivity
   (T-bbs-hyphyp-regular-circles).
2. *A light-like point on `C` or `C′`.* `not_degreeZero_of_adjacent` is not enough. On `C′` only, its proof needs one change:
   the far end of the leaf is a light-like photon. On `C`, the two structures of l.1923–1926 differ. The positivity
   needed is that of the convention of record.

For case 2: the pair `(E, D_S)` from the de Sitter side (T-bbs-ds-side-structure, ready: l.1907–1922 and l.1923); its `D_S` is
onto when `T` lies between two circles (T-bbs-ds-side-full-turn, no convention); and the comparison. At a light-like point the
link has holonomy `δ² g`, `g` parabolic; read from the two sides, the arcs of `C` before the point differ by `g`. For
`IsPositiveGlue`, `g y ≤ y` on the directions; then `g` moves the arc before the point *towards* it, and the turn seen from
the de Sitter side is the smaller one: `f_S ≤ f_H`. So `D_S` onto gives `D_H` onto (T-bbs-lightlike-two-sides), and § 2,
stated for hyperbolic-side pairs, gives a disc. This agrees with `S̄₂`, which is not `IsPositiveGlue` and where (I2) fails.
After T-bbs-hyphyp-no-tachyon, `bbsthm:thierry` holds for every closed causal surface of the class that is `IsPositiveGlue`,
given `CompactOneManifoldInput`. What is left after that is the tachyons.

**§ 6. Regions with a space-like point of degree 2 [r].**
- *T-bbs-tachyon-cycle-positive* is an assembly of two pieces. **T-bbs-cycle-return**: the return map `h` on a
  `(−ε)`-arc through a regular point of the cycle, increasing, with `h(v) ≤ v` for some `v ≠ 0` giving a closed causal curve.
  **T-bbs-tachyon-passage**: at one apex, the passages beside it on the two sides are the restrictions of two elements of
  `SO₀(1,2)`, which differ by a hyperbolic element fixing the label of the leaf; its multiplier is `< 1` exactly for the
  positive tachyons of record. Both have closer size.
- *T-bbs-leaf-ends-general* is one dispatch. It does not need the previous one: its hypothesis is « no closed extended leaf ».
  That dependency is removed.
- *(I1).* The evidence of T-bbs-leaf-ends-general says that no target gives (I1) there, and that the route of
  `HSRegionShapes` does not extend. The second is right for the gauge continued along the leaves. The route of N64 § 3
  does apply: near an isolated end the leaves cross once a closed curve `{ht = const}`, so the leaf space is a circle at
  every end, and the flow boxes at the apices replace the charts. It gives also the third shape, the sphere with two
  BTZ-like points, which the double of the kite has. Planned: T-bbs-ds-shapes-tachyon.
- *T-bbs-lclosed-tachyon-cycle* stays research: a closed causal surface has to be built, and nothing cheaper was found.

**§ 7. AdS [r].** T-bbs-ads-general-btz and T-bbs-ads-tachyon-singular agree with the strict files; DEC-320 (b) asks one
clause more of the first, and its title now has it.
*The light-like lines.* Let `c = {p₀ + s v}`, `v` light-like. The isometries fixing `c` pointwise are the parabolics `U_s`.
The time-like planes containing `c` are the `Q_a = (w + a v)^⊥`, `a ∈ ℝ`, and `U_s Q_a = Q_{a+s}` for a suitable sign. The
future of `c` is, near `c`, the half-space `B(x, v) < 0`; it is the disjoint union of the half-planes `P_a ⊆ Q_a`. So `P₁`,
`P₂` lie in the future of `c`, and **no component of the complement contains the future of `c`**; « containing the future of
`c` » (l.1425–1426) may be meant for the future of `c₊`, as at l.1219–1220. The isometry over `−1` carries `c` to `c₊` and
commutes with `U_s`: at `c₊` too a wedge is removed, in its past, and no direction of it is fixed by `U_s`. By
`IsWedgeLink.lightlike` both links are `IsPositiveGlue` and not `IsPositive`. So l.1429 meets the finding of OQ-187. No
question before the computation is compiled. Split: T-bbs-ads-photon-data (planes, `c₊`, components), then
T-bbs-ads-photon-lines (the two links).

**§ 8. Choices for the master or the author.** None for the six ready targets.
- **(a)** Before any mark on `bbsprop:hypdegree0`, a delegated row: *the two `ℝP¹`-structures of a circle of photons (l.1895–1926)
  are both defined, by developing pairs read on the hyperbolic side and on the de Sitter side; on a circle without singular
  point both are the structure of `GX.IsPhotonCircle.rp1ChartedSpace`; `bbsprop:hypdegree0` is stated for the hyperbolic side
  (l.1943), light-like points on `C` allowed, with cone angles `≤ 2π` as its only positivity.* Ground: a conceptual
  distinction, and the most inclusive form.
- **(b)** N64 § 6 (b) is still to be taken before `bbscor:Lclosed` is marked.
- **For the author, once compiled:** the step of § 1 (l.1947–1949, l.2005–2007).

### What would settle this entry

- **§ 2:** the six files of § 4 compiled. *Refuted* by a hyperbolic region with compact closure and cone angles `≤ 2π`, not a
  disc, one circle of which has a developing map onto `ℝP̃¹`.
- **§ 1:** the annulus with one cone point, `l₀ = 2`, `d = 1`, `ε = 20°`. *Refuted* by a closed geodesic of it enclosing both
  `c₀` and `X`.
- **§ 5:** T-bbs-lightlike-two-sides compiled. *Refuted* by a light-like point, positive in the convention of record, for
  which `f_H(y) < f_S(y)` for some `y`.
- **§ 6:** *refuted* by a de Sitter region of a compact surface without closed causal curve and without closed extended
  leaf, with BTZ-like points and space-like points of degree 2 only, that is none of the three shapes.
- **§ 7:** the links of T-bbs-ads-photon-lines.

## N66 (2026-12-23) — after `HSHyphypNoTachyon` and `HSHypDegreeHyperbolic`: `bbsprop:hypdegree0` closes now, the pair beside any de Sitter region being local at the circle; `bbsprop:hyphyp` with tachyons has a direct proof along one leaf, without regularisation, and this is where the positivity of the tachyons of `T` is used; in the convention of record no printed statement of § 5 looks false; two rows of § 6 are released by joining two curves at a singular line; the quotient `E/⟨γ₀⟩` compared with the text of [BTZ]

*The planner's entry (plan of 2026-12-23, BBS, fifty-ninth). No target is set `ready` here: § 8 lists those whose dependencies are done.
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex` (line breaks of the source dropped). **[l]** is in the strict library of lean-gx at
the hub's `HEAD` a3809b34; **[r]** is argued by hand; **[c]** is conjectured. OQ-175, OQ-176, OQ-179 and OQ-187 are untouched. No earlier
entry is edited; § 3 completes N65 § 6, § 4 corrects one sentence of it.*

### Sources

- [p] l.1941–1943: « Assume that $\bar{H}$ is not homeomorphic to the disk. Then, as a $\R\PP^1$-circle defined by the hyperbolic side, the
  circle $C$ is hyperbolic of degree 0. »
- [p] l.2026–2028: « Since we assume that $\Sigma$ is causal, space-like singularities have degree $2$, and these foliations extend
  continuously on sigularities (but not differentially) as regular oriented foliations. »
- [p] l.2142–2145: « since all light-like singularities and tachyons in $T \cup C$ are positive, \textit{the deviation of $f$ with respect to
  $f'$ is in the past direction,} \textit{i.e.} for every $x$ in $L_{1} \approx L'_{1}$ we have $f(x) \leq f'(x)$ »
- [p] l.2451: « A space-like surface $S$ is a Cauchy surface if it is acausal and intersects every inextendible causal curve in $M$. »
- [p] l.1382–1384: « the regular part of $\mathcal{B}$ is isometric to the quotient $E/\langle\gamma_{0}\rangle$. This quotient is precisely a
  \textit{static BTZ black-hole} as first introduced by Ban{\~a}dos, Teitelboim and Zanelli in \cite{BTZ} »
- M. Bañados, C. Teitelboim, J. Zanelli, *The Black Hole in Three Dimensional Spacetime*, arXiv:hep-th/9204099v3, read in the PDF
  (sha256 `3540c7ea…9fe7`), text layer; **not archived in the hub** (this run may not write there). Formula (2):
  « ds² = −N² dt² + N⁻² dr² + r² (N^φ dt + dφ)² », « N²(r) = −M + r²/l² + J²/4r² », « N^φ(r) = −J/2r² », « with −∞ < t < ∞, 0 < r < ∞ and
  0 ≤ φ ≤ 2π ». PDF p. 9–10: « the discrete subgroup is generated by one element, the exponential of a particular Killing vector. In terms of
  the embedding −u² − v² + x² + y² = −l² », « ξ = (r₊/l)(x ∂/∂u + u ∂/∂x) − (r₋/l)(y ∂/∂v + v ∂/∂y) », « The whole of the black hole geometry
  is the region where ξ is spacelike. This region is incomplete. Its boundaries are the surfaces ξ² = 0 which correspond to r = 0 in the
  metric (2). » (The formulas are transcribed from the layout of the PDF; the words are verbatim.)

### Outcome

**§ 1. The hyperbolic side needs nothing of `T`.** The question: is « BTZ-like » in `GX.LightlikeSides.TwoSides` used for the existence of a
hyperbolic-side pair? No; only the route carries it.
- [l] `TwoSides.localSides` uses of its hypotheses the bound on the degrees, `component_sides` and `LeafEndsNoTachyon.photon_types`, none of
  which speaks of closed causal curves or of the points inside `T`. The first half of `exists_pair_of_local`, which builds `(E, D)`, does not
  use its hypothesis `DeSitterSide.Side`: that serves only the comparison with `D_S`.
- [r] So: *`A` a singular HS-surface on `M`, no photon of degree `≥ 4`, `Z` a component of the non-isolated photons homeomorphic to `Circle`,
  `H ∈ A.hypRegions b` whose closure meets `Z`. Then `Z` has a pair `IsHypSidePair A Z H b E D`.* No compactness, no causality, no
  hypothesis on the singular points of the de Sitter region.
- [r] With `isHyperbolic_of_pair` this gives **every printed clause of `bbsprop:hypdegree0`**: `Σ` closed, connected, causal, positive in
  either convention, `C` a circle of photons in `closure H`, light-like points allowed, `H̄` not a disc; then a pair exists, and the lifted
  holonomy of each has a fixed point and is hyperbolic. Both statements were compiled by the planner in a probe outside the repository, with
  the standard axioms only, by copying the two proofs without the unused hypotheses; nothing is in the library yet.

The condition of DEC-321 (d) for a mark is then met. The row closes (T-bbs-hypdegree0-lightlike).

**§ 2. The same remark on the de Sitter side [r].** `Hyps` of `HSDeSitterSide.lean` asks « no closed causal curve in `T` » and « BTZ-like »
to have the product `T ∖ 𝒮 ≃ₜ Z × ℝ`. A pair `(E, D_S)`, its uniqueness up to `G̃`, `PointCompare` and « `D_S` onto ⇒ `D` onto » (convention of
record) need less: at each `z ∈ Z` the sink property, a development near `z`, one leaf that ends at `z`, and saturation of `T` along leaves.
All four are local at `z` and in the library ([l] `sink_photon`, `exists_isSideDev_apex`, `ends_at_circle_point`, `future_subset`). The leaves are
those of the regular part; that they stop at a tachyon does not matter near `Z`. This is T-bbs-ds-side-tachyon.

**§ 3. `bbsprop:hyphyp` with tachyons, along one leaf [r].** *The route, compared with the printed one.* The printed proof
regularizes every singularity of `T ∪ C` (l.2074–2096), identifies the result with `W/⟨γ₀⟩`, and compares two return maps. It needs a surgery
on surfaces, the invariance of `H ∪ C` under it, a developing map of `T̃′`, and the model. The proof below needs none of them.

*Setting.* `T` is an open annulus between two circles of photons `Z` (say its past end) and `Z′`; the points of `T ∩ 𝒮` are in `S₂`, positive
of record or of trivial holonomy; no closed causal curve and no closed extended leaf in `T`. Then all the extended leaves of both foliations go
from `Z` to `Z′`, and `T ≃ₜ Z × ℝ` for each (T-bbs-ext-leaf-product). `(E, D)` is a pair of `Z` from the de Sitter side, `D` increasing.

*One leaf.* Choose `a` such that the `ε`-leaf `c : ℝ → T` that starts at `E a` avoids `S₂` (all `a` but finitely many modulo `1`). Developed, it
is a whole isotropic line of `dS²`: the `(−ε)`-labels of its points run over `]w − 1, w[`, `w = D a`. Take `ε` for which the label `λ(s)` decreases
from `w` to `w − 1`. The extended `(−ε)`-leaf through `c(s)` starts at `E(β(s))`, `β` continuous and strictly monotone; put `μ(s) = D(β(s))`.
Where that leaf meets no tachyon before `c(s)`, `λ = Γ_s ∘ μ` with `Γ_s ∈ G̃` locally constant, and `Γ = 1` near the past end.

*At a tachyon.* Suppose the leaf through `c(s₀)` passes through a tachyon `x` before `c(s₀)`. Let `v = λ(s₀)`, and `u` the `ε`-label of `x`, read
along that leaf from `c(s₀)`: on a `(−ε)`-line of label `v` the `ε`-labels stay in `]v, v + 1[` and increase to the future, so `u ∈ ]v, w[`. The two passages
beside `x` (T-bbs-tachyon-passage) give `Γ_after = κ ∘ Γ_before`, `κ` hyperbolic with fixed points `v` and `u` modulo `1`, attracting at `v` for a
record-positive tachyon. Hence

> `κ y ≥ y` and `κ y ≤ v` for every `y ∈ [w − 1, v]`, because `[w − 1, v] ⊆ [u − 1, v]`.

*The inequality.* By induction on the tachyons met, `Γ_s y ≥ y` for `w − 1 ≤ y ≤ μ(s)`, so that `μ(s) ≤ λ(s)` or `μ(s) < w − 1`. Therefore
`inf μ ≤ w − 1`: **the turn of `D` along the leaf is at least that of the regular case.** The other foliation gives the other direction. So `D`
is onto, as in `Between.surjective`; with `lightlike_two_sides` the pair from the hyperbolic side is onto, and [l] `isOpenDisk_of_surjective`
makes `H` a disc. Several tachyons on one leaf give a product of such `κ`, all fixing `v`: the same bound.

*Check.* Numerically, 20000 random configurations of 1 to 6 tachyons in this model of labels: turn `≥ 1` in every case for multipliers
`< 1` at `v`, and `< 1` in every case for multipliers `> 1`.

*What the positivity of the tachyons of `T` gives, which was not used so far.* Exactly two things: this inequality, and the absence of closed
extended leaves (§ 4). The first is l.2142–2145 without the regularised surface.

*Is a printed statement false?* **Convention of record:** no [r]; the examples tried are `𝔢(L)` for a space-like circle of degree 2
(two tachyons in `T`, both `H` regular discs), the double of a de Sitter triangle (no `H`, nothing to check) and the sphere with two BTZ-like points (same).
**Literal reading:** `bbsprop:hyphyp` fails already without a tachyon [l] (`GX.HyphypNoTachyon.isPositiveGlue_needed`, on `S̄₂`), as is recorded; the
tachyons add no new finding. With `κ` inverted the inequality is reversed, so this proof gives nothing there.

**§ 4. The closed leaves through a tachyon [r].** *The sign of the passage, computed.* Let `e`, `f` be the future null directions of the `ε`- and
`(−ε)`-leaves at `p`. In the order of a lifted developing map, from the past `ε`-direction to the future one one crosses first the past or first the future
side, according to the orientation; the reading on the other side is multiplied by the factor `g` of `ρ(γ₀) = δ² g`. In the convention of record
(`D s ≤ g⁻¹ (D s)` on `I⁺`, [l] `IsPositiveGlue.spacelike`) `g` moves `I⁺` towards the end met first. In both orientations the result is the same: `G₋⁻¹ G₊`
multiplies `e` by a factor `> 1`, so it contracts the labels near that of the leaf. Points on the future side return nearer: they are deviated to the
past, which is l.2142–2145. The title of T-bbs-tachyon-passage was right.

*Correction of N65 § 6.* « The return map `h` … with `h(v) ≤ v` for some `v ≠ 0` giving a closed causal curve » is true, but useless as stated: its consumer
needs the labels of `h`, which a bare existence loses. T-bbs-cycle-return is now the transport along a chain, with its two elements `G₋`, `G₊` and
their sign; it waits on the passage.

*Conclusion.* If `T` contains no closed causal curve, every return moves to the future on both sides, so the multipliers satisfy `μ₋ ≤ 1 ≤ μ₊`, while a
record-positive chain with one non-trivial holonomy has `μ₊ < μ₋`. T-bbs-tachyon-cycle-positive is restated in the form its consumers use, « `T` has no closed
extended leaf », and has then an instance that exists: the double of a de Sitter triangle, causal and positive of record ([l] `isCausal_double`). The former
instance, a torus with a tachyon, would have had to be built.

*What stays outside.* A point of trivial holonomy declared singular. A closed leaf all of whose points of `S₂` are such is not excluded by positivity, and
[l] `Parabolic.second_alternative` is an example, not compact. In the sense of l.893–915 these points are regular. The hypothesis « no point of
`T ∩ S₂` has trivial holonomy » is therefore the paper's, and is written out. That `bbsprop:hyphyp` holds without it is [c].

**§ 5. The other planned statements, tried on examples [r].**
- *T-bbs-leaf-ends-general*: holds on `HS²` with a declared point, on `𝔢(L)` as above, on the double of a triangle. « No singular point of degree `≥ 4` » is not needed and
  is dropped, as in [l] `LeafEndsNoTachyon.leaf_ends`. Its instance cannot be the double of the kite before § 4 is in: that it has no closed extended leaf is what § 4
  proves. The instance is `HS²` with a declared point ([l] `extRel_hsPt_lt`), then `𝔢(L)`.
- *T-bbs-ds-shapes-tachyon*: the title is right; its route has an error. A leaf need not cross a level `{ht = const}` of a BTZ-like end once: what
  is strictly monotone is the gauge (`B(ŷ, p̂)`, or the light-like one), so the circle of leaves is a level of the gauge (N64 § 3 has it right). The case where one end is a
  circle of photons is split off, T-bbs-ext-leaf-product, because § 3 needs it and not the rest.
- *T-bbs-lclosed-tachyon-cycle*: unchanged, research. Nothing above needs it.
- *Misner points.* Both rows say that causality excludes them « in `𝔢(L)` only ». At a Misner point the curves `s ↦ [p + η û(s)]`, `û` the boosted orbit in `p^⊥`, are
  closed and time-like for every `η > 0`, and tend to the apex with `η`. So every neighbourhood contains a closed causal curve, in any singular HS-surface
  (T-bbs-misner-near). With it, in a causal surface every singular point of `dS²(Σ)` is BTZ-like or in `S₂`.

*What is then left of `bbsthm:thierry` in the convention of record.* Nothing in mathematics but these targets; the cited `CompactOneManifoldInput`; and the author's OQ-176
and OQ-179.

| step | target | after |
|---|---|---|
| `bbsprop:hypdegree0` | T-bbs-hypdegree0-lightlike | — |
| ends of the extended leaves (I3) | T-bbs-leaf-ends-general | — |
| the passage | T-bbs-tachyon-passage | — |
| Misner points | T-bbs-misner-near | — |
| transport along a chain | T-bbs-cycle-return | the passage |
| no closed extended leaf | T-bbs-tachyon-cycle-positive | the transport |
| the pair from the side of `T` | T-bbs-ds-side-tachyon | T-bbs-hypdegree0-lightlike |
| the product over a circle | T-bbs-ext-leaf-product | (I3) |
| the shapes (I1) | T-bbs-ds-shapes-tachyon | the product |
| the full turn | T-bbs-ds-turn-tachyon | the last four but the shapes, the passage |
| `bbsprop:hyphyp` (I2) | T-bbs-hyphyp-tachyon | all the above |
| `bbsthm:thierry` | T-bbs-thierry-tachyon | (I1), (I2), (I3) |

**§ 6. The Cauchy surfaces, and concatenation at a singular line [r].** `IsCurve.concat` excludes a junction `z` on a singular line for one reason: one model must read both
halves. [l] `devTransfer_of_isIso_all` gives that for every link and every `κ`. In one model, for `s₁ < 1/2 < s₂`, the clauses of the two halves give `R q₁ q₀` and `R q₀ q₂`,
`q₀` the developed value of `z`; the clause to prove concerns only pairs one point of which is on the line. Say `γ(s₁)` is. Then `q₁` is near `q₀` by continuity; `q₂` is the value of a chart, which
may be far, but two charts differ by an element of `Γ_p`, which fixes `q₁` and `q₀` ([l] `kLin_lineVal`) and preserves `R`; and one chart value is near `q₀`, a period of directions being
compact. So local transitivity applies. Hence concatenation holds **at every junction**, for every singular κ-structure, and chains are single curves without hypothesis. For
`κ ≤ 0`, without interaction, the printed notion of Cauchy surface is the one of record: a time-like curve with ends on `S` is constant by acausality, and a constant one is excluded by
`KLt` being irreflexive, at a point of a line as at a regular one. At an interaction the curves of record only pass continuously, so a constant curve is time-like there: the hypothesis is used. § 6
of the paper has no interaction (l.2275–2277, « only massive particules and no interaction »). Two rows are released, and the caveat on the six theorems of § 6.5 with them.

**§ 7. AdS [r].**
- *[BTZ].* With `r² = t² − y₂²` and `φ` the rapidity the metric is `−(r² − 1)dτ² + dr²/(r² − 1) + r²dφ²` (checked by computer algebra, inside and outside). The rescaling `r ↦ (ζ/2π) r`,
  `φ ↦ (2π/ζ) φ`, `τ ↦ (2π/ζ) τ` gives formula (2) with `l = 1`, `J = 0`, `M = (ζ/2π)²`. N64 § 5 feared that « precisely » needs a reading. The text of [BTZ] gives it: the whole black
  hole geometry is the region where `ξ` is space-like, modulo `exp ξ`, bounded by `r = 0`. For `r₋ = 0`, `ξ = r₊(x∂_u + u∂_x)`, and `{ξ² > 0} = {u² > x²}` has two components in the
  quadric, one of which is `π(E) = {|y₂| < t}` ([l] `image_adsCover_adsGeodDomain`). So `E/⟨γ₀⟩` is that geometry, and `r = 1` cuts it in **four** regions where (2) holds, two
  exteriors and two interiors, and not three as the planned title had it.
- *The light-like lines.* The data of T-bbs-ads-photon-data were tried numerically: `I⁺(c) ∩ I⁻(c₊)` is the slab between the two null surfaces through `c` and `c₊` (1500 random points, no
  mismatch), and `B(x, v) < 0` on it, so the planes `Q_a` foliate it. The title stands.
- *T-bbs-ads-wedge-chart, T-bbs-s6-stable, T-bbs-s6-causal, T-bbs-s6-cauchy, T-bbs-layer-home*: no change. The two umbrellas are never dispatched; `bbsprop:extension2` and `bbsprop:ghtime` wait on
  T-ett-geroch-engine-strict, which waits on the author since N40, and nothing else in lean-gx can be done before it on them.
- *`bbslem:spacetime_particle_corresponding_singular`.* Every printed clause is in the library without completeness ([l] `isSingularAdSSpacetime_fuchsK`, `fuchsK_isParticleStructure`, `fuchsK_coneAngle`,
  `fuchsK_isSpacelikeC1_level`, `exists_cone_level_graph`, all for any `UnorientedHypConeStructure`): one theorem puts them together (T-bbs-s7-particle-printed).
- *`bbsrem:masspositive`.* Its last sentence reports what [gott] and four other papers show. Nothing is planned: a flat spacetime with two particles and a closed causal curve would be a construction
  of its own, and whether the sentence is in scope is the author's.

**§ 8. Choices.** Rulings proposed for the master (DEC-213), none needed before a target is dispatched, each before a mark:
- **(a)** *BBS `bbsprop:hypdegree0`: the condition of DEC-321 (d) is met by T-bbs-hypdegree0-lightlike; « the hyperbolic region adjacent to `C` » (l.1939) is the hyperbolic region whose closure contains `C`; the
  statement of record is for every hyperbolic-side pair of `C`, together with the existence of one, and holds for « positive » in either convention.* Ground: definitional; the most inclusive form.
- **(b)** *BBS § 5, « singularity » in a de Sitter region: a point of `𝒮` whose link has trivial holonomy (type `.trivialHolonomy 2`) is a regular point declared singular and not a singularity in the sense of
  l.893–915. The rows `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed`, `bbsprop:hyphyp` and `bbsthm:thierry` are stated for surfaces without such a point in `dS²(Σ)`; the forms that allow them, with « no closed extended leaf » as a
  hypothesis, are kept beside. The leaves of these rows are the leaves continued through the space-like points of degree 2 (l.2027–2028), `GX.LeafExtended.ExtRel`.* Ground: a conceptual distinction. This takes the
  first half of N64 § 6 (b); it does not say whether « CCC » at l.2044 includes a leaf closed through a tachyon, which positivity of record makes immaterial.
- **(c)** *BBS `bbsrem:open_domain_intersection_future`, « precisely a static BTZ black-hole »: read by the description in [BTZ] itself, the quotient of the component `{|y₂| < t}` of the region where `ξ` is space-like by `exp(2πξ)`, `r₋ = 0`,
  `r₊ = ζ/2π`, on which the metric is their formula (2) with `l = 1`, `J = 0`, `M = (ζ/2π)²` in coordinates `(t, r, φ)` on each of the four regions `r ≠ r₊`.* Ground: definitional, by the source cited.
- **(d)** *BBS `bbslem:spacetime_particle_corresponding_singular`: the printed clauses are those of the theorem of T-bbs-s7-particle-printed, for any hyperbolic cone surface, not assumed complete; the Cauchy and causal
  clauses of DEC-288 (a), which need completeness, are an addition and not part of the lemma.* Ground: generalisation.

For the author: **(i)** is the last sentence of `bbsrem:masspositive`, on Gott's example, a report on the literature to be left aside, as `bbsrem:photon` is, or a statement to formalise? **(ii)** the pending ruling of T-ett-geroch-engine-strict. OQ-176 and OQ-179
become the last obstacles to `bbsthm:thierry` once the table of § 5 is done: no new question, but they are worth taking then.

### What would settle this entry

- **§ 1:** the file compiled. *Refuted* by a circle through a light-like point with no hyperbolic-side pair.
- **§ 3:** T-bbs-ds-turn-tachyon compiled. *Refuted* by a de Sitter annulus between two circles of photons, without closed causal curve nor closed extended leaf, all singular points
  positive of record, one circle of which has a holonomy with a fixed point from the de Sitter side.
- **§ 4:** T-bbs-tachyon-passage: the factor of `G₋⁻¹ G₊` on the null vector of the leaf. *Refuted* if it is `< 1` for `IsPositiveGlue`.
- **§ 6:** *refuted* by two causal curves that meet on a singular line and whose join is not a curve of record.
- **§ 7:** the metric compiled in the four regions.

## N67 (2026-12-23) — after `HSThierryFull` and `HSPhotonCircles`: the rows of `bbs` that are not closed, one by one; seven of them need no answer of the author; two rows of § 7 no longer wait on the 3+1 scaffold, because § 5 now has the de Sitter annulus, its leaves and its developing pair in the strict library; `bbslem:CTC` closes for the curves of `e(Σ)` itself; `bbsprop:extension2` is one theorem away, whose route through a pin bump has become the expensive one; the sketch of a sphere for the literal reading of « positive » is right, with its window

*The planner's entry (plan of 2026-12-23, BBS, sixtieth). No target is set `ready` here.
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`. **[l]** is in the strict library of lean-gx at the hub's `HEAD` 31e15219; **[s]** is in a scaffold;
**[r]** is argued by hand; **[c]** is conjectured. « dispatch » is one closer and its audit. OQ-175, OQ-176, OQ-179, OQ-187 and OQ-193 are untouched. No earlier
entry is edited; § 3 changes the recommendation of N41 § 7, § 4 replaces the route of N47 § 5, § 5 takes another road than N13 § 3 and N14 § 1.*

### § 1. The rows

Count: 71 rows, 3 set aside (bucket T), 34 of 68 certified (bucket A). The nine rows without a bucket have a Lean statement and are not counted.

| row | what is missing | who holds it | now? |
|---|---|---|---|
| `bbsrem:case_tachyons_see_remark` | nothing but an instance and the row: the wedge turning `k` times is in the library at a light-like `p` too (§ 2) | — | yes, 1 small |
| `bbsprop:classising` | one theorem with the printed list; the two gaps named in the row are not in the proposition (§ 2) | ruling (a) | yes, 1 |
| `bbsrem:causally_regular_hs_sphere_containing` | that `ι′_L` carries one projective structure to the other (§ 4) | a proof | yes, 1 |
| `bbslem:surgery_key` | the annulus `D ∪ C±` as a quotient of the developed strip; its suspension (§ 4) | a proof | yes, 3, after § 5's first target |
| `bbslem:CTC` | curves through the rays over `𝒮` and the vertex; « de Sitter »; the « Moreover » for them (§ 5) | a proof, ruling (b) | yes, 1, after the same |
| `bbsrem:theorem_despite_terminology_inspired` | the Big Bang sentence, l.2202–2204 (§ 5) | a proof, ruling (c) | yes, 1, after the same |
| `bbsprop:extension2` | (K): a member of the Cauchy class is globally hyperbolic (§ 3) | a proof, ruling (d) | yes, 2 |
| `bbsprop:ghtime` | the same, then levels: Geroch's are not space-like `C¹` | the author, T-bbs-s6-ghtime | 1 after (K), and his answer |
| `bbsdef:two_lorentzian_metrics_same`, `bbsdef:lorentzian_metric_stably_causal` | the printed notions are on tangent vectors of metrics; the rows have relations | the package of the metrics is `lean-lorentz` | 1 for both, once a loop may write it there (§ 6) |
| `bbsrem:cuttachyon2` | the clause on a past-oriented ray (l.1309–1310) is false under the printed gluing rule, true if the rule turns with the ray | the author: which one is corrected | no dispatch needed |
| `bbsrem:masspositive` | the report on Gott and four papers, l.1171–1174 | the author: is it a statement to prove | no |
| `bbsrem:kind_singularity_appears_several` | Matschull's spacetimes (l.1396–1402) | the same question; if yes, a gluing with two light-like and one BTZ-like line | no; 4 or more |
| `bbsrem:positive_negative`, `bbsrem:positive_negative2`, `bbsrem:cheminsing`, `bbsdef:hs_surface_interaction_singular_line`, `bbsrem:easy_construct_singular_hyperbolic` | nothing | the author, OQ-179 | no dispatch needed |
| `bbsprop:hyphyp`, `bbsthm:thierry` | nothing in the convention of record | the author, OQ-179 | no dispatch needed |
| `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed` | nothing if OQ-193 is « yes », or in the convention of record | the author, OQ-179 or OQ-193 | no dispatch needed |
| `bbsrem:pospos` | the sign of « the positive way »; any photon, any `γ₀` | the author, then 3 | no |
| `bbsthm:converse` | Theorem 1.3 of [cpt] as a cited input; polyhedra of `HS³` and the structure on their boundary, none in the library; « positive » | a ruling, OQ-179 | no; 4 or more |
| `bbsthm:stabletime` | a cited theorem; the converse half (a time function on a stably causal spacetime) is not in lean-lorentz either | another programme, or a rule on cited rows | no |
| `bbsrem:stablecausal` | nothing for the half that is argued | the author, OQ-175 | no dispatch needed |
| `bbslem:singstable` | « modifying `g″` » below a given `g′` near the lines: no uniform cone (N43 § 1); the « Therefore » is OQ-175 | no route | no |
| `bbsrem:defined_cauchy_surfaces_smooth` | a smoothing of a Lipschitz Cauchy surface at a cone line | no route | no |
| `bbscor:splitting` | a global causal flow tangent to the lines; lean-causal takes the flow as a hypothesis (`Causal.SingularSplitting`) | no route in the κ-layer | no |
| `bbsrem:itemize_spacelike_slice_through` | two global push-offs of a slice (N48 § 2): after (K) and a splitting | no route | no |
| `bbscor:hs_sphere_lemma_surgery_key_spacetime` | `bbslem:surgery_key`, and the row above for `M` | the row above | no |
| `bbsprop:example` | the row above; « a subset of `M` » (l.3069) is to be made precise | the row above | no |
| `bbsrem:uniqueness_maximal_globally_hyperbolic` | the surgered spacetimes, and that they are not isomorphic | after § 7 | no; 5 or more |
| `bbsprop:pp` | the domain `Ω`, its face and rays (cited); the quotient by `π₁(S)`; the rays added | rulings on the inputs | no; 4 or more |

**[r]** So OQ-179 alone, answered « the convention of record », certifies nine rows with no dispatch, OQ-176 being answered too for `bbsrem:easy_construct_singular_hyperbolic` and `bbsthm:thierry`.

### § 2. Two rows whose missing half is already proved

*`bbsrem:case_tachyons_see_remark`.* [p] l.1467–1469: « one can construct light-like singularities of any degree $2k$ by considering a wedge turning $k$ times around $c$ before glueing its
boundaries ». The row says that this wedge « is not claimed ». It is: [l] `GX.exists_isWedgeLinkTurns`, `GX.GammaLinkCircle.IsWedgeLinkTurns.factor` and `….cover` ask `0 ≤ Q(p)`, so they hold on
`∂ℍ²±`, and `….lightlike` is for `Q(p) = 0`. `bbsrem:degk`, whose sentence is the same for space-like lines, is certified on these declarations (DEC-258 (b)). What is not in the library is a wedge at a
light-like `p`. The planner compiled it outside the repository, 0 `sorry`, standard axioms: at every `p` with `Q(p) = 0` and every `k ≥ 1` there are `θ`, `a < b`, `h ∈ Γ_p` that fixes no direction of
`[a, b]`, and an `L` with `IsWedgeLinkTurns θ a b h k`, not regular, of lifted holonomy `δ^{2k} g`, `g` parabolic with a fixed point. Proof: `exists_lightlike_degree_two_mul` gives `g ≤ id` parabolic and
the `ρ ∈ Γ_p` it lifts; take `b` with `g b ≠ b`, `a = g b`, `h = ρ`; a fixed direction in `[g b, b]` would be a fixed point of `g` (`g` moves each point by less than `1`), hence `g b`, hence `b`.

*`bbsprop:classising`.* The row waits on « the vertex half for `M`'s curves of record », « bounded by light-like geodesics » (l.1045) and « the annulus × ℝ » (l.1049–1051). None of the three is in l.531–546: the first is
about interactions and the proposition is about lines; the others are sentences of § 3.6. What the proposition says is in the library, for an arbitrary singular AdS spacetime:
- the type of a singular line is one and constant along it ([l] `GX.SingularChartStructure.HasLineType.unique`, `GX.SingularChartStructure.IsSingularLine.hasLineType`);
- the list, with trivial holonomy of degree `≥ 4` added (DEC-229 (a)) ([l] `GX.GammaLinkCircle.existsUnique_hasType`, `GX.LinkType.toLine`);
- futures, pasts, the Misner curves, the number `k/2` ([l] `GX.SingularChartStructure.HasLineType.bbsprop_classising`);
- the branched cover ([l] `GX.bbsrem_degk_link_hs`, DEC-227).

One point is false if read as an equivalence, and is a finding already: « characterized by the property that it is space-like, but has no future » also holds of a Misner line. In the list the Misner lines come after, « no future and
no past ». **[r]** With « no future, but a past » the characterization is true, and this is what the theorem should state: for a line whose links are based on `dS²`, future BTZ-like iff the local future is empty and the local past is not; past
BTZ-like by symmetry; Misner iff both are empty. The three equivalences follow from the counts (`futureCount`, `pastCount`): `(0,1)`, `(1,0)`, `(0,0)` and `(n,n)` with `n ≥ 1` for a positive degree. *Refuted* by a space-like line of another type with
an empty local future; the counts exclude it.

### § 3. § 6: one theorem from `bbsprop:extension2`

[l] `GX.SingularChartStructure.exists_isIso_of_isMax_of_cauchy`: given (K), `NoCorrCausal cauchyExtensionTargets`, two maximal extensions are isomorphic, the isomorphism commuting with the embeddings. This is `bbsprop:extension2` in DEC-279's class. And
[l] `noCorrCausal_of_levin` gives (K) from global hyperbolicity, `tarentin_particle` and `pushUp_particle`. So the row needs *GH of a T2, second countable particle structure with a Cauchy surface of record*, and nothing else.

*The route of N40 and N41, and what has changed.* N41 § 5 proves strong causality from the engine's chain; N41 § 7 advised against a second proof in lean-gx, because lean-causal has the engine **[s]**, to be graduated, then pinned. Three facts:
1. The graduation is before the author (T-ett-geroch-engine-strict, T-abs-geroch-engine), asked in session on 2026-12-23, not answered.
2. The bump is no longer cheap. Since the pin 51cbb004, seventy commits touch lean-causal, and T-abs-gluing-field, active, adds a field to `Causal.Causality`. lean-gx builds a `Causality` in about twenty places (`adsParticleCausality`, `causality` of `E₀`, `pairGlueCausality`,
   `seqCausality`, …), and `GX.StableTime.fibreCausality` and `diagCausality` may not satisfy the new field. The bump is now a port.
3. What lean-gx needs is not the engine but a stronger theorem, without « strongly causal » among the hypotheses.

**[r]** *Theorem A (N41 § 5).* `M` T2, second countable, locally compact, metrizable; `C` causal, causally arc-connected, Tarentin; `J^±` of open sets open; every point in an open `W` with `≤_W` closed in `W × W` and `C` strongly causal on `W`; `S` an acausal Cauchy surface with `J^±(S)` closed.
Then `C` is strongly causal. The steps §§ 2–4 of N41 are [l] (`GX.exists_escape_of_not_stronglyCausalAt_of_t2`, `GX/Lorentz/CauchyStrongStep.lean`, `GX/Lorentz/ParticleLocalSC.lean`). Two lemmas are left: a sequence without limit from a step that leaves every admissible ball, for a
*hereditary predicate on balls* (metric spaces only, more general than the scaffold's); and an inextensible curve above a chain without limit, from [l] `Causal.Causality.exists_inextensible_of_t1_secondCountable`. *Tried on:* the loop fan (GH, not strongly causal) is not Tarentin;
ũAdS₃ has no Cauchy surface; the flat time cylinder is not causal; chronological Minkowski space has no good `W`.

**[r]** *Theorem B.* With `C` strongly causal in addition, `C` is globally hyperbolic. `S` closed is in `sigma_separe_of_nonemptyChronalCones`. The argument is the chain of Theorem A applied to « `J⁻(V) ∩ J⁺(S)` lies in no compact set, for every neighbourhood `V` ».

This is a second proof of what the scaffold has, in another package: a duplicate of about 400 lines, to be removed when the packages merge (DEC-158). It neither imports nor graduates the scaffold, and says nothing on `theo:geroch`. Whether that is acceptable while the question to the author is open is the
master's to judge (ruling (d)); if not, the two targets wait as before. On the author's « yes » to the graduation, the cost is the port of the pin instead.

*After it.* `bbsprop:ghtime` is one dispatch and the author's answer. `bbscor:splitting` does not follow: the levels are there, not the flow. Shortest chain to a certified row: Theorem A, Theorem B, two dispatches.

### § 4. § 7: the annulus of the lemma is the one of § 5

N47 § 5 and T-bbs-s7-surgery-key start from `GX.DSAnnulus` **[s]**, whose graduation the author keeps for himself (T-3p1-theta-graduate), and from a properness that is not carried there. § 5 has since built the same object without it. For `Σ` compact, `T` a de Sitter region without singular point nor closed causal curve, no isolated
photon in `frontier T`, `Z` a circle of photons on its side of sign `b`:
- [l] both foliations are products `T ≃ₜ Z × ℝ` over the ends (`GX.RegionAnnulus.regionOver_of_adjacent`);
- [l] a pair `(E, D)` reads the ends (`GX.DeSitterSide.IsSidePair`), one element of `SO₀(1,2)` serving both foliations at every point (`GX.DeSitterSideFullTurn.exists_one_element`);
- [l] `D` is onto, the leaf over `a` develops onto a full turn (`full_turn`, `leaf_turn`), and `f x > x` for the holonomy (`holonomy_of_side`).

**[r]** *The remark.* A leaf of `dS²` is a null line `σ + s v`; its two ends are the directions `v` and `−v`, so one point of `ℝP¹`. Let `h : Z₋ → Z₊` send the past end of an `ε`-leaf of `T` to its future end. It is a bijection, by the uniqueness of the leaf at each photon, and a homeomorphism, by the two products. If `(E, D)` is a pair of `Z₋`, then
**`(h ∘ E, D)` is a pair of `Z₊`, with the same `D`**: near `p ∈ T` the element that reads the past ends reads the future ends, since `isoField (−ε) (−σ) = isoField ε σ`. One foliation is enough ([l] `isSidePair_iff_one`). So in the developed coordinate `ι′` is the identity, it commutes with the deck transformation, and `h` is projective. This is the printed remark, with « induces »,
for every causally regular sphere and either foliation; light-like points on the circles do no harm. *Tried on* `HS²` (`h = −1`, `D₊ = D₋`) and on the suspension of an elliptic circle. *Would be refuted* by an `ε`-leaf whose two ends have different labels.

**[r]** *Normal form.* Put `x = D(a)`, `y = D(β)`, the labels of the two leaves through a point, `y` in the unit interval below `x` (choice of `ε`). Then
> `T ≅ {(x, y) : x − 1 < y < x} / ⟨(f, f)⟩`, and `closure T ≅ {x − 1 ≤ y ≤ x} / ⟨(f, f)⟩` when no singular point is on the circles,

a point being read in a chart as `G · pt(x, y)`, `pt(x, y) ∈ dS²` the point with these labels. `D` is a homeomorphism of `ℝ`, being onto and locally injective. The parameter `β` along the leaf over `a` is a continuous branch, needed because `f x` may be less than `x + 1`, so that several lifts of one photon lie in the window. Injectivity modulo `f`: if `(a, s)` and `(a′, s′)` give one point then `a′ = a + n`, and
the branches differ by an integer, constant along the leaf, equal to `n` near the end `E a`. *Consequence:* `T` is determined, with its two circles, by the conjugacy class of `f` in `G̃`. For `f` elliptic of angle `θ` it is the de Sitter part of `Σ_θ`, which is what l.2964–2970 asserts. No properness argument is used.

*The lemma.* `e(T)` and `e(T_θ)` are then isomorphic with a change of radius, as in [l] `GX.LiftedSingularHSStructure.IsScaledLiftedIso.kSusp_isIso` (for a homeomorphism of the whole surfaces; here for an open part, and up to the boundary). Two precisions on the text. (i) l.2961–2963: `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` is not `e(D)`, `D` the de Sitter part, but
`{p₀} ∪ e(closure D)`: the light cone and the vertex are in it. So the isometry is needed up to `C±`, and the radius must be bounded, which compactness gives. (ii) `𝒫_θ` may be replaced by the open neighbourhood `e(Σ_θ)` of `p` in it. No positivity is needed: `θ` may exceed `2π`.

Chain: normal form, isomorphism, suspension; three dispatches to `bbslem:surgery_key`, besides § 5's first target. The corollary (l.3042) then waits only on the cylindrical neighbourhoods of a general `M`, which have no route.

### § 5. `bbslem:CTC` and the Big Bang: the curves of `e(Σ)` itself

DEC-269 (c) reads the clause of a curve at an interaction « in some local model ». For a statement about `e(Σ)` this brings in the germs of all other models at the vertex, hence T-bbs-vertex-germ-rigidity-general, open. The space is `e(Σ)`, with its own coordinate `p₀`. **[r]** *Proposed reading:* a causal curve of `e(Σ)` is one of record off the vertex, with
the vertex clause read in `e(Σ)` itself ([l] `VClause`). It is what [l] `IsVCurve` does for the curves that avoid the rays over `𝒮`; what is new is to allow the rays.

**[r]** *Theorem.* For `Σ` a lifted singular HS-surface, `κ = −1`: `I^±(p₀) = e(ℍ^±(Σ))` and `J^±(p₀) = {p₀} ∪ e(ℍ^±(Σ) ∪ P^±)`, singular points included, `P^±` the photons of sign `±`; and a causal curve that enters `J⁺(p₀)` stays in it, with `r` or the time from `p₀` strictly monotone along it when it is not constant. Proof: the trapping of [l] `trap_forward`; at a point of a ray over `σ ∈ 𝒮` the
clause of record is read in the model of `σ` ([l] `kle_ray_of_isCurve` and the germ independence do this), where the ray develops to `Ξ(r · p)`, `p` the base point of the link. The case that needs care: a curve that leaves `p₀` *inside a ray*, where the vertex clause says nothing. There `r` is monotone with the sign of the ray ([l]
`r_monotoneOn_or_antitoneOn_of_isCurve_ray`), and it grows from `0`, so the ray is future. *Would be refuted* by a curve from `p₀` along a ray over a tachyon; `r` is constant on it.

*`bbslem:CTC`.* **[r]** A closed causal curve of `e(Σ)` then avoids `J^±(p₀)`, hence the vertex, and lies in `e(dS²(Σ))`, the rays over the singular points of `dS²(Σ)` included. Its direction is an extended closed causal curve of `Σ` (DEC-272 (c), DEC-275 (a)) with values in `dS²(Σ)`. The converse is [l]. « Moreover »: on `e(dS²(Σ))`
write a point at distance `ρ` from `p₀` in the direction `û`, `Q(û) = 1`; two points are in causal relation iff `cosh ρ₁ cosh ρ₂ − sinh ρ₁ sinh ρ₂ ⟨û₁, û₂⟩ ≤ 1` with the sign of time, and with `t = tanh(ρ/2)` this is
> `t₁² + t₂² ≤ 2 t₁ t₂ ⟨û₁, û₂⟩`,

homogeneous in `t`. So `t ↦ c t`, `0 < c ≤ 1`, keeps the causal curves, whatever singular rays they cross, and brings a closed one into any neighbourhood of `p₀` (checked numerically on 200000 pairs: no sign change). The printed argument projects on a level of `t`; this is the same map for a curve not on a level.
T-bbs-ctc-vertex-curves and T-bbs-ctc-vertex are then without object for this lemma. *What the mark says:* « the de Sitter region of `Σ` contains CCC » is in the extended sense. With regular curves only the lemma would fail on a surface such as the one T-bbs-lclosed-tachyon-cycle looks for: its closed leaf through a tachyon suspends to a closed causal curve.
So the reading of DEC-272 (c) is the only one in which l.1068–1069 is not at the mercy of that example. It does not decide OQ-193, which is about l.2044.

*The Big Bang.* [p] l.2201–2204: « in what is called a Big Bang, the spacetime is entirely contained in the future of the singularity, and the singularity lines can be seen as massive particles or ``photons'' emitted by the initial singularity ». **[r]** For `Σ` with [l] `IsBigBangCrunch true`: `e(Σ) = J⁺(p₀)`; `I⁺(p₀)` is `e(Σ)` without `p₀` and the rays over the
cuspidal points; the rays over `𝒮` are time-like lines, or light-like for the cuspidal points, each run by a future causal curve from `p₀`. Every point of `Σ` is in `ℍ²₊(Σ)` or cuspidal ([l] `GX.Thierry.bigBang_picture`). The first sentence of the remark and its second paragraph are opinions.

### § 6. What § 5 of the paper makes possible besides; the literal reading; the debts

*The literal reading (OQ-179).* The sketch `hand_instance` is right. **[r]** On a circle of `H = ℍ²₋/⟨γ₀⟩`, `γ₀ = B_ζ`, put one light-like point: the holonomy from the de Sitter side is `κ γ₀`, `κ` parabolic. In `SL(2, ℝ)` its trace is affine in the parameter `λ` of N58,
> `tr = 2 cosh(ζ/2) + 2 λ sinh(ζ/2)`, equal to `2` at `λ = −tanh(ζ/4)` and to `−2` at `λ = −coth(ζ/4)`.

For `−coth(ζ/4) < λ < −tanh(ζ/4)` it is elliptic, with `f x > x`, and its angle takes every value in `]0, 2π[` (rotation numbers computed for two fixed photons and both signs of `κ`: the turn is `> 0` for one sign only, the one with `κ x ≥ x`). At `ζ = 1`, `λ = −1`: `tr/2 = e^{−1/2}`, angle `θ = 2 arccos(e^{−1/2}) ≈ 1.84`. This `λ` is in the range of
the completed double `S̄₂`, whose light-like points are `IsPositive` and not `IsPositiveGlue` [l], so the sign is the one wanted. By the normal form of § 4 the region beside each past circle of `S̄₂` is the de Sitter part of `Σ_θ`; replace what lies beyond by the future disc of `Σ_θ`, with its cone point of angle `θ < 2π`. The result has one past hyperbolic annulus, two de Sitter annuli, **two future hyperbolic discs**;
it is a sphere (two open discs and an annulus), closed, causal, `IsPositive`. The first sentence of `bbsthm:thierry` fails on it, and so does each of the four situations. Size: 2 or 3 dispatches after the normal form (the gluing with [l] `GX.SingularChartStructure.glue`, Hausdorff; the sphere; the sign). It certifies no row; it tells the author that in the literal reading his theorem is false as printed, on a sphere.

*Orientation of `S̄₂`.* The row `bbsprop:hyphyp` says « orientation being argued ». By DEC-225 (a) « oriented » (l.949) is the orientation that the HS-structure induces off `𝒮`, `SO₀(1,2)` acting on the oriented `HS²`; every singular HS-surface has it, and there is nothing to argue. The words may go.

*T-bbs-lclosed-tachyon-cycle.* Still 3 dispatches, a closed surface to build. If OQ-193 is answered « yes » it has no object. Not before the answer.

*Two definitions of § 6.* The printed domination, « every causal tangent vector for $g$ is time-like for $g'$ » (l.2382), is written on metrics in lean-lorentz, inside `Lorentz.Metric.IsStablyCausal`, whose `g′` is asked to be causal where l.2390 says chronological. Two definitions and an instance would close two rows; but lean-gx does not depend on lean-lorentz, which is the package of /ett-programme.

*The debts.* T-bbs-inextensible-curves: worth its dispatch, the proof is written. The hypothesis `CompactOneManifoldInput`: DEC-327 (b) lets it stay, no row says « cited » any more, and the new declarations do not take it; not worth a dispatch. The refactor of `HSLightlikeSides.lean` and `HSDeSitterSide.lean`: no row, and it moves files that §§ 4–5 are about to use; not before them.
T-bbs-ads-photon-space: two or three dispatches for a text without a label; after the rows.

### § 7. Order

| target | row | after |
|---|---|---|
| T-bbs-photon-turns | `bbsrem:case_tachyons_see_remark` | — |
| T-bbs-ends-projective | `bbsrem:causally_regular_hs_sphere_containing` | — |
| T-bbs-vertex-own-futures | none; opens three | — |
| T-bbs-classising-printed | `bbsprop:classising` | — |
| T-bbs-big-bang-future | `bbsrem:theorem_despite_terminology_inspired` | T-bbs-vertex-own-futures |
| T-bbs-ctc-own | `bbslem:CTC` | T-bbs-vertex-own-futures |
| T-bbs-ds-annulus-normal-form | none; opens § 7 and the sphere | — |
| T-bbs-ds-annulus-iso | none | the normal form |
| T-bbs-s7-surgery-key | `bbslem:surgery_key` | the two lines above, T-bbs-vertex-own-futures |
| T-bbs-s6-cauchy-sc-assembly (Theorem A) | none | ruling (d) |
| T-bbs-s6-cbg-causal-inputs (Theorem B) | `bbsprop:extension2` | Theorem A |
| T-bbs-thierry-literal-sphere | none; OQ-179 | the normal form, the isomorphism |

Eleven dispatches for seven rows, 34 to 41 of 68. **[c]** Five of the seven look safe. The two that may cost more are `bbslem:surgery_key` (three files in a row) and `bbsprop:extension2` (Theorem B).

### § 8. Choices

Rulings proposed for the master (DEC-213), none needed before a dispatch but (d):
- **(a)** *BBS `bbsprop:classising` (l.531–546): the statement is about singular lines; l.1040–1042 at an interaction, « bounded by light-like geodesics » (l.1045) and « the product of an annulus by the real line » (l.1049–1051) are sentences of § 3.6 and not part of it. « Characterized by the property that it is space-like, but has no future » (l.538–539) is read beside the
  item on Misner lines, « no future and no past » (l.541): space-like, no future, and a past; past BTZ-like by symmetry. The finding that « space-like with no future » alone also holds of Misner lines is kept. The other readings are those of DEC-227, DEC-229 and DEC-254.* Ground: definitional; the reading under which the items of the list exclude each other.
- **(b)** *BBS § 3.6: in a statement about the suspension `e(Σ)` (l.1040–1042 for `x` the vertex, `bbslem:CTC`, `bbslem:surgery_key`), the clause of DEC-269 (c) at the vertex is read in `e(Σ)` itself. For curves in an arbitrary `M`, DEC-269 (c) is unchanged. In `bbslem:CTC`, « the de Sitter region of `Σ` contains CCC » is read in the extended sense of DEC-272 (c) and DEC-275 (a), with values in
  `dS²(Σ)`; this does not say what « CCC » means at l.1116 or l.2044 (OQ-139, OQ-193).* Ground: a conceptual distinction, a space with a given vertex coordinate and a germ without one.
- **(c)** *BBS `bbsrem:theorem_despite_terminology_inspired`: its statement is l.2202–2204, « the future of the singularity » being `J⁺`, « massive particles or photons » the time-like and light-like singular rays; the rest is opinion.* Ground: definitional.
- **(d)** *lean-gx may prove for itself that a particle structure with a Cauchy surface of record is strongly causal and globally hyperbolic, without importing or graduating the scaffold of lean-causal; the two general lemmas it repeats are named in the docstring and removed when the packages merge.* Ground: factorisation says the opposite, programme and the pin's cost say this; **the question of
  T-ett-geroch-engine-strict stays the author's in any case**, and if the master sees (d) as answering it, the targets wait.
- **(e)** *BBS `bbslem:surgery_key`: `𝒫_θ` is read through the open neighbourhood `e(Σ_θ)` of a point of its line; `e(Σ) ∖ (I⁺(p₀) ∪ I⁻(p₀))` is `{p₀} ∪ e(closure D)`; « embeds » is a topological embedding that is an isomorphism of structures at the regular points off the light cone, and up to the cone the restriction of an element of `G₋₁` in charts.* Ground: definitional.

For the author, with what each answer releases: OQ-179 (nine rows), OQ-193 (two of them, by itself), OQ-176, OQ-175 (one row), T-bbs-s6-ghtime (one row, after Theorem B); which clause of l.1303–1310 is to be corrected (`bbsrem:cuttachyon2`); whether the reports on the physics literature of l.1171–1174 and l.1394–1402 are statements to prove, or are set aside
as `bbsrem:photon` is (two rows); the sign of « the positive way », l.2168 (`bbsrem:pospos`).

### What would settle this entry

- **§ 2:** the two files. *Refuted* for `bbsprop:classising` by a clause of l.531–546 not in the theorem.
- **§ 3:** Theorem A compiled. *Refuted* by a member of the Cauchy class that is not strongly causal.
- **§ 4:** the normal form compiled. *Refuted* by two de Sitter annuli with conjugate holonomies that are not isomorphic.
- **§ 5:** the theorem compiled. *Refuted* by a causal curve of `e(Σ)` from the vertex into `e(dS²(Σ))`.
- **§ 6:** the sphere. *Refuted* by a light-like link of holonomy `δ² κ`, `κ x ≥ x`, that is not `IsPositive`.

## N68 (2026-12-23) — after `SurgeryKey` and the literal sphere: three rows are one dispatch each away without an answer of the author, `bbsprop:example` by a gluing that uses no cylindrical neighbourhood, and the two definitions on metrics in lean-gx itself; the global push-off of a slice needs no flow and no splitting, only a finite or locally finite composition of vertical pushes in static charts, which opens `bbsrem:itemize_spacelike_slice_through`, its corollary and `bbsrem:defined_cauchy_surfaces_smooth`; what `bbslem:singstable` lacked is a gain argument, not a uniform cone

*The planner's entry (plan of 2026-12-23, BBS, sixty-first). No target is set `ready` here.
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`. **[l]** is in the strict library of lean-gx at `HEAD` c5a64e8f. **[r]** is argued by hand; **[c]** is conjectured; **[k]** was compiled by the planner outside the repository,
0 `sorry`, standard axioms. « dispatch » is one closer and its audit. OQ-175, OQ-176, OQ-179, OQ-187, OQ-193 and OQ-202 are untouched. No earlier entry is edited; §§ 2 and 4 replace the entries « no route » of N67 § 1 for four rows,
and § 4 replaces the global half of N48 § 2.*

### § 1. `bbsprop:example`: what is printed

[p] l.3064–3070: « Let $\hat M$ be a spacetime with conical singularities homeomorphic to $S\times\mathbb R$ containing only one interaction between particles. Suppose moreover that a neighborhood of the interaction point is isometric to an open subset in $e(\Sigma)$, where $\Sigma$ is a HS-surface as in Lemma~\ref{surgery-key}.
Then a subset of $M$ is obtained by a surgery on a spacetime without interaction. » The proof (l.3074–3089): « In particular there is a small cylindrical neighborhood $C_0$ around $p_0$ »; « Taking the retract $M'$ of $\hat M$ such that $\partial_\pm C_0$ is in the boundary of $M'$, the spacetime $M'\setminus(I^+(p_0)\cup I^-(p_0))$
can be glued to $C$ ».

It is a general statement, not the example of § 7.1 (l.2844–2940, which has no label). Three facts.
- The hypothesis « a spacelike slice through $p$ exists », printed in the remark (l.3035) and in the corollary (l.3046), is not printed here. **[r]** Without it there may be no cylindrical neighbourhood: the open part `{a(x) < t < b(x)}` of an `M(S)` is homeomorphic to `S × ℝ`, and if `a`, `b` are steep somewhere it contains no slice.
  So the printed proof does not give the statement for every `M̂`, and a retract `≅ S × ℝ` with space-like boundary cannot be in the conclusion for every `M̂`.
- The statement prints only « a subset ».
- What the gluing uses of `C₀` and `M′` is one property: that the part of `C₀` outside `e(D)` is closed in `M′`.

### § 2. `bbsprop:example`: the surgery backwards, without cylindrical neighbourhoods

**[r]** Let `φ` be the isometry of the neighbourhood of `p₀` with an open set of `e(Σ)`; `φ p₀` is the vertex, since a singular point off the vertex is on a line ([l] `GX.SingularChartStructure.IsInteraction.map_mem_O`). Let `K = e(Σ) ∖ (I⁺ ∪ I⁻)` ([l] `GX.SurgeryKey.offFutures`), `Φ : K → 𝒫_θ` the embedding of the key lemma, onto the closed set `{|t| ≤ σ}`
([l] `GX.SurgeryKey.exists_embedding_particle`), `Θ` its restriction to the open part `e(D)`. For an open `C₀ ∋ p₀` in the source of `φ`, put `J = C₀ ∖ φ⁻¹(e(D))`, the closed cones of `p₀` in `C₀`.

> **Theorem.** Let `M′ ⊆ M̂` be open, `C₀ ⊆ M′`, `J` closed in `M′`. There is an open `C ⊆ 𝒫_θ` with `C ∩ {|t| ≤ σ} = Φ(φ(C₀) ∩ K)`, and `M⁰ = (M′ ∖ J) ∪ C`, glued along `C₀ ∖ J ≅ C ∩ {|t| < σ}` by `Θ ∘ φ`, is a Hausdorff singular AdS spacetime of record without interaction; `M′` is obtained from it by the surgery that replaces `C` by `C₀`.

*Hausdorff.* Let `y ∈ C₀ ∖ J` tend to `a ∈ M′ ∖ J` and `Θ(φ y)` to `b ∈ C`. The image of `Φ` is closed, so `b = Φ(k)`, `k ∈ φ(C₀) ∩ K`; `Φ` is an embedding, so `φ y → k` and `y → φ⁻¹(k)`; hence `a = φ⁻¹(k)`, which is in `C₀` and not in `J`, so `a` and `b` are one glued point. **[k]** This step is compiled, for a Hausdorff `M`, any `OpenPartialHomeomorph` and any embedding of a subset with closed image.
*No interaction:* the singular points of `M′ ∖ J` are not `p₀`, hence particles, and `𝒫_θ` is a particle structure ([l] `isParticleStructure_particle`, `IsParticleStructure.pairGlue`, `IsParticleStructure.restrictOpens`).

*Which `M′`.* (a) Always: for every neighbourhood `N` of `p₀` take `C₀ = {r < ε}` in `N` and `M′ = M̂` less the two closed discs `{r = ε} ∩ (closed cones)`, which are compact, `Σ` being compact. `J` is closed in `M′`, and `M̂ ∖ N ⊆ M′`. (b) The printed one: if `C₀` is cylindrical and `M′` is open with `C₀ ⊆ M′` and `∂±C₀ ⊆ ∂M′`, then the closure of `J` adds
points of the closed caps only, which are not in `M′`; so the theorem applies to the retract of l.3084–3085 whenever it exists. The parametrised statement contains both, and (a) shows that it is never void.

*Tried on.* `C₀` whose cones come back near `p₀` in `M̂` (a closed time-like curve): `J` is the local cone, no future in `M̂` is used, nothing breaks. Other particles in `M̂`: they stay in `M⁰` (the printed « only one singular line », l.3087, is then not exact; a finding on wording). `θ ≥ 2π`: allowed, `𝒫_θ` exists. *Would be refuted* by a sequence in `C₀ ∖ J` with two limits, one of them inside a cone of `C`; the closedness of `{|t| ≤ σ}` excludes it.
*Riskiest step:* the relation « obtained by a surgery ». It must say that `C ∖ I^±(p)` and `C₀ ∖ I^±(p₀)` correspond by `Φ`, light cone included, and that the two spacetimes are isomorphic off the closed cones; otherwise it is only « two spacetimes isomorphic off a closed set ». And the row must not be marked on the trivial case `M′ = C₀` alone.

N67 § 1 said that the row waits on the row before it: that is not so. The evidence of T-bbs-s7-surgery-cor said that the gluing is along a set that is not open: the overlap here is open, and the cones are in the piece `C`.

### § 3. The two definitions on metrics

[p] l.2380–2383, l.2388–2390. The reading of record is relational (DEC-259 (c)). The printed notions can be stated in lean-gx, without lean-lorentz: **[k]** compiled there with mathlib's manifolds: a smooth Lorentzian metric on a smooth manifold modelled on `E` (a smooth section of bilinear forms on the tangent bundle, symmetric, of signature `(−, +, …, +)`), `Dom g g′` (every `v ≠ 0` with `g(v, v) ≤ 0` has `g′(v, v) < 0`),
« periodic time-like curve » (a `C¹` periodic `c : ℝ → X`, `g(c′, c′) < 0`), `StablyCausal`; and the instance `x² − a t² ≺ x² − b t²` for `a < b` on `ℝ × ℝ`. One dispatch for two rows, both definitions. What is left: an instance of each value (`ℝ × ℝ` is stably causal: along a time-like curve `t′` has no zero, so `t` is not periodic; the cylinder with circular time is not), « admits no periodic curve » against piecewise `C¹` ones,
and the relation with `GX.Dominates`, which the row must state as proved or as argued. It duplicates forty lines of `Lorentz.Metric`, to be removed when the packages merge (DEC-158). The singular `g₀` of `bbsrem:stablecausal` is not covered, so DEC-259 (c) and DEC-270 stay for the other rows of § 6.3. *Riskiest step:* the master's ruling that the reading of record of these two rows changes; not the mathematics.

### § 4. The push-off of a slice

N48 § 2: « `S±` must therefore be global push-offs of `S₀`, which is what a splitting […] gives ». They must be global; a splitting is not needed.

**[r]** *One push.* In a static chart `ℝ × X` ([l] `exists_separableStaticChartIso`; `X` is `SphHemiCone α` about a line point, `AdSHemi 2` elsewhere) let `φ_r(t, x) = (t + r χ(t, x), x)`, more exactly the flow of `χ ∂_t`, `χ ≥ 0` with compact support in the chart, `C^∞` off the axis and, near the axis, constant in `x`. It is a homeomorphism of `M`, `C¹` in the regular charts, which keeps the singular lines and moves points along vertical, hence time-like, curves.
If `S` is a slice, near a point of it the graph of `f`, and `χ = 1` in `t` over the range of `f` near the axis, then `φ_r(S)` is the graph of `f + rχ` there: near the axis `f` is only shifted, **so it does not matter that the slope of `f` may tend to 1 at the axis**, the difficulty left open by T-bbs-s7-cylindrical-general and by N43 § 1; away from the axis the slope is `≤ L < 1` on the compact support, and `r` small keeps it `< 1`.

*The push-off.* `S₀` is covered by the interiors of boxes `B_i`, locally finite. Composing the pushes with amplitudes `r_i` chosen one after the other, small, gives a homeomorphism `h` with `h(S₀)` a space-like surface of record, in any given neighbourhood of `S₀`, `S₀ ⊆ I⁻(h(S₀))`, disjoint from it. For compact `S₀` the composition is finite. In general the displacements are bounded by `2^{−i}` times a distance, so that near each point only finitely many pushes act; `M` is second countable
([l] `secondCountableTopology_of_components_of_isCauchySurface`). Down-pushes give `S₋`. The family `r ↦ h_r(S₀)`, all amplitudes multiplied by `r ∈ [0, 1]`, is strictly increasing and gives `slab ≃ₜ S₀ × ]0, 1[`.

*The caps.* `S₊` divides `M`: what is above it is `h` of what is above `S₀`; a causal curve crosses a space-like graph upwards only. So a curve from `p` to a point of `S₊` stays between `S₀` and `S₊`. In the chart at `p` such a curve cannot cross an annulus of width `δ` if the slab has height `ε < (1 − L)δ` there. So `I⁺(p) ∩ S₊` is the local one, `{d(a, x) − f(x) < ε}`, `p = (f(a), a)`, which is star-shaped about `a`, since `d` grows along a ray with speed 1 and `f` less: an open disc.
`U = {|x| < ρ, |t − f(x)| < ε}` is the ball. Strong causality of `M` is not used, contrary to N48 § 2.

*The retraction* (DEC-291). Let `H` be the infinite iteration of an isotopy `h_r` that moves every point of `M`. The track of a point is a causal curve without future limit, since a limit would be a fixed point of `h`. So from a point below `S₀` it meets the Cauchy surface `S₀`, and so it crosses `S₋` on the way; it crosses `S₋` once, at a time that depends continuously on the point. This gives a strong deformation retraction of `M` on the closed slab, with no flow tangent to anything and no global hyperbolicity in the sense of lean-causal.

*What must be ruled:* the class. The remark is printed for « a singular spacetime »; the local half is for particle structures. A slice of record is a Cauchy surface (DEC-292). **[r]** At a point of a line without future the remark has no meaning, `I⁺(p)` being empty and `∂₊C` a disc.

*Size:* four dispatches (one push; the push-off with the slab; the caps; the retraction and the row). **[c]** the locally finite composition for non-compact `S₀` may cost one more. *Would be refuted* by a slice that has no push-off in some neighbourhood of itself.

**[r]** *Not a splitting.* Iterating `h` does not keep surfaces space-like: the slope may reach 1 after some steps, and with amplitudes adapted at each step the surfaces may stop before exhausting `M`. So `bbsprop:ghtime` and `bbscor:splitting` do not follow; after OQ-202 the levels are Geroch's, and « vertical lines » may come from disjoint tracks **[c]**.

### § 5. The corollary, l.3042–3050

After § 4, for `p` on a line. **[r]** (i) *Flat slices.* `S₊` may be taken equal to `t = δ` near `p`, over `{σ < 2δ}`: replace `f` by a `C¹` maximum of `f` and `g(σ)`, `g = δ` near the axis, then of slope `−c`, `c < 1` close to 1, below `f` at the edge of the chart since `f ≥ −σ₀ + η` there by compactness. A `C¹` maximum has as gradient a convex combination of the two, of norm `< 1`. (ii) *The collar.* The isometry of closed annuli of the key lemma is one element of `SO₀(1,2)` in charts near
each photon ([l] `GX.AnnulusIso.iso_suspension`), so it extends to an open neighbourhood of `closure D`: the local extensions agree, `C±` is compact. (iii) *The slice in `e(Σ)`.* Outside `J⁺(p₀)` take `Φ⁻¹{t = δ}`. Inside, over the end of `ℍ²₊(Σ)`, the plane `t = δ` is `r = r₀(ρ)`, decreasing to `0` at the photons; take the `C¹` minimum of `r₀` and a constant `c < δ`. It is `r = c` over the rest of `ℍ²₊(Σ)`, cone points included. It is space-like: with `τ = log tan(r/2)` the cone is conformal to `ℝ × ℍ²₊(Σ)` with the metric `−dτ² + g`, `τ₀ = τ(r₀(ρ))` has gradient `< 1`, and so has a `C¹` minimum of `τ₀` and a constant.
So `C₀` is cylindrical, base `ℂ`, and `C ∖ I^±(p) ≅ C₀ ∖ I^±(p₀)` by `Φ`. *Size:* three dispatches, the collar ready to start now. *Would be refuted* by a `c` such that the minimum is constant up to the photons; `r₀ → 0` excludes it.

### § 6. The other rows

*`bbsrem:defined_cauchy_surfaces_smooth`.* **[r]** A route by hand, in charts, after the first link of § 4. Let `S` be a Cauchy surface, closed, edgeless and acausal, near a point the graph of `u` with `|u(x) − u(y)| < d(x, y)`, no uniform constant. (1) *Uniform slope*, the only step with an idea: `v(x) = inf_y (u(y) + (1 − ε) d(x, y))` on a ball is `(1 − ε)`-Lipschitz, `v ≤ u`, and `u − v = o(ε)`, because the infimum is attained at `y → x` when `ε → 0`, by strictness and compactness. So `v + χ`, `χ` of slope `ε/2`,
positive on the half ball and `< 0` at the edge, is above `u` in the half ball and below it at the edge, and `max(u, v + χ)` is a surface of the same kind, uniform on the half ball, above `S`. Finitely many steps, or a locally finite sequence, since a maximum of uniform functions is uniform. (2) Then smoothing by convolution off the axis and, near the axis, the flat maximum of § 5 (i). (3) That the new surface `S′`, above `S` in a given neighbourhood of `S`, meets every inextensible causal curve: a curve that stays between them for ever has limit points if the slab is compact, a limit curve
through one of them stays above `S` and goes below it, which is absurd ([l] of lean-causal: `LimitCurves`); for a non-compact `S` the neighbourhood is to be chosen **[c]**. Three or four dispatches. One ruling: the class (particles; the metric form of « non-smooth Cauchy surface »).

*`bbslem:singstable`.* N43 § 1: no cone uniform along the lines, since `g′` may close up to `g₀` there. **[r]** The « if » half is true all the same, by a gain argument. In a tube about a line the space is static, `ℝ × cone`; let `g′` be wider than `g₀` by at least `w > 0` on the shell `ρ ≤ σ ≤ 2ρ`. Take `g₁` wider than `g₀` by `e` in the tube `σ ≤ ρ`, `e` much less than `w`. A `g₁`-causal curve that enters the tube and leaves it has a time deficit `≤ 2eρ` with respect to `g₀`, and crosses the shell twice, where `g′` gains `≥ wρ`. So a closed `g₁`-curve gives a closed `g′`-curve in `M*`, pushed off the line.
This is a new argument, not the printed one (« one can assume that `g′` dominates `g″` », which is not possible in general). It does not give the row: the « Therefore » needs the cited theorem and the reading of OQ-175.

*`bbscor:splitting`, `bbsprop:ghtime`.* After OQ-202 (§ 4). *`bbsrem:uniqueness_maximal_globally_hyperbolic`.* **[r]** T-bbs-s6-extension2 is not needed: it is enough to have, over one `(M, S)` with `S` compact, two Cauchy extensions, one with a particle at `p`, one with an interaction there, that have no common extension, by [l] uniqueness of the continuation along the line. It needs the forward surgery on a slab above `S` and that `S` is Cauchy in the result: three or four dispatches after § 5 **[c]**; and the word « maximal », for spacetimes with interactions, has no existence theorem, so the form of record is to be ruled.
*`bbsprop:pp`, `bbsthm:converse`, `bbsthm:stabletime`.* Each cites the theorem on which it rests ([barbtz1, barbtz2, bks]; [cpt]; [beem]); no change: whether a row may be certified with a cited theorem as a named input is a rule only the author can give. *`bbsrem:pospos`.* The general `γ₀` and photon are three dispatches, and the mark waits on « the positive way ».

### § 7. Order, choices, estimate

| target | row | after |
|---|---|---|
| T-bbs-s7-example-surgery | `bbsprop:example` | ruling (a) |
| T-bbs-metric-domination | `bbsdef:two_lorentzian_metrics_same`, `bbsdef:lorentzian_metric_stably_causal` | ruling (b) |
| T-bbs-s7-slice-push | none; opens three rows | — |
| T-bbs-s7-annulus-collar | none; for the corollary | — |
| T-bbs-s7-slice-pushoff | none | T-bbs-s7-slice-push |
| T-bbs-s7-cylindrical-caps | none | T-bbs-s7-slice-pushoff |
| T-bbs-s7-cylindrical-general | `bbsrem:itemize_spacelike_slice_through` | the two lines above, ruling (c) |
| T-bbs-s7-surgery-cor | `bbscor:hs_sphere_lemma_surgery_key_spacetime` | T-bbs-s7-cylindrical-caps, T-bbs-s7-annulus-collar |
| T-bbs-s6-cauchy-smooth | `bbsrem:defined_cauchy_surfaces_smooth` | T-bbs-s7-slice-push; to be split |

Rulings proposed for the master (DEC-213):
- **(a)** *BBS `bbsprop:example`: « a subset of `M` » is an open `M′ ∋ p₀`; the statement of record is § 2's theorem for every open `M′` in which the closed cones of `p₀` in `C₀` are closed, with (a) of § 2, that `M′` may contain everything outside a given neighbourhood of `p₀`, and (b), that the retract of the proof is such an `M′`. « Obtained by a surgery » is the relation of l.3053–3059 and l.3084–3088 between `M⁰` and `M′`, without « homeomorphic to `S × ℝ` » and without « retract », which the statement does not print and which do not hold
  for every `M̂` of the statement.* Ground: generality, the narrower reading being a corollary. If the master finds that « a surgery » means a slab `S × ℝ`, the row waits on § 4 for it and the author must add the hypothesis of a slice.
- **(b)** *BBS `bbsdef:two_lorentzian_metrics_same`, `bbsdef:lorentzian_metric_stably_causal`: of record on smooth Lorentzian metrics and tangent vectors, as printed; the relational notions of DEC-259 (c) stay those used in the statements on the singular `g₀`, and the rows say so.* Ground: the printed text.
- **(c)** *BBS § 7.2: « singular spacetime » is, in the remark and the corollary, a Hausdorff particle structure at `κ = −1` (« conical singularity », « conical singularities », l.2946, l.3064); DEC-292 is kept.* Ground: definitional; the remark has no meaning at a line without future.

Count without the author: 40 now; 43 after two dispatches; 45 after about seven more; 46 after about four more; 47 if the uniqueness remark closes **[c]**. The other twenty-one rows need an answer.

### What would settle this entry

- **§ 2:** the file. *Refuted* by a gluing that is not Hausdorff, or by an auditor who reads « a surgery » in l.3070 with the slab.
- **§ 3:** the file, and the ruling.
- **§ 4:** one push compiled at a line point. *Refuted* by a space-like surface of record whose shift by a constant near the axis is not one.
- **§ 5:** the collar compiled. **§ 6:** step (1) for one ball.

## N69 (2026-12-24) — after `CylindricalBasis`: the retraction of `bbsrem:itemize_spacelike_slice_through` is compiled, by pushes that return for ever instead of a total push; what is false for the `S±` of the definition is a sentence on `S±`, not on `C`; `bbscor:hs_sphere_lemma_surgery_key_spacetime` and `bbsrem:defined_cauchy_surfaces_smooth` cut in closer-sized parts that share two tools, the replacement of a graph and radial graphs; the smoothing needs no convolution and no uniform slope, only a maximum of flat-topped caps

*The planner's entry (plan of 2026-12-24, BBS, sixty-second). No target is set `ready` here.
**[p]** quotes `papers/bbs/legacy/orig/colI_v1.tex`. **[l]** is in the strict library of lean-gx at `HEAD` 85497426. **[r]** is argued by hand; **[c]** is conjectured; **[k]** was compiled by the planner outside the repository,
0 `sorry`, standard axioms, `-DwarningAsError=true`. « dispatch » is one closer and its audit. No OQ row is decided. No earlier entry is edited; § 1 replaces « The retraction » of N68 § 4, § 3 replaces N68 § 5, § 4 replaces the first item of N68 § 6.*

### § 1. The two systems of tracks exist

What was left (audit of T-bbs-s7-cylindrical-caps): for a Cauchy surface of record `S₀`, a continuous `Ψ : ℝ × M → M`, `Ψ(0, z) = z`, `s ↦ Ψ(s, z)` causal for `s ≥ 0`, each `z` reaching `I⁺(S₀)`; and the same for the reversed Causality. The route planned one infinite composition `H` of pushes, then the iterates of `H`. Its riskiest step, the joint continuity of the infinite composition, can be avoided.

**[k]** *Proof.*
1. *One push, a map and not a homeomorphism.* `e` a static chart at `x`, `ρ > 0` with the closed ball of radius `ρ` about `e(x)` compact in the target, `ψ(q) = max(0, ρ − d(q, e(x)))`, and `g(u, ·)` equal to `(t, y) ↦ (t + λ(u) ψ(t, y), y)` in the chart, `λ(u) = max(0, min(1, u))`, to the identity elsewhere. The ball goes into itself, since a point moves by at most `ψ`; so `g` is continuous on `ℝ × M` ([l] `GX.SlicePush.continuous_conjFun`).
   `u ↦ g(u, z)` is vertical, hence causal; `g(u, ·) = id` for `u ≤ 0`, `g(u, ·) = g(1, ·)` for `u ≥ 1`; `g(1, z) ≠ z` for `z` in the open ball `V`. No surface is used, which answers the remark that `IsPushBox` asks for one.
2. *The pushes return for ever.* `M` is second countable ([l] `GX.SlicePushOffSeq.secondCountableTopology_of_isCauchySurfaceFor`), so countably many `V_i` cover it. Take a sequence `n ↦ i(n)` that takes each value infinitely often. During `[n, n + 1]` the push `i(n)` acts, on the point where the ones before have brought `z`. Up to a given time finitely many pushes have acted: `Ψ` is continuous **with no local finiteness, no exhaustion function, no small amplitude**.
3. *No track has a limit.* If `Ψ(s, z) → w`, let `w ∈ V_i`. At the infinitely many `n` with `i(n) = i`, `g_i(1, Ψ(n, z)) = Ψ(n + 1, z)`; in the limit `g_i(1, w) = w`, which 1 excludes. No total map `H`, and no « `w ≪ w` ».
4. *It meets `S₀`.* Do the same for the reversed Causality, `Φ`. The curve `s ↦ Φ(−s, z)` for `s ≤ 0`, `Ψ(s, z)` for `s ≥ 0`, is causal and has no limit at either end, so it is inextensible (lean-causal `Causal.LineDevelopment.inextensible_of_not_tendsto`) and meets `S₀`. If it does so at `s ≤ 0`, then `z` itself is on `S₀` or in `I⁺(S₀)`. After a time at which the track is on `S₀` it is on `S₀` at the same point or in `I⁺(S₀)`; the first for ever would be a limit.

With the auditor's `slab_retracts`, `cover` and `both_bullets_of_clocks` the whole statement of record compiles, in one theorem: `A` a Hausdorff particle structure, `S₀` a Cauchy surface of record with countably many components, `S₀ ≃ₜ T`, `p ∈ S₀`: the cylindrical neighbourhoods of `p` form a fundamental family, and every neighbourhood of `p` contains one, with slices `S₋`, `S₊`, and an open `M′ ≃ₜ T × ℝ` of frontier `S₋ ∪ S₊ ⊇ ∂±C`,
whose closure is a strong deformation retract of `M` and which is itself a weak one. Text: `/tmp/bbsplan.niHP/all.lean`, 675 lines, 340 of them the four steps above (`c.lean`); sha256 `d04a5152cadf662840eed5f22b732f35dcb68e865d9bd2972d921f940336d232`. It is a probe, not audited. *Left for the closer:* the file, its header, an instance on a non-compact slice with a point on a particle, the row.

M = I⁻(S₀) ∪ S₀ ∪ I⁺(S₀) is the auditor's `cover`; it is also step 4 read at `s = 0`.

### § 2. The readings, and an example

**The example, in full.** The evidence of T-bbs-s7-cylindrical-general said that « for each cylindrical neighbourhood » is false. **[r]** What is false is this: *for each cylindrical `C` and each pair `S₋`, `S₊` as in the definition, `S±` bound a slab whose closure is a deformation retract of `M`.*
- *`M`.* `S` is the cover of a closed hyperbolic surface of genus 2 with group `ℤ²`, from the map to `H₁` of one of its two handles: a plane with one handle in each unit square, one end, infinite genus. `M(S)`, `−dt² + cos²(t) g`, is `ℝ × S` with `−ds² + g` up to a factor; `M = {|s| < c}`. It is a regular AdS spacetime, homeomorphic to `S × ℝ`; `S` is complete, so along an inextensible causal curve `s` goes from `−c` to `c`: `S₀ = {s = 0}` is a Cauchy surface of record.
- *`S±`.* `x : S → ℝ` smooth, `x(γz) = x(z) + m` for `γ = (m, n) ∈ ℤ²`; its gradient is bounded, by cocompactness. Place the handles in `{5/8 < x < 7/8}` modulo 1, with `x` a coordinate of the plane elsewhere. `S₊` is the graph of `f₊ = α₊(x)` over `{x < 1/2}`, `S₋` that of `f₋ = α₋(x)` over `{x < 1/4}`: `α₊ = c/2` for `x ≤ 0`, decreasing to `−c` as `x → 1/2`, `α₊ ≥ 0` for `x ≤ 1/4`; `α₋ = −c/2` for `x ≤ 0`, decreasing to `−c` as `x → 1/4`. The slopes of `α±` are `O(c)`, so `|∇f±| < 1` for `c` small.
- *They are slices of the definition.* Closed in `M`, since `f± → −c` at the edge of their domains; smooth graphs of slope `< 1`, so space-like, locally acausal and edgeless; disjoint, `f₋ ≤ −c/2 < 0 ≤ f₊` on `{x < 1/4}`; `S₋ ⊆ I⁻(S₊)`, along vertical lines. `{x < 1/2}` and `{x < 1/4}` have one end and infinite genus, hence are homeomorphic to `S` (the classification of surfaces).
- *`C`.* `p = (0, a)` with `x(a) ≤ −1`, `c` smaller than the injectivity radius and than the distance from `a` to `{x = 0}`, `C = {|s| < c/2, d(·, a) < R}`, `c/2 < R < c`. Over the ball of radius `c` about `a`, `S± = {s = ±c/2}`; so `C` is cylindrical, with these `S±`.
- *No slab.* An open `M′` with frontier `S₋ ∪ S₊` is a union of components of `M ∖ (S₋ ∪ S₊)`, and connected if `M′ ≃ T × ℝ`; the only component with this frontier is `M′ = {x < 1/2, s < f₊, and s > f₋ where x < 1/4}`. It is homeomorphic to `S × ℝ`, but its closure projects into `{x < 1/2}`: a closed curve of a handle at `x ≈ 3/4`, which meets another closed curve once, is not homotopic in `M` to a curve of the closure. So the closure is not a deformation retract of `M`.

This `C` is also cylindrical for the levels `{s = ±c/2}`, for which the slab is right. **[c]** So « for each cylindrical `C` there are slices `S±` *carrying its caps* and a slab » is neither refuted nor proved: the caps of a `C` that is not relatively compact may run to the end of `M`. The statement of § 1 says « arbitrarily small `C`, with their `S±` ». The remark prints no quantifier (l.3038: « There is an open retract $M'$ of $M$ whose boundary is $S_-\cup S_+$. »), so this is a choice, not a correction.

**Draft ruling (for T-bbs-s7-cylindrical-general).**
> BBS § 7.2, bbsrem:itemize_spacelike_slice_through (l.3031–3040), after T-bbs-s7-cylindrical-general; DEC-269, DEC-291, DEC-292 kept.
> *Facts.* The definition (l.3019–3029) is printed for « a singular spacetime homeomorphic to `S × ℝ` » and `p ∈ M`; its slices are « closed spacelike slices `S₋`, `S₊` homeomorphic to `S` »; the remark is « If a spacelike slice through `p` exists then cylindrical neighborhoods form a fundamental family of neighborhoods. There is an open retract `M′` of `M` whose boundary is `S₋ ∪ S₊`. » Nothing is printed on the components of `S`, on its countability, or on which `S±` the second sentence speaks of. The section opens (l.2946) with « a spacetime with conical singularity ».
> At a point of a line without future `I⁺(p)` is empty (l.538–546), so `∂₊C` is not a disc and no cylindrical neighbourhood exists. `S₀ ≃ T` does not follow from `M ≃ T × ℝ` (by hand: a pair of pants and a torus less a point have homeomorphic products with `ℝ`).
> *Choices.* (a) « Singular spacetime » is here a Hausdorff particle structure at `κ = −1`: every singular point is on a time-like singular line, of any cone angle. An `M` with a line of another kind, or an interaction, away from the slice is not covered; the row says so. (b) « Homeomorphic to `S` » is said, of the slices, with `S` the topological type `T` of the slice through `p`; `M ≃ T × ℝ` is then not a hypothesis. (c) `S₀` has countably many components, which holds for every second countable `S`.
> (d) The second sentence is said of arbitrarily small `C`, `S±` being chosen with `C`. It is false for every pair `S±` of the definition (by hand, papers/bbs/NOTES-3+1.md N69 § 2); that it holds for every `C`, `S±` being chosen after `C`, is not claimed. (e) « Open retract » is DEC-291's form.
> *Mark:* bbsrem:itemize_spacelike_slice_through.

(b), (c), (d) are choices of definition. (a) leaves cases out, and the master should weigh it: if DEC-213 does not cover it, it is question 1 of § 7.

### § 3. The corollary, l.3042–3050

[p] « Let $\Sigma$ be a HS-sphere as in Lemma \ref{surgery-key}. Given an $AdS$ spacetime $M$ homeomorphic to $S\times\mathbb R$ containing a particle of angle $\theta$, let us fix a point $p$ on it and suppose that a spacelike slice through $p$ exists. There is a cylindrical neighborhood $C$ of $p$ and a cylindrical neighborhood $C_0$ of the interaction point $p_0$ in $e(\Sigma)$ such that $C\setminus ( I^+(p)\cup I^-(p))$ is isometric to $C_0\setminus(I^+(p_0)\cup I^-(p_0))$. »

**[r]** *Notation.* `𝒫_θ = ℝ × SphHemiCone θ`, `(t, σ, φ)`, `p = (0, apex)`, `I^±(p) = {±t > σ}`. The Lorentzian distance `d` to `p` in `I^±(p)` is `cos d = cos t / cos σ`; the direction of a point of `I⁺(p)` is at distance `η` from the axis in `ℍ²`, `tanh η = sin σ / sin t`.

*The surface over `ℍ²₊(Σ)` is a radial graph everywhere.* The level `{d = c}` is `{t = a_c(σ)}`, `a_c(σ) = arccos(cos c · cos σ)`. Its slope is `cos c sin σ / √(1 − cos²c cos²σ) < 1`, since `cos c < 1`. This holds in every `𝒫_α`, so also near a cone point `s` of `ℍ²₊(Σ)`, where `e(V_s)` is embedded in `𝒫_α`, `α` the cone angle at `s`, vertex to vertex, `d` to `d`: **the cone points need no separate argument**, and log tan of N68 § 5 is not needed.
Let `F` be a `C¹` minimum of `δ` and `a_c`: `F = a_c` for `σ ≤ σ₁`, `F = δ` for `σ ≥ σ₂`, `σ₂ < δ`, `|F′| < 1`. Since `a_c(σ) > σ`, also `F > σ` for `σ < δ`. The graphs of `a_c` and `δ` cross where `cos σ = cos δ / cos c`; as `c → 0` this tends to `σ = δ`, and `tanh η = sin σ / sin F → 1`. So for `c` small, `F ≠ a_c` only over `{η > η₀}`, for any `η₀` given before: only in the collar.

*In `e(Σ)`.* `Ψ` the collar of [l] `GX.AnnulusCollar.surgery_key_collar`, on `{p₀} ∪ e(N)`. `S₊⁰ = Ψ⁻¹{t = F(σ)} ∪ {d = c, direction in ℍ²₊(Σ) ∖ N}`; on `I⁺(p₀) ∩ e(N)`, where `F = a_c`, the two agree. `S₋⁰` likewise. *What is needed is that `Ψ` keeps `d`.* **[r]** `Ψ` is `j ∘ [σ, r] ↦ [Θσ, ρ(σ) r]` in the proof of `exists_keyCollar`; the inner map is, near each point, one element of `SO₀(1,2)` on the developed vectors, so it keeps `Q` ([l] `GX.LiftedSingularHSStructure.valQ`), and `j` turns `Q` into `cos t / cos σ` (its formula is `GX.SurgeryKey.toParticle`). The collar is thus to be produced again with this clause; it does not follow from the statement of `IsKeyCollar` in one line.

*`C₀`.* `C₀` is what is between `S₋⁰` and `S₊⁰` and, off `I^±(p₀)`, in `Ψ⁻¹{σ < r}`, `r > δ`. Each ray from `p₀` leaves it once, at `ρ₀(q) > 0`, `ρ₀` continuous on `Σ`: `t` and `σ` increase along the rays of `𝒫_θ`, `d` along those of `ℍ²₊(Σ)`. So `C₀ ≃ {r < 1} ≃ ℝ³` (`Σ ≃ S²`, [l] `GX.suspHomeoR3`). `∂₊C₀ = {ρ₀(q) q, q ∈ ℍ²₊(Σ)} ≃ ℍ²₊(Σ) ≃ ℂ` ([l] `RegularPicture.disc_future`).
`S₊⁰ ≃ ℂ`: in the collar `S₊⁰` and `ℍ²₊(Σ)` are both annuli `[η₁, ·[ × (circle)`, and the same compact piece fills them; stretch the first on the second along `η`. So no Schoenflies theorem is used.

*In `M`.* `C = {|t| < δ, σ < r}` in a chart `M → 𝒫_θ` which is an isometry of record at `p`, which asks for `S± = {t = ±δ}` there. The push-offs are graphs of `f ± ε`, so first `S₀` is made flat near `p`: a surface `S₀′`, equal to `S₀` off a small ball, equal to `{t = 0}` near `p`. **[r]** `f(0) = 0`, `|f(y)| < σ(y)`, strictly, so `m = max_{σ ≤ R} |f| < R` by compactness. Step up: `f₁ = max(f, g₁)`, `g₁ = δ′` on `{σ ≤ R}`, `m < δ′ < R`, then of slope `−c`, below `f` at the edge of the ball if `R` is small. Step down, over `{σ < R}` only, where `f₁ = δ′`: `f₂ = min(f₁, g₂)`, `g₂ = 0` on `{σ ≤ R₂}`, then of slope `c`, `R₂ + δ′/c < R`, so that `f₂ = f₁` near `σ = R`.
Both with a `C¹` maximum or minimum. `S₀′` is acausal with sides, which is enough for [l] `GX.SlicePushOffSeq.exists_isPushOffSeq` and `GX.CylindricalCaps.isCylindrical_chartTube`; that it is Cauchy is not needed. Then `C ∩ I⁺(p) = {t > σ}` ([l] `GX.CylindricalCaps.mem_chart_of_le`), and `Ψ⁻¹` carries `C ∖ I^±(p)` on `C₀ ∖ I^±(p₀)`.

**Parts.**

| target | file | statement in short | now? |
|---|---|---|---|
| T-bbs-s7-graph-replace | `GX/Lorentz/GraphReplace.lean` | in a static chart, a sided surface that is the graph of `f` becomes that of `g`, `g = f` off a compact set, by a vertical homeomorphism of `M`; it keeps sides, and space-likeness if `g` has the clauses of record | yes |
| T-bbs-s7-radial-graph | `GX/Lorentz/RadialGraph.lean` | slopes of `G ∘ rad`; the `C¹` maximum; `a_c` and `F` | yes |
| T-bbs-s7-particle-chart | `GX/Lorentz/ParticleChart.lean` | the identity of `𝒫_θ` is a static chart; at a point of a particle of angle `θ`, `M` has a chart in `𝒫_θ` that is an isometry of record and a static chart | yes |
| T-bbs-s7-cone-value | `GX/BBS/ConeValue.lean` | `e(V_s) → 𝒫_α` for `s ∈ ℍ²±(Σ)`, and the collar, both keeping `d` | yes |
| T-bbs-s7-slice-flat | `GX/Lorentz/SliceFlat.lean` | `S₀′` | after the first two |
| T-bbs-s7-cone-slice | `GX/BBS/ConeSlice.lean` | `S±⁰`, `C₀` in `e(Σ)` | after the second and the fourth |
| T-bbs-s7-surgery-cor | `GX/BBS/SurgeryCorollary.lean` | the corollary | last, ruling below |

None of the first four touches a file of T-bbs-s7-cylindrical-general (`GX/Lorentz/CylindricalRetract.lean`) or needs it. *Riskiest steps:* that `e(V_s)` embeds in `𝒫_α` by a map of the library's form (the lifts near a singular point), and `S₊⁰ ≃ ℂ`. *Would be refuted* by an `F` whose graph leaves `I⁺(p)` for `σ < δ`; `a_c(σ) > σ` excludes it.

**Draft ruling (for T-bbs-s7-surgery-cor).**
> BBS § 7.2, « cylindrical neighborhood of the interaction point `p₀` in `e(Σ)` » (l.3047–3048); DEC-331 kept.
> *Facts.* The definition (l.3019–3029) is printed for « a singular spacetime homeomorphic to `S × ℝ` » and any point, with `I^±(p)`; the text gives no other for an interaction. `e(Σ)`, `Σ` a sphere, is homeomorphic to `ℝ³ = ℂ × ℝ`. In Lean `GX.SingularChartStructure.IsCylindrical` takes the relations of a Causality of `M`; the curves of record of an arbitrary `M` ask continuity only at an interaction, so that `p₀ ≪ p₀` and `I^±(p₀)` are not `e(ℍ²±(Σ))`; DEC-331 has the futures and pasts of the vertex, in a statement on `e(Σ)` itself, by own curves (`GX.LiftedSingularHSStructure.ownChronFuture`).
> *Choice.* The definition is stated once, for a relation `≪` on `M`: `U` open, `p ∈ U`, `U ≃ ℝ³`, `∂U ∩ {y | p ≪ y}` and `∂U ∩ {y | y ≪ p}` discs, and `S₋`, `S₊`, space-like surfaces of record, disjoint, `≃ T`, every point of `S₋` being `≪` a point of `S₊`, with the two equalities on the caps. For `≪` the relation of a Causality it is `IsCylindrical`, a theorem. At `p₀` in `e(Σ)` the relation is that of the own time-like curves, and `T = ℂ`. « Isometric » is DEC-335 (a)'s, for a bijection of the two sets.
> The class and the slice of `M` are those of the ruling on the remark; « a particle of angle `θ` » is a singular point whose link is time-like of cone angle `θ`. `θ` is the angle of `C₊`; `θ ≥ 2π` is allowed.
> *Mark:* bbscor:hs_sphere_lemma_surgery_key_spacetime.

### § 4. `bbsrem:defined_cauchy_surfaces_smooth`, l.2469–2474

[p] « We defined Cauchy surfaces as smooth objects for further requirements in this paper, but this definition can be generalized for non-smooth locally achronal closed subsets. This more general definition leads to the same notion of globally hyperbolic spacetimes, i.e. singular spacetimes admitting a non-smooth Cauchy surface also admits a smooth one. »

It can start now, by three parts, two of them § 3's. **[r]** `S` closed, locally achronal, acausal and achronal, met exactly once by every inextensible causal curve: IsCauchySurfaceFor with « closed, locally achronal » in the place of « space-like surface ». `M` second countable.

*(1) Sides and graphs.* Every `z` is in `I⁻(S) ∪ S ∪ I⁺(S)`: extend a vertical segment through `z` to an inextensible causal curve; it meets `S` at some `s`, and if `s` is after `z` then `z ≪ v ≤ s` with `v` on the segment, or `s` is on it. So [l] `GX.SlicePushOff.future_clause` gives `IsSided C S I⁻(S) I⁺(S)`. In a static chart each short vertical line about a point of `S` goes from `I⁻(S)` to `I⁺(S)`, so meets `S`, once; two points of a small ball with `|u(y) − u(y′)| ≥ d(y, y′)` would be causally related. `S` is a strict graph. No lemma on closed `J^±(S)` and no causality of `M` is used.

*(2) The trap.* `S` has a neighbourhood `O₀` such that a causal curve that is in `(S ∪ I⁺(S)) ∩ O₀` from some time on converges in the future. This is the argument in the text of T-bbs-s7-slice-pushoff-cauchy: `O₀` is covered by the tubes `{d(y, a) < ρ/8, |t − u| < η}` of a locally finite family of charts, less the compact sets `{d(y, a) ≤ ρ/2, η ≤ |t − u| ≤ ρ/4}`. To go from `ρ/8` to `ρ/2` in one chart, `t − u` must grow by `m = min (d(y, y′) − |u(y) − u(y′)|)`, over `d(y, y′) ≥ 3ρ/8`, and `m > η`. In one chart, `t` is monotone and bounded and `d ≤ Δt`, so the curve converges.
A curve with a limit is continued beyond it by a vertical segment. So: **every surface `S′` with sides `P′`, `F′`, `P′ ∪ S′ ∪ F′ = M`, `S ⊆ S′ ∪ P′`, with `(S ∪ I⁺(S)) ∩ (S′ ∪ P′) ⊆ O₀`, is met by every inextensible causal curve.** For the push-offs `S±` it is the target as it was; for (3) it is what is needed, and `S` may be rough.

*(3) The smoothing.* N68 § 6 made the slope uniform and then smoothed by convolution. Neither is needed. At `q ∈ S`, graph of `u` near `q = (u(a), a)`, take the *cap* `w = G(d(·, a))`: `G = u(a) + h` near 0, then of slope `−c`. By strictness and compactness `u(y) − u(a) + R > 0` on `d(y, a) = R`, so for `h` small and `c` near 1, `w < u` near the edge, `w > u` near `a`. `w` is `C¹` of slope `≤ c < 1`, and flat at its centre, which may be a line point. Take a locally finite sequence of caps `w_k` whose nuclei `{t < w_k}` cover `S`; only the cap centred on it contains a given singular point of `S`.
Replace the surfaces one after the other: `u_{k+1} = M_{η_k}(u_k, w_k)` in chart `k`, `M_η` a `C¹` maximum, equal to the maximum where the two differ by `η` or more (§ 3's two tools). Let `R_k` be the points of `S_k` where the clauses of record fail ([l] `GX.SlicePush.ClausesAt`). Where `w_k > u_k + η_k` the new surface is that of `w_k`: good. Where `S_k` is good the new one is good. So a point of `R_{k+1}` comes from one of `R_k`, moved up by at most `η_k`; if `Σ η_k` is small near each compact set, it stays in the union of slightly smaller nuclei; and it is not in the nucleus `k`, which the new surface is above. At the end `R = ∅`.
`S′ = H(S)`, `H` an infinite composition of vertical homeomorphisms with locally finite supports, controlled by an exhaustion function as in [l] `GX.SlicePushOffSeq.IsPushRoom`. Its sides pass to the limit, it is a space-like surface of record ([l] `isSpacelikeSurface_of_local`), in `O₀`, and Cauchy by (2). *Would be refuted* by a strict graph under no cap; the minimum over the sphere of radius `R` excludes it.

| target | file | after |
|---|---|---|
| T-bbs-s7-slice-pushoff-cauchy, restated: (1) and (2) | `GX/Lorentz/CauchyTrap.lean` | nothing: now |
| T-bbs-s6-cauchy-smooth: (3) and the row | `GX/Lorentz/CauchySmoothing.lean` | that one, T-bbs-s7-graph-replace, T-bbs-s7-radial-graph |

*Riskiest step:* the bookkeeping of `R_k` in the infinite sequence; the closer may close `S` compact first and say so.

**Draft ruling.**
> BBS § 6.4, bbsrem:defined_cauchy_surfaces_smooth (l.2469–2474). *Facts.* The remark prints « non-smooth locally achronal closed subsets » and « singular spacetimes »; it repeats neither « acausal » nor « intersects every inextendible causal curve ». *Choices.* (a) A non-smooth Cauchy surface is, of record, IsCauchySurfaceFor (DEC-269 (a)) with « closed, locally achronal » in the place of « space-like surface », the other clauses kept. (b) The class is that of particle structures at `κ = −1`, Hausdorff and second countable. (c) « The same notion » is: one exists if and only if a Cauchy surface of record exists; the converse direction is immediate. *Mark:* the row.

### § 5. T-bbs-s7-example-slab, T-bbs-s7-slice-pushoff-cauchy

*T-bbs-s7-slice-pushoff-cauchy* is now useful: (1) and (2) of § 4 are its generalisation, and `bbsrem:defined_cauchy_surfaces_smooth` stops without it. It goes before T-bbs-s6-cauchy-smooth and can start now.

*T-bbs-s7-example-slab* gives no row without the author: its hypothesis, a slice through the interaction, is not printed in the proposition (l.3063–3071). It stays planned, after T-bbs-s7-surgery-cor, whose `S±⁰` it uses; not to be dispatched before the answer to question 2.

### § 6. The other open rows

**[r]** Nothing else closes without the author.
- *`bbsrem:uniqueness_maximal_globally_hyperbolic`* (l.2767–2771). The surgery forwards after T-bbs-s7-surgery-cor; that `S` is Cauchy in the result, where the trap (2) of § 4 helps, for the class with one interaction; two extensions without a common one. Three or four dispatches **[c]**. The printed sentence is on « the maximal globally hyperbolic AdS extension »; with interactions allowed no maximal one is proved to exist. Non-uniqueness of extensions with no common extension can be proved; that this is what the sentence says is question 3.
- *`bbscor:splitting`.* § 1 gives continuous systems of causal tracks, not a flow: two tracks may meet, and a track rests at times. It does not give « every vertical line is a singular line or a time-like line ». With homeomorphisms in the place of the maps the tracks would be those of an isotopy, which depends on `s`; two of them still may meet. No change.
- *`bbsprop:ghtime`, `bbsprop:extension2`.* Global hyperbolicity from a Cauchy surface is proved in lean-causal's scaffold (`T-abs-cauchy-closed-order`); its graduation is OQ-202, open. Then a port to a later pin, one or two dispatches for `bbsprop:extension2`; `bbsprop:ghtime` waits also on the reading of its levels. § 4 makes each level smoothable, one at a time, not the family. The route of N67 § 3, without the graduation, repeats lemmas that the author is being asked about; not proposed while OQ-202 is open.
- *`bbslem:singstable`, `bbsrem:stablecausal`* : OQ-175. *`bbsthm:stabletime`, `bbsthm:converse`, `bbsprop:pp`* : they rest on cited theorems. *§§ 3 and 5* : OQ-179, OQ-176, OQ-193, and the questions of N67 and N68. No new tool bears on them.

**Closure without the author:** 42 now; 43 after one dispatch, whose mathematics is compiled; 44 after four more, two of them the shared tools (T-bbs-s7-graph-replace, T-bbs-s7-radial-graph, T-bbs-s7-slice-pushoff-cauchy, T-bbs-s6-cauchy-smooth, the last perhaps two); 45 after five more for the corollary. **45 of 68**, in ten or eleven dispatches, if the master takes the rulings of §§ 2–4 under DEC-213. A 46th needs question 3. The remaining twenty-two or twenty-three rows need an answer.

First wave: T-bbs-s7-cylindrical-general, T-bbs-s7-graph-replace, T-bbs-s7-radial-graph. Second: T-bbs-s7-slice-pushoff-cauchy, T-bbs-s7-particle-chart, T-bbs-s7-cone-value. Third: T-bbs-s6-cauchy-smooth, T-bbs-s7-slice-flat, T-bbs-s7-cone-slice. Fourth: T-bbs-s7-surgery-cor. All the files are new and distinct.

### § 7. Questions for the author

1. *(Only if the master does not take § 2 (a).)* May « singular spacetime » in § 7.2 be read as « spacetime whose singular lines are all massive particles »? Yes or no.
2. `bbsprop:example` (l.3063–3071): may the hypothesis that a space-like slice passes through the interaction be added to the statement? (Without it there may be no cylindrical neighbourhood of the interaction, by hand, N68 § 1.) Yes or no.
3. `bbsrem:uniqueness_maximal_globally_hyperbolic` (l.2767–2768): is the claim established by two globally hyperbolic extensions of one spacetime with a Cauchy surface, one of them with an interaction, that have no common extension, no maximal extension being constructed? Yes or no.

### What would settle this entry

- **§ 1:** the file and its audit; the probe already compiles. **§ 2:** the ruling; the example is not needed for it.
- **§ 3:** `Ψ` with its clause on `d`, and one cone point `s`. *Refuted* if `e(V_s)` has no embedding in `𝒫_α` that sends `d` to `d`.
- **§ 4:** one step `u ↦ M_η(u, w)` with the sides kept, compiled. *Refuted* by a rough point that no nucleus catches.

## N70 (2026-12-24) — after `SurgeryCorollary` and `SmoothSlices`: `bbsprop:extension2` is compiled, by a descent in static charts that needs neither strong causality nor lean-causal's engine; `bbsprop:ghtime` with smooth levels and `bbscor:splitting` have routes that need no gradient, no flow and no metric; the slice of § 7.2 need only be acausal for the first sentence and the corollary, while the second sentence is false for an acausal slice even when `M ≃ S × ℝ`, by hand, and what it needs is that the slice be a homotopy equivalence; the 25 open rows, and what each question to the author costs and releases

*The planner's entry (plan of 2026-12-24, BBS, sixty-third).
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`. **[l]** is in the strict library of lean-gx at `HEAD` 2888dd52. **[r]** is argued by hand; **[c]** is conjectured; **[k]** was compiled by the planner outside the repository,
0 `sorry`, standard axioms, `-DwarningAsError=true`, and is not audited. « dispatch » is one closer and its audit. No OQ row is decided. No earlier entry is edited; § 1 replaces N67 § 3, § 2 replaces what N68 § 4 (« Not a splitting ») and N69 § 6 say of `bbsprop:ghtime` and `bbscor:splitting`.*

### § 1. One Cauchy surface gives compact diamonds: `bbsprop:extension2`

**[k]** Text: `/tmp/bbsplan63/gh.lean`, 891 lines, sha256 `c737bb9e04fa68781bbcb9fd50bfb03c65c213e48f595463fa18df6e28cbe363`; its last theorem, `Probe.extension2`, is the statement of the row for DEC-279's class. `M` Hausdorff, second countable; of `C` it uses four properties (`Good`): causally arc-connected, push-up, locally static, pushable. A particle structure at `κ = −1` has them ([l]). « Cauchy » is « achronal, met exactly once by every inextensible causal curve », smooth or not.

1. *Descent.* `S` Cauchy, `B` closed, `B ⊆ I⁺(S)`, `z ∈ B`. There are `q ∈ B`, `q ≤ z`, and an open `N ∋ q` such that no `y ∈ B`, `y ≠ q`, has `y ≤_N q`. Proof: if not, take countably many boxes of static charts that cover `M`, each returning for ever, as in N69 § 1; at each step go down in the box, inside `B`, to a point of least `t`, which exists by compactness. The curve so made has no limit: at a limit `w ∈ B` a point `y ∈ B` below `w` in the box would have been reached. So it is inextensible, and it meets `S` ([l] `GX.CylindricalRetract.reach`): absurd. Only the local relation `≤_N` is used, which is why strong causality is not needed.
2. *Upper envelope.* The frontier of `I⁻(S) ∪ I⁻(S′)` is Cauchy.
3. *Raising.* In a static chart, if the disc `{t = β, k d(y, a) ≤ τ − β}`, `0 < k < 1`, is in `I⁻(S)`, the frontier of `I⁻(S) ∪ {β < t < τ − k d(y, a)}` is Cauchy. Two and three rest on one criterion: the frontier of an open `P` is Cauchy as soon as `x ≤ y`, `y ∈ closure P` give `x = y` or `x ∈ P`, and every inextensible causal curve has a point in `P` and a point off `P`.
4. *Above every point there is a Cauchy surface.* The points that are under one form an open past set `R`. If `q` has its strict local past in `R`, a compact disc below it is in `R`, hence under one surface by 2, which 3 raises above `q`. So the closed set `M ∖ R`, in `I⁺(S)`, has no point as in 1: it is empty. The same below.
5. *Diamonds.* For an ultrafilter `f` on `J⁺(p) ∩ J⁻(q)` let `B` be the closed set of the `y` such that `J⁻(V) ∈ f` for every neighbourhood `V` of `y`. It contains `q` and is in `closure J⁺(p)`, which is in the future of a Cauchy surface by 4. At the point of `B` given by 1, either `f` converges in a box, or the causal curves cross its boundary at points with a limit in `B`, lower: excluded. With `f` the principal ultrafilter of `p` the same argument shows `J⁺(p)` closed. So the diamonds are compact.
6. `C.GloballyHyperbolic` gives (K) ([l] `noCorrCausal_of_globallyHyperbolic`), and (K) gives the row ([l] `exists_isIso_of_isMax_of_cauchy`).

*What this has to do with OQ-202.* The proof imports nothing from `CausalScaffold`, copies none of its lemmas, graduates nothing, and says nothing of `theo:geroch`, nor of its mark. The objection of N41 § 7 and N67 § 3, a duplicate of the engine, does not apply: the argument is another one. OQ-202 names T-bbs-s6-cauchy-sc-assembly and T-bbs-s6-cbg-causal-inputs among what it blocks; with this route they no longer wait on it. The master may correct that column; the question itself is unchanged.

*Left for the closer:* the files, a header, an instance (`ℝ × HypPlaneCone θ` less a point is not globally hyperbolic, so it has no Cauchy surface), the row. The class is the one of record (DEC-279, DEC-286). *Would be refuted* by an auditor who finds that the statement of record is not the printed one; the mathematics is compiled.

### § 2. `bbsprop:ghtime` and `bbscor:splitting`

[p] l.2478–2484: « Let $M$ be a singular AdS spacetime without interaction and with singular set reduced to massive particles. Assume that $M$ is globally hyperbolic. Then $M$ admits a time function $T: M \to \RR$ such that every level $T^{-1}(t)$ is a Cauchy surface. » [p] l.2554–2557: « If $(M, g_0)$ is globally hyperbolic, there is a decomposition $M \approx S \times \RR$ where every level $S \times \{ \ast \}$ is a Cauchy surface, and very vertical line $\{ \ast \} \times \RR$ is a singular line or a time-like line. »

*A locally finite sequence of disjoint surfaces does not give it by itself.* § 1 gives smooth disjoint Cauchy surfaces `(S_n)`, `n ∈ ℤ`, that exhaust `M`. Between `S_n` and `S_{n+1}` an interpolation by pushes may stall when `S` is not compact (N68 § 4), and an average of two functions is no answer. Two other constructions work.

**[r]** *The time function.* § 1 and [l] `exists_cauchyTimeFunction` give a time function `T₀` whose levels are Cauchy, not smooth. That already is the statement of T-bbs-s6-ghtime, whose levels are the author's to accept. For smooth ones, no question is needed:
- *Step functions.* For `z ∈ M` there is a continuous `τ : M → [0, 1]`, non-decreasing along the causal curves, `0` below a Cauchy surface `S₀`, `1` above a Cauchy surface `S`, `C^∞` off the lines with `dτ(v) ≥ 0` for `v` causal, and `dτ(v) > 0` for `v ≠ 0` causal at the regular points near `z`, `τ` strictly increasing near `z`. Take `S = T₀⁻¹(T₀(z) + η)`, `S₀ = T₀⁻¹(T₀(z) − η)`. A *cap under `S`* is `{t > w(y)} ∩ J⁻(S)`, `w = G(d(·, a))` flat at `a`, then of slope `c < 1`, above `S` at the edge of the chart: possible because `S` is a strict graph ([l] `GX.SmoothGraph.exists_cap`, in the reversed time). `f = g(t − w)`, `g` smooth, `0` for `t ≤ w`, increasing after, extended by `0`, is continuous on `J⁻(S)` and increases along the causal curves of `J⁻(S)`, which do not leave the cap upwards. Let `F` be a locally finite sum of such `f`, in caps above `S₀`, with `F ≥ 2` on `S`. Then `τ = ψ ∘ F` on `J⁻(S)`, `ψ` smooth, `ψ′ > 0` on `]0, 1[`, `ψ = 1` on `[1, ∞[`, and `τ = 1` above `S`: it is smooth across `S`, being `1` near it. The first cap is about the vertical of `z`, the others avoid `z`, and `g` is chosen so that `F(z) = 1/2`. The surface `S` may be rough.
- *Sum.* Countably many `τ_k` whose strict regions cover `M`; `T = Σ c_k τ_k`, `c_k > 0` small enough for all the derivatives to converge on each compact set of a countable atlas of the regular part (mathlib `contDiff_tsum_of_eventually`, after a cut-off). `T` is strictly increasing along the causal curves. Along an inextensible one each `τ_k` goes from `0` to `1`, so `T` goes from `0` to `Σ c_k`: **every level is Cauchy, with no exhaustion and no properness**. Off the lines `dT(v) > 0` for `v` causal, so a level is, in a static chart, a `C^∞` graph of slope `< 1`; on the lines it has the clauses of l.2368. Compose with a diffeomorphism of `]0, Σ c_k[` on `ℝ`.
So the levels are of record and `C^∞` off the lines (`IsSmoothCauchySurfaceFor`). OQ-202 is not used, and the question of T-bbs-s6-ghtime has no object if this is proved. *Would be refuted* by a cap that a causal curve of `J⁻(S)` leaves through its side; `c < 1` and `w > S` at the edge exclude it.

**[r]** *The decomposition.* The raising of § 1.3 adds a *lens*, `{t < τ − k d(y, a)} ∖ I⁻(S)`, in one chart; its verticals `y` constant go from `S` to the new surface, continuously.
- Finitely many raisings starting from a given `S₀` go above any compact set: § 1.4 again, with « reached from `S₀` by finitely many raisings »; two such surfaces have an envelope of the same kind, since a raising that is allowed over `S` is allowed over every surface above it.
- So there are surfaces `Σ_n`, `n ∈ ℤ`, `Σ₀ = S₀`, each the raising of the one before, exhausting `M`; each compact set meets finitely many lenses. The verticals of the lenses, end to end, are chronological curves, one through each point, each inextensible. A box at a regular point has no singular point, a box at a singular point is centred on it, so a curve that has a singular point is a singular line.
- `π : M → S₀`, the point of `S₀` on the curve, is a locally finite composition of vertical collapses, hence continuous. `(π, T) : M → S₀ × ℝ`, `T` the function above and `S₀ = T⁻¹(0)`, is a continuous bijection; the preimage of `K × [a, b]` is closed in `J^±(K) ∩ {a ≤ T ≤ b}`, compact by global hyperbolicity: a homeomorphism.
No flow is integrated, no tangent vector is used. « `≈` » is then a homeomorphism, which is a reading: the proof of the text says « diffeomorphism » (l.2574) for the smooth atlas of l.2284 ff. *Would be refuted* by lenses that accumulate; the exhaustion excludes it.

Five dispatches in all from § 1 to the two rows: step functions (now), the sum and the levels; lenses, the decomposition; perhaps one more for the sum **[c]**.

### § 3. The slice of § 7.2: acausal, or Cauchy, or what

The second opinions of T-bbs-s7-smooth-slices and T-bbs-s7-surgery-cor are right to hold the two rows. Agreed: the theorems for an acausal slice go first among the targets on § 7.2.

**Sentence (1) and the corollary.** Compiled by the auditor for `S₀` `C^∞`, closed, space-like, acausal, achronal (probe). **[r]** Two extensions, for the same dispatch if short. (i) `S₀` rough: work in the open set `P ∪ S₀ ∪ F` of [l] `isSided_of_isAcausal`, where the sides fill; [l] `exists_smoothing` asks nothing else, « Cauchy » being used only by `exists_obstacle`. (ii) *The class of `M`.* If the points of `S₀` are regular or on particles, everything happens in `particleLocus`, between push-offs as near `S₀` as one likes, and a causal curve of `M` between two of them stays there. So (1) and the corollary should hold whatever the other lines of `M` are, off `S₀`: for them OQ-211 is only about the lines that the slice crosses.

**Sentence (2) is false for an acausal slice, `M ≃ S × ℝ` included. [r]**
- *`M`.* In a static chart `ℝ × D²` of ũAdS₃ (conformally `−dt² + g`; everything is small) let `R` be an open solid torus around a hole in the `(t, x)` plane: two vertical arms joined above and below. Each arm is `D × ]t₀, t₁[`, tall with respect to the diameter of the disc `D`. Remove from the left arm a closed chimney `D′ × [b, …[`, `D′` a closed disc inside `D`, from a height `b` in the upper part of the arm up to the outside of `R`, through the bend. `M = R ∖ chimney` is an open solid torus still, a closed ball attached to the exterior being removed: `M ≃ D² × S¹ ≃ annulus × ℝ`. It is regular and connected.
- *`S₀`.* The left component of `{t = h} ∩ M`, `h > b` well above `b` and well below the top of the arm: `S₀ = (D ∖ D′) × {h}`, an annulus, closed in `M`, `C^∞`, space-like, acausal since `t` increases along the causal curves of `M`. So `S₀ ≃ S`, `M ≃ S × ℝ`, `S` the annulus.
- *No slab.* `π₁(M) = ℤ` is generated by a loop around the hole. A space-like surface `S₊` of `M`, closed, that has a point in the middle of the lower part `Q` of the left arm, contains there a graph over the whole of `D`: along a segment of `D` the surface lifts, and `t` changes less than the length. Let `U ∋ p` be a small cylindrical neighbourhood, `S±` its slices. `S₊` passes near `p`. Go around the chimney along it: either it closes up after one turn, or it is a spiral, which goes down by turns of height less than the length of a turn, cannot accumulate, `S₊` being closed and embedded, and so arrives just below `b`, where it is a graph over `D` and closes up: absurd. So `S₊`, connected, is an annulus `(D ∖ D′) × {·}` up to a small variation of `t`, and so is `S₋`. A loop around the hole crosses each once, algebraically. An open `M′` of frontier `S₋ ∪ S₊` is a union of components of `M ∖ (S₋ ∪ S₊)`; no loop of `M′`, nor of its closure (push it off), generates `π₁(M)`. So neither `M′` nor its closure is a deformation retract of `M`, for `M′` connected, as a slab `≃ S × ℝ` is; the union of the two components is to be excluded, its closure being `M` (audit of T-bbs-s7-acausal-slice).
*Would be refuted* by a space-like annulus closed in `M`, near `p`, containing a loop around the hole; the graphs over `D` in `Q` exclude it.

**What makes it true.** Let `i : S₀ → M` be the inclusion, `S₀` closed, acausal, `S±` push-offs near `S₀`, `M′` the slab, `closure M′ ≃ S₀ × [0, 1]`.
> **[r]** `closure M′` is a strong deformation retract of `M`, and `M′` a weak one, **if and only if `i` is a homotopy equivalence.**

*Only if:* `S₀ → closure M′ → M`. *If:* `closure M′ → M` is then a homotopy equivalence; `closure M′` has an open collar in `M`, a larger slab, so the pair has the homotopy extension property, and a homotopy equivalence with this property is the inclusion of a strong deformation retract. Nothing Lorentzian is left. When does `M ≃ S × ℝ`, `S₀ ≃ S` give it?
- `S` the plane: always. `M` is contractible, `S₀` a closed plane, separates it (mod 2 intersection, `H₁(M) = 0`), van Kampen and Mayer–Vietoris make the two sides contractible, and Whitehead's theorem concludes. [r]
- `S` closed of genus `≠ 1`: always. If `S₀` separates the two ends its projection to `S` has degree `±1`, hence is an isomorphism on `π₁` (surface groups are Hopfian). If not, it bounds a compact `B`; the time orientation gives on `B` a field without zero, transverse to `∂B` and inward everywhere, or outward everywhere, so `χ(B) = 0` and `χ(S₀) = 2χ(B) = 0`. [r] For the torus this does not exclude a `B`; not decided. **[c]**
- `S` the annulus: no, above. `S` of infinite type: no, already for a globally hyperbolic `M` and its slice `S₋` of N69 § 2, whose image misses handles; there other slices through the same points do bound a slab, § 1 giving a Cauchy surface through them.
- A Cauchy surface: always, [l]. Also when the homeomorphism `M ≃ S × ℝ` can be chosen with `S₀` as the level `S × {0}`.

So « Cauchy » can leave sentence (1) and the corollary, and it cannot simply leave sentence (2). It can be replaced there by « the slice is a homotopy equivalence », which is necessary and sufficient, or by « `M` is homeomorphic to `S × ℝ`, the slice being `S × {0}` », nearer to the words of l.3020. Which of these l.3035 and l.3020 mean is for the author.

*In a spacetime with closed time-like curves.* If `p ≪ y ≪ p` for every `y`, no neighbourhood of `p` is cylindrical: `S₊ = I⁺(p) ∩ S₊ = ∂U ∩ I⁺(p) = ∂U`, and `S₋ = ∂U`, though they are disjoint and not empty. A lemma of a few lines; an instance asks for the Causality of a quotient by a time translation.

### § 4. The 25 open rows

| row | what is left | who | do the new tools change it |
|---|---|---|---|
| `bbsrem:masspositive` | l.1171–1174, reports on Gott and others | the author: set them aside? | no |
| `bbsrem:positive_negative` | nothing | OQ-179 (its finding: OQ-187) | no |
| `bbsrem:cuttachyon2` | one of the two clauses of l.1307–1310 is false, whatever the convention | the author: which is corrected | no |
| `bbsrem:kind_singularity_appears_several` | Matschull's spacetimes, l.1396–1402 | the author: set them aside? If not, 4 dispatches or more | no |
| `bbsrem:positive_negative2` | nothing | OQ-179 | no |
| `bbsrem:cheminsing` | nothing | OQ-179 | no |
| `bbsdef:hs_surface_interaction_singular_line` | nothing | OQ-179 | no |
| `bbsthm:converse` | polyhedra of `HS³`, their boundary; Theorem 1.3 of [cpt] | the author (cited theorems; OQ-179), then 4 or more | no |
| `bbscor:de_sitter_region_homeomorphic` | nothing | OQ-179, or OQ-193 alone | no |
| `bbscor:Lclosed` | nothing | OQ-179, or OQ-193 alone | no |
| `bbsprop:hyphyp` | nothing | OQ-179 | no |
| `bbsrem:pospos` | a general photon and `γ₀`, 3 dispatches | the author: « the positive way », l.2168; OQ-179 | no |
| `bbsthm:thierry` | nothing | OQ-179 (wording of (4): OQ-176) | no |
| `bbsrem:easy_construct_singular_hyperbolic` | nothing | OQ-179 | no |
| `bbsthm:stabletime` | [beem]; its smooth clause is not stated | the author (cited theorems) | no, see below |
| `bbsrem:stablecausal` | nothing for the half that is argued | OQ-175; it uses [beem] | no |
| `bbslem:singstable` | the « if » half, by hand in N68 § 6, 2 or 3; the « Therefore » | mathematics, and OQ-175, and cited theorems | no |
| `bbsprop:ghtime` | § 2, 2 or 3 dispatches | mathematics | **yes** |
| `bbscor:splitting` | § 2, 2 more | mathematics; « `≈` » a reading | **yes** |
| `bbsprop:extension2` | § 1, 1 dispatch | nothing, compiled | **yes** |
| `bbsrem:uniqueness_maximal_globally_hyperbolic` | § 5, 4 or 5 | mathematics and the author | in part |
| `bbsrem:itemize_spacelike_slice_through` | § 3 | OQ-211: class, slice, « retract » | yes, § 3 |
| `bbscor:hs_sphere_lemma_surgery_key_spacetime` | § 3, 1 dispatch | mathematics; OQ-211 (class) | yes, § 3 |
| `bbsprop:example` | the slab, 1 or 2 | the author: a slice through the interaction added? | no |
| `bbsprop:pp` | `Ω`, its face `F`, its rays; the quotient; 4 or more | the author (cited theorems) | no |

*Could the cited theorems be proved for particle structures?* **[r]**
- [beem], `bbsthm:stabletime`: it is a theorem on every smooth Lorentzian manifold, so a proof for particle structures does not give the row. Stably causal ⇒ time function is Hawking's average over the metrics between `g` and `g′`; the converse, with « smooth », is of the size of Bernal and Sánchez. lean-gx has the two definitions ([l] `GX.MetricDomination`), not the causality of a metric. Eight dispatches or more **[c]**. The sums of § 2 give the smooth time function from Cauchy surfaces, that is for globally hyperbolic `M` only; a stably causal `M` need have none.
- [cpt], `bbsthm:converse`: existence and uniqueness of a polyhedron with a given induced structure is a paper of its own. No.
- [barbtz1, barbtz2, bks], `bbsprop:pp`: `Ω` is defined in the text, l.3203–3228, and is within reach without a citation: `π₁(S)` is free, the limit set comes from the equivariant map between the two boundary limit sets, `Ω` is the set of points whose dual plane avoids the hull. What must be proved is that `Λ` is acausal, that the action is free and proper, and that near a peripheral geodesic `∂₋K` has a face through it. Six dispatches or more besides the four **[c]**; convex geometry in `ℝP³`, none in the library. The cheaper way is the answer on cited theorems.

### § 5. `bbsrem:uniqueness_maximal_globally_hyperbolic`

[p] l.2767–2771: « The uniqueness of the maximal globally hyperbolic AdS extension is no longer true if we allow interactions. Indeed, in the next section we will see how, given some singular AdS spacetime without interaction, to define a surgery near a point in a singular line, introducing some collision or interaction at this point. »

**[r]** *Exact statement.* `M₁` a particle structure of record with a Cauchy surface `S`, `p ∈ I⁺(S)` on a particle of angle `θ`; `Σ` as in the key lemma, the vertex of `e(Σ)` an interaction. Let `C`, `C₀` be the neighbourhoods of the corollary, `S± ` the slices of `C`, all above `S`; `N₀ = I⁻(S₋)`, `M₁′ = I⁻(S₊)`, and `M₂ = (M₁′ ∖ closed cones of p in C) ∪ C₀`, glued along the de Sitter parts, up to the interior. Then `S` is a Cauchy surface of `N₀`, of `M₁′` and of `M₂`, and **there is no Hausdorff singular AdS spacetime `M₃` with isometric embeddings `j₁ : M₁′ → M₃`, `j₂ : M₂ → M₃` that agree on `N₀`.**
*No common extension, certain:* `M₁′` less the closed cones of `p` in `C` is an open set of both, connected to `N₀`, and its regular part is connected to that of `N₀`; `j₁ = j₂` there by the rigidity of `bbslem:coincide`. Points of `C ∖ I^±(p)` that tend to `p` tend to `p₀` on the other side; `M₃` being Hausdorff, `j₁(p) = j₂(p₀)`; one is on a particle, the other an interaction, and `j₁`, `j₂` are isomorphisms near them: absurd. The incoming line of `p` need not be the one of `p₀`, `Σ` having any past half.
*`S` Cauchy in `M₂`: a definition first.* In the Causality of record a spacetime with a Cauchy surface of regular or particle points has no interaction ([l] `GX.CylindricalRetract.isInteraction_false`): curves are only continuous at an interaction. The curves of `M₂` must carry at `p₀` the clause of `e(Σ)` (DEC-331). With it: an excursion of a causal curve in `C₀` that avoids the cones is one of `C`; one that enters `J⁺(p₀)` leaves by the cap in `S₊`, the end of `M₂`; one in `J⁻(p₀)` comes from the cap in `S₋`. So a curve of `M₂` meets `S` because one of `M₁` does. The trap is not needed; the static charts are replaced at `p₀` by the model.
*Dispatches:* the relation at an interaction, with its two excursions; the gluing forwards (as [l] `GX.SurgeryExample`, `C` and `C₀` exchanged); `S` Cauchy; no common extension; an instance and the row. Four or five **[c]**.
*What it says.* Two maximal extensions of `N₀`, one above `M₁′`, one above `M₂`, are then not isomorphic over `N₀`, *if they exist*; with interactions no maximal extension is known to exist, `bbsprop:extension1` being for spacetimes without interaction. Whether the sentence is established by this is question 7 below. Not dispatched before the answer.

### § 6. OQ-211, the cost of each answer

With T-bbs-s7-acausal-slice done, and (1) and the corollary extended as in § 3 to the lines off the slice, what depends on the answer is mostly sentence (2).

| answer | what is to be written | dispatches |
|---|---|---|
| (a), slice Cauchy, or a homotopy equivalence | nothing for « Cauchy »; T-bbs-s7-slice-homotopy (§ 3) for « homotopy equivalence » | 0, or 1 to 2 |
| (b) tachyons off the slice | a push to the future and one to the past at a point of a tachyon ([l] `GX.CylindricalRetract.HasPush`): the null sectors, a field constant in each, a cut-off; then [l] `itemize_spacelike_slice_through_of_isPushable`. The `C^∞` slices in `particleLocus`, the corollary the same. An instance: a globally hyperbolic `M` with a tachyon and its Causality of record at a line that is not a particle, none in the library | 1 + 1 + 2 = 4, the instance the risk; with the homotopy statement the pushes are not needed, 3 |
| (c) every line | *(1)* a slice through an extreme BTZ-like line: [l] `no_nhds_hasBasis_of_eq_empty` gives the failure at a point without future; left, the local model as an `M`, its disc, « space-like, closed, acausal » and `I⁺(p) = ∅`. *(2)* `−dτ² + sin²τ dφ² + cos²τ ds²` with the line `τ = 0`, a Causality of record there, `π₁` of the circle | 2 for (1), 3 for (2); 5, and the row closes as a correction |

In (b), if the slice may cross tachyons, nothing is known and the estimate does not hold.

### § 7. The targets

| target | file | row | now? |
|---|---|---|---|
| T-bbs-s6-cauchy-reach | `GX/Lorentz/CauchyReach.lean`, `GX/Lorentz/CauchyGloballyHyperbolic.lean` | `bbsprop:extension2` | **yes**, compiled |
| T-bbs-s7-acausal-slice | `GX/BBS/AcausalSlice.lean` | towards the two rows of § 7.2 | **yes**, core compiled |
| T-bbs-s6-time-step | `GX/Lorentz/TimeStep.lean` | none | **yes** |
| T-bbs-s6-ghtime-smooth | `GX/Lorentz/SmoothTimeFunction.lean` | `bbsprop:ghtime` | after the first and the third |
| T-bbs-s6-lens-foliation | `GX/Lorentz/LensFoliation.lean` | none | after the first |
| T-bbs-s6-splitting-lenses | `GX/Lorentz/ParticleSplitting.lean` | `bbscor:splitting` | after the two above |
| T-bbs-s7-slice-homotopy | `GX/Topology/SlabRetract.lean`, `GX/BBS/SliceHomotopy.lean` | sentence (2) with the weaker hypothesis | after T-bbs-s7-acausal-slice |

The files are new and distinct. First wave: the three « yes ». Second: T-bbs-s6-ghtime-smooth, T-bbs-s6-lens-foliation, T-bbs-s7-slice-homotopy. Third: T-bbs-s6-splitting-lenses. T-bbs-s6-cauchy-sc-assembly, T-bbs-s6-cauchy-strongly-causal, T-bbs-s6-cbg-causal-inputs and T-bbs-s6-extension2 have no work left once the first is done.

**Closure without the author:** 43 now; 44 after one dispatch whose mathematics is compiled; 45 after two or three more; **46 of 68** after two more. The last two are by hand, the last with a reading of « `≈` ». A 47th, the corollary of § 7.2, needs only that its class be settled: if the extension (ii) of § 3 is proved, the lines of `M` off the slice no longer matter, and the master may then judge what is left of OQ-211 for this row. The other twenty-one rows need an answer.

### § 8. Questions for the author, by what each releases

1. **OQ-179.** Is a tachyon or a photon « positive » when it attracts, that is, `g` being the gluing map? *Yes / no.* Yes: nine rows, no dispatch (`bbsrem:positive_negative`, `bbsrem:positive_negative2`, `bbsrem:cheminsing`, `bbsdef:hs_surface_interaction_singular_line`, `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed`, `bbsprop:hyphyp`, `bbsthm:thierry`, `bbsrem:easy_construct_singular_hyperbolic`); OQ-176 (« exactly one » or « at least one », proved equivalent there) goes with it.
2. **Cited theorems.** May a statement that the paper itself cites, or rests on a theorem that it cites, be certified with this theorem as a named hypothesis? *Yes / no.* Yes: `bbsthm:stabletime` after one dispatch; it opens `bbsprop:pp` and `bbsthm:converse`, four dispatches or more each; it is needed for `bbslem:singstable`, and to be said for `bbsrem:stablecausal`.
3. **OQ-211.** In § 7.2, are the singular lines of `M` massive particles only? *Yes / no.* And is « a spacelike slice » a Cauchy surface? *Yes / no.* Twice yes: two rows, no dispatch besides T-bbs-s7-acausal-slice, which the corollary then does not even need. No to the second: the corollary closes with T-bbs-s7-acausal-slice, the remark with its sentence (2) corrected as in § 3.
4. **Reports on the literature.** May l.1171–1174 and l.1394–1402 be set aside, as `bbsrem:photon` was? *Yes / no.* Yes: one row certified and one set aside, or two set aside, as he prefers.
5. **OQ-175.** Does « is still valid » (l.2413) say only: stably causal ⇒ time function? *Yes / no.* Yes: `bbsrem:stablecausal`; and `bbslem:singstable` after two or three dispatches, with 2.
6. **`bbsrem:cuttachyon2`.** In l.1307–1310, is the clause on a past-oriented ray the one to be corrected? *Yes / no.* One row. (Under the answer yes to 1 it is the one that fails.)
7. **`bbsrem:uniqueness_maximal_globally_hyperbolic`.** Is the claim established by two globally hyperbolic extensions of one spacetime, one with an interaction, that have no common extension? *Yes / no.* One row, after four or five dispatches.
8. **`bbsprop:example`.** May « a space-like slice passes through the interaction » be added to the hypotheses? *Yes / no.* One row, after one or two dispatches.
9. **`bbsrem:pospos`.** Is « the positive way » (l.2168) the surgery after which `x` and `y` attract (`λ > 0` in the library)? *Yes / no.* One row, with 1, after three dispatches.
10. **OQ-193.** Does « CCC » (l.2044) include a leaf that closes through a tachyon? *Yes / no.* Two of the nine rows of 1, if 1 is not answered.

### What would settle this entry

- **§ 1:** the file and its audit. **§ 2:** one cap function on `J⁻(S)`, monotone, compiled; for the decomposition, the finite raisings. *Refuted* by a globally hyperbolic particle structure one of whose points is under no surface got by finitely many raisings of `S₀`; § 1.4 excludes it.
- **§ 3:** the example drawn and read by an auditor, the spiral above all; the equivalence compiled for `(M, closure M′)`.
- **§ 5:** the relation at an interaction. *Refuted* by a causal curve of `C₀`, in the clause of `e(Σ)`, that leaves `J⁺(p₀)` by its side.

## N71 (2026-12-24) — after `SmoothTimeFunction`, `ParticleSplitting` and `SliceHomotopy`: the « Therefore » of `bbslem:singstable` is compiled, without the cited theorem and without OQ-175; the three rows of § 6.3 can be proved and need no answer; the cited input of § 6.3, as carried in the library, is false for smooth Lorentzian metrics, by hand; one « yes » on OQ-179 releases ten rows, and its texts are not written; `bbsprop:example` can be made to close on either answer; the 22 open rows

*The planner's entry (plan of 2026-12-24, BBS, sixty-fourth).
**[p]** quotes `papers/bbs/legacy/labeled/colI_v1.tex`. **[l]** is in the strict library of lean-gx at `HEAD` 06fa488d. **[r]** is argued by hand; **[c]** is conjectured; **[k]** was compiled by the planner outside the repository,
0 `sorry`, standard axioms, `-DwarningAsError=true`, and is not audited. « dispatch » is one closer and its audit. No OQ row is decided. No earlier entry is edited; § 1 replaces N70 § 4 for the rows still open, § 2 replaces what N70 § 4 says of [beem], § 6 replaces N70 § 8.*

### § 1. The 22 open rows

| row | what is left | who holds it | Lean that can be done now |
|---|---|---|---|
| `bbsrem:positive_negative` | nothing | author, OQ-179 | none; the texts, § 5 |
| `bbsrem:positive_negative2` | nothing | author, OQ-179 | same |
| `bbsrem:cheminsing` | nothing | author, OQ-179 | same |
| `bbsdef:hs_surface_interaction_singular_line` | nothing | author, OQ-179 | same |
| `bbscor:de_sitter_region_homeomorphic` | nothing | author, OQ-179 (or OQ-193 yes) | same |
| `bbscor:Lclosed` | nothing | author, OQ-179 (or OQ-193 yes) | same |
| `bbsprop:hyphyp` | nothing | author, OQ-179 | same |
| `bbsthm:thierry` | nothing; OQ-176 changes words only | author, OQ-179 | same |
| `bbsrem:easy_construct_singular_hyperbolic` | nothing | author, OQ-179 | same |
| `bbsrem:cuttachyon2` | nothing; one printed clause is false in each convention | author, OQ-179, which says which clause | same |
| `bbsrem:pospos` | every photon, every parabolic, every `γ₀`, either component | author, OQ-179, and mathematics | **yes**, 3 dispatches, in `λ`, so good for either answer |
| `bbsrem:itemize_spacelike_slice_through` | nothing | author, OQ-211, two words | none; texts, § 5 |
| `bbscor:hs_sphere_lemma_surgery_key_spacetime` | nothing | author, OQ-211, second word | none; texts, § 5 |
| `bbsrem:masspositive` | nothing on the mathematics; l.1171–1174 report on the literature | author, § 6 question 3 | none |
| `bbsrem:kind_singularity_appears_several` | Matschull's spacetimes | author, § 6 question 3; if he wants them, 4 dispatches or more | not before |
| `bbsprop:example` | the slab, with a slice through the interaction | author, § 6 question 4 | **yes**, 2 or 3 dispatches; then either answer closes the row, § 3 |
| `bbsrem:uniqueness_maximal_globally_hyperbolic` | N70 § 5, the whole construction | author, § 6 question 5, and mathematics, 4 or 5 | not before, § 3 |
| `bbsprop:pp` | `Ω`, `F`, the rays, the quotient | author, § 6 question 6, or mathematics | not before, § 2 |
| `bbsthm:converse` | [cpt] Theorem 1.3 | a cited theorem; author, § 6 question 7 | no |
| `bbsthm:stabletime` | the theorem | **mathematics** | **yes**, 7, § 2 |
| `bbsrem:stablecausal` | the smooth structure, the two halves | **mathematics** | **yes**, § 2 |
| `bbslem:singstable` | the second sentence is compiled; the first | **mathematics** | **yes**, § 2 |

Thirteen rows need no proof, only an answer. Six need an answer and proofs. Three need proofs only.

### § 2. The cited theorems

**[beem], `bbsthm:stabletime`: yes, it can be proved, in the form printed; seven dispatches [c].** N70 § 4 is too pessimistic: the tools of the night do more than give Cauchy levels.

*Compiled.* `A` a particle structure at `κ = −1`, `M` Hausdorff, second countable, `C` its Causality of record. A *time function* is strictly increasing along the causal curves, [p] l.2375–2376: « maps $T: M \to \RR$ which are strictly increasing along any future oriented causal curve », here also continuous.
- **[k]** `smooth_of_timeFunction`: if `M` has a time function it has one which is `C^∞` off the lines, `dT(v) > 0` for `v ≠ 0` future causal. No Cauchy surface. The proof of [l] `GX.TimeStep.exists_timeStep_of_isCap` works for every set with two sides that fill `M` (`GX.SlicePushOff.IsSided`), and the levels of a time function are such sets.
- **[k]** `singstable_therefore`, **the second sentence of the lemma**, [p] l.2426–2427: « Therefore, $(M, g_0)$ admits a smooth time function if and only if $(M^\ast, g_0)$ admits a time function. » « Smooth » is off the lines, as in DEC-339 (a). Every cone angle. No cited theorem, no stable causality, so neither OQ-175 nor DEC-270 is used.
  *Proof.* Let `T` be a time function of `M*`; at a point of a line it may have a jump. Put `F_a = {x | ∃ y regular, y ≪ x, T(y) > a}`, `P_a` dually, `S_a` the rest. On `M*` these are `{T > a}`, `{T < a}`, `{T = a}`, by the push-off ([l] `adsParticleCausality_lt_iff_regOpens`). The point is that `S_a` has two sides in `M`: if `x ∉ P_a`, `x ≤ y`, `x ≠ y`, then `y ∈ F_a`. The curve from `x` to `y` either runs a moment on the line, so `x ≪ y`; or it has a small regular piece `u ≤ v`, `u ≠ v`, with `T(u) ≥ a`, so `T(v) > a`, and `v ≤ y`. Then steps under `S_b`, `b` just above the jump, at each point, and a countable sum.
- **[k]** `isStablyCausal_of_temporal`, for [l] `GX.MetricDomination.LorentzMetric`, any smooth manifold: if `T` is `C^∞` and `dT(v) ≠ 0` for every causal `v ≠ 0`, then `g` is stably causal in the printed sense. The witness is `g − dT²`: on `ker dT` it is `g`, positive; so it is Lorentzian, it dominates `g`, and `dT` has no zero on its time-like vectors.

Texts: `/tmp/bbsplan64.Gp4V/A.lean`, 242 lines, sha256 `ff74e8a3…`; `B2.lean`, 456 lines, `84aa9035…` (it contains the needed part of A); `C.lean`, 89 lines, `17f7d216…`.

**The input carried in the library is false. [r]** DEC-259 (c) reads « time function » as [l] `Causal.Causality.IsTimeFunction`, which asks strict increase along time-like curves only. On `ℝ × S¹` with `g = −du dv`, `v` periodic, both `u`, `v` increasing to the future, `u` is such a function: it does not decrease along the causal curves and increases along the time-like ones. The circles `u = cte` are closed light-like curves, so `g` is not stably causal ([l] `IsStablyCausal.no_periodic_causal`). So « stably causal if and only if there is a time function » fails there, and `GX.BEE96StableTimeIn 𝒦` is false on this manifold for the printed class. Hence:
- `GX.bbsrem_stablecausal` rests, on such a manifold, on a false hypothesis, and its conclusion is weaker than l.2375. **The answer « one direction » to OQ-175 does not close `bbsrem:stablecausal`**, contrary to what the row and OQ-175 say.
- The remedy is the printed notion, already of record in DEC-338 (b): strict along causal curves.
*Would be refuted* by a reading of `IsTimeFunction` in which light-like curves count as strict; [l] `GX.StableTime.fibreCausality`, where `Prod.fst` is a time function and is constant along the causal curves, shows that they do not.
[p] l.2375 does not print « continuous ». Without it the theorem is false: the volume of the past increases strictly in spacetimes that distinguish the pasts and are not stably causal. [r] Continuity is a reading, the usual one.

*The rest of the proof.* **[r]**
1. *Stably causal ⇒ time function*, by Hawking's average. `g ≺ g′`, `g′` chronological, `g_a = (1 − a)g + a g′`, which are Lorentzian and increasing for `≺`. `μ` a finite measure without atom, positive on the open sets. `T(p) = ∫₀¹ μ(I⁻_a(p)) da`. *Continuous:* if `a < b`, `U ∋ p`, then for `q` near `p`, `I⁻_a(q) ⊆ I⁻_b(p) ∪ U`: a curve for `g_a` that ends at `q` and starts out of `U` passes at a fixed distance of `p`, from where the wider cone reaches `p`. *Strict:* if `p < q` for `g`, the open set `I⁺_a(p) ∩ I⁻_a(q)` is not empty and is disjoint from `I⁻_a(p)`, since `g_a` has no closed time-like curve. No geodesic, no limit curve.
2. *« Chronological » is printed with periodic curves*, `C¹` here (DEC-336 (d)). A closed curve with corners must give a `C¹` one: a round-off in a chart, since time cones are convex; argued in SCOPE (a) of [l] `MetricDomination`. One dispatch.
3. *Time function ⇒ smooth one*, on a manifold. As in `TimeStep`, with one new thing: the cap. The cones vary, so a radial cap of slope near 1 in a chart may not be space-like. Let `F` be the graph of the boundary of the local future of `z`; it is achronal, so Lipschitz, and its differential is a.e. in the closed convex set of the covectors allowed by `g`; `(1 − δ)(F ∗ ρ_ε)`, `ε` small after `δ`, is `C^∞` and space-like, and near `F`, which is above the level of `z` away from `z`. Two dispatches **[c]**, the one step without a model in the library.
4. *Smooth ⇒ stably causal:* compiled.

**The two rows on `g₀`.** **[r]** *A smooth structure.* DEC-339's audits found that the coordinates of § 6.1, centred at different points of a line, are not a `C²` atlas. The charts into the model `𝒫_θ` ([l] `GX.ParticleChart.exists_particleChart`) are one: an isometry between two of them, near the axis, is a translation of `t` and a rotation, linear in `ζ = z^{1/α}`. In this atlas, for `θ < 2π`, « $g_0 \prec g$ », « $g_0$ is stably causal » (l.2408–2412) can be written with [l] `LorentzMetric` on `M`.
*The smooth time function is smooth on the lines too:* the caps at the regular points avoid the lines, and those at the points of a line are flat near it, so near the line the sum is a function of `t` alone, with positive derivative.
*From `T` to a metric:* the forms that are negative on the causal vectors of `g₀` and positive on `ker dT` are a convex set; `g₀ − dT²` off the lines, `|dζ|² − K dt²` near them, a partition of unity. So a time function gives a smooth chronological metric that dominates `g₀`.
*Hence,* with 1 applied to `M` for a smooth `g`, `g₀ ≺ g ≺ g′`, and to the smooth manifold `M*`: stably causal ⇔ time function on `M` (**both** halves of `bbsrem:stablecausal`, so OQ-175 has no object), and `M*` stably causal ⇒ time function on `M*` ⇒ on `M` ⇒ `M` stably causal, the first sentence of `bbslem:singstable`. The printed proof, whose step « one can assume that $g'$ dominates $g''$ on $U$ » is not possible in general (N68 § 6), is not used; the gain argument of N68 § 6 is not needed.
*Size:* the seven above, and six or seven more for the two rows: thirteen or fourteen for three rows **[c]**, each of the first five ready or compiled. *Would be refuted* by an isometry of `𝒫_θ` near its axis which is not a translation and a rotation; for `θ = 2π` there are others, but the line declared singular must be kept, and then there are none.

**[cpt], `bbsthm:converse`: no.** Existence and uniqueness of a polyhedron with a given induced structure is a paper of its own. Its printed proof is one sentence, [p] l.1845: « This is a direct translation of \cite[Theorem 1.3]{cpt} ». With the theorem as a hypothesis, what is certified is a translation, nearly the hypothesis itself.

**[barbtz1, barbtz2, bks], `bbsprop:pp`: yes in principle, ten dispatches or more [c]**, without anything in the library on convex sets of `ℝP³` or on limit sets (N70 § 4). Flows and smooth time functions do not shorten it. Not worth starting before the answer.

### § 3. The rows where Lean can be put ahead of the answer

**`bbsprop:example`.** Two readings of [p] l.3069–3070, « a subset of $M$ is obtained by a surgery on a spacetime without interaction »:
- *without the slab:* [l] `GX.SurgeryExample.example_surgery` is the statement, for every `M̂`; no proof is left;
- *with the slab* of l.3053–3059: a slice through `p₀` must be added, and the slab is to be proved.
If the second is proved now, each answer closes the row the same day. **[r]** *Route, shorter than N69 § 5 and N70 § 4:* carry the slice, do not push it in `M̂`. A slice `S₀ ∋ p₀` has no other point in the closed cones of `p₀`; so it lies in `M′` off the cones and `Ψ` of `IsSurgery` carries it to `S₀⁰ ∋ p` in `M⁰`, which has particles only.
  1. *`S₀⁰` is closed, edgeless and acausal in `M⁰`.* A causal curve of `M⁰` that leaves `S₀⁰` and enters a closed cone of `p` in `C` does not leave this cone in `M⁰`, the closed caps having been removed; one that avoids the cones is a curve of `M̂`. Then [l] `GX.AcausalSlice` applies to `M⁰` as it is: `C`, `S₋`, `S₊`, the slab `N⁰`, homeomorphic to `S × ℝ`.
  2. *Back.* The corollary of § 7.2 ([l] `GX.AcausalSlice.surgery_corollary_of_isAcausal`, `GX.ConeSliceSmooth.cone_slice_smooth`) gives `C₀ ≅ C` off the cones, `C₀` cylindrical in `e(Σ)`. Put `M′ = (N⁰ ∖ cones) ∪ C₀ ⊆ M̂`: by [l] `GX.SurgeryExample.IsSurgery.unique` it is the surgery on `N⁰`. `M′ ≃ S × ℝ`: `C` and `C₀` are balls with the same sides, and `N⁰ ∖ C` is not changed. The retraction of `M̂` on `closure M′` asks that `S₀ → M̂` be a homotopy equivalence ([l] `GX.SliceHomotopy`, `IsNDR.isStrongDeformationRetract`), as for the remark.
  Two dispatches, three if the homeomorphism `M′ ≃ S × ℝ` is long. *Riskiest:* the definition of a slice at an interaction, for which only « edgeless » at `p₀` needs a clause: every time-like curve of `e(Σ)` from a point of `I⁻(p₀)` near `p₀` to one of `I⁺(p₀)` meets `S₀`. *Would be refuted* by a causal curve of `M⁰` that leaves the closed cone of `p` inside `C`.
  By the way, [p] l.3057: « a spacetime $\hat M$ homeomorphic to $\Sigma\times\mathbb R$ »; `Σ` is there the sphere of the lemma, and `S` is meant. A slip, to be added to the findings of § 7.2 if it is not there.

**`bbsrem:pospos`.** [p] l.2167–2169: « if this surgery is performed in the positive way, so that $x$ and $y$ become positive tachyons ». The text defines « the positive way » by the sign of `x` and `y`, and [l] `Single.isPositiveGlue_iff` says that they are positive in the convention of record if and only if `λ > 0`, in the literal one if and only if `λ < 0`. **So N70's question 9 has no content of its own; OQ-179 decides it.** What is left is generality (« Pick up a photon $x$ », « one of these de Sitter components »), three dispatches, written in `λ`, hence independent of the answer. A ruling that these are symmetries, without proof, would mark a statement about one photon; the proofs are short.

**`bbsrem:cuttachyon2`.** N70's question 6 has none either: in the convention of record the clause on a future-oriented ray holds and the other fails; in the literal one it is the reverse; both are compiled ([l] `IsCutGlueLink.bbsrem_cuttachyon2`, `IsCutGlueLink.bbsrem_cuttachyon2_reading`). OQ-179 decides which word is wrong.

**`bbsrem:uniqueness_maximal_globally_hyperbolic`.** The statement of N70 § 5 stands. Existence and uniqueness of the maximal extension without interaction are now both in the library; this makes the contrast exact, and does not shorten the work: `S` Cauchy in the glued spacetime still asks for a relation at an interaction. *Safe whatever he answers:* only the gluing forwards, l.3053–3059, one dispatch, which no row states. Not proposed.

### § 4. The targets, best first

| target | file | what it does | now? |
|---|---|---|---|
| T-bbs-oq179-texts (master, no Lean) | — | rulings, rows, marks for « yes » on OQ-179: ten rows | **yes** |
| T-bbs-s7-example-slice | `GX/BBS/SurgerySlice.lean` | § 3, step 1 | **yes** |
| T-bbs-pospos-gamma-general | `GX/BBS/HSModelGamma.lean` | `bbsrem:pospos`, every `γ₀` | **yes** |
| T-bbs-pospos-general | `GX/BBS/HSPosposGeneral.lean` | every photon, every parabolic | **yes** |
| T-bbs-pospos-other-component | `GX/BBS/HSPosposOtherComponent.lean` | either component | **yes** |
| T-bbs-s6-time-across-lines | `GX/Lorentz/TimeAcrossLines.lean` | second sentence of `bbslem:singstable` | **yes**, compiled |
| T-bbs-s6-temporal-metric | `GX/Lorentz/TemporalMetric.lean` | § 2, 4, and the cylinder `−du dv` | **yes**, compiled in part |
| T-bbs-s6-timelike-corners | `GX/Lorentz/TimelikeCorners.lean` | § 2, 2 | **yes** |
| T-bbs-s6-particle-atlas | `GX/Lorentz/ParticleAtlas.lean` | the smooth structure on `M` | **yes** |
| T-bbs-s7-example-slab | `GX/BBS/SurgerySlab.lean` | § 3, step 2; `bbsprop:example` | after the slice |
| T-bbs-s6-wide-pasts | `GX/Lorentz/WidePasts.lean` | § 2, 1, the inclusion of pasts | after the corners |
| T-bbs-s6-hawking-time | `GX/Lorentz/HawkingTime.lean` | § 2, 1 | after the pasts |
| T-bbs-s6-metric-caps | `GX/Lorentz/MetricCaps.lean` | § 2, 3, the caps | after T-bbs-s6-temporal-metric |
| T-bbs-s6-metric-time-smooth | `GX/Lorentz/MetricTimeSmooth.lean` | § 2, 3, the sum; `bbsthm:stabletime` | after the caps and Hawking |
| T-bbs-s6-time-smooth-lines | `GX/Lorentz/TimeSmoothLines.lean` | smooth on the lines | after the atlas and T-bbs-s6-time-across-lines |
| T-bbs-s6-singular-domination | `GX/Lorentz/SingularDomination.lean` | `g₀ ≺ g`; from `T` to a metric | after the line above |
| T-bbs-s6-stablecausal-full | `GX/Lorentz/SingularStable.lean` | `bbsrem:stablecausal` | after Hawking and the domination |
| T-bbs-s6-stable | `GX/Lorentz/SingularStableRegular.lean` | `bbslem:singstable` | last |

The files are new and distinct. First wave: T-bbs-s7-example-slice, T-bbs-s6-time-across-lines, T-bbs-pospos-gamma-general, with T-bbs-oq179-texts beside. Second: the two other targets on `bbsrem:pospos`, T-bbs-s6-temporal-metric. Third: T-bbs-s7-example-slab, the corners, the atlas.

**Is anything worth a dispatch without him?** Yes, of two kinds. Six dispatches put `bbsrem:pospos` and `bbsprop:example` where his answer closes them at once. Thirteen or fourteen prove § 6.3, three rows, with no answer at all: 46 becomes **49 of 68**, and no more can be had without him. If he answers soon, the second kind is still the only mathematics that no answer replaces.

### § 5. The texts for the day of the answer

*OQ-211.* Checked against the tree today: each passage to be replaced in a Lean file occurs exactly once.

| piece | CAUCHY, YES | ACAUSAL, YES |
|---|---|---|
| ruling, remark | `T-bbs-s7-acausal-slice/AUDIT-1.json`, `if_answered.remark`, with the `text_edits` of `T-bbs-s7-slice-homotopy/AUDIT-1.json` | `T-bbs-s7-slice-homotopy/AUDIT-1.json`, `dec_row` |
| row, remark | the same, `curation_notes_prefix`; the rest (`notes_edit`, `paper_findings_add`) in `T-bbs-s7-smooth-slices/AUDIT-1.json`, `if_oq211_a.curation` | the same file, `curation` |
| mark, remark | `T-bbs-s7-smooth-slices/AUDIT-1.json`, `mark` and `strict_docstrings`, with the `text_edits` of its `AUDIT-2.json` | the same file, `mark` |
| corollary: ruling, row, mark | `T-bbs-s7-acausal-slice/AUDIT-1.json`, `if_answered.corollary` | the same |

(All under `lean-gx/campaign/`; `if_oq211_a` of `T-bbs-s7-surgery-cor` is superseded.) The mathematics is complete for both. The texts lack:
1. *Both:* the numbers: DEC-338 and DEC-339 are taken; the next free one is DEC-340. `GX/Lorentz/CylindricalBasis.lean` l.33 still says « not ruled ». The corollary's `curation_new_row` must **replace** the row that now exists, not be added.
2. *Both:* no `paper_findings` entry for the corollary says that l.3046 with « space-like » alone is not enough; it is in the ruling and in the notes only.
3. *CAUCHY, YES:* `GX/Lorentz/SliceHomotopy.lean` l.7–8 says « not marked: what « a spacelike slice » is, is asked of the author »; no replacement is written. No finding on l.3035, that the slice is asked to be a Cauchy surface.
4. *ACAUSAL, YES:* the headers of `GX/Lorentz/SmoothSlices.lean` (l.7–9) and of `GX/Lorentz/CylindricalRetract.lean` (l.10, l.47, SCOPE (a)) say that the row waits; the replacements written say that it is marked in `SmoothSlices`, which is right for CAUCHY only.
None of these holds the mark; they are ten lines, to be written with it and reread.

*OQ-179.* **Nothing is prepared.** No audit has an `if_answered` for it, though it holds ten rows. This is the cheapest useful thing to do now: T-bbs-oq179-texts.

*Questions with no OQ row.* Questions 3 to 7 of § 6 are in N70 and here only. The register is the master's; the texts below can be copied.

### § 6. One page for the author

Each question takes one word. In order of what they release.

1. **OQ-179. Is a tachyon, or a photon, called positive when it attracts light rays? YES / NO.**
   In l.896–921 the circle `L` is the quotient of its cover by `δ^k g`, and « positive » is `gx ≥ x`. The holonomy as l.739 defines it, and the map by which one glues in § 3.7, are inverse to each other. YES: `g` is the gluing map.
   *YES changes in the text:* a word at l.896–921 (and l.747–749), that `g` is the inverse of the factor of `ρ(γ₀)`; « past » becomes « future » at l.1310; `c₊` is positive, like `c`, at l.1235 and l.1429 (OQ-187). No theorem changes.
   *Releases at once ten rows:* `bbsrem:positive_negative`, `bbsrem:positive_negative2`, `bbsrem:cheminsing`, `bbsdef:hs_surface_interaction_singular_line`, `bbscor:de_sitter_region_homeomorphic`, `bbscor:Lclosed`, `bbsprop:hyphyp`, `bbsthm:thierry`, `bbsrem:easy_construct_singular_hyperbolic`, `bbsrem:cuttachyon2` (with the word of l.1310 corrected); and `bbsrem:pospos` after three dispatches.
   *Recommended:* YES, because with NO the proposition l.2056 and the theorem l.2175 are false as printed, by counterexamples, and with YES they are proved.
   *NO releases nothing at once:* the definitions of record are reversed, and the passages where the text says « attracting » are the ones to correct.
2. **OQ-211. In § 7.2: is « a spacelike slice » a Cauchy surface? CAUCHY / ACAUSAL. Are the singular lines there massive particles only? YES / NO.**
   *Releases* `bbsrem:itemize_spacelike_slice_through` and `bbscor:hs_sphere_lemma_surgery_key_spacetime`, with either first word, if the second is YES.
   *Recommended:* CAUCHY, YES, because the second sentence of the remark is then true as soon as « open retract » is read as an open slab, and it is not for an acausal slice.
3. **May l.1171–1174 (Gott and others) and l.1394–1402 (Matschull) be left out, as reports on the literature? YES / NO.**
   *Releases* `bbsrem:masspositive`, certified for its mathematics, and takes `bbsrem:kind_singularity_appears_several` out of the count.
   *Recommended:* YES, because these lines report results of other papers, and no proof here uses them.
4. **In the proposition l.3062, does « obtained by a surgery » include that `M′` is a slab `S × ℝ`? SLAB / LOCAL.**
   *SLAB:* « a space-like slice passes through the interaction » is added to the hypotheses; some `M̂` have none. *LOCAL:* the statement stays as printed, and is proved for every `M̂`.
   *Releases* `bbsprop:example`: LOCAL at once, SLAB after two or three dispatches, which are proposed now.
   *Recommended:* SLAB, because l.3053–3059 define the surgery with it, and the proof l.3084 uses the retract.
5. **Is « uniqueness is no longer true » (l.2767) established by two globally hyperbolic extensions of one spacetime, one with an interaction, that have no common extension? YES / NO.**
   *Releases* `bbsrem:uniqueness_maximal_globally_hyperbolic` after four or five dispatches; NO leaves it open, since no maximal extension is known to exist when interactions are allowed.
   *Recommended:* YES, because this is what the surgery of § 7 gives, and what the remark says it gives.
6. **May the proposition l.3243 be certified with the theorems it cites on `Ω` ([barbtz1, barbtz2, bks]) as hypotheses, named? YES / NO.**
   *Releases* nothing at once; `bbsprop:pp` after four dispatches or more, instead of ten or more.
   *Recommended:* YES, because the text says « it is proved » of them, and what the paper adds is the singular lines.
7. **May the theorem l.1832 be left out of the count, as a theorem of [cpt]? YES / NO.**
   *Takes out* `bbsthm:converse`.
   *Recommended:* YES, because its proof is « a direct translation » of a theorem that is not in Lean and is out of reach.

*No longer to be asked.* OQ-175: both halves are to be proved, § 2. OQ-193: useful only if 1 is NO; YES to it would then release the two corollaries of § 5. OQ-176: with 1, wording only. N70's questions 2 (for `bbsthm:stabletime`), 6 and 9: § 2, § 3.

With the recommended words: 46 now; **59** the same day (ten, two, one), of 66, once the texts of 1 are written; 61 after the six dispatches of § 3; 64 with § 6.3; `bbsrem:uniqueness_maximal_globally_hyperbolic` and `bbsprop:pp` last.

### What would settle this entry

- **§ 2:** the three compiled files audited; the null cylinder compiled; for the theorem on manifolds, one cap at one point of a metric whose cones vary. *Refuted* by a time function of `M*` for which `S_a` has a causal curve from a point of a line to itself or to another point of `S_a`; the compiled `key` excludes it.
- **§ 3:** `S₀⁰` acausal in `M⁰`, compiled. *Refuted* as said there.
- **§ 5:** the texts for OQ-179, written and reread by a second auditor.
