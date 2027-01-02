# Dossier 4. The global theory

Region: paper btz (all), paper bbs § 6 and § 7, paper gx « An application: uniformization of BTZ-manifolds ». Sources: the strict Lean of `lean-gx/GX`, the curated ledgers,
`registers/DECISIONS.md`. « ETT n » is a chapter of `lectures/ett`; `thm:…` and `def:…` are its labels. « By hand » means: argued, not in Lean.
All the Lean names below were searched in the strict trees `lean-gx/GX` and `lean-causal/Causal` and exist there.

**Vocabulary** (ETT 12 and 13, kept). A *flat spacetime with particles* is an 𝔼_{≥0}-manifold of btz; *type α* of a singular point; *massive particle* (α > 0); *BTZ line* (α = 0).
An 𝔼₀-manifold has BTZ lines only. `reg(M)` is the set of the regular points, `reg_{>0}(M)` is M without its BTZ lines. The line of 𝔼₀ is light-like, and its holonomy is parabolic:
btz calls it « extreme BTZ ». The « BTZ-type singularities » of bbs § 7.3 are other lines: they are space-like, and their holonomy is hyperbolic. The course must give them two names.

---

## 1. Structural points

### P1. The three global adjectives, and what each asks of a surface
**In words.** Let M be a flat spacetime with particles, globally hyperbolic. It is a smooth 3-manifold for the charts (t, re^{iθ}) and (τ, z) (ETT `prop:singular-type` (3)). A
*smooth space-like Cauchy surface* Σ is a Cauchy surface which is a smooth surface of this manifold, also at its singular points, and whose tangent planes at the regular points are space-like.
The distance of Σ is the infimum of the lengths of the paths which are Lipschitz in the flat charts; the time spent at singular points counts for nothing.
- M is *Cauchy-compact* if it has such a Σ which is compact; *Cauchy-complete* if it has one which is a complete metric space.
- M is *Cauchy-maximal* if every Cauchy extension of M is onto (ETT `def:cauchy-extension`, `thm:cbg` (3)). The set A of the angles allowed in the extension does not matter, since a
  Cauchy extension creates no new type.
- M is *𝔼_A-maximal* if every injective local isometry M → N, N a globally hyperbolic 𝔼_A-manifold *each component of which meets the image*, is onto. For M connected: N connected.

**Lean.** `GX.SmoothCauchy.IsSmoothCauchyCompact`, `GX.SmoothCauchy.IsSmoothCauchyComplete`, `GX.E0Class.IsCauchyMaximal`, `GX.E0Class.isCauchyMaximal_iff_of_subset`,
`GX.EGeZeroAbsMax.IsEAMaximalOver`, `GX.EGeZeroAbsMax.IsEAMaximal`, `GX.E0Class.IsCauchyEmb.image` (one Cauchy surface is sent to one if and only if each is).
**Needs** ETT 12. **On it rest** P3 to P9. Cauchy-complete is not in ETT: there the word « complete » (`def:complete`) is about causal curves, so the course must say « Cauchy-complete » always.

### P2. Spears
**In words.** In 𝔼₀, the *spear* of vertex (v, 0) and radius R is V = J⁺((v,0)) ∩ {r ≤ R} = {r ≤ R, r ≤ 2(τ − v)}. Its boundary is the *head* {r = 2(τ − v), r ≤ R} and the *shaft*
{r = R, τ ≥ v + R/2}. A *spear neighbourhood* of vertex p around a BTZ line Δ of M is the image of V by an isometry which sends the vertex to p and is defined near V.
(1) If M is globally hyperbolic and **Cauchy-maximal**, every point p of every BTZ line is the vertex of a spear neighbourhood. So the line goes to infinity towards the future, with a tube of
constant radius around it. (2) Let Σ be any Cauchy surface of a globally hyperbolic M, and let p ∈ Δ be before Σ, where Δ has a spear neighbourhood. Then for every small R the spear of vertex p and radius R
meets Σ along the graph of a continuous function τ_Σ on the closed disc {r ≤ R}, above the rim of the head; τ_Σ is of class Cⁿ if Σ is, n ≥ 1. (3) The spears around the BTZ points of Σ
can be chosen disjoint and forming a locally finite family, Σ compact or not.
**Lean.** `GX.EGeZeroSpears.IsSpearNbhd`, `GX.EGeZeroTube.btzlem_tube`, `GX.EGeZeroTube.exists_spear_chart`, `GX.EGeZeroAddParam.add_BTZ_param`, `GX.EGeZeroSpearFamily.exists_spears`.
**Needs** ETT `thm:singular-cbg`, `prop:btz-past`. **On it rest** P3, P4, P5. All angles are allowed elsewhere in M.

### P3. Surgery: a disc or a cusp
**In words.** Let M be globally hyperbolic and Cauchy-maximal.
(1) *Disc to cusp.* If Σ is a smooth space-like Cauchy surface of M, complete or compact, there is a smooth space-like Cauchy surface Σ* of reg_{>0}(M) which is **complete**, equal to Σ off disjoint spears,
and equal to Σ near each massive point. Around a BTZ line it is τ = τ_Σ + g(r), with g = 1/r near the line.
(2) *Cusp to disc.* Let M₀ be an 𝔼_{>0}-manifold, globally hyperbolic and Cauchy-maximal, Σ₀ a smooth space-like **complete** Cauchy surface, M₁ its maximal BTZ-extension. Then M₁ has a smooth
space-like complete Cauchy surface Σ₁, equal to Σ₀ off disjoint spears of radii as small as one wants, one for each BTZ line, and cutting each line once; it is compact in each spear.
**Lean.** `GX.EGeZeroSpearFamily.exists_star`, `GX.CuspCauchy.SpearFamily.isSmoothCauchySurface_star`, `GX.EGeZeroCaps.exists_capped`, `GX.EGeZeroSpearFamily.isSmoothCauchyComplete_reg_of_compact`.
**Needs** P2; for (2) also `GX.EGeZeroBluntInside.exists_cuspSpears`. **On it rest** P4, P5, P8. There can be infinitely many BTZ lines, and massive particles of any angle.

### P4. A compact Cauchy surface leaves no room
**In words.** Let M be a globally hyperbolic 𝔼_A-manifold with a compact Cauchy surface, A any set of angles.
(1) M is Cauchy-maximal if and only if it is 𝔼_A-maximal. In particular M is then BTZ-maximal: no BTZ line can be added to it.
(2) If M is Cauchy-maximal, reg_{>0}(M) is globally hyperbolic, Cauchy-complete, and maximal among **all** globally hyperbolic 𝔼_{A∖{0}}-manifolds each component of which meets it. For an
𝔼₀-manifold: reg(M) is absolutely maximal in the sense of Barbot.
**Lean.** (1) `GX.EGeZeroAbsMax.cauchy_abs_max_over`, `GX.EGeZeroAbsMax.btzprop_cauchy_abs_max`, `GX.EGeZeroAbsMax.isBTZMaximal_of_isCauchyMaximal`. (2) `GX.EGeZeroRegMax.btzprop_abs_max`,
`GX.AbsMaxPrinted.abs_max_e0_printed`. Corrected by DEC-364 (the components of the targets) and DEC-368.
**Needs** lemma K (section 2), P2, P3. **On it rest** P6, P7.

### P5. Completeness and maximality pass through the BTZ lines
**In words.** Let M be a globally hyperbolic flat spacetime with particles. The following are equivalent: (i) reg_{>0}(M) is Cauchy-complete and Cauchy-maximal; (ii) some globally hyperbolic BTZ-extension of M is
Cauchy-complete and Cauchy-maximal; (iii) the maximal BTZ-extension of M is Cauchy-complete and Cauchy-maximal. For (ii) ⇒ (i), Cauchy-maximality passes alone.
**Lean.** `GX.EGeZeroConservation.btzthm_BTZ_Cauchy_completness`, `GX.EGeZeroConservation.btzthm_BTZ_Cauchy_completness'` (no extension given in advance),
`GX.EGeZeroRegComplete.btzprop_reg_complete`, `GX.EGeZeroRegComplete.isCauchyMaximal_reg`, `GX.EGeZeroConservation.surjective_of_cauchy`.
**Needs** P2, P3, ETT `thm:btz-max`. **On it rests** the meaning of « three steps » (ETT `thm:three-steps`): if M₁ is Cauchy-complete, then M₂ is already Cauchy-maximal, and the third step adds nothing.
This theorem is not used in the proof of the main theorem P9; it is a goal of the course in itself.

### P6. The regular part determines the spacetime
**In words.** Let M and N be globally hyperbolic, Cauchy-compact and Cauchy-maximal flat spacetimes with particles. Every isomorphism reg(M) → reg(N) is the restriction of one and only one isomorphism M → N.
It is enough that M and N are globally hyperbolic and BTZ-maximal.
**Lean.** `GX.EGeZeroExtensions.CommonReg.btzcor_common_reg`, `GX.EGeZeroExtensions.CommonReg.existsUnique_iso_of_reg`, `GX.EGeZeroExtensions.CommonReg.btzcor_common_reg_tfae`.
**Needs** P4 (1), ETT `thm:btz-max`. **On it rests** the injectivity in P9.

### P7. Uniformization of the regular part (and of M)
**In words.** Let M be a connected 𝔼₀-manifold, globally hyperbolic, Cauchy-compact, Cauchy-maximal, with at least one BTZ line, and with π₁(reg M) not metabelian. Let (𝒟, ρ) be a developing pair of reg(M),
Γ = ρ(π₁), Λ its limit set (in the boundary of Minkowski space). Then ρ is injective, Γ is discrete and without torsion, 𝒟 is **injective on the universal covering of reg(M)**, and its image is the convex open set
Ω⁺(Λ) = ⋂_{w∈Λ} I⁺(Π_w), where the Π_w are light-like planes. So reg(M) ≅ Γ∖Ω⁺(Λ), and this depends on Γ only.
The whole M: on the covering M̃ branched along the BTZ lines, 𝒟 is still injective, its image is Ω⁺(Λ) with one open light-like half-line in ∂Ω⁺ for each line of M̃, and M ≅ Γ∖𝒟(M̃) for the *BTZ topology*.
**Lean.** `GX.btz_uniformization_regFuture`; in the printed class `GX.DeformationSpace.dev_injective_range`; the whole M `GX.btz_uniformization` (with π₁(reg M) free and not abelian);
future completeness `GX.btz_isBTZFutureComplete_C1`. Flat spacetimes of any dimension: `GX.uniformization_of_absMax`.
**Needs** P4 (2) and the theorems of Barbot. **On it rests** the injectivity in P9, and « ρ_L is discrete and faithful » in P8. Only the image of reg(M) is used for P9; M̃ and the BTZ topology are not.

### P8. The two spaces, and the map between them
**In words.** Let g, s ≥ 0 with 2g − 2 + s > 0, and Γ_{g,s} = ⟨a_i, b_i, c_j | ∏[a_i,b_i] ∏c_j = 1⟩.
- A *marking* of an 𝔼₀-manifold M is an isomorphism Γ_{g,s} → π₁(reg M) with a bijection of {1,…,s} onto the set of the BTZ lines, such that c_j or c_j⁻¹ is a loop going once around the j-th line.
  The loops around a line form one conjugacy class.
- The *deformation space* Def(g,s) is the set of the marked, connected, globally hyperbolic, Cauchy-compact, Cauchy-maximal 𝔼₀-manifolds, up to the isomorphisms which respect the markings up to conjugation.
  Such an M is homeomorphic to Σ × ℝ, Σ a compact Cauchy surface, and its lines are the {q_j} × ℝ.
- ρ : Γ_{g,s} → Isom₀(𝕄) is *admissible* if its linear part is injective with a discrete image, each ρ_L(c_j) is parabolic, and the translation part of ρ(c_j) is orthogonal to the light-like vectors fixed by
  ρ_L(c_j). The last condition says exactly that ρ(c_j) has a fixed point. Adm(g,s) is the set of the admissible ρ up to conjugation in Isom₀(𝕄).
- The holonomy gives a map Hol : Def(g,s) → Adm(g,s), well defined, s = 0 included. It respects the sense in which the c_j turn. If s ≥ 1, all the c_j of an element turn in the same sense, for both sets: the
  element is *direct* or *opposite*, never both.

**Lean.** `GX.HolonomyPrinted.Marking`, `GX.HolonomyPrinted.isLoopAround_iff_isConj`, `GX.DeformationSpace.MarkedMfd`, `GX.DeformationSpace.DefSpace`, `GX.DeformationSpace.MarkedMfd.exists_product`,
`GX.BTZAdm.IsAdmissible`, `GX.DeformationSpace.AdmClass`, `GX.DeformationSpace.hol`, `GX.DeformationSpace.btzprop_hol_map`, `GX.CuspCover.same_direction`, `GX.DeformationSpace.AdmClass.isOpposite_iff`.
**Needs** P7 or Barbot for « discrete and faithful », ETT `thm:singular-geroch`, `prop:isometries`. **On it rests** P9.

### P9. The main theorem
**In words.** Let s ≥ 1 and 2g − 2 + s > 0. The holonomy is a bijection Def(g,s) → Adm(g,s). It is also a bijection from the direct part onto the direct part: this second form, with the orientation of the punctured
surface fixed, is the statement of record (DEC-393; « s ≥ 1 » is DEC-394). In particular **each admissible ρ is the holonomy of a globally hyperbolic, Cauchy-compact, Cauchy-maximal 𝔼₀-manifold with s BTZ lines**.
That the direct part of Adm(g,s) is the tangent bundle of the Teichmüller space is classical (Goldman; Troyanov and Hulin), cited, and not in Lean.
**Lean.** `GX.DeformationSpace.btzthm_princ`, `GX.DeformationSpace.btzprop_surjective`, `GX.DeformationSpace.hol_injective`, `GX.SurjConstruct.exists_of_isAdmissible`.
**Needs** P4, P6, P7, P8 and the construction of section 2 (S1 to S6).

### P10. Massive particles in anti-de Sitter space: one clock, one maximal extension, and why it fails with collisions
**In words.** Let M be a Hausdorff spacetime with a countable basis, locally AdS₃, whose singular points are on massive particles of any cone angles, without interaction.
(1) M has a Cauchy surface, smooth or not, if and only if it has no time loop and compact intervals. Then it has a time function which is smooth, lines included, increases strictly, and whose levels are all Cauchy surfaces;
and M is diffeomorphic to S × ℝ, each vertical line being a whole singular line or a time-like curve which avoids them.
(2) With a Cauchy surface S which has a countable basis, compact or not, M has a maximal Cauchy extension without interaction, and two of them are isometric by an isometry which is the identity on M.
(3) If interactions are allowed in the extensions, a maximal one still exists, and is **no longer unique**: for every globally hyperbolic M₁ and every point p of a particle of angle < 2π, the open part M₁ ∖ J⁻(p) has two
maximal extensions, one of which contains M₁, the other having an interaction in the place of p, and no spacetime contains both. Uniqueness comes back if no new interaction may be introduced.
**Lean.** (1) `GX.SingularChartStructure.IsParticleStructure.isGloballyHyperbolicFor_iff`, `GX.CauchyReach.globallyHyperbolic`, `GX.SmoothTimeFunction.bbsprop_ghtime` (smooth off the lines),
`GX.TimeSmoothLines.exists_isSmoothTimeFunctionOn_of_isGloballyHyperbolicFor` (on the lines too), `GX.SplittingSmooth.exists_splitting_diffeomorph`.
(2) `GX.SingularChartStructure.exists_maximal_cauchyEmbedding_causal`, `GX.SingularChartStructure.maximal_extension_unique`, `GX.SingularChartStructure.exists_maximal_extension_unique`.
(3) `GX.InteractionExists.exists_maximal_extension`, `GX.InteractionExists.exists_two_maximal_extensions`, `GX.InteractionClauseCauchy.exists_unique_maximal_of_cauchy`.
**Needs** for (3), the spacetime e(Σ) of an interaction (the region of collisions and HS-surfaces). **On it rest** the global constructions with collisions.

---

## 2. Tools, and the shortest routes

### 2.0 What the first course gives, and what it does not
| needed here | in `lectures/ett` | what remains to be proved |
|---|---|---|
| 𝔼₀, its order, past of a BTZ point, isometries near the line | 11: `def:btz`, `prop:btz-past`, `prop:isometries` | nothing. The holonomy P_{±2π} around the line is there; that it is parabolic is one line |
| local properties, global hyperbolicity ⟺ Cauchy surface, M ≅ S × ℝ, lines preserved, smooth clock | 12: `thm:singular-local`, `thm:singular-geroch`, `cor:singular-converse`, `thm:singular-smooth` | « M ≅ Σ × ℝ with lines {q_j} × ℝ » is `thm:singular-smooth` (2), or the flow in the proof of `thm:singular-geroch` |
| maximal Cauchy extension, M connected or not | 12: `thm:singular-cbg` | nothing. That it keeps the lines and π₁(reg): see S6 |
| M ∖ {BTZ lines} is globally hyperbolic | 12: Exercise `ex:remove-btz` (1) | nothing; quote it as a statement |
| BTZ-extensions, causally convex image, maximal one exists and is unique | 13: `def:btz-extension`, `thm:btz-points` (1), `thm:btz-max` | P6 follows from it with P4 (1) |
| Cauchy, BTZ, Cauchy: three steps | 13: `thm:three-steps`, Example `ex:tube` | P5 says when two steps are enough. ETT has no notion of complete surface |
| gluing of spacetimes, Hausdorff criterion | 1, 9: `thm:gluing`, `prop:hausdorff` | a criterion when one piece adds BTZ points: `GX.EGeZeroGluing.btzlem_extension_hausdorff` |
| cones over ideal triangles give BTZ lines | 12: Example `ex:radiant` | it is the linear case of the surjectivity, by polyhedra; not in Lean, and with no compact Cauchy surface there |
| lemma K, spears, surfaces with a metric, absolute maximality, developing maps with an image, representations | not there | everything |
| anti-de Sitter space | not there: ETT 12 is flat and quotes bbs | P10. The local work is the same, because the AdS particle models are conformally static (section 5) |

**Lemma K.** *In a connected, globally hyperbolic flat spacetime with particles N, let S be compact and connected, and such that each of its points has a causally convex open neighbourhood U for which S ∩ U is a Cauchy surface
of U. Then S is a Cauchy surface of N.* (`GX.EGeZeroAbsMax.isCauchySurface_image`; general form `Causal.Causality.isCauchySurface_of_isLocallyCauchy_of_pushUp_of_isOpen_Jplus`.) Proof: take N ≅ S_N × ℝ
with causal vertical lines (`thm:singular-geroch`). Near a point of S a vertical line crosses S once, from the past side to the future side. The set of the x ∈ S which are the lowest point of S on their line is open and closed
in S, so it is S: hence S is the graph of a continuous function h on a compact open subset of S_N, so on S_N. A causal curve can only cross the graph upwards, so S is acausal; an inextensible curve leaves every compact set, so it crosses it.

**Other tools.** Convexity of a Cauchy extension (ETT `lem:convex`). A curve which enters a spear enters it by the head (`GX.EGeZeroTube.past_img_spear`). Domain of dependence of a part of S as a
localisation of Cauchy-maximality (`GX.EGeZeroTube.mem_range_of_mem_dom`). A vertical null line of a chart into 𝔼₀ has no limit off the BTZ lines (`GX.EGeZeroRegMax.vertical_noLimit`).

### 2.1 P2 (spears)
*Idea: put the tube in a local extension, where nothing else is, then bring it back by maximality.* Near p ∈ S ∩ Δ, S a Cauchy surface, take U small, with points of type 0 only. The domain of dependence D(S ∩ U) is an 𝔼₀-manifold. Remove from it
the future of a closed disc {τ = R/2, r ≤ R}, and glue an open piece of 𝔼₀ which contains the spear; the result is Hausdorff, globally hyperbolic, with the same Cauchy surface. So the maximal Cauchy extension of D(S ∩ U) contains a spear
at p. A smaller one is in the domain of dependence of S ∩ V, V̄ ⊂ U; this domain glues to M along D(S ∩ V), with Cauchy surface S. As M is Cauchy-maximal, it is in M.
For (2): each vertical line of the spear starts before Σ, and has no limit in M, so it crosses Σ; once, since Σ is acausal. A smooth Σ is transverse to ∂_τ because ∂_τ is light-like. For (3), take disjoint locally finite neighbourhoods O_b in Σ; spears in the
D(Σ ∩ O_b) are disjoint and locally finite (`GX.EGeZeroTube.exists_spear_subset_dom`).

### 2.2 P3 (surgery)
The induced metric of the graph τ = T(r, θ) in 𝔼₀ is δ dr² + (…)², δ = 1 − 2∂_rT − (∂_θT/r)²; the graph is space-like if δ > 0.
*Cusp.* T* = T + g(r), g′ ≤ 0, g = 0 for r near R, g = 1/r near 0. Then δ increases by −2g′ ≥ 2/r², the vertical projection Σ* → Σ does not increase lengths, and the axis is at infinite distance (log r is bounded by the length). So Σ* is
complete, with no sum over the spears (`GX.BTZCuspCap.cusp_in_spear`, `GX.BTZCuspCap.log_min_le_localLength`). *Cap.* On a complete Σ₀, T → +∞ at the axis: otherwise spirals of finite length on Σ₀ would reach the axis
(`GX.EGeZeroBluntInside.tendsto_atTop_of_complete`). Take φ∘T, φ constant above a level, 0 ≤ φ′ ≤ 1 (`GX.BTZCuspCap.cap_in_spear`). Distances may decrease; but a cusp of a complete surface contains a collar of width ≥ 1
(`GX.EGeZeroCaps.exists_width`), so a Cauchy sequence of Σ₁ ends in one spear, where Σ₁ is compact, or off all the caps, where Σ₁ is Σ₀. That both are Cauchy surfaces is a comparison of heights along a causal curve: no intersection numbers.

### 2.3 P4 (absolute maximality)
(1) Let φ : M → N be injective, N connected. The image of a compact Cauchy surface is compact, connected, locally Cauchy; it is a Cauchy surface of N by lemma K. So N is a Cauchy extension of M, and φ is onto.
(2) Let j : reg_{>0}(M) → N. Glue M and N along reg_{>0}(M). *The one difficult point is that M̄ = M ∪ N is globally hyperbolic*, and there the intervals J(p, q) with p on a BTZ line and q ∈ N. Take a spear at p. If the line of p did not leave
J⁻(q), then by compactness of the circle a whole vertical null line would be below a point of N, and would converge in N; this is impossible, because τ is an affine parameter of it. So the curves from p to q leave the spear by a compact part of
the shaft, and J(p, q) is the union of two compact sets (`GX.EGeZeroRegMax.MixedData.exists_bound_axis`, `GX.EGeZeroRegMax.MixedData.isCompact_diamond`, `GX.EGeZeroRegMax.exists_pushout`). By (1), M → M̄ is onto, so N = reg_{>0}(M).

### 2.4 P5 (conservation)
(ii) ⇒ (i): complete by P3 (1). Maximal: a Cauchy extension N of reg_{>0}(M) has no BTZ line (a line would meet the Cauchy surface which comes from M without its lines); glue as in 2.3; M is causally convex in M̄, so each Cauchy surface of M is one
of M̄, and M̄ = M. (i) ⇒ (iii): let M₀ = reg_{>0}(M), M₁ its maximal BTZ-extension, M₂ a Cauchy extension of M₁. *Step 1*: each BTZ line of M₁ has a spear in M₁. Take one in the maximal Cauchy extension of M₁; Σ₀ is complete, so
τ₀ → +∞ at the axis, and Σ₀ is a Cauchy surface of M₀ ∪ reg(Int spear); M₀ is maximal, so the regular part of the spear is in M₀, and M₁ ∪ Int(spear) is a BTZ-extension of M₁. Hence M₁ is Cauchy-complete by P3 (2). *Step 2*: a
Cauchy surface of M₀ is one of reg_{>0}(M₂), so M₀ = reg_{>0}(M₂); hence M₂ is a BTZ-extension of M₁, and M₂ = M₁. (iii) ⇒ (ii) is clear.

### 2.5 P6 (regular part)
M and N are BTZ-maximal by P4 (1). For 𝔼₀-manifolds they are two BTZ-maximal extensions of the same spacetime reg(M), and `thm:btz-max` (1) gives the isometry and its uniqueness. With massive particles, first extend φ to them: φ keeps the
chronology, so near a massive point its values stay in a compact interval of N, and two cluster points have the same future.

### 2.6 P7 (uniformization)
(a) P3 gives a complete space-like Cauchy surface Σ* of reg(M). (b) The developed image S of its lift is the graph of a function on ℝ²: the projection to the horizontal plane does not decrease lengths, so it is a covering of ℝ². Hence 𝒟 is
injective (`Causal.Flat.uniformization_injective`, `Causal.Flat.exists_developsCC_of_isCauchyComplete'`). (c) As π₁ is not metabelian, Γ has a loxodromic element, and acts freely and properly on
a convex open set Ω(S) which contains 𝒟's image, equal to Ω⁺(Λ) or Ω⁻(Λ), with Γ∖Ω(S) globally hyperbolic (`GX.e0RegM_holonomy`, `Causal.Flat.Lox.bcor_loxo_proper_both`, `Causal.Flat.blem_loxregular`). (d) reg(M) is absolutely maximal (P4 (2)), so
it fills Γ∖Ω(S) (`Causal.Flat.range_eq_omegaS_of_absMax`). (e) The past case is excluded by one BTZ line: a light ray going down to it would have a limit in Ω⁻, and in reg(M)
(`GX.false_of_sing_of_pastComplete`). Steps (b), (c) are Barbot's work on flat spacetimes. They are in lean-causal, in all dimensions, but they are long; the course should state them as one cited theorem, with its Lean name.

### 2.7 The shortest complete route to the main theorem P9
Quoted from ETT: `thm:singular-geroch`, `thm:singular-smooth`, `thm:singular-cbg`, `thm:btz-max`, `prop:isometries`, `thm:gluing`. Quoted from Barbot: 2.6 (b), (c), and the theorem « ρ_L is discrete and faithful ».

**Well defined.** W1. Two charts at a BTZ point differ by (τ, z) ↦ (τ + a, e^{ib}z), so the small loops around a line are conjugate, and their holonomy is conjugate to P_{±2π}: parabolic, with a fixed point, so tangent
(`GX.HolonomyPrinted.holonomy_isLoopAround`). W2. ρ_L is injective and discrete (`GX.BTZAdm.linearPart_comp_faithful_discrete`, from 2.6 (a) and « not metabelian »). W3. An isomorphism which respects the markings lifts, and conjugates the holonomies.

**Injective.** I1. Let M, N have the same ρ. By P7, 𝒟_M and 𝒟_N are injective with the same image Ω⁺(Λ(ρ(Γ))); this is where a BTZ line is used. I2. 𝒟_N⁻¹∘𝒟_M descends to an isometry reg(M) → reg(N) compatible with the markings. I3. It extends to M → N
by P6. So injectivity needs P2, P3 (1), P4, P6, P7; it does not need P5, nor M̃, nor the BTZ topology, nor Remark 4.19 of Barbot.

**Surjective.** Let ρ be admissible, and u_j a future light-like vector fixed by ρ_L(c_j).
- S1 *Cusps.* The orbits of the u_j are discrete and stay away from 0, and small horoballs {−⟨x,u⟩ < t₀} at different vectors of the orbits are disjoint (`GX.CuspOrbits.exists_horoballs`). Algebra of Γ, free, and the bound −⟨o, Ao⟩ = 1 + k·(height)².
- S2 *The horoballs cover* the hyperbolic plane ℋ for t large (`GX.CuspCover.exists_cusp_cover`). The relator is a closed polygon with vertices in one orbit; cut it into triangles from a vertex o, and add on each side c_j the triangle
  with third vertex u_j. Modulo Γ the sides cancel in pairs, so the signed number of triangles over a point is a constant d. Near u_j only the j-th added triangle counts, for ±1, by the sense of c_j. So d = ±1, the triangles cover ℋ, **and all the c_j turn in the same
  sense** (`GX.SignedCount.exists_degree_orbit`, `GX.SignedCount.strip_count`). This replaces the finite area and the ideal triangulation.
- S3 *The surface.* Choose p_j fixed by ρ(c_j): it exists by tangency (`GX.CuspPotential.exists_fixed_of_tangent`). With an invariant partition of unity, one function for each horoball, one gets f : ℋ → 𝕄 smooth with f(ρ_L(γ)x) = ρ(γ)f(x), f = p_j near the cusp j, and
  |df| ≤ C (`GX.CuspPotential.exists_potential`). For κ > √2·C, S = {κx + f(x)} is smooth, space-like, acausal and entire: ⟨ΔP,ΔP⟩ ≥ (κ − √2C)²⟨Δx,Δx⟩ (`GX.KappaSurface.kappa_surface`).
- S4 *The quotient.* The domain of dependence D(S) is open and convex, B = ρ(Γ)∖D(S) is globally hyperbolic with Cauchy surface ρ(Γ)∖S, and π₁(B) = Γ since D(S) is convex (`GX.DomainQuotient.quotient_dependenceDomain`, `GX.DomainQuotient.exists_devPair`).
- S5 *Filling.* Near the cusp j, S is the graph τ = r/2 + κ²/2r, and the tube {0 < r < R, τ − r/2 > κ²/2R} of 𝔼₀ embeds in B (`GX.CuspTube.exists_tubeEmbedding_domOpens`). Put the s lines back: the result is Hausdorff, causal, and its
  intervals are compact (`GX.CuspFill.exists_fill`; the point is again that a line leaves the past of each event of B, `GX.CuspFill.exists_top`). The cap of 2.2 in each tube makes the Cauchy surface compact, by S2 (`GX.CuspFillCauchy.exists_fill_cauchyCompact`).
- S6 *Maximal.* Take the maximal Cauchy extension N (ETT). Its lines are those of M, prolonged, since each one meets the Cauchy surface. The flow of a causal field tangent to the lines retracts N on a Cauchy surface contained in M, so
  π₁(reg M) = π₁(reg N), and the marking and the holonomy pass to N (`GX.SurjConstruct.exists_maximal_extension`).

The Lean route is shorter than the printed one for S: no triangulation, no crease, no cited theorem on finite area. Cost in Lean: about 16 000 lines for S, 10 000 for P2 to P4. For a reader, S is the more elementary half.
**A possible shortening, by hand and not complete.** P4 (2) is used for P9 only through « reg(M) fills Γ∖Ω⁺(Λ) ». One would like to fill Γ∖Ω⁺(Λ) directly by S5 and to apply lemma K to M inside it. What is missing is that the tubes can be taken low enough on each line to
contain the point of a compact Cauchy surface of M. I did not find this step.

### 2.8 P10
Lean route for (1): one Cauchy surface gives compact intervals, by a descent in static charts (ultrafilters, no strong causality); then Hawking's or Geroch's function, smoothed by a countable sum of smooth steps; the flow of a field which is vertical near the lines. For (2): existence by
Zorn (the bound of a chain needs a countable basis, which comes from the developing map, and from the fact that each line meets S); uniqueness by gluing along the greatest common part, Hausdorff by the first corresponding point.
This is ETT `thm:cbg` again. *For the course, the shortest route is to check that these spacetimes form a geometry, rigid and with the restart property (ETT `def:geometry`, `def:rigid`, `def:restart`), exactly as in `prop:singular-restart`; then `thm:cbg` gives (2), with
« every other extension embeds ».* This check for AdS is by hand: the Lean of lean-gx is a parallel development, not an instance of the one of ETT. For (3): cut out the closed past cone of p and glue a piece of the spacetime e(Σ) of a collision
(`GX.CollisionGlue.exists_collision_of_globallyHyperbolic`); a spacetime containing both would send p and the interaction to the same point.

---

## 3. Examples and counter-examples

| example | what it shows | Lean |
|---|---|---|
| {τ < 0} ⊂ 𝔼₀, with the surface {τ = −1} | globally hyperbolic and Cauchy-complete, not Cauchy-maximal: no spear (P2), and not future complete (P7) | `GX.EGeZeroSpears.pastHalf_no_spearNbhd`, `GX.e0PastHalf_isE0CauchyComplete`, `GX.e0PastHalf_counterexample_DEC118` |
| 𝔼₀ ⊃ {τ < r/2, r > 0}: the tube of ETT 13 | Cauchy-maximal, and its maximal BTZ-extension is not: « Cauchy-complete » is needed in P5 | `Causal.SingularBTZExample.e0_example` |
| M → M ⊔ 𝕄 | without a condition on the components, nothing is 𝔼_A-maximal | `GX.EGeZeroAbsMax.false_of_isEAMaximalLetter` |
| Σ = {τ = 1 − \|Re z\|/4} in 𝔼₀ | a Cauchy surface whose function τ_Σ is not differentiable in any spear: « smooth » must be asked of Σ | `GX.EGeZeroAddParam.exists_nonsmooth` |
| a real analytic Cauchy surface of reg(𝔼₀), light-like along circles near the axis | near a missing line, « smooth » is not enough, « space-like » is needed | `GX.EGeZeroBluntSpear.exists_nonsmooth` |
| a flat pillow × ℝ with four particles of angle π | P4 (1) holds, with massive particles; a part of it is not maximal | `GX.EGeZeroAbsMax.exists_instance_true`, `GX.EGeZeroAbsMax.exists_instance_false` |
| R = reg_{>0}(M) and M | same regular part, not isomorphic: BTZ-maximality is needed in P6 | `GX.EGeZeroExtensions.CommonReg.exists_instance` |
| infinitely many BTZ lines | P5 and the surgery need no finiteness | `GX.EGeZeroConservation.exists_instance_infinite` |
| Γ(4)∖I⁺(0) with its six cusps filled | the first Cauchy-compact spacetime with BTZ lines; linear holonomy | `GX.LevelFour.exists_level_four_maximal`, `GX.LevelFour.exists_level_four_conclusions` |
| (g,s) = (0,3), the group of level 2 | all the hypotheses of P8 and P9, with a marking; by hand, each of the two parts is one point | `GX.SurjConstruct.exists_level_two`, `GX.DeformationSpace.exists_markedMfd_zero_three` |
| (g,s) = (1,1), **the punctured torus** | a ↦ L(1 1; 1 2) + u, b ↦ L(1 −1; −1 2) + v is admissible if and only if −u₀+u₁+2u₂+v₀−v₁+2v₂ = 0; up to conjugation there remain two numbers α = ⟨u,(0,2,1)⟩, β = ⟨v,(0,−2,1)⟩; the spacetimes with this linear part are a plane, and only the origin is linear | `GX.TorusInstance.isAdmissible_rep_iff`, `GX.TorusInstance.isConjRep_rep_iff`, `GX.TorusInstance.bijOn_pt`, `GX.TorusInstance.exists_mfd` |
| **s = 0**: Γ∖I⁺(0) and Γ∖I⁻(0), Γ cocompact | same holonomy, same surface × ℝ, and no morphism from one to the other: one expands for ever, the other contracts. Without a BTZ line, nothing says which | `GX.BTZHolInj.hol_not_injective_of_cocompact`; for the integral matrices ≡ 1 mod 3 which preserve x²+y²−3t²: `GX.CocompactFuchsian.hol_not_injective` |
| (g,s) = (0,2), ρ cyclic | 2g−2+s > 0 is needed: the two « cusps » are one light-like line, the horoballs do not cover, and the c_j turn in opposite senses | `GX.CuspOrbits.exists_isAdmissible_zero_two` |
| ρ and ρ composed with the reflection of Γ | both admissible, never conjugate: two copies, hence the fixed orientation | `GX.BTZAdm.two_copies`, `GX.BTZAdm.exists_two_copies` |
| M(S) = ℝ × S, −dt² + cos²t μ, S a hyperbolic surface with cone points | the explicit spacetimes of bbs § 7.1: one particle of angle θ over each cone point of angle θ. They are Cauchy-**maximal** among the spacetimes without interaction, S compact or not; by hand, for S compact with cone points, a vertex can be added when interactions are allowed | `GX.UnorientedHypConeStructure.spacetime_particle_printed`, `GX.HypConeStructure.isMaximalCauchy_level` |
| t ↦ −e^{−t}, ℝ × {point} | a static spacetime over one point has larger Cauchy extensions; over a geodesic space with two points it has none | `GX.StaticMaximal.exists_extension_of_point`, `GX.StaticMaximal.surjective` |
| the static domain of the universal covering of AdS₃; the covering itself | the first is the maximal extension of a smaller one; the second has no Cauchy surface | `GX.StaticMaximal.adsStaticSubdomain_maximal_extension`, `GX.CauchyReach.adsCover_isEmpty_cauchySurface` |
| S × ℝ, S a sphere with three cone points, and a point of a particle | two maximal extensions with a compact Cauchy surface (P10 (3)) | `GX.InteractionExists.instance_two_maximal_extensions` |
| a Cauchy surface of M, without the particles | it is not a Cauchy surface of the regular part: signals disappear in the particles | `GX.SingularChartStructure.bbsrem_ghnongh` |
| the diamond I⁺(p) ∩ I⁻(q) | a causally convex open set whose boundary is not covered by its future and past parts; for a Cauchy extension it is | `GX.diamond_frontier_not_covered`, `GX.SingularChartStructure.IsCauchyEmbeddingFor.bordgh_particle` |
| a slit cylinder | a discontinuous strictly increasing function, and no continuous one: « continuous » is needed in « time function ⟺ stably causal » | `GX.ContinuousNeeded.slitCylinder_continuous_needed` |
| AdS₃, closed space-like discs | « a space-like slice through p » is not enough for cylindrical neighbourhoods; a Cauchy surface, or a closed acausal slice without edge, is (OQ-211, DEC-389) | `GX.AcausalSlice.adsQuadric_instance`, `GX.AcausalSlice.nhds_hasBasis_isSmoothCylindrical` |

### Constructions of bbs § 7 (goals rather than supports: nothing else in this region rests on them)
- **Surgery.** Let Σ be a causal HS-sphere with time-like singular points only, causally regular, and let θ be the angle of the circle of photons which bounds its future hyperbolic disc. Then e(Σ) without the chronological future and past of its vertex p₀ is isometric
  to the set {|t − t₀| ≤ σ} of the model of a particle of angle θ. *Idea: seen from outside its light cone, a collision is a single particle.* (`GX.SurgeryKey.surgery_key`.) Hence small cylindrical neighbourhoods of a point of a particle and of p₀
  correspond outside these cones (`GX.AcausalSlice.surgery_corollary_of_isAcausal`), a particle can be replaced by a collision, and near a collision every spacetime is so obtained (`GX.SurgeryEvery.example_every`). If one particle arrives, the whole spacetime with the collision, for every scattering, with the given Cauchy surface before the point: `GX.SurgeryAnyCollision.surgery_any_collision`; and what the surface does not know, a circle of length θ: `GX.SurgeryAnyCollision.exists_circle_of_universes`, `exists_isometry_iff`. If several particles arrive, both cones of the point are changed, and the initial surface is exchanged once, before one chooses what goes out: `GX.SurgerySeveral.exists_initial`, `surgery_several_particles`, `exists_isometry_iff_gluing`; two into two: `GX.SurgerySeveral.instance_two_into_two`.
- **Cylindrical neighbourhoods**: a ball U ∋ p whose boundary meets I^±(p) along discs which lie in two disjoint closed slices. They form a basis at each point of a Cauchy surface, and two small slices bound a slab whose closure is a strong deformation retract of M
  (`GX.SingularChartStructure.IsCylindrical`, `GX.SmoothSlices.itemize_spacelike_slice_through_smooth`). The slab itself is not a retract (`GX.not_isRetract_open_frontier_levels`).
- **Lines with hyperbolic holonomy** (bbs § 7.3). Let S be an oriented surface with compact geodesic boundary circles, π₁(S) not cyclic, and two complete hyperbolic metrics without cusp which give the same length to each circle. The pair of holonomies acts freely and properly on
  Ω = {x ∈ AdS₃ : the plane dual to x does not meet the hull of the limit set}. To the quotient one can add, for each circle, one singular line in the future and one in the past (`GX.CompleteSurfacePair.exists_spacetime`; compact pair of pants
  `GX.PantsSurface.exists_spacetime_pants`, with a funnel `GX.FunnelPants.exists_spacetime_fpants`). It is an analogue of P9's surjectivity, and not of P5: nothing is said of a maximal extension of this kind.

---

## 4. The story

**The question.** A flat universe with particles which go at the speed of light: can it be described completely, and by what? The answer is: by its regular part, hence by a group of isometries of Minkowski space, hence by a hyperbolic surface with cusps and a tangent vector to the space of these surfaces; and each such datum occurs, once.

**What surprises.**
- To complete a spacetime by its BTZ lines destroys nothing: completeness and maximality pass in both directions (P5). The lines are at a finite distance in the spacetime, but at an infinite distance along the surface. A disc around a line can be exchanged with a cusp.
- One BTZ line decides the direction of time. Without it, a holonomy has two universes, one which expands and one which contracts (s = 0). With it there is one.
- The condition « the translation part of ρ(c_j) is tangent » looks like linear algebra. It says that ρ(c_j) has a fixed point, that is, that there is a place for the line.
- The cusps all turn in the same sense, and this is proved together with « the surface has finite area », by counting triangles.
- Compactness replaces estimates: in a connected globally hyperbolic spacetime, a compact surface which is locally Cauchy is Cauchy.
- A collision is invisible from outside its light cone; this is why a maximal extension is not unique when collisions may appear.

**What a naive reader would believe wrongly.**
- That « maximal » has one meaning. Cauchy-maximal, BTZ-maximal and 𝔼_A-maximal are three notions; they agree when there is a compact Cauchy surface.
- That a Cauchy surface of M, without the points of the lines, is a Cauchy surface of reg(M). It is not, for BTZ lines and for massive ones.
- That a Cauchy-complete spacetime with BTZ lines is future complete. It must also be maximal.
- That Ω(S), D(S) and the image of 𝒟 are always equal. D(S) ⊂ Ω(S); equality with the image of 𝒟 is maximality.
- That the metric extends to the lines, or that the distance of the surface needs it. Lengths ignore the singular points.
- That the theorem puts a topology, or a complex structure, on the space of spacetimes. It is a bijection of sets.
- That bbs's « BTZ-type singularity » is a BTZ line of btz.

---

## 5. Generality: state the general form

- P2 to P6: every flat spacetime with particles, massive lines of every angle > 0 included, connected or not, any number of lines. Only P7, P8, P9 are for 𝔼₀-manifolds. P4 is for every set A of angles.
- P2 (2): every Cauchy surface, with no regularity; class Cⁿ for every n ≥ 1, analytic included.
- P4 (1): a compact Cauchy surface is enough; it need not be smooth. The targets may be in any universe.
- P6: « globally hyperbolic and BTZ-maximal » is enough; reg or reg_{>0}; the isomorphism itself extends.
- P7 (flat spacetimes), S3 (the surface S_κ) and S4 (Γ∖D(S)): every dimension.
- P8: the holonomy of a Cauchy-compact M is admissible without « Cauchy-maximal »; s = 0 is allowed in P8.
- S2 holds for a closed word in any group with a representation in SO₀(1,2) which is proper, with cusp orbits away from 0. S5: countably many tubes, B flat and globally hyperbolic.
- P10: every cone angle, also > 2π; S second countable instead of compact; smooth and rough Cauchy surfaces give the same notion (`GX.CauchySmoothing.defined_cauchy_surfaces_smooth`). The definitions, rigidity from a surface and causal convexity are for every curvature κ, under named
  hypotheses; the theorems are for κ = −1. Nothing global is proved for κ = +1, and there is no theorem on BTZ-extensions for κ ≠ 0.
- *Why flat and AdS go together.* A particle model of AdS₃ is, near its line, conformal to ℝ × (cone of angle θ over a half-sphere): a static spacetime over a geodesic space. So the local properties of ETT 11 and 12 hold, and the causal theorems of ETT need nothing else. By hand for
  the course; in Lean the static charts of `GX/Lorentz/LineStatic*.lean` do this.
- Stable causality: for a smooth time-oriented metric, stably causal ⟺ a continuous time function ⟺ a smooth one (`GX.MetricDomination.LorentzMetric.bbsthm_stabletime`); the same on a spacetime with massive particles, lines included, and it is enough to look at the regular
  part (`GX.SingularDomination.bbsrem_stablecausal`, `GX.RegularMetric.bbslem_singstable_ofRecord`). It is not used in P1 to P10: the clock comes from ETT.

---

## 6. What is missing, by hand, or wrong in the papers

**Missing or by hand.**
- The identification of Adm(g,s), direct part, with the tangent bundle of Teichmüller space: cited (btz l.1166), not stated in Lean. No topology on the two sets, so nothing on continuity.
- That the compact surface Σ of a marked M is orientable of genus g: by hand (π₁ of the punctured surface alone does not exclude a Klein bottle). That a homeomorphism M ≅ Σ × ℝ gives a marking, and conversely: by hand.
- s = 0: that Def(g,0) is two copies of the same set is by hand; the Lean has one group, of genus 4 by hand, and no marked term.
- There is no Cauchy-compact example with both a massive particle and a BTZ line. Theorem P9 has no analogue with massive particles.
- The uniformization is stated in Lean for developing pairs on reg(M); the theorems of Barbot which it uses fill most of `lean-causal/Causal/Flat`. A self-contained proof for the groups with cusps, dimension 3 only, has not been looked for in Lean; it would be worth a look for the course.
- « Globally hyperbolic » in the rows of btz is « no time loop, compact intervals » (DEC-358). The equivalence with a Cauchy surface is ETT `cor:singular-converse`.
- The Lean of this region uses two relations ≤ and ≪. The course, like ETT (DEC-387), has ≤ only. For x on a BTZ line, I⁺(x) is the set O⁺(x) of ETT `prop:off-lines`: the statements translate word for word.
- P10 by the theorem of ETT 9 (geometry, rigidity, restart) is by hand.
- bbs § 7.4, two particles whose collision produces a BTZ-type line: it has no numbered statement and no Lean. That the slab M′ of `example_every` is large is not said. In bbs § 7.3, M ≅ S × ℝ is not proved; M is strongly causal, and its domain Ω is not convex.

**Said wrongly in btz** (facts; the corrected forms are above).
- Main theorem: « s ≥ 1 » is missing (DEC-394); « T𝒯 » needs an orientation of the punctured surface (DEC-393). In its proof, the space ℳ_{g,s}(𝔼) of all complete maximal flat spacetimes does not inject in T𝒯: the past ones, and those with hyperbolic ends, are in it. The composite with reg is injective.
- « 𝔼_A-maximal » has no condition on the components of the targets, so it is never satisfied (DEC-364).
- The formulas of the head and the shaft do not agree with any vertex (DEC-116 (c), DEC-361). « Smooth » is missing on Σ in two lemmas (DEC-366).
- The spears of a complete surface can be infinitely many: « disjoint » has to be « disjoint and locally finite ». The surface obtained by extending a circle has a crease; the definition asks a smooth one. In both cases the statements are true and the proofs are repaired by 2.2.
- Proof of absolute maximality: that the set K′ of the shaft is compact in M̄ is not argued; the repair is the vertical null line of 2.3.
- Connected components of a curve in a spear: only those which enter the interior (`GX.EGeZeroCurveSpear.exists_printed_false_e0`). The corollary on the isometries of 𝔼_α excludes α = 2π (`GX.IsomFamily.twoPi_counterexample`).

**Said wrongly in gx** (last section): « Cauchy-complete » has to be « Cauchy-compact and Cauchy-maximal » in the two theorems; the image of M̃ is the union of the half-lines and of ⋂ I⁺(Π_w), not the printed intersection (DEC-28, DEC-129).
With the natural topology of M̃, « future complete » can never hold when there is a BTZ line, because the chronological future of a point above a line is then empty (`GX.BTZTildeData.not_isFutureComplete_natCausality`), and 𝒟 is not continuous there;
whence the second topology, the BTZ topology. This is a reason not to put M̃ in the main line.

**Said imprecisely in bbs**: « continuous » for time functions; « a space-like slice » for « a Cauchy surface » (DEC-389); the coordinates ζ = z^{1/α} centred at different points of a line are not C² compatible; « the maximal extension if we allow interactions » without saying that one exists; « complete », « without cusp » and
« one orientation » in § 7.3 (DEC-349); the equality i(M) = I⁻(S⁺) ∩ I⁺(S⁻) when one side is empty.

---

## 7. Proposed order, and pictures

**Chapter A. Surfaces and spears.** A1 Smooth space-like surfaces and their distance; Cauchy-compact, Cauchy-complete (P1). First example at once: ℋ modulo a group, {τ = c} in 𝔼₀. A2 Spears (P2), with {τ < 0}. A3 A disc or a cusp (P3).
**Chapter B. Maximality.** B1 Three notions of maximal; lemma K; P4 (1). B2 A line leaves the past of every event; the amalgam M ∪ N; P4 (2). B3 The regular part determines the spacetime (P6). B4 Completing destroys nothing (P5), and back to the three steps and the tube of ETT 13.
**Chapter C. From a spacetime to a group.** C1 Developing maps; the theorem of Barbot, quoted; P7. C2 Why one BTZ line gives the direction of time; s = 0. C3 Loops around a line, markings, admissible representations (P8). C4 Injectivity.
**Chapter D. From a group to a spacetime.** D1 Cusps and horoballs. D2 Counting triangles. D3 The surface κx + f(x). D4 Its domain of dependence, and the tubes. D5 Filling, capping, maximal extension. D6 The main theorem; (0,3); the punctured torus.
**Chapter E. Particles in anti-de Sitter space.** E1 The model is conformally static; clocks, product, maximal extension (P10 (1), (2)), as in ETT 12. E2 Static spacetimes are maximal; the spacetimes M(S). E3 Surgery: a collision seen from outside. E4 Two maximal extensions (P10 (3)). E5 Lines with hyperbolic holonomy.
Chapter E needs the collisions region first (e(Σ), HS-spheres); A to D need only ETT 11 to 13, so they can come before it. The application of gx (M̃, the BTZ topology, future completeness) fits after C2 as an optional section: it uses the branched coverings of gx and nothing later rests on it.

**Pictures worth drawing.**
1. A spear in the half-plane {θ = 0}: vertex, head, shaft, and Σ as a graph which crosses the shaft.
2. The same spear with Σ cut, the cusp going up along the line on one side, the cap on the other: one surface, two completions.
3. The mixed interval J(p, q): p on the line, q outside the spear, the compact band of the shaft.
4. {τ < 0} and the tube of ETT 13 side by side: complete and not maximal; maximal and not complete.
5. Lemma K: a compact surface in a product, its lowest points, and the surface which would have two sheets.
6. The polygon of the relator cut into a fan, with a light-like triangle on each side c_j, in the disc model; the horoballs which cover.
7. ℋ and S_κ in Minkowski space: near each light-like direction u_j, S_κ is a translate by p_j of κℋ; the tube above it; the axis p_j + ℝu_j.
8. Ω⁺(Λ) with its light-like planes, and the half-lines on its boundary which are the BTZ lines.
9. Γ∖I⁺(0) and Γ∖I⁻(0): two cones over the same surface, one opening and one closing; with a BTZ line, only the first.
10. For the punctured torus, the (α, β) plane over one point of Teichmüller space: displacements of ρ(a) and ρ(b) along their axes.
11. A particle; the same with the past cone of a point replaced by two particles which collide: M₁ ∖ J⁻(p) in both, in grey.
