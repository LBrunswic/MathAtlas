# Determination up to gauge: the proof by hand

Target `T-abs-determination-gauge`, Q7 of `programme/pde/QUESTIONS.md`. Everything below is in Lean except where it is said « by hand only ».

## 1. The statement

M is a Hausdorff, locally compact space with a countable basis, with a causally arc-connected causality. An equation has its solutions Sol(U) ⊂ B^U.
A sheaf 𝒢 of groups of maps U → G acts on them, compatibly with restriction; the action may use the germ of χ, as A ↦ A + dχ.
For two solutions u, v on M, the equivalences between u and v are the sections of a sheaf of maps, Iso(u,v)(U) = {χ ∈ 𝒢(U) : χ·u = v on U}. Only this
sheaf enters the proof.

For an open U and p ∈ U let P_U(p) = {y : y ≤_U p, y ≠ p}. For S closed, M' = M ∖ S, D = D⁺(S).

* (E) *u is determined by the past up to gauge.* Each p has arbitrarily small U such that, for v ∈ Sol(U) and an equivalence χ on an open O ⊃ P_U(p),
  there are an open N' with p ∈ N' ⊂ U and an equivalence χ' on N' equal to χ near each y ∈ P_{N'}(p).
* (R) *The stabilisers of u are determined by the past.* Each p has arbitrarily small U such that s ∈ 𝒢(U) with s·u = u and s = 1 near each y ∈ P_U(p) is
  1 near p. So two equivalences on U which are equal near each y ∈ P_U(p) are equal near p. It holds if the action is free.
* (A) *S is not reached again.* Each s ∈ S has a U such that no y ∈ closure(D ∖ S) satisfies y ≤_U s, y ≠ s.
* (L) *≤ is locally closed*: each point has arbitrarily small open U with ≤_U closed in U × U.

**Theorem.** Assume (E), (R), (A), (L). Let χ₀ be an equivalence between u and v near S. Then there is an equivalence χ on an open set which contains D⁺(S),
equal to χ₀ near each point of S. It is unique, as a germ along D⁺(S); (R) alone gives the uniqueness.

(A) holds if S is acausal, D⁺(S) is closed and there is no time loop: a point y ∈ D⁺(S) is after a point s' of S, and y ≤ s gives s' = s, then y = s.
« D⁺(S) closed » does not follow from « S closed and acausal » (by hand only): in ℝ × ℝ let S = {t = −√(1+x²)}. The ray t = −|x| from (0,0) does not meet S, so (0,0) ∉ D⁺(S); but (−ε,0) ∈ D⁺(S)
for small ε > 0, since −ε − |x| < −√(1+x²) for |x| large. So D⁺(S) is not closed. The condition is only sufficient: this S is not reached again, since the closure of D⁺(S) is above S.
(A) holds for a Cauchy surface S with J⁺(S) closed, as then D⁺(S) = J⁺(S). In this case the theorem for D⁺(S) and D⁻(S) gives an equivalence on M.

**The free case.** If the stabilisers are trivial, two equivalences are equal where both are defined. Then neither (A), nor (L), nor local compactness is needed, for any closed S. Let T be the open set of the points near which
there is an equivalence: these are equal on the overlaps, so they give one equivalence on T. If a point of D⁺(S) is not in T, there is a first point w which is not in T; P_{M'}(w) ⊂ T, and (E) gives an equivalence near w: a
contradiction. For the trivial group this is `thm:determination`, for a solution u.

## 2. The proof

**Tools on the order.**

1. If p ∈ D and q ≤_{M'} p, then q ∈ D. Put a curve from q to p after a curve which ends at q and is inextensible before its beginning.
2. *First point.* Let V be open with V ∩ S = ∅, and B ⊂ V closed in M. For p ∈ B ∩ D there is w ∈ B, w ≤_V p, with no other point of B before it in V. It
   is the argument of `thm:determination`: a decreasing sequence of B lies on a curve of V, which is extensible before its beginning since p ∈ D, so it
   converges to a point before all of them, which is in B.
3. *Last exit.* If y ≤_V w, w ∈ N, y ∉ N, with N open and closure(N) ⊂ U, there is z ∈ ∂N with y ≤_V z ≤_V w and z ≤_U w.
4. If ≤_U is closed, K ⊂ U is compact and no point of K is before x in U, then no point of K is before w in U, for w near x (tube lemma).

**Gluing (Godement).** Let Z ⊂ M be any subset, M metrizable. A family of germs (σ_z), z ∈ Z, which is locally given by sections is given by one section on
an open set which contains Z: take a locally finite cover by the domains, shrink it to closed sets, and keep the points where all the sections whose closed set
contains the point have the same germ. This is what answers danger (c): two equivalences may be glued because they agree at the points of D, not only near the past.

**Step 1.** For O ⊃ S open, let Z_O be the set of the p ∈ D with y ∈ O for all y ≤_{M'} p. It contains S, and the past of its points. *Z_O is open in D.*
Let x ∈ Z_O be a limit of points w_k ∈ D ∖ Z_O. Take a small N ∋ x with closure in a U ⊂ O where ≤_U is closed. There is y_k ≤_{M'} w_k which is not in O. By the last
exit there is z_k ∈ ∂N, z_k ≤_U w_k, z_k ∈ D ∖ Z_O. By 4 there is z ∈ ∂N, a limit of points of D ∖ Z_O, with z ≤_U x, z ≠ x.
 - if x ∈ S, this contradicts (A);
 - so closure(D ∖ Z_O) does not meet S. If x ∉ S, we choose x first in closure(D ∖ Z_O), by 2, and this is again a contradiction.

**Step 2.** *Uniqueness.* If f on O and f' on O' are equivalences equal near S, they are equal near each p ∈ Z_O ∩ Z_{O'}: otherwise there is a first point of the closed set
where they are not, and (R) says that they are equal near it.

**Step 3.** Let Z be the union of the Z_O, for all the equivalences f on O equal to χ₀ near S. By steps 1 and 2 and the gluing, there is one equivalence f on an open set which
contains Z, equal to χ₀ near S. Assume Z ≠ D. The closure of D ∖ Z does not meet S, by step 1, so D ∖ Z has a first point w, and P_{M'}(w) ⊂ Z. By (E) there is an equivalence h near w,
equal to f near each y ∈ P_{N'}(w). *h = f near each q ∈ Z which is near w*: take N small and U as before; the points of ∂N before w in U are good, so (4) those which are
before q in U are good too; if q is not good, there is a first point of closure(N) before q in U which is not good; it is not in N, by (R), so it is in ∂N: a contradiction.
So the germs of f on Z and of h at w glue to an equivalence on an open set which contains Z ∪ {w} ⊃ S ∪ {y ≤_{M'} w}. So w ∈ Z: a contradiction. ∎

No maximal element is needed (danger (b)): the uniqueness makes the union of all the equivalences coherent.

## 3. The dangers, and the counter-examples

« Necessary » is said here for an equivalence χ₀ which is given near S and has to be extended. If one only asks that u and v be equivalent near D⁺(S), by some equivalence, then (b) below still shows that (R) is necessary, but in (a) and (c) v = u, and they say nothing.

**(a) Two values on two parts of S.** *It happens.* On ℝ × ℝ with the light cones, S = {t = 0} ∪ {t = 1}, A = A' = 0, χ₀ = 0 near t = 0 and 1 near t = 1. (E), (R), (L) hold. An equivalence is
locally constant, and D⁺(S) = {t ≥ 0} is connected. So (A) is necessary. It does not happen for an S which is not reached again: this is step 1.

**(b) Non trivial stabilisers which are not determined by the past.** On ℝ × ℝ with the light cones, let 𝒢(U) be the functions χ : U → ℝ which are 0 where t < 0, x ≤ 0 or x ≥ 1, and
continuous on {t ≥ 0}. They act by w ↦ w + (χ mod 1) on the maps w : U → ℝ/ℤ which are locally the class of such a function. Let u = 0, and v = x mod 1 for t ≥ 0, 0 < x < 1, and v = 0
elsewhere: near x = 1 it is the class of x − 1. An equivalence is a lift of v; there is one near each point, and none on the segment {1} × [0,1], since it would go from 0 to 0 and
increase as x. (E) holds: a lift near the events before p is a lift near p plus an integer, constant since these events are connected. For p on {t = 0}, all the lifts are suitable: so the choice is not
determined, and (R) fails. S = {t = −1} is a Cauchy surface. So **existence at each step, without uniqueness, is not enough**: the obstruction is a torsor under the stabilisers, on {t ≥ 0}.

**(c) (L) is necessary.** On ℝ × ℝ, a signal goes along the verticals in {x ≤ 0}, and along the lines x + t = const. in {x > 0}, which stop at the wall {x = 0}. Let S = {(0,0)} ∪ {(0,x) : x ≥ 1}, which is closed and
acausal, A = A' = 0, χ₀ = 0 near (0,0), and 1 near the rest of S. The relation ≪ is empty. The vertical {(t,0) : t ≥ 0} and the points with x > 0, t ≥ 0, x + t ≥ 1 are in D⁺(S). An equivalence is locally constant: it is 0 on the
first set and 1 on the second one, and (1,0) is in the closure of the second. All the other hypotheses hold. `thm:determination` does not need (L), since there the good set is open for free.

**The weaker conclusion, without (A)** (by hand only; from the audit). « Equivalent near D⁺(S) by some equivalence » is false too. Let M = ℝ × (ℝ² ∖ a closed disc), with the round light cones, and the equation dA = 0, A = 0, A' = dθ, θ the angle around the disc.
Let S be the union of {0} × (a thick closed ring around the disc, at a distance from it, with a gap) and {1/2} × (a piece of the ring, which covers the gap and more than 1/2 on each side of it). The angle is a function near each of the two pieces, so A' = dχ₀ near S. Let γ be a circle around
the disc, in the middle of the ring, of half-width more than 1/2. A point of {1/2} × γ is in the second piece, or its past at t = 0 is in the first one, and does not meet the disc; so {1/2} × γ ⊂ D⁺(S). As ∫_γ dθ = 2π, A' is not exact near D⁺(S). The other hypotheses hold as in section 4.
Without (L), it is not known whether the weaker conclusion holds.

## 4. Maxwell's potential

𝒢 = the functions of class C^∞, A ↦ A + dχ. Two potentials with the same field are locally equivalent (Poincaré), and the stabilisers are the locally constant functions.

**Theorem.** For the equation dA = F, F given, a potential is determined by the past up to gauge if and only if the causality is *connected before each point*: each p has arbitrarily small U
such that a function which is locally constant near P_U(p) is constant on P_{N'}(p) for some N' ∋ p. It is enough that P_U(p) be connected for arbitrarily small U.

*If*: let A' = A + dχ near P_U(p), and A' − A = dψ on a ball. Then χ − ψ is locally constant near P_U(p), so constant near p on it, equal to k, and χ' = ψ + k is suitable. *Only if*: apply (E) to A' = A and a locally
constant χ. The new χ' is constant near p.

(R) holds if P_U(p) is not empty for each U. A constant cone field with regular fibres which are not empty has both properties: P_U(p) = U ∩ (p − K) is convex for U convex. So the half-lines are suitable,
and the light cones; no causality with a regular cone determines A itself (`Causal.PdeNegative`).

For an equation on the field dA, for instance Maxwell's, the same holds if the field is determined by the past. For n = 1 the field of a solution is locally constant, and this is proved. For n ≥ 2 it is the
energy lemma, in `lean-lorentz`.

## 5. Not settled

* Local compactness is used (steps 1 and 3); no counter-example without it. It is not needed for a free action.
* The weaker conclusion without (L).
* Yang–Mills: the statement applies, with 𝒢 the maps to the group and the action on the connections; (R) holds as soon as P_U(p) is not empty for each U, since a stabiliser is parallel (by hand only). (E) is the uniqueness
  of the solutions up to gauge, which is not local in the potential.
* Metrics: the changes of gauge are diffeomorphisms, which are not sections of a sheaf on M: the theorem does not apply as it is.
