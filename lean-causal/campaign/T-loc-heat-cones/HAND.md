# T-loc-heat-cones: the hand proof, redone

The planner's proof (evidence of the target) was redone line by line before the Lean. It is correct. The constants agree: 13 + 2n, hence 15 for
n = 1, as in Causal.HeatHorizontal.abs_dx_le. What it leaves implicit is marked [+].

Setting: F Euclidean, n = dim F, coordinates (t, x) on R x F, L = Delta - d_t, e in F with |e| <= 1.

## 1. The maximum principle on a cylinder

P continuous on [a,c] x K, K compact, W open, W in K. If d_t P <= sum_i d_i d_i P at the points with a < t <= c, x in W, then
P <= m on [a,c] x K as soon as P <= m on {a} x K and on [a,c] x (K minus W). Proof: Q = P - eta (t - a) has a maximum z. If z is not on the
parabolic boundary, d_t Q >= 0 (maximum from the left: t = c is allowed) and each d_i d_i Q <= 0, so eta <= d_t P - sum <= 0, a contradiction.

## 2. The estimate

f a solution near the closed ball of centre (t0,x0) and radius s of the norm max(|t|,|x|), |f| <= M there, g = d_e f. [+] s <= 1 is used, so that
[t0 - s^2, t0] x B(x0,s) is in this ball.

y = x - x0, r = s^2 - |y|^2, tau = t - t0 + s^2, chi = r tau, a_i = d_i chi = -2 y_i tau, d_i d_i chi = -2 tau, d_t chi = r.
P = chi^2 g^2 + K f^2.

- L(f^2) = 2 |grad f|^2 >= 2 g^2 (Cauchy-Schwarz: g = sum <b_i,e> d_i f, and |e| <= 1).
- g is a solution (the derivatives commute), so L(g^2) = 2 |grad g|^2.
- L(chi^2 g^2) = (2 chi Delta chi - 2 chi d_t chi + 2 |grad chi|^2) g^2 + 8 chi g grad chi . grad g + 2 chi^2 |grad g|^2
             = 2 |chi grad g + 2 g grad chi|^2 + (2 chi Delta chi - 2 chi d_t chi - 6 |grad chi|^2) g^2.
- On the cylinder 0 <= r, tau, |y|^2 <= s^2, so: -2 chi Delta chi = 4n r tau^2 <= 4n s^6; 2 chi d_t chi = 2 r^2 tau <= 2 s^6;
  6 |grad chi|^2 = 24 |y|^2 tau^2 <= 24 s^6. The sum is (26 + 4n) s^6 = 2K for K = (13 + 2n) s^6. So L P >= 0.
- chi = 0 for t = t0 - s^2 and for |y| = s, so P <= K M^2 there, and at (t0,x0): s^8 g^2 <= P <= (13 + 2n) s^6 M^2.

So |d_e f(t0,x0)| <= sqrt(13 + 2n) M / s.

## 3. Analyticity along the lines

k steps with s = delta/k: |d_e^k f| <= (C k/delta)^k M <= M (C e/delta)^k k! on the radius delta, if |f| <= M on 2 delta. The lemma of one
variable (analyticAt_of_bound) gives: z -> f(t, x + z e) is analytic. For a general e, scale it. Identity theorem on a segment.

## 4. If each fibre has a horizontal vector (0,e)

Let v = u where phi < phi(p), d phi > 0 on C(p). d phi_p (0,e) > 0, so there is s < 0, small, with phi(p + s(0,e)) < phi(p), and the segment in a
ball in V. By continuity v = u near p + s(0,e). For z near p, v = u near z + s(0,e), so on the horizontal segment from there to z. So v = u
near p. This is « unique across », upwards, and no regularity of the fibres is used. Downwards: the opposite cones. [+] Then the bridge
(UniqueAcross.dominates), which needs regular fibres. « Non-empty » is a consequence of the hypothesis.

More generally no cone is needed if each p has, in each open set, a point before it on its slice: v = u near this point, and the same argument.

## 5. If the fibre at p has no horizontal vector

If v, w in C(p) have dt v < 0 < dt w, then (dt w) v + (-dt v) w is in C(p) and is horizontal. So dt > 0 on C(p), or dt < 0 on C(p) [+] (both if
the fibre is empty: this case is included; the full fibre is excluded by itself, as it contains (0,e)). If dt > 0, there is an open N, p in N, such that
t increases strictly along <=_N. Let h be Tychonoff's solution in one variable of space, H(t,x) = h(t - t(p), <e, x - x(p)>), |e| = 1. H is a solution since
sum <e,b_i>^2 = 1. u + H is a solution, = u for t <= t(p), not u near p. So u is not determined by the past. If dt < 0: not by the future, with the
dual causality. Only one half is refuted in each case; nothing is claimed on the other one.

## 6. The equivalence

At each solution u: C dominates at u iff each fibre has a horizontal vector. The right side does not depend on u: so the equivalence holds for the
equation too, and to dominate at one solution is to dominate at all.
Asked: n >= 1, and each fibre regular (for « if » only). Constant cones: regular or full; the full cone is faster than a horizontal half-line.

## 7. The instance

|tau - c(p) <e,y>| <= a(p) <e,y>, |y| <= 2 <e,y>, (tau,y) not 0, with c, a continuous: closed, regular; contains a horizontal vector iff |c(p)| <= a(p).
c = sin t, a = 1: dominates. c = t, a = 1: does not, at any solution, though the cones with |t| <= 1 are good.
