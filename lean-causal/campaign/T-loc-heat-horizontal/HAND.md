# T-loc-heat-horizontal: the proof chosen

Route 1, analyticity in x, by the trick of Bernstein. It needs no integral, no cut-off of the solution and no kernel: only the weak maximum
principle on a rectangle. Route 2 (Carleman) needs an integration by parts in two variables; route 3 (extension by 0) needs the
Fourier-Laplace transform or a growth condition. Both are longer in Lean.

1. Maximum principle. If P is smooth on [a,b] x [c,d] and P_t <= P_xx for t > a, c < x < d, then P is at most its maximum on t = a, x = c,
   x = d. Take P - eta (t - a), eta > 0, at a maximum: there P_t >= eta and P_xx <= 0, a contradiction.
2. Gradient. Let f be a solution near the closed square of centre p = (t0,x0) and radius s <= 1 (norm of the maximum), |f| <= M there,
   v = f_x, y = x - x0, r = s^2 - y^2, tau = t - t0 + s^2, chi = r tau, P = chi^2 v^2 + 15 s^6 f^2 on [t0 - s^2, t0] x [x0 - s, x0 + s].
   P_xx - P_t = (30 s^6 - 2 r^2 tau - 4 r tau^2 - 24 y^2 tau^2) v^2 + 2 (chi v_x - 4 y tau v)^2 >= 0, since r, tau, y^2 are in [0, s^2].
   chi = 0 on the parabolic boundary, so s^8 v(p)^2 <= P(p) <= 15 s^6 M^2, and |v(p)| <= 4 M / s.
3. f_x is a solution. If |f| <= M on the square of radius 2 delta, n steps of size s = delta/n give |d_x^n f| <= (4n/delta)^n M on the
   square of radius delta. The time lost at each step is s^2 <= s, so squares are enough.
4. n^n <= e^n n!, so |d_x^n f| <= M (4e/delta)^n n!; with the formula of Taylor-Lagrange, f(t, .) is analytic, for each t.
5. If w = v - u is 0 near (t0, x1), then for each t near t0, v(t, .) and u(t, .) are equal near x1, so on the whole horizontal segment in the
   ball U of centre p (identity theorem). So v = u near p. For « determined by the past » one needs only a point before p, not p, on the
   same horizontal line, in each open set.
6. Domain. S = T x {0}: a causal curve through (t,x), t in T, stays on the line of t; if it does not meet x = 0 it has one side, and it
   extends along the line to x = 0. So D+(S) u D-(S) = T x R, and Causality.Dominates.eventuallyEq_of_mem_union applies for T closed.
