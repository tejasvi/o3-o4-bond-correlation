# H_BESSEL_NOTE_v1: the zonal sandwich for horizontal insertions (SH4 of HZ_PLAN_v1 §2.0): proof, interval-check design, TRB_H needs and price
pk08, written 2026-11-07T11:39:25Z (date -u). Every path:sha8 below was computed by sha256sum when this note was assembled.

Note only: no run, no code. Brief: request of 2026-11-07 ("the H-BESSEL note, SH4 in pk15/HZ_PLAN_v1.md §2.0").
Inputs: pk15/HZ_PLAN_v1.md:3d8bab53 §0 item 1 and §2.0 SH4; the S4 chain (S4_U_CERTIFIED_v2, the TRB code). Marks as in HZ_PLAN_v1:
[D] derived here; [D, awk] / [D, bc] a hand number from awk (float) or bc (60 digits), not certified; [E] estimate.

## 0. Answer first
- **Claim H-BESSEL is proved analytically, for every J > 0, with explicit constants** [D]. For N >= 3, every J > 0 and every integer l >= 0,
  (N-1)/2 - c_N/J - l(l+N-2)/(2J) < w_l/v_l < (N-1)/2, with c_N = 2 + (N-1)(N-3)/8: c_3 = 2 and c_4 = 19/8.
  - So eps_H(t) = c_N t: 6.67e-3 (N = 3) and 7.92e-3 (N = 4) at J = 300.
  - The true sup is (nu^2 + 3/4)/(2J) to leading order, i.e. 1.667e-3 and 2.914e-3 at J = 300 [D, awk]. The analytic constants are 4x and 2.7x loose. The upper bound has no slack at all.
- **Method.** Two comparison bounds for the Bessel ratio r_mu(x) = I_{mu+1}(x)/I_mu(x), from its Riccati equation. Each has a 3-line proof (§2) and is not quoted from the literature:
  - (L) r_mu(x) > 1 - (mu + 1/2)/x for mu >= 1/2;
  - (U) r_mu(x) < x/(mu + 1/2 + sqrt(x^2 + (mu + 1/2)(mu + 3/2))) for mu > -1/2.
  - An exact identity (§3) turns (U) into the uniform c_N/J.
- **Uniform in J >= 300, stated reason.** Both inequalities hold pointwise for every J > 0, and the slack c_N t grows with t. So its t = 1/300 value bounds every J >= 300. No t-pieces and no interval check are needed for the proof.
- **The sandwich (§4).** On each Pi_l, then tensored with the other two rows' kernels (positive) and conjugated by A = V K^{1/2}:
  ((N-1)/2 - c_N t) T^2 - P_L <= H_e <= ((N-1)/2) T^2.
  - P_L = A*(L_r^2 K)A/(2J) >= 0, with kernel p_L(xi_e) K, p_L(xi) = (N-1)/2 - xi + (xi^2 - (N-1) xi)/(2J).
  - SH4's Use needs eps_H < (N-1)/2 - c_e, about 0.33 at worst (t edge, N = 3). c_N/300 is at least 42x below that.
- **Interval check C-HB (§5).** It becomes a control, not a proof step:
  - a backward Bessel recurrence in arb, started from the (L)/(U) enclosure;
  - the tail l >= ceil(sqrt(8J + 16)) bounded analytically by (nu^2 - 1/4)/(2J);
  - it reproduces SH4's awk numbers, at under 0.001 core-h.
- **TRB_H (§6).** It is S4(a)'s two-column twisted trace with one quadratic insertion p_L(xi_e) on one inter-column kernel.
  - New: an exact insertion series, tables one degree higher for the U3 part, and per-bond majorants with cross terms in the remainders. Both rows share every moment table.
  - Price [E]: build 8-12 h and 2 review packets; compute 1.0-2.5 core-h for both N and both rows. SH4 estimated 0.3-0.6. The remainder's table degrees are the driver (§6.3).

## 1. Setup
- K_r(sigma, sigma') = e^{J(sigma.sigma' - 1)} on S^{N-1}, zonal. Funk-Hecke gives K_r = sum_l v_l Pi_l, Pi_l the projection on degree-l spherical harmonics.
  - v_l = c_N' e^{-J} J^{-nu} I_{l+nu}(J), nu = (N-2)/2, with c_N' independent of l and J (Gegenbauer integral of e^{Jx}).
  - v_l > 0.
- xi o K_r has kernel J(1 - x) e^{J(x-1)} = -J d/dJ e^{J(x-1)} (x = sigma.sigma'). Differentiating the Funk-Hecke integral gives xi o K_r = sum_l w_l Pi_l with w_l = -J dv_l/dJ.
  - Using I_mu' = I_{mu+1} + (mu/J) I_mu with mu = l + nu: d log v_l/dJ = -1 + r_mu(J) + l/J.
  - So g_l := w_l/v_l = J (1 - r_mu(J)) - l (HZ_PLAN_v1 §2.0's formula).
- Put a := mu + 1/2 = l + (N-1)/2, and note l(l+N-2) = mu^2 - nu^2. The two halves of the claim are:
  - (upper) g_l <= (N-1)/2 iff r_mu(J) >= 1 - a/J;
  - (lower) g_l >= (N-1)/2 - eps - l(l+N-2)/(2J) iff J r_mu(J) <= J - a + eps + (mu^2 - nu^2)/(2J).

## 2. Two Bessel-ratio bounds by Riccati comparison [D]
- **Riccati equation.** From I_mu' = I_{mu+1} + (mu/x) I_mu and I_{mu+1}' = I_mu - ((mu+1)/x) I_{mu+1}:
  r' = F(x, r), with F(x, y) = 1 - 2a y/x - y^2 and a = mu + 1/2. The power series of I_mu gives r_mu(x) = x/(2a + 1) + O(x^3) as x -> 0+.
- **Comparison lemma.** Let phi be C^1 on (0, inf).
  - If phi' <= F(x, phi) on (0, inf), and phi(x0) < r(x0) for arbitrarily small x0, then phi < r on (0, inf). The same holds with both inequalities reversed.
  - Proof: d = r - phi satisfies d' >= -p d, with p = 2a/x + r + phi continuous. So (d e^P)' >= 0 for P' = p, and d(x0) > 0 gives d > 0 on [x0, inf); x0 can be taken below any x.
- **Lemma 1 (L).** For mu >= 1/2 (a >= 1) and x > 0: r_mu(x) > 1 - a/x.
  - phi = 1 - a/x gives phi' - F(x, phi) = a(1 - a)/x^2 <= 0. And phi(x0) < 0 < r(x0) for x0 < a.
  - At mu = 1/2 the bound is exponentially tight: r_{1/2} = coth x - 1/x, so r - phi = 2/(e^{2x} - 1).
- **Lemma 2 (U).** For mu > -1/2 (a > 0) and x > 0: r_mu(x) < psi(x) := x/(a + S), with S = sqrt(x^2 + b^2) and b^2 = a^2 + a.
  - A direct computation gives (psi' - F(x, psi)) (a + S)^2 = a + a^2 - b^2 + b^2/S = b^2/S > 0.
  - As x -> 0+, psi = x/(a + b) + O(x^3) with a + b < 2a + 1 (since b < a + 1/2), so psi > r near 0.
  - b^2 = a^2 + a is the best b in this family: the leading-order condition a + a^2 - b^2 >= 0 forces it. It makes (U) exact to second order in 1/x at fixed mu.

## 3. Proof of H-BESSEL [D]
- **Upper.** By Lemma 1 (mu = l + nu >= nu >= 1/2 for N >= 3): g_l = J(1 - r_mu) - l < a - l = (N-1)/2. This holds for every J > 0 and l >= 0. It is attained asymptotically at N = 3, l = 0: g_0 = 1 - 2J/(e^{2J} - 1).
- **Lower.** By Lemma 2: E_l := (N-1)/2 - g_l - l(l+N-2)/(2J) < F_J(a) + (nu^2 - 1/4)/(2J), with F_J(a) := a - J + J^2/(a + S) - (a^2 - a)/(2J) and S = sqrt(J^2 + a^2 + a).
  - With u := S - J > 0 (so a^2 + a = u(2J + u)), an exact rearrangement [D; checked with bc to 60 digits at five points] gives
    J F_J(a) = 2u - u^2/2 - (u^2 + a u + a)/(J + u + a) < 2u - u^2/2 <= 2.
    - Steps: J^2/(a + S) = S - a - a/(a + S); then (a^2 - a)/(2J) = u + u^2/(2J) - a/J. So J F_J = a(a + u)/(a + J + u) - u^2/2. Then substitute a^2 = u(2J + u) - a in the numerator.
  - Hence E_l < c_N/J with c_N = 2 + (nu^2 - 1/4)/2 = 2 + (N-1)(N-3)/8, for every J > 0 and every l >= 0.
- **Tail.** If u >= 4, i.e. a^2 + a >= 8J + 16, then 2u - u^2/2 <= 0 and E_l < (nu^2 - 1/4)/(2J). This holds in particular for l >= L0(J) := ceil(sqrt(8J + 16)).
- **Sharpness** [D, awk; recurrence of §5 in floats].

  | N | J | max_l g_l (at l) | max_l J E_l (at l) | min_l (g_l + l(l+N-2)/(2J)) |
  |---|---|---|---|---|
  | 3 | 300 | 1.000000000 (0) | 0.499993 (24) | 0.998333 |
  | 3 | 10^5 | 1.000000000 (0) | 0.500003 (447) | 0.999995 |
  | 4 | 300 | 1.498745815 (0) | 0.874309 (23) | 1.497086 |
  | 4 | 10^5 | 1.499996250 (0) | 0.874999 (446) | 1.499991 |

  - These reproduce SH4's awk numbers. The second-order adiabatic expansion of the Riccati solution predicts sup_l J E_l -> (nu^2 + 3/4)/2 = 0.5 and 0.875, at a^2 ~ 2J. The (L)/(U) bounds held at every computed l (0 violations).
  - The bound c_N comes from (U)'s own maximum at u = 2 (a^2 ~ 4J). The float maximum of J F_J + (nu^2 - 1/4)/2 is 1.698 (N = 3) and 2.074 (N = 4) at J = 300, rising to 1.994 and 2.369 at J = 10^6 [D, awk].
- **Uniformity.** Both bounds are pointwise in J, so the claim needs no t-pieces. eps_H(t) := c_N t increases with t, so the t = 1/300 value bounds every J >= 300. The reason is the same as for S4's REASON lines: a J-free statement with a slack monotone in t.

## 4. The operator sandwich and P_L (Corollary H-NORM) [D]
- **On one row.** On each Pi_l, v_l > 0 and §3 give
  ((N-1)/2 - c_N t) v_l - l(l+N-2) v_l/(2J) < w_l < ((N-1)/2) v_l.
  So on L^2(S^{N-1}): ((N-1)/2 - c_N t) K_r - L_r^2 K_r/(2J) <= xi o K_r <= ((N-1)/2) K_r, with L_r^2 = -Delta_{sigma_r}. All three operators are functions of L_r^2 and commute.
- **Tensoring.** K = K_T (x) K_M (x) K_B and K_e = (xi o K_r) (x) (the other two rows' K's), both positive. X <= Y on row r and Z >= 0 on the others give X (x) Z <= Y (x) Z. This holds on all of L^2((S^{N-1})^3), and so also on the O(N)-invariant subspace.
- **Conjugation.** A*XA preserves order, with A = V K^{1/2} and V the multiplication by the intra-column factor. This gives
  ((N-1)/2 - c_N t) T^2 - P_L <= H_e <= ((N-1)/2) T^2, with T^2 = A*KA, H_e = A*K_eA and P_L = A*(L_r^2 K)A/(2J).
- **Positivity.** L_r^2 K_r = K_r^{1/2} L_r^2 K_r^{1/2} >= 0, tensored with positive factors, so P_L >= 0 although its kernel changes sign.
- **Kernel.** For x = sigma.tau, Delta_sigma e^{J x} = [J^2(1 - x^2) - (N-1) J x] e^{J x}. With xi = J(1 - x), the kernel of L_r^2 K_r/(2J) is p_L(xi) K_r, where p_L(xi) = (N-1)/2 - xi + (xi^2 - (N-1) xi)/(2J). So tr P_L is the twisted trace with the insertion p_L(xi_e) on one inter-column kernel (§6).
- **Use (SH4).** It needs (N-1)/2 - c_e(J) - c_N t >= 0 at every J >= 300, with c_e = E xi_e.
  - Harmonic margins (N-1)/2 - c_e: 0.3327 and 0.4364 (t, h; N = 3); 0.4991 and 0.6547 (N = 4).
  - Against c_N/300 <= 7.92e-3 the margin is at least 42x. A certified upper bound on c_e(J) for J >= 300 is SH4's item, not this note's.

## 5. Interval check C-HB (a control; the proof above does not use it)
- **What it certifies.** For N in {3, 4} and J in {300, 10^3, 10^4, 10^5}: enclosures of r_{l+nu}(J) for 0 <= l <= L0(J), then of g_l and E_l. It reports max_l g_l and max_l J E_l and checks g_l < (N-1)/2 and J E_l < c_N. The C-HB of SH4 reproduces the awk numbers of §3 to 1e-6.
- **Recurrence.**
  - Start at l_top = L0 + ceil(sqrt(45 J)) + 50 with the arb enclosure [max(0, 1 - a/J), psi(J)] from (L) and (U).
  - Go down with r_{mu-1} = 1/(2mu/J + r_mu), a decreasing map on intervals.
  - Errors contract by r_k^2 per step, i.e. by about exp(-(mu_top^2 - mu^2)/J) <= e^{-45} by l <= L0. The start's width then falls below the 128-bit ball radius.
- **Tail.** For l >= L0(J) = ceil(sqrt(8J + 16)), §3 gives E_l < (nu^2 - 1/4)/(2J). That is below the value at l = 0, so the tail cannot hold the maximum. g_l < (N-1)/2 for every l by (L).
- **Controls.**
  - C-LU: every enclosure lies in [max(0, 1 - a/J), psi(J)].
  - C-HB against the awk table.
  - PLANT-HB: the check rerun with c_N replaced by 0.2 must fail (true sup about 0.5). PLANT-UP: g_0 <= (N-1)/2 - 2/J must fail at N = 3.
- **Cost** [E]: at most about 3000 arb steps per (N, J), under 1 s each, under 0.001 core-h in all. Build about 1 h, as one of SH4's certified items.
- **Pieces.** Not needed for H-BESSEL itself. A sharper c_epsilon (0.5, 0.875 instead of 2, 19/8) would need monotonicity of J E_l in J or a piece grid. Nothing downstream needs it (§4, Use).

## 6. TRB_H = tr_H P_L/lambda_h^2: what the S4(a) code needs
### 6.1 The object
- TRB_H(r) = (1/lambda_h^2) tr_H(K^{1/2} V (p_L(xi_e) o K) V K^{1/2}) for a horizontal bond e of row r in {T, M} between the two columns. This is S4(a)'s U, tr_H T^2/lambda_h^2, with the factor p_L(xi_e) on one inter-column kernel.
  - p_L(xi_e) = (N-1)/2 - xi_e + t (xi_e^2 - (N-1) xi_e)/2: one quadratic insertion with an explicit factor t on the quadratic part.
- Compute it directly, as SH4 says. Two shortcuts fail:
  - ((N-1)/2) U - tr H_e cancels about 2/3.
  - Bounding tr P_L above by ((N-1)/2 + delta) U - tr H_e (a reverse Bessel inequality) is false: for large l, g_l exceeds (N-1)/2 - l(l+N-2)/(2J) by about a^4/(8J^3), unboundedly [D].
### 6.2 Changes to the S4(a) chain (s4c_m2ba; px08_m2bb4, px08_m2bc4, px08_px03_v4), per piece
- **Insertion series (new).** xi_e for the chosen bond is one of twlib2's bond terms. It has an exact t-series in the 10 forms, the same root/pair/twisted formulas H_series_exact uses for H.
  - Hence p(t) = p_0 + t p_1 + t^2 p_2 + t^3 p_3 + R_p(t), fmpq exact, with p_0 = (N-1)/2 - xi^(0) of form-degree 1.
  - C-SERIES: against twlib2's float bond energy on sample points, with a plant.
- **U3 part (s4c_m2ba fork).** J_i^(p) = int dmu dq E[(p e^H)_i] for i <= 3, plus the reflection atom.
  - (p e^H)_3 = p_0 E3 + p_1 E2 + p_2 E1 + p_3 has form-degree up to 7, against m2ba's 6. So the 10-form tables rise to degree 7: 19448 monomials, 2.4x m2ba's 8008.
  - Both rows ride on the same tables (one more family each).
  - The c_i may have mixed signs, so the F2 form (P) replaces C-POS where needed (HZ_PLAN_v1 §2 (U)).
- **Remainders.**
  - R_E: the order-4 Taylor remainder of p(t) e^{H(t)}. Leibniz gives cross terms p_bar_j x (hbar-type) with per-bond majorants p_bar_j of |d^j p/dt^j| on Omega (new; the bond term's share of hbar_j bounds xi_e's derivatives).
  - rho4: the tilted piece with |p| <= p_bar(xi) on Omega.
  - m3 tails: the weight |p_L(xi)| by Cauchy-Schwarz (node families E p^2, degree 4) times the existing Chernoff masses. Far and equator take sup |p_L| <= (N-1)/2 + 2J + (4J^2 + 2(N-1)J)/(2J) from xi <= 2J, a polynomial factor on exponentially small terms.
- **Controls.**
  - C-PL0: TRB_H's lead against the Gaussian value of tr P_L.
  - PLANT-PL: row T -> M must move the harmonic (N-1)/2 - c_e from 0.4991 to 0.6547 at N = 4.
  - C-SERIES and C-PORT on the insertion.
  - The U chain's controls, with C-CORE / C-COPY pins on frozen copies (as px08_trbcert_v1_1 does).
### 6.3 Price [E] and the driver
- **Build: 8-12 h.**
  - Insertion series and its majorants: 2-3 h.
  - The U3 fork: 2 h.
  - The remainder cross terms: 3-5 h.
  - Controls and records: 1-2 h.
  - 2 review packets (design, code).
- **Compute: 1.0-2.5 core-h for both N and both rows** (rows share tables).
  - The U3 part: about 0.12 core-h per N (m2ba's 0.05 per N at degree 6, times 2.4).
  - The remainders: 0.4-1.1 per N. The U chain's own remainders cost about 0.86 core-h per N as run, including reruns.
  - SH4's 0.3-0.6 core-h needs the remainders at U's table degrees with relaxed targets.
- **Driver.** U's family hbar3^2 already sits at the 6-form table's degree-12 cap. A cross term (p_bar hbar3)^2 would reach 16.
  - So the TRB_H design must split the insertion off by Hoelder: p_bar in its own L^4, p_bar^4 of degree 8. The partner families then need L^{4/3}-type norms or a higher table degree.
  - That choice (after the Phase 0 checkpoint) sets the price within the range above.
- **Precision needed (for the design).** The block bound lambda_max[[alpha, ||b||], [||b||, tr P_L - alpha]] uses tr P_L - alpha. At the harmonic level alpha is about 0.5 lambda_0^2 (t edge, N = 4), and U's remainder was 5e-5. A remainder for TRB_H at the 1e-4 level is ample. So relaxed targets (0.3 relative on the remainder families) are available.

## 7. Hand computations of this note
- awk (float): the sharpness table of §3 (backward recurrence, l_top as in §5); the maxima of the (U)-based bound J F_J + (nu^2 - 1/4)/2 over l at J = 300 ... 10^6.
- awk (float): 20000 random (a, J) samples of the §3 identity. The worst relative mismatch was 8.4e-6, which is float cancellation in the left side. Its maximum stayed < 2.
- bc (scale 60): the §3 identity at (J, a) = (300, 25), (10^5, 600.5), (500, 1000.5), (300, 1), (1000, 3.5): difference 0 to 28 digits.
- Sources: pk15/HZ_PLAN_v1.md:3d8bab53 ; pk08/S4_U_CERTIFIED_v2.md:b1b6b99b ; pk08/S4_TRB_DESIGN_v2.md:1d083d7f ; pk08/px08_trbcert_v1_1.py:6baa4535 ; pk05/s4c_m2ba.py:5f541718 ; pk08/px08_m2bb4.py:56db85be ; pk08/px08_m2bc4.py:5b72a593 ; pk08/px08_px03_v4.py:a236ed42 ; pk10/scripts/twlib2.py:32a4e216
