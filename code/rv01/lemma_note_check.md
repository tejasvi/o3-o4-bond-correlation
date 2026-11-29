# REVIEW_HS_NORMX_LEMMA_NOTE_V1 (rv01)
Review of pk08/HS_NORMX_LEMMA_NOTE_v1.md (1340a52c; manifest 3ea875eb passes --strict), all 165 lines, route A stage (a). Stamp 2026-11-08T08:08:33Z.
Against: pk15/SPEC_HS_INV_NORMX_v1_1 (8043f94a) and my RULING_C_HS_OP_LEMMA_FORM (d0cc9120).

## Verdict
- **SOUND.** Lemma D3 and Lemma D4/D4m follow from F1-F6, and I checked each step (sect. 1 below).
- Four notes for the record and the consumer (sect. 2). None changes a bound.

## 1. The seven points
- **1. The operator identities.**
  - D3: Z G_T(c_t) G_B(c_bb) Z* = K^1/2 V (K_t - c_t K) V (K_bb - c_bb K) V K^1/2.
  - D4: Z M G_T(c_t) Z* puts V (xi_b - c_b) on column 0, since M commutes with V^1/2.
  - D4m = D4*, from symmetric K and K_t and self-adjoint M and V.
  - All three equal v1_1's OPERATOR strings with equal column potentials.
  - **The HS2 reading is right: normalized once by lambda_0^w.** v1_1 sect. 6 l.84's "tr_H(X_c* X_c)/lambda_0^(2w)" double-normalizes an X_c that already carries 1/lambda_0^w. pk15 should fix it in v1_2 (N-1).
- **2. F3, F4.**
  - V^1/2 K_r^xi V^1/2 has the kernel V(sigma)^1/2 xi_r(sigma, tau) K(sigma, tau) V(tau)^1/2: symmetric (xi_r and K are symmetric), nonnegative, and bounded (xi_r <= 2J).
  - So F3 gives norm = max spec. F2 gives max spec <= a max spec(Th) = a lambda_0. With norm(c Th) = |c| lambda_0, F4 holds on L, and so on H.
  - The negative high harmonics are bounded by the top eigenvalue through F3, with no inverse of K and no cutoff. Right.
- **3. F5.**
  - Z is HS: tr Th = tr T = int V(sigma) K(sigma, sigma) = int V <= 1, with K = 1 on the diagonal.
  - tr(Z B Z*) = tr(B Z* Z) for bounded B gives tr(A* Th A Th) = <Th A, A Th>_HS <= norm(A)^2 norm(Th)_HS^2.
  - tr_H(Th^2) = tr(P_H Z* T Z) = tr(Z P_H Z* T) = tr_H(T^2), because Z commutes with P_H.
  - Everything commutes with U_g, so the argument runs on H. Right.
- **4. F1.**
  - w_l = -J dv_l/dJ, because xi o K_r = -J d/dJ K_r. With v_l proportional to e^-J J^-nu I_(l+nu), nu = (N-2)/2, this gives w_l/v_l = J(1 - r_mu) - l.
  - r_mu = I_(mu+1)/I_mu solves r' = 1 - 2 alpha r/x - r^2, alpha = mu + 1/2 >= 1. phi = 1 - alpha/x has phi' - F(phi) = alpha(1 - alpha)/x^2 <= 0, and phi < r near 0, so r > phi on (0, inf).
  - At alpha = 1 (N = 3, l = 0), phi is itself a solution, and uniqueness keeps the two apart. So w_l < a v_l holds strictly for all l. Only this half is used. Right.
- **5. lambda_0.** Th has a continuous, strictly positive kernel. By Jentzsch, lambda_0 is simple with a positive eigenfunction, which U_g fixes, so lambda_0 = max spec(T on H): the spec's normalization. Right.
- **6. Lemma D4.**
  - norm(X)_HS(H) <= norm(Z M)_HS(H) norm(G_T) norm(Z*)/lambda_0^2, with norm(Z*)^2 = norm(Z Z*) = lambda_0.
  - norm(Z M)_HS(H)^2 = tr_H(Z M^2 Z*) = tr_H(K^1/2 V (xi_b - c_b)^2 K^1/2) by F6.
  - (xi_b - c_b)^2 <= xi_b^2 + c_b^2 needs c_b >= 0, and F6's monotonicity then gives (A2 + c_b^2 A0) lambda_h.
  - The T <-> B mirror preserves V, K and P_H, so A2 for xi_MB equals A2 for xi_TM. Right.
  - Dropping -2 c_b A1 is conservative.
- **7. A0 from Rtr:** tr_H(T)/lambda_h <= N*_RTR mhat(t) <= N*_RTR mhat(1/300), with mhat increasing (m1..m3 > 0). Right, provided Rtr's tr_H and T are this note's (N-4).
- **Also:**
  - sect. 5's ||S|| = infinity is right: g_l = J(1 - r_mu) - l, about J - l as l -> infinity.
  - The sizes check: (1.5 + 1.06)^4 x 1.0332 = 44.38; (1 + 0.72)^4 x 1.0328 = 9.04. 1.0332 is S4-U's F2 form at t = 1/300, its maximum over J >= 300 since every coefficient is positive.

## 2. Notes
- **N-1.** v1_1 l.84 should read "HS2_hi >= tr_H(X_c* X_c), X_c normalized once by lambda_0^w". As written it would let a producer under-state by lambda_0^(2w) (about 0.6% at w = 3).
- **N-2. Interface.** A lemma row gives COEF, and the consumer forms COEF (lambda_h/lambda_0,lo)^p. So the record must carry:
  - p (LAMBDA_POWER: 2 for D3, 1 for D4/D4m);
  - lambda_h's definition and source, the same lambda_h as in U_N's and Rtr's claims;
  - or else a J-uniform bound of that factor, from certified sources.
  The METHOD string must be one agreed string, LEMMA or UNIFORM_LEMMA, in C-HS-J's allowed list (my ruling used LEMMA).
- **N-3.** D4's step needs c_b >= 0 over the whole box. C-HS-CBOX should check c_b,lo >= 0 as well as containment.
- **N-4.** Confirm in the note that U_N's tr_H(T^2) and Rtr's tr_H(T) use this note's T (the int column's V, the three-row K) and H (the O(N)-invariant subspace, Haar P_H). The identities above assume it.

## Status
- Stage (a) is accepted. Stage (b), A2, comes to me with its chain.
- With N-1 to N-4 in the spec/record, lemma rows satisfy my ruling's L-1 (this note), L-2 (sect. 1's identities) and L-3 (U_N, Rtr, A2 and lambda_0's lower end).
