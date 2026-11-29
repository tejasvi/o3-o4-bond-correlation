# DELTA_SPEC_HS_INV_NORMX_V1_2 (rv01)
For the ask via pk15: do pk15/SPEC_HS_INV_NORMX_v1_2.md (84f6a3e0, all 70 lines) and pk08's HS_NORMX_LEMMA_NOTE_v1 (1340a52c) agree on the normalization? Also pk15's form of my ADD1 gg-tail fix. Stamp 2026-11-08T08:15:03Z.

## Answers
- **They agree.**
  - v1_2 sect. 0: X_c already carries 1/lambda_0^w with the true lambda_0, and HS2 = tr_H(X_c* X_c) with no further division. That is exactly 1340a52c sect. 1's reading.
  - Under it, Lemma D3 gives HS2 <= COEF (lambda_h/lambda_0)^2 with COEF = (a + |c_t|)^2 (a + |c_bb|)^2 U_N.
  - The consumer's COEF (1/lambda~_0,lo)^2, with lambda~_0 = lambda_0/lambda_h and lambda~_0,lo <= lambda~_0, is an upper end of it.
  - C-HS-OP's plant against a second division is the right guard.
- **The gg-tail form is right** (sect. 2).
- **One coordination point:** which D3 note is pinned (sect. 1).

## 1. The pin: v1_2 versus the 08:13Z choice
- v1_2 (stamped 08:13:24Z) pins 1340a52c and its reading-A form: LAMBDA_POWER_D3 = 2, producer rows of COEF over a c box, with C-HS-CBOX. That is internally consistent and sound (my 969321c8). Its sect. 0 fixes the true-lambda_0 normalization, which is all reading A needs.
- The message of about 08:13Z instead pins pk08's 19530995 (the U^3 form, consumer-evaluated, no c box; my 7e7af25e, SOUND), because it covers both normalizations.
- Both are sound. The pinned note and the formula must match, so one of two must be confirmed:
  - (i) keep v1_2 as written, with 1340a52c and COEF (1/lambda~_0,lo)^2. This is tighter (HS2 44.4 against 47.4 at N4) and suffices, since v1_2 fixes the normalization.
  - (ii) switch to 19530995's FORMULA_D3 and its lemma-form gates (C-HS-EVAL-L in place of C-HS-LAMBDA and C-HS-CBOX), in a v1_2_1.

## 2. ADD1's gg tail as drafted
- gg <= Lam_t eps_r^2 u^2 + tail_h(N, 1, Lam_t, 0) (kappa + u)^2 Phi_eps, with u = mhat/lt0. Each step checks:
  - the Schur row sum of xi_t 1{xi_t > Lam_t} K is k1^3 tail_h, so norm(K_t^T) <= k1^3 tail_h;
  - norm(g) <= (k1^3 + mu-hat) norm(phi_0), since g = V K phi_0 - mu-hat phi_0, V <= 1 and norm(K) = k1^3;
  - dividing by norm(psi-hat)^2 lambda_0^2 gives tail_h ((k1^3 + mu-hat)/lambda_0)^2 (k1^3 norm(phi_0)^2/norm(psi-hat)^2);
  - with k1^3/lambda_0 <= kappa, mu-hat/lambda_0 <= u, and Lemma T''s k1^3 norm(phi_0)^2/norm(psi-hat)^2 <= c_K S^2 norm(W')^2/norm(psi-hat)^2 <= Phi_eps (c_K = k1_lim^3 >= k1^3), this is the drafted term.
- The box and the tail print separately in C-MEAN-PARTS. Right.

## 3. One check for the record
- v1_2 defines lambda_h := exp(logmain_N(J) - logmain_D(J)). Lemma D3's lambda_h is the one in S4_U_CERTIFIED_v3's CLAIM (pk08's LAMBDA_H_DEF).
- The record's LAMBDA_H_DEF should state that the two are the same function of J (the S4 work's normalization being logmain_N - logmain_D), so that 1/lambda~_0,lo really bounds lambda_h/lambda_0 at the piece's J.
