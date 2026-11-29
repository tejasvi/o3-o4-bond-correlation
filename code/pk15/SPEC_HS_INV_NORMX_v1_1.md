# SPEC_HS_INV_NORMX_v1_1: a certified ||X|| from the Hilbert-Schmidt norm on the O(N)-invariant subspace (written spec)

pk15, 2026-11-08T07:41:35Z. Revision of SPEC_HS_INV_NORMX_v1 (d73b1f53) after the check (rv01/CHECK_SPEC_HS_INV_NORMX_V1_rv01.md
f912ebb0, VALID with S-1 to S-3), pk08's price (analytic route, 5-7 h, < 0.1 core-h) and the approval for all 13 classes.
Changes from v1: sect. 4 (S-1: the "HS >=" column was not a lower bound), sect. 2 tails variant (S-2), sect. 5 (S-1 sanity line,
S-3 gates C-HS-J, C-HS-OP, C-HS-MIRROR, C-HS-CBOX), new sect. 6 (the producer interface, in the form pk08 proposed).
Context: Lemma S' (kt_p2_assembly_v1_34 72e9abb1, normx_sprime) gives normX 200.8 (N4 D3), 78.6 (N4 D4/D4m), 72.2 (N3 D3) and
28.7 (N3 D4/D4m). The 13 near-end classes of the option-2 plan (NOTE_STB_OPTION2_PLAN_v1_2 0a686ada) need at most 15.5, 9.3, 15.0 and 9.3.

## 1. Operator and subspace (unchanged from v1)
- **Column space.** L^2 of one column's spins (s_T, s_M, s_B) in (S^(N-1))^3 with normalized measures. O(N) acts diagonally,
  U_g f(sigma) = f(g^-1 sigma).
- **H** is the O(N)-invariant subspace (R6a sect. 1's H). Its projector is P_H = int_O(N) U_g dg (Haar).
- **T** = K^(1/2) V K^(1/2) commutes with U_g. Its top eigenvalue lambda_0 has an invariant eigenvector Omega_0.
- **The class operators,** centred at c = (c_e, c_f), the consumer's certified mean balls (sect. 6 gives the exact strings):
  - D3 (w = 3): X_c = K^(1/2) V (K_t - c_t K) V (K_bb - c_bb K) V K^(1/2) / lambda_0^3, with K_t = xi_t K on the gap-0 top
    horizontal and K_bb = xi_bb K on the gap-1 bottom horizontal.
  - D4 (w = 2): X_c = K^(1/2) V (xi_b - c_b) (K_t - c_t K) V K^(1/2) / lambda_0^2, xi_b the column-0 MB vertical.
  - D4m: as D4 with (xi_b - c_b) on column 1. With equal column potentials and symmetric kernels, X_c(D4m) = X_c(D4)*.
  - Every kernel is nonnegative (Kent), and X_c commutes with U_g.
- **What the consumers need** is ||X_c|| on H. rv01 (f912ebb0) confirms that every vector the consumers use is in H: Omega_0, every
  l(d), eps_W and r.

## 2. Why the HS norm on H suffices, and what it replaces
- ||X restricted to H|| <= ||X restricted to H||_HS = (tr_H X* X)^(1/2), with tr_H(M) = tr(M P_H) = int dg int dsigma M(sigma, g sigma).
- **Primary form: the whole X, no box/tail split.** normX_HS := (tr_H X_c* X_c)^(1/2). It replaces Lemma S' as a whole (the box
  Lbar_e Lbar_f and the Schur tails T_e + T_f). The consumer takes normX_hi = min(Lemma S', normX_HS) per piece; both are valid
  upper bounds (rv01: min valid).
- **Variant: tails only** (S-2). Keep Lemma S''s box and replace only its tail line by the HS norm on H of the tail operator.
  - The majorant of the tail insertion must be >= |insertion| everywhere, not only on the tail: (xi - c)^m/(L - c)^(m-1) needs m
    EVEN. In |y| <= y^2/(2a) + a/2 the constant a must be > 0.
  - The box/tail split must be Lemma S''s exact one: the same levels L per bond (the joint export's NORMX_LEVELS per class and N)
    and the same box/tail indicator.
  - For positive kernels tr_H(A*A) is monotone under pointwise majorants of the insertion (rv01: holds, the twisted-trace
    integrand is a product of two kernel values).
- **Why the invariant subspace and not the full space** (unchanged): the angular-momentum sectors make the untwisted trace about
  (3J/(2w))^((N-1)/2) times larger (about 1840 at N4 D3, 3400 at N4 D4, J = 300); an untwisted record is valid but too loose at N4.

## 3. The twisted traces (unchanged from v1)
- tr_H(X*X) = int dg int dsigma int dtau X(tau, sigma) X(tau, g sigma): a ring of 2w columns, the tau closure an untwisted K, the
  sigma closure K twisted by g, averaged over Haar g. D3: 6 columns, 18 spins; D4 and D4m: 4 columns, 12 spins.
- Normalization by lambda_0^(2w), lambda_0 the top eigenvalue (any lambda_0 bound used inside is its certified lower end).
- J: a J-uniform bound over J >= 300 is preferred; per-J-range rows are allowed (sect. 6). Never a point value at J_lo alone (S-3).

## 4. Expected sizes (S-1 correction)
- HS^2 >= ||X Omega_0||^2 + ||X* Omega_0||^2 - Cov^2 = 2 pX^2 + Cov^2 holds with the TRUE norms. v1's column "whole-X HS (>=)"
  (0.96, 0.79, 0.64, 0.53) used the export's pX_hi, which is the pointwise Cauchy-Schwarz upper bound, 6 to 110 times the true
  |Q0 X Omega_0| at t = 0 (rv01 DELTA 1472fcf6). Those numbers are therefore not lower bounds. rv01 expects the true HS of order
  0.01 (D3) to 0.1 (D4).
- pk08's analytic route (no run, 07:22Z): N4 D3 about 5 (HS^2 units), N4 D4/D4m the same order times a one-column xi^2 factor of
  about 2-4.
- Needs, as HS^2 = normX^2: N4 D3 240 (15.5), N4 D4/D4m 86 (9.3), N3 D3 225 (15.0), N3 D4/D4m 86 (9.3). All 13 theta-cut classes
  close with room at pk08's sizes. N4 D4 (1,2) needs 11.2 (3.35) and is marginal.
- The tails-only variant's kappa_eff = 1 estimates (normX 5.0, 2.1, 2.3, 1.6) are unchanged; it stays a variant.
- D3 (0,1) stays out: normX binds there even at ratio 0.

## 5. Consumer gates and plants (kt_p2_assembly v1_35's normX_HS reader; each plant counts only its own refusal)
- **C-HS-SRC.** Rule V2: the record's sha256 is pinned; its run output has VERDICT lines exactly ['VERDICT VALID'] and exactly one
  'RECORD <file> <sha256>' line naming it; EXPORT_STATUS CERTIFIED; FORMAT S4U_KV_v1 with no MOCK token.
  Plants: a MOCK record; a run output with VERDICT VALID-PRECERT; a record sha that differs from its RECORD line.
- **C-HS-INV.** TRACE = HAAR_TWISTED_ON_H and RING_<class> = 2w. An untwisted full-space record is valid but loose: accepted only
  with a flag. Plant: RING_D3 = 5 is refused.
- **C-HS-OP** (S-3). OPERATOR_<class> equals sect. 6's exact string (K^(1/2) ends, w, insertion bonds and columns, lambda_0^w), and
  NORMALIZATION = LAMBDA0_TOP. Each class and N carries a float t = 0 twisted-ring control of the same operator at a stated centre
  inside the box; the consumer requires HS2_hi >= CONTROL on every row whose range includes t = 0.
  Plants: OPERATOR_D3 with w = 2 (string mismatch); a row whose HS2_hi is below its control.
- **C-HS-J** (S-3). Every consumer piece [jlo, jhi] lies inside the J range of the row it uses, and the row's METHOD is one of
  T_SERIES_REMAINDER, J_BALL, MONOTONE_IN_J. J_CLAIM is sect. 6's exact string.
  Plants: a row with jlo = jhi (a point value); METHOD = POINT.
- **C-HS-CBOX.** Every consumer piece's certified balls [ce_lo, ce_hi] and [cf_lo, cf_hi] lie inside the row's c box (the sup over
  the box covers the exact means). Plant: a box that misses the ball by one ball width.
- **C-HS-MIRROR** (S-3). MIRROR_D4M = ADJOINT_OF_D4 and the D4M rows equal the D4 rows token for token; the consumer's D4M balls
  pass C-HS-CBOX against them. Plant: one D4M row changed.
- **C-HS-NORM.** NORMALIZATION is exactly LAMBDA0_TOP (the producer divides by lambda_0^(2w) with its certified lower end).
  Plant: LAMBDA0_UPPER is refused.
- **C-HS-COV** (S-1, sanity replacing v1's 2 pX_lo^2 line). sqrt(HS2_hi) >= max(Cov_inf_lo, 0) on every piece the slot serves
  (||X|| >= |<Omega_0, X Omega_0>|). A failure is a gate failure. Plant: an HS2_hi below Cov_inf_lo^2.
- **C-HS-MIN (INFO).** normX_hi = min(Lemma S', sqrt(HS2_hi)) per piece; the export header counts the pieces per class where HS is
  the smaller (NORMX_HS_USED) and names the record (NORMX_HS_RECORD = <file>:<sha256>, or NONE). normX_HS <= Lemma S' is not a gate.
- **Only for interface (II):** C-HS-GRAM (the 10 t_ij PSD, t_00 >= 1 - tiny) and C-HS-CENTRE (HS^2(c) as a sup over the c balls),
  as in v1, with two-sided bounds on every off-diagonal t_ij.

## 6. Producer interface (agreed form: (I), as pk08 proposed on 07:22Z)
- **(I) Per class and N, the centred HS^2 directly.** Rows of (J range, c box, HS2_hi): HS2_hi >= tr_H(X_c* X_c)/lambda_0^(2w) for
  every J in [jlo, jhi] and every c in the box. One row per class and N (J >= 300, one box) is enough.
- **(II), fallback only:** the 10 t_ij per class and N with two-sided bounds on the off-diagonals (an upper bound alone loses the
  centring's cancellation).
- **c boxes the consumer needs (at least).** From v1_34's mean balls over all 904 pieces (MOCK inputs; the double-trick means of v1_35
  are tighter): N4 c_t [0.9799, 1.0221], c_b [0.8225, 0.8307]; N3 c_t [0.6542, 0.6805], c_b [0.5497, 0.5525]. Requested boxes with
  margin: N4 c_t and c_bb [0.94, 1.06], c_b [0.77, 0.89]; N3 c_t and c_bb [0.62, 0.72], c_b [0.50, 0.60]. Columns: ce = c_t; cf = c_bb
  (D3) or c_b (D4, D4m), as in the means export.
- **Record** (KV, S4U_KV_v1, one file; bound by a run output as in C-HS-SRC):
```
RECORD = HS_INV_NORMX_v1
FORMAT = S4U_KV_v1
EXPORT_STATUS = CERTIFIED
PRODUCER = pk08
CODE = pk08/<file>:<sha8>
INTERFACE = CENTRED_HS2_BOX
TRACE = HAAR_TWISTED_ON_H
NORMALIZATION = LAMBDA0_TOP
OPERATOR_D3 = K^(1/2) V (K_t - c_t K) V (K_bb - c_bb K) V K^(1/2) / lambda_0^3
OPERATOR_D4 = K^(1/2) V (xi_b - c_b) (K_t - c_t K) V K^(1/2) / lambda_0^2
OPERATOR_D4M = K^(1/2) V (K_t - c_t K) V (xi_b - c_b) K^(1/2) / lambda_0^2
RING_D3 = 6
RING_D4 = 4
RING_D4M = 4
MIRROR_D4M = ADJOINT_OF_D4
J_CLAIM = UNIFORM-J PER-ROW: every row holds for every J in [jlo, jhi]; jhi = inf includes t = 0
FIELDS = jlo jhi ce_lo ce_hi cf_lo cf_hi HS2_hi
N4_D3_ROWS = 1
N4_D3_R000 = 300 inf 0.94 1.06 0.94 1.06 <HS2_hi>
N4_D3_METHOD = T_SERIES_REMAINDER | J_BALL | MONOTONE_IN_J
N4_D3_CONTROL = <float t = 0 value> <ce> <cf>
(the same keys for N4_D4, N4_D4M, N3_D3, N3_D4, N3_D4M)
END = HS_INV_NORMX_v1
```
- Decimals are exact (the consumer reads every number as an exact decimal); HS2_hi rounded up, box ends as stated.
- The run output: VERDICT lines exactly ['VERDICT VALID'], one 'RECORD HS_INV_NORMX_v1.kv <sha256>' line.

## 7. Not in this spec
- the A_0 answer (||A_0|| attained on H by Perron-Frobenius, one more twisted ring per class with the bond deleted) bears on R10's
  R_theta, which was set off as scoped. Listed for the record only.
