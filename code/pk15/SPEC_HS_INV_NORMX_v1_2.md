# SPEC_HS_INV_NORMX_v1_2: the normX_HS interface for lemma-form rows (revision of v1_1)

pk15, 2026-11-08T08:13:24Z. Revision of SPEC_HS_INV_NORMX_v1_1 (8043f94a) on pk08's four interface points (07:55Z, 08:00Z)'s ruling
RULING_C_HS_OP_LEMMA_FORM_rv01.md (d0cc9120) and delta DELTA_SPEC_HS_INV_NORMX_V1_1_rv01.md (13534ede), and the L-1 to L-3
(08:00Z). Sects. 1-4 and 7 of v1_1 stand unchanged. Sects. 5 and 6 are replaced below.
Scope now: the approval was given for D3 (pk08's analytic lemma, HS_NORMX_LEMMA_NOTE_v1.md 1340a52c, under the review); D4 and D4m are
held, so only D3 rows are expected. The D4/D4m keys below are reserved for the case that they are funded.

## 0. The normalization, stated once (pk08's point; v1_1 sect. 6 l.84 was a slip)
- X_c is the operator of v1_1 sect. 1, which already carries 1/lambda_0^w. HS2 is defined as HS2 = tr_H(X_c* X_c), with no further division.
  v1_1 sect. 6's "tr_H(X_c* X_c)/lambda_0^(2w)" divided twice and is withdrawn.
- normX_HS = sqrt(HS2_hi) bounds ||X_c restricted to H||, and that is the quantity the consumer compares with Lemma S'.
- lambda_h := exp(logmain_N(J) - logmain_D(J)) (riglap2's logmain; the matrix-tree theorem), the unit in which the consumer's S9 Ritz values
  are expressed. lambda~_0 = lambda_0/lambda_h, and its certified lower end per piece is lambda~_0,lo = max(mu_0, (1 - eps_r) mhat).

## 5. Consumer gates and plants (kt_p2_assembly v1_35's normX_HS reader; each plant counts only its own refusal)
- **C-HS-SRC.** As in v1_1: rule V2 (the record's sha256 pinned; its run output with VERDICT lines exactly ['VERDICT VALID'] and one
  'RECORD <file> <sha256>' line naming it; EXPORT_STATUS CERTIFIED; FORMAT S4U_KV_v1 with no MOCK token).
  Plants: a MOCK record; a run output whose VERDICT line reads VALID-PRECERT; a record sha that differs from its RECORD line.
- **L-1, C-HS-NOTE** (lemma rows). LEMMA_NOTE = pk08/HS_NORMX_LEMMA_NOTE_v1.md:<sha256>, and the file matches that sha256 and the
  consumer's pin (1340a52c...-reviewed). Plant: another sha.
- **L-2, C-HS-OP.** OPERATOR_<class> equals the exact string of sect. 6, symbol by symbol (the factorization, w, the bonds, the
  normalization HS2 = tr_H(X_c* X_c), lambda_0's certified lower end). NORMALIZATION = HS2_TR_XC_STAR_XC.
  Plants: OPERATOR_D3 with w = 2; NORMALIZATION reading a second lambda_0^(2w) division.
- **C-HS-J.** METHOD is one of LEMMA (J-uniform by its claim, rv01 d0cc9120), T_SERIES_REMAINDER, J_BALL, MONOTONE_IN_J, and every
  consumer piece [jlo, jhi] lies in the row's J range. Plants: METHOD = POINT; a row with jlo = jhi.
- **L-3, C-HS-LAMBDA.** LAMBDA_POWER_<class> = p is 2 for D3 (1 for D4 and D4m if funded). Per piece the consumer forms
  HS2_hi = COEF (1/lambda~_0,lo)^p from its own certified lambda~_0 ball (the S9 Ritz pieces and M2B). Plant: p = 1 on a D3 row.
- **L-3, C-HS-CBOX.** Every consumer piece's certified balls [ce_lo, ce_hi] and [cf_lo, cf_hi] lie inside the row's c box, and COEF is
  the sup over that box (the producer's statement, checked by the note's form). Plant: a box that misses the ball by one ball width.
- **C-HS-MIRROR** (only if D4/D4m rows exist). MIRROR_D4M = ADJOINT_OF_D4 and the D4M rows equal the D4 rows token for token (rv01
  13534ede: the identity holds). Plant: one D4M row changed.
- **C-HS-COV** (sanity). sqrt(HS2_hi) >= max(Cov_inf_lo, 0) on every piece served. A failure is a gate failure. Plant: an HS2_hi below
  Cov_inf_lo^2.
- **C-HS-SPOT** (control, not soundness). Per class and N, HS2_hi on the first piece is at least the float spot value
  2 Cov(X_c, theta X_c) + Cov^2 at the half-step plane from pk11's kt_s8rf_v1 (its output pinned when it exists; until then the line
  reads SKIPPED, not PASS).
- **Ring control** (trace-form rows only; none planned): HS2_hi >= CONTROL (1 - 1e-9) (rv01 13534ede's slack). LEMMA rows carry no
  CONTROL (rv01 d0cc9120).
- **C-HS-MIN (INFO).** normX_hi = min(Lemma S', sqrt(HS2_hi)) per piece; NORMX_HS_USED counts per class; NORMX_HS_RECORD names the record
  (or NONE). Not a gate.

## 6. Producer interface (agreed with pk08: option (i), lemma rows)
- One row per class and N: J >= 300 to inf, the c boxes of v1_1 (N4 c_t and c_bb [0.94, 1.06], c_b [0.77, 0.89]; N3 c_t and c_bb
  [0.62, 0.72], c_b [0.50, 0.60]); ce = c_t, cf = c_bb (D3) or c_b (D4, D4m).
- The row's last field is COEF, a J-free lemma constant times constants certified for every J >= 300 (U_N for D3), the sup over the box:
  HS2 = tr_H(X_c* X_c) <= COEF (lambda_h/lambda_0)^p for every J in the row's range and every c in the box.
- Record (KV, S4U_KV_v1, one file, bound by its run output as in C-HS-SRC):
```
RECORD = HS_INV_NORMX_v1
FORMAT = S4U_KV_v1
EXPORT_STATUS = CERTIFIED
PRODUCER = pk08
CODE = pk08/<file>:<sha8>
INTERFACE = CENTRED_HS2_BOX
TRACE = HAAR_TWISTED_ON_H
NORMALIZATION = HS2_TR_XC_STAR_XC
LEMMA_NOTE = pk08/HS_NORMX_LEMMA_NOTE_v1.md:<sha256>
OPERATOR_D3 = Z = K^(1/2) V^(1/2); G_t = V^(1/2) (K_t - c_t K) V^(1/2); G_bb = V^(1/2) (K_bb - c_bb K) V^(1/2); lambda_0^3 X_c = Z G_t G_bb Z*; w = 3; t = gap-0 top horizontal, bb = gap-1 bottom horizontal; HS2 = tr_H(X_c* X_c) <= COEF (lambda_h/lambda_0)^2, lambda_0 by its certified lower end
LAMBDA_POWER_D3 = 2
J_CLAIM = UNIFORM-J PER-ROW: every row holds for every J in [jlo, jhi]; jhi = inf includes t = 0
FIELDS = jlo jhi ce_lo ce_hi cf_lo cf_hi COEF
N4_D3_ROWS = 1
N4_D3_R000 = 300 inf 0.94 1.06 0.94 1.06 <COEF>
N4_D3_METHOD = LEMMA
(the same keys for N3_D3; N4_D4, N4_D4M, N3_D4, N3_D4M with OPERATOR_D4, OPERATOR_D4M, LAMBDA_POWER_D4 = 1, MIRROR_D4M only if funded)
END = HS_INV_NORMX_v1
```
- Decimals are exact; COEF is rounded up.
- pk08's hand sizes (COEF): N4 D3 44.4, N3 D3 9.0, times (1/lambda~_0)^2 (about 1). Needs as HS2: 240 (N4 D3), 225 (N3 D3).
