# RULING_C_HS_OP_LEMMA_FORM (rv01)
For the ask: does a lemma-form HS row (pk08's analytic D3 route, no trace entries) need S-3's float t = 0 twisted-ring control? No run. Stamp 2026-11-08T07:59:27Z.
Base: my CHECK f912ebb0 (S-3, C-HS-OP) and DELTA 13534ede on SPEC_HS_INV_NORMX_v1_1 (8043f94a).

## Rule
- **For lemma-form rows the t = 0 ring control is NOT needed for soundness. A cheaper operator check is enough.**
- The ring control stays required for any trace-form row, whose HS2 comes from entries.

## Why the ring control was asked for
- It guards a numerically computed trace against a definition mismatch: a wrong window length, insertion placement or end split hidden inside entries. Those would give a certified number for the wrong operator.
- A closed-form bound has no entries in which such a mismatch can hide. Its risks are the proof and the operator identity, and both are checked directly.

## What soundness needs for a lemma-form row (gates)
- **L-1. The lemma's proof, reviewed.** That is pk08's derivation note, the operator steps of which come to me.
  - The record names the note by file and sha256.
  - Its row carries METHOD = LEMMA, so that C-HS-OP takes this path, and C-HS-J's allowed list gains LEMMA, which is J-uniform by its claim.
- **L-2. The operator identity, symbol by symbol.** The record's OPERATOR string and the lemma's factorization must equal the consumer's X:
  - for D3: Z = K^1/2 V^1/2, G_t = V^1/2 (K_t - c_t K) V^1/2 and G_bb likewise, with lambda_0^3 X_c = Z G_t G_bb Z*. This reproduces K^1/2 V (K_t - c_t K) V (K_bb - c_bb K) V K^1/2;
  - the same for w, the insertion bonds and columns, and D4's (xi_b - c_b) placement if a D4 lemma row comes;
  - lambda_0 at its certified lower end.
  The consumer checks it as C-HS-OP's string check, with the plant OPERATOR_D3 with w = 2.
- **L-3. The certified scalars bound by their records:**
  - U from S4_U_CERTIFIED (claim text, pins, at the row's J range);
  - lambda_h and lambda_0's lower end from their certified sources;
  - the consumer's c balls inside the row's c box (C-HS-CBOX), the lemma being evaluated as a sup over the box (|c| at its largest).
  Plants: lambda_0's upper end used; a c ball outside the box.

## Controls (not soundness; cheap)
- **C-HS-COV** on every piece, as in v1_1.
- **One float spot value per class and N.** The lemma's value at the harmonic inputs must be at least 2 Cov(X_c, theta X_c) + Cov^2, taken at the half-step plane from the existing harmonic values (kt_s8rf_v1, 0912675c, C-JOINT-H's LH numbers). That is the true-norm first-row-and-column lower bound of HS^2, so it is a valid necessary condition. No new ring code is needed.
- **Both controls are weak here.** The lemma carries about 10^4 slack at D3, so they catch only gross errors. L-1 and L-2 carry the weight. That is the reason they are gates and the controls are INFO-level.

## Answer, short
- Soundness: L-1, L-2, L-3.
- Control: C-HS-COV and one spot value per class from existing harmonic entries.
- The new 4- and 6-column ring code is not needed for lemma-form rows.
