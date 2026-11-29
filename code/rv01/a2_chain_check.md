# REVIEW_S4_A2_CHAIN_V1_rv01: the A2 chain (S4_A2_DESIGN_v1) and its code diff (pk08)

rv01, 2026-11-08T10:48:31Z. Requested by pk08 under the approval for (b). Object: A2 = tr_H(K^(1/2) V xi_b^2 K^(1/2))/lambda_h, which Lemma D4/D4m of 1340a52c uses.

**Read (sha256, first 8 hex):**
- pk08/S4_A2_DESIGN_v1.md 0eca31ca, on S4_TRB_DESIGN_v2.md 1d083d7f.
- px08_a2cert_v1.py 98ea9523 against px08_trbcert_v1_1.py 6baa4535.
- diff_px08_trbcert_v1_1_px08_a2cert_v1.txt db6a6001. My own diff -u gives the same body (cmp 0). Every hunk lies inside a region of parts_a2cert/PLAN_splice_v1.txt 11daac6e.
- MANIFEST_px08_a2cert_v1.sha256 361ec514: 24 of 24 OK (--strict).
- HS_NORMX_LEMMA_NOTE_v1.md 1340a52c, sects. 1 and 4.

## Verdict
- SOUND, and the code is ready to run. Points 1 to 6 hold, and the code implements the design as written.
- Nothing blocks. The notes in sect. 4 are INFO.

## 1. The object and the mirror
- 1340a52c sect. 4 defines A2 exactly as the design does.
- The mirror holds because each object is symmetric under (s_T, s_M, s_B) -> (s_B, s_M, s_T):
  - V = e^(J(s_T.s_M - 1)) e^(J(s_M.s_B - 1)) is symmetric (1340a52c sect. 1);
  - K = K_T (x) K_M (x) K_B uses one kernel on each factor;
  - P_H commutes with the swap.
  Since xi_MB o swap = xi_TM, the two traces are equal.
- Every bond variable lies in [0, 2J], so sup G <= (2J)^2.

## 2. The design, point by point
- **Point 1 (series and remainder).**
  - phi(u) = 1/(1 + sqrt(1 - u)) = (1 - sqrt(1 - u))/u has positive coefficients. phi^2 = (C(u/4))^2/4 with C the Catalan series, so d_k = C_(k+1)/4^(k+1) > 0, giving d_0..d_3 = 1/4, 1/8, 5/64, 7/128.
  - Then G0, G1, G2 = X_T^2/4, X_T^3/8, 5 X_T^4/64. These equal F0^2, 2 F0 F1 and F1^2 + 2 F0 F2 for F0, F1, F2 = X_T/2, X_T^2/8, X_T^3/16.
  - Take 0 <= u = t X_T <= a (X_T >= 0, t > 0). Then u^k <= u^3 a^(k-3) for k >= 3, so 0 <= G - G<=2 <= K_G t^3 X_T^5, with K_G the exact tail (phi(a)^2 - d_0 - d_1 a - d_2 a^2)/a^3.
  - At a = 1/4, phi(a) = 4 - 2 sqrt 3 and K_G = 0.06747. The partial sums 7/128 + 42/4096 + 132/65536 + ... agree.
  - Positive coefficients also give G<=2 <= G <= c_a^2 X_T^2 on Omega, with c_a = phi(a).
- **Point 2 (R3).**
  - Line 1 is TRB's set of cross terms with F replaced by G.
  - Line 2 multiplies the e^H remainder majorant (which is >= 0) by the truncation G<=2. That needs 0 <= G<=2 <= c_a^2 X_T^2, which the design states; TRB's R_F places F - F<=2 against e^H, so line 2 carries the truncation.
  - The middle term is Cauchy-Schwarz over nu x gamma: I[X_T^2 |H1| hbar2] <= (I[X_T^4 H1^2] I[hbar2^2])^(1/2), with X_T^4 H1^2 = 16 G0^2 H1^2. The degrees are 8 (7-form table) and 6 (5-form table). TRB's pairing would need X_T^4 hbar2^2, which has degree 10.
- **Point 3 (tail).**
  - L2 is Minkowski over the six terms of the second-order integrand.
  - For ||G1 H1||, G1 has Gaussian degree 6 and H1 degree 4. Per Gaussian, E G1^4 <= 3^12 (E G1^2)^2 and E H1^4 <= 3^8 (E H1^2)^2. So E_g[G1^2 H1^2] <= 3^10 E G1^2 E H1^2, and integrating over nu gives 3^5 I[E G1^2 E H1^2]^(1/2).
  - Hypercontractivity is applied per Gaussian only, as FIX F1 requires. A non-centred Gaussian keeps the degree.
  - ||G0 P2|| <= 3^4 I[G0^4]^(1/4) I[(E P2^2)^2]^(1/4) is FIX F1's step with F0 replaced by G0 (P2 has degree 8).
- **Point 4 (ruling).**
  - For 0 <= t' <= t, t' I[GE1] <= t max(I[GE1], 0), and likewise for t'^2. So the entry function bounds every J >= 300 with no sign condition.
- **Point 5 (far).**
  - TRB's far = PR 2J (...) goes as J^p e^(-cJ). With sup G <= (2J)^2 the power becomes J^(p+1): 5/2 at N = 4 and 2 at N = 3.
  - J^q e^(-cJ) decreases for J > q/c. So C-FAR at p + 1 is the right test: (p+1)/c(1/4) = 18.7 at N = 4, far below 300.
- **Point 6 (C-SCAN).**
  - G0 = F0^2, so I[GE0] is the dry run's I[F0^2].
  - The other five shared integrals (P2^2, H1^2, (E P2^2)^2, I_t[H1^4], I_t[hhat^4]) use TRB's tilt and parameters, which A2 keeps. I[1] goes against the lead.
- **Uniformity in J.** The reasons hold. c_a and K_G depend only on a, so the line-2 bound and R_F hold on each Omega(J) with the same constants.

## 3. The code against the design
- **Families:**
  - FAM_U7: 11 families (1, GE0-GE2, G1^2, G2^2, P2^2, H1^2, G0^2, G0^2 H1^2, G0^4);
  - FAM_T7: X_T^8, X_T^5, H1^4;
  - FAM_U5: X_T^2 hbar3, hbar2^2, X_T^2 hbar2^2;
  - FAM_T5: hhat^4;
  - G0, G1, G2 are exact Fraction products of TRB's F0, F1, F2;
  - NV = 20, and all families have degree <= 8.
- **Node products.** tables() appends E G1^2 x E H1^2 next to (E P2^2)^2. The weight w det^(-1/2) multiplies the product once, in ev_node. eval_box takes the same product's box enclosure, so the TW error bound covers the new family. C-FLT forms both products from the float values in the same order.
- **C-SERIES** compares GE against g0 = f0^2, g1 = 2 f0 f1 and g2 = f1^2 + 2 f0 f2 built from twlib's polynomials.
- **C-KG** (c_kg):
  - it compares d_0, d_1, d_2 with the exact G0, G1, G2 coefficients and computes K_G in arb from phi(a);
  - the reading uses K_G's upper end;
  - PLANT-KG (d_2 = 1/16) fails through the coefficient test.
- **C-SCAN** compares exactly the six shared integrals (n == 6) plus the lead. PLANT-SCAN moves I[GE0].
- **C-SIGN** is INFO only, with its plant removed, as the design says.
- **C-FAR** tests (p+1)/300 < c(a), c(aZ), with PLANT-FAR at J = 5. The gate C-A2T requires A2.upper <= target.lower (12 at N = 4, 28 at N = 3), with PLANT-A2T at 1/100 of the target.
- **The reading** matches design item 3 term by term: the c_a^2 factors, the 16 in R3's middle term, X_T^8 in R_cub, t^3 K_G I_t[X_T^5], and the 243 and 81 in L2. far = PR (2J)^2 (2 far1 + farZ).
- **Entry function.** pos0 acts on U = exact upper ends (Ival.upper()). pos0(U['GE1']) is therefore max(I[GE1].upper, 0), which is what the bound needs. The same lambda applied to a ball would return 0 for a ball straddling 0; it is safe here only because U holds points.
- The REASON lines match design item 3.

## 4. Notes (INFO)
- N-1: keep the leading term working on U's points. If it is ever moved onto Ival balls, pos0 must take the upper end (for example arb(0).union(x)).
- N-2: K_G > 0 holds by construction and has no plant of its own. The test that carries content is the coefficient identity, and PLANT-KG covers it.
- N-3: the degree check is an assert, as in TRB, so python -O would skip it. The run lines use -I -B, not -O. An explicit raise would be safer in a later version.
