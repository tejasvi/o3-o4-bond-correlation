# NOTE_STB_OPTION2_PLAN_v1_2: option 2 (restricted S_TB') with route 0, with and without the theta-cut lemma

pk15, 2026-11-08T07:07:24Z. Revises NOTE_STB_OPTION2_PLAN_v1_1 (9e94d0b0) on pk11's route 0 preview, as relayed (float, harmonic;
not run or certified; the J = 300 D4/D4M float runs come next).
- Sects. (a) and (d) now give the statement with and without the theta-cut lemma.
- The lemma is its own priced row, R10.
- Rows R1-R9 and their prices are v1_1's. Prices are [E] in h/core-h, converted to $ separately. [PH] = placeholder until pk03's price lands.

## (a) The statement, S_TB'-r (N in {3, 4}, every J >= 300)
1. **Separated pairs.** Every pair of distinct edges of P_3 x P_n (n >= 6) with no middle-row horizontal edge, other than the classes of
   item 2, at every position: away from the ends by P2-11; near the ends by P2-12, under reading P2.
2. **Overlapping no-h pairs**, D3, D4, D4m and their flip images, n >= 6: away from the ends by P2-11's fourth kind. The near-end
   classes follow, as counted from the screen table (6bc0ff4d) with route 0's preview applied.

| near-end class status | without the theta-cut lemma | with the theta-cut lemma |
|---|---|---|
| plain chain with Lemma S', or Route A | 130 | 130 |
| added by route 0 | 7 | 7 |
| added by the theta-cut lemma | - | 13 |
| **included** | **137 of 152** | **150 of 152** |
| excluded: the theta-cut set | 13 | 0 |
| excluded: no route | D3 (0,1) at N4 and N3 | D3 (0,1) at N4 and N3 |
| excluded: d_L = -1 | not screened | not screened |

   - **The 7 route 0 adds:** N3 D3/D4/D4m (1,2), N4 D4/D4m (1,3), N4 D4 (1,2) (headroom 2.03; the J = 300 D4-L0 value decides it) and
     N4 D4m (1,2) (2.19).
   - **The theta-cut set (13):**
     - (0,2) for N4 D3, D4, D4m, N3 D3 and N3 D4m (Route A; need 18.5-30.5);
     - N4 D3 (0,3) (Route A; need 173.7);
     - N4 D3 (1,2) (plain; need 20.3);
     - the six (1,1) classes (route 0; need 15.5 for N4 D3, 15.0 for N3 D3, 9.3 for D4/D4m).
   - **Without the lemma,** the (1,1), (0,2) and (0,3) rows are excluded, plus N4 D3 (1,2). With it, only D3 (0,1) at both N stays
     out: normX binds there even at ratio 0, so it is beyond any normX bound.
   - **d_L = -1** (a window on the end column) is not screened. Route A applies there; it is included only if pk11 screens it and
     pk02's entries are produced (R11).
   - **Conditional on D3's certified L0.**
     - Route 0's D3 rows rest on the harmonic L0 ratio: N3 D3 (1,2) as a pass, and D3 (1,1) as theta-cut.
     - D3's V = 15 window cannot be measured at J = 300 on amom2b (F 25 allows only D <= 4). A certified D3 bound must land within
       about 40x of the t^0 value.
     - If it does not, N3 D3 (1,2) falls back to the plain chain's theta-cut need (39.2), so it is still covered with the lemma, and the
       D3 (1,1) rows move to no route.
3. **Strips n <= 5:** every pair, by P2-13 (R7), if funded.
- Outside S_TB' in any option: the h-pairs of n >= 6 (S_TB'' / full S).

## (b) Rows (v1_1's R1-R9, plus the lemma as R10)
- **R1-R9** are as in v1_1:
  - R1: pk03's Set A/C and W1/W2, 3-5 [PH] h, 2.0-3.8 [PH] core-h.
  - R2: P2-12's entries, 1-2 [PH] h, 0.5-1.5 [PH] core-h. Route 0's D4 windows join R2 ([PH]). Route 0's D3 V = 15 window is not
    buildable at J = 300 on amom2b, so its certification path is open (pk11/pk03).
  - R3: the A/C version, 3.75-5.5 h.
  - R4: the cert run, 0.25 h.
  - R5: the P2-11 sweep, 1-2 [PH] h, 0.1-0.3 [PH] core-h.
  - R6: P2-12's engine and the joint classes, 10.5-16 h, 0.25-0.45 core-h. Route 0 runs inside R6's joint-class work, on pk11's
    design.
  - R7: P2-13, 4-6 h, 0.6-2.3 core-h (optional).
  - R8: the record, 3-4 h.
  - R9: reviews, 4.5-7.5 h.
- **R10, the theta-cut Lemma S''** (its own row, needed for the "with" column):
  - Owner pk15. 1.5-2.5 h: the lemma note 0.5-1; code in the A/C version (normx_sthetacut, with the certified chain ratio
    R_theta for one bond at coupling theta J) plus a mock and float check, 1-1.5.
  - Reviews: rv01 0.5-1 (the lemma and R_theta's certified form, a Lemma T'/Phi_theta-type ratio); rv03 0.25-0.5 (the code delta).
  - Total 2.25-4.0 h; core-h <= 0.01 (mocks only); no new entries.
  - Risk: the estimated target (about 4-5.5) rests on R_theta = theta^(-(N-1)/2), a Gaussian guess. The 13 classes need 9.3 or more, about
    1.7x above the target's top end.
- **R11, the d_L = -1 screen** (entries inside R2): pk11, 0.25-0.5 h. Optional.

## (c) Totals (h; core-h [PH] through R1, R2, R5)
| scope | h | core-h | with 50% contingency |
|---|---|---|---|
| base, without the lemma (R1-R6, R8, R9) | 27.0-42.3 | 2.97-6.17 | 40.5-63.4 h, 4.5-9.3 core-h |
| base + R10 (with the lemma) | 29.3-46.3 | 2.98-6.18 | 43.9-69.4 h, 4.5-9.3 core-h |
| + R7 (n <= 5 strips) | +4-6 | +0.6-2.3 | +6-9 h, +0.9-3.5 core-h |
| + R11 (d_L = -1) | +0.25-0.5 | < 0.01 | +0.4-0.75 h |

## (d) Drops if the projection crosses $9k (in this order), and what the statement loses
- **D0, drop R10 (the theta-cut lemma).** Saves 2.25-4.0 h (x1.5). Loses 13 near-end classes, which takes the statement from 150
  to 137 of 152: the six (1,1), the five (0,2), N4 D3 (0,3) and N4 D3 (1,2). It is cheap per class, so drop it only after D1 if the
  user values coverage.
- **D1, drop R7 (P2-13).** Saves 4-6 h and 0.6-2.3 core-h. Loses the strips n <= 5, so the statement becomes n >= 6 only.
- **D2, restrict to J >= 525** (one J range for every class). Saves W1/W2 and the DOUBLE/CS/C-D4S code: about 2-2.5 h and
  0.3-0.6 core-h [PH]. Loses each overlapping class's band J in [300, 525) (the single trick + Lemma E clears from J_lo 451.6 N4 D3,
  524.3 N4 D4/D4m, 352.9 N3 D4/D4m).
- **D3, drop the near-end joint classes from R6** (route 0 and Route A with them). Saves 2.5-4 h plus about 0.2-0.5 core-h of R2
  [PH]. Loses every near-end overlapping class; separated near-end pairs stay. R10 becomes moot.
- **D4, drop P2-12 entirely** (R6, R2 and R9's share). Saves about 12-20 h and 0.75-1.95 core-h. Loses every near-end
  configuration; pairs at least the certified DH from both ends remain.
- Not droppable: R1 (every overlapping pair needs Set A; the t export needs Set C), R3-R5, R8.
