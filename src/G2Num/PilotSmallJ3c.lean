/-
G2Num.PilotSmallJ3c (small-J N = 3 core; namespace G2Num.PilotS3c; generated from G2Num.PilotSmallJ4c
09b02bdd, unchanged): the check of the N = 3 cover on [1/100, 3] (o3cert2 v2.1 = the certified run on the O(3) column map with the vertical
bond cut at labels <= L; the reviewed ledgers o3cover2_V1-V4: 115 intervals, L = 10, 12, 14, 16, I = 3, 4, 6, 6), as the small-J
core c with the model-3 parts of core 5c (G2Num.PilotFullCore5c) adapted to o3cert2's point_fast (the approval 2026-11-28 of
the plan). Changes:
1. model 3 only (stage "model");
2. the structure G2Num.StripStructN3v.buildStruct3V L L P (G2Num.StripStructN3.buildStruct3 with the vertical labels at most L),
   its states (statesOf3) and its signed per-tuple classes (structOf3), as core 5c at model 3;
3. ks[l] = i_l(J0 + h), the data at index l (l <= AE + 1), with no division;
4. truncConstsOp3 in place of truncConstsOp: the vertical tails with the multiplicities 2a + 1 and the ratio bound
   i_{a+1}/i_a <= J/(2a + 2) (Amos, nu = a + 1/2) beyond AE = L + 20; eps_v, d_TX and d_TXY of the same form; |Qb| and |RQb| by the
   3j sum identity (sum_b (2b + 1) (a b c; 0 0 0)^2 = 1) with m_all and m_Q as o3cert2, split at L; kappa_Q = k_{L+1} k_0^2, tau_inf,
   c and r_Q of the same form (qr5 with 2AE + 2); one new fail-safe flag in tc.ok, okm: rr(l) i_l decreasing above AE (o3cert2's
   n5 check at L + 1 becomes this check at AE: with the explicit maxima over L < l <= AE it bounds rr(l) i_l for every l > L).
Unchanged (the small-J core c's): the frame, lambda_5 by min-max on the frame complement with the rank-m Eckart-Young point data,
gaps, the Schur transfer, the boundary vector (with g(t, h, bb) at model 3), classes, deep classes, (C1)-(C7) with (C6) by direct
evaluation, the parity of phi_3, m0 <= 1, lam2^2/(lam1 lam4) < 1 (o3cert2 MINOR-1), u0(b) lowered by sqrt2 theta_0 |b| (v2-n1),
lam^S above tau_inf (n3), and every core-5c fail-safe. The sign of phi_0 is a data choice (o3cert2: its |000> component is positive);
soundness does not depend on it (u0b > 0 is checked).
AUDIT of the changes (the core-5c standard; the audit of the small-J core c below covers everything unchanged):
- divisions in truncConstsOp3: by SI.ofInt of 2AE + 2, 2AE + 1 and AE (positive constants, AE = L + 20 >= 20); by Jl = J0 - h (stage
  "data not positive" checks J0 - hq > 0); by 1 - q in gtail (flag q.hi < SQ for each of the four sums, part of tc.ok); by kL1lo (flag
  kL1lo.lo > 0, part of tc.ok). No division by a computed product.
- no TM.inv, TM.invsqrt or TM.sqrt is added; SI.sqrt needs nothing (clamped lower end); expI needs nothing.
- data reads: BI and ks read the data at indices <= AE + 1, B0 at indices <= L + 1, within the sizes checked at stage "data size"
  (>= AE + 3 and >= L + 3). besselTab at model 3 divides by data entries (positive, stage "data not positive") and by Jl, Jh, one factor
  at a time (core-5c item 2).
- the g factors (gFacP, factorial table 3L + 2, labels <= L) and the structure's evaluators (factorial table 16L + 2, labels <= 2L) are
  core 5c's at model 3 (the shared 6j module,.
- no Combes-Thomas grid (op mode), so no grid-sign condition.
- m_all and m_Q are maxima of upper ends over explicit ranges; okm makes them bounds for every label.
(small-J core c header follows)
-/
/-
G2Num.PilotSmallJ4c (small-J core c; namespace G2Num.PilotS4c; generated from G2Num.PilotSmallJ4
3f47cb75, unchanged): the small-J core with the changes of core 5c (the ruling 2026-11-27 on TM.inv finding):
whenever checkInterval returns ok = true, every operation of the verdict path has met its soundness condition, so the replay
link needs no side condition. Changes:
1. TM.inv and TM.invsqrt need the range of their argument at least 2^-384 away from 0 (MARGIN = 2^128 at scale 2^Q): rangeNZ is
   |range| >= MARGIN on one side, rangePos is range.lo >= MARGIN, and inv / invsqrt return wide outside the margin. Below it the
   computed g^2 g^2 (g^3 sqrt g) of TM.inv (TM.invsqrt) can round to an interval holding 0 while the true 6/xi^4 (15/(8 xi^3.5))
   exceeds wide (probe G2Num.ProbeInvMargin: rangeNZ true, TM.upper(TM.inv f) < max 1/phi).
2. Every division by a computed product is a chain of divisions by its factors, each of checked sign (16 divisors: besselTab w (2); lam1Sup and kt (gaps denlo); thDK (gaps sqd); x22_4, x22_3 (llo llo); dinv (u w); dq (w w, u u w w); nfzv (Ai Mi, Mi Mi twice, Ai Ai Mi Mi); the deep br (Aa Aa Ma); pointMinMax's th (dk sqrt(den0))). A computed product
   of positive factors can round its lower end to 0 (SI.mul rounds down), and SI.div then returns wide, which need not hold the
   true quotient.
3. New checks: taus >= 0 (so llo > taus gives llo > 0; stage "lam^S not above tau_inf"); dU >= 0 (so u = uUn and w = uUn - dU
   are positive; stage "vacuum rotation too large"); kap0 > 0 (stage "truncation too large"); av > 0 and amv > 0 (stage "deep
   vertical radius").
AUDIT of the side conditions (every operation of the verdict path; info-only computations excluded):
- SI.div / SI.inv / `/`: sound when the divisor's computed interval excludes 0 (else wide). Every divisor is (a) a positive
  constant SI.ofInt n, n > 0; (b) data: Ilo, Ihi, Imid, J0 +- h, lower ends checked > 0 (stage "data not positive"); (c) a point
  checked positive: gaps, denlo, deltaB, llo (> taus >= 0), rlo - taus, lam5 - taus, llo - taus, cxl, u0b, kap0, kap0 - trel,
  dene, alo, am, a, am', av, amv, u, w, d_k and den0 (stage "point gaps"); (d) an interval with its sign checked: 1 - q (gtail flag q.hi < SQ, part of tc.ok),
  1 - qq (okq, CT validity), em2d (okd), kL1lo (tc.ok), dAl, dAa, 1 - thTr0, 1 - ef (2 ef < SQ); (e) positive by construction:
  sqd = sqrt(denlo) (denlo >= 1, so sqd.lo >= 2^256), s1ef = sqrt(1 - ef) (ef >= 0, 2 ef < SQ), sqrt(den0) in pointMinMax (den0 >= 1).
- TM.inv / TM.invsqrt: the margin of item 1, checked at every call (frame norms, rescaling denominators, class denominators U);
  qpoly's TM.inv needs nothing (only its midpoint polynomial is used, and q > 0 is checked). TM.sqrt: range.lo > 0 (dens[0]
  passes rangePos).
- SI.sqrt: none (the lower end is clamped at 0; it encloses Real.sqrt of every real input). SI.divN, IVec.divN: the divisor is
  a positive literal at every call (2, 4, 5, 6, 8, 10; m >= 1 in expSmall). expPt / expI / expSmall: none (k halvings put the
  argument in [-1/2, 1/2]; 100 terms plus 2 ulps of remainder). SI.addRad / TM.addball: the radius bounds the error it accounts
  for (so it is >= 0). umul: an upper bound of a product of nonnegative upper bounds (only so used).
- Exact integer steps: three0SqQ's denominator is positive (G2Num.SixJ.three0SqQ_spec; table size 3 ME + 2 >= t + h + b + 1);
  applyK's fact nn / (fact i fact j fact k fact l) is exact (multinomial); the limb kernels (B26, B52) are exact (Euclidean
  division); array reads a[i]! stay within the sizes fixed by the structure data (L5.3).
(small-J core header follows)
-/
/-
G2Num.PilotSmallJ4 (namespace G2Num.PilotS4; generated from core 5b): the check of the N = 4 strip
cover on [1/100, 3] (the certified run: 116 intervals, L = 10, 12, 14, 16, I = 3, 4, 6), as core 5b (G2Num.PilotFullCore5b,
ee8918de, unchanged) with the certified run's differences, a9cf0268):
- op mode: the structure with vertical labels at most Lv = L (G2Num.StripStructN4v.buildStructV L L P) and the op-mode
  truncation constants of certint6's trunc_consts (op branch = the certified run's constants; the certified run's fixed tail factor 1 + 1e-10
  is replaced by the geometric remainder): eps_v = k0^3 t (2e^J + t), the r-weighted d_TX, d_TXY, |Qb| and |RQb| over all
  labels > L (region sums, no admissibility), kappa_Q = k_{L+1} k0^2, tau_inf = e^{2J} kappa_Q, c = e^{2J} (k0^3 kappa_Q)^{1/2};
  eps_v (d_TX, d_TXY) enter where the certified run and certint6-op add them: c at most ((lam1^S + eps_v) tau_inf)^{1/2}, lam^T,
  lam5 of the full model, the truncation angles (op form, no Combes-Thomas bound), rho, trelA (op form), d1, dE, the class
  norms L1n, LEn, Tq, the step of (C6), the forms of (C7);
- precision: vectors at scale 2^128 (core 5b: 2^40); the limb kernels (assembleF, matvecM, the dense columns) are exact for
  any size;
- lambda_5 over I by the certified run's min-max on the complement of the frame (in place of lam5Frob): for |t| at most h,
  lam5(S~(t)) <= max(lam5(T0), 0) + max(lam1(T0), 0) sum_k th0_k^2 + h |Qc T1 Qc| + h^2 max_r (sum_s |T2|_rs + h sum_s |T3|_rs),
  Qc = I - Phi Phi^T (Phi = the frame at J0); point enclosures at J0 from a rank-m Eckart-Young bound (data: m vectors V at
  scale 2^128 on the admissible states, values Lam at scale 2^512): e = |T0 - V^T Lam V|_F (|T0|_F^2 from the dense symmetric
  half, minus 2 sum_k Lam_k <v_k, T0 v_k>, plus sum Lam_k Lam_l G_kl^2, G = V V^T), f = |G - I|_F; lam_i(T0) in
  Lam_i [1 - f, 1 + f] + [-e, e] for i <= m (Weyl and Ostrowski), |lam_i(T0)| <= e for i > m; th0_k = |T0 p_k - mu_k p_k| over
  d_k |p_k| (Davis-Kahan, d_k = the distance from mu_k to the other enclosures; th0_k < 1 is checked); |Qc T1 Qc| by the row
  sums of its dense symmetric half; the row sums of |T2| (at J0) and |T3| (over I) from the operators applied to the unit box;
- the explicit tail terms run to AE = L + 20 (certint6: L + 59), with the geometric remainder beyond (rigorous for any
  AE > L; with L + 20 every Bessel datum at J >= 1/100 is above 2^-400 at scale 2^512), and the point table to Lv = L;
- I (positions) is the data field II; N = 4 only (model 4); the data sizes and exponents are checked (stage "data size").
Everything else (frame, residuals, gaps, Schur transfer, classes, deep classes, (C1)-(C7), (C6) by direct evaluation, the
parity of phi_3, m0 <= 1 in the verdict, the boundary shift kb, the WIDE AUDIT exits) is core 5b's. New fail-safe exits: the
point data (Lam positive and non-increasing, f < 1/2), the point gaps (d_k > 0, th0_k < 1), the op tail ratios (gtail flags).
(core 5b header follows)

G2Num.PilotFullCore5b (core 5b): core 5 (G2Num.PilotFullCore5, e66d36a3, unchanged) with one more condition in the
verdict, m0 ≤ 1 (Theorem 6.6 / hThm66 asks ∃ m0 ≤ 1; certint6 accepted m0 ≤ 4 with (C6) evaluated directly). Namespace
G2Num.PilotF5b.

G2Num.PilotFullCore5 (core 5): one check for both strips, N = 4 (certint6) and N = 3 (o3cert6), selected by the interval field
`model`, with fail-safe exits for the replay link:
- SI.sqrt's lower end is core Lean's `Nat.sqrt` (Init/Data/Nat/Sqrt/Basic.lean, proved in Mathlib); core 4's isqrtN stopped after
  400 Newton steps, so its lower end was sound only below about 2^(2^398);
- expPt halves exactly k = log2 times (computed, no fuel); core 4 stopped after 4096 halvings;
- the interval data must have positive lower ends (they are divisors), else stage "data not positive";
- TM.inv / TM.sqrt / TM.invsqrt are applied only where the range of their argument is checked sign-definite (frame norms, the
  rescaling polynomials, the class denominators), else the check fails at a named stage;
- the factor assembly tracks the sign of each class (core 4 widened negative classes by twice their size: harmless at N = 4,
  where every 6j^2 is >= 0, ruinous at N = 3); class data are Nat limbs (Lean Int scalars are 32-bit, Nat scalars 63-bit).
N = 3 (o3cert6): structure G2Num.StripStructN3 (signed coefficients, per-tuple classes), weights k_l = W_l = i_l(J) from the
data (i_l values; c1 = 2l + 2, c2 = 2l + 3 in the Riccati recursion), the multiplicities 2l + 1 in the tails, the N = 3
truncation constants (|b|^2 = k_t^3 k_h k_b^3 g^2, Qb and RQb with m_all and m_Q), the Combes-Thomas M(d), the boundary vector
with g(t, h, bb), and A1 on the bottom bond (T_Y in A1, T_X in A2). Everything else is core 4 unchanged.
WIDE AUDIT (every interval division acts on a divisor of known sign when the check returns ok = true): positive constants
SI.ofInt n (n > 0); the data (Il, Ih, I0, J0 ± h: stage "data not positive") and quantities built from them by +, *, / of
positive intervals (besselTab, ks); geometric tails 1 - q (gtail's flag, part of tc.ok; mkCT marks the grid point invalid);
1 - e^{-2d} (N = 3 CT, okd); BI.k[L+1].lo > 0 (tc.ok); frame norms (rangePos) and their square roots; gaps, denlo, rlo - taus,
lam5 - taus (stages "gaps", "frame norms", "lam^S not above tau_inf"); llo - taus and llo (stage "lamT not above tau_inf"); s1ef
(ef < 1/2), deltaB, 1 - ef; the class denominators u, w (uUn > dU), rangeNZ for TM.inv; cxl > 0; u0b, kap0, kap0 - trel, dene,
1 - thTr0, the vertical normalization (dAl, alo, am), the deep vertical radius (dAa, a, am'), av, amv; inside TM.inv / sqrt /
invsqrt the divisors are a0 (range.lo ≤ a0.lo), its square root and powers of the range, all of the range's sign. The divisions in
info strings only (C2, wsf, w6, wc) do not enter the verdict.

G2Num.PilotFullCore4: the check of G2Num.PilotFullCore3N4 (0e49aacc, unchanged) for ANY truncation level L: the structure (states,
hubs, recoupling tuples, 6j² classes) is built in Lean by G2Num.StripStructN4.buildStruct (which reproduces the v1 data module
exactly at L = 14), and every L-dependent constant (Lv = 2L, AE = L + 59, ME = L + 30, AEX = L + 89, PE = L + 59, the state and hub
counts) comes from a configuration `Cfg` fixed by the interval data (field `L`). The constant scale of the operator is spread
over the five weight factors (every W_l times c, c ≈ (1/λ1)^{1/5}, field `cwQ`), not put on the left diagonal: at large J the
factor 1/λ1 is tiny (3e-12 at J = 8) and would cost the fixed-point left diagonal its precision. The truncation constants are
scaled by c⁵ e^{|kap| h} accordingly.

G2Num.PilotFullCore3N4: as G2Num.PilotFullCore2N4, plus (i) the factor assembly in the same exact mid-radius limb form
(`assembleF`), (ii) lambda_5 from the symmetric half of the dense columns with limb products (`lam5Frob`). Revision chain:
G2Num.PilotFullCoreN4 (73d14184) and G2Num.PilotFullCore2N4 stay unchanged.

G2Num.PilotFullCore2N4 (revision of G2Num.PilotFullCoreN4, 73d14184, which stays unchanged): the same check, with the sparse
factor products in an exact mid-radius form on small Nat limbs (`FacM`, `matvecM`: centers split into 26-bit limbs, exact signed
sums, radii as Nat; no GMP allocation per entry). Everything else is as in G2Num.PilotFullCoreN4.

G2Num.PilotFullCoreN4: the FULL per-interval check of the S4(c) strip cover at N = 4, L = 14 (Lv = 28), in core Lean only (no
Mathlib, no proofs). It ports certint6.interval of the certified run (pkg_cover_cv/code8, truncation mode vec, lambda_5 mode frob)
step by step: the shifted and scaled operator families (mfops.OpSet, point orders 0-2 at J0, tight interval orders 0-3 over I with
the mean-value boxes), the moving frame and its residuals, the lambda_5 bound by Eckart-Young (lam5frob), the truncation constants
(trunc_consts) and the Combes-Thomas vector bound (CT), the Schur transfer to the full operator, the rotation and block angles, the
shifted boundary vector and the class iteration (8 positions, kinds S, TX, TY, TXY), the class data with the truncation and deep
position fuzz, and the conditions (C1)-(C7) ((C6) by direct evaluation below the dominance threshold). It also checks the flip
parity of phi_3 of (C1), which certint6 prints but does not test.
NOT a proof module: it defines `checkInterval : IvData → Report`. A native replay module evaluates `(checkInterval iv).ok` with
native_decide. The soundness theorem (`ok = true` implies Crit N J m0 for J in the interval) needs libraries L4-L6 and S4(a).
Arithmetic: exact integers. Vectors: intervals at scale 2^P (P = 40, the structure data of G2Num.PilotDataN4), exact accumulation
per row, one outward rounding per row. Scalars and Taylor-model coefficients: intervals at scale 2^Q, Q = 512, outward rounding.
Every float of certint6 that only CHOOSES something (frame, kap, 1/lambda1, kb, mu, rescaling polynomials, the CT grid, the
signs s2, s3, s4) is an exact value here; every bound is rigorous for any choice.
-/
import G2Num.StripStructN4
import G2Num.StripStructN4v
import G2Num.StripStructN3
import G2Num.StripStructN3v

set_option autoImplicit false

namespace G2Num.PilotS3c

/-- packed natural data: count, width, signed (offset 2^(width-1)), chunks of 8192 bits -/
structure PackedData where
  count : Nat
  width : Nat
  signed : Bool
  chunks : List Nat

/-! ## Constants of the run (L from the data; the structure keeps vertical labels at most L; I = iv.II; trunc = op) -/
/-- the configuration fixed by the truncation level L -/
structure Cfg where
  L : Nat
  nS : Nat
  nH : Nat
deriving Inhabited

def Cfg.LL (cf : Cfg) : Nat := cf.L
def Cfg.LV (cf : Cfg) : Nat := cf.L
def Cfg.AE (cf : Cfg) : Nat := cf.L + 20
def Cfg.ME (cf : Cfg) : Nat := cf.L + 30
def Cfg.AEX (cf : Cfg) : Nat := cf.L + 89
def Cfg.PE (cf : Cfg) : Nat := cf.L + 59
def Q : Nat := 512
def P : Nat := 128

/-! ## Decoding -/
def unpackI (d : PackedData) : Array Int := Id.run do
  let mut out : Array Int := Array.mkEmpty d.count
  let per := 8192 / d.width
  let mask : Nat := 2 ^ d.width - 1
  let off : Int := if d.signed then ((2 ^ (d.width - 1) : Nat) : Int) else 0
  for c in d.chunks do
    let mut v := c
    for _ in [0:per] do
      if out.size < d.count then
        out := out.push (((v &&& mask : Nat) : Int) - off)
        v := v >>> d.width
  return out

def unpackN (d : PackedData) : Array Nat := (unpackI d).map Int.toNat

/-! ## Scales and rounding -/
def SP : Int := ((2 ^ P : Nat) : Int)
def SQ : Int := ((2 ^ Q : Nat) : Int)
def SQP : Int := ((2 ^ (Q - P) : Nat) : Int)
def SQ2P : Int := ((2 ^ (Q - 2 * P) : Nat) : Int)

@[inline] def fdiv (x d : Int) : Int := x / d
@[inline] def cdiv (x d : Int) : Int := -((-x) / d)
@[inline] def fdP (x : Int) : Int := x / SP
@[inline] def cdP (x : Int) : Int := -((-x) / SP)
@[inline] def fdQ (x : Int) : Int := x / SQ
@[inline] def cdQ (x : Int) : Int := -((-x) / SQ)

/-- ⌊√n⌋: core Lean's Nat.sqrt (Newton by well-founded recursion, no fuel) -/
def isqrtN (n : Nat) : Nat := Nat.sqrt n

def ceilSqrt (n : Nat) : Nat := let r := isqrtN n; if r * r < n then r + 1 else r

/-- upper bound product of two nonnegative upper bounds at scale 2^Q -/
@[inline] def umul (a b : Int) : Int := cdQ (a * b)

/-! ## Scalar intervals at scale 2^Q -/
structure SI where
  lo : Int
  hi : Int
deriving Inhabited

namespace SI
@[inline] def pt (x : Int) : SI := ⟨x, x⟩
def ofInt (n : Int) : SI := ⟨n * SQ, n * SQ⟩
def zero : SI := ⟨0, 0⟩
def one : SI := ofInt 1
@[inline] def add (a b : SI) : SI := ⟨a.lo + b.lo, a.hi + b.hi⟩
@[inline] def neg (a : SI) : SI := ⟨-a.hi, -a.lo⟩
@[inline] def sub (a b : SI) : SI := ⟨a.lo - b.hi, a.hi - b.lo⟩
def mul (a b : SI) : SI :=
  if a.lo == a.hi && b.lo == b.hi then
    let p := a.lo * b.lo
    ⟨fdQ p, cdQ p⟩
  else
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨fdQ (min (min p1 p2) (min p3 p4)), cdQ (max (max p1 p2) (max p3 p4))⟩
def smulN (n : Int) (a : SI) : SI := if 0 ≤ n then ⟨n * a.lo, n * a.hi⟩ else ⟨n * a.hi, n * a.lo⟩
def divN (a : SI) (n : Int) : SI := ⟨fdiv a.lo n, cdiv a.hi n⟩
def mag (a : SI) : Int := ((max a.lo.natAbs a.hi.natAbs : Nat) : Int)
def magI (a : SI) : SI := pt (mag a)
def sym (r : Int) : SI := ⟨-r, r⟩
def addRad (a : SI) (r : Int) : SI := ⟨a.lo - r, a.hi + r⟩
def hull (a b : SI) : SI := ⟨min a.lo b.lo, max a.hi b.hi⟩
def BIG : Int := SQ * SQ * SQ * SQ
def wide : SI := ⟨-BIG, BIG⟩
def divPos (a b : SI) : SI :=
  let q1 := a.lo * SQ
  let q2 := a.hi * SQ
  ⟨min (min (fdiv q1 b.lo) (fdiv q1 b.hi)) (min (fdiv q2 b.lo) (fdiv q2 b.hi)),
   max (max (cdiv q1 b.lo) (cdiv q1 b.hi)) (max (cdiv q2 b.lo) (cdiv q2 b.hi))⟩
def div (a b : SI) : SI :=
  if 0 < b.lo then divPos a b else if b.hi < 0 then divPos (neg a) (neg b) else wide
def inv (b : SI) : SI := div one b
/-- square root; a negative lower end is clamped to 0 (used only for quantities that are ≥ 0) -/
def sqrt (a : SI) : SI :=
  let l : Nat := (max a.lo 0).toNat * SQ.toNat
  let h : Nat := (max a.hi 0).toNat * SQ.toNat
  ⟨(isqrtN l : Int), (ceilSqrt h : Int)⟩
end SI

instance : Add SI := ⟨SI.add⟩
instance : Sub SI := ⟨SI.sub⟩
instance : Mul SI := ⟨SI.mul⟩
instance : Neg SI := ⟨SI.neg⟩
instance : Div SI := ⟨SI.div⟩
instance {n : Nat} : OfNat SI n := ⟨SI.ofInt n⟩

/-! ## exp: Taylor series (100 terms) on |y| ≤ 1/2 after halving, then squaring; monotone on intervals -/
def expSmall (y : SI) : SI := Id.run do
  let mut term := SI.one
  let mut acc := SI.one
  for m in [1:101] do
    term := (term * y).divN (m : Int)
    acc := acc + term
  return acc.addRad 2

def expPt (x : Int) : SI := Id.run do
  let mg : Nat := x.natAbs
  let hq : Nat := SQ.toNat / 2
  let k : Nat := if mg ≤ hq then 0 else Nat.log2 (mg / hq) + 1
  let d : Int := ((2 ^ k : Nat) : Int)
  let mut e := expSmall ⟨fdiv x d, cdiv x d⟩
  for _ in [0:k] do
    e := e * e
  return e

def expI (a : SI) : SI := ⟨(expPt a.lo).lo, (expPt a.hi).hi⟩

/-! ## Scalar Taylor models of order 2 on |t| ≤ h (tm2.TM2) -/
structure Ctx where
  h : Int
  H2 : Int
  H3 : Int
  T : SI
  T2 : SI
  T3 : SI

def mkCtx (h : Int) : Ctx :=
  let H2 := cdQ (h * h)
  let H3 := cdQ (H2 * h)
  ⟨h, H2, H3, ⟨-h, h⟩, ⟨0, H2⟩, ⟨-H3, H3⟩⟩

structure TM where
  a0 : SI
  a1 : SI
  a2 : SI
  R : SI
deriving Inhabited

/-- core 5c: the range margin of TM.inv / TM.invsqrt, 2^128 at scale 2^Q (values at least 2^-384 away from 0) -/
def MARGIN : Int := 2 ^ 128

namespace TM
def ofSI (a : SI) : TM := ⟨a, SI.zero, SI.zero, SI.zero⟩
def add (f g : TM) : TM := ⟨f.a0 + g.a0, f.a1 + g.a1, f.a2 + g.a2, f.R + g.R⟩
def neg (f : TM) : TM := ⟨-f.a0, -f.a1, -f.a2, -f.R⟩
def sub (f g : TM) : TM := add f (neg g)
def smulN (n : Int) (f : TM) : TM := ⟨SI.smulN n f.a0, SI.smulN n f.a1, SI.smulN n f.a2, SI.smulN n f.R⟩
def prange (c : Ctx) (f : TM) : SI := f.a0 + f.a1 * c.T + f.a2 * c.T2
def range (c : Ctx) (f : TM) : SI := prange c f + f.R * c.T3
/-- core 5c: the range of f over |t| ≤ h stays at least 2^-384 away from 0 (TM.inv is sound) -/
def rangeNZ (c : Ctx) (f : TM) : Bool := let g := range c f; decide (g.lo ≥ MARGIN) || decide (g.hi ≤ -MARGIN)
/-- core 5c: the range of f over |t| ≤ h is at least 2^-384 (TM.sqrt and TM.invsqrt are sound) -/
def rangePos (c : Ctx) (f : TM) : Bool := decide ((range c f).lo ≥ MARGIN)
def mul (c : Ctx) (f g : TM) : TM :=
  ⟨f.a0 * g.a0, f.a0 * g.a1 + f.a1 * g.a0, f.a0 * g.a2 + f.a1 * g.a1 + f.a2 * g.a0,
   f.a1 * g.a2 + f.a2 * g.a1 + c.T * f.a2 * g.a2 + f.R * range c g + g.R * prange c f⟩
def addball (f : TM) (r : Int) : TM := ⟨f.a0.addRad r, f.a1, f.a2, f.R⟩
def wide : TM := ⟨SI.wide, SI.wide, SI.wide, SI.wide⟩
def compose (c : Ctx) (f : TM) (f0 f1 f2 f3r : SI) : TM :=
  let S := f.a1 + f.a2 * c.T + f.R * c.T2
  ⟨f0, f1 * f.a1, f1 * f.a2 + (f2 * f.a1 * f.a1).divN 2,
   f1 * f.R + (f2.divN 2) * (f.a2 + f.R * c.T) * (S + f.a1) + (f3r.divN 6) * S * S * S⟩
def inv (c : Ctx) (f : TM) : TM :=
  let g := range c f
  if g.lo < MARGIN && -MARGIN < g.hi then wide else
  let i0 := SI.inv f.a0
  let g2 := g * g
  compose c f i0 (-(i0 * i0)) (SI.smulN 2 (i0 * i0 * i0)) (SI.smulN (-6) (SI.inv (g2 * g2)))
def invsqrt (c : Ctx) (f : TM) : TM :=
  let g := range c f
  if g.lo < MARGIN then wide else
  let a0 := f.a0
  let s0 := SI.sqrt a0
  compose c f (SI.inv s0) (-((SI.inv (a0 * s0)).divN 2)) ((SI.smulN 3 (SI.inv (a0 * a0 * s0))).divN 4)
    ((SI.smulN (-15) (SI.inv (g * g * g * SI.sqrt g))).divN 8)
def sqrt (c : Ctx) (f : TM) : TM :=
  let g := range c f
  if g.lo ≤ 0 then wide else
  let a0 := f.a0
  let s0 := SI.sqrt a0
  compose c f s0 ((SI.inv s0).divN 2) (-((SI.inv (a0 * s0)).divN 4)) ((SI.smulN 3 (SI.inv (g * g * SI.sqrt g))).divN 8)
def lower (c : Ctx) (f : TM) : Int :=
  (f.a0 - SI.magI f.a1 * SI.pt c.h + SI.pt (min f.a2.lo 0) * SI.pt c.H2 - SI.magI f.R * SI.pt c.H3).lo
def upper (c : Ctx) (f : TM) : Int :=
  (f.a0 + SI.magI f.a1 * SI.pt c.h + SI.pt (max f.a2.hi 0) * SI.pt c.H2 + SI.magI f.R * SI.pt c.H3).hi
def mid (a : SI) : Int := fdiv (a.lo + a.hi) 2
def midTM (f : TM) : TM := ⟨SI.pt (mid f.a0), SI.pt (mid f.a1), SI.pt (mid f.a2), SI.pt (mid f.R)⟩
end TM

instance : Add TM := ⟨TM.add⟩
instance : Sub TM := ⟨TM.sub⟩
instance : Neg TM := ⟨TM.neg⟩

/-! ## Interval vectors at scale 2^P -/
@[inline] def zipI (f : Int → Int → Int) (a b : Array Int) : Array Int := Id.run do
  let m := a.size
  let mut out : Array Int := Array.mkEmpty m
  for i in [0:m] do
    out := out.push (f a[i]! b[i]!)
  return out

structure IVec where
  lo : Array Int
  hi : Array Int
deriving Inhabited

namespace IVec
def size (v : IVec) : Nat := v.lo.size
def zero (m : Nat) : IVec := ⟨Array.replicate m 0, Array.replicate m 0⟩
def ofPoint (x : Array Int) : IVec := ⟨x, x⟩
def add (a b : IVec) : IVec := ⟨zipI (· + ·) a.lo b.lo, zipI (· + ·) a.hi b.hi⟩
def sub (a b : IVec) : IVec := ⟨zipI (· - ·) a.lo b.hi, zipI (· - ·) a.hi b.lo⟩
def smulN (m : Nat) (a : IVec) : IVec := ⟨a.lo.map (· * (m : Int)), a.hi.map (· * (m : Int))⟩
def divN (m : Nat) (a : IVec) : IVec := ⟨a.lo.map (fun x => fdiv x m), a.hi.map (fun x => cdiv x m)⟩
def absMax (a : IVec) : Array Int := zipI (fun x y => ((max x.natAbs y.natAbs : Nat) : Int)) a.lo a.hi
def isZero (a : IVec) : Bool := a.lo.all (· == 0) && a.hi.all (· == 0)
def perm (a : IVec) (p : Array Nat) : IVec := ⟨p.map (fun j => a.lo[j]!), p.map (fun j => a.hi[j]!)⟩
end IVec

/-- elementwise interval product (P × P → P) -/
def dmul (d x : IVec) : IVec := Id.run do
  let m := x.size
  let mut lo : Array Int := Array.mkEmpty m
  let mut hi : Array Int := Array.mkEmpty m
  for i in [0:m] do
    let a := d.lo[i]!
    let b := d.hi[i]!
    let c := x.lo[i]!
    let e := x.hi[i]!
    let p1 := a * c
    let p2 := a * e
    let p3 := b * c
    let p4 := b * e
    lo := lo.push (fdP (min (min p1 p2) (min p3 p4)))
    hi := hi.push (cdP (max (max p1 p2) (max p3 p4)))
  return ⟨lo, hi⟩

/-- vector times a scalar interval given at scale P -/
def svP (x : IVec) (s : Int × Int) : IVec := Id.run do
  let m := x.size
  let mut lo : Array Int := Array.mkEmpty m
  let mut hi : Array Int := Array.mkEmpty m
  for i in [0:m] do
    let a := x.lo[i]!
    let b := x.hi[i]!
    let p1 := a * s.1
    let p2 := a * s.2
    let p3 := b * s.1
    let p4 := b * s.2
    lo := lo.push (fdP (min (min p1 p2) (min p3 p4)))
    hi := hi.push (cdP (max (max p1 p2) (max p3 p4)))
  return ⟨lo, hi⟩

/-- x·[-h, h] (h at scale Q) -/
def tballP (h : Int) (x : IVec) : IVec :=
  let r := x.absMax.map (fun v => cdQ (v * h))
  ⟨r.map (fun v => -v), r⟩

/-- scalar interval (scale Q) times vector (scale P) -/
def bscale (s : SI) (x : IVec) : IVec := Id.run do
  let m := x.size
  let mut lo : Array Int := Array.mkEmpty m
  let mut hi : Array Int := Array.mkEmpty m
  if s.lo == s.hi then
    for i in [0:m] do
      let p1 := s.lo * x.lo[i]!
      let p2 := s.lo * x.hi[i]!
      lo := lo.push (fdQ (min p1 p2))
      hi := hi.push (cdQ (max p1 p2))
  else
    for i in [0:m] do
      let a := x.lo[i]!
      let b := x.hi[i]!
      let p1 := s.lo * a
      let p2 := s.lo * b
      let p3 := s.hi * a
      let p4 := s.hi * b
      lo := lo.push (fdQ (min (min p1 p2) (min p3 p4)))
      hi := hi.push (cdQ (max (max p1 p2) (max p3 p4)))
  return ⟨lo, hi⟩

/-- exact inner product of interval vectors, returned at scale Q -/
def mdot (u v : IVec) : SI := Id.run do
  let mut lo : Int := 0
  let mut hi : Int := 0
  for i in [0:u.size] do
    let a := u.lo[i]!
    let b := u.hi[i]!
    let c := v.lo[i]!
    let d := v.hi[i]!
    if a == b && c == d then
      let p := a * c
      lo := lo + p
      hi := hi + p
    else
      let p1 := a * c
      let p2 := a * d
      let p3 := b * c
      let p4 := b * d
      lo := lo + min (min p1 p2) (min p3 p4)
      hi := hi + max (max p1 p2) (max p3 p4)
  return ⟨lo * SQ2P, hi * SQ2P⟩

/-- upper bound of the Euclidean norm of |x| (scale P), returned at scale Q -/
def normUpQ (a : IVec) : Int :=
  let s : Nat := a.absMax.foldl (fun acc v => acc + v.toNat * v.toNat) 0
  (ceilSqrt (s * (SQP.toNat * SQP.toNat)) : Int)

/-- P-scale rounding of a Q-scale interval -/
def toPlo (a : SI) : Int := fdiv a.lo SQP
def toPhi (a : SI) : Int := cdiv a.hi SQP
def ivecOfSI (xs : Array SI) : IVec := ⟨xs.map toPlo, xs.map toPhi⟩

/-! ## Sparse factors (as G2Num.PilotN4) -/
structure Fac where
  nr : Nat
  indptr : Array Nat
  indices : Array Nat
  dlo : Array Int
  dhi : Array Int
deriving Inhabited

structure Tup where
  nr : Nat
  indptr : Array Nat
  indices : Array Nat
  tptr : Array Nat
  lab : Array Nat
  cls : Array Nat
  gmul : Array Nat
deriving Inhabited

def assemble (T : Tup) (clsLo clsHi : Array Int) (wlo whi : Array Int) : Fac := Id.run do
  let ne := T.indices.size
  let mut dlo : Array Int := Array.mkEmpty ne
  let mut dhi : Array Int := Array.mkEmpty ne
  for e in [0:ne] do
    let mut alo : Int := 0
    let mut ahi : Int := 0
    for q in [T.tptr[e]!:T.tptr[e + 1]!] do
      let g : Int := (T.gmul[q]! : Int)
      let cl := clsLo[T.cls[q]!]! * g
      let ch := clsHi[T.cls[q]!]! * g
      let l := T.lab[q]!
      let a := wlo[l]!
      let b := whi[l]!
      let p1 := cl * a
      let p2 := cl * b
      let p3 := ch * a
      let p4 := ch * b
      alo := alo + min (min p1 p2) (min p3 p4)
      ahi := ahi + max (max p1 p2) (max p3 p4)
    dlo := dlo.push (fdP alo)
    dhi := dhi.push (cdP ahi)
  return ⟨T.nr, T.indptr, T.indices, dlo, dhi⟩

def matvec (F : Fac) (x : IVec) : IVec := Id.run do
  let mut lo : Array Int := Array.mkEmpty F.nr
  let mut hi : Array Int := Array.mkEmpty F.nr
  for r in [0:F.nr] do
    let mut alo : Int := 0
    let mut ahi : Int := 0
    for e in [F.indptr[r]!:F.indptr[r + 1]!] do
      let c := F.indices[e]!
      let a := F.dlo[e]!
      let b := F.dhi[e]!
      let u := x.lo[c]!
      let v := x.hi[c]!
      let p1 := a * u
      let p2 := a * v
      let p3 := b * u
      let p4 := b * v
      alo := alo + min (min p1 p2) (min p3 p4)
      ahi := ahi + max (max p1 p2) (max p3 p4)
    lo := lo.push (fdP alo)
    hi := hi.push (cdP ahi)
  return ⟨lo, hi⟩

/-- CSR transpose (F has F.nr rows and column indices < nc) -/
def transposeF (F : Fac) (nc : Nat) : Fac := Id.run do
  let ne := F.indices.size
  let mut cnt : Array Nat := Array.replicate (nc + 1) 0
  for e in [0:ne] do
    let j := F.indices[e]!
    cnt := cnt.set! (j + 1) (cnt[j + 1]! + 1)
  for i in [0:nc] do
    cnt := cnt.set! (i + 1) (cnt[i + 1]! + cnt[i]!)
  let mut pos := cnt
  let mut ind : Array Nat := Array.replicate ne 0
  let mut dlo : Array Int := Array.replicate ne 0
  let mut dhi : Array Int := Array.replicate ne 0
  for r in [0:F.nr] do
    for e in [F.indptr[r]!:F.indptr[r + 1]!] do
      let j := F.indices[e]!
      let p := pos[j]!
      ind := ind.set! p r
      dlo := dlo.set! p F.dlo[e]!
      dhi := dhi.set! p F.dhi[e]!
      pos := pos.set! j (p + 1)
  return ⟨nc, cnt, ind, dlo, dhi⟩

/-! ## Mid-radius factors on small Nat limbs (exact, no GMP per entry)
A factor entry a ∈ [lo, hi] (scale 2^P) is stored as the center c = ⌊(lo + hi)/2⌋ = ±(c1 2^26 + c0) and the radius r = hi - c ≥ c - lo.
For x ∈ [xc - xr, xc + xr] the row sum Σ a x lies in [C - R, C + R] with C = Σ c xc (exact, accumulated as positive and negative
limb sums) and R = Σ (|c| xr + r (|xc| + xr)) (exact Nat). The output is rounded outward to scale 2^P, as in `matvec`. -/
def B26 : Nat := 2 ^ 26
def B52 : Nat := 2 ^ 52

structure FacM where
  nr : Nat
  indptr : Array Nat
  indices : Array Nat
  c1 : Array Nat
  c0 : Array Nat
  neg : Array Bool
  ca : Array Nat
  r : Array Nat
deriving Inhabited

def toFacM (F : Fac) : FacM := Id.run do
  let ne := F.indices.size
  let mut c1 : Array Nat := Array.mkEmpty ne
  let mut c0 : Array Nat := Array.mkEmpty ne
  let mut ng : Array Bool := Array.mkEmpty ne
  let mut ca : Array Nat := Array.mkEmpty ne
  let mut rr : Array Nat := Array.mkEmpty ne
  for e in [0:ne] do
    let lo := F.dlo[e]!
    let hi := F.dhi[e]!
    let c := fdiv (lo + hi) 2
    let a := c.natAbs
    c1 := c1.push (a / B26)
    c0 := c0.push (a % B26)
    ng := ng.push (decide (c < 0))
    ca := ca.push a
    rr := rr.push (hi - c).toNat
  return ⟨F.nr, F.indptr, F.indices, c1, c0, ng, ca, rr⟩

def matvecM (F : FacM) (x : IVec) : IVec := Id.run do
  let m := x.size
  let mut x1 : Array Nat := Array.mkEmpty m
  let mut x0 : Array Nat := Array.mkEmpty m
  let mut xn : Array Bool := Array.mkEmpty m
  let mut xa : Array Nat := Array.mkEmpty m
  let mut xr : Array Nat := Array.mkEmpty m
  for j in [0:m] do
    let lo := x.lo[j]!
    let hi := x.hi[j]!
    let c := fdiv (lo + hi) 2
    let a := c.natAbs
    x1 := x1.push (a / B26)
    x0 := x0.push (a % B26)
    xn := xn.push (decide (c < 0))
    xa := xa.push a
    xr := xr.push (hi - c).toNat
  let mut olo : Array Int := Array.mkEmpty F.nr
  let mut ohi : Array Int := Array.mkEmpty F.nr
  for row in [0:F.nr] do
    let mut p2 : Nat := 0
    let mut p1 : Nat := 0
    let mut p0 : Nat := 0
    let mut n2 : Nat := 0
    let mut n1 : Nat := 0
    let mut n0 : Nat := 0
    let mut R : Nat := 0
    for e in [F.indptr[row]!:F.indptr[row + 1]!] do
      let j := F.indices[e]!
      let a1 := F.c1[e]!
      let a0 := F.c0[e]!
      let y1 := x1[j]!
      let y0 := x0[j]!
      let q2 := a1 * y1
      let q1 := a1 * y0 + a0 * y1
      let q0 := a0 * y0
      if F.neg[e]! != xn[j]! then
        n2 := n2 + q2
        n1 := n1 + q1
        n0 := n0 + q0
      else
        p2 := p2 + q2
        p1 := p1 + q1
        p0 := p0 + q0
      R := R + F.ca[e]! * xr[j]! + F.r[e]! * (xa[j]! + xr[j]!)
    let C : Int := ((p2 * B52 + p1 * B26 + p0 : Nat) : Int) - ((n2 * B52 + n1 * B26 + n0 : Nat) : Int)
    olo := olo.push (fdP (C - (R : Int)))
    ohi := ohi.push (cdP (C + (R : Int)))
  return ⟨olo, ohi⟩

/-- tuples of both factors and the class data in mid-radius limb form: class i has center (-1)^(kn i) (k1 i 2^26 + k0 i) and radius
kr i at scale 2^P. A factor whose `cls` array is empty uses classes off + (tuple position) (N = 3: one class per tuple). -/
structure Struct where
  t1 : Tup
  t2 : Tup
  k1 : Array Nat
  k0 : Array Nat
  kr : Array Nat
  kn : Array Bool
  off1 : Nat
  off2 : Nat

def tupOf (T : G2Num.StripS.TupS) : Tup := ⟨T.nr, T.indptr, T.indices, T.tptr, T.lab, T.cls, T.gmul⟩

/-- N = 4: the 6j² classes (≥ 0, scale 2^P) in limb form -/
def structOf (SL : G2Num.StripS.StructL) : Struct := Id.run do
  let nc := SL.clsLo.size
  let mut k1 : Array Nat := Array.mkEmpty nc
  let mut k0 : Array Nat := Array.mkEmpty nc
  let mut kr : Array Nat := Array.mkEmpty nc
  for i in [0:nc] do
    let a := (SL.clsLo[i]! + SL.clsHi[i]!) / 2
    k1 := k1.push (a / B26)
    k0 := k0.push (a % B26)
    kr := kr.push (SL.clsHi[i]! - a)
  return ⟨tupOf SL.t1, tupOf SL.t2, k1, k0, kr, Array.replicate nc false, 0, 0⟩

/-- N = 3: one signed class per tuple (A1 tuples first, then A2 from offset n1) -/
def structOf3 (SL : G2Num.StripS3.StructL3) : Struct :=
  ⟨tupOf SL.t1, tupOf SL.t2, SL.k1, SL.k0, SL.kr, SL.kn, 0, SL.n1⟩

/-- the factor entries from the tuples, the signed class limbs and the weights (scale P), exact in limbs (the sign of each product
is the class center's sign times the weight center's sign), one outward rounding per entry; class T.cls[q] (or off + q when
T.cls is empty) and multiplier T.gmul[q] (or 1 when empty) -/
def assembleF (T : Tup) (S : Struct) (off : Nat) (wlo whi : Array Int) : Fac := Id.run do
  let nl := wlo.size
  let mut w1 : Array Nat := Array.mkEmpty nl
  let mut w0 : Array Nat := Array.mkEmpty nl
  let mut wn : Array Bool := Array.mkEmpty nl
  let mut wa : Array Nat := Array.mkEmpty nl
  let mut wr : Array Nat := Array.mkEmpty nl
  for l in [0:nl] do
    let cc := fdiv (wlo[l]! + whi[l]!) 2
    let a := cc.natAbs
    w1 := w1.push (a / B26)
    w0 := w0.push (a % B26)
    wn := wn.push (decide (cc < 0))
    wa := wa.push a
    wr := wr.push (whi[l]! - cc).toNat
  let hasC := T.cls.size > 0
  let hasG := T.gmul.size > 0
  let ne := T.indices.size
  let mut dlo : Array Int := Array.mkEmpty ne
  let mut dhi : Array Int := Array.mkEmpty ne
  for e in [0:ne] do
    let mut p2 : Nat := 0
    let mut p1 : Nat := 0
    let mut p0 : Nat := 0
    let mut n2 : Nat := 0
    let mut n1 : Nat := 0
    let mut n0 : Nat := 0
    let mut R : Nat := 0
    for q in [T.tptr[e]!:T.tptr[e + 1]!] do
      let g := if hasG then T.gmul[q]! else 1
      let ci := if hasC then T.cls[q]! else off + q
      let l := T.lab[q]!
      let a1 := S.k1[ci]!
      let a0 := S.k0[ci]!
      let b1 := w1[l]!
      let b0 := w0[l]!
      let q2 := g * (a1 * b1)
      let q1 := g * (a1 * b0 + a0 * b1)
      let q0 := g * (a0 * b0)
      if S.kn[ci]! != wn[l]! then
        n2 := n2 + q2
        n1 := n1 + q1
        n0 := n0 + q0
      else
        p2 := p2 + q2
        p1 := p1 + q1
        p0 := p0 + q0
      R := R + g * ((a1 * B26 + a0) * wr[l]! + S.kr[ci]! * (wa[l]! + wr[l]!))
    let C : Int := ((p2 * B52 + p1 * B26 + p0 : Nat) : Int) - ((n2 * B52 + n1 * B26 + n0 : Nat) : Int)
    dlo := dlo.push (fdP (C - (R : Int)))
    dhi := dhi.push (cdP (C + (R : Int)))
  return ⟨T.nr, T.indptr, T.indices, dlo, dhi⟩

/-! ## Operator families (mfops.OpSet): plain (f = 0) and inserted (f = 1) weights, left D with the factor 1/lambda1 -/
structure OpFam where
  Dr : Array IVec
  Dl : Array IVec
  A1 : Array (Array Fac)
  A2 : Array (Array Fac)
  A1M : Array (Array FacM)
  A2M : Array (Array FacM)
  /-- N = 3: A1 carries the bottom bond (T_Y inserts in A1, T_X in A2) -/
  swap : Bool
deriving Inhabited

inductive Kind where
  | S | TX | TY | TXY
deriving BEq, Inhabited

def Kind.f1 : Kind → Nat
  | .S => 0 | .TX => 1 | .TY => 0 | .TXY => 1
def Kind.f2 : Kind → Nat
  | .S => 0 | .TX => 0 | .TY => 1 | .TXY => 1

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * fact k

/-- X^(n) x for X in `kinds` and n in `orders` (multinomial over D A2 A1 D, the A1 products shared between kinds);
returns the outputs [kind][order] and the number of factor products -/
def applyK (F : OpFam) (x : IVec) (kinds : Array Kind) (orders : Array Nat) : Array (Array IVec) × Nat := Id.run do
  let m := orders.foldl max 0
  let m1 := m + 1
  let mut dx : Array (Option IVec) := Array.replicate m1 none
  let mut ys : Array (Option IVec) := Array.replicate (2 * m1 * m1) none
  let mut np := 0
  let mut out : Array (Array IVec) := #[]
  for kd in kinds do
    let f1 := if F.swap then kd.f2 else kd.f1
    let f2 := if F.swap then kd.f1 else kd.f2
    let mut zs : Array (Option IVec) := Array.replicate (m1 * m1 * m1) none
    let mut outk : Array IVec := #[]
    for nn in orders do
      let mut acc : Option IVec := none
      for i in [0:nn + 1] do
        for j in [0:nn + 1 - i] do
          for k in [0:nn + 1 - i - j] do
            let l := nn - i - j - k
            let zi := (j * m1 + k) * m1 + l
            if zs[zi]!.isNone then
              let yi := (f1 * m1 + k) * m1 + l
              if ys[yi]!.isNone then
                if dx[l]!.isNone then
                  dx := dx.set! l (some (dmul F.Dr[l]! x))
                ys := ys.set! yi (some (matvecM F.A1M[f1]![k]! dx[l]!.get!))
                np := np + 1
              zs := zs.set! zi (some (matvecM F.A2M[f2]![j]! ys[yi]!.get!))
              np := np + 1
            let coef := fact nn / (fact i * fact j * fact k * fact l)
            let t0 := dmul F.Dl[i]! zs[zi]!.get!
            let term := if coef == 1 then t0 else t0.smulN coef
            acc := some (match acc with | none => term | some a => a.add term)
      outk := outk.push acc.get!
    out := out.push outk
  return (out, np)

/-! ## Vector Taylor models of order 2 (certint6.VT) -/
structure VT where
  c0 : IVec
  c1 : IVec
  c2 : IVec
  R : IVec
deriving Inhabited

def VT.add (a b : VT) : VT := ⟨a.c0.add b.c0, a.c1.add b.c1, a.c2.add b.c2, a.R.add b.R⟩
def VT.sub (a b : VT) : VT := ⟨a.c0.sub b.c0, a.c1.sub b.c1, a.c2.sub b.c2, a.R.sub b.R⟩
def VT.perm (a : VT) (p : Array Nat) : VT := ⟨a.c0.perm p, a.c1.perm p, a.c2.perm p, a.R.perm p⟩

def vprange (c : Ctx) (v : VT) : IVec :=
  let rad := zipI (fun x y => cdQ (x * c.h + y * c.H2)) v.c1.absMax v.c2.absMax
  ⟨zipI (· - ·) v.c0.lo rad, zipI (· + ·) v.c0.hi rad⟩

def vrange (c : Ctx) (v : VT) : IVec :=
  let p := vprange c v
  let r := v.R.absMax.map (fun x => cdQ (x * c.H3))
  ⟨zipI (· - ·) p.lo r, zipI (· + ·) p.hi r⟩

def vsmul (c : Ctx) (s : TM) (v : VT) : VT :=
  let c0 := bscale s.a0 v.c0
  let c1 := (bscale s.a0 v.c1).add (bscale s.a1 v.c0)
  let c2 := ((bscale s.a0 v.c2).add (bscale s.a1 v.c1)).add (bscale s.a2 v.c0)
  let R0 := ((bscale s.a1 v.c2).add (bscale s.a2 v.c1)).add ((bscale (s.a2 * c.T) v.c2).add (bscale s.R (vrange c v)))
  let R := if v.R.isZero then R0 else R0.add (bscale (TM.prange c s) v.R)
  ⟨c0, c1, c2, R⟩

/-- diagonal Taylor model (d0, d1, d2, d3, prange) times a vector Taylor model (certint6.vt_dm) -/
structure DTM where
  d0 : IVec
  d1 : IVec
  d2 : IVec
  d3 : IVec
  dpr : IVec
deriving Inhabited

def vdm (c : Ctx) (D : DTM) (v : VT) : VT :=
  let c0 := dmul D.d0 v.c0
  let c1 := (dmul D.d0 v.c1).add (dmul D.d1 v.c0)
  let c2 := ((dmul D.d0 v.c2).add (dmul D.d1 v.c1)).add (dmul D.d2 v.c0)
  let R0 := ((dmul D.d1 v.c2).add (dmul D.d2 v.c1)).add ((tballP c.h (dmul D.d2 v.c2)).add (dmul D.d3 (vrange c v)))
  let R := if v.R.isZero then R0 else R0.add (dmul D.dpr v.R)
  ⟨c0, c1, c2, R⟩

def vdot (c : Ctx) (u v : VT) : TM :=
  let a0 := mdot u.c0 v.c0
  let a1 := mdot u.c0 v.c1 + mdot u.c1 v.c0
  let a2 := mdot u.c0 v.c2 + mdot u.c1 v.c1 + mdot u.c2 v.c0
  let R0 := mdot u.c1 v.c2 + mdot u.c2 v.c1 + c.T * mdot u.c2 v.c2
  let R1 := if u.R.isZero then SI.zero else mdot u.R (vrange c v)
  let R2 := if v.R.isZero then SI.zero else mdot (vprange c u) v.R
  ⟨a0, a1, a2, R0 + R1 + R2⟩

def vnorm (c : Ctx) (v : VT) : Int := (SI.sqrt (SI.pt (max (TM.upper c (vdot c v v)) 0))).hi

/-- X~(t) v(t) for the kinds (certint6.vt_mv): point orders 0-2 on each coefficient, the order-3 interval operator on the
polynomial range (/6), the order-0 interval operator on the remainder -/
def vtmv (c : Ctx) (PT BL : OpFam) (kinds : Array Kind) (v : VT) : Array VT × Nat :=
  let (a0, n0) := applyK PT v.c0 kinds #[0, 1, 2]
  let (a1, n1) := applyK PT v.c1 kinds #[0, 1, 2]
  let (a2, n2) := applyK PT v.c2 kinds #[0, 1, 2]
  let (a3, n3) := applyK BL (vprange c v) kinds #[3]
  let hasR := !v.R.isZero
  let (aR, nR) := if hasR then applyK BL v.R kinds #[0] else (#[], 0)
  let outs := (Array.range kinds.size).map (fun q =>
    let A0 := a0[q]!
    let A1 := a1[q]!
    let A2 := a2[q]!
    let h0 := IVec.divN 2 A0[2]!
    let h1 := IVec.divN 2 A1[2]!
    let h2 := IVec.divN 2 A2[2]!
    let R0 := ((A2[1]!.add h1).add (tballP c.h h2)).add (IVec.divN 6 a3[q]![0]!)
    let R := if hasR then R0.add aR[q]![0]! else R0
    (⟨A0[0]!, A1[0]!.add A0[1]!, (A2[0]!.add A1[1]!).add h0, R⟩ : VT))
  (outs, n0 + n1 + n2 + n3 + nR)

/-! ## Bessel tables (certlib3.bessel_derivs: Riccati derivatives, monotone hulls over [jlo, jhi]) -/
structure BTab where
  k : Array SI
  W : Array SI
  r : Array SI
  r1 : Array SI
  r2 : Array SI
  r3 : Array SI
deriving Inhabited

/-- model 4: data I_nu (nu = l + 1 at index l + 1), k_l = 2 I_{l+1}(J)/J, W_l = (l + 1) k_l; model 3: data i_l(J) at index l,
k_l = W_l = i_l, u = i_{l+1}/i_l = I_{nu+1}/I_nu with nu = l + 1/2 (c1 = 2 nu + 1 = 2l + 2, c2 = 2 nu + 2 = 2l + 3) -/
def besselTab (model : Nat) (jlo jhi : Int) (Il Ih : Array SI) (nmax : Nat) : BTab := Id.run do
  let x := SI.inv ⟨jlo, jhi⟩
  let Jl := SI.pt jlo
  let Jh := SI.pt jhi
  let mut t : BTab := ⟨#[], #[], #[], #[], #[], #[]⟩
  for l in [0:nmax + 1] do
    let nu := if model == 3 then l else l + 1
    let k := if model == 3 then SI.hull Il[nu]! Ih[nu]! else SI.hull ((2 : SI) * Il[nu]! / Jl) ((2 : SI) * Ih[nu]! / Jh)
    let u := SI.hull (Il[nu + 1]! / Il[nu]!) (Ih[nu + 1]! / Ih[nu]!)
    let w := SI.hull (Il[nu + 1]! / Il[nu]! / Jl) (Ih[nu + 1]! / Ih[nu]! / Jh)
    let c1 : SI := SI.ofInt (if model == 3 then 2 * l + 2 else 2 * nu + 1)
    let c2 : SI := SI.ofInt (if model == 3 then 2 * l + 3 else 2 * nu + 2)
    let u1 := 1 - c1 * w - u * u
    let w1 := (1 - c2 * w - u * u) * x
    let u2 := -(c1 * w1) - (2 : SI) * u * u1
    let w2 := (u2 - (2 : SI) * w1) * x
    let u3 := -(c1 * w2) - (2 : SI) * u1 * u1 - (2 : SI) * u * u2
    let li : SI := SI.ofInt l
    t := { t with k := t.k.push k, W := t.W.push (if model == 3 then k else SI.ofInt (l + 1) * k), r := t.r.push (li * x + u),
                  r1 := t.r1.push (-(li * x * x) + u1), r2 := t.r2.push ((2 : SI) * li * x * x * x + u2),
                  r3 := t.r3.push (-((6 : SI) * li * x * x * x * x) + u3) }
  return t

/-! ## States (t, h, bb) admissible, labels ≤ L, in the order of the structure data -/
def admB (a b c : Nat) : Bool := (a + b + c) % 2 == 0 && (if a ≥ b then a - b else b - a) ≤ c && c ≤ a + b

structure States where
  t : Array Nat
  h : Array Nat
  b : Array Nat
  flip : Array Nat
deriving Inhabited

def statesOf (SL : G2Num.StripS.StructL) : States := Id.run do
  let n := SL.L + 1
  let mut idx : Array Nat := Array.replicate (n * n * n) 0
  for s in [0:SL.ts.size] do
    idx := idx.set! ((SL.ts[s]! * n + SL.hs[s]!) * n + SL.bs[s]!) s
  let fl := (Array.range SL.ts.size).map (fun s => idx[(SL.bs[s]! * n + SL.hs[s]!) * n + SL.ts[s]!]!)
  return ⟨SL.ts, SL.hs, SL.bs, fl⟩

def statesOf3 (SL : G2Num.StripS3.StructL3) : States := Id.run do
  let n := SL.L + 1
  let mut idx : Array Nat := Array.replicate (n * n * n) 0
  for s in [0:SL.ts.size] do
    idx := idx.set! ((SL.ts[s]! * n + SL.hs[s]!) * n + SL.bs[s]!) s
  let fl := (Array.range SL.ts.size).map (fun s => idx[(SL.bs[s]! * n + SL.hs[s]!) * n + SL.ts[s]!]!)
  return ⟨SL.ts, SL.hs, SL.bs, fl⟩

/-! ## The families of the shifted, scaled operator X(J) e^{-kap (J - J0)}/lambda1 (mfops.wfamilies, OpSet) -/
def binom : Array (Array Int) := #[#[1], #[1, 1], #[1, 2, 1], #[1, 3, 3, 1]]

def wfam (W r r1 r2 r3 s : SI) : Array SI × Array SI :=
  let rho := r - s
  let ps : Array SI := #[1, rho, rho * rho + r1, rho * rho * rho + SI.smulN 3 (rho * r1) + r2]
  let rd : Array SI := #[r, r1, r2, r3]
  let plain := ps.map (fun p => W * p)
  let ins := (Array.range 4).map (fun k =>
    W * ((Array.range (k + 1)).foldl (fun acc j => acc + SI.smulN binom[k]![j]! (ps[j]! * rd[k - j]!)) SI.zero))
  (plain, ins)

def buildOp (S : Struct) (swap : Bool) (fams : Array (Array SI × Array SI)) (ord : Nat) (Dr Dl : Array IVec) : OpFam :=
  let fac (T : Tup) (off f k : Nat) : Fac :=
    let ws := fams.map (fun pr => (if f == 0 then pr.1 else pr.2)[k]!)
    assembleF T S off (ws.map toPlo) (ws.map toPhi)
  let A1 := #[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => fac S.t1 S.off1 f k))
  let A2 := #[0, 1].map (fun f => (Array.range (ord + 1)).map (fun k => fac S.t2 S.off2 f k))
  ⟨Dr, Dl, A1, A2, A1.map (·.map toFacM), A2.map (·.map toFacM), swap⟩

/-- point operators at J0, orders 0-2 -/
def buildPT (cf : Cfg) (S : Struct) (st : States) (B0 : BTab) (kap linv : SI) (swap : Bool) : OpFam :=
  let sW := kap.divN 5
  let fams := (Array.range (cf.LV + 1)).map (fun l => wfam B0.W[l]! B0.r[l]! B0.r1[l]! B0.r2[l]! B0.r3[l]! sW)
  let s3 := (SI.smulN 3 kap).divN 10
  let ds := (Array.range st.t.size).map (fun s =>
    let t := st.t[s]!
    let h := st.h[s]!
    let b := st.b[s]!
    let D0 := SI.sqrt (B0.W[t]! * B0.W[h]! * B0.W[b]!)
    let a := (B0.r[t]! + B0.r[h]! + B0.r[b]!).divN 2 - s3
    let a1 := (B0.r1[t]! + B0.r1[h]! + B0.r1[b]!).divN 2
    #[D0, D0 * a, D0 * (a * a + a1)])
  let Dr := (Array.range 3).map (fun i => ivecOfSI (ds.map (fun d => d[i]!)))
  let Dl := (Array.range 3).map (fun i => ivecOfSI (ds.map (fun d => d[i]! * linv)))
  buildOp S swap fams 2 Dr Dl

/-- tight interval operators over I, orders 0-3 (mean-value boxes of the shifted factors) -/
def buildBL (cf : Cfg) (S : Struct) (st : States) (c : Ctx) (B0 BI : BTab) (kap linv : SI) (swap : Bool) : OpFam :=
  let sW := kap.divN 5
  let fams := (Array.range (cf.LV + 1)).map (fun l =>
    let m := SI.mag (BI.r[l]! - sW)
    let Wt := B0.W[l]! * expI (SI.sym (cdQ (c.h * m)))
    wfam Wt BI.r[l]! BI.r1[l]! BI.r2[l]! BI.r3[l]! sW)
  let s3 := (SI.smulN 3 kap).divN 10
  let ds := (Array.range st.t.size).map (fun s =>
    let t := st.t[s]!
    let h := st.h[s]!
    let b := st.b[s]!
    let P0 := SI.sqrt (B0.W[t]! * B0.W[h]! * B0.W[b]!)
    let a := (BI.r[t]! + BI.r[h]! + BI.r[b]!).divN 2 - s3
    let D0 := P0 * expI (SI.sym (cdQ (c.h * SI.mag a)))
    let a1 := (BI.r1[t]! + BI.r1[h]! + BI.r1[b]!).divN 2
    let a2 := (BI.r2[t]! + BI.r2[h]! + BI.r2[b]!).divN 2
    #[D0, D0 * a, D0 * (a * a + a1), D0 * (a * a * a + SI.smulN 3 (a * a1) + a2)])
  let Dr := (Array.range 4).map (fun i => ivecOfSI (ds.map (fun d => d[i]!)))
  let Dl := (Array.range 4).map (fun i => ivecOfSI (ds.map (fun d => d[i]! * linv)))
  buildOp S swap fams 3 Dr Dl

/-! ## Truncation constants, op mode (certint6.trunc_consts, op branch = the certified run's constants with geometric tails) -/
structure TC where
  ok : Bool
  epsV : Int
  dTX : Int
  dTXY : Int
  tauInf : Int
  cQ : Int
  Qb : Int
  RQb : Int
  rL1 : Int
  rQ : Int
  qr5 : Int
deriving Inhabited

def gtail (terms : Array SI) (q : SI) : SI × Bool :=
  let s := terms.foldl (· + ·) SI.zero
  (s + terms[terms.size - 1]! * q / (SI.one - q), decide (q.hi < SQ))

def region (X Y Z : SI × SI) : SI :=
  X.2 * (Y.1 + Y.2) * (Z.1 + Z.2) + X.1 * Y.2 * (Z.1 + Z.2) + X.1 * Y.1 * Z.2

/-- model 3 (truncConstsOp3; o3cert2's point_fast with AE = L + 20 and the geometric remainders of core 5c's model-3 branch).
ks: k_l = i_l at the top of the interval (l <= AE + 1, the data at index l); BI: the Bessel table over the interval; Ja = J0 + h,
Jl = J0 - h. Ratio bounds beyond AE: i_{a+1}/i_a <= Ja/(2AE + 2) = kr (Amos, nu = a + 1/2), (2a + 3)/(2a + 1) <= m2,
(a + 1)/a <= rq1, rr(a + 1)/rr(a) <= rq = rq1^2. -/
def truncConstsOp3 (cf : Cfg) (ks : Array SI) (BI : BTab) (Ja Jl : SI) : TC := Id.run do
  let L := cf.LL
  let AE := cf.AE
  let k0 := ks[0]!
  let kr := Ja / SI.ofInt (2 * AE + 2)
  let m2 := SI.ofInt (2 * AE + 3) / SI.ofInt (2 * AE + 1)
  let rq1 := SI.ofInt (AE + 1) / SI.ofInt AE
  let rq := rq1 * rq1
  let rr (l : Nat) : SI := let v := SI.ofInt l / Jl + SI.one; v * v
  let tl (wf : Nat → SI) : Array SI := (Array.range (AE - L)).map (fun i => wf (L + 1 + i))
  let sums (wf : Nat → SI) (q : SI) : (SI × SI) × Bool :=
    let lo := (Array.range (L + 1)).foldl (fun acc l => acc + wf l) SI.zero
    let (t, okq) := gtail (tl wf) q
    ((lo, t), okq)
  -- vertical tails t = Σ_{a > L} (2a + 1) i_a and t1 = Σ_{a > L} (2a + 1) i_a (a/J_lo + 1)
  let mlt (a : Nat) : SI := SI.ofInt ((2 * a + 1 : Nat) : Int)
  let (tail, o1) := gtail (tl (fun a => mlt a * ks[a]!)) (m2 * kr)
  let (tail1, o2) := gtail (tl (fun a => mlt a * ks[a]! * (SI.ofInt a / Jl + SI.one))) (m2 * kr * rq1)
  let eJ := expI Ja
  let k03 := k0 * k0 * k0
  let epsV := (k03 * tail * (SI.smulN 2 eJ + tail)).hi
  let d0 := tail * (SI.smulN 2 eJ + tail)
  let d1 := tail1 * (eJ + tail) + eJ * tail
  let d2 := tail1 * (eJ + tail1) + eJ * tail1
  let dTX := (k03 * (d0 + d1)).hi
  let dTXY := (k03 * (d0 + d2)).hi
  -- boundary vector on labels > L (o3cert2): |Qb|^2 <= k0 F_t (2 F_lo + F_t) + k_{L+1} F_lo^2, F = Σ (2l + 1) i_l^3;
  -- |RQb|^2 <= 2 k0 (Fr_t (F_lo + F_t) + Fr_lo F_t) + m_all F_t (2 F_lo + F_t) + 2 k_{L+1} Fr_lo F_lo + m_Q F_lo^2 with
  -- m_all = max_{l <= AE} rr(l) i_l, m_Q = max_{L < l <= AE} rr(l) i_l, and rr(l) i_l decreasing above AE (okm)
  let k3 (l : Nat) : SI := SI.smulN ((2 * l + 1 : Nat) : Int) (ks[l]! * ks[l]! * ks[l]!)
  let (F, o3) := sums k3 (m2 * kr * kr * kr)
  let (Fr, o4) := sums (fun l => rr l * k3 l) (rq * m2 * kr * kr * kr)
  let mAll := (Array.range (AE + 1)).foldl (fun a l => max a (rr l * ks[l]!).hi) 0
  let mQ := (Array.range (AE - L)).foldl (fun a i => max a (rr (L + 1 + i) * ks[L + 1 + i]!).hi) 0
  let kL := ks[L + 1]!
  let Qb := (SI.sqrt (k0 * F.2 * (SI.smulN 2 F.1 + F.2) + kL * F.1 * F.1)).hi
  let RQb := (SI.sqrt (SI.smulN 2 (k0 * (Fr.2 * (F.1 + F.2) + Fr.1 * F.2)) + SI.pt mAll * F.2 * (SI.smulN 2 F.1 + F.2)
    + SI.smulN 2 (kL * Fr.1 * F.1) + SI.pt mQ * F.1 * F.1)).hi
  let vx := (SI.ofInt (AE + 1) + Ja) / SI.ofInt AE
  let okm := decide ((vx * vx * Ja / SI.ofInt (2 * AE + 2)).hi < SQ)
  -- kappa_Q (op) = k_{L+1} k0^2; tau_inf = e^{2J} kappa_Q; c = e^{2J} (k0^3 kappa_Q)^{1/2}
  let kapQ := kL * k0 * k0
  let e2J := expI (SI.smulN 2 Ja)
  let tauInf := (e2J * kapQ).hi
  let cQ := (e2J * SI.sqrt (k03 * kapQ)).hi
  -- r_Q (as core 5c): sup over l > L of r_l (k_l/k_{L+1})^{1/2}, l = L+1..AE explicit, decreasing beyond AE (qr5)
  let rL1 := BI.r[L + 1]!.hi
  let kL1lo := SI.pt BI.k[L + 1]!.lo
  let mut rQ := rL1
  for l in [L + 2:AE + 1] do
    rQ := max rQ (BI.r[l]! * SI.sqrt (BI.k[l]! / kL1lo)).hi
  let v5 := (SI.ofInt (AE + 1) + Ja) / SI.ofInt AE
  let qr5 := v5 * v5 * Ja / SI.ofInt (2 * AE + 2)
  return ⟨o1 && o2 && o3 && o4 && okm && decide (qr5.hi < SQ) && decide (kL1lo.lo > 0), epsV, dTX, dTXY, tauInf, cQ, Qb,
    RQb, rL1, rQ, qr5.hi⟩

/-! ## Dense columns: limb accumulation of A2^(j) A1^(k) e_s (as core 5b's lam5Frob) -/
@[inline] def acc7 (A : Array Nat) (b : Nat) (q2 q1 q0 : Nat) (neg : Bool) (R : Nat) : Array Nat :=
  if neg then
    let A := A.set! (b + 3) (A[b + 3]! + q2)
    let A := A.set! (b + 4) (A[b + 4]! + q1)
    let A := A.set! (b + 5) (A[b + 5]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)
  else
    let A := A.set! b (A[b]! + q2)
    let A := A.set! (b + 1) (A[b + 1]! + q1)
    let A := A.set! (b + 2) (A[b + 2]! + q0)
    A.set! (b + 6) (A[b + 6]! + R)

def sliceV (v : IVec) (a b : Nat) : IVec := ⟨v.lo.extract a b, v.hi.extract a b⟩

/-! ## lambda_5 over I (the certified run: min-max on the complement of the frame) with rank-m Eckart-Young point enclosures
For unit x with Φ^T x = 0 (Φ = the frame p_1..p_4 at J0): Qc x = x for Qc = I - Φ Φ^T (any Φ), so x^T T1 x = x^T (Qc T1 Qc) x;
x^T T0 x ≤ max(λ5(T0), 0) + max(λ1(T0), 0) Σ_k sin²∠(p_k, φ_k); |x^T (T2 + t R3(t)) x| ≤ max_r Σ_s (|T2|_rs + h |R3|_rs), R3(t) in
the hull of S~^(3)/6 over I; Courant-Fischer on the subspace Φ^⊥ (dimension ≥ n - 4) gives λ5(S~(t)). The dense symmetric half of
T0 and T1 (rows r ≥ s of column s) uses the limb products of core 5b's lam5Frob (orders 0, 1 only). -/
structure PointRes where
  ok : Bool
  stage : String
  lam5 : Int
  eQ : Int
  fQ : Int
  q1 : Int
  t2 : Int
  enc1 : Int
  enc5 : Int
  th0 : Array Int
  np : Nat
deriving Inhabited

/-- the distance from x to the interval [lo, hi] (0 inside) -/
def distI (x lo hi : Int) : Int := max (max (lo - x) (x - hi)) 0

/-- the exact multiple a [lo, hi] of an interval -/
@[inline] def mulE (a lo hi : Int) : Int × Int := if 0 ≤ a then (a * lo, a * hi) else (a * hi, a * lo)

/-- Phi: the frame vectors p_k at J0 (scale P); V: the m Eckart-Young vectors (scale P); Lam: their values (scale Q);
mu, r0, den0 (scale Q): the shift mu_k of the frame residual, an upper bound of |T0 p_k - mu_k p_k| and |p_k|^2 -/
def pointMinMax (cf : Cfg) (c : Ctx) (PT BL : OpFam) (Phi : Array (Array Int)) (V : Array (Array Int)) (Lam : Array Int)
    (mu r0 den0 : Array Int) : PointRes := Id.run do
  let n := cf.nS
  let m := V.size
  let fail (st : String) : PointRes :=
    { ok := false, stage := st, lam5 := 0, eQ := 0, fQ := 0, q1 := 0, t2 := 0, enc1 := 0, enc5 := 0, th0 := #[], np := 0 }
  if !(m ≥ 4 && Lam.size == m && V.all (·.size == n) && Phi.size == 4 && Phi.all (·.size == n) && mu.size == 4 &&
      r0.size == 4 && den0.size == 4) then
    return fail "point data shape"
  if !(decide (Lam[m - 1]! > 0) && (Array.range (m - 1)).all (fun i => decide (Lam[i]! ≥ Lam[i + 1]!))) then
    return fail "point data order"
  let mut np : Nat := 0
  -- Gram deviation f = ‖V V^T - I‖_F (exact Gram matrix, scale Q)
  let Vv := V.map IVec.ofPoint
  let mut f2 : Nat := 0
  let mut G : Array (Array Int) := #[]
  for k in [0:m] do
    let mut row : Array Int := #[]
    for l in [0:m] do
      let g := (mdot Vv[k]! Vv[l]!).lo
      row := row.push g
      let d := if k == l then g - SQ else g
      f2 := f2 + d.natAbs * d.natAbs
    G := G.push row
  let fQ : Int := (ceilSqrt f2 : Int)
  if !(2 * fQ < SQ) then return fail "point Gram deviation"
  -- Σ_k Λ_k <v_k, T0 v_k> (lower bound) and Σ_{k,l} Λ_k Λ_l G_kl² (upper bound), scale Q
  let mut trLo : Int := 0
  for k in [0:m] do
    let (ys, n1) := applyK PT Vv[k]! #[.S] #[0]
    np := np + n1
    trLo := trLo + (SI.pt Lam[k]! * mdot Vv[k]! ys[0]![0]!).lo
  let mut ggUp : Int := 0
  for k in [0:m] do
    for l in [0:m] do
      ggUp := ggUp + (SI.pt Lam[k]! * SI.pt Lam[l]! * SI.pt G[k]![l]! * SI.pt G[k]![l]!).hi
  -- B = T1 Φ (interval vectors, scale P) and C = Φ^T B (rounded to scale P)
  let Phv := Phi.map IVec.ofPoint
  let mut B : Array IVec := #[]
  for k in [0:4] do
    let (ys, n1) := applyK PT Phv[k]! #[.S] #[1]
    np := np + n1
    B := B.push ys[0]![0]!
  let Cm : Array (Array (Int × Int)) := (Array.range 4).map (fun k => (Array.range 4).map (fun l =>
    let x := mdot Phv[k]! B[l]!
    (toPlo x, toPhi x)))
  -- the dense symmetric half of T0 and T1
  let A1 := (Array.range 2).map (fun k => toFacM (transposeF PT.A1[0]![k]! cf.nS))
  let A2 := (Array.range 2).map (fun j => toFacM (transposeF PT.A2[0]![j]! cf.nH))
  let A10 := A1[0]!
  let JK : Array (Nat × Nat) := #[(0, 0), (1, 0), (0, 1)]
  let mut fro : Nat := 0
  let mut rowAbs : Array Nat := Array.replicate n 0
  for s in [0:n] do
    let len := n - s
    let mut za : Array Nat := Array.replicate (3 * len * 7) 0
    for e1 in [A10.indptr[s]!:A10.indptr[s + 1]!] do
      let g := A10.indices[e1]!
      for e2 in [A2[0]!.indptr[g]!:A2[0]!.indptr[g + 1]!] do
        let r := A2[0]!.indices[e2]!
        if s ≤ r then
          let i0 := r - s
          for q in [0:3] do
            let (j, k) := JK[q]!
            let X := A2[j]!
            let Y := A1[k]!
            let x1 := X.c1[e2]!
            let x0 := X.c0[e2]!
            let y1 := Y.c1[e1]!
            let y0 := Y.c0[e1]!
            za := acc7 za ((q * len + i0) * 7) (x1 * y1) (x1 * y0 + x0 * y1) (x0 * y0) (X.neg[e2]! != Y.neg[e1]!)
              (X.ca[e2]! * Y.r[e1]! + X.r[e2]! * (Y.ca[e1]! + Y.r[e1]!))
    let z (q : Nat) : IVec := Id.run do
      let mut lo : Array Int := Array.mkEmpty len
      let mut hi : Array Int := Array.mkEmpty len
      for i0 in [0:len] do
        let b := (q * len + i0) * 7
        let C : Int := ((za[b]! * B52 + za[b + 1]! * B26 + za[b + 2]! : Nat) : Int) - ((za[b + 3]! * B52 + za[b + 4]! * B26 + za[b + 5]! : Nat) : Int)
        let R : Int := (za[b + 6]! : Int)
        lo := lo.push (fdP (C - R))
        hi := hi.push (cdP (C + R))
      return ⟨lo, hi⟩
    let Y0 := z 0
    let Y1 := (z 1).add (z 2)
    let ds (l : Nat) : Int × Int := (PT.Dr[l]!.lo[s]!, PT.Dr[l]!.hi[s]!)
    let W0 := svP Y0 (ds 0)
    let W1 := (svP Y1 (ds 0)).add (svP Y0 (ds 1))
    let Dl0 := sliceV PT.Dl[0]! s n
    let Dl1 := sliceV PT.Dl[1]! s n
    let T0c := dmul Dl0 W0
    let T1c := (dmul Dl1 W0).add (dmul Dl0 W1)
    -- ‖T0‖_F² (symmetric half), scale 2P
    for i0 in [0:len] do
      let mg := max T0c.lo[i0]!.natAbs T0c.hi[i0]!.natAbs
      fro := fro + (if i0 == 0 then mg * mg else 2 * (mg * mg))
    -- (Qc T1 Qc)_rs = T1_rs - Σ_k (Φ_rk B_sk + B_rk Φ_sk) + Σ_k Φ_rk D_ks, D_ks = Σ_l C_kl Φ_sl (scale P); entries at scale 2P
    let Bs := (Array.range 4).map (fun k => (B[k]!.lo[s]!, B[k]!.hi[s]!))
    let Ps := (Array.range 4).map (fun k => Phi[k]![s]!)
    let Ds := (Array.range 4).map (fun k => Id.run do
      let mut lo : Int := 0
      let mut hi : Int := 0
      for l in [0:4] do
        let (a, b) := mulE Ps[l]! Cm[k]![l]!.1 Cm[k]![l]!.2
        lo := lo + a
        hi := hi + b
      return (fdP lo, cdP hi))
    for i0 in [0:len] do
      let r := s + i0
      let mut lo : Int := T1c.lo[i0]! * SP
      let mut hi : Int := T1c.hi[i0]! * SP
      for k in [0:4] do
        let pr := Phi[k]![r]!
        let (a1, b1) := mulE pr Bs[k]!.1 Bs[k]!.2
        let (a2, b2) := mulE Ps[k]! B[k]!.lo[r]! B[k]!.hi[r]!
        let (a3, b3) := mulE pr Ds[k]!.1 Ds[k]!.2
        lo := lo - b1 - b2 + a3
        hi := hi - a1 - a2 + b3
      let u := max lo.natAbs hi.natAbs
      rowAbs := rowAbs.set! r (rowAbs[r]! + u)
      if i0 > 0 then
        rowAbs := rowAbs.set! s (rowAbs[s]! + u)
  -- row sums of |T2| (point, order 2 / 2) and |T3| (interval over I, order 3 / 6) from the unit box
  let box : IVec := ⟨Array.replicate n (-SP), Array.replicate n SP⟩
  let (o2, n2) := applyK PT box #[.S] #[2]
  let (o3, n3) := applyK BL box #[.S] #[3]
  np := np + n2 + n3
  let rT2 := (IVec.divN 2 o2[0]![0]!).absMax
  let rT3 := (IVec.divN 6 o3[0]![0]!).absMax
  let mut t2P : Int := 0
  for r in [0:n] do
    t2P := max t2P (rT2[r]! + cdQ (rT3[r]! * c.h))
  let t2 := t2P * SQP
  let q1 := ((rowAbs.foldl max 0 : Nat) : Int) * SQ2P
  -- e ≥ ‖T0 - V^T Λ V‖_F = (‖T0‖_F² - 2 Σ_k Λ_k <v_k, T0 v_k> + Σ Λ_k Λ_l G_kl²)^{1/2}, scale Q
  let e2 := (fro : Int) * SQ2P - 2 * trLo + ggUp
  let eQ := (SI.sqrt (SI.pt (max e2 0))).hi
  -- enclosures (scale Q): i < m: Λ_i [1 - f, 1 + f] + [-e, e]; i ≥ m: [-e, e]
  let encLo := Lam.map (fun l => (SI.pt l * (SI.one - SI.pt fQ)).lo - eQ)
  let encHi := Lam.map (fun l => (SI.pt l * (SI.one + SI.pt fQ)).hi + eQ)
  let enc5 := if m ≥ 5 then encHi[4]! else eQ
  let enc1 := encHi[0]!
  -- frame angles at J0: th0_k = |T0 p_k - mu_k p_k| / (d_k |p_k|), d_k = the distance from mu_k to the other enclosures
  let mut th0 : Array Int := #[]
  for k in [0:4] do
    let x := mu[k]!
    let mut dk : Int := if m < n then distI x (-eQ) eQ else SI.BIG
    for j in [0:m] do
      if j != k then
        dk := min dk (distI x encLo[j]! encHi[j]!)
    if !(dk > 0 && den0[k]! > 0) then return fail "point gaps"
    let th := (SI.pt r0[k]! / SI.pt dk / SI.sqrt (SI.pt den0[k]!)).hi
    if !(th < SQ) then return fail "point gaps"
    th0 := th0.push th
  let s2 := th0.foldl (fun a t => a + umul t t) 0
  let lam5 := max enc5 0 + umul (max enc1 0) s2 + umul c.h q1 + umul c.H2 t2
  return { ok := true, stage := "", lam5 := lam5, eQ := eQ, fQ := fQ, q1 := q1, t2 := t2, enc1 := enc1, enc5 := enc5,
           th0 := th0, np := np }

/-! ## Per-interval data and the report -/
structure IvData where
  name : String
  /-- 3: N = 3 (o3cert2: the certified run on the O(3) column map), the only model of this core -/
  model : Nat
  L : Nat
  /-- I: the explicit class positions 0..II+1 (the certified run: 3, 4 or 6) -/
  II : Nat
  j0Num : Nat
  j0Exp : Nat
  hNum : Nat
  hExp : Nat
  kapQ : Int
  linvQ : Int
  cwQ : Int
  kbQ : Int
  iLo : PackedData
  iHi : PackedData
  iMid : PackedData
  frames : PackedData
  /-- rank-m Eckart-Young data at J0: m vectors (scale 2^128, on the admissible states) and their values (scale 2^512) -/
  m : Nat
  vecs : PackedData
  lamv : PackedData

structure Report where
  ok : Bool := false
  stage : String := ""
  nprod : Nat := 0
  info : Array String := #[]
deriving Inhabited

def fmtQ (x : Int) : String := Id.run do
  if x == 0 then return "0"
  let a : Nat := x.natAbs
  let sq : Nat := 2 ^ Q
  let mut e : Int := 0
  if a ≥ sq then
    for _ in [0:400] do
      if a ≥ sq * 10 ^ (e + 1).toNat then e := e + 1 else break
  else
    for _ in [0:400] do
      if a * 10 ^ (-e).toNat < sq then e := e - 1 else break
  let k : Int := 4 - e
  let mant : Nat := if k ≥ 0 then a * 10 ^ k.toNat / sq else a / (sq * 10 ^ (-k).toNat)
  let s := toString mant
  return (if x < 0 then "-" else "") ++ s!"{s.take 1}.{s.drop 1}e{e}"

def fmtA (xs : Array Int) : String := " ".intercalate (xs.map fmtQ).toList

/-- the class data of one class (certint6 `data[name]`) -/
structure CData where
  typ : Nat        -- 0 t, 1 h, 2 bb (horizontal); 3 a, 4 b (vertical)
  pos : Nat
  al : Array TM
  alf : Array TM
  nut : Int
  neps : Int
  q5 : Int
  nutf : Int
  du : Int
  dB : Int
  arep : Option Int
  L1 : VT
  LE : VT
deriving Inhabited

def sideOf (typ : Nat) : Int := match typ with
  | 0 => 1 | 3 => 1 | 2 => -1 | 4 => -1 | _ => 0

def typName (typ : Nat) : String := match typ with
  | 0 => "t" | 1 => "h" | 2 => "bb" | 3 => "a" | _ => "b"

/-! ## The interval check (certint6.interval) -/
def checkInterval (iv : IvData) : Report := Id.run do
  let mut info : Array String := #[]
  let mut np : Nat := 0
  let II := iv.II
  let SL := G2Num.StripS3v.buildStruct3V iv.L iv.L P
  let (cf, st, S) : Cfg × States × Struct := (⟨iv.L, SL.nS, SL.nH⟩, statesOf3 SL, structOf3 SL)
  let swp := iv.model == 3
  let J0 : Int := (iv.j0Num : Int) * ((2 ^ (Q - iv.j0Exp) : Nat) : Int)
  let hq : Int := (iv.hNum : Int) * ((2 ^ (Q - iv.hExp) : Nat) : Int)
  let c := mkCtx hq
  let H : SI := SI.pt hq
  let kap := SI.pt iv.kapQ
  let cw := SI.pt iv.cwQ
  let kb := SI.pt iv.kbQ
  let pairsSI (d : PackedData) : Array SI :=
    let a := unpackI d
    (Array.range (a.size / 2)).map (fun i => (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI))
  let Ilo := pairsSI iv.iLo
  let Ihi := pairsSI iv.iHi
  let Imid := pairsSI iv.iMid
  if !(iv.model == 3 && II ≥ 1) then return { stage := "model", info := info, nprod := 0 }
  if !(Ilo.size ≥ cf.AE + 3 && Ihi.size ≥ cf.AE + 3 && Imid.size ≥ cf.LV + 3 && iv.j0Exp ≤ Q && iv.hExp ≤ Q &&
      (unpackI iv.frames).size == 12 * cf.nS) then
    return { stage := "data size", info := info, nprod := 0 }
  if !(Ilo.all (fun x => decide (x.lo > 0)) && Ihi.all (fun x => decide (x.lo > 0)) && Imid.all (fun x => decide (x.lo > 0)) &&
      decide (J0 - hq > 0)) then
    return { stage := "data not positive", info := info, nprod := 0 }
  let B0 := besselTab iv.model J0 J0 Imid Imid cf.LV
  let B0s : BTab := { B0 with W := B0.W.map (fun x => x * cw) }
  let BI := besselTab iv.model (J0 - hq) (J0 + hq) Ilo Ihi cf.AE
  let Ja := SI.pt (J0 + hq)
  let Jl := SI.pt (J0 - hq)
  let ks := (Array.range (cf.AE + 2)).map (fun l => Ihi[l]!)
  let PT := buildPT cf S st B0s kap SI.one swp
  let BL := buildBL cf S st c B0s BI kap SI.one swp
  -- ---- frame: v_k(t) = p + t w + t^2 w2, Rayleigh TM, residual ----
  let fr := unpackI iv.frames
  let V : Array (Array (Array Int)) := (Array.range 4).map (fun k =>
    (Array.range 3).map (fun b => fr.extract ((3 * k + b) * cf.nS) ((3 * k + b + 1) * cf.nS)))
  let VF : Array VT := V.map (fun vk => ⟨IVec.ofPoint vk[0]!, IVec.ofPoint vk[1]!, IVec.ofPoint vk[2]!, IVec.zero cf.nS⟩)
  let mut rhos : Array TM := #[]
  let mut dens : Array TM := #[]
  let mut rkh : Array Int := #[]
  let mut mus : Array Int := #[]
  let mut r0s : Array Int := #[]
  let mut den0s : Array Int := #[]
  for k in [0:4] do
    let (Svs, n1) := vtmv c PT BL #[.S] VF[k]!
    np := np + n1
    let Sv := Svs[0]!
    let num := vdot c VF[k]! Sv
    let den := vdot c VF[k]! VF[k]!
    if !(TM.rangePos c den) then return { stage := "frame norm range", info := info, nprod := np }
    let rho := TM.mul c num (TM.inv c den)
    let r := Sv.sub (vsmul c (TM.midTM rho) VF[k]!)
    rkh := rkh.push (normUpQ r.c0 + umul c.h (normUpQ r.c1) + umul c.H2 (normUpQ r.c2) + umul c.H3 (normUpQ r.R))
    rhos := rhos.push rho
    dens := dens.push den
    mus := mus.push (TM.mid rho.a0)
    r0s := r0s.push (normUpQ r.c0)
    den0s := den0s.push den.a0.lo
  info := info.push s!"frame: residual bounds rk_h {fmtA rkh}"
  -- ---- lambda_5 over I (the certified run: min-max on the complement of the frame; rank-m Eckart-Young point enclosures) ----
  let vA := unpackI iv.vecs
  let Vm : Array (Array Int) := (Array.range iv.m).map (fun k => vA.extract (k * cf.nS) ((k + 1) * cf.nS))
  let Lam := unpackI iv.lamv
  let pr := pointMinMax cf c PT BL (V.map (·[0]!)) Vm Lam mus r0s den0s
  np := np + pr.np
  if !pr.ok then return { stage := pr.stage, info := info, nprod := np }
  let lam5 := pr.lam5
  info := info.push s!"lam5 over I: {fmtQ lam5} = enc5 {fmtQ pr.enc5} + enc1 {fmtQ pr.enc1} x sum th0^2 (th0 {fmtA pr.th0}) + h |Qc T1 Qc| (|.| <= {fmtQ pr.q1}) + h^2 |T2 + h T3| (|.| <= {fmtQ pr.t2}); point part: m {iv.m}, e {fmtQ pr.eQ}, f {fmtQ pr.fQ}"
  -- ---- gaps ----
  let denlo := dens.map (TM.lower c)
  if denlo.any (· ≤ 0) then return { stage := "frame norms", info := info, nprod := np }
  let sqd := denlo.map (fun d => SI.sqrt (SI.pt d))
  let rr (k : Nat) : Int := (SI.pt rkh[k]! / sqd[k]!).hi
  let sepf (a b : TM) : Int :=
    let d := a - b
    let lo := TM.lower c d
    let hi := TM.upper c d
    if (lo > 0 && hi > 0) || (lo < 0 && hi < 0) then ((min lo.natAbs hi.natAbs : Nat) : Int) else 0
  let mut gaps : Array Int := #[]
  for k in [0:4] do
    let mut g : Int := SI.BIG
    for j in [0:4] do
      if j != k then
        g := min g (sepf rhos[k]! rhos[j]! - rr j)
    g := min g (TM.lower c rhos[k]! - rkh[k]! - lam5)
    gaps := gaps.push g
  let mut disjoint := true
  for k in [0:4] do
    for j in [k + 1:4] do
      disjoint := disjoint && decide (sepf rhos[k]! rhos[j]! > rr k + rr j)
  info := info.push s!"gaps over I {fmtA gaps}; residual intervals disjoint {disjoint}"
  if gaps.any (· ≤ 0) || !disjoint then return { stage := "gaps", info := info, nprod := np }
  -- ---- truncation constants, Schur transfer ----
  let tc := truncConstsOp3 cf ks BI Ja Jl
  if !tc.ok then return { stage := "truncation tail ratios", info := info, nprod := np }
  let eEup := (expPt (cdQ (SI.mag kap * hq))).hi
  let sc : Int := (cw * cw * cw * cw * cw * SI.pt eEup).hi
  let taus := umul tc.tauInf sc
  let epsVs := umul tc.epsV sc
  let dTXs := umul tc.dTX sc
  let dTXYs := umul tc.dTXY sc
  let rlo := rhos.map (TM.lower c)
  if !(rlo.all (· > taus) && lam5 > taus && taus ≥ 0) then return { stage := "lam^S not above tau_inf", info := info, nprod := np }
  let lam1Sup := (SI.pt (TM.upper c rhos[0]!) + SI.pt rkh[0]! * SI.pt rkh[0]! / SI.pt gaps[0]! / SI.pt denlo[0]!).hi
  let cQs := min (umul tc.cQ sc) (SI.sqrt (SI.pt (lam1Sup + epsVs) * SI.pt taus)).hi
  let cQ2 := SI.pt cQs * SI.pt cQs
  let lamT := (Array.range 4).map (fun k =>
    let kt := SI.pt rkh[k]! * SI.pt rkh[k]! / SI.pt gaps[k]! / SI.pt denlo[k]!
    let tr := SI.pt epsVs + cQ2 / (SI.pt rlo[k]! - SI.pt taus)
    TM.addball rhos[k]! (kt + tr).hi)
  let lam5full := max (SI.pt lam5 + SI.pt epsVs + cQ2 / (SI.pt lam5 - SI.pt taus)).hi taus
  let convLo := TM.lower c (lamT[1]! + lamT[3]! - TM.smulN 2 lamT[2]!)
  let llo := lamT.map (TM.lower c)
  let lhi := lamT.map (TM.upper c)
  if !(llo.all (· > taus)) then return { stage := "lamT not above tau_inf", info := info, nprod := np }
  let orderOk := decide (TM.lower c (lamT[0]! - lamT[1]!) > 0) && decide (TM.lower c (lamT[1]! - lamT[2]!) > 0) &&
    decide (TM.lower c (lamT[2]! - lamT[3]!) > 0) && decide (llo[3]! > lam5full)
  -- ---- frame normalization, Gram deviation, CT leak of the frame vectors ----
  let nrm2 := dens.map (TM.invsqrt c)
  let mut ef2 : Int := 0
  for k in [0:4] do
    for l in [0:4] do
      let g0 := TM.mul c (TM.mul c (vdot c VF[k]! VF[l]!) nrm2[k]!) nrm2[l]!
      let g := if k == l then g0 - TM.ofSI 1 else g0
      let mg : Int := ((max (TM.lower c g).natAbs (TM.upper c g).natAbs : Nat) : Int)
      ef2 := ef2 + umul mg mg
  let ef := (SI.sqrt (SI.pt ef2)).hi
  let vln := (Array.range 4).map (fun l => vsmul c nrm2[l]! VF[l]!)
  -- ---- rotation bounds (Davis-Kahan + truncation), block angle ----
  let thDK := (Array.range 4).map (fun k => (SI.pt rkh[k]! / SI.pt gaps[k]! / sqd[k]!).hi)
  let schur := (Array.range 4).map (fun k => ((SI.pt epsVs + cQ2 / (SI.pt llo[k]! - SI.pt taus)) / SI.pt gaps[k]!).hi)
  let thTr := (Array.range 4).map (fun k => (SI.pt cQs / (SI.pt llo[k]! - SI.pt taus) + SI.pt schur[k]!).hi)
  let theta := (Array.range 4).map (fun k => thDK[k]! + thTr[k]!)
  let resB := (SI.sqrt (SI.pt ((Array.range 3).foldl (fun a i => a + umul (rr (i + 1)) (rr (i + 1))) 0))).hi
  let deltaB := min (TM.lower c (lamT[0]! - lamT[1]!)) (llo[3]! - lam5full) - 2 * resB
  info := info.push s!"(C1) ordering over I: {orderOk}; (C2) min (lam2+lam4-2lam3)/lam1 >= {fmtQ (SI.pt convLo / SI.pt lhi[0]!).lo} (scaled lam1 in [{fmtQ llo[0]!}, {fmtQ lhi[0]!}]); lam5/lam1 <= {fmtQ (SI.pt lam5full / SI.pt llo[0]!).hi}; lam2/lam1 <= {fmtQ (SI.pt lhi[1]! / SI.pt llo[0]!).hi}"
  info := info.push s!"theta {fmtA theta}; th_tr {fmtA thTr}; frame Gram dev {fmtQ ef}; tau_inf (scaled) {fmtQ taus}; c used {fmtQ cQs}; eps_v (scaled) {fmtQ epsVs}, dTX {fmtQ dTXs}, dTXY {fmtQ dTXYs}"
  if deltaB ≤ 0 then return { stage := "block separation", info := info, nprod := np }
  if !(2 * ef < SQ) then return { stage := "frame Gram deviation", info := info, nprod := np }
  let s1ef := SI.sqrt (SI.one - SI.pt ef)
  let thBDK := (SI.pt resB / s1ef / SI.pt deltaB).hi
  let schurB := ((SI.pt epsVs + cQ2 / (SI.pt llo[3]! - SI.pt taus)) / SI.pt deltaB).hi
  let thBtr := (SI.pt cQs / (SI.pt llo[3]! - SI.pt taus) + SI.pt schurB).hi
  let r21 := (SI.pt lhi[1]! / SI.pt llo[0]!).hi
  let r51_4 := (SI.pt lam5full / SI.pt llo[3]!).hi
  let r51_3 := (SI.pt lam5full / SI.pt llo[2]!).hi
  let x22_4 := (SI.pt lhi[1]! * SI.pt lhi[1]! / SI.pt llo[0]! / SI.pt llo[3]!).hi
  let x22_3 := (SI.pt lhi[1]! * SI.pt lhi[1]! / SI.pt llo[0]! / SI.pt llo[2]!).hi
  -- ---- diagonal Taylor models of r per row (dtm), sharpened sup |r| over I (shp3) ----
  let mkDT (lab : Array Nat) : DTM :=
    let d0 := ivecOfSI (lab.map (fun l => B0.r[l]!))
    let d1 := ivecOfSI (lab.map (fun l => B0.r1[l]!))
    let d2 := ivecOfSI (lab.map (fun l => B0.r2[l]!.divN 2))
    let d3 := ivecOfSI (lab.map (fun l => BI.r3[l]!.divN 6))
    let rad := zipI (fun x y => cdQ (x * hq + y * c.H2)) d1.absMax d2.absMax
    ⟨d0, d1, d2, d3, ⟨zipI (· - ·) d0.lo rad, zipI (· + ·) d0.hi rad⟩⟩
  let rt : Array DTM := #[mkDT st.t, mkDT st.h, mkDT st.b]
  let rmax : Int := (Array.range (cf.LL + 1)).foldl (fun a l =>
    max a (SI.magI B0.r[l]! + H * (SI.magI B0.r1[l]! + H * (SI.magI B0.r2[l]! + H * SI.magI BI.r3[l]!))).hi) 0
  -- ---- shifted boundary vector b~ = b e^{-kb t} ----
  let swl := (Array.range (cf.LL + 1)).map (fun l => SI.sqrt B0.W[l]!)
  let Fg3 := G2Num.SixJ.factTable (3 * cf.LL + 2)
  let gS (x y z : Nat) : SI := if iv.model == 3 then (let g := G2Num.SixJ.gFacP Fg3 Q x y z; ⟨g.1, g.2⟩) else SI.one
  let rbm (x : Array SI) (s : Nat) : SI := (SI.smulN 3 x[st.t[s]!]! + x[st.h[s]!]! + SI.smulN 3 x[st.b[s]!]!).divN 2
  let bvals := (Array.range cf.nS).map (fun s =>
    let t := st.t[s]!
    let b := st.b[s]!
    let b0 := swl[t]! * swl[st.h[s]!]! * swl[b]! * B0.k[t]! * B0.k[b]! * gS t st.h[s]! b
    let rr0 := rbm B0.r s - kb
    let rb1 := rbm B0.r1 s
    let rrI := rbm BI.r s - kb
    let rb1I := rbm BI.r1 s
    let rb2I := rbm BI.r2 s
    let eh := cdQ (hq * SI.mag rrI)
    let bIt : SI := ⟨(SI.pt b0.lo * expPt (-eh)).lo, (SI.pt b0.hi * expPt eh).hi⟩
    let b3 := bIt * (rrI * rrI * rrI + SI.smulN 3 (rrI * rb1I) + rb2I)
    #[b0, b0 * rr0, (b0 * (rr0 * rr0 + rb1)).divN 2, b3.divN 6])
  let bvt : VT := ⟨ivecOfSI (bvals.map (·[0]!)), ivecOfSI (bvals.map (·[1]!)), ivecOfSI (bvals.map (·[2]!)), ivecOfSI (bvals.map (·[3]!))⟩
  -- ---- class iteration x_{i+1} = q_{i+1} S~ x_i, with the four kinds ----
  let sq0 := TM.sqrt c dens[0]!
  let phi0 := vsmul c nrm2[0]! VF[0]!
  let qpoly (nn : TM) : Option TM :=
    if !(TM.rangeNZ c nn) then none else
    let iv' := TM.inv c nn
    let q : TM := ⟨SI.pt (TM.mid iv'.a0), SI.pt (TM.mid iv'.a1), SI.pt (TM.mid iv'.a2), SI.zero⟩
    if TM.lower c q > 0 then some q else none
  let kinds4 : Array Kind := #[.S, .TX, .TY, .TXY]
  let some q0 := qpoly (vdot c phi0 bvt) | return { stage := "rescaling polynomial", info := info, nprod := np }
  let mut xs : Array VT := #[vsmul c q0 bvt]
  let mut qst : Array TM := #[TM.ofSI 0]
  let mut nst : Array TM := #[TM.ofSI 0]
  let mut MV : Array (Array VT) := #[]
  for i in [0:II + 1] do
    let (res, n1) := vtmv c PT BL kinds4 xs[i]!
    np := np + n1
    MV := MV.push res
    let y := res[0]!
    let pd := vdot c phi0 y
    let some qj := qpoly pd | return { stage := "rescaling polynomial", info := info, nprod := np }
    qst := qst.push qj
    if !(TM.rangeNZ c (vdot c phi0 xs[i]!)) then return { stage := "rescaling denominator", info := info, nprod := np }
    nst := nst.push (TM.mul c pd (TM.inv c (vdot c phi0 xs[i]!)))
    xs := xs.push (vsmul c qj y)
  let (resL, nL) := vtmv c PT BL kinds4 xs[II + 1]!
  np := np + nL
  MV := MV.push resL
  -- ---- classes ----
  let mut cls : Array (Nat × Nat × VT × VT) := #[]
  for tau in [0:3] do
    for i in [0:II + 2] do
      cls := cls.push (tau, i, xs[i]!, vdm c rt[tau]! xs[i]!)
  for (vt, kd) in #[((3 : Nat), (1 : Nat)), (4, 2)] do
    for j in [1:II + 2] do
      cls := cls.push (vt, j, xs[j]!, vsmul c qst[j]! MV[j - 1]![kd]!)
  let sq2 : Int := (SI.sqrt (2 : SI)).hi
  let thq := (SI.sqrt (SI.pt (theta.foldl (fun a x => a + umul x x) 0)) / s1ef).hi
  let thB := thBDK + thBtr
  let efB := (SI.pt ef * (SI.one + SI.pt ef) / (SI.one - SI.pt ef)).hi
  let mut data : Array CData := #[]
  for (typ, pos, L1, LE) in cls do
    let U := vdot c VF[0]! L1
    if !(TM.rangeNZ c U) then return { stage := s!"class {typName typ}@{pos}: U range", info := info, nprod := np }
    let Ui := TM.inv c U
    let E1 := vdot c VF[0]! LE
    let ce := TM.mul c E1 Ui
    let iu0 := TM.mul c sq0 Ui
    let ut := vsmul c iu0 (LE.sub (vsmul c ce L1))
    let cl := (Array.range 4).map (fun l => TM.mul c (vdot c VF[l]! ut) nrm2[l]!)
    let alf := #[cl[1]!, cl[2]!, cl[3]!]
    let eps := (vsmul c iu0 L1).sub (vsmul c nrm2[0]! VF[0]!)
    let proj := (Array.range 4).foldl (fun p l => p.sub (vsmul c (TM.mul c cl[l]! nrm2[l]!) VF[l]!)) ut
    let nutf := vnorm c ut
    let nepsf := vnorm c eps
    let q5f := vnorm c proj
    let nL1 := vnorm c L1
    let nLE := vnorm c LE
    let uUn := TM.lower c (TM.mul c U nrm2[0]!)
    let EN := TM.mul c E1 nrm2[0]!
    let eU : Int := ((max (TM.lower c EN).natAbs (TM.upper c EN).natAbs : Nat) : Int)
    let dU := umul (umul sq2 theta[0]!) nL1
    let dE := umul (umul sq2 theta[0]!) nLE
    if !(uUn > dU && dU ≥ 0) then return { stage := s!"class {typName typ}@{pos}: vacuum rotation too large", info := info, nprod := np }
    let u := SI.pt uUn
    let dUi := SI.pt dU
    let w := u - dUi
    let dinv := (dUi / u / w).hi
    let dq := (SI.pt dE / w / w + SI.pt eU * dUi * (SI.smulN 2 u + dUi) / u / u / w / w).hi
    let du := umul nLE dinv + umul nL1 dq
    let rot := (Array.range 3).map (fun l => umul (umul sq2 theta[l + 1]!) (nutf + du) + du)
    let al := (Array.range 3).map (fun l => TM.addball alf[l]! rot[l]!)
    let neps := nepsf + umul nL1 dinv + umul sq2 theta[0]!
    let arep := if typ ≥ 3 && pos == II + 1 then some (TM.lower c nst[pos]!) else none
    data := data.push ⟨typ, pos, al, alf, nutf + du, neps, q5f + umul thq nutf + du, nutf, du, 0, arep, L1, LE⟩
  -- ---- eps(0), label truncation of the class vectors (vec), geometric decay, deep classes, fuzz ----
  let eps0 := data.foldl (fun a d => if d.pos == 0 then max a d.neps else a) 0
  let u0b := TM.lower c (vdot c phi0 bvt) - umul (umul sq2 theta[0]!) (vnorm c bvt)
  if u0b ≤ 0 then return { stage := "u0(b) not positive", info := info, nprod := np }
  let rho := (SI.one + (SI.pt epsVs + cQ2 / (SI.pt llo[0]! - SI.pt taus)) / SI.pt llo[0]!).hi
  let ii := II + 2
  let rhoPow (k : Nat) : Int := (Array.range k).foldl (fun a _ => umul a rho) SQ
  let trelA := (SI.smulN (ii : Int) (SI.pt (rhoPow (ii - 1))) * (SI.pt epsVs + SI.pt cQs) / SI.pt llo[0]! * (SI.one + SI.pt eps0)).hi
  let ebs := (expPt (cdQ (SI.mag kb * hq))).hi
  let trelB := (SI.pt (umul (umul (rhoPow ii) tc.Qb) ebs) / SI.pt u0b).hi
  let trel := trelA + trelB
  let kap0 := (SI.one - SI.pt thTr[0]! * (SI.one + SI.pt eps0)).lo
  let yv0 := ((SI.one + SI.pt eps0) / SI.pt kap0).hi
  if !(2 * (kap0 - trel) > SQ && kap0 > 0) then return { stage := "truncation too large", info := info, nprod := np }
  let dy := (SI.pt trel * (SI.one + SI.pt yv0) / (SI.pt kap0 - SI.pt trel)).hi
  let rQm := max rmax tc.rQ
  let rTf := (SI.pt rQm * (SI.one + (SI.pt cQs + SI.pt taus) / SI.pt llo[0]!)).hi
  let RdLraw := (SI.pt rTf * SI.pt rho * SI.pt trelA + SI.pt (max tc.RQb (umul (umul rTf (rhoPow ii)) tc.Qb)) * SI.pt ebs / SI.pt u0b).hi
  let RdY := ((SI.pt RdLraw + SI.pt rmax * SI.pt yv0 * SI.pt trel) / (SI.pt kap0 - SI.pt trel)).hi
  let eps0f := eps0 + dy
  let ve := SI.one - SI.pt theta[0]! - SI.pt eps0f
  let dene := (ve * ve).lo
  if !(ve.lo > 0 && 2 * dene > SQ) then return { stage := "eps(0) too large for the geometric bound", info := info, nprod := np }
  let r21P (k : Nat) : Int := (Array.range k).foldl (fun a _ => umul a r21) SQ
  if !((SI.one - SI.pt thTr[0]!).lo > 0) then return { stage := "eps(0) too large for the geometric bound", info := info, nprod := np }
  let thtr0 := (SI.pt thTr[0]! / (SI.one - SI.pt thTr[0]!)).hi
  let geo (i : Nat) : Int := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P i) * SI.pt eps0f / SI.pt dene + SI.pt thtr0).hi
  data := data.map (fun d => { d with neps := min d.neps (geo d.pos) })
  let mut Rq : Int := 0
  let mut Tqa : Int := 0
  for l in [0:4] do
    let vl := vln[l]!
    for tau in [0:3] do
      Rq := max Rq (vnorm c (vdm c rt[tau]! vl) + umul (umul rmax sq2) theta[l]! + (SI.pt rQm * (SI.pt cQs + SI.pt taus) / SI.pt llo[l]!).hi)
    let (res, n1) := vtmv c PT BL #[.TX, .TY] vl
    np := np + n1
    for q in [0:2] do
      Tqa := max Tqa (vnorm c res[q]! + umul (umul lhi[0]! sq2) theta[l]! + 2 * cQs + dTXs)
  let Tq := (SI.pt Tqa / SI.pt llo[0]!).hi
  let nfzh := umul RdY (SQ + yv0 + dy) + umul (umul Rq yv0) dy
  let tfzh := min nfzh (umul (umul dy Rq) (SQ + geo 0 + dy + yv0))
  let yvf := SQ + geo 0 + umul sq2 theta[0]!
  let afr := (Array.range (II + 1)).foldl (fun a j => min a (TM.lower c nst[j + 1]!)) SI.BIG
  let dAl := SI.one + SI.pt (umul (umul sq2 theta[0]!) yvf)
  if !(dAl.lo > 0) then return { stage := "vertical normalization", info := info, nprod := np }
  let alo := ((SI.pt afr - SI.pt (umul (umul (umul sq2 theta[0]!) lhi[0]!) yvf)) / dAl).lo
  let d1 := umul lhi[0]! dy + umul (epsVs + cQs) yv0
  let dE := umul lhi[0]! dy + umul (dTXs + 2 * cQs) yv0
  let am := alo - d1
  if am ≤ 0 || alo ≤ 0 then return { stage := "vertical normalization", info := info, nprod := np }
  let L1n := umul (lhi[0]! + epsVs) yv0
  let LEn := umul (lhi[0]! + dTXs) yv0
  let eabs := umul Tqa yv0
  let Ai := SI.pt alo
  let Mi := SI.pt am
  let D1 := SI.pt d1
  let DE := SI.pt dE
  let nfzv := (DE / Mi + SI.pt LEn * D1 / Ai / Mi + DE * (SI.pt L1n + D1) / Mi / Mi + SI.pt eabs * D1 / Mi / Mi
              + SI.pt eabs * SI.pt L1n * D1 * (SI.smulN 2 Ai + D1) / Ai / Ai / Mi / Mi).hi
  let tfzv := nfzv
  let dvh : Int × Int := (dy, RdY)
  let dvv : Int × Int := (((D1 + SI.pt L1n * D1 / Ai) / Mi).hi, ((DE + SI.pt LEn * D1 / Ai) / Mi).hi)
  let ed := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P (II + 1) + r21P (II + 2)) * SI.pt eps0f / SI.pt dene).hi
  let edv := (SI.smulN 2 (SI.one + SI.pt eps0f) * SI.pt (r21P II + r21P (II + 1)) * SI.pt eps0f / SI.pt dene).hi
  let yh := SQ + geo (II + 1) + umul sq2 theta[0]!
  let yv := SQ + geo II + umul sq2 theta[0]!
  let Sn := lhi[0]!
  let Tnf := lhi[0]!
  let rT := rTf
  let mut etav : Int := 0
  let mut av : Int := SI.BIG
  let mut amv : Int := SI.BIG
  for d in data do
    if let some arep := d.arep then
      let dAa := SI.one + SI.pt (umul (umul sq2 theta[0]!) yv)
      if !(dAa.lo > 0) then return { stage := "deep vertical radius", info := info, nprod := np }
      let a := ((SI.pt arep - SI.pt (umul (umul (umul sq2 theta[0]!) Sn) yv)) / dAa).lo - umul Sn dy
      let am' := a - umul Sn edv
      if am' ≤ 0 || a ≤ 0 then return { stage := "deep vertical radius", info := info, nprod := np }
      let Aa := SI.pt a
      let Ma := SI.pt am'
      let SnI := SI.pt Sn
      let yvI := SI.pt yv
      let edvI := SI.pt edv
      let br := (SI.one + yvI * SnI / Ma + SnI * (yvI + edvI) / Ma + yvI * SnI / Ma + yvI * yvI * SnI * SnI * (SI.smulN 2 Aa + SnI * edvI) / Aa / Aa / Ma).hi
      etav := max etav (SI.pt Tnf * edvI / Ma * SI.pt br).hi
      av := min av a
      amv := min amv am'
  if !(av > 0 && amv > 0) then return { stage := "deep vertical radius", info := info, nprod := np }
  let dRy := (SI.pt rT * SI.pt Sn / SI.pt amv * (SI.one + SI.pt Sn * SI.pt yv / SI.pt av) * SI.pt edv).hi
  let etah := umul dRy (SQ + yh + ed) + (SI.pt rT * SI.pt Sn * SI.pt yv / SI.pt av * SI.pt ed).hi
  let nepsDeep := geo (II + 1)
  data := data.map (fun d =>
    let vert := d.typ ≥ 3
    let etad := if d.pos == II + 1 then (if vert then etav else etah) else 0
    let tfz := if vert then tfzv else tfzh
    let nfz := if vert then nfzv else nfzh
    { d with al := d.al.map (fun a => TM.addball a (tfz + etad)), nut := d.nut + nfz + etad, q5 := d.q5 + nfz + etad,
             dB := d.du + nfz + etad, neps := (if d.pos == II + 1 then nepsDeep else d.neps) + dy })
  info := info.push s!"classes: eps(0) <= {fmtQ eps0}; deep radii h {fmtQ etah} v {fmtQ etav}; trel {fmtQ trel} (A {fmtQ trelA}, B {fmtQ trelB}); |dy| {fmtQ dy}; fuzz h {fmtQ tfzh} v {fmtQ tfzv}; norm fuzz h {fmtQ nfzh} v {fmtQ nfzv} (Rq {fmtQ Rq}, Tq {fmtQ Tq}); block angle {fmtQ thB}; r_Q {fmtQ tc.rQ} (r_L+1 {fmtQ tc.rL1}), q_r5 {fmtQ tc.qr5}"
  let findC (typ pos : Nat) : CData := (data.find? (fun d => d.typ == typ && d.pos == pos)).getD default
  for (ty, ps) in #[((0 : Nat), (0 : Nat)), (2, 0), (1, 0), (3, 1), (0, II + 1), (3, II + 1)] do
    let d := findC ty ps
    info := info.push s!"   {typName ty}@{ps}: a2 [{fmtQ (TM.lower c d.al[0]!)}, {fmtQ (TM.upper c d.al[0]!)}] a3 [{fmtQ (TM.lower c d.al[1]!)}, {fmtQ (TM.upper c d.al[1]!)}] a4 [{fmtQ (TM.lower c d.al[2]!)}, {fmtQ (TM.upper c d.al[2]!)}] |u~| {fmtQ d.nut} |eps| {fmtQ d.neps} |Q5 u~| {fmtQ d.q5}"
  -- ---- (C3), (C4), (C5) ----
  let sgn (x : Int) : Int := if x ≥ 0 then 1 else -1
  let dt0 := findC 0 0
  let s2 := sgn (TM.mid dt0.al[0]!.a0)
  let s4 := sgn (TM.mid dt0.al[2]!.a0)
  let s3 := sgn (TM.mid (findC 0 (II + 1)).al[1]!.a0)
  let ok2 := data.all (fun d => decide (TM.lower c (TM.smulN s2 d.al[0]!) > 0))
  let ok4 := data.all (fun d => decide (TM.lower c (TM.smulN s4 d.al[2]!) > 0))
  let ok3 := data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3 * sideOf d.typ) d.al[1]!) > 0))
  let mut wF0 : Int := SI.BIG
  let mut wpp : Int := SI.BIG
  let mut wsame : Int := SI.BIG
  let mut wsf : Int := SI.BIG
  let mut m0 : Nat := 0
  let mut need : Array (Nat × Nat × Nat) := #[]
  for iX in [0:data.size] do
    for iY in [0:data.size] do
      let dX := data[iX]!
      let dY := data[iY]!
      let p2 := TM.mul c dX.al[0]! dY.al[0]!
      let p4 := TM.mul c dX.al[2]! dY.al[2]!
      let p3 := if dX.typ == 1 || dY.typ == 1 then TM.ofSI 0 else TM.mul c dX.al[1]! dY.al[1]!
      let opp := sideOf dX.typ * sideOf dY.typ < 0
      let q55 := umul dX.q5 dY.q5
      let AA := umul (umul (umul dX.nut dX.neps) dY.nut) dY.neps
      let mut base : Int := 0
      let mut ra : Int := 0
      let mut rb : Int := 0
      if opp then
        let F0a := TM.lower c (p2 + p4 + p3)
        let pp := TM.lower c (p2 - p4)
        let FBs := TM.mul c dX.alf[0]! dY.alf[0]! + TM.mul c dX.alf[1]! dY.alf[1]! + TM.mul c dX.alf[2]! dY.alf[2]!
        let nX := dX.nutf
        let nY := dY.nutf
        let FB := TM.lower c FBs - (umul (umul (efB + thB) nX) nY + umul dX.dB (nY + dY.dB) + umul dY.dB nX)
        let F0 := max F0a FB
        wF0 := min wF0 F0
        wpp := min wpp pp
        base := F0
        ra := r51_3
        rb := x22_3
      else
        base := TM.lower c (p2 + p4)
        wsame := min wsame base
        ra := r51_4
        rb := x22_4
      let mut m : Nat := 0
      let mut pa : Int := SQ
      let mut pb : Int := SQ
      for _ in [0:61] do
        if base ≤ 0 || umul q55 pa + umul AA pb ≥ base then
          m := m + 1
          pa := umul pa ra
          pb := umul pb rb
        else break
      m0 := max m0 m
      if m > 0 then need := need.push (iX, iY, if base > 0 then m else 99)
      wsf := min wsf (SI.pt base / SI.pt (q55 + AA)).lo
  -- ---- (C6): direct evaluation below the dominance threshold ----
  let mut n6 : Nat := 0
  let mut neg6 : Nat := 0
  let mut w6 : Int := SI.BIG
  let mut c6ok := true
  if need.size > 0 then
    if need.any (fun e => e.2.2 > 4) then
      c6ok := false
    else
      let nl1 := data.map (fun d => vnorm c d.L1)
      let nlE := data.map (fun d => vnorm c d.LE)
      let dev (i : Nat) : Int × Int :=
        let d := data[i]!
        let vert := d.typ ≥ 3
        let base := if vert then dvv else dvh
        let fac := ((SI.one + SI.pt Sn * SI.pt yv / SI.pt av) / SI.pt amv * SI.pt edv).hi
        let ab := if d.pos == II + 1 then (if vert then (base.1 + umul Sn fac, base.2 + umul Tnf fac) else (base.1 + ed, base.2 + dRy)) else base
        (umul ab.1 nl1[i]!, umul ab.2 nl1[i]!)
      for (iX, iY, mXY) in need do
        let lX1 := data[iX]!.L1
        let lXE := data[iX]!.LE
        let (dX1, dXE) := dev iX
        let (d1Y, dEY) := dev iY
        let mut r1 := data[iY]!.L1
        let mut rE := data[iY]!.LE
        let mut n1 := nl1[iY]!
        let mut nE := nlE[iY]!
        let mut d1c := d1Y
        let mut dEc := dEY
        for mm in [0:mXY] do
          if mm > 0 then
            let (y1s, k1) := vtmv c PT BL #[.S] r1
            let (yEs, k2) := vtmv c PT BL #[.S] rE
            np := np + k1 + k2
            let some ni := qpoly (vdot c phi0 y1s[0]!) | return { stage := "C6 rescaling", info := info, nprod := np }
            let qup := TM.upper c ni
            let g := umul Sn qup
            let tr := umul (epsVs + cQs) qup
            d1c := umul g d1c + umul tr n1
            dEc := umul g dEc + umul tr nE
            r1 := vsmul c ni y1s[0]!
            rE := vsmul c ni yEs[0]!
            n1 := vnorm c r1
            nE := vnorm c rE
          if !(mm == 0 && data[iX]!.typ == data[iY]!.typ && data[iX]!.typ ≤ 2) then
            let A := TM.addball (vdot c lXE rE) (umul dXE nE + umul nlE[iX]! dEc + umul dXE dEc)
            let B := TM.addball (vdot c lXE r1) (umul dXE n1 + umul nlE[iX]! d1c + umul dXE d1c)
            let Cc := TM.addball (vdot c lX1 rE) (umul dX1 nE + umul nl1[iX]! dEc + umul dX1 dEc)
            let Dd := TM.addball (vdot c lX1 r1) (umul dX1 n1 + umul nl1[iX]! d1c + umul dX1 d1c)
            let mn := TM.lower c (TM.mul c A Dd - TM.mul c B Cc)
            let nD := TM.lower c (TM.mul c Dd Dd)
            n6 := n6 + 1
            if !(mn > 0) then neg6 := neg6 + 1
            if nD > 0 then w6 := min w6 (SI.pt mn / SI.pt nD).lo
      c6ok := neg6 == 0
  -- ---- (C7): same-column (a, b) pairs ----
  let nl := (Array.range (II + 2)).map (fun i => vnorm c xs[i]!)
  let Mfull := lhi[0]!
  let mut negc : Nat := 0
  let mut wc : Int := SI.BIG
  for iL in [0:II + 2] do
    for iR in [0:II + 2] do
      let dL := umul (dy + (if iL == II + 1 then ed else 0)) nl[iL]!
      let dR := umul (dy + (if iR == II + 1 then ed else 0)) nl[iR]!
      let e := umul Mfull (umul dL (nl[iR]! + dR) + umul nl[iL]! dR)
      let vtl : Array Int := #[epsVs, dTXs, dTXs, dTXYs]
      let v (k : Nat) : TM := TM.addball (vdot c xs[iL]! MV[iR]![k]!) (e + umul (umul vtl[k]! nl[iL]!) nl[iR]!)
      let vS := v 0
      let cv := TM.mul c (v 3) vS - TM.mul c (v 1) (v 2)
      let nrm := TM.lower c (TM.mul c vS vS)
      let low := TM.lower c cv
      if !(low > 0) then negc := negc + 1
      if nrm > 0 then wc := min wc (SI.pt low / SI.pt nrm).lo
  -- ---- (C1) flip parity of phi_3: <v3, F v3> < 1 - 2 sqrt2 theta_3 excludes the even sector ----
  let v3 := vln[2]!
  let par := TM.upper c (vdot c v3 (v3.perm st.flip))
  let parityOk := decide (par < SQ - 2 * umul sq2 theta[2]!)
  info := info.push s!"(C1) parity: <v3, F v3> <= {fmtQ par}, phi_3 odd {parityOk}"
  info := info.push s!"(C3) signs over I: a2 one-signed {ok2}, a4 one-signed {ok4}, a3 by side {ok3}"
  info := info.push s!"(C4) over I: min (p2 - p4) = {fmtQ wpp}; min F(0) = {fmtQ wF0}; same-side min {fmtQ wsame}"
  info := info.push s!"(C5) over I: m0 = {m0}, safety factor >= {fmtQ wsf} (ratios lam5/lam4 <= {fmtQ r51_4}, lam5/lam3 <= {fmtQ r51_3}, lam2^2/(lam1 lam4) <= {fmtQ x22_4})"
  info := info.push s!"(C6) pairs below the threshold {need.size}; evaluations {n6}, not certified > 0: {neg6}; min (AD - BC)/D^2 >= {fmtQ w6}"
  info := info.push s!"(C7) same-column over I: {(II + 2) * (II + 2)} position pairs, not certified > 0: {negc}; min (Cov Z^2/<S>^2) >= {fmtQ wc}"
  let closed := orderOk && decide (convLo > 0) && ok2 && ok3 && ok4 && decide (wpp > 0) && decide (wF0 > 0) &&
    decide (wsame > 0) && (m0 == 0 || c6ok) && negc == 0 && decide (x22_4 < SQ) && decide (m0 ≤ 1)
  info := info.push s!"==> interval {iv.name}: {if closed && parityOk then "CERTIFIED" else "NOT certified"} (verdict with m0 ≤ 1 {closed}, parity {parityOk}, m0 {m0}); {np} factor products"
  return { ok := closed && parityOk, stage := "done", nprod := np, info := info }

end G2Num.PilotS3c
