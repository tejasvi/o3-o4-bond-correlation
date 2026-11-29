/-
G2Num.M0d_B (kernel-only; M0 for core 5d, part B: stages 4-6): every field and accessor of core 5d's records R3 (truncation constants,
CT grid, Schur transfer) and R4 (frame normalization, Gram deviation, angles), built from the mirror's data, equals the mirror definition
of the same name (G2Num.Cert5c), for every index. Generic lemmas on the builders and on the core-5d definitions hold for a variable
record by rfl. The mirror lemmas are proved by rewriting only and close on syntactically equal sides: mirror bodies enter through the
applied equations X_app of G2Num.M0d_App, core-5d bodies through the X_def lemmas below, both used by rw, so the kernel never unfolds a
definition against a projection-headed body over the specialized records. Core-5d definitions with a projection-headed body get a
function-level equation X_fun5 first (by rfl) and X_def is proved from it: an applied rfl such as bB5 e = (...).hi makes the kernel
evaluate the division at the head, whose divisor is a square root, through Nat.mul by 2^256 (deep recursion).
-/
import G2Num.M0d_A1
import G2Num.M0d_App

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

abbrev E3 (iv : IvData) : R3 := r3Of (E2 iv)
abbrev E4 (iv : IvData) : R4 := r4Of (E3 iv)

/-! ### helper copies, stage-0 fields, record links -/

theorem tcOf5_eq : tcOf5 = G2Num.L5.tcOf := rfl
theorem hQ5_eq : hQ5 = G2Num.L5.hQ := rfl

theorem e0_iv (iv : IvData) : (E0 iv).iv = iv := rfl
theorem e0_st (iv : IvData) : (E0 iv).st = stOf iv := rfl
theorem e0_ks (iv : IvData) : (E0 iv).ks = ksOfC iv := rfl
theorem e0_Ja (iv : IvData) : (E0 iv).Ja = JaOf iv := rfl
theorem e0_kap (iv : IvData) : (E0 iv).kap = kapOf iv := rfl
theorem e0_cw (iv : IvData) : (E0 iv).cw = cwOf iv := rfl

theorem r3_p (e : R2) : (r3Of e).p = e := rfl
theorem r4_p (e : R3) : (r4Of e).p = e := rfl

/-! ### core-5d bodies (generic; used by rw only) -/

theorem lamTBody_def (e : R2) (taus : Int) (cQ2 : SI) (k : Nat) : lamTBody e taus cQ2 k = (
    let kt := SI.pt (frRkF e.p k) * SI.pt (frRkF e.p k) / SI.pt (gapF e k) / SI.pt (denloF e k)
    let tr := cQ2 / (SI.pt (TM.lower e.p.p.c (frRhoF e.p k)) - SI.pt taus)
    TM.addball (frRhoF e.p k) (kt + tr).hi) := rfl
theorem rloF_def (e : R3) (k : Nat) : rloF e k = TM.lower e.p.p.p.c (frRhoF e.p.p k) := rfl
theorem lloF_def (e : R3) (k : Nat) : lloF e k = TM.lower e.p.p.p.c (lamTF e k) := rfl
theorem lhiF_def (e : R3) (k : Nat) : lhiF e k = TM.upper e.p.p.p.c (lamTF e k) := rfl
theorem convLo5_def (e : R3) : convLo5 e = TM.lower e.p.p.p.c (lamTF e 1 + lamTF e 3 - TM.smulN 2 (lamTF e 2)) := rfl
theorem truncOk5_def (e : R3) : truncOk5 e = (e.tc.ok && e.ct.ok) := rfl
theorem schurOk15_def (e : R3) : schurOk15 e =
    ((List.range' 0 4).all (fun k => decide (rloF e k > e.taus)) && decide (e.p.lam5 > e.taus) && decide (e.taus ≥ 0)) := rfl
theorem schurOk25_def (e : R3) : schurOk25 e = (List.range' 0 4).all (fun k => decide (lloF e k > e.taus)) := rfl
theorem orderOk5_def (e : R3) : orderOk5 e =
    (decide (TM.lower e.p.p.p.c (lamTF e 0 - lamTF e 1) > 0) && decide (TM.lower e.p.p.p.c (lamTF e 1 - lamTF e 2) > 0) &&
      decide (TM.lower e.p.p.p.c (lamTF e 2 - lamTF e 3) > 0) && decide (lloF e 3 > e.lam5full)) := rfl
theorem thDKBody_fun5 : thDKBody = fun (e : R3) (k : Nat) => (SI.pt (frRkF e.p.p k) / SI.pt (gapF e.p k) / sqdF e.p k).hi := rfl
theorem thDKBody_def (e : R3) (k : Nat) : thDKBody e k = (SI.pt (frRkF e.p.p k) / SI.pt (gapF e.p k) / sqdF e.p k).hi := by rw [thDKBody_fun5]
theorem schurBody_fun5 : schurBody = fun (e : R3) (k : Nat) => (e.cQ2 / (SI.pt (lloF e k) - SI.pt e.taus) / SI.pt (gapF e.p k)).hi := rfl
theorem schurBody_def (e : R3) (k : Nat) : schurBody e k = (e.cQ2 / (SI.pt (lloF e k) - SI.pt e.taus) / SI.pt (gapF e.p k)).hi := by rw [schurBody_fun5]
theorem thTrBody_fun5 : thTrBody = fun (e : R3) (bv : Int) (k : Nat) => ((SI.pt bv + SI.pt e.cQs * (SI.pt (thDKBody e k) + SI.pt (schurBody e k))) / (SI.pt (lloF e k) - SI.pt e.taus) +
      SI.pt (schurBody e k)).hi := rfl
theorem thTrBody_def (e : R3) (bv : Int) (k : Nat) : thTrBody e bv k = ((SI.pt bv + SI.pt e.cQs * (SI.pt (thDKBody e k) + SI.pt (schurBody e k))) / (SI.pt (lloF e k) - SI.pt e.taus) +
      SI.pt (schurBody e k)).hi := by rw [thTrBody_fun5]
theorem thetaF_def (e : R4) (k : Nat) : thetaF e k = thDKF e k + thTrF e k := rfl
theorem angleOk5_def (e : R4) : angleOk5 e = (decide (e.deltaB > 0) && decide (2 * e.ef < SQ)) := rfl
theorem s1ef5_def (e : R4) : s1ef5 e = SI.sqrt (SI.one - SI.pt e.ef) := rfl
theorem thBDK5_fun5 : thBDK5 = fun (e : R4) => (SI.pt e.resB / s1ef5 e / SI.pt e.deltaB).hi := rfl
theorem thBDK5_def (e : R4) : thBDK5 e = (SI.pt e.resB / s1ef5 e / SI.pt e.deltaB).hi := by rw [thBDK5_fun5]
theorem schurB5_fun5 : schurB5 = fun (e : R4) => (e.p.cQ2 / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) / SI.pt e.deltaB).hi := rfl
theorem schurB5_def (e : R4) : schurB5 e = (e.p.cQ2 / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) / SI.pt e.deltaB).hi := by rw [schurB5_fun5]
theorem bB5_fun5 : bB5 = fun (e : R4) => (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvF e (i + 1)) (bvF e (i + 1))) 0)) / s1ef5 e).hi := rfl
theorem bB5_def (e : R4) : bB5 e = (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (bvF e (i + 1)) (bvF e (i + 1))) 0)) / s1ef5 e).hi := by rw [bB5_fun5]
theorem thBtr5_fun5 : thBtr5 = fun (e : R4) => ((SI.pt (bB5 e) + SI.pt e.p.cQs * (SI.pt (thBDK5 e) + SI.pt (schurB5 e))) / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) +
      SI.pt (schurB5 e)).hi := rfl
theorem thBtr5_def (e : R4) : thBtr5 e = ((SI.pt (bB5 e) + SI.pt e.p.cQs * (SI.pt (thBDK5 e) + SI.pt (schurB5 e))) / (SI.pt (lloF e.p 3) - SI.pt e.p.taus) +
      SI.pt (schurB5 e)).hi := by rw [thBtr5_fun5]
theorem r215_fun5 : r215 = fun (e : R4) => (SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0)).hi := rfl
theorem r215_def (e : R4) : r215 e = (SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0)).hi := by rw [r215_fun5]
theorem r51_45_fun5 : r51_45 = fun (e : R4) => (SI.pt e.p.lam5full / SI.pt (lloF e.p 3)).hi := rfl
theorem r51_45_def (e : R4) : r51_45 e = (SI.pt e.p.lam5full / SI.pt (lloF e.p 3)).hi := by rw [r51_45_fun5]
theorem r51_35_fun5 : r51_35 = fun (e : R4) => (SI.pt e.p.lam5full / SI.pt (lloF e.p 2)).hi := rfl
theorem r51_35_def (e : R4) : r51_35 e = (SI.pt e.p.lam5full / SI.pt (lloF e.p 2)).hi := by rw [r51_35_fun5]
theorem x22_45_fun5 : x22_45 = fun (e : R4) => (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 3)).hi := rfl
theorem x22_45_def (e : R4) : x22_45 e = (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 3)).hi := by rw [x22_45_fun5]
theorem x22_35_fun5 : x22_35 = fun (e : R4) => (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 2)).hi := rfl
theorem x22_35_def (e : R4) : x22_35 e = (SI.pt (lhiF e.p 1) * SI.pt (lhiF e.p 1) / SI.pt (lloF e.p 0) / SI.pt (lloF e.p 2)).hi := by rw [x22_35_fun5]

/-! ### stage 4-5 records (generic) -/

theorem r3_tc (e : R2) : (r3Of e).tc = tcOf5 e.p.p.iv e.p.p.cf := rfl
theorem r3_ct (e : R2) : (r3Of e).ct =
    mkCT e.p.p.iv.model e.p.p.cf e.p.p.ks (r3Of e).tc.kapt e.p.p.Ja (unpackI e.p.p.iv.grid) e.p.p.st := rfl
theorem r3_sc (e : R2) : (r3Of e).sc =
    (e.p.p.cw * e.p.p.cw * e.p.p.cw * e.p.p.cw * e.p.p.cw * SI.pt (expPt (cdQ (SI.mag e.p.p.kap * hQ5 e.p.p.iv))).hi).hi := rfl
theorem r3_taus (e : R2) : (r3Of e).taus = umul (r3Of e).tc.tauInf (r3Of e).sc := rfl
theorem r3_lam1Sup (e : R2) : (r3Of e).lam1Sup = (SI.pt (TM.upper e.p.p.c (frRhoF e.p 0)) +
    SI.pt (frRkF e.p 0) * SI.pt (frRkF e.p 0) / SI.pt (gapF e 0) / SI.pt (denloF e 0)).hi := rfl
theorem r3_cQs (e : R2) :
    (r3Of e).cQs = min (umul (r3Of e).tc.cQ (r3Of e).sc) (SI.sqrt (SI.pt (r3Of e).lam1Sup * SI.pt (r3Of e).taus)).hi := rfl
theorem r3_cQ2 (e : R2) : (r3Of e).cQ2 = SI.pt (r3Of e).cQs * SI.pt (r3Of e).cQs := rfl
theorem r3_lamTA (e : R2) : (r3Of e).lamTA = (Array.range 4).map (fun k => lamTBody e (r3Of e).taus (r3Of e).cQ2 k) := rfl
theorem r3_lam5full (e : R2) :
    (r3Of e).lam5full = max (SI.pt e.lam5 + (r3Of e).cQ2 / (SI.pt e.lam5 - SI.pt (r3Of e).taus)).hi (r3Of e).taus := rfl

theorem lamTF_g (e : R2) (k : Nat) : lamTF (r3Of e) k = lamTBody e (r3Of e).taus (r3Of e).cQ2 k := by
  by_cases h : k < 4
  · simp only [lamTF, if_pos h]
    rw [r3_lamTA, grm _ h]
  · simp only [lamTF, if_neg h, r3_p]

/-! ### stage 4: truncation constants, CT grid -/

theorem tc_eq (iv : IvData) : (E3 iv).tc = tcC iv := by
  rw [r3_tc, r2_p, r1_p, e0_iv, e0_cf, tcOf5_eq, tcC_app]

theorem ct_eq (iv : IvData) : (E3 iv).ct = ctOf iv := by
  rw [r3_ct, tc_eq, r2_p, r1_p, e0_iv, e0_cf, e0_ks, e0_Ja, e0_st, ctOf_app]

theorem sc_eq (iv : IvData) : (E3 iv).sc = scOf iv := by
  rw [r3_sc, r2_p, r1_p, e0_cw, e0_kap, e0_iv, hQ5_eq, ← eEupOf_app, scOf_app]

theorem taus_eq (iv : IvData) : (E3 iv).taus = tausOf iv := by
  rw [r3_taus, tc_eq, sc_eq, tausOf_app]

theorem truncOk5_eq (iv : IvData) : truncOk5 (E3 iv) = truncOk iv := by
  rw [truncOk5_def, tc_eq, ct_eq, truncOk_app]

/-! ### stage 5: Schur transfer -/

theorem lam1Sup_eq (iv : IvData) : (E3 iv).lam1Sup = lam1SupOf iv := by
  rw [r3_lam1Sup, r2_p, frRhoF_eq, frRkF_eq, gapF_eq, denloF_eq, r1_p, e0_c, lam1SupOf_app]

theorem cQs_eq (iv : IvData) : (E3 iv).cQs = cQsOf iv := by
  rw [r3_cQs, tc_eq, sc_eq, lam1Sup_eq, taus_eq, cQsOf_app]

theorem cQ2_eq (iv : IvData) : (E3 iv).cQ2 = cQ2Of iv := by
  rw [r3_cQ2, cQs_eq, cQ2Of_app]

theorem lam5full_eq (iv : IvData) : (E3 iv).lam5full = lam5fullOf iv := by
  rw [r3_lam5full, cQ2_eq, taus_eq, lam5_eq, lam5fullOf_app]

theorem lamTF_eq (iv : IvData) (k : Nat) : lamTF (E3 iv) k = lamTOf iv k := by
  rw [lamTF_g, taus_eq, cQ2_eq, lamTBody_def, r2_p, frRkF_eq, gapF_eq, denloF_eq, frRhoF_eq, r1_p, e0_c, ← rloOf_app,
    lamTOf_app]

theorem rloF_eq (iv : IvData) (k : Nat) : rloF (E3 iv) k = rloOf iv k := by
  rw [rloF_def, r3_p, r2_p, frRhoF_eq, r1_p, e0_c, rloOf_app]
theorem lloF_eq (iv : IvData) (k : Nat) : lloF (E3 iv) k = lloOf iv k := by
  rw [lloF_def, r3_p, r2_p, r1_p, e0_c, lamTF_eq, lloOf_app]
theorem lhiF_eq (iv : IvData) (k : Nat) : lhiF (E3 iv) k = lhiOf iv k := by
  rw [lhiF_def, r3_p, r2_p, r1_p, e0_c, lamTF_eq, lhiOf_app]
theorem convLo5_eq (iv : IvData) : convLo5 (E3 iv) = convLoOf iv := by
  rw [convLo5_def, r3_p, r2_p, r1_p, e0_c, lamTF_eq, lamTF_eq, lamTF_eq, convLoOf_app]

theorem schurOk15_eq (iv : IvData) : schurOk15 (E3 iv) = schurOk1 iv := by
  rw [schurOk15_def, r3_p, lam5_eq, taus_eq, schurOk1_app]
  simp only [rloF_eq]
theorem schurOk25_eq (iv : IvData) : schurOk25 (E3 iv) = schurOk2 iv := by
  rw [schurOk25_def, taus_eq, schurOk2_app]
  simp only [lloF_eq]
theorem orderOk5_eq (iv : IvData) : orderOk5 (E3 iv) = orderOkOf iv := by
  rw [orderOk5_def, r3_p, r2_p, r1_p, e0_c, lloF_eq, lam5full_eq, orderOkOf_app]
  simp only [lamTF_eq]

/-! ### stage 6 records (generic) -/

theorem r4_nrm2A (e : R3) : (r4Of e).nrm2A = (Array.range 4).map (fun k => TM.invsqrt e.p.p.p.c (frDenF e.p.p k)) := rfl
theorem nrm2F_g (e : R3) (k : Nat) : nrm2F (r4Of e) k = TM.invsqrt e.p.p.p.c (frDenF e.p.p k) := by
  by_cases h : k < 4
  · simp only [nrm2F, if_pos h]
    rw [r4_nrm2A, grm _ h]
  · simp only [nrm2F, if_neg h, r4_p]
theorem r4_ef (e : R3) : (r4Of e).ef = (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => (List.range' 0 4).foldl (fun a l =>
    let g0 := TM.mul e.p.p.p.c (TM.mul e.p.p.p.c (vdot e.p.p.p.c e.p.p.p.VF[k]! e.p.p.p.VF[l]!) (nrm2F (r4Of e) k)) (nrm2F (r4Of e) l)
    let g := if k == l then g0 - TM.ofSI 1 else g0
    let mg : Int := ((max (TM.lower e.p.p.p.c g).natAbs (TM.upper e.p.p.p.c g).natAbs : Nat) : Int)
    a + umul mg mg) a) 0))).hi := rfl
theorem r4_vlnA (e : R3) :
    (r4Of e).vlnA = (Array.range 4).map (fun l => vsmul e.p.p.p.c (nrm2F (r4Of e) l) e.p.p.p.VF[l]!) := rfl
theorem vlnF_g (e : R3) (l : Nat) : vlnF (r4Of e) l = vsmul e.p.p.p.c (nrm2F (r4Of e) l) e.p.p.p.VF[l]! := by
  by_cases h : l < 4
  · simp only [vlnF, if_pos h]
    rw [r4_vlnA, grm _ h]
  · simp only [vlnF, if_neg h, r4_p]
theorem r4_bvA (e : R3) :
    (r4Of e).bvA = (Array.range 4).map (fun l => umul (beta e.ct (vrange e.p.p.p.c (r4Of e).vlnA[l]!).absMax) e.sc) := rfl
theorem bvF_g (e : R3) (l : Nat) : bvF (r4Of e) l = umul (beta e.ct (vrange e.p.p.p.c (vlnF (r4Of e) l)).absMax) e.sc := by
  by_cases h : l < 4
  · simp only [bvF, if_pos h]
    rw [r4_bvA, grm _ h]
    simp only [vlnF, if_pos h]
  · simp only [bvF, if_neg h, r4_p]
theorem r4_thDKA (e : R3) : (r4Of e).thDKA = (Array.range 4).map (fun k => thDKBody e k) := rfl
theorem thDKF_g (e : R3) (k : Nat) : thDKF (r4Of e) k = thDKBody e k := by
  by_cases h : k < 4
  · simp only [thDKF, if_pos h]
    rw [r4_thDKA, grm _ h]
  · simp only [thDKF, if_neg h, r4_p]
theorem r4_schurA (e : R3) : (r4Of e).schurA = (Array.range 4).map (fun k => schurBody e k) := rfl
theorem schurF_g (e : R3) (k : Nat) : schurF (r4Of e) k = schurBody e k := by
  by_cases h : k < 4
  · simp only [schurF, if_pos h]
    rw [r4_schurA, grm _ h]
  · simp only [schurF, if_neg h, r4_p]
theorem r4_thTrA (e : R3) : (r4Of e).thTrA = (Array.range 4).map (fun k => thTrBody e (r4Of e).bvA[k]! k) := rfl
theorem thTrF_g (e : R3) (k : Nat) : thTrF (r4Of e) k = thTrBody e (bvF (r4Of e) k) k := by
  by_cases h : k < 4
  · simp only [thTrF, if_pos h]
    rw [r4_thTrA, grm _ h]
    simp only [bvF, if_pos h]
  · simp only [thTrF, if_neg h, r4_p]
theorem r4_resB (e : R3) : (r4Of e).resB =
    (SI.sqrt (SI.pt ((List.range' 0 3).foldl (fun a i => a + umul (rrF e.p (i + 1)) (rrF e.p (i + 1))) 0))).hi := rfl
theorem r4_deltaB (e : R3) : (r4Of e).deltaB =
    min (TM.lower e.p.p.p.c (lamTF e 0 - lamTF e 1)) (lloF e 3 - e.lam5full) - 2 * (r4Of e).resB := rfl

/-! ### stage 6: frame normalization, Gram deviation, CT leak, rotation and block angles -/

theorem nrm2F_eq (iv : IvData) (k : Nat) : nrm2F (E4 iv) k = nrm2Of iv k := by
  rw [nrm2F_g, r3_p, r2_p, frDenF_eq, r1_p, e0_c, nrm2Of_app]

theorem ef_eq (iv : IvData) : (E4 iv).ef = efOf iv := by
  rw [r4_ef, r3_p, r2_p, r1_p, e0_c, e0_VF, efOf_app, ef2Of_app]
  simp only [nrm2F_eq]

theorem vlnF_eq (iv : IvData) (l : Nat) : vlnF (E4 iv) l = vlnOf iv l := by
  rw [vlnF_g, r3_p, r2_p, r1_p, e0_c, e0_VF, nrm2F_eq, vlnOf_app]

theorem bvF_eq (iv : IvData) (l : Nat) : bvF (E4 iv) l = bvOf iv l := by
  rw [bvF_g, ct_eq, sc_eq, r3_p, r2_p, r1_p, e0_c, vlnF_eq, bvOf_app]

theorem thDKBody_eq (iv : IvData) (k : Nat) : thDKBody (E3 iv) k = thDKOf iv k := by
  rw [thDKBody_def, r3_p, r2_p, frRkF_eq, gapF_eq, sqdF_eq, thDKOf_app]
theorem thDKF_eq (iv : IvData) (k : Nat) : thDKF (E4 iv) k = thDKOf iv k := by
  rw [thDKF_g, thDKBody_eq]

theorem schurBody_eq (iv : IvData) (k : Nat) : schurBody (E3 iv) k = schurOf iv k := by
  rw [schurBody_def, cQ2_eq, lloF_eq, taus_eq, r3_p, gapF_eq, schurOf_app]
theorem schurF_eq (iv : IvData) (k : Nat) : schurF (E4 iv) k = schurOf iv k := by
  rw [schurF_g, schurBody_eq]

theorem thTrF_eq (iv : IvData) (k : Nat) : thTrF (E4 iv) k = thTrOf iv k := by
  rw [thTrF_g, bvF_eq, thTrBody_def, thDKBody_eq, schurBody_eq, cQs_eq, lloF_eq, taus_eq, thTrOf_app]

theorem thetaF_eq (iv : IvData) (k : Nat) : thetaF (E4 iv) k = thetaOf iv k := by
  rw [thetaF_def, thDKF_eq, thTrF_eq, thetaOf_app]

theorem resB_eq (iv : IvData) : (E4 iv).resB = resBOf iv := by
  rw [r4_resB, r3_p, resBOf_app]
  simp only [rrF_eq]

theorem deltaB_eq (iv : IvData) : (E4 iv).deltaB = deltaBOf iv := by
  rw [r4_deltaB, resB_eq, r3_p, r2_p, r1_p, e0_c, lamTF_eq, lamTF_eq, lloF_eq, lam5full_eq, deltaBOf_app]

theorem angleOk5_eq (iv : IvData) : angleOk5 (E4 iv) = angleOk iv := by
  rw [angleOk5_def, deltaB_eq, ef_eq, angleOk_app]

theorem s1ef5_eq (iv : IvData) : s1ef5 (E4 iv) = s1efOf iv := by
  rw [s1ef5_def, ef_eq, s1efOf_app]
theorem thBDK5_eq (iv : IvData) : thBDK5 (E4 iv) = thBDKOf iv := by
  rw [thBDK5_def, resB_eq, s1ef5_eq, deltaB_eq, thBDKOf_app]
theorem schurB5_eq (iv : IvData) : schurB5 (E4 iv) = schurBOf iv := by
  rw [schurB5_def, r4_p, cQ2_eq, lloF_eq, taus_eq, deltaB_eq, schurBOf_app]
theorem bB5_eq (iv : IvData) : bB5 (E4 iv) = bBOf iv := by
  rw [bB5_def, s1ef5_eq, bBOf_app]
  simp only [bvF_eq]
theorem thBtr5_eq (iv : IvData) : thBtr5 (E4 iv) = thBtrOf iv := by
  rw [thBtr5_def, bB5_eq, thBDK5_eq, schurB5_eq, r4_p, cQs_eq, lloF_eq, taus_eq, thBtrOf_app]
theorem r215_eq (iv : IvData) : r215 (E4 iv) = r21Of iv := by
  rw [r215_def, r4_p, lhiF_eq, lloF_eq, r21Of_app]
theorem r51_45_eq (iv : IvData) : r51_45 (E4 iv) = r51_4Of iv := by
  rw [r51_45_def, r4_p, lam5full_eq, lloF_eq, r51_4Of_app]
theorem r51_35_eq (iv : IvData) : r51_35 (E4 iv) = r51_3Of iv := by
  rw [r51_35_def, r4_p, lam5full_eq, lloF_eq, r51_3Of_app]
theorem x22_45_eq (iv : IvData) : x22_45 (E4 iv) = x22_4Of iv := by
  rw [x22_45_def, r4_p, lhiF_eq, lloF_eq, lloF_eq, x22_4Of_app]
theorem x22_35_eq (iv : IvData) : x22_35 (E4 iv) = x22_3Of iv := by
  rw [x22_35_def, r4_p, lhiF_eq, lloF_eq, lloF_eq, x22_3Of_app]

end G2Num.M0d
