/-
G2Num.M0d_C (kernel-only; M0 for core 5d, part C: stages 7-9): every field of core 5d's record R5 (diagonal Taylor models of r, sup |r|,
the boundary vector, the interval-level values of stages 8-10), the iteration it5 and the class data data05, built from the mirror's
data, equal the mirror definitions of the same names (G2Num.Cert5c). Same method as parts A and B: generic lemmas on the builder by rfl
(fields whose value is a division or product at a projection head are stated through the identity abbreviation idI, so that the kernel
compares them syntactically; for thq, whose divisor is a square root, SI.div is also locally irreducible, so that the elaborator does
not evaluate the division either), mirror lemmas by rewriting only. The matches of the iteration are split on their discriminants.
-/
import G2Num.M0d_B
import G2Num.M0d_Def5

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

/- The elaborator must not evaluate interval divisions over symbolic records (a square-root divisor sends its whnf through Nat.mul by
2^256); proofs here never unfold SI.div, and the kernel ignores this attribute. -/
attribute [local irreducible] SI.div

abbrev E5 (iv : IvData) : R5 := r5Of (E4 iv)

/-- identity wrapper: `(r5Of e).f = idI v` is checked by unfolding both sides to the same term -/
abbrev idI (x : Int) : Int := x
theorem idI_eq (x : Int) : idI x = x := rfl

/-- the boundary vector from the boundary values -/
abbrev bvtB (bvals : Array (Array SI)) : VT :=
  ⟨ivecOfSI (bvals.map (·[0]!)), ivecOfSI (bvals.map (·[1]!)), ivecOfSI (bvals.map (·[2]!)), ivecOfSI (bvals.map (·[3]!))⟩

theorem sq2C5_eq : sq2C5 = sq2C := rfl
theorem kinds45_eq : kinds45 = kinds4 := rfl
theorem qpoly5_eq : qpoly5 = qpolyC := by
  funext c nn
  rw [qpoly5_def, qpolyC_app]

theorem e0_B0 (iv : IvData) : (E0 iv).B0 = B0Of iv := rfl
theorem e0_BI (iv : IvData) : (E0 iv).BI = BIOf iv := rfl
theorem e0_kb (iv : IvData) : (E0 iv).kb = kbOf iv := rfl

/-! ### stage 7 record (generic) -/

theorem r5_p (e : R4) : (r5Of e).p = e := rfl
theorem r5_c (e : R4) : (r5Of e).c = e.p.p.p.p.c := rfl
theorem r5_PT (e : R4) : (r5Of e).PT = e.p.p.p.p.PT := rfl
theorem r5_BL (e : R4) : (r5Of e).BL = e.p.p.p.p.BL := rfl
theorem r5_VF (e : R4) : (r5Of e).VF = e.p.p.p.p.VF := rfl
theorem r5_rt (e : R4) :
    (r5Of e).rt = #[mkDT5 e.p.p.p.p e.p.p.p.p.st.t, mkDT5 e.p.p.p.p e.p.p.p.p.st.h, mkDT5 e.p.p.p.p e.p.p.p.p.st.b] := rfl
theorem r5_rmax (e : R4) : (r5Of e).rmax = (Array.range (e.p.p.p.p.cf.LL + 1)).foldl (fun a l =>
    max a (SI.magI e.p.p.p.p.B0.r[l]! + SI.pt (hQ5 e.p.p.p.p.iv) * (SI.magI e.p.p.p.p.B0.r1[l]! + SI.pt (hQ5 e.p.p.p.p.iv) *
      (SI.magI e.p.p.p.p.B0.r2[l]! + SI.pt (hQ5 e.p.p.p.p.iv) * SI.magI e.p.p.p.p.BI.r3[l]!))).hi) 0 := rfl
theorem r5_bvt (e : R4) :
    (r5Of e).bvt = bvtB (bvals5 e.p.p.p.p ((Array.range (e.p.p.p.p.cf.LL + 1)).map (fun l => SI.sqrt e.p.p.p.p.B0.W[l]!))) := rfl
theorem r5_phi0 (e : R4) : (r5Of e).phi0 = vsmul e.p.p.p.p.c (nrm2F e 0) e.p.p.p.p.VF[0]! := rfl
theorem r5_sq0 (e : R4) : (r5Of e).sq0 = TM.sqrt e.p.p.p.p.c (frDenF e.p.p.p 0) := rfl
theorem r5_thq0 (e : R4) : (r5Of e).thq =
    idI (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaF e k) (thetaF e k)) 0)) / s1ef5 e).hi := by
  unfold r5Of; rfl
theorem r5_thB (e : R4) : (r5Of e).thB = thBDK5 e + thBtr5 e := rfl
theorem r5_efB0 (e : R4) : (r5Of e).efB = idI (SI.pt e.ef * (SI.one + SI.pt e.ef) / (SI.one - SI.pt e.ef)).hi := rfl
theorem r5_u0b (e : R4) : (r5Of e).u0b =
    TM.lower (r5Of e).c (vdot (r5Of e).c (r5Of e).phi0 (r5Of e).bvt) - umul (umul sq2C5 (thetaF e 0)) (vnorm (r5Of e).c (r5Of e).bvt) :=
  rfl
theorem r5_rho0 (e : R4) :
    (r5Of e).rho = idI (SI.one + e.p.cQ2 / (SI.pt (lloF e.p 0) - SI.pt e.p.taus) / SI.pt (lloF e.p 0)).hi := rfl
theorem r5_ebs0 (e : R4) : (r5Of e).ebs = idI (expPt (cdQ (SI.mag e.p.p.p.p.kb * hQ5 e.p.p.p.p.iv))).hi := rfl
theorem r5_rQm (e : R4) : (r5Of e).rQm = max (r5Of e).rmax e.p.tc.rQ := rfl
theorem r5_rTf (e : R4) :
    (r5Of e).rTf = (SI.pt (r5Of e).rQm * (SI.one + (SI.pt e.p.cQs + SI.pt e.p.taus) / SI.pt (lloF e.p 0))).hi := rfl
theorem r5_Rq (e : R4) : (r5Of e).Rq = (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
    max a (vnorm (r5Of e).c (vdm (r5Of e).c (r5Of e).rt[tau]! (vlnF e l)) + umul (umul (r5Of e).rmax sq2C5) (thetaF e l) +
      (SI.pt (r5Of e).rQm * (SI.pt e.p.cQs + SI.pt e.p.taus) / SI.pt (lloF e.p l)).hi)) a) 0 := rfl
theorem r5_Tqa (e : R4) : (r5Of e).Tqa = (List.range' 0 4).foldl (fun a l =>
    let res := (vtmv e.p.p.p.p.c e.p.p.p.p.PT e.p.p.p.p.BL #[Kind.TX, Kind.TY] (vlnF e l)).1
    (List.range' 0 2).foldl (fun a q =>
      max a (vnorm e.p.p.p.p.c res[q]! + umul (umul (lhiF e.p 0) sq2C5) (thetaF e l) + 2 * e.p.cQs)) a) 0 := rfl
theorem r5_thtr00 (e : R4) : (r5Of e).thtr0 = idI (SI.pt (thTrF e 0) / (SI.one - SI.pt (thTrF e 0))).hi := rfl
theorem r5_lhi0 (e : R4) : (r5Of e).lhi0 = lhiF e.p 0 := rfl
theorem r5_ct (e : R4) : (r5Of e).ct = e.p.ct := rfl
theorem r5_sc (e : R4) : (r5Of e).sc = e.p.sc := rfl

/-! ### stage 7: the mirror values -/

theorem c_eq (iv : IvData) : (E5 iv).c = ctxOf iv := by rw [r5_c, r4_p, r3_p, r2_p, r1_p, e0_c]
theorem PT_eq (iv : IvData) : (E5 iv).PT = PTOf iv := by rw [r5_PT, r4_p, r3_p, r2_p, r1_p, e0_PT]
theorem BL_eq (iv : IvData) : (E5 iv).BL = BLOf iv := by rw [r5_BL, r4_p, r3_p, r2_p, r1_p, e0_BL]
theorem VF_eq (iv : IvData) : (E5 iv).VF = VFOf iv := by rw [r5_VF, r4_p, r3_p, r2_p, r1_p, e0_VF]

theorem mkDT5_eq (iv : IvData) (lab : Array Nat) : mkDT5 (E0 iv) lab = mkDTOf iv lab := by
  rw [mkDT5_def, e0_B0, e0_BI, e0_c, e0_iv, hQ5_eq, mkDTOf_app]
theorem rt_eq (iv : IvData) : (E5 iv).rt = rtOf iv := by
  rw [r5_rt, r4_p, r3_p, r2_p, r1_p, e0_st, mkDT5_eq, mkDT5_eq, mkDT5_eq, rtOf_app]
theorem rmax_eq (iv : IvData) : (E5 iv).rmax = rmaxOf iv := by
  rw [r5_rmax, r4_p, r3_p, r2_p, r1_p, e0_cf, e0_B0, e0_BI, e0_iv, hQ5_eq, rmaxOf_app]

theorem rbm5_eq (iv : IvData) (x : Array SI) (s : Nat) : rbm5 (E0 iv) x s = rbmOf iv x s := by
  rw [rbm5_def, e0_st, rbmOf_app]
theorem gS5_eq (iv : IvData) (x y z : Nat) : gS5 (E0 iv) x y z = gSOf iv x y z := by
  rw [gS5_def, e0_iv, e0_cf, gSOf_app]
theorem bvals5_eq (iv : IvData) : bvals5 (E0 iv) (swlOf iv) = bvalsOf iv := by
  rw [bvals5_def, bvalsOf_app, e0_cf]
  simp (config := { zeta := false }) only [e0_st, e0_B0, e0_BI, e0_iv, hQ5_eq, e0_kb, gS5_eq, rbm5_eq]
theorem bvt_eq (iv : IvData) : (E5 iv).bvt = bvtOf iv := by
  rw [r5_bvt, r4_p, r3_p, r2_p, r1_p, e0_cf, e0_B0, ← swlOf_app, bvals5_eq, bvtOf_app]

theorem phi0_eq (iv : IvData) : (E5 iv).phi0 = phi0Of iv := by
  rw [r5_phi0, nrm2F_eq, r4_p, r3_p, r2_p, r1_p, e0_c, e0_VF, phi0Of_app]
theorem sq0_eq (iv : IvData) : (E5 iv).sq0 = sq0Of iv := by
  rw [r5_sq0, r4_p, r3_p, r2_p, frDenF_eq, r1_p, e0_c, sq0Of_app]
theorem thq_eq (iv : IvData) : (E5 iv).thq = thqOf iv := by
  rw [r5_thq0, idI_eq, s1ef5_eq, thqOf_app]
  simp only [thetaF_eq]
theorem thB_eq (iv : IvData) : (E5 iv).thB = thBOf iv := by
  rw [r5_thB, thBDK5_eq, thBtr5_eq, thBOf_app]
theorem efB_eq (iv : IvData) : (E5 iv).efB = efBOf iv := by
  rw [r5_efB0, idI_eq, ef_eq, efBOf_app]
theorem u0b_eq (iv : IvData) : (E5 iv).u0b = u0bOf iv := by
  rw [r5_u0b, c_eq, phi0_eq, bvt_eq, thetaF_eq, sq2C5_eq, u0bOf_app]
theorem rho_eq (iv : IvData) : (E5 iv).rho = rhoOf iv := by
  rw [r5_rho0, idI_eq, r4_p, cQ2_eq, lloF_eq, taus_eq, rhoOf_app]
theorem ebs_eq (iv : IvData) : (E5 iv).ebs = ebsOf iv := by
  rw [r5_ebs0, idI_eq, r4_p, r3_p, r2_p, r1_p, e0_kb, e0_iv, hQ5_eq, ebsOf_app]
theorem rQm_eq (iv : IvData) : (E5 iv).rQm = rQmOf iv := by
  rw [r5_rQm, rmax_eq, r4_p, tc_eq, rQmOf_app]
theorem rTf_eq (iv : IvData) : (E5 iv).rTf = rTfOf iv := by
  rw [r5_rTf, rQm_eq, r4_p, cQs_eq, taus_eq, lloF_eq, rTfOf_app]
theorem Rq_eq (iv : IvData) : (E5 iv).Rq = RqOf iv := by
  rw [r5_Rq, c_eq, rt_eq, rmax_eq, rQm_eq, r4_p, cQs_eq, taus_eq, sq2C5_eq, RqOf_app]
  simp only [vlnF_eq, thetaF_eq, lloF_eq]
theorem Tqa_eq (iv : IvData) : (E5 iv).Tqa = TqaOf iv := by
  rw [r5_Tqa, r4_p, r3_p, r2_p, r1_p, e0_c, e0_PT, e0_BL, lhiF_eq, cQs_eq, sq2C5_eq, TqaOf_app]
  simp (config := { zeta := false }) only [vlnF_eq, thetaF_eq]
theorem thtr0_eq (iv : IvData) : (E5 iv).thtr0 = thtr0Of iv := by
  rw [r5_thtr00, idI_eq, thTrF_eq, thtr0Of_app]
theorem lhi0_eq (iv : IvData) : (E5 iv).lhi0 = lhiOf iv 0 := by
  rw [r5_lhi0, r4_p, lhiF_eq]
theorem ct5_eq (iv : IvData) : (E5 iv).ct = ctOf iv := by
  rw [r5_ct, r4_p, ct_eq]
theorem sc5_eq (iv : IvData) : (E5 iv).sc = scOf iv := by
  rw [r5_sc, r4_p, sc_eq]

/-! ### stage 8: the class iteration -/

theorem iterStep5_eq (iv : IvData) : iterStep5 (E5 iv) = iterStep iv := by
  funext s i
  rw [iterStep5, iterStep_fun]
  simp only [c_eq, PT_eq, BL_eq, phi0_eq, kinds45_eq, qpoly5_eq]
  split
  next h => simp only [h]
  next qj h => simp only [h]

theorem it5_eq (iv : IvData) : it5 (E5 iv) = itOf iv := by
  rw [it5, itOf_fun]
  simp only [c_eq, phi0_eq, bvt_eq, PT_eq, BL_eq, kinds45_eq, qpoly5_eq, iterStep5_eq]
  split
  next h => simp only [h]
  next q0 h =>
    simp only [h]
    split
    next h2 => simp only [h2]
    next s h2 => simp only [h2]

/-! ### stage 9: the classes and their data -/

theorem cls5_eq (iv : IvData) (s : ItSt5) : cls5 (E5 iv) s = clsOf iv s := by
  rw [cls5_def, c_eq, rt_eq, clsOf_app]

theorem classData5_eq (iv : IvData) (s : ItSt5) (cl : Nat × Nat × VT × VT) :
    classData5 (E5 iv) s cl = classDataOf iv s cl := by
  obtain ⟨typ, pos, L1, LE⟩ := cl
  rw [classData5, classDataOf_app]
  simp only [c_eq, VF_eq, sq0_eq, r5_p, nrm2F_eq, thetaF_eq, sq2C5_eq, thq_eq]

theorem data05_eq (iv : IvData) (s : ItSt5) : data05 (E5 iv) s = data0Of iv s := by
  rw [data05_def, cls5_eq, data0Of_app, show classData5 (E5 iv) s = classDataOf iv s from funext (classData5_eq iv s)]

end G2Num.M0d
