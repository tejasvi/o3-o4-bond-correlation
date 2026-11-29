-- G2Num.M0d_CF: N3F copy of G2Num.M0d_C (the rename map: the dependency scan-dependent declarations kept and renamed, all others dropped (imported from G2Num.M0d_C), imports re-pointed, bIt expression replaced; the inverse transform gives back the source.
/-
G2Num.M0d_C (kernel-only; M0 for core 5d, part C: stages 7-9): every field of core 5d's record R5 (diagonal Taylor models of r, sup |r|,
the boundary vector, the interval-level values of stages 8-10), the iteration it5 and the class data data05, built from the mirror's
data, equal the mirror definitions of the same names (G2Num.Cert5c). Same method as parts A and B: generic lemmas on the builder by rfl
(fields whose value is a division or product at a projection head are stated through the identity abbreviation idI, so that the kernel
compares them syntactically; for thq, whose divisor is a square root, SI.div is also locally irreducible, so that the elaborator does
not evaluate the division either), mirror lemmas by rewriting only. The matches of the iteration are split on their discriminants.
-/
import G2Num.M0d_B
import G2Num.M0d_Def5F
import G2Num.M0d_C
import G2Num.M0d_AppF

set_option autoImplicit false

namespace G2Num.M0d

open G2Num.PilotF5c G2Num.Cert5c G2Num.PilotF5d

/- The elaborator must not evaluate interval divisions over symbolic records (a square-root divisor sends its whnf through Nat.mul by
2^256); proofs here never unfold SI.div, and the kernel ignores this attribute. -/
attribute [local irreducible] SI.div

abbrev E5F (iv : IvData) : R5 := r5OfF (E4 iv)





/-! ### stage 7 record (generic) -/

theorem r5_pF (e : R4) : (r5OfF e).p = e := rfl
theorem r5_cF (e : R4) : (r5OfF e).c = e.p.p.p.p.c := rfl
theorem r5_PTF (e : R4) : (r5OfF e).PT = e.p.p.p.p.PT := rfl
theorem r5_BLF (e : R4) : (r5OfF e).BL = e.p.p.p.p.BL := rfl
theorem r5_VFF (e : R4) : (r5OfF e).VF = e.p.p.p.p.VF := rfl
theorem r5_rtF (e : R4) :
    (r5OfF e).rt = #[mkDT5 e.p.p.p.p e.p.p.p.p.st.t, mkDT5 e.p.p.p.p e.p.p.p.p.st.h, mkDT5 e.p.p.p.p e.p.p.p.p.st.b] := rfl
theorem r5_rmaxF (e : R4) : (r5OfF e).rmax = (Array.range (e.p.p.p.p.cf.LL + 1)).foldl (fun a l =>
    max a (SI.magI e.p.p.p.p.B0.r[l]! + SI.pt (hQ5 e.p.p.p.p.iv) * (SI.magI e.p.p.p.p.B0.r1[l]! + SI.pt (hQ5 e.p.p.p.p.iv) *
      (SI.magI e.p.p.p.p.B0.r2[l]! + SI.pt (hQ5 e.p.p.p.p.iv) * SI.magI e.p.p.p.p.BI.r3[l]!))).hi) 0 := rfl
theorem r5_bvtF (e : R4) :
    (r5OfF e).bvt = bvtB (bvals5F e.p.p.p.p ((Array.range (e.p.p.p.p.cf.LL + 1)).map (fun l => SI.sqrt e.p.p.p.p.B0.W[l]!))) := rfl
theorem r5_phi0F (e : R4) : (r5OfF e).phi0 = vsmul e.p.p.p.p.c (nrm2F e 0) e.p.p.p.p.VF[0]! := rfl
theorem r5_sq0F (e : R4) : (r5OfF e).sq0 = TM.sqrt e.p.p.p.p.c (frDenF e.p.p.p 0) := rfl
theorem r5_thq0F (e : R4) : (r5OfF e).thq =
    idI (SI.sqrt (SI.pt ((List.range' 0 4).foldl (fun a k => a + umul (thetaF e k) (thetaF e k)) 0)) / s1ef5 e).hi := by
  unfold r5OfF; rfl
theorem r5_thBF (e : R4) : (r5OfF e).thB = thBDK5 e + thBtr5 e := rfl
theorem r5_efB0F (e : R4) : (r5OfF e).efB = idI (SI.pt e.ef * (SI.one + SI.pt e.ef) / (SI.one - SI.pt e.ef)).hi := rfl
theorem r5_u0bF (e : R4) : (r5OfF e).u0b =
    TM.lower (r5OfF e).c (vdot (r5OfF e).c (r5OfF e).phi0 (r5OfF e).bvt) - umul (umul sq2C5 (thetaF e 0)) (vnorm (r5OfF e).c (r5OfF e).bvt) :=
  rfl
theorem r5_rho0F (e : R4) :
    (r5OfF e).rho = idI (SI.one + e.p.cQ2 / (SI.pt (lloF e.p 0) - SI.pt e.p.taus) / SI.pt (lloF e.p 0)).hi := rfl
theorem r5_ebs0F (e : R4) : (r5OfF e).ebs = idI (expPt (cdQ (SI.mag e.p.p.p.p.kb * hQ5 e.p.p.p.p.iv))).hi := rfl
theorem r5_rQmF (e : R4) : (r5OfF e).rQm = max (r5OfF e).rmax e.p.tc.rQ := rfl
theorem r5_rTfF (e : R4) :
    (r5OfF e).rTf = (SI.pt (r5OfF e).rQm * (SI.one + (SI.pt e.p.cQs + SI.pt e.p.taus) / SI.pt (lloF e.p 0))).hi := rfl
theorem r5_RqF (e : R4) : (r5OfF e).Rq = (List.range' 0 4).foldl (fun a l => (List.range' 0 3).foldl (fun a tau =>
    max a (vnorm (r5OfF e).c (vdm (r5OfF e).c (r5OfF e).rt[tau]! (vlnF e l)) + umul (umul (r5OfF e).rmax sq2C5) (thetaF e l) +
      (SI.pt (r5OfF e).rQm * (SI.pt e.p.cQs + SI.pt e.p.taus) / SI.pt (lloF e.p l)).hi)) a) 0 := rfl
theorem r5_TqaF (e : R4) : (r5OfF e).Tqa = (List.range' 0 4).foldl (fun a l =>
    let res := (vtmv e.p.p.p.p.c e.p.p.p.p.PT e.p.p.p.p.BL #[Kind.TX, Kind.TY] (vlnF e l)).1
    (List.range' 0 2).foldl (fun a q =>
      max a (vnorm e.p.p.p.p.c res[q]! + umul (umul (lhiF e.p 0) sq2C5) (thetaF e l) + 2 * e.p.cQs)) a) 0 := rfl
theorem r5_thtr00F (e : R4) : (r5OfF e).thtr0 = idI (SI.pt (thTrF e 0) / (SI.one - SI.pt (thTrF e 0))).hi := rfl
theorem r5_lhi0F (e : R4) : (r5OfF e).lhi0 = lhiF e.p 0 := rfl
theorem r5_ctF (e : R4) : (r5OfF e).ct = e.p.ct := rfl
theorem r5_scF (e : R4) : (r5OfF e).sc = e.p.sc := rfl

/-! ### stage 7: the mirror values -/

theorem c_eqF (iv : IvData) : (E5F iv).c = ctxOf iv := by rw [r5_cF, r4_p, r3_p, r2_p, r1_p, e0_c]
theorem PT_eqF (iv : IvData) : (E5F iv).PT = PTOf iv := by rw [r5_PTF, r4_p, r3_p, r2_p, r1_p, e0_PT]
theorem BL_eqF (iv : IvData) : (E5F iv).BL = BLOf iv := by rw [r5_BLF, r4_p, r3_p, r2_p, r1_p, e0_BL]
theorem VF_eqF (iv : IvData) : (E5F iv).VF = VFOf iv := by rw [r5_VFF, r4_p, r3_p, r2_p, r1_p, e0_VF]

theorem rt_eqF (iv : IvData) : (E5F iv).rt = rtOf iv := by
  rw [r5_rtF, r4_p, r3_p, r2_p, r1_p, e0_st, mkDT5_eq, mkDT5_eq, mkDT5_eq, rtOf_app]
theorem rmax_eqF (iv : IvData) : (E5F iv).rmax = rmaxOf iv := by
  rw [r5_rmaxF, r4_p, r3_p, r2_p, r1_p, e0_cf, e0_B0, e0_BI, e0_iv, hQ5_eq, rmaxOf_app]

theorem bvals5_eqF (iv : IvData) : bvals5F (E0 iv) (swlOf iv) = bvalsOfF iv := by
  rw [bvals5_defF, bvalsOf_appF, e0_cf]
  simp (config := { zeta := false }) only [e0_st, e0_B0, e0_BI, e0_iv, hQ5_eq, e0_kb, gS5_eq, rbm5_eq]
theorem bvt_eqF (iv : IvData) : (E5F iv).bvt = bvtOfF iv := by
  rw [r5_bvtF, r4_p, r3_p, r2_p, r1_p, e0_cf, e0_B0, ← swlOf_app, bvals5_eqF, bvtOf_appF]

theorem phi0_eqF (iv : IvData) : (E5F iv).phi0 = phi0Of iv := by
  rw [r5_phi0F, nrm2F_eq, r4_p, r3_p, r2_p, r1_p, e0_c, e0_VF, phi0Of_app]
theorem sq0_eqF (iv : IvData) : (E5F iv).sq0 = sq0Of iv := by
  rw [r5_sq0F, r4_p, r3_p, r2_p, frDenF_eq, r1_p, e0_c, sq0Of_app]
theorem thq_eqF (iv : IvData) : (E5F iv).thq = thqOf iv := by
  rw [r5_thq0F, idI_eq, s1ef5_eq, thqOf_app]
  simp only [thetaF_eq]
theorem thB_eqF (iv : IvData) : (E5F iv).thB = thBOf iv := by
  rw [r5_thBF, thBDK5_eq, thBtr5_eq, thBOf_app]
theorem efB_eqF (iv : IvData) : (E5F iv).efB = efBOf iv := by
  rw [r5_efB0F, idI_eq, ef_eq, efBOf_app]
theorem u0b_eqF (iv : IvData) : (E5F iv).u0b = u0bOfF iv := by
  rw [r5_u0bF, c_eqF, phi0_eqF, bvt_eqF, thetaF_eq, sq2C5_eq, u0bOf_appF]
theorem rho_eqF (iv : IvData) : (E5F iv).rho = rhoOf iv := by
  rw [r5_rho0F, idI_eq, r4_p, cQ2_eq, lloF_eq, taus_eq, rhoOf_app]
theorem ebs_eqF (iv : IvData) : (E5F iv).ebs = ebsOf iv := by
  rw [r5_ebs0F, idI_eq, r4_p, r3_p, r2_p, r1_p, e0_kb, e0_iv, hQ5_eq, ebsOf_app]
theorem rQm_eqF (iv : IvData) : (E5F iv).rQm = rQmOf iv := by
  rw [r5_rQmF, rmax_eqF, r4_p, tc_eq, rQmOf_app]
theorem rTf_eqF (iv : IvData) : (E5F iv).rTf = rTfOf iv := by
  rw [r5_rTfF, rQm_eqF, r4_p, cQs_eq, taus_eq, lloF_eq, rTfOf_app]
theorem Rq_eqF (iv : IvData) : (E5F iv).Rq = RqOf iv := by
  rw [r5_RqF, c_eqF, rt_eqF, rmax_eqF, rQm_eqF, r4_p, cQs_eq, taus_eq, sq2C5_eq, RqOf_app]
  simp only [vlnF_eq, thetaF_eq, lloF_eq]
theorem Tqa_eqF (iv : IvData) : (E5F iv).Tqa = TqaOf iv := by
  rw [r5_TqaF, r4_p, r3_p, r2_p, r1_p, e0_c, e0_PT, e0_BL, lhiF_eq, cQs_eq, sq2C5_eq, TqaOf_app]
  simp (config := { zeta := false }) only [vlnF_eq, thetaF_eq]
theorem thtr0_eqF (iv : IvData) : (E5F iv).thtr0 = thtr0Of iv := by
  rw [r5_thtr00F, idI_eq, thTrF_eq, thtr0Of_app]
theorem lhi0_eqF (iv : IvData) : (E5F iv).lhi0 = lhiOf iv 0 := by
  rw [r5_lhi0F, r4_p, lhiF_eq]
theorem ct5_eqF (iv : IvData) : (E5F iv).ct = ctOf iv := by
  rw [r5_ctF, r4_p, ct_eq]
theorem sc5_eqF (iv : IvData) : (E5F iv).sc = scOf iv := by
  rw [r5_scF, r4_p, sc_eq]

/-! ### stage 8: the class iteration -/

theorem iterStep5_eqF (iv : IvData) : iterStep5 (E5F iv) = iterStep iv := by
  funext s i
  rw [iterStep5, iterStep_fun]
  simp only [c_eqF, PT_eqF, BL_eqF, phi0_eqF, kinds45_eq, qpoly5_eq]
  split
  next h => simp only [h]
  next qj h => simp only [h]

theorem it5_eqF (iv : IvData) : it5 (E5F iv) = itOfF iv := by
  rw [it5, itOf_funF]
  simp only [c_eqF, phi0_eqF, bvt_eqF, PT_eqF, BL_eqF, kinds45_eq, qpoly5_eq, iterStep5_eqF]
  split
  next h => simp only [h]
  next q0 h =>
    simp only [h]
    split
    next h2 => simp only [h2]
    next s h2 => simp only [h2]

/-! ### stage 9: the classes and their data -/

theorem cls5_eqF (iv : IvData) (s : ItSt5) : cls5 (E5F iv) s = clsOf iv s := by
  rw [cls5_def, c_eqF, rt_eqF, clsOf_app]

theorem classData5_eqF (iv : IvData) (s : ItSt5) (cl : Nat × Nat × VT × VT) :
    classData5 (E5F iv) s cl = classDataOf iv s cl := by
  obtain ⟨typ, pos, L1, LE⟩ := cl
  rw [classData5, classDataOf_app]
  simp only [c_eqF, VF_eqF, sq0_eqF, r5_pF, nrm2F_eq, thetaF_eq, sq2C5_eq, thq_eqF]

theorem data05_eqF (iv : IvData) (s : ItSt5) : data05 (E5F iv) s = data0Of iv s := by
  rw [data05_def, cls5_eqF, data0Of_app, show classData5 (E5F iv) s = classDataOf iv s from funext (classData5_eqF iv s)]

end G2Num.M0d
