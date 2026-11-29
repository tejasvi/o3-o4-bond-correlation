/- patched from AsmSJ3Yi.lean 5faea094 with (2 replacements) -/
/- generated from G2SJ.AsmSJ4i 3abb584c (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/-
G2SJ.AsmSJ4i (the small-J cert chain, N = 4, route (A)): the assembly. strip top assembly
(G2Num.Asm5dB cert_5c4_of_top_v0) on the small-J stage forms: M0 gives the staged verdict and XOK_SJ from the rerun core's
report, HypSJ follows from the data conditions, the verdict's setup check and the L ≤ 59 conjunct of XOK_SJ, and the stage
conclusions S5', S10-S14 and the flip facts assemble the certificate (cert_assemble4). Then stmt_assembly4i, and the per-core
statement stmt_cert_SJ4 from the closed stages with S10 (port) as the one named hypothesis (S13 follows from it).
-/
import G2Num.SJ3Y.AsmGen3X
import G2SJ.ClosedSJ3YjH
import G2SJ.BridgeR3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.ASM

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

theorem verdictOfB_setupOk {iv : IvData} (h : verdictOfB iv = true) : setupOk iv = true := by
  unfold verdictOfB at h
  simp only [Bool.and_eq_true] at h
  exact h.1

theorem L59_of_X {iv : IvData} (hX : XOK_SJ iv) : iv.L ≤ 59 := by
  have h := (BRX.xok_parts hX).1
  unfold extraOkOf_SJ at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem pos_of_hyp {iv : IvData} (hH : HypSJ iv) : 0 < J0S3 iv - hS3 iv := by
  have hQp : (0 : ℝ) < 2 ^ Q := by positivity
  have hE : iv.hExp ≤ Q := (S0b.setup_facts iv hH.2.2.1).2.1
  have hq := P14.hQ_castS8 iv hE
  have hq0 : (0 : ℝ) ≤ (((s0Of iv).hq : ℤ) : ℝ) := by exact_mod_cast P14.hQ_nonneg iv
  have hS0 : 0 ≤ G2Num.LinkS3c.hS3 iv := by
    rw [hq] at hq0
    exact nonneg_of_mul_nonneg_left hq0 hQp
  exact P14.J_pos hH ⟨le_refl _, by linarith⟩

/-- ★ the small-J top assembly over the stage forms of Spec4h/Spec4i -/
theorem cert_SJ3_of_top (h0 : stmt_M0) (hE : stmt_S5_eigs) (hC : stmt_S10_classes3) (hP : stmt_S11_pairs4)
    (hS12 : stmt_S12_c6) (hS13 : stmt_S13_c7) (hS14 : stmt_S14_parity) (hFl : stmt_flip_SJ3) : stmt_cert_SJ3 := by
  intro iv hok hD hR
  obtain ⟨hv, hX⟩ := h0 iv hok
  have hH : HypSJ iv := ⟨hD, hR, verdictOfB_setupOk hv, L59_of_X hX⟩
  refine ⟨pos_of_hyp hH, ?_⟩
  intro J hJ
  obtain ⟨s, data0, etav, av, amv, hs1, hd0, hdf⟩ := P14.verdict_some hv
  obtain ⟨hCF2, hBF, hCVF, -⟩ := hC iv hH hX hv s hs1 data0 hd0 etav av amv hdf
  obtain ⟨c, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21⟩ :=
    hP iv hH hX hv s hs1 data0 hd0 etav av amv hdf hCF2 hBF J hJ
  obtain ⟨d12, d23, d34, d45, cnv, x22, hEig⟩ := hE iv hH hX hv J hJ
  obtain ⟨det, hdet1, hdet2⟩ := hS12 iv hH hv s hs1 data0 hd0 etav av amv hdf hCVF J hJ
  have hc7 := hS13 iv hH hX hv J hJ
  obtain ⟨hpar1, hpar2⟩ := hS14 iv hH hX (hFl iv hH) hv J hJ
  exact cert_assemble3 J c p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    d12 d23 d34 d45 cnv x22 hEig det
    (fun d hd hmd => hdet1 d hd (by rw [← p21 d]; exact hmd))
    (fun d hd hmd => hdet2 d hd (by rw [← p21 d]; exact hmd))
    hc7 _ hpar1 hpar2

/-- ★ **assembly** (route A): the stage facts give the per-core statement -/
theorem assembly3i_holds : stmt_assembly3i :=
  fun hM0 _ _ _ hFl _ _ _ _ _ _ hS10 hS11 hS12 hS13 hS14 hE => cert_SJ3_of_top hM0 hE hS10 hS11 hS12 hS13 hS14 hFl

/-- ★ the small-J per-core statement, N = 3, over the fixed core CertSJ3Y: from S10 (small-J port), the S4 rows
(S3c rows; byte copy pending) and the T3 statements of as named hypotheses;
M0, S2, S3, S5', S5, S6, S11, S12, S13, S14 and the assembly are proved -/
theorem cert_SJ3_of_T3 (h0a : stmt_S0_vtmv) (h0b : stmt_S0_applyK) (h0c : stmt_S0_dense) (h1 : stmt_S1_frame)
    (hFl : stmt_flip_SJ3) (hE : stmt_stE_isEnum3) (hVF : stmt_VF_encl3) (h4 : stmt_S4_L5) (h10 : stmt_S10_classes3) :
    stmt_cert_SJ3 := by
  haveI : T3Iso := ⟨hE, hVF⟩
  exact cert_SJ3_of_top BRX.M0_holds (P5.S5_eigs_of h0b h0c h1 h4) h10 (CLI.S11_of_i h0b h0c h1 h4) (CL.S12_of hE)
    (CLI.S13_of_i h0a h0b h0c h1 h4 h10) (CLJ.S14_of_j h0b h0c h1 h4) hFl

end G2Num.CertSJ3Y.ASM

#print axioms G2Num.CertSJ3Y.ASM.assembly3i_holds
#print axioms G2Num.CertSJ3Y.ASM.cert_SJ3_of_T3
