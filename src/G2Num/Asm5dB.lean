/-
G2Num.Asm5dB (kernel-only; row in "Strip top assembly"): the strip top
assembly on TODAY's stage forms, cert_5c4_of_top_v0 (stmt_S5_eigs2, stmt_S10_classes3 and stmt_S11_pairs4, 
stmt_S12_c62, stmt_S13_c73, stmt_S14_parity2), for verdictOf. The final cert_5d4_of_top (DRAFT 1b64a20d §3) is this proof with
verdict5x_eq splitting verdict5x and the XOK forms of CertStmts13 taking XOK iv after HypC2 iv.
Copies byte for byte: src/G2NumX/CertStmts10.lean 7a8c6f8d, src/G2NumX/CertS8bStmts2.lean ceeec0f5 .
-/
import G2Num.Asm5dA
import G2NumX.CertStmts10
import G2NumX.CertS8bStmts2

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem cert_5c4_of_top_v0 (hE : stmt_S5_eigs2) (hC : stmt_S10_classes3) (hP : stmt_S11_pairs4) (hS12 : stmt_S12_c62)
    (hS13 : stmt_S13_c73) (hS14 : stmt_S14_parity2) :
    ∀ iv : IvData, iv.model = 4 → DataOK iv → DataCond5c iv → verdictOf iv = true →
      0 < J0F iv - hF iv ∧ ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv),
        ∃ (c : CertR) (m0 : ℕ), Faithful 4 J c ∧ Checklist c m0 := by
  intro iv hm hD hDC hv
  have hs := verdictOf_setupOk hv
  have hC2 := hypC2_of hm hD hDC hs
  refine ⟨pos_of_hypC hC2.1, ?_⟩
  intro J hJ
  obtain ⟨s, hs1, data0, hd0, etav, av, amv, hdf⟩ := verdictOf_wit hv
  obtain ⟨hCF2, hBF, hCVF, -⟩ := hC iv hC2 hv s hs1 data0 hd0 etav av amv hdf
  obtain ⟨c, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21⟩ :=
    hP iv hC2 hv s hs1 data0 hd0 etav av amv hdf hCF2 hBF J hJ
  obtain ⟨d12, d23, d34, d45, cnv, x22, hEig⟩ := hE iv hC2 hv J hJ
  obtain ⟨det, hdet1, hdet2⟩ := hS12 iv hC2.1 hv s hs1 data0 hd0 etav av amv hdf hCVF J hJ
  have hc7 := hS13 iv hC2 hv J hJ
  obtain ⟨hpar1, hpar2⟩ := hS14 iv hC2 hv J hJ
  exact cert_assemble4 J c p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    d12 d23 d34 d45 cnv x22 hEig det
    (fun d hd hmd => hdet1 d hd (by rw [← p21 d]; exact hmd))
    (fun d hd hmd => hdet2 d hd (by rw [← p21 d]; exact hmd))
    hc7 _ hpar1 hpar2

end G2Num.Cert5c

#print axioms G2Num.Cert5c.cert_5c4_of_top_v0
