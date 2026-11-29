/-
G2Num.Asm5d3 (kernel-only; generated): the
strip's N = 3 assembly. cert_5d3_of_topF : stmt_S5_eigs3_3F → stmt_S10_classes4_3F → stmt_S11_pairs5_3F → stmt_S12_c62_3F → stmt_S13_c74_3F →
stmt_S14_parity3_3F → stmt_cert_5d3F (cert_5d4_of_top at N = 3: verdict5x_okF gives verdictOfF and XOKF; HypC2_3 from the data conditions
with hRecoupling3_holds), cert_assemble3 (cert_assemble4 at N = 3) and link_5d3_of_partsF : stmt_structural → stmt_cert_5d3F →
stmt_replay_link_5d3F.
-/
import G2Num.CertStmtsAsm3F
import G2Num.L5S0j3
import G2S4a.RecD
import G2Num.Asm5d3
import G2Num.CertStmtsSt3F
import G2Num.M0dXF
import G2Num.Asm5dAF

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace







theorem cert_5d3_of_topF (hE : stmt_S5_eigs3_3F) (hC : stmt_S10_classes4_3F) (hP : stmt_S11_pairs5_3F) (hS12 : stmt_S12_c62_3F)
    (hS13 : stmt_S13_c74_3F) (hS14 : stmt_S14_parity3_3F) : stmt_cert_5d3F := by
  intro iv hm hD hDC hvx
  obtain ⟨hv, hx⟩ := G2Num.M0d.verdict5x_okF iv hvx
  have hs := verdictOf_setupOkF hv
  have hC2 := hypC2_3_of hm hD hDC hs
  refine ⟨pos_of_hypC3 hC2.1, ?_⟩
  intro J hJ
  obtain ⟨s, hs1, data0, hd0, etav, av, amv, hdf⟩ := verdictOf_witF hv
  obtain ⟨hCF2, hBF, hCVF, -⟩ := hC iv hC2 hx hv s hs1 data0 hd0 etav av amv hdf
  obtain ⟨c, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21⟩ :=
    hP iv hC2 hx hv s hs1 data0 hd0 etav av amv hdf hCF2 hBF J hJ
  obtain ⟨d12, d23, d34, d45, cnv, x22, hEig⟩ := hE iv hC2 hx hv J hJ
  obtain ⟨det, hdet1, hdet2⟩ := hS12 iv hC2.1 hv s hs1 data0 hd0 etav av amv hdf hCVF J hJ
  have hc7 := hS13 iv hC2 hx hv J hJ
  obtain ⟨hpar1, hpar2⟩ := hS14 iv hC2 hx hv J hJ
  exact cert_assemble3 J c p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    d12 d23 d34 d45 cnv x22 hEig det
    (fun d hd hmd => hdet1 d hd (by rw [← p21 d]; exact hmd))
    (fun d hd hmd => hdet2 d hd (by rw [← p21 d]; exact hmd))
    hc7 _ hpar1 hpar2

theorem link_5d3_of_partsF (hst : stmt_structural) (hcv : stmt_cert_5d3F) : stmt_replay_link_5d3F := by
  intro iv hm hv hD hDC J hJ
  obtain ⟨hpos, hc⟩ := hcv iv hm hD hDC hv
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 3 J c m0 (hst 3 (Or.inl rfl) J hJ0) hF hC⟩

end G2Num.Cert5c

#print axioms G2Num.Cert5c.hRec3_proved
#print axioms G2Num.Cert5c.cert_assemble3
#print axioms G2Num.Cert5c.cert_5d3_of_topF
#print axioms G2Num.Cert5c.link_5d3_of_partsF
