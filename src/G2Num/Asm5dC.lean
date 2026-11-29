/-
G2Num.Asm5dC (kernel-only): the
strip's per-core statement for core 5d with the extra conjunct, stmt_cert_5d4, and its top assembly cert_5d4_of_top on the restaged
cascade forms of CertStmts13 (26949a10): Asm5dB's proof with verdict5x_ok (M0dX) giving verdictOf iv = true and XOK iv,
and XOK iv passed after HypC2 iv to stmt_S5_eigs3, stmt_S10_classes4, stmt_S11_pairs5, stmt_S13_c74 and stmt_S14_parity3.
-/
import G2Num.Asm5dB
import G2Num.M0dX

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

/-- the per-core statement for the strip core 5d (model 4) with the extra conjunct: a true verdict5x certifies the interval -/
def stmt_cert_5d4 : Prop :=
  ∀ iv : IvData, iv.model = 4 → DataOK iv → DataCond5c iv → G2Num.PilotF5d.verdict5x iv = true →
    0 < J0F iv - hF iv ∧ ∀ J ∈ Set.Icc (J0F iv - hF iv) (J0F iv + hF iv), ∃ (c : CertR) (m0 : ℕ), Faithful 4 J c ∧ Checklist c m0

/-- **the strip top assembly** on the restaged cascade forms -/
theorem cert_5d4_of_top (hE : stmt_S5_eigs3) (hC : stmt_S10_classes4) (hP : stmt_S11_pairs5) (hS12 : stmt_S12_c62)
    (hS13 : stmt_S13_c74) (hS14 : stmt_S14_parity3) : stmt_cert_5d4 := by
  intro iv hm hD hDC hvx
  obtain ⟨hv, hx⟩ := G2Num.M0d.verdict5x_ok iv hvx
  have hs := verdictOf_setupOk hv
  have hC2 := hypC2_of hm hD hDC hs
  refine ⟨pos_of_hypC hC2.1, ?_⟩
  intro J hJ
  obtain ⟨s, hs1, data0, hd0, etav, av, amv, hdf⟩ := verdictOf_wit hv
  obtain ⟨hCF2, hBF, hCVF, -⟩ := hC iv hC2 hx hv s hs1 data0 hd0 etav av amv hdf
  obtain ⟨c, p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11, p12, p13, p14, p15, p16, p17, p18, p19, p20, p21⟩ :=
    hP iv hC2 hx hv s hs1 data0 hd0 etav av amv hdf hCF2 hBF J hJ
  obtain ⟨d12, d23, d34, d45, cnv, x22, hEig⟩ := hE iv hC2 hx hv J hJ
  obtain ⟨det, hdet1, hdet2⟩ := hS12 iv hC2.1 hv s hs1 data0 hd0 etav av amv hdf hCVF J hJ
  have hc7 := hS13 iv hC2 hx hv J hJ
  obtain ⟨hpar1, hpar2⟩ := hS14 iv hC2 hx hv J hJ
  exact cert_assemble4 J c p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 p12 p13 p14 p15 p16 p17 p18 p19 p20
    d12 d23 d34 d45 cnv x22 hEig det
    (fun d hd hmd => hdet1 d hd (by rw [← p21 d]; exact hmd))
    (fun d hd hmd => hdet2 d hd (by rw [← p21 d]; exact hmd))
    hc7 _ hpar1 hpar2

end G2Num.Cert5c

#print axioms G2Num.Cert5c.cert_5d4_of_top
