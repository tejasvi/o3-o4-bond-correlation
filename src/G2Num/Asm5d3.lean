/-
G2Num.Asm5d3 (kernel-only; generated): the
strip's N = 3 assembly. cert_5d3_of_top : stmt_S5_eigs3_3 → stmt_S10_classes4_3 → stmt_S11_pairs5_3 → stmt_S12_c62_3 → stmt_S13_c74_3 →
stmt_S14_parity3_3 → stmt_cert_5d3 (cert_5d4_of_top at N = 3: verdict5x_ok gives verdictOf and XOK; HypC2_3 from the data conditions
with hRecoupling3_holds), cert_assemble3 (cert_assemble4 at N = 3) and link_5d3_of_parts : stmt_structural → stmt_cert_5d3 →
stmt_replay_link_5d3.
-/
import G2Num.CertStmtsAsm3
import G2Num.L5S0j3
import G2S4a.RecD

set_option autoImplicit false

noncomputable section

namespace G2Num.Cert5c

open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace

theorem sixjR_eq : G2Num.Link.sixjR = G2Num.SixJ.sixjInt := by
  funext a b c d e f
  rfl

theorem three0R_eq : G2Num.Link.three0R = G2S4a.three0R := by
  funext x y z
  rfl

theorem hRec3_proved (L : ℕ) : hRecoupling3 G2Num.Link.sixjR G2Num.Link.three0R L := by
  rw [sixjR_eq, three0R_eq]
  exact G2S4a.hRecoupling3_holds L

theorem hypC2_3_of {iv : IvData} (hm : iv.model = 3) (hD : DataOK iv) (hDC : DataCond5c iv) (hs : setupOk iv = true) :
    HypC2_3 iv :=
  ⟨⟨hm, hD, fun L => hRec3_proved L, hs⟩, hDC⟩

theorem pos_of_hypC3 {iv : IvData} (hC : HypC3 iv) : 0 < J0F iv - hF iv := J0hF_pos3 iv hC

theorem cert_assemble3 (J : ℝ) (c : CertR)
    (h1 : ∀ ty i, c.a2 ty i ≤ c.s2 * ahat 3 J ty i 2) (h2 : ∀ ty i, c.a4 ty i ≤ c.s4 * ahat 3 J ty i 4)
    (h3 : ∀ ty i, c.a3 ty i ≤ side ty * (c.s3 * ahat 3 J ty i 3))
    (h4 : ∀ d : PairD, d.topBottom → c.pp d ≤ pl 3 J d 2 - pl 3 J d 4)
    (h5 : ∀ d : PairD, d.topBottom → c.f0 d ≤ pl 3 J d 2 + pl 3 J d 4 + pl 3 J d 3)
    (h6 : ∀ d : PairD, d.valid → c.base d ≤ bsum 3 J d)
    (h7 : ∀ d : PairD, d.valid → ‖Q5 3 J (uTil 3 J d.tyL d.iL)‖ * ‖Q5 3 J (uTil 3 J d.tyR d.iR)‖ ≤ c.q55 d)
    (h8 : ∀ d : PairD, d.valid →
      ‖uTil 3 J d.tyL d.iL‖ * ‖epsL 3 J d.tyL d.iL‖ * ‖uTil 3 J d.tyR d.iR‖ * ‖epsL 3 J d.tyR d.iR‖ ≤ c.aa d)
    (h9 : ∀ d : PairD, d.valid → ratA 3 J d ≤ c.ra d) (h10 : ∀ d : PairD, d.valid → ratB 3 J d ≤ c.rb d)
    (h11 : c.s2 = 1 ∨ c.s2 = -1) (h12 : c.s3 = 1 ∨ c.s3 = -1) (h13 : c.s4 = 1 ∨ c.s4 = -1)
    (h14 : ∀ ty i, 0 < c.a2 ty i) (h15 : ∀ ty i, 0 < c.a4 ty i) (h16 : ∀ ty i, ty ≠ EType.h → 0 < c.a3 ty i)
    (h17 : ∀ d : PairD, d.topBottom → 0 < c.pp d) (h18 : ∀ d : PairD, d.topBottom → 0 < c.f0 d)
    (h19 : ∀ d : PairD, d.valid → c.q55 d * c.ra d ^ c.mth d + c.aa d * c.rb d ^ c.mth d < c.base d)
    (h20 : ∀ d : PairD, d.valid → c.mth d ≤ 1)
    (d12 d23 d34 d45 cnv x22 : ℝ)
    (hE : d12 ≤ lam 3 J 1 - lam 3 J 2 ∧ d23 ≤ lam 3 J 2 - lam 3 J 3 ∧ d34 ≤ lam 3 J 3 - lam 3 J 4 ∧
      d45 ≤ lam 3 J 4 - lam 3 J 5 ∧ cnv ≤ lam 3 J 2 + lam 3 J 4 - 2 * lam 3 J 3 ∧
      lam 3 J 2 ^ 2 / (lam 3 J 1 * lam 3 J 4) ≤ x22 ∧
      0 < d12 ∧ 0 < d23 ∧ 0 < d34 ∧ 0 < d45 ∧ 0 < cnv ∧ x22 < 1)
    (det : PairD → ℝ) (hdet1 : ∀ d : PairD, d.valid → d.m < c.mth d → det d ≤ pDet 3 J d)
    (hdet2 : ∀ d : PairD, d.valid → d.m < c.mth d → 0 < det d)
    (hc7 : ∀ i i' : ℕ, 0 < c7det 3 J i i') (par : ℝ)
    (hpar1 : ⟪phi 3 J 3, flipL 3 (phi 3 J 3)⟫_ℝ ≤ par) (hpar2 : par < 1) :
    ∃ (c' : CertR) (m0 : ℕ), Faithful 3 J c' ∧ Checklist c' m0 := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := hE
  refine ⟨CertR.mk d12 d23 d34 d45 cnv x22 par c.s2 c.s3 c.s4 c.a2 c.a4 c.a3 c.pp c.f0 c.base c.q55 c.aa c.ra c.rb c.mth det
      (fun i i' => c7det 3 J i i'), 1, ?_, ?_⟩
  · exact ⟨e1, e2, e3, e4, e5, e6, hpar1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hdet1, fun i i' => le_refl _⟩
  · exact ⟨e7, e8, e9, e10, e11, e12, hpar2, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, hdet2, hc7, le_refl 1⟩

theorem cert_5d3_of_top (hE : stmt_S5_eigs3_3) (hC : stmt_S10_classes4_3) (hP : stmt_S11_pairs5_3) (hS12 : stmt_S12_c62_3)
    (hS13 : stmt_S13_c74_3) (hS14 : stmt_S14_parity3_3) : stmt_cert_5d3 := by
  intro iv hm hD hDC hvx
  obtain ⟨hv, hx⟩ := G2Num.M0d.verdict5x_ok iv hvx
  have hs := verdictOf_setupOk hv
  have hC2 := hypC2_3_of hm hD hDC hs
  refine ⟨pos_of_hypC3 hC2.1, ?_⟩
  intro J hJ
  obtain ⟨s, hs1, data0, hd0, etav, av, amv, hdf⟩ := verdictOf_wit hv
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

theorem link_5d3_of_parts (hst : stmt_structural) (hcv : stmt_cert_5d3) : stmt_replay_link_5d3 := by
  intro iv hm hv hD hDC J hJ
  obtain ⟨hpos, hc⟩ := hcv iv hm hD hDC hv
  obtain ⟨c, m0, hF, hC⟩ := hc J hJ
  have hJ0 : 0 < J := lt_of_lt_of_le hpos hJ.1
  exact ⟨m0, hC.m0, crit_of_cert 3 J c m0 (hst 3 (Or.inl rfl) J hJ0) hF hC⟩

end G2Num.Cert5c

#print axioms G2Num.Cert5c.hRec3_proved
#print axioms G2Num.Cert5c.cert_assemble3
#print axioms G2Num.Cert5c.cert_5d3_of_top
#print axioms G2Num.Cert5c.link_5d3_of_parts
