/- generated from G2SJ3.BridgeS4iS 203b94c3 -/
/-
G2SJ3.BridgeS4iS (the small-J S10 port): my matrix-form spectral objects against G2SJ.Spec4i (799ee5a3, route
(A)), so that the final tree has one definition per concept.
- SM.eigvecR (StmtsS10b aa0e9791) is Spec4i's eigvecR (the same text), and phiS0 (S8OpS f33deb04) is Spec4i's phiS at l = 0: rfl.
- stmt_S5_schur4i gives my stmt_S5_schur4m (the lower half of its last conjunct) and the upper half eigR(X~ t, k) ≤ lhi_k, the
  input of the vertical classes at k = 0 (Vt4bS, hypothesis h0u) and of S8Pt at k = 1.
- stmt_S6_angles4i gives my stmt_S6_angles4m (φS = phiS iv l t).
The final S10_SJ statement takes stmt_S5_schur4i and stmt_S6_angles4i.
-/
import G2SJ.S8OpS3y
import G2SJ.Spec3yi

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

theorem s3_eigvecR_eq : @SM.eigvecR = @G2Num.CertSJ3Y.eigvecR := rfl

theorem s3_phiS0_eq (iv : IvData) (t : ℝ) : phiS0 iv t = G2Num.CertSJ3Y.phiS iv 0 t := rfl

theorem s3_S5m_of_S5i (h : stmt_S5_schur4i) : SM.stmt_S5_schur4m := by
  intro iv hH hX hF hP hG hT hS1 hS2 hO
  obtain ⟨h1, h2, h3⟩ := h iv hH hX hF hP hG hT hS1 hS2 hO
  exact ⟨h1, h2, fun t ht => ⟨(h3 t ht).1, (h3 t ht).2.1, fun k hk => ((h3 t ht).2.2 k hk).1⟩⟩

theorem s3_S6m_of_S6i (h : stmt_S6_angles4i) : SM.stmt_S6_angles4m := by
  intro iv hH hX hF hP hG hT hS1 hS2 hO hA t ht
  exact h iv hH hX hF hP hG hT hS1 hS2 hO hA t ht

/-- the upper half of the last conjunct of stmt_S5_schur4i: eigR(X~ t, k) ≤ lhi_k -/
theorem s3_eig_le_lhi_i (h : stmt_S5_schur4i) {iv : IvData} (hH : HypSJ iv) (hX : XOK_SJ iv) (hF : frameOk iv = true)
    (hP : pointOk iv = true) (hG : gapsOk iv = true) (hT : truncOk iv = true) (hS1 : schurOk1 iv = true)
    (hS2 : schurOk2 iv = true) (hO : orderOkOf iv = true) {t : ℝ} (ht : InI iv t) {k : ℕ} (hk : k < 4) :
    eigR (Xtil iv .S t) k ≤ (lhiOf iv k : ℝ) / 2 ^ Q :=
  (((h iv hH hX hF hP hG hT hS1 hS2 hO).2.2 t ht).2.2 k hk).2

end G2Num.CertSJ3Y.S10
