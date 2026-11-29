/- generated (mode x2h) from S4L5Br.lean 8fa457fd -/
/-
G2SJ.S4L5Br : stmt_S4_L5 of the small-J skeleton (G2SJ.Spec4g), the twelve L5 rows of the small-J core c, from
frozen dischargers (the frozen set; the modules are byte copies, COPIES_SJ_v7_S4L5.sha256), all in
namespace G2Num.L5S: G2NumX.S4cBessel (bessel_kS, bessel_rS, bessel_J0S, ksS), G2NumX.S4cTrunc (tauInfS, cQS, rQS),
G2NumX.S4cTailsB (epsVS, dTXS, dTXYS) and G2NumX.S4cQb (QbS, RQbS).
-/
import G2SJ.Spec4h
import G2NumX.S4cQb

set_option autoImplicit false

namespace G2Num.CertSJ4.BL4

theorem S4_L5_holds : stmt_S4_L5 :=
  ⟨G2Num.L5S.bessel_kS_holds, G2Num.L5S.bessel_rS_holds, G2Num.L5S.bessel_J0S_holds, G2Num.L5S.ksS_holds,
    G2Num.L5S.epsVS_holds, G2Num.L5S.dTXS_holds, G2Num.L5S.dTXYS_holds, G2Num.L5S.tauInfS_holds, G2Num.L5S.cQS_holds,
    G2Num.L5S.QbS_holds, G2Num.L5S.RQbS_holds, G2Num.L5S.rQS_holds⟩

end G2Num.CertSJ4.BL4
