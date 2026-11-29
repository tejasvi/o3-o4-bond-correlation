/- generated from G2SJ3.BridgeFS b0796ee5 -/
/-
G2SJ3.BridgeFS (the small-J S10 port): the staged final class data of Stage4 (deepS/deepFoldS, dataFS, devS
on the records, the forms of Spec4h's stmt_S10_classes3: deepFoldOf, dataFOf, ClassVecFacts) are my formula getters (deepOf,
deepFoldF, dataFF, devF of MirS10S), through the record lemmas of MirS10S (yv_eq, dy_eq, geo_eq, rTf_eq, yh_eq, nfzv_eq,
tfzh_eq, nfzh_eq, dvv_eq, RdY_eq) and the leaf identities (s5Of iv).lhi[0]! = lhiOf iv 0, (s6Of iv).theta[0]! = thetaOf iv 0,
(s0Of iv).II = iv.II.
-/
import G2SJ.MirS10S3y

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory

theorem s3_dRy_eq (iv : IvData) (s : ItSt) (d : Array CData) (av amv : Int) :
    dRyS (s5Of iv) (s10Of iv s d) av amv = dRyOf iv s d av amv := by
  unfold dRyS dRyOf
  rw [rTf_eq, yv_eq, show (s5Of iv).lhi[0]! = lhiOf iv 0 from rfl]

theorem s3_deepS_eq (iv : IvData) (s : ItSt) (d : Array CData) (arep : Int) :
    deepS (s5Of iv) (s6Of iv) (s10Of iv s d) arep = deepOf iv s d arep := by
  unfold deepS deepOf
  rw [yv_eq, dy_eq, show (s5Of iv).lhi[0]! = lhiOf iv 0 from rfl, show (s6Of iv).theta[0]! = thetaOf iv 0 from rfl]

theorem s3_deepFold_eq (iv : IvData) (s : ItSt) (d : Array CData) : deepFoldOf iv s d = deepFoldF iv s d := by
  unfold deepFoldOf deepFoldS deepFoldF
  simp only [s3_deepS_eq]
  rfl

theorem s3_dataF_eq (iv : IvData) (s : ItSt) (d : Array CData) (etav av amv : Int) :
    dataFOf iv s d etav av amv = dataFF iv s d etav av amv := by
  unfold dataFOf dataFS dataFF data1Of etahOf
  rw [geo_eq, s3_dRy_eq, yh_eq, rTf_eq, yv_eq, nfzv_eq, tfzh_eq, nfzh_eq, dy_eq,
    show (s5Of iv).lhi[0]! = lhiOf iv 0 from rfl, show (s0Of iv).II = iv.II from rfl]

theorem s3_devS_eq (iv : IvData) (s : ItSt) (data0 data : Array CData) (etav av amv : Int) (i : ℕ) :
    devS (s0Of iv) (s5Of iv) (s10Of iv s data0) data av amv i = devF iv s data0 data etav av amv i := by
  unfold devS devF
  rw [dvv_eq, dy_eq, RdY_eq, yv_eq, s3_dRy_eq, show (s5Of iv).lhi[0]! = lhiOf iv 0 from rfl,
    show (s0Of iv).II = iv.II from rfl]
  rfl

end G2Num.CertSJ3Y.S10
