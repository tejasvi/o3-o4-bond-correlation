/-
G2Num.R3Y.Nat104: NATIVE REPLAY MODULE (extended small-J rerun, N = 3 small-J cover on the extended rerun core with the model-3 bIt fix; interval 104 of S3small_intervals_v1.tsv, L = 14; data module G2Num.S3smallc.Iv104 of
tree, unchanged since the core-c run). For the replay modules only; no kernel-only module may import it. Built with
--load-dynlib=libSJ3ry.so (replay family R3Y), rebuilt in this job from the pinned sources (the replay pins). The M0
equations are kernel-only (G2SJ.BridgeR4x, G2SJ.BridgeR3x).
-/
import G2Num.S3smallc.Iv104
import G2SJ.Stage3rxy

namespace G2Num.R3Y

theorem ok104 : (G2Num.CertSJ3Y.RC.checkIntervalCX G2Num.PilotS3c.iv104).ok = true := by native_decide

#print axioms ok104

end G2Num.R3Y
