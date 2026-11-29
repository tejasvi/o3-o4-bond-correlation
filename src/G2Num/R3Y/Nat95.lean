/-
G2Num.R3Y.Nat95: NATIVE REPLAY MODULE (extended small-J rerun, N = 3 small-J cover on the extended rerun core with the model-3 bIt fix; interval 95 of S3small_intervals_v1.tsv, L = 14; data module G2Num.S3smallc.Iv95 of
tree, unchanged since the core-c run). For the replay modules only; no kernel-only module may import it. Built with
--load-dynlib=libSJ3ry.so (replay family R3Y), rebuilt in this job from the pinned sources (the replay pins). The M0
equations are kernel-only (G2SJ.BridgeR4x, G2SJ.BridgeR3x).
-/
import G2Num.S3smallc.Iv95
import G2SJ.Stage3rxy

namespace G2Num.R3Y

theorem ok95 : (G2Num.CertSJ3Y.RC.checkIntervalCX G2Num.PilotS3c.iv95).ok = true := by native_decide

#print axioms ok95

end G2Num.R3Y
