/-
G2Num.R4X.Nat106: NATIVE REPLAY MODULE (extended small-J rerun, N = 4 small-J cover on the extended rerun core; interval 106 of S4small_intervals_v1.tsv, L = 14; data module G2Num.S4smallc.Iv106 of
tree, unchanged since the core-c run). For the replay modules only; no kernel-only module may import it. Built with
--load-dynlib=libSJ4rx.so (replay family R4X), rebuilt in this job from the pinned sources (the replay pins). The M0
equations are kernel-only (G2SJ.BridgeR4x, G2SJ.BridgeR3x).
-/
import G2Num.S4smallc.Iv106
import G2SJ.Stage4rx

namespace G2Num.R4X

theorem ok106 : (G2Num.CertSJ4.RC.checkIntervalCX G2Num.PilotS4c.iv106).ok = true := by native_decide

#print axioms ok106

end G2Num.R4X
