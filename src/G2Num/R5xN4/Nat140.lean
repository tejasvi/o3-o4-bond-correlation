/-
G2Num.R5xN4.Nat140: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 140 of S4c_N4_intervals_v1.tsv, L = 28; data module G2Num.S4cN4c.Iv140, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv140
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok140 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv140 = true := by native_decide

#print axioms ok140

theorem ds140 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv140 = true := by native_decide

#print axioms ds140

end G2Num.R5xN4
