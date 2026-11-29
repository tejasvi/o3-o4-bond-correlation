/-
G2Num.R5xN4.Nat176: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 176 of S4c_N4_intervals_v1.tsv, L = 30; data module G2Num.S4cN4c.Iv176, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv176
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok176 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv176 = true := by native_decide

#print axioms ok176

theorem ds176 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv176 = true := by native_decide

#print axioms ds176

end G2Num.R5xN4
