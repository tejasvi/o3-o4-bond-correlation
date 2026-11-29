/-
G2Num.R5xN4.Nat95: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 95 of S4c_N4_intervals_v1.tsv, L = 24; data module G2Num.S4cN4c.Iv95, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv95
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok95 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv95 = true := by native_decide

#print axioms ok95

theorem ds95 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv95 = true := by native_decide

#print axioms ds95

end G2Num.R5xN4
