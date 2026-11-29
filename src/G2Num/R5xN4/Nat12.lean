/-
G2Num.R5xN4.Nat12: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 12 of S4c_N4_intervals_v1.tsv, L = 15; data module G2Num.S4cN4c.Iv12, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv12
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok12 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv12 = true := by native_decide

#print axioms ok12

theorem ds12 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv12 = true := by native_decide

#print axioms ds12

end G2Num.R5xN4
