/-
G2Num.R5xN4.Nat108: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 108 of S4c_N4_intervals_v1.tsv, L = 25; data module G2Num.S4cN4c.Iv108, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv108
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok108 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv108 = true := by native_decide

#print axioms ok108

theorem ds108 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv108 = true := by native_decide

#print axioms ds108

end G2Num.R5xN4
