/-
G2Num.R5xN4.Nat111: NATIVE REPLAY MODULE (N = 4 strip cover on core 5d with the extra conjunct; interval 111 of S4c_N4_intervals_v1.tsv, L = 26; data module G2Num.S4cN4c.Iv111, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dX.so (replay family R5xN4),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN4c.Iv111
import G2Num.DataSize5c
import G2Num.PilotFullCore5dX

namespace G2Num.R5xN4

theorem ok111 : G2Num.PilotF5d.verdict5x G2Num.PilotF5c.iv111 = true := by native_decide

#print axioms ok111

theorem ds111 : G2Num.PilotF5c.dataSizeB G2Num.PilotF5c.iv111 = true := by native_decide

#print axioms ds111

end G2Num.R5xN4
