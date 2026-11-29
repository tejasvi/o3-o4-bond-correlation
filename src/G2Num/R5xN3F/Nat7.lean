/-
G2Num.R5xN3F.Nat7: NATIVE REPLAY MODULE (N = 3 strip cover on the fixed core 5dXF (model-3 bIt fix); interval 7 of S4c_N3_intervals_v1.tsv, L = 14; data module G2Num.S4cN3t.Iv7, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dXF.so (replay family R5xN3F),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN3t.Iv7

import G2Num.PilotFullCore5dXF

namespace G2Num.R5xN3F

theorem ok7 : G2Num.PilotF5d.verdict5xF G2Num.PilotF5c.ivT7 = true := by native_decide

#print axioms ok7


end G2Num.R5xN3F
