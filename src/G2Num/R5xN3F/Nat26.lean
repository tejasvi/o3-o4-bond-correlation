/-
G2Num.R5xN3F.Nat26: NATIVE REPLAY MODULE (N = 3 strip cover on the fixed core 5dXF (model-3 bIt fix); interval 26 of S4c_N3_intervals_v1.tsv, L = 17; data module G2Num.S4cN3t.Iv26, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dXF.so (replay family R5xN3F),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN3t.Iv26

import G2Num.PilotFullCore5dXF

namespace G2Num.R5xN3F

theorem ok26 : G2Num.PilotF5d.verdict5xF G2Num.PilotF5c.ivT26 = true := by native_decide

#print axioms ok26


end G2Num.R5xN3F
