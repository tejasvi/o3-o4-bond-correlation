/-
G2Num.R5xN3F.Nat131: NATIVE REPLAY MODULE (N = 3 strip cover on the fixed core 5dXF (model-3 bIt fix); interval 131 of S4c_N3_intervals_v1.tsv, L = 27; data module G2Num.S4cN3t.Iv131, unchanged since
the core-c run). For the replay modules only; no kernel-only module may import it. Built with --load-dynlib=libCore5dXF.so (replay family R5xN3F),
rebuilt in this job from the pinned sources (the replay pins). The M0 equations are kernel-only.
-/
import G2Num.S4cN3t.Iv131

import G2Num.PilotFullCore5dXF

namespace G2Num.R5xN3F

theorem ok131 : G2Num.PilotF5d.verdict5xF G2Num.PilotF5c.ivT131 = true := by native_decide

#print axioms ok131


end G2Num.R5xN3F
