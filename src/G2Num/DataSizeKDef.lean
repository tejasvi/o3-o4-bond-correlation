/-
G2Num.DataSizeKDef (executable, core Lean only
): the data-size condition of a core-5c interval in a form that the kernel decides cheaply. dataSizeK is dataSizeB
(G2Num.DataSize5c) with sizeF d in place of every (unpackI d).size (the size unpackI produces, read off the packing parameters) and
countAdm L in place of nSOf iv (the number of admissible label triples, which is the number of cut states). G2Num.DataSizeKSpec proves
dataSizeK iv = dataSizeB iv.
-/
import G2Num.PilotFullCore5c

namespace G2Num.PilotF5c

/-- the size of unpackI d, read off the packing: min count (chunks · values per chunk) -/
def sizeF (d : PackedData) : Nat := min d.count (d.chunks.length * (8192 / d.width))

/-- the number of label triples (t, h, b) with labels at most L that pass admB -/
def countAdm (L : Nat) : Nat :=
  ((List.range (L + 1)).map fun t => ((List.range (L + 1)).map fun h =>
    ((List.range (L + 1)).map fun b => if G2Num.StripS.admB t h b then 1 else 0).sum).sum).sum

/-- dataSizeB with sizeF and countAdm (the kernel decides it without unpacking the frames or building the structure) -/
def dataSizeK (iv : IvData) : Bool :=
  decide (iv.j0Exp ≤ Q) && decide (iv.hExp ≤ Q) && (sizeF iv.frames == 12 * countAdm iv.L) &&
    (if iv.model == 3 then
      decide (2 * (iv.L + 59 + 2) ≤ sizeF iv.iLo) && decide (2 * (iv.L + 89 + 1) ≤ sizeF iv.iHi) &&
        decide (2 * (2 * iv.L + 2) ≤ sizeF iv.iMid)
    else
      decide (2 * (iv.L + 59 + 3) ≤ sizeF iv.iLo) && decide (2 * (iv.L + 89 + 2) ≤ sizeF iv.iHi) &&
        decide (2 * (2 * iv.L + 3) ≤ sizeF iv.iMid))

end G2Num.PilotF5c
