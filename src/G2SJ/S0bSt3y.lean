/- generated from G2SJ.S0bStH ff3f95f8 -/
/- generated (mode x2h) from S0bSt.lean e786ff78 -/
/-
G2SJ.S0bSt (kernel-only): the cut states of buildStruct3V L Lv (the small-J cores' structure) are those of
buildStruct L P (the strip's): both are the first loop, copied here as `stLoop` as in S3LeibStruct (d46cc4eb).
-/
import G2SJ.Spec3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y.S0b

/-- the first loop of buildStruct and buildStructV (the states (t, h, bb), labels ≤ L, admissible, lexicographic), copied -/
def stLoop (L : Nat) : Array Nat × Array Nat × Array Nat := Id.run do
  let n := L + 1
  let mut sidx : Array Nat := Array.replicate (n * n * n) 0
  let mut ts : Array Nat := #[]
  let mut hs : Array Nat := #[]
  let mut bs : Array Nat := #[]
  for t in [0:n] do
    for h in [0:n] do
      for b in [0:n] do
        if G2Num.StripS.admB t h b then
          sidx := sidx.set! ((t * n + h) * n + b) ts.size
          ts := ts.push t
          hs := hs.push h
          bs := bs.push b
  return (ts, hs, bs)

theorem bs_ts (L P' : Nat) : (G2Num.StripS.buildStruct L P').ts = (stLoop L).1 := rfl
theorem bs_hs (L P' : Nat) : (G2Num.StripS.buildStruct L P').hs = (stLoop L).2.1 := rfl
theorem bs_bs (L P' : Nat) : (G2Num.StripS.buildStruct L P').bs = (stLoop L).2.2 := rfl
theorem bsV_ts (L Lv P' : Nat) : (G2Num.StripS3v.buildStruct3V L Lv P').ts = (stLoop L).1 := rfl
theorem bsV_hs (L Lv P' : Nat) : (G2Num.StripS3v.buildStruct3V L Lv P').hs = (stLoop L).2.1 := rfl
theorem bsV_bs (L Lv P' : Nat) : (G2Num.StripS3v.buildStruct3V L Lv P').bs = (stLoop L).2.2 := rfl
theorem bs_nS (L P' : Nat) : (G2Num.StripS.buildStruct L P').nS = (stLoop L).1.size := rfl
theorem bsV_nS (L Lv P' : Nat) : (G2Num.StripS3v.buildStruct3V L Lv P').nS = (stLoop L).1.size := rfl

end G2Num.CertSJ3Y.S0b
