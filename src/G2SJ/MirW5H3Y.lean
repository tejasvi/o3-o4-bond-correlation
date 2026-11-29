/- patched from MirW5H3Y.lean eac55b9b with (0 replacements) -/
/- generated from G2SJ.MirW5H 7fa70e13 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from MirW5.lean a8a47e29 -/
/-
G2SJ.MirW5 : mirror names that core-5c S3/S5/S6 proofs read, over my staged records (G2SJ.Spec4g),
so that the transported proof text keeps its names: the Weinstein radius rr_k
and the interval square root of denlo_k of stage 3, and the separation check sepOkR of extraOkOf_SJ.
-/
import G2SJ.Spec3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

/-- the Weinstein radius rr_k = frRk_k/√(denlo_k/2^Q) of stage 3 -/
def rrOf (iv : IvData) (k : ℕ) : Int := (s3Of iv).rr[k]!

/-- the interval square root of denlo_k of stage 3 -/
def sqdOf (iv : IvData) (k : ℕ) : SI := (s3Of iv).sqd[k]!

/-- the separation check of extraOkOf_SJ: rr_k + lam5 < lower ρ_k for k < 4 -/
def sepOkOf (iv : IvData) : Bool := sepOkR (s0Of iv) (s1Of iv) (s3Of iv) (lam5Of iv)

end G2Num.CertSJ3Y
