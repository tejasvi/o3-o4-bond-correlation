/- patched from MirW4H3Y.lean d9782eb5 with (0 replacements) -/
/- generated from G2SJ.MirW4H b67d3f65 (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from MirW4.lean e76a7864 -/
/-
G2SJ.MirW4 (definitions, the small-J core c, N = 4): the names of the core-5c mirror (G2Num.CertMirror5c/b/c) that
frozen proofs of S11-S13 (the frozen set) read, over the stage records of G2SJ.Stage4, so that the ported
proofs (G2Num.SJ4.CertS11a-c, CertS12, CertS12b, CertS13) speak of the objects of the statements of G2SJ.Spec4g: each is the
staged function on the records of the interval (pairOf = pairS, pairLoopOf = pairLoopS, c6Of = c6S, c6StepOf = c6StepS,
devOf = devS, negcOf = negcS, clsOf = clsS, classDataOf = classDataS) or a field of a record (lhiOf, dyOf, edOf, rtOf, r51_3Of,
r51_4Of, x22_3Of, x22_4Of); the three (C3) checks of the staged signsOkS are ok2Of, ok3Of, ok4Of with the signs s2Of, s3sOf,
s4Of (the core-5c text, with the position iv.II + 1 of the deepest class in place of the constant II + 1 of core 5c).
-/
import G2SJ.Spec3y

set_option autoImplicit false

namespace G2Num.CertSJ3Y

open G2Num.PilotS3c

def pairOf (iv : IvData) (_s : ItSt) (_data : Array CData) (dX dY : CData) : PairRes := pairS (ctxOf iv) (s6Of iv) dX dY

def pairLoopOf (iv : IvData) (_s : ItSt) (data : Array CData) : Int × Int × Int × Nat × Array (Nat × Nat × Nat) :=
  pairLoopS (ctxOf iv) (s6Of iv) data

def devOf (iv : IvData) (s : ItSt) (data0 data : Array CData) (_etav av amv : Int) (i : Nat) : Int × Int :=
  devS (s0Of iv) (s5Of iv) (s10Of iv s data0) data av amv i

def c6StepOf (iv : IvData) (data : Array CData) (iX iY : Nat) (dX1 dXE : Int) (stt : C6St) (mm : Nat) : Option C6St :=
  c6StepS (s0Of iv) (s5Of iv) (phi0S (s0Of iv) (s6Of iv)) data iX iY dX1 dXE stt mm

def c6Of (iv : IvData) (s : ItSt) (data0 data : Array CData) (_etav av amv : Int) (need : Array (Nat × Nat × Nat)) :
    Option Bool :=
  c6S (s0Of iv) (s5Of iv) (s6Of iv) (s10Of iv s data0) data av amv need

def negcOf (iv : IvData) (s : ItSt) (data0 : Array CData) : Nat := negcS (s0Of iv) (s5Of iv) (s10Of iv s data0) s

def clsOf (iv : IvData) (s : ItSt) : Array (Nat × Nat × VT × VT) := clsS (s0Of iv) (s7Of iv) s

def classDataOf (iv : IvData) (s : ItSt) (cl : Nat × Nat × VT × VT) : Option CData :=
  classDataS (s0Of iv) (s1Of iv) (s6Of iv) s cl

def lhiOf (iv : IvData) (k : Nat) : Int := (s5Of iv).lhi[k]!
def dyOf (iv : IvData) (s : ItSt) (data0 : Array CData) : Int := (s10Of iv s data0).dy
def edOf (iv : IvData) (s : ItSt) (data0 : Array CData) : Int := (s10Of iv s data0).ed
def rtOf (iv : IvData) : Array DTM := (s7Of iv).rt
def r51_3Of (iv : IvData) : Int := (s6Of iv).r51_3
def r51_4Of (iv : IvData) : Int := (s6Of iv).r51_4
def x22_3Of (iv : IvData) : Int := (s6Of iv).x22_3
def x22_4Of (iv : IvData) : Int := (s6Of iv).x22_4

def s2Of (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 0).al[0]!.a0)
def s4Of (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 0).al[2]!.a0)
def s3sOf (iv : IvData) (data : Array CData) : Int := sgnC (TM.mid (findCOf data 0 (iv.II + 1)).al[1]!.a0)

def ok2Of (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s2Of data) d.al[0]!) > 0))
def ok4Of (c : Ctx) (data : Array CData) : Bool := data.all (fun d => decide (TM.lower c (TM.smulN (s4Of data) d.al[2]!) > 0))
def ok3Of (iv : IvData) (c : Ctx) (data : Array CData) : Bool :=
  data.all (fun d => sideOf d.typ == 0 || decide (TM.lower c (TM.smulN (s3sOf iv data * sideOf d.typ) d.al[1]!) > 0))

/-- the (C3) checks of the staged core (signsOkS) are the three checks of the core-5c mirror -/
theorem signsOk_parts (iv : IvData) (data : Array CData) (h : signsOkS (s0Of iv) data = true) :
    ok2Of (ctxOf iv) data = true ∧ ok3Of iv (ctxOf iv) data = true ∧ ok4Of (ctxOf iv) data = true := by
  unfold signsOkS at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

end G2Num.CertSJ3Y
