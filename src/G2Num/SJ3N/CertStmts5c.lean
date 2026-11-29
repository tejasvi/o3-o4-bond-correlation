/- G2Num.SJ3N.CertStmts5c (generated from G2Num.CertStmts5c; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.CertMirrorS3cc
import G2Num.L5StmtsFSJ
import G2Num.L5StmtsF3
import G2NumX.S3cBessel
import G2Num.TransposeSoundS3c
import G2Num.ExpSoundS3c
import G2S4a.RecD
import G2S4a.Char3
import G2S4a.MOGen
import G2S4a.TriN3

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

open G2Num.CertS3c

def nSt (iv : IvData) : ℕ := nAdm iv.L

def stE (iv : IvData) : Fin (nSt iv) → Fin 3 → ℕ := stRep iv.L

def cR (iv : IvData) : ℝ := (iv.cwQ : ℝ) / 2 ^ Q

def kapR (iv : IvData) : ℝ := (iv.kapQ : ℝ) / 2 ^ Q

/-- the positive part c₊ of the scale (what the small-J families carry) -/
def cP (iv : IvData) : ℝ := max (cR iv) 0

/-- casts (stated with core 5c's Q) at the small-J Q -/
theorem J0Qs3_castS (iv : IvData) (h : iv.j0Exp ≤ Q) :
    ((G2Num.L5S3.J0Qs3 iv : ℤ) : ℝ) = G2Num.LinkS3c.J0S3 iv * 2 ^ Q :=
  G2Num.L5S3.J0Qs3_cast iv h

theorem hQs3_castS (iv : IvData) (h : iv.hExp ≤ Q) :
    ((G2Num.L5S3.hQs3 iv : ℤ) : ℝ) = G2Num.LinkS3c.hS3 iv * 2 ^ Q :=
  G2Num.L5S3.hQs3_cast iv h

def InI (iv : IvData) (t : ℝ) : Prop := |t| * 2 ^ Q ≤ (G2Num.L5S3.hQs3 iv : ℝ)

end G2Num.CertSJ3N.M
