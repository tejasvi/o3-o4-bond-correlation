/-
G2NumX.S3cTransport (the small-J N = 3 core against core 5c): the interval arithmetic of G2Num.PilotSmallJ3c (namespace
PilotS3c) is byte-identical to core 5c's (PilotF5c): the same structure SI, the same operations, the same packed data. The field map
φ : PilotS3c.SI → PilotF5c.SI, ⟨lo, hi⟩ ↦ ⟨lo, hi⟩, preserves membership (by definition) and commutes with every operation, so
the core-5c enclosure lemmas (L5 templates) apply to the small-J N = 3 core's values (as G2NumX.S4cTransport for the small-J core c).
-/
import G2Num.L5BesselR
import G2Num.L5StmtsS3c
import G2Num.SISoundS3c

set_option autoImplicit false
set_option exponentiation.threshold 1024

noncomputable section

namespace G2Num.L5S3

/-- the field map of the intervals -/
def phiSI (a : G2Num.PilotS3c.SI) : G2Num.PilotF5c.SI := ⟨a.lo, a.hi⟩

/-- the field map of the packed data -/
def psiPD (d : G2Num.PilotS3c.PackedData) : G2Num.PilotF5c.PackedData := ⟨d.count, d.width, d.signed, d.chunks⟩

theorem phi_mem (a : G2Num.PilotS3c.SI) (x : ℝ) :
    G2Num.PilotS3c.SI.Mem a x ↔ G2Num.PilotF5c.SI.Mem (phiSI a) x := Iff.rfl

theorem phi_lo (a : G2Num.PilotS3c.SI) : (phiSI a).lo = a.lo := rfl
theorem phi_hi (a : G2Num.PilotS3c.SI) : (phiSI a).hi = a.hi := rfl

theorem phi_add (a b : G2Num.PilotS3c.SI) : phiSI (a + b) = phiSI a + phiSI b := rfl
theorem phi_sub (a b : G2Num.PilotS3c.SI) : phiSI (a - b) = phiSI a - phiSI b := rfl
theorem phi_neg (a : G2Num.PilotS3c.SI) : phiSI (-a) = -phiSI a := rfl
theorem phi_pt (x : ℤ) : phiSI (G2Num.PilotS3c.SI.pt x) = G2Num.PilotF5c.SI.pt x := rfl
theorem phi_ofInt (n : ℤ) : phiSI (G2Num.PilotS3c.SI.ofInt n) = G2Num.PilotF5c.SI.ofInt n := rfl
theorem phi_ofNat (n : ℕ) : phiSI (OfNat.ofNat n : G2Num.PilotS3c.SI) = (OfNat.ofNat n : G2Num.PilotF5c.SI) := rfl
theorem phi_hull (a b : G2Num.PilotS3c.SI) :
    phiSI (G2Num.PilotS3c.SI.hull a b) = G2Num.PilotF5c.SI.hull (phiSI a) (phiSI b) := rfl
theorem phi_smulN (n : ℤ) (a : G2Num.PilotS3c.SI) :
    phiSI (G2Num.PilotS3c.SI.smulN n a) = G2Num.PilotF5c.SI.smulN n (phiSI a) := by
  unfold G2Num.PilotS3c.SI.smulN G2Num.PilotF5c.SI.smulN phiSI
  dsimp only
  split_ifs <;> rfl
theorem phi_mul (a b : G2Num.PilotS3c.SI) : phiSI (a * b) = phiSI a * phiSI b := by
  show phiSI (G2Num.PilotS3c.SI.mul a b) = G2Num.PilotF5c.SI.mul (phiSI a) (phiSI b)
  unfold G2Num.PilotS3c.SI.mul G2Num.PilotF5c.SI.mul phiSI
  dsimp only
  split_ifs <;> rfl
theorem phi_div (a b : G2Num.PilotS3c.SI) : phiSI (a / b) = phiSI a / phiSI b := by
  show phiSI (G2Num.PilotS3c.SI.div a b) = G2Num.PilotF5c.SI.div (phiSI a) (phiSI b)
  unfold G2Num.PilotS3c.SI.div G2Num.PilotF5c.SI.div G2Num.PilotS3c.SI.divPos G2Num.PilotF5c.SI.divPos
    G2Num.PilotS3c.SI.neg G2Num.PilotF5c.SI.neg G2Num.PilotS3c.SI.wide G2Num.PilotF5c.SI.wide phiSI
  dsimp only
  split_ifs <;> rfl
theorem phi_inv (a : G2Num.PilotS3c.SI) : phiSI (G2Num.PilotS3c.SI.inv a) = G2Num.PilotF5c.SI.inv (phiSI a) := by
  unfold G2Num.PilotS3c.SI.inv G2Num.PilotF5c.SI.inv
  exact phi_div _ _
theorem phi_sqrt (a : G2Num.PilotS3c.SI) : phiSI (G2Num.PilotS3c.SI.sqrt a) = G2Num.PilotF5c.SI.sqrt (phiSI a) := rfl

theorem unpackI_psi (d : G2Num.PilotS3c.PackedData) : G2Num.PilotF5c.unpackI (psiPD d) = G2Num.PilotS3c.unpackI d := rfl

end G2Num.L5S3
