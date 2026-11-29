/- generated (mode s4c2s3c) from SparseSoundS4cc.lean 45948dba -/
/- generated (mode f5c2s4c) from SparseSound5cc.lean 8f4ae970 -/
/-
G2Num.SparseSoundS3cc (kernel-only; L4.3 rest for core 5c, third part): mem_matvecM, the soundness of the exact limb product.
The entry loop adds the signed product of the two centers exactly (limbs: (c1 2^26 + c0)(x1 2^26 + x0)) and the radius
|c| xr + r (|xc| + xr); the row sum lies within that radius of the center sum; one outward rounding to scale 2^P.
-/
import G2Num.SparseSoundS3cb

namespace G2Num.PilotS3c

/-- the signed center of entry j of x (from its limb arrays) -/
def xcen (x : IVec) (j : ℕ) : ℤ := if (xln x)[j]! then -((xla x)[j]! : ℤ) else ((xla x)[j]! : ℤ)

theorem B52_eq : B52 = B26 * B26 := by norm_num [B52, B26]

theorem limb_prod (c1 c0 x1 x0 : ℕ) :
    c1 * x1 * B52 + (c1 * x0 + c0 * x1) * B26 + c0 * x0 = (c1 * B26 + c0) * (x1 * B26 + x0) := by
  rw [B52_eq]; ring

theorem cen_mul_xcen (F : FacM) (x : IVec) (e j : ℕ) :
    F.cen e * xcen x j = (if (F.neg[e]! != (xln x)[j]!) = true then -1 else 1) * ((F.ca[e]! : ℤ) * ((xla x)[j]! : ℤ)) := by
  unfold FacM.cen xcen
  cases hn : F.neg[e]! <;> cases hx : (xln x)[j]! <;> simp <;> ring

/-- one entry step: the center sum moves by cen · xcen, the radius by ca xr + r (xa + xr) -/
theorem mvStep_acc (F : FacM) (x : IVec) (s : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) (e : ℕ)
    (hca : F.ca[e]! = F.c1[e]! * B26 + F.c0[e]!)
    (hxa : (xla x)[F.indices[e]!]! = (xl1 x)[F.indices[e]!]! * B26 + (xl0 x)[F.indices[e]!]!) :
    accC (mvStep F x s e) = accC s + F.cen e * xcen x F.indices[e]! ∧
      accR (mvStep F x s e) = accR s + ((F.ca[e]! * (xlr x)[F.indices[e]!]! +
        F.r[e]! * ((xla x)[F.indices[e]!]! + (xlr x)[F.indices[e]!]!) : ℕ) : ℤ) := by
  have hp := limb_prod F.c1[e]! F.c0[e]! (xl1 x)[F.indices[e]!]! (xl0 x)[F.indices[e]!]!
  rw [← hca, ← hxa] at hp
  have hpZ : ((F.c1[e]! * (xl1 x)[F.indices[e]!]! * B52 + (F.c1[e]! * (xl0 x)[F.indices[e]!]! +
      F.c0[e]! * (xl1 x)[F.indices[e]!]!) * B26 + F.c0[e]! * (xl0 x)[F.indices[e]!]! : ℕ) : ℤ) =
      (F.ca[e]! : ℤ) * ((xla x)[F.indices[e]!]! : ℤ) := by rw [hp]; push_cast; ring
  push_cast at hpZ
  rw [cen_mul_xcen]
  unfold mvStep
  by_cases hb : (F.neg[e]! != (xln x)[F.indices[e]!]!) = true
  · rw [if_pos hb, if_pos hb]
    unfold accC accR
    dsimp only
    constructor
    · push_cast; linarith
    · push_cast; ring
  · rw [if_neg hb, if_neg hb]
    unfold accC accR
    dsimp only
    constructor
    · push_cast; linarith
    · push_cast; ring

end G2Num.PilotS3c
