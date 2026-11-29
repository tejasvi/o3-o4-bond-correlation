/- G2Num.SJ3N.L5Bessel2 (generated from G2Num.L5Bessel2; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5Bessel
import G2S4a.ZonalSum

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

def btK (model : ℕ) (jlo jhi : ℤ) (Il Ih : Array SI) (a : ℕ) : SI :=
  if model == 3 then Il[if model == 3 then a else a + 1]!.hull Ih[if model == 3 then a else a + 1]!
  else ((2 : SI) * Il[if model == 3 then a else a + 1]! / SI.pt jlo).hull
    ((2 : SI) * Ih[if model == 3 then a else a + 1]! / SI.pt jhi)

theorem mem_hull_between {A B : SI} {a b x : ℝ} (hA : A.Mem a) (hB : B.Mem b) (h1 : a ≤ x) (h2 : x ≤ b) :
    (SI.hull A B).Mem x := by
  have hQ : (0 : ℝ) < 2 ^ Q := by positivity
  obtain ⟨a1, _⟩ := hA
  obtain ⟨_, b2⟩ := hB
  constructor
  · show ((min A.lo B.lo : ℤ) : ℝ) ≤ x * 2 ^ Q
    have : (min A.lo B.lo : ℝ) ≤ A.lo := min_le_left _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h1 hQ.le]
  · show x * 2 ^ Q ≤ ((max A.hi B.hi : ℤ) : ℝ)
    have : (B.hi : ℝ) ≤ max (A.hi : ℝ) B.hi := le_max_right _ _
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right h2 hQ.le]

end G2Num.CertSJ3N.L5
