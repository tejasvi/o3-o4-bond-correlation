/- G2Num.SJ3N.L5Bessel (generated from G2Num.L5Bessel; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5Rate
import G2S4a.ZonalSum

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

theorem pairsSI_get (d : PackedData) {i : ℕ} (hi : 2 * i + 1 < (unpackI d).size) :
    (G2Num.L5S3.pairsSIs3 d)[i]! = (⟨(unpackI d)[2 * i]!, (unpackI d)[2 * i + 1]!⟩ : SI) := by
  unfold G2Num.L5S3.pairsSIs3
  dsimp only
  have h1 : i < (Array.range ((unpackI d).size / 2)).size := by simp; omega
  rw [getElem!_amap _ _ h1]
  have h2 : (Array.range ((unpackI d).size / 2))[i]! = i := by
    have h3 : i < (unpackI d).size / 2 := by omega
    simp [h3]
  rw [h2]

theorem Q_eq : Q = 512 := rfl

theorem mem_pair_of {a : Array ℤ} {i : ℕ} {x : ℝ} (hlo : (a[2 * i]! : ℝ) / 2 ^ 512 ≤ x)
    (hhi : x ≤ (a[2 * i + 1]! : ℝ) / 2 ^ 512) : (⟨a[2 * i]!, a[2 * i + 1]!⟩ : SI).Mem x := by
  have hP : (0 : ℝ) < 2 ^ 512 := by positivity
  rw [div_le_iff₀ hP] at hlo
  rw [le_div_iff₀ hP] at hhi
  constructor
  · show (a[2 * i]! : ℝ) ≤ x * 2 ^ Q
    rw [Q_eq]; exact hlo
  · show x * 2 ^ Q ≤ (a[2 * i + 1]! : ℝ)
    rw [Q_eq]; exact hhi

end G2Num.CertSJ3N.L5
