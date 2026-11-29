/- G2Num.SJ3N.L5S0j (generated from G2Num.L5S0j; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5AK5
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.M

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link G2Num.L7 G2Num.CertSJ3N.L5

open G2Num.CertS3c

theorem abs_le_of_uIcc0 {y t : ℝ} (hy : y ∈ Set.uIcc 0 t) : |y| ≤ |t| := by
  rcases Set.mem_uIcc.mp hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [abs_of_nonneg h1, abs_of_nonneg (le_trans h1 h2)]; exact h2
  · rw [abs_of_nonpos h2, abs_of_nonpos (le_trans h1 h2)]; linarith

theorem opEncl_mono {F : OpFam} {m m' n nh : ℕ} {dl dr : ℕ → ℕ → ℝ} {a1 a2 : ℕ → ℕ → ℕ → ℝ} (h : OpEncl F m n nh dl dr a1 a2)
    (hm : m' ≤ m) : OpEncl F m' n nh dl dr a1 a2 :=
  ⟨fun i hi => h.1 i (by omega), fun f hf k hk => h.2 f hf k (by omega)⟩

end G2Num.CertSJ3N.M
