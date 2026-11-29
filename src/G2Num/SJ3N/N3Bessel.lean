/- G2Num.SJ3N.N3Bessel (generated from G2NumX.N3Bessel; the small-J N = 3 copy, Lv = L, c+) -/
import G2Num.SJ3N.L5S0j3
import G2S4a.ZonalSum
import Mathlib

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3N.L5

open G2S4a G2Kernel G2Num.PilotS3c

theorem mem_k3_of_pair {d : PackedData} {J : ℝ} (l : ℕ) (hE : G2Num.Link.PairsEncl 3 (unpackI d) J)
    (hidx : 2 * l + 1 < (unpackI d).size) : ((G2Num.L5S3.pairsSIs3 d)[l]!).Mem (kConc 3 l J) := by
  have hb := hE l hidx (Or.inl rfl)
  have hdat : G2Num.Link.besselDatum 3 l J = kConc 3 l J := by
    unfold G2Num.Link.besselDatum
    exact ite_eq_left rfl
  rw [hdat] at hb
  rw [pairsSI_get d hidx]
  exact mem_pair_of hb.1 hb.2

end G2Num.CertSJ3N.L5
