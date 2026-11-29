/- generated from G2SJ3.S10HzUS 8e49b395 -/
/- generated from S10HzU.lean a7d5ffa7; hand patches follow (small-J S10 port) -/
/-
G2SJ3.S10HzUS (S10HzU, abstract, unchanged): one class position, abstract. From the deviations of the
common multiple μ = ⟨ψ, x⟩/⟨ψ, T_b⟩ (s4h_devs), the rate pairing ⟨φ, Lᴱ⟩ = ⟨R, T_b⟩, ⟨φ, b⟩ = ⟨R, x⟩ with ‖R‖ ≤ Rq, and the
decay ‖eT ψ T_b‖ ≤ G: both deviations relative to ‖x‖, the fuzz of uT in norm (nf) and against a unit φ ⊥ ψ (min nf tf).
-/
import G2NumX.S10HzTS3yM

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 G2Num.CertSJ3Y.IR MeasureTheory
open scoped InnerProductSpace

/-- ★ one class position: the deviations of μ = ⟨ψ, x⟩/⟨ψ, T_b⟩ and the fuzz of uT -/
theorem s4h_pos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ψ x Tb LE b : E}
    {M u κ tr Y dy RL rm RdY Rq G nf tf : ℝ} (hψ : ‖ψ‖ = 1) (hM : 0 < M) (hu : 0 < u) (htr : 0 ≤ tr) (hκ : tr < κ)
    (hKu : κ * u ≤ ⟪ψ, x⟫_ℝ) (hX : ‖M • Tb - x‖ ≤ tr * u) (hY : ‖x‖ ≤ Y * ⟪ψ, x⟫_ℝ) (hdev : ‖eT ψ Tb - eT ψ x‖ ≤ dy)
    (hRD : ‖M • LE - b‖ ≤ RL * u) (hb : ‖b‖ ≤ rm * ‖x‖) (hrm : 0 ≤ rm) (hRdY : (RL + rm * Y * tr) / (κ - tr) ≤ RdY)
    (hRψ : ∃ R : E, ⟪ψ, LE⟫_ℝ = ⟪R, Tb⟫_ℝ ∧ ⟪ψ, b⟫_ℝ = ⟪R, x⟫_ℝ ∧ ‖R‖ ≤ Rq) (hG : ‖eT ψ Tb‖ ≤ G)
    (hnf : RdY * (1 + Y + dy) + Rq * Y * dy ≤ nf) (htf : Rq * dy * (1 + G + Y) ≤ tf) :
    0 < ⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ ∧ ‖(⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb - x‖ ≤ dy * ‖x‖ ∧
      ‖(⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • LE - b‖ ≤ RdY * ‖x‖ ∧ ‖uT ψ Tb LE - uT ψ x b‖ ≤ nf ∧
      ∀ φ : E, ‖φ‖ = 1 → ⟪φ, ψ⟫_ℝ = 0 → (∃ R : E, ⟪φ, LE⟫_ℝ = ⟪R, Tb⟫_ℝ ∧ ⟪φ, b⟫_ℝ = ⟪R, x⟫_ℝ ∧ ‖R‖ ≤ Rq) →
        |⟪φ, uT ψ Tb LE - uT ψ x b⟫_ℝ| ≤ min nf tf := by
  obtain ⟨hμ, hA, hdA, hdB⟩ := s4h_devs hψ hM hu htr hκ hKu hX hY hdev hRD hb hrm hRdY
  have hα : 0 < ⟪ψ, x⟫_ℝ := lt_of_lt_of_le (mul_pos (by linarith) hu) hKu
  have hαx : ⟪ψ, x⟫_ℝ ≤ ‖x‖ :=
    (le_abs_self _).trans ((abs_real_inner_le_norm ψ x).trans (le_of_eq (by rw [hψ, one_mul])))
  have hdy : 0 ≤ dy := le_trans (norm_nonneg _) hdev
  have hRd : 0 ≤ RdY := nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) hdB) hα
  obtain ⟨R0, hR0L, hR0b, hR0n⟩ := hRψ
  have hpair : ∀ φ R : E, ⟪φ, LE⟫_ℝ = ⟪R, Tb⟫_ℝ → ⟪φ, b⟫_ℝ = ⟪R, x⟫_ℝ → ‖R‖ ≤ Rq →
      |⟪φ, (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • LE - b⟫_ℝ| ≤ Rq * dy * ⟪ψ, x⟫_ℝ := by
    intro φ R h1 h2 h3
    have e : ⟪φ, (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • LE - b⟫_ℝ = ⟪R, (⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb - x⟫_ℝ := by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h1, h2]
    rw [e, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h3 hdA (norm_nonneg _) ((norm_nonneg _).trans h3))
  have hb0 : |⟪ψ, b⟫_ℝ| ≤ Rq * Y * ⟪ψ, x⟫_ℝ := by
    rw [hR0b, mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul hR0n hY (norm_nonneg _) ((norm_nonneg _).trans hR0n))
  obtain ⟨hn, hp⟩ := s4h_uT_core hψ hα hA rfl hdA hdB hY hb0
  rw [s3_uT_smul ψ Tb LE hμ.ne'] at hn hp
  refine ⟨hμ, hdA.trans (mul_le_mul_of_nonneg_left hαx hdy), hdB.trans (mul_le_mul_of_nonneg_left hαx hRd),
    hn.trans hnf, fun φ hφ hφψ ⟨R, h1, h2, h3⟩ => le_min ?_ ?_⟩
  · exact (abs_real_inner_le_norm _ _).trans (by rw [hφ, one_mul]; exact hn.trans hnf)
  refine (hp φ G Rq (hpair φ R h1 h2 h3) (hpair ψ R0 hR0L hR0b hR0n) ?_ hb0
    ((abs_real_inner_le_norm _ _).trans (by rw [hφ, one_mul]; exact hdA))).trans htf
  rw [s3_decomp ψ ((⟪ψ, x⟫_ℝ / ⟪ψ, Tb⟫_ℝ) • Tb) (by rw [hA]; exact hα.ne'), hA, s3_eT_smul ψ Tb hμ.ne',
    real_inner_smul_right, inner_add_right, hφψ, zero_add, abs_mul, abs_of_pos hα, mul_comm ⟪ψ, x⟫_ℝ]
  exact mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans (by rw [hφ, one_mul]; exact hG)) hα.le

end G2Num.CertSJ3Y.S10
