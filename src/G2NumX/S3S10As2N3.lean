/-
G2NumX.S3S10As2N3 (kernel-only; generated from G2NumX.S3S10As2M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As2M used by S10. Hand blocks
scripts/n3s10hand/S3S10As2N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As2M.
-/
import G2NumX.S3S10As2M
import G2NumX.S3S10As1N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
theorem s3_inH_uTN3 {φ a b : Lp ℝ 2 (mu3 3)} (ha : a ∈ Hinv 3) (hb : b ∈ Hinv 3) : uT φ a b ∈ Hinv 3 :=
  (Hinv 3).smul_mem _ ((Hinv 3).sub_mem hb ((Hinv 3).smul_mem _ ha))

/-- **the final data of one class** from its model/cut package (x1, xE the embedded cut vectors, Δ the fuzz of uT at
ψ = σ0 φ1): al ∋ σ0 σ_{l+1} â_{l+2}, ‖ũ‖ ≤ nut + nf, ‖Q5 ũ‖ ≤ q5 + nf, and the block inputs u = uT(v̂0, x1, xE) -/
theorem s3_finN3 (h0 : stmt_S0_vtmv2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hF : frameOk iv = true) (hA : angleOk iv = true)
    {s : ItSt} {typ p : ℕ} {L1v LEv : VT} {d0 : CData} (hcd : classDataOf iv s (typ, p, L1v, LEv) = some d0)
    {t : ℝ} (ht : InI iv t)
    (hS6 : ∀ l < 4, ‖vhatL3 iv l t - sigF3 iv l t • phi 3 (J0F iv + t) (l + 1)‖ ≤ Real.sqrt 2 * ((thetaOf iv l : ℝ) / 2 ^ Q))
    (hef : Real.sqrt (∑ k : Fin 4, ∑ l : Fin 4, (dotR (vhat iv k t) (vhat iv l t) - if k = l then 1 else 0) ^ 2) ≤
      (efOf iv : ℝ) / 2 ^ Q)
    (hsin : ∀ l < 4, ‖vhatL3 iv l t - ⟪phi 3 (J0F iv + t) (l + 1), vhatL3 iv l t⟫_ℝ • phi 3 (J0F iv + t) (l + 1)‖ ≤
      (thetaOf iv l : ℝ) / 2 ^ Q)
    (ty : EType) (i : ℕ) {nf tf : ℤ} {φ1 φE : ℝ → ℕ → ℝ}
    (hL1 : VT.Encl (G2Num.L5.hQ iv) L1v (nSt iv) φ1) (hLE : VT.Encl (G2Num.L5.hQ iv) LEv (nSt iv) φE)
    (hnf : ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
      uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
        (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (nf : ℝ) / 2 ^ Q)
    (htf : ∀ l < 3, |⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2),
      uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
        uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤ (tf : ℝ) / 2 ^ Q) :
    (∀ l < 3, TMMemAt (d0.al.map (fun a => TM.addball a tf))[l]! t
      (sigF3 iv 0 t * sigF3 iv (l + 1) t * ahat 3 (J0F iv + t) ty i (l + 2))) ∧
    ‖uTil 3 (J0F iv + t) ty i‖ ≤ ((d0.nut + nf : ℤ) : ℝ) / 2 ^ Q ∧
    ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i)‖ ≤ ((d0.q5 + nf : ℤ) : ℝ) / 2 ^ Q ∧
    ∃ u : Lp ℝ 2 (mu3 3), (∀ l < 3, TMMemAt d0.alf[l]! t ⟪vhatL3 iv (l + 1) t, u⟫_ℝ) ∧ ‖u‖ ≤ (d0.nutf : ℝ) / 2 ^ Q ∧
      ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) - u‖ ≤
        ((d0.du + nf : ℤ) : ℝ) / 2 ^ Q := by
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  have hN : (2 : ℕ) ≤ 3 := by norm_num
  have hJ := pos_of_absN3 iv hC2.1 (inI_absN3 iv hC2.1 ht)
  have hσ : sigF3 iv 0 t * sigF3 iv 0 t = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  have hσa : |sigF3 iv 0 t| = 1 := by unfold sigF3 sgnR; split_ifs <;> norm_num
  obtain ⟨-, hfal, -, -, -, -⟩ := classData_fields hcd
  obtain ⟨hnutf, hdu, hnut, half, hal⟩ := class_utN3 h0 hC2 hF hcd hL1 hLE ht _ (hS6 0 (by norm_num))
  have hq5 := class_q5N3 h0 hC2 hF hA hcd hL1 hLE ht _ (hS6 0 (by norm_num)) hef hsin
  obtain ⟨x1, hx1⟩ : ∃ x, x = embS3 (stE iv) (vecAt (nSt iv) φ1 t) := ⟨_, rfl⟩
  obtain ⟨xE, hxE⟩ : ∃ x, x = embS3 (stE iv) (vecAt (nSt iv) φE t) := ⟨_, rfl⟩
  obtain ⟨U, hUd⟩ : ∃ U, U = uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) :=
    ⟨_, rfl⟩
  rw [← hx1, ← hxE] at hnutf hdu hnut half hal hq5 hnf htf
  rw [← hUd] at hnf htf ⊢
  have hU : U = sigF3 iv 0 t • uTil 3 (J0F iv + t) ty i := by rw [hUd]; exact s3_uT_sig hσ _ _ _
  have hnU : ‖uTil 3 (J0F iv + t) ty i‖ = ‖U‖ := by rw [hU, norm_smul, Real.norm_eq_abs, hσa, one_mul]
  have hΔH : U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE ∈ Hinv 3 := by
    have h1 : U ∈ Hinv 3 := by rw [hU]; exact (Hinv 3).smul_mem _ (uTil_mem hN hJ ty i)
    refine (Hinv 3).sub_mem h1 (s3_inH_uTN3 ?_ ?_)
    · rw [hx1]; exact embS_mem_HinvN3 _ _
    · rw [hxE]; exact embS_mem_HinvN3 _ _
  refine ⟨fun l hl => ?_, ?_, ?_, uT (vhatL3 iv 0 t) x1 xE, half, hnutf, ?_⟩
  · have hm := hal l hl _ (hS6 (l + 1) (by omega))
    have hsz : l < d0.al.size := by rw [hfal]; simp; omega
    rw [getElem!_pos _ l (by simpa using hsz), Array.getElem_map, ← getElem!_pos d0.al l hsz]
    have hc : |⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2), U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE⟫_ℝ| *
        2 ^ Q ≤ (tf : ℝ) := by
      have := htf l hl; rwa [le_div_iff₀ hQ0] at this
    have e : ⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 1 + 1), uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE⟫_ℝ +
        ⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2), U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE⟫_ℝ =
        sigF3 iv 0 t * sigF3 iv (l + 1) t * ahat 3 (J0F iv + t) ty i (l + 2) := by
      rw [← inner_add_right, add_sub_cancel, hU, real_inner_smul_left, real_inner_smul_right]
      unfold ahat; ring
    exact e ▸ s3_memAt_addball_c hm hc
  · rw [hnU]
    have h1 := norm_le_insert' U (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE)
    push_cast; rw [add_div]; linarith
  · have e : Q5 3 (J0F iv + t) U = sigF3 iv 0 t • Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i) := by rw [hU, map_smul]
    have hn : ‖Q5 3 (J0F iv + t) (uTil 3 (J0F iv + t) ty i)‖ = ‖Q5 3 (J0F iv + t) U‖ := by
      rw [e, norm_smul, Real.norm_eq_abs, hσa, one_mul]
    have hd : Q5 3 (J0F iv + t) U = Q5 3 (J0F iv + t) (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE) +
        Q5 3 (J0F iv + t) (U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE) := by rw [← map_add, add_sub_cancel]
    have h2 := s3_Q5_norm_leN3 hJ hΔH
    rw [hn, hd]; push_cast; rw [add_div]
    linarith [norm_add_le (Q5 3 (J0F iv + t) (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE))
      (Q5 3 (J0F iv + t) (U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE))]
  · have e : U - uT (vhatL3 iv 0 t) x1 xE = (U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE) +
        (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE - uT (vhatL3 iv 0 t) x1 xE) := by abel
    rw [e]; push_cast; rw [add_div]
    linarith [norm_add_le (U - uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE)
      (uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) x1 xE - uT (vhatL3 iv 0 t) x1 xE)]

end G2Num.Cert5c
