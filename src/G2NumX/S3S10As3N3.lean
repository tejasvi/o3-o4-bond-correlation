/-
G2NumX.S3S10As3N3 (kernel-only; generated from G2NumX.S3S10As3M with the port file and the name map;
do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of G2NumX.S3S10As3M used by S10. Hand blocks
scripts/n3s10hand/S3S10As3N3__<name>.lean replace generated blocks; model-free declarations are used from G2NumX.S3S10As3M.
-/
import G2NumX.S3S10As3M
import G2NumX.S3S10As2N3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 G2Num.L5 MeasureTheory
open scoped InnerProductSpace
/-- the package of a class at t: enclosures of its vectors, one μ > 0 with μ L¹, μ Lᴱ within A, B relative to ‖x1‖, and
the fuzz of uT at σ0 φ1 within nf (norm) and tf (against σ_{l+1} φ_{l+2}) -/
def s3_pkgN3 (iv : IvData) (t : ℝ) (ty : EType) (i : ℕ) (L1v LEv : VT) (A B nf tf : ℤ) : Prop :=
  ∃ (φ1 φE : ℝ → ℕ → ℝ) (μ : ℝ),
    VT.Encl (G2Num.L5.hQ iv) L1v (nSt iv) φ1 ∧ VT.Encl (G2Num.L5.hQ iv) LEv (nSt iv) φE ∧ 0 < μ ∧
    ‖μ • L1 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φ1 t)‖ ≤ (A : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ ∧
    ‖μ • LE 3 (J0F iv + t) ty i - embS3 (stE iv) (vecAt (nSt iv) φE t)‖ ≤ (B : ℝ) / 2 ^ Q * ‖vecAt (nSt iv) φ1 t‖ ∧
    ‖uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
        uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))‖ ≤ (nf : ℝ) / 2 ^ Q ∧
    ∀ l < 3, |⟪sigF3 iv (l + 1) t • phi 3 (J0F iv + t) (l + 2),
      uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (L1 3 (J0F iv + t) ty i) (LE 3 (J0F iv + t) ty i) -
        uT (sigF3 iv 0 t • phi 3 (J0F iv + t) 1) (embS3 (stE iv) (vecAt (nSt iv) φ1 t))
          (embS3 (stE iv) (vecAt (nSt iv) φE t))⟫_ℝ| ≤ (tf : ℝ) / 2 ^ Q

theorem s3_inner_powN3 {J : ℝ} (hJ : 0 < J) (σ : ℝ) (m : ℕ) :
    ⟪σ • phi 3 J 1, (Top 3 J ^ m) (bvec 3 J)⟫_ℝ = lam 3 J 1 ^ m * ⟪σ • phi 3 J 1, bvec 3 J⟫_ℝ := by
  rw [← Top_pow_isSelfAdjoint (by norm_num) hJ m, show phi 3 J 1 = dPhi (S0op 3 J) 0 from rfl, map_smul,
    Top_pow_dPhi (by norm_num) hJ 0 m, smul_comm, real_inner_smul_left]
  rfl

end G2Num.Cert5c
