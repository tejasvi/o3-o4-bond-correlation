/-
G2NumX.CertS12N3 (kernel-only; generated from G2NumX.CertS12 with the port file
scripts/; do not edit by hand): the N = 3 (model 3) forms of the model-dependent declarations of CertS12 in the
dependency closure of the N = 4 finals. Hand blocks scripts/n3hand8/CertS12N3__<name>.lean replace generated blocks (listed in
the item's records). Model-free declarations are used from G2NumX.CertS12.
-/
import G2NumX.CertS12
import G2NumX.CertS11cN3

set_option autoImplicit false
noncomputable section
namespace G2Num.Cert5c
open G2S4a G2Kernel G2Num.PilotF5c G2Num.Link5c G2Num.Link G2Num.L7 MeasureTheory Finset
open scoped InnerProductSpace
theorem inner_devN3 {U u V v : Lp ℝ 2 (mu3 3)} {du nu dv nv : ℝ}
    (hU : ‖U - u‖ ≤ du) (hu : ‖u‖ ≤ nu) (hV : ‖V - v‖ ≤ dv) (hv : ‖v‖ ≤ nv) :
    |⟪U, V⟫_ℝ - ⟪u, v⟫_ℝ| ≤ du * nv + nu * dv + du * dv := by
  have e : ⟪U, V⟫_ℝ - ⟪u, v⟫_ℝ = ⟪U - u, V⟫_ℝ + ⟪u, V - v⟫_ℝ := by
    rw [inner_sub_left, inner_sub_right]; ring
  have hVn : ‖V‖ ≤ nv + dv := by
    calc ‖V‖ = ‖(V - v) + v‖ := by rw [sub_add_cancel]
      _ ≤ ‖V - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ nv + dv := by linarith
  have hdu : 0 ≤ du := (norm_nonneg _).trans hU
  have hnu : 0 ≤ nu := (norm_nonneg _).trans hu
  rw [e]
  calc |⟪U - u, V⟫_ℝ + ⟪u, V - v⟫_ℝ| ≤ |⟪U - u, V⟫_ℝ| + |⟪u, V - v⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖U - u‖ * ‖V‖ + ‖u‖ * ‖V - v‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ du * (nv + dv) + nu * dv :=
        add_le_add (mul_le_mul hU hVn (norm_nonneg _) hdu) (mul_le_mul hu hV (norm_nonneg _) hnu)
    _ = du * nv + nu * dv + du * dv := by ring

theorem norm_emb_leN3 {iv : IvData} (hE : IsEnum iv.L (stE iv)) {v : VT} {φ : ℝ → ℕ → ℝ}
    (hv : VT.Encl (G2Num.L5.hQ iv) v (nSt iv) φ) {t : ℝ} (hI : InI iv t) :
    ‖embS3 (stE iv) (vecAt (nSt iv) φ t)‖ ≤ (vnorm (ctxOf iv) v : ℝ) / 2 ^ Q := by
  rw [norm_embSN3 hE, EuclideanSpace.norm_eq, le_div_iff₀ twoQ_pos]
  have e : ∑ i : Fin (nSt iv), ‖(vecAt (nSt iv) φ t) i‖ ^ 2 = ∑ i ∈ range (nSt iv), φ t i ^ 2 := by
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Real.norm_eq_abs, sq_abs]; rfl
  rw [e]
  exact vnorm_ge hv hI

theorem inner_emb_eqN3 {iv : IvData} (hE : IsEnum iv.L (stE iv)) (φ ψ : ℝ → ℕ → ℝ) (t : ℝ) :
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ t), embS3 (stE iv) (vecAt (nSt iv) ψ t)⟫_ℝ =
      ∑ i ∈ range (nSt iv), φ t i * ψ t i := by
  rw [inner_embS_embSN3 hE, inner_eucl, Finset.sum_range]; rfl

theorem mnC_leN3 {iv : IvData} (hE : IsEnum iv.L (stE iv)) {t : ℝ} (hI : InI iv t) {data : Array CData} {iX iY : ℕ}
    {X Y : CData} (hXd : data[iX]! = X) (hYd : data[iY]! = Y) {dX1 dXE d1Y dEY : ℤ}
    {φ1X φEX φ1Y φEY : ℝ → ℕ → ℝ} {U1 UE V1 VE : Lp ℝ 2 (mu3 3)}
    (hX1 : VT.Encl (G2Num.L5.hQ iv) X.L1 (nSt iv) φ1X) (hXE : VT.Encl (G2Num.L5.hQ iv) X.LE (nSt iv) φEX)
    (hY1 : VT.Encl (G2Num.L5.hQ iv) Y.L1 (nSt iv) φ1Y) (hYE : VT.Encl (G2Num.L5.hQ iv) Y.LE (nSt iv) φEY)
    (dU1 : ‖U1 - embS3 (stE iv) (vecAt (nSt iv) φ1X t)‖ ≤ (dX1 : ℝ) / 2 ^ Q)
    (dUE : ‖UE - embS3 (stE iv) (vecAt (nSt iv) φEX t)‖ ≤ (dXE : ℝ) / 2 ^ Q)
    (dV1 : ‖V1 - embS3 (stE iv) (vecAt (nSt iv) φ1Y t)‖ ≤ (d1Y : ℝ) / 2 ^ Q)
    (dVE : ‖VE - embS3 (stE iv) (vecAt (nSt iv) φEY t)‖ ≤ (dEY : ℝ) / 2 ^ Q) :
    (mnC iv data iX iY dX1 dXE Y.L1 Y.LE (vnorm (ctxOf iv) Y.L1) (vnorm (ctxOf iv) Y.LE) d1Y dEY : ℝ) / 2 ^ Q ≤
      ⟪UE, VE⟫_ℝ * ⟪U1, V1⟫_ℝ - ⟪UE, V1⟫_ℝ * ⟪U1, VE⟫_ℝ := by
  unfold mnC
  rw [hXd]
  -- the embedded class vectors and their norms
  have nx1 := norm_emb_leN3 hE hX1 hI
  have nxE := norm_emb_leN3 hE hXE hI
  have ny1 := norm_emb_leN3 hE hY1 hI
  have nyE := norm_emb_leN3 hE hYE hI
  -- the radii bound the deviations
  have rad : ∀ {Uu Vv uu vv : Lp ℝ 2 (mu3 3)} {du nu dv nv : ℤ}, ‖Uu - uu‖ ≤ (du : ℝ) / 2 ^ Q →
      ‖uu‖ ≤ (nu : ℝ) / 2 ^ Q → ‖Vv - vv‖ ≤ (dv : ℝ) / 2 ^ Q → ‖vv‖ ≤ (nv : ℝ) / 2 ^ Q →
      |⟪Uu, Vv⟫_ℝ - ⟪uu, vv⟫_ℝ| * 2 ^ Q ≤ ((umul du nv + umul nu dv + umul du dv : ℤ) : ℝ) := by
    intro Uu Vv uu vv du nu dv nv h1 h2 h3 h4
    have hd := inner_devN3 h1 h2 h3 h4
    have k1 := umul_ge du nv
    have k2 := umul_ge nu dv
    have k3 := umul_ge du dv
    rw [← le_div_iff₀ twoQ_pos]
    push_cast
    rw [add_div, add_div]
    linarith
  have eA := encl_addball_shift (encl_vdot hXE hYE) (c := ⟪UE, VE⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φEX t), embS3 (stE iv) (vecAt (nSt iv) φEY t)⟫_ℝ) (rad dUE nxE dVE nyE)
  have eB := encl_addball_shift (encl_vdot hXE hY1) (c := ⟪UE, V1⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φEX t), embS3 (stE iv) (vecAt (nSt iv) φ1Y t)⟫_ℝ) (rad dUE nxE dV1 ny1)
  have eC := encl_addball_shift (encl_vdot hX1 hYE) (c := ⟪U1, VE⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ1X t), embS3 (stE iv) (vecAt (nSt iv) φEY t)⟫_ℝ) (rad dU1 nx1 dVE nyE)
  have eD := encl_addball_shift (encl_vdot hX1 hY1) (c := ⟪U1, V1⟫_ℝ -
    ⟪embS3 (stE iv) (vecAt (nSt iv) φ1X t), embS3 (stE iv) (vecAt (nSt iv) φ1Y t)⟫_ℝ) (rad dU1 nx1 dV1 ny1)
  have h := lower_div_le (TM.encl_sub (TM.encl_mul eA eD) (TM.encl_mul eB eC)) hI
  refine h.trans (le_of_eq ?_)
  rw [← inner_emb_eqN3 hE φEX φEY t, ← inner_emb_eqN3 hE φEX φ1Y t, ← inner_emb_eqN3 hE φ1X φEY t,
    ← inner_emb_eqN3 hE φ1X φ1Y t]
  ring

end G2Num.Cert5c
