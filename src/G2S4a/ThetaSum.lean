/-
G2S4a.ThetaSum (Phase 2b, any N ≥ 2): I_s = Π_s G with G(y) = Π_t(y_T, y_M) Π_b(y_M, y_B), and ‖G‖² = d_t d_b, so by Bessel over
the pairwise orthogonal Π_{(t,h,b)}: Σ_h Θ(t, h, b) ≤ d_t d_b. This is the bound the N = 3 cover (o3cert6) uses for the
boundary vector above the cutoff ("sum_b (2b+1) (a b c; 000)² = 1").
-/
import G2S4a.Trunc6

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

theorem continuous_gTBFn (s : Fin 3 → ℕ) :
    Continuous fun y : Col N => zonal N (s 0) (y 0) (y 1) * zonal N (s 2) (y 1) (y 2) := by
  have h01 : Continuous fun y : Col N => ((y 0, y 1) : Sph N × Sph N) :=
    (continuous_apply 0).prodMk (continuous_apply 1)
  have h12 : Continuous fun y : Col N => ((y 1, y 2) : Sph N × Sph N) :=
    (continuous_apply 1).prodMk (continuous_apply 2)
  exact ((continuous_zonal N (s 0)).comp h01).mul ((continuous_zonal N (s 2)).comp h12)

/-- G(y) = Π_t(y_T, y_M) Π_b(y_M, y_B) -/
def gTB (N : ℕ) (s : Fin 3 → ℕ) : C(Col N, ℝ) :=
  ⟨fun y => zonal N (s 0) (y 0) (y 1) * zonal N (s 2) (y 1) (y 2), continuous_gTBFn s⟩

/-- (Π_s G)(x) = I_s(x), pointwise -/
theorem integral_PiS_gTB (hN : 2 ≤ N) (s : Fin 3 → ℕ) (x : Col N) :
    ∫ y, zonalSC N s (x, y) * gTB N s y ∂(mu3 N) = thetaC N s x := by
  have hc : Continuous fun y : Col N => zonalSC N s (x, y) * gTB N s y :=
    ((zonalSC N s).continuous.comp (continuous_const.prodMk continuous_id)).mul (gTB N s).continuous
  rw [integral_col_mid _ hc]
  have e1 : ∀ (w : Sph N) (z : Fin 2 → Sph N),
      zonalSC N s (x, Fin.insertNth (1 : Fin 3) w z) * gTB N s (Fin.insertNth (1 : Fin 3) w z) =
        zonal N (s 1) (x 1) w * ∏ j : Fin 2, (![fun u => zonal N (s 0) (x 0) u * zonal N (s 0) u w,
          fun u => zonal N (s 2) (x 2) u * zonal N (s 2) u w] j) (z j) := by
    intro w z
    simp only [zonalSC, gTB, ContinuousMap.coe_mk, Fin.prod_univ_three, Fin.prod_univ_two,
      insertNth_one_zero, insertNth_one_one, insertNth_one_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zonal_symm N (s 2) w (z 1)]
    ring
  simp only [e1, integral_const_mul]
  have e2 : ∀ w : Sph N, ∫ z : Fin 2 → Sph N, ∏ j : Fin 2,
      (![fun u => zonal N (s 0) (x 0) u * zonal N (s 0) u w,
        fun u => zonal N (s 2) (x 2) u * zonal N (s 2) u w] j) (z j) ∂(Measure.pi fun _ : Fin 2 => omega N) =
      zonal N (s 0) (x 0) w * zonal N (s 2) (x 2) w := by
    intro w
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph N) (μ := fun _ : Fin 2 => omega N)
      (![fun u => zonal N (s 0) (x 0) u * zonal N (s 0) u w,
        fun u => zonal N (s 2) (x 2) u * zonal N (s 2) u w])
    refine hprod.trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zonal_proj hN, zonal_proj hN, if_pos rfl, if_pos rfl]
  simp only [e2]
  rw [thetaC_apply]
  congr 1
  funext w
  ring

/-- I_s = Π_s G -/
theorem thetaFn_eq_PiS (hN : 2 ≤ N) (s : Fin 3 → ℕ) : thetaFn N s = PiS N s (toL2 (mu3 N) (gTB N s)) := by
  rw [PiS, kop_apply, thetaFn]
  congr 1
  ext x
  rw [kint_toL2, integral_PiS_gTB hN]

/-- ‖G‖² = d_t d_b -/
theorem norm_sq_gTB (hN : 2 ≤ N) (s : Fin 3 → ℕ) :
    ‖toL2 (mu3 N) (gTB N s)‖ ^ 2 = dConc N (s 0) * dConc N (s 2) := by
  have := omega_isProbabilityMeasure N (by omega)
  rw [← real_inner_self_eq_norm_sq, inner_toL2_left]
  have h1 : ∫ y, gTB N s y * (toL2 (mu3 N) (gTB N s)) y ∂(mu3 N) = ∫ y, gTB N s y * gTB N s y ∂(mu3 N) := by
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 N) (gTB N s)] with y hy
    rw [hy]
  rw [h1]
  have hc : Continuous fun y : Col N => gTB N s y * gTB N s y := (gTB N s).continuous.mul (gTB N s).continuous
  rw [integral_col_mid _ hc]
  have e1 : ∀ (w : Sph N) (z : Fin 2 → Sph N),
      gTB N s (Fin.insertNth (1 : Fin 3) w z) * gTB N s (Fin.insertNth (1 : Fin 3) w z) =
        ∏ j : Fin 2, (![fun u => zonal N (s 0) u w * zonal N (s 0) u w,
          fun u => zonal N (s 2) u w * zonal N (s 2) u w] j) (z j) := by
    intro w z
    simp only [gTB, ContinuousMap.coe_mk, Fin.prod_univ_two, insertNth_one_zero, insertNth_one_one,
      insertNth_one_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zonal_symm N (s 2) w (z 1)]
    ring
  simp only [e1]
  have e2 : ∀ w : Sph N, ∫ z : Fin 2 → Sph N, ∏ j : Fin 2,
      (![fun u => zonal N (s 0) u w * zonal N (s 0) u w,
        fun u => zonal N (s 2) u w * zonal N (s 2) u w] j) (z j) ∂(Measure.pi fun _ : Fin 2 => omega N) =
      dConc N (s 0) * dConc N (s 2) := by
    intro w
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph N) (μ := fun _ : Fin 2 => omega N)
      (![fun u => zonal N (s 0) u w * zonal N (s 0) u w, fun u => zonal N (s 2) u w * zonal N (s 2) u w])
    refine hprod.trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zonal_sq_int hN, zonal_sq_int hN, zonal_self hN, zonal_self hN]
  simp only [e2]
  simp

theorem Theta_nonneg (s : Fin 3 → ℕ) : 0 ≤ Theta N s := sq_nonneg _

/-- ★ Σ_h Θ(t, h, b) ≤ d_t d_b (Bessel; the N = 3 cover's boundary-tail bound) -/
theorem sum_Theta_le (hN : 2 ≤ N) (t b : ℕ) (F : Finset ℕ) :
    ∑ h ∈ F, Theta N ![t, h, b] ≤ dConc N t * dConc N b := by
  have hG : ∀ h : ℕ, gTB N ![t, h, b] = gTB N ![t, 0, b] := fun h => rfl
  have hΘ : ∀ h, Theta N ![t, h, b] = ‖PiS N ![t, h, b] (toL2 (mu3 N) (gTB N ![t, 0, b]))‖ ^ 2 := by
    intro h
    rw [Theta, thetaFn_eq_PiS hN, hG h]
  simp only [hΘ]
  have hinj : Set.InjOn (fun h : ℕ => (![t, h, b] : Fin 3 → ℕ)) F := by
    intro h1 _ h2 _ he
    have := congrFun he 1
    simpa using this
  have hB := sum_norm_sq_PiS_le hN (F.image fun h => ![t, h, b]) (toL2 (mu3 N) (gTB N ![t, 0, b]))
  rw [Finset.sum_image hinj] at hB
  calc ∑ h ∈ F, ‖PiS N ![t, h, b] (toL2 (mu3 N) (gTB N ![t, 0, b]))‖ ^ 2
      ≤ ‖toL2 (mu3 N) (gTB N ![t, 0, b])‖ ^ 2 := hB
    _ = dConc N t * dConc N b := norm_sq_gTB hN ![t, 0, b]

end G2S4a
