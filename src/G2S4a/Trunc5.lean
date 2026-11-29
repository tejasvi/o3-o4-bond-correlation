/-
G2S4a.Trunc5 (Phase 2): the boundary vector above the cutoff (proof of Theorem 6.6, tex l.1863-1868; certint6 Qb, RQb).
- Π_s V 1 = k_t k_b I_s with I_s(x) = ∫ Π_t(x_T, w) Π_h(x_M, w) Π_b(x_B, w) dω(w), the theta-net function (Fubini with the
  middle row outside, and ∫ Π_a(x, u) e^{J u·w} dω(u) = k_a Π_a(x, w));
- ‖Q_L b‖² = Σ_{s ∉ box L} k_s k_t² k_b² Θ(s) and ‖Q_L R_τ K^{1/2} V 1‖² = Σ_{s ∉ box L} r_{s_τ}² k_s k_t² k_b² Θ(s),
  with Θ(s) = ‖I_s‖² (pairwise orthogonal series).
-/
import G2S4a.Trunc4

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-- ∫ Π_a(x, u) e^{J u·w} dω(u) = k_a Π_a(x, w) -/
theorem zonal_exp (hN : 2 ≤ N) (J : ℝ) (a : ℕ) (x w : Sph N) :
    ∫ u, zonal N a x u * Real.exp (J * dot u w) ∂(omega N) = kConc N a J * zonal N a x w := by
  have hc : Summable fun b => |(Pi.single a (1 : ℝ) : ℕ → ℝ) b| * dConc N b := by
    refine summable_of_ne_finset_zero (s := {a}) fun b hb => ?_
    simp only [Finset.mem_singleton] at hb
    simp [Pi.single_apply, hb]
  have h := zser_comp hN (Pi.single a 1) (fun c => kConc N c J) hc (summable_kConc_dConc hN J) x w
  have e1 : ∀ u, zonal N a x u * Real.exp (J * dot u w) =
      zser N (Pi.single a 1) x u * zser N (fun c => kConc N c J) u w := by
    intro u
    rw [zser_single hN, zser, (exp_dot_hasSum hN J u w).tsum_eq]
  simp only [e1]
  rw [← h.tsum_eq, tsum_eq_single a]
  · simp
  · intro b hb; simp [Pi.single_apply, hb]

/-! ### The theta-net function -/

theorem continuous_thetaInt (s : Fin 3 → ℕ) :
    Continuous fun p : Col N × Sph N =>
      zonal N (s 0) (p.1 0) p.2 * zonal N (s 1) (p.1 1) p.2 * zonal N (s 2) (p.1 2) p.2 := by
  have hz : ∀ τ : Fin 3, Continuous fun p : Col N × Sph N => zonal N (s τ) (p.1 τ) p.2 := fun τ => by
    have h1 : Continuous fun p : Col N × Sph N => ((p.1 τ, p.2) : Sph N × Sph N) :=
      ((continuous_apply τ).comp continuous_fst).prodMk continuous_snd
    exact (continuous_zonal N (s τ)).comp h1
  exact ((hz 0).mul (hz 1)).mul (hz 2)

theorem continuous_thetaFun (s : Fin 3 → ℕ) :
    Continuous fun x : Col N =>
      ∫ w, zonal N (s 0) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 2) w ∂(omega N) := by
  have h := continuous_parametric_integral_of_continuous (μ := omega N)
    (f := fun (x : Col N) (w : Sph N) => zonal N (s 0) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 2) w)
    (continuous_thetaInt s) isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- the theta-net function I_s(x) = ∫ Π_t(x_T, w) Π_h(x_M, w) Π_b(x_B, w) dω(w) -/
def thetaC (N : ℕ) (s : Fin 3 → ℕ) : C(Col N, ℝ) :=
  ⟨fun x => ∫ w, zonal N (s 0) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 2) w ∂(omega N),
    continuous_thetaFun s⟩

theorem thetaC_apply (s : Fin 3 → ℕ) (x : Col N) :
    thetaC N s x = ∫ w, zonal N (s 0) (x 0) w * zonal N (s 1) (x 1) w * zonal N (s 2) (x 2) w ∂(omega N) := rfl

/-- I_s in L² -/
def thetaFn (N : ℕ) (s : Fin 3 → ℕ) : Lp ℝ 2 (mu3 N) := toL2 (mu3 N) (thetaC N s)

/-- Θ(s) = ‖I_s‖² -/
def Theta (N : ℕ) (s : Fin 3 → ℕ) : ℝ := ‖thetaFn N s‖ ^ 2

/-! ### Fubini with the middle row outside -/

theorem integral_col_mid (f : Col N → ℝ) (hf : Continuous f) :
    ∫ y, f y ∂(mu3 N) =
      ∫ w, ∫ z, f (Fin.insertNth (1 : Fin 3) w z) ∂(Measure.pi fun _ : Fin 2 => omega N) ∂(omega N) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Sph N) 1
  have hmp : MeasurePreserving e (mu3 N) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => omega N) 1
  have hmp' := MeasurePreserving.symm e hmp
  have hint : Integrable (fun p => f (e.symm p)) ((omega N).prod (Measure.pi fun _ : Fin 2 => omega N)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_compact _ hf)
  rw [← hmp'.integral_comp e.symm.measurableEmbedding f, integral_prod _ hint]
  rfl

theorem insertNth_one_zero (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (1 : Fin 3) w z : Col N) 0 = z 0 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Sph N) (1 : Fin 3) w z 0
  | rfl

theorem insertNth_one_one (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (1 : Fin 3) w z : Col N) 1 = w := by
  first
  | exact Fin.insertNth_apply_same (α := fun _ : Fin 3 => Sph N) (1 : Fin 3) w z
  | rfl

theorem insertNth_one_two (w : Sph N) (z : Fin 2 → Sph N) : (Fin.insertNth (1 : Fin 3) w z : Col N) 2 = z 1 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 3 => Sph N) (1 : Fin 3) w z 1
  | rfl

/-- (Π_s V 1)(x) = k_t k_b I_s(x), pointwise -/
theorem integral_PiS_vJ (hN : 2 ≤ N) (J : ℝ) (s : Fin 3 → ℕ) (x : Col N) :
    ∫ y, zonalSC N s (x, y) * vJ N J y ∂(mu3 N) = kConc N (s 0) J * kConc N (s 2) J * thetaC N s x := by
  have hc : Continuous fun y : Col N => zonalSC N s (x, y) * vJ N J y :=
    ((zonalSC N s).continuous.comp (continuous_const.prodMk continuous_id)).mul (vJ N J).continuous
  rw [integral_col_mid _ hc]
  have e1 : ∀ (w : Sph N) (z : Fin 2 → Sph N),
      zonalSC N s (x, Fin.insertNth (1 : Fin 3) w z) * vJ N J (Fin.insertNth (1 : Fin 3) w z) =
        zonal N (s 1) (x 1) w * ∏ j : Fin 2, (![fun u => zonal N (s 0) (x 0) u * Real.exp (J * dot u w),
          fun u => zonal N (s 2) (x 2) u * Real.exp (J * dot u w)] j) (z j) := by
    intro w z
    simp only [zonalSC, ContinuousMap.coe_mk, Fin.prod_univ_three, Fin.prod_univ_two, vJ, Xf, Yf,
      insertNth_one_zero, insertNth_one_one, insertNth_one_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons]
    rw [dot_comm w (z 1), mul_add, Real.exp_add]
    ring
  simp only [e1, integral_const_mul]
  have e2 : ∀ w : Sph N, ∫ z : Fin 2 → Sph N, ∏ j : Fin 2,
      (![fun u => zonal N (s 0) (x 0) u * Real.exp (J * dot u w),
        fun u => zonal N (s 2) (x 2) u * Real.exp (J * dot u w)] j) (z j) ∂(Measure.pi fun _ : Fin 2 => omega N) =
      kConc N (s 0) J * zonal N (s 0) (x 0) w * (kConc N (s 2) J * zonal N (s 2) (x 2) w) := by
    intro w
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph N) (μ := fun _ : Fin 2 => omega N)
      (![fun u => zonal N (s 0) (x 0) u * Real.exp (J * dot u w),
        fun u => zonal N (s 2) (x 2) u * Real.exp (J * dot u w)])
    refine hprod.trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    rw [zonal_exp hN, zonal_exp hN]
  simp only [e2]
  rw [thetaC_apply, ← integral_const_mul]
  congr 1
  funext w
  ring

/-! ### Π_s V 1 = k_t k_b I_s -/

theorem mop_toL2 (v g : C(Col N, ℝ)) : mop (mu3 N) v (toL2 (mu3 N) g) = toL2 (mu3 N) (v * g) := by
  apply Lp.ext
  filter_upwards [mop_ae (mu3 N) v (toL2 (mu3 N) g), toL2_ae (mu3 N) g, toL2_ae (mu3 N) (v * g)] with y h1 h2 h3
  rw [h1, h3, h2, ContinuousMap.mul_apply]

theorem Vop_one (J : ℝ) : Vop N J (one N) = toL2 (mu3 N) (vJ N J) := by
  rw [Vop, one, mop_toL2, mul_one]

theorem kint_toL2 (k : C(Col N × Col N, ℝ)) (g : C(Col N, ℝ)) (x : Col N) :
    kint (mu3 N) k (toL2 (mu3 N) g) x = ∫ y, k (x, y) * g y ∂(mu3 N) := by
  rw [kint_apply]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 N) g] with y hy
  rw [hy]

/-- ★ Π_s V 1 = k_t k_b I_s (INTERFACE v1 `PiS_V_one`) -/
theorem PiS_V_one (hN : 2 ≤ N) (J : ℝ) (s : Fin 3 → ℕ) :
    PiS N s (Vop N J (one N)) = (kConc N (s 0) J * kConc N (s 2) J) • thetaFn N s := by
  rw [Vop_one, PiS, kop_apply, thetaFn, ← map_smul (toL2 (mu3 N))]
  congr 1
  ext x
  rw [kint_toL2, ContinuousMap.smul_apply, smul_eq_mul, integral_PiS_vJ hN]

/-! ### The norms of the boundary vectors above the cutoff -/

/-- a pairwise orthogonal family with sum x: Σ ‖v_i‖² = ‖x‖² -/
theorem hasSum_norm_sq_orth {ι : Type*} (v : ι → Lp ℝ 2 (mu3 N)) (x : Lp ℝ 2 (mu3 N))
    (hv : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = 0) (hx : HasSum v x) : HasSum (fun i => ‖v i‖ ^ 2) (‖x‖ ^ 2) := by
  have h := ((continuous_norm.pow 2).tendsto x).comp hx
  refine h.congr fun F => ?_
  simp only [Function.comp_apply]
  exact norm_sq_sum_orth F v fun i _ j _ hij => hv i j hij

theorem hasSum_norm_sq_QL (hN : 2 ≤ N) (L : ℕ) (c : (Fin 3 → ℕ) → ℝ) (A : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N))
    (hA : HasSum (fun s => c s • PiS N s) A) (v : Lp ℝ 2 (mu3 N)) :
    HasSum (fun s => if s ∈ box L then 0 else c s ^ 2 * ‖PiS N s v‖ ^ 2) (‖QL N L (A v)‖ ^ 2) := by
  have h1 := hasSum_QL_comp hN L c A hA
  have h2 := h1.map (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (mu3 N)) v) (ContinuousLinearMap.continuous _)
  have hval : (ContinuousLinearMap.apply ℝ (Lp ℝ 2 (mu3 N)) v) (QL N L ∘L A) = QL N L (A v) := rfl
  rw [hval] at h2
  have h3 : HasSum (fun s => (if s ∈ box L then 0 else c s) • PiS N s v) (QL N L (A v)) :=
    h2.congr_fun fun s => rfl
  have horth : ∀ i j, i ≠ j →
      ⟪(if i ∈ box L then 0 else c i) • PiS N i v, (if j ∈ box L then 0 else c j) • PiS N j v⟫_ℝ = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, PiS_orth hN i j hij]
    simp
  have h4 := hasSum_norm_sq_orth _ _ horth h3
  refine h4.congr_fun fun s => ?_
  split_ifs with h
  · simp
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- ★ certint6 Qb: ‖Q_L b‖² = Σ_{s ∉ box L} k_s (k_t k_b)² Θ(s) (INTERFACE v1 `norm_QL_bvec_sq`) -/
theorem norm_QL_bvec_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) :
    HasSum (fun s => if s ∈ box L then 0 else kS N J s * (kConc N (s 0) J * kConc N (s 2) J) ^ 2 * Theta N s)
      (‖QL N L (bvec N J)‖ ^ 2) := by
  have h := hasSum_norm_sq_QL hN L _ _ (hasSum_Khalf hN hJ) (Vop N J (one N))
  refine h.congr_fun fun s => ?_
  split_ifs
  · rfl
  · rw [PiS_V_one hN, norm_smul, Real.sq_sqrt (kS_nonneg hN hJ.le s), Real.norm_eq_abs, Theta,
      ← sq_abs (kConc N (s 0) J * kConc N (s 2) J)]
    ring

/-- ★ certint6 RQb: ‖Q_L R_τ K^{1/2} V 1‖² = Σ_{s ∉ box L} r_{s_τ}² k_s (k_t k_b)² Θ(s) -/
theorem norm_QL_RKhalf_V_sq (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (L : ℕ) (τ : Fin 3) :
    HasSum (fun s => if s ∈ box L then 0 else
        rate N (s τ) J ^ 2 * kS N J s * (kConc N (s 0) J * kConc N (s 2) J) ^ 2 * Theta N s)
      (‖QL N L (RKhalf N J τ (Vop N J (one N)))‖ ^ 2) := by
  have h := hasSum_norm_sq_QL hN L _ _ (hasSum_RKhalf hN hJ τ) (Vop N J (one N))
  refine h.congr_fun fun s => ?_
  split_ifs
  · rfl
  · rw [PiS_V_one hN, norm_smul, mul_pow (rate N (s τ) J), Real.sq_sqrt (kS_nonneg hN hJ.le s), Real.norm_eq_abs,
      Theta, ← sq_abs (kConc N (s 0) J * kConc N (s 2) J)]
    ring

end G2S4a
