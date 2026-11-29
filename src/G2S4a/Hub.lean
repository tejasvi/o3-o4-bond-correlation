/-
G2S4a.Hub (Phase 3 stage C, §2): part (ii) of hRecoupling4 from the tetrahedral formula T5. The
vertical matrix element <I_s', Π_a(x0,x1) Π_b(x1,x2) I_s> is the integral of G Ψ, with Ψ(z) = Π_{s'2}(z0,z1) Π_b(z1,z2)
Π_{s'1}(z0,z2) and G = Σ_g P_{h_g} Δ, Δ(y) = Π_{s0}(y0,y1) Π_a(y0,y2) Π_{s1}(y1,y2), h_g = (s'0, s2, g) (the product formula
of ZProd in the variable y2); multiplicity one (MO4) on P_h Ψ makes each hub term <I_h, Ψ> <Δ, I_h> / Θ_h, a product of two
tetrahedra. With T5 and Θ_4 = Π(l+1) [adm] this is the replay's matrix replayM4.
-/
import G2S4a.ZProd

noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### Rearranging product integrals -/

theorem insertNth_three_zero (u : Sph 4) (y : Fin 3 → Sph 4) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 4) 0 = y 0 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 4) (3 : Fin 4) u y 0
  | rfl

theorem insertNth_three_one (u : Sph 4) (y : Fin 3 → Sph 4) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 4) 1 = y 1 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 4) (3 : Fin 4) u y 1
  | rfl

theorem insertNth_three_two (u : Sph 4) (y : Fin 3 → Sph 4) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 4) 2 = y 2 := by
  first
  | exact Fin.insertNth_apply_succAbove (α := fun _ : Fin 4 => Sph 4) (3 : Fin 4) u y 2
  | rfl

theorem insertNth_three_three (u : Sph 4) (y : Fin 3 → Sph 4) : (Fin.insertNth (3 : Fin 4) u y : Fin 4 → Sph 4) 3 = u := by
  first
  | exact Fin.insertNth_apply_same (α := fun _ : Fin 4 => Sph 4) (3 : Fin 4) u y
  | rfl

/-- ∫ over four points = ∫ over three, then the fourth -/
theorem integral_fin4_split (T : (Fin 4 → Sph 4) → ℝ) (hT : Continuous T) :
    ∫ x, T x ∂(freeMeasure 4 (Fin 4)) = ∫ y, ∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 4) ∂(mu3 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => Sph 4) 3
  have hmp : MeasurePreserving e (freeMeasure 4 (Fin 4)) ((omega 4).prod (Measure.pi fun _ : Fin 3 => omega 4)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 4 => omega 4) 3
  have hmp' := MeasurePreserving.symm e hmp
  have hint : Integrable (fun p => T (e.symm p)) ((omega 4).prod (Measure.pi fun _ : Fin 3 => omega 4)) :=
    (hmp'.integrable_comp_emb e.symm.measurableEmbedding).mpr (integrable_of_continuous_compact _ hT)
  rw [← hmp'.integral_comp e.symm.measurableEmbedding T, integral_prod_symm _ hint]
  rfl

/-- integrals over a pi type are invariant under a permutation of the coordinates -/
theorem integral_pi_perm {ι : Type*} [Fintype ι] [DecidableEq ι] (τ : ι ≃ ι) (F : (ι → Sph 4) → ℝ) :
    ∫ t, F t ∂(Measure.pi fun _ : ι => omega 4) = ∫ t, F (fun i => t (τ i)) ∂(Measure.pi fun _ : ι => omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hmp := measurePreserving_piCongrLeft (fun _ : ι => omega 4) τ.symm
  rw [← hmp.integral_comp (MeasurableEquiv.piCongrLeft (fun _ : ι => Sph 4) τ.symm).measurableEmbedding F]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show F (MeasurableEquiv.piCongrLeft (fun _ : ι => Sph 4) τ.symm t) = F (fun i => t (τ i))
  congr 1
  funext i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]

/-- ∫ over Col × (Fin 2 → Sph) as one integral over Fin 3 ⊕ Fin 2 → Sph -/
theorem integral_col_pair (F : Col 4 × (Fin 2 → Sph 4) → ℝ) (hF : Continuous F) :
    ∫ x, ∫ p, F (x, p) ∂(Measure.pi fun _ : Fin 2 => omega 4) ∂(mu3 4) =
      ∫ t, F (fun i => t (Sum.inl i), fun j => t (Sum.inr j)) ∂(Measure.pi fun _ : Fin 3 ⊕ Fin 2 => omega 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 3 ⊕ Fin 2 => Sph 4) (fun _ => omega 4)
  rw [← integral_prod F (integrable_of_continuous_compact _ hF),
    show mu3 4 = Measure.pi fun _ : Fin 3 => omega 4 from rfl,
    ← hmp.integral_comp (MeasurableEquiv.sumPiEquivProdPi _).measurableEmbedding F]
  rfl

/-! ### The triangle functions -/

theorem cont_zij (l : ℕ) (i j : Fin 3) : Continuous fun y : Col 4 => zonal 4 l (y i) (y j) :=
  cont_zonal_comp l (continuous_apply i) (continuous_apply j)

/-- Δ(y) = Π_{s0}(y0,y1) Π_a(y0,y2) Π_{s1}(y1,y2), rows y = (x0, w, v) -/
def triA (a : ℕ) (s : Fin 3 → ℕ) : C(Col 4, ℝ) :=
  ⟨fun y => zonal 4 (s 0) (y 0) (y 1) * zonal 4 a (y 0) (y 2) * zonal 4 (s 1) (y 1) (y 2),
    ((cont_zij (s 0) 0 1).mul (cont_zij a 0 2)).mul (cont_zij (s 1) 1 2)⟩

/-- Ψ(z) = Π_{s'2}(z0,z1) Π_b(z1,z2) Π_{s'1}(z0,z2), rows z = (w', x2, x1) -/
def triB (b : ℕ) (s' : Fin 3 → ℕ) : C(Col 4, ℝ) :=
  ⟨fun z => zonal 4 (s' 2) (z 0) (z 1) * zonal 4 b (z 1) (z 2) * zonal 4 (s' 1) (z 0) (z 2),
    ((cont_zij (s' 2) 0 1).mul (cont_zij b 1 2)).mul (cont_zij (s' 1) 0 2)⟩

theorem triA_apply (a : ℕ) (s : Fin 3 → ℕ) (y : Col 4) :
    triA a s y = zonal 4 (s 0) (y 0) (y 1) * zonal 4 a (y 0) (y 2) * zonal 4 (s 1) (y 1) (y 2) := rfl

theorem triB_apply (b : ℕ) (s' : Fin 3 → ℕ) (z : Col 4) :
    triB b s' z = zonal 4 (s' 2) (z 0) (z 1) * zonal 4 b (z 1) (z 2) * zonal 4 (s' 1) (z 0) (z 2) := rfl

theorem triB_rot (b : ℕ) (s' : Fin 3 → ℕ) (A : Amb 4 ≃ₗᵢ[ℝ] Amb 4) (z : Col 4) :
    triB b s' (rotC A z) = triB b s' z := by
  show zonal 4 (s' 2) (rotS A (z 0)) (rotS A (z 1)) * zonal 4 b (rotS A (z 1)) (rotS A (z 2)) *
    zonal 4 (s' 1) (rotS A (z 0)) (rotS A (z 2)) = _
  rw [zonal_rotS, zonal_rotS, zonal_rotS]
  rfl

theorem toL2_triB_mem (b : ℕ) (s' : Fin 3 → ℕ) : toL2 (mu3 4) (triB b s') ∈ Hinv 4 := by
  have h := mop_mem_Hinv (triB b s') (fun A x => triB_rot b s' A x) (one 4) one_mem_Hinv
  rwa [one, mop_toL2, mul_one] at h

theorem inner_toL2_toL2 (f g : C(Col 4, ℝ)) :
    ⟪toL2 (mu3 4) f, toL2 (mu3 4) g⟫_ℝ = ∫ x, f x * g x ∂(mu3 4) := by
  rw [inner_toL2_left]
  refine integral_congr_ae ?_
  filter_upwards [toL2_ae (mu3 4) g] with x hx
  rw [hx]

/-! ### One hub term -/

/-- ⟪Δ, P_h Ψ⟫ = ⟪I_h, Ψ⟫ ⟪Δ, I_h⟫ / Θ_h (multiplicity one) -/
theorem inner_triA_PiS_triB (a b : ℕ) (s s' h : Fin 3 → ℕ) :
    ⟪toL2 (mu3 4) (triA a s), PiS 4 h (toL2 (mu3 4) (triB b s'))⟫_ℝ =
      (∫ z, thetaC 4 h z * triB b s' z ∂(mu3 4)) * (∫ y, triA a s y * thetaC 4 h y ∂(mu3 4)) / Theta 4 h := by
  have hv : PiS 4 h (toL2 (mu3 4) (triB b s')) ∈ Hinv 4 := PiS_mem_Hinv h (toL2_triB_mem b s')
  have hPv : PiS 4 h (PiS 4 h (toL2 (mu3 4) (triB b s'))) = PiS 4 h (toL2 (mu3 4) (triB b s')) :=
    PiS_idem (by norm_num) h _
  have hMO := MO4 h hv hPv
  have h1 : ⟪eS 4 h, PiS 4 h (toL2 (mu3 4) (triB b s'))⟫_ℝ = ⟪eS 4 h, toL2 (mu3 4) (triB b s')⟫_ℝ := by
    rw [← sa_inner _ (PiS_isSelfAdjoint h), PiS_eS (by norm_num)]
  rw [hMO, real_inner_smul_right, h1, eS, real_inner_smul_left, real_inner_smul_right, thetaFn, inner_toL2_toL2,
    inner_toL2_toL2]
  have hΘ : 0 ≤ Theta 4 h := by unfold Theta; positivity
  have hs : (Real.sqrt (Theta 4 h))⁻¹ * (Real.sqrt (Theta 4 h))⁻¹ = (Theta 4 h)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hΘ]
  rw [div_eq_mul_inv, ← hs]
  ring

/-- ⟪Δ, I_h⟫ is the tetrahedron tet a s0 s'0 s2 g s1 -/
theorem integral_triA_thetaC (a : ℕ) (s s' : Fin 3 → ℕ) (g : ℕ) :
    ∫ y, triA a s y * thetaC 4 ![s' 0, s 2, g] y ∂(mu3 4) = tet 4 a (s 0) (s' 0) (s 2) g (s 1) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  set T : (Fin 4 → Sph 4) → ℝ := fun x => zonal 4 a (x 0) (x 1) * zonal 4 (s 0) (x 0) (x 2) *
    zonal 4 (s' 0) (x 0) (x 3) * zonal 4 (s 2) (x 2) (x 3) * zonal 4 g (x 1) (x 3) * zonal 4 (s 1) (x 1) (x 2) with hT
  have hTc : Continuous T := by
    have c := fun (l : ℕ) (i j : Fin 4) => cont_zonal_comp (N := 4) l (continuous_apply (A := fun _ : Fin 4 => Sph 4) i)
      (continuous_apply (A := fun _ : Fin 4 => Sph 4) j)
    exact (((((c a 0 1).mul (c (s 0) 0 2)).mul (c (s' 0) 0 3)).mul (c (s 2) 2 3)).mul (c g 1 3)).mul (c (s 1) 1 2)
  have htet : tet 4 a (s 0) (s' 0) (s 2) g (s 1) = ∫ x, T x ∂(freeMeasure 4 (Fin 4)) := rfl
  rw [htet, integral_fin4_split T hTc]
  -- swap the rows 1 and 2 of y
  have hsw : ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 4)) ∂(Measure.pi fun _ : Fin 3 => omega 4) =
      ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u (fun i => y (Equiv.swap (1 : Fin 3) 2 i))) ∂(omega 4))
        ∂(Measure.pi fun _ : Fin 3 => omega 4) := integral_pi_perm (Equiv.swap (1 : Fin 3) 2) _
  rw [show (mu3 4) = Measure.pi fun _ : Fin 3 => omega 4 from rfl, hsw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have e0 : (Equiv.swap (1 : Fin 3) 2) 0 = 0 := by decide
  have e1 : (Equiv.swap (1 : Fin 3) 2) 1 = 2 := by decide
  have e2 : (Equiv.swap (1 : Fin 3) 2) 2 = 1 := by decide
  simp only [thetaC_apply, triA_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hT, insertNth_three_zero, insertNth_three_one, insertNth_three_two, insertNth_three_three, e0, e1, e2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [zonal_symm 4 (s 1) (y 2) (y 1)]
  ring

/-- ⟪I_h, Ψ⟫ is the tetrahedron tet b s'1 g s'0 s2 s'2 -/
theorem integral_thetaC_triB (b : ℕ) (s s' : Fin 3 → ℕ) (g : ℕ) :
    ∫ z, thetaC 4 ![s' 0, s 2, g] z * triB b s' z ∂(mu3 4) = tet 4 b (s' 1) g (s' 0) (s 2) (s' 2) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  set T : (Fin 4 → Sph 4) → ℝ := fun x => zonal 4 b (x 0) (x 1) * zonal 4 (s' 1) (x 0) (x 2) *
    zonal 4 g (x 0) (x 3) * zonal 4 (s' 0) (x 2) (x 3) * zonal 4 (s 2) (x 1) (x 3) * zonal 4 (s' 2) (x 1) (x 2) with hT
  have hTc : Continuous T := by
    have c := fun (l : ℕ) (i j : Fin 4) => cont_zonal_comp (N := 4) l (continuous_apply (A := fun _ : Fin 4 => Sph 4) i)
      (continuous_apply (A := fun _ : Fin 4 => Sph 4) j)
    exact (((((c b 0 1).mul (c (s' 1) 0 2)).mul (c g 0 3)).mul (c (s' 0) 2 3)).mul (c (s 2) 1 3)).mul (c (s' 2) 1 2)
  have htet : tet 4 b (s' 1) g (s' 0) (s 2) (s' 2) = ∫ x, T x ∂(freeMeasure 4 (Fin 4)) := rfl
  rw [htet, integral_fin4_split T hTc]
  -- reverse the rows of z
  have hsw : ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u y) ∂(omega 4)) ∂(Measure.pi fun _ : Fin 3 => omega 4) =
      ∫ y, (∫ u, T (Fin.insertNth (3 : Fin 4) u (fun i => y (Equiv.swap (0 : Fin 3) 2 i))) ∂(omega 4))
        ∂(Measure.pi fun _ : Fin 3 => omega 4) := integral_pi_perm (Equiv.swap (0 : Fin 3) 2) _
  rw [show (mu3 4) = Measure.pi fun _ : Fin 3 => omega 4 from rfl, hsw]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e0 : (Equiv.swap (0 : Fin 3) 2) 0 = 2 := by decide
  have e1 : (Equiv.swap (0 : Fin 3) 2) 1 = 1 := by decide
  have e2 : (Equiv.swap (0 : Fin 3) 2) 2 = 0 := by decide
  simp only [thetaC_apply, triB_apply]
  rw [← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [hT, insertNth_three_zero, insertNth_three_one, insertNth_three_two, insertNth_three_three, e0, e1, e2,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [zonal_symm 4 b (z 2) (z 1), zonal_symm 4 (s' 1) (z 2) (z 0), zonal_symm 4 (s' 2) (z 1) (z 0)]
  ring

/-! ### The sum over the hubs -/

/-- G(z) = ∫ Π_{s'0}(z0,q0) Π_{s2}(z1,q1) Π_{s0}(q0,q1) Π_a(q0,z2) Π_{s1}(q1,z2) dq -/
def Gint (a : ℕ) (s s' : Fin 3 → ℕ) (z : Col 4) (q : Fin 2 → Sph 4) : ℝ :=
  zonal 4 (s' 0) (z 0) (q 0) * zonal 4 (s 2) (z 1) (q 1) * zonal 4 (s 0) (q 0) (q 1) *
    (zonal 4 a (q 0) (z 2) * zonal 4 (s 1) (q 1) (z 2))

theorem continuous_Gint (a : ℕ) (s s' : Fin 3 → ℕ) :
    Continuous fun p : Col 4 × (Fin 2 → Sph 4) => Gint a s s' p.1 p.2 := by
  have cz : ∀ i : Fin 3, Continuous fun p : Col 4 × (Fin 2 → Sph 4) => p.1 i :=
    fun i => (continuous_apply i).comp continuous_fst
  have cq : ∀ j : Fin 2, Continuous fun p : Col 4 × (Fin 2 → Sph 4) => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  exact (((cont_zonal_comp _ (cz 0) (cq 0)).mul (cont_zonal_comp _ (cz 1) (cq 1))).mul
    (cont_zonal_comp _ (cq 0) (cq 1))).mul ((cont_zonal_comp _ (cq 0) (cz 2)).mul (cont_zonal_comp _ (cq 1) (cz 2)))

def GC (a : ℕ) (s s' : Fin 3 → ℕ) : C(Col 4, ℝ) :=
  ⟨fun z => ∫ q, Gint a s s' z q ∂(Measure.pi fun _ : Fin 2 => omega 4), by
    have h4 := omega_isProbabilityMeasure 4 (by norm_num)
    have h := continuous_parametric_integral_of_continuous (μ := Measure.pi fun _ : Fin 2 => omega 4)
      (f := fun (z : Col 4) (q : Fin 2 → Sph 4) => Gint a s s' z q) (continuous_Gint a s s') isCompact_univ
    simpa only [Measure.restrict_univ] using h⟩

theorem GC_apply (a : ℕ) (s s' : Fin 3 → ℕ) (z : Col 4) :
    GC a s s' z = ∫ q, Gint a s s' z q ∂(Measure.pi fun _ : Fin 2 => omega 4) := rfl

/-- Σ_g P_{(s'0, s2, g)} Δ = G (the product formula in y2) -/
theorem sum_PiS_triA (a : ℕ) (s s' : Fin 3 → ℕ) :
    ∑ g ∈ Finset.range (a + s 1 + 1), PiS 4 ![s' 0, s 2, g] (toL2 (mu3 4) (triA a s)) = toL2 (mu3 4) (GC a s s') := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  simp only [PiS, kop_apply, ← map_sum]
  congr 1
  ext z
  rw [ContinuousMap.coe_sum, Finset.sum_apply]
  simp only [kint_apply]
  have hae : ∀ g : ℕ, ∫ y, zonalSC 4 ![s' 0, s 2, g] (z, y) * (toL2 (mu3 4) (triA a s)) y ∂(mu3 4) =
      ∫ y, zonalSC 4 ![s' 0, s 2, g] (z, y) * triA a s y ∂(mu3 4) := by
    intro g
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 4) (triA a s)] with y hy
    rw [hy]
  simp only [hae]
  have hc : ∀ g : ℕ, Continuous fun y : Col 4 => zonalSC 4 ![s' 0, s 2, g] (z, y) * triA a s y := fun g =>
    ((zonalSC 4 _).continuous.comp (continuous_const.prodMk continuous_id)).mul (triA a s).continuous
  rw [← integral_finsetSum _ fun g _ => integrable_of_continuous_compact _ (hc g)]
  have hcs : Continuous fun y : Col 4 => ∑ g ∈ Finset.range (a + s 1 + 1),
      zonalSC 4 ![s' 0, s 2, g] (z, y) * triA a s y := continuous_finsetSum _ fun g _ => hc g
  rw [integral_col_last' _ hcs, GC_apply]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  have e : ∀ (g : ℕ) (v : Sph 4), zonalSC 4 ![s' 0, s 2, g] (z, Fin.insertNth (2 : Fin 3) v q) *
      triA a s (Fin.insertNth (2 : Fin 3) v q) =
      (zonal 4 (s' 0) (z 0) (q 0) * zonal 4 (s 2) (z 1) (q 1) * zonal 4 (s 0) (q 0) (q 1)) *
        (zonal 4 g (z 2) v * (zonal 4 a (q 0) v * zonal 4 (s 1) (q 1) v)) := by
    intro g v
    simp only [zonalSC, ContinuousMap.coe_mk, Fin.prod_univ_three, triA_apply, insertNth_two_zero,
      insertNth_two_one, insertNth_two_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  simp only [e]
  have hcv : ∀ g : ℕ, Continuous fun v : Sph 4 =>
      (zonal 4 (s' 0) (z 0) (q 0) * zonal 4 (s 2) (z 1) (q 1) * zonal 4 (s 0) (q 0) (q 1)) *
        (zonal 4 g (z 2) v * (zonal 4 a (q 0) v * zonal 4 (s 1) (q 1) v)) := fun g =>
    continuous_const.mul ((continuous_zonal_right 4 g (z 2)).mul
      ((continuous_zonal_right 4 a (q 0)).mul (continuous_zonal_right 4 (s 1) (q 1))))
  rw [integral_finsetSum _ fun g _ => integrable_of_continuous_compact _ (hcv g)]
  simp only [integral_const_mul]
  rw [← Finset.mul_sum, ← zonal4_mul_expand a (s 1) (q 0) (q 1) (z 2)]
  rfl

/-- ⟪I_s', Π_a Π_b I_s⟫ = ∫ G Ψ -/
theorem integral_theta_Zpq_eq_GC (a b : ℕ) (s s' : Fin 3 → ℕ) :
    ∫ x, thetaC 4 s' x * (zonal 4 a (x 0) (x 1) * zonal 4 b (x 1) (x 2) * thetaC 4 s x) ∂(mu3 4) =
      ∫ z, GC a s s' z * triB b s' z ∂(mu3 4) := by
  have h4 := omega_isProbabilityMeasure 4 (by norm_num)
  have L1 : ∀ x : Col 4, thetaC 4 s' x * (zonal 4 a (x 0) (x 1) * zonal 4 b (x 1) (x 2) * thetaC 4 s x) =
      ∫ p, phiZ s s' a b x p ∂(Measure.pi fun _ : Fin 2 => omega 4) := by
    intro x
    have hprod := integral_fintype_prod_eq_prod (ι := Fin 2) (E := fun _ => Sph 4) (μ := fun _ : Fin 2 => omega 4)
      (![fun u => zonal 4 (s' 0) (x 0) u * zonal 4 (s' 1) (x 1) u * zonal 4 (s' 2) (x 2) u,
        fun u => zonal 4 (s 0) (x 0) u * zonal 4 (s 1) (x 1) u * zonal 4 (s 2) (x 2) u])
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hprod
    unfold phiZ
    rw [integral_const_mul, hprod, thetaC_apply, thetaC_apply]
    ring
  have L2 : ∀ z : Col 4, GC a s s' z * triB b s' z =
      ∫ q, Gint a s s' z q * triB b s' z ∂(Measure.pi fun _ : Fin 2 => omega 4) := by
    intro z
    rw [GC_apply, integral_mul_const]
  rw [integral_congr_ae (Eventually.of_forall L1), integral_congr_ae (Eventually.of_forall L2)]
  have hc1 : Continuous fun p : Col 4 × (Fin 2 → Sph 4) => phiZ s s' a b p.1 p.2 := continuous_phiZ s s' a b
  have hc2 : Continuous fun p : Col 4 × (Fin 2 → Sph 4) => Gint a s s' p.1 p.2 * triB b s' p.1 :=
    (continuous_Gint a s s').mul ((triB b s').continuous.comp continuous_fst)
  rw [integral_col_pair (fun p => phiZ s s' a b p.1 p.2) hc1,
    integral_col_pair (fun p => Gint a s s' p.1 p.2 * triB b s' p.1) hc2]
  -- the coordinate change (x0,x1,x2,w',w) ↦ ((w',x2,x1),(x0,w))
  let τ : (Fin 3 ⊕ Fin 2) ≃ (Fin 3 ⊕ Fin 2) :=
    (Equiv.swap (Sum.inl 0) (Sum.inr 0)).trans (Equiv.swap (Sum.inl 1) (Sum.inl 2))
  rw [integral_pi_perm τ (fun t => Gint a s s' (fun i => t (Sum.inl i)) (fun j => t (Sum.inr j)) *
    triB b s' (fun i => t (Sum.inl i)))]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have t0 : τ (Sum.inl 0) = Sum.inr 0 := by decide
  have t1 : τ (Sum.inl 1) = Sum.inl 2 := by decide
  have t2 : τ (Sum.inl 2) = Sum.inl 1 := by decide
  have t3 : τ (Sum.inr 0) = Sum.inl 0 := by decide
  have t4 : τ (Sum.inr 1) = Sum.inr 1 := by decide
  simp only [phiZ, Gint, triB_apply, t0, t1, t2, t3, t4]
  rw [zonal_symm 4 b (t (Sum.inl 2)) (t (Sum.inl 1)), zonal_symm 4 (s' 0) (t (Sum.inr 0)) (t (Sum.inl 0)),
    zonal_symm 4 (s 1) (t (Sum.inr 1)) (t (Sum.inl 1)), zonal_symm 4 (s' 2) (t (Sum.inr 0)) (t (Sum.inl 2)),
    zonal_symm 4 (s' 1) (t (Sum.inr 0)) (t (Sum.inl 1))]
  ring

theorem Theta4_swap12 (p q r : ℕ) : Theta 4 ![p, q, r] = Theta 4 ![p, r, q] := by
  rw [Theta_N4, Theta_N4]
  have h : adm p q r ↔ adm p r q := by
    unfold adm
    constructor <;> rintro ⟨⟨k, hk⟩, h1, h2, h3⟩ <;> exact ⟨⟨k, by omega⟩, by omega, by omega, by omega⟩
  by_cases ha : adm p q r
  · rw [if_pos ha, if_pos (h.mp ha)]; ring
  · rw [if_neg ha, if_neg (fun h' => ha (h.mpr h'))]

/-- ★ the hub expansion of the vertical matrix element -/
theorem integral_theta_Zpq_hub (a b : ℕ) (s s' : Fin 3 → ℕ) :
    ∫ x, thetaC 4 s' x * (zonal 4 a (x 0) (x 1) * zonal 4 b (x 1) (x 2) * thetaC 4 s x) ∂(mu3 4) =
      ∑ g ∈ Finset.range (a + s 1 + 1),
        tet 4 a (s 0) (s' 0) (s 2) g (s 1) * tet 4 b (s' 1) g (s' 0) (s 2) (s' 2) / Theta 4 ![s' 0, g, s 2] := by
  rw [integral_theta_Zpq_eq_GC, ← inner_toL2_toL2, ← sum_PiS_triA, sum_inner]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [sa_inner _ (PiS_isSelfAdjoint _), inner_triA_PiS_triB, integral_thetaC_triB, integral_triA_thetaC,
    Theta4_swap12]
  ring

/-! ### Part (ii) from the tetrahedral formula -/

theorem sixjSqR_flip12' (a b c d e f : ℕ) : sixjSqR d e c a b f = sixjSqR a b c d e f := by
  unfold sixjSqR
  rw [G2Num.SixJ.sixjSq_flip12]

theorem sixjSqR_flip13' (a b c d e f : ℕ) : sixjSqR d b f a e c = sixjSqR a b c d e f := by
  unfold sixjSqR
  rw [G2Num.SixJ.sixjSq_flip13]

theorem sixjSqR_zero_abc {a b c d e f : ℕ} (h : ¬ G2Num.SixJ.triad a b c) : sixjSqR a b c d e f = 0 := by
  unfold sixjSqR G2Num.SixJ.sixjSq
  rw [if_neg (fun h' => h h'.1), Rat.cast_zero]

theorem sixjSqR_zero_dbf {a b c d e f : ℕ} (h : ¬ G2Num.SixJ.triad d b f) : sixjSqR a b c d e f = 0 := by
  unfold sixjSqR G2Num.SixJ.sixjSq
  rw [if_neg (fun h' => h h'.2.2.1), Rat.cast_zero]

theorem sixjSqR_zero_dec {a b c d e f : ℕ} (h : ¬ G2Num.SixJ.triad d e c) : sixjSqR a b c d e f = 0 := by
  unfold sixjSqR G2Num.SixJ.sixjSq
  rw [if_neg (fun h' => h h'.2.2.2), Rat.cast_zero]

theorem Theta4_of_adm (s : Fin 3 → ℕ) (h : adm (s 0) (s 1) (s 2)) :
    Theta 4 s = ((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1) := by
  have e : s = ![s 0, s 1, s 2] := by
    funext i
    fin_cases i <;> rfl
  rw [e, Theta_N4, if_pos h]
  rfl

/-- ⟪e_s', Π_p Π_q e_s⟫ in the replay's form, under T5 -/
theorem inner_eS_Zpq_of_tet4 (hT : ∀ a b c d e f : ℕ, tet 4 a b c d e f =
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1) *
        sixjSqR a b c d e f)
    {A p q : ℕ} (hp : p ≤ A) (hq : q ≤ A) {s s' : Fin 3 → ℕ} (hs : adm (s 0) (s 1) (s 2))
    (hs' : adm (s' 0) (s' 1) (s' 2)) :
    ⟪eS 4 s', mop (mu3 4) (Zpq 4 A p q) (eS 4 s)⟫_ℝ =
      Real.sqrt (((s' 0 : ℝ) + 1) * ((s' 1 : ℝ) + 1) * ((s' 2 : ℝ) + 1)) *
        Real.sqrt (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) *
        ∑ g ∈ Finset.range (p + s 1 + 1), (sixjSqR (s' 0) (s' 1) (s' 2) q (s 2) g * ((q : ℝ) + 1)) *
          (sixjSqR (s 2) g (s' 0) p (s 0) (s 1) * ((g : ℝ) + 1) * ((p : ℝ) + 1)) := by
  have hX : ⟪thetaFn 4 s', mop (mu3 4) (Zpq 4 A p q) (thetaFn 4 s)⟫_ℝ =
      ∫ x, thetaC 4 s' x * (zonal 4 p (x 0) (x 1) * zonal 4 q (x 1) (x 2) * thetaC 4 s x) ∂(mu3 4) := by
    rw [thetaFn, thetaFn, mop_toL2, inner_toL2_left]
    refine integral_congr_ae ?_
    filter_upwards [toL2_ae (mu3 4) (Zpq 4 A p q * thetaC 4 s)] with x hx
    rw [hx, ContinuousMap.mul_apply, Zpq_apply 4 A p q hp hq]
  set Ps : ℝ := ((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1) with hPs
  set Ps' : ℝ := ((s' 0 : ℝ) + 1) * ((s' 1 : ℝ) + 1) * ((s' 2 : ℝ) + 1) with hPs'
  have hΘs : Theta 4 s = Ps := Theta4_of_adm s hs
  have hΘs' : Theta 4 s' = Ps' := Theta4_of_adm s' hs'
  have e1 : (Real.sqrt Ps)⁻¹ * Ps = Real.sqrt Ps := by rw [inv_mul_eq_div, Real.div_sqrt]
  have e2 : (Real.sqrt Ps')⁻¹ * Ps' = Real.sqrt Ps' := by rw [inv_mul_eq_div, Real.div_sqrt]
  rw [eS, eS, map_smul, real_inner_smul_left, real_inner_smul_right, hX, integral_theta_Zpq_hub, hΘs, hΘs',
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [hT, hT, sixjSqR_flip12' p (s 0) (s' 0) (s 2) g (s 1), sixjSqR_flip13' q (s' 1) g (s' 0) (s 2) (s' 2)]
  by_cases hh : adm (s' 0) g (s 2)
  · have hH : Theta 4 ![s' 0, g, s 2] = ((s' 0 : ℝ) + 1) * ((g : ℝ) + 1) * ((s 2 : ℝ) + 1) := by
      rw [Theta_N4, if_pos hh]
    have hH0 : ((s' 0 : ℝ) + 1) * ((g : ℝ) + 1) * ((s 2 : ℝ) + 1) ≠ 0 := by positivity
    rw [hH]
    have key : ((p : ℝ) + 1) * ((s 0 : ℝ) + 1) * ((s' 0 : ℝ) + 1) * ((s 2 : ℝ) + 1) * ((g : ℝ) + 1) * ((s 1 : ℝ) + 1) *
        sixjSqR p (s 0) (s' 0) (s 2) g (s 1) * (((q : ℝ) + 1) * ((s' 1 : ℝ) + 1) * ((g : ℝ) + 1) * ((s' 0 : ℝ) + 1) *
          ((s 2 : ℝ) + 1) * ((s' 2 : ℝ) + 1) * sixjSqR q (s' 1) g (s' 0) (s 2) (s' 2)) /
        (((s' 0 : ℝ) + 1) * ((g : ℝ) + 1) * ((s 2 : ℝ) + 1)) =
        Ps * Ps' * ((sixjSqR q (s' 1) g (s' 0) (s 2) (s' 2) * ((q : ℝ) + 1)) *
          (sixjSqR p (s 0) (s' 0) (s 2) g (s 1) * ((g : ℝ) + 1) * ((p : ℝ) + 1))) := by
      rw [div_eq_iff hH0, hPs, hPs']
      ring
    rw [key]
    calc (Real.sqrt Ps')⁻¹ * ((Real.sqrt Ps)⁻¹ * (Ps * Ps' * ((sixjSqR q (s' 1) g (s' 0) (s 2) (s' 2) * ((q : ℝ) + 1)) *
          (sixjSqR p (s 0) (s' 0) (s 2) g (s 1) * ((g : ℝ) + 1) * ((p : ℝ) + 1)))))
        = ((Real.sqrt Ps')⁻¹ * Ps') * ((Real.sqrt Ps)⁻¹ * Ps) *
          ((sixjSqR q (s' 1) g (s' 0) (s 2) (s' 2) * ((q : ℝ) + 1)) *
            (sixjSqR p (s 0) (s' 0) (s 2) g (s 1) * ((g : ℝ) + 1) * ((p : ℝ) + 1))) := by ring
      _ = _ := by rw [e1, e2]
  · have hz : sixjSqR p (s 0) (s' 0) (s 2) g (s 1) = 0 := by
      refine sixjSqR_zero_dec fun ht => hh ?_
      obtain ⟨h0, h1, h2, h3⟩ := ht
      exact ⟨Nat.even_iff.mpr (by omega), by omega, by omega, by omega⟩
    have hH : Theta 4 ![s' 0, g, s 2] = 0 := by rw [Theta_N4, if_neg hh]
    rw [hH, hz]
    simp

/-- ★ T6 from T5: part (ii) of hRecoupling4 -/
theorem hRec4_ii_of_tet4 (hT : ∀ a b c d e f : ℕ, tet 4 a b c d e f =
      ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((c : ℝ) + 1) * ((d : ℝ) + 1) * ((e : ℝ) + 1) * ((f : ℝ) + 1) *
        sixjSqR a b c d e f) (L : ℕ) : hRec4_ii sixjSqR L := by
  intro J hJ Lv cA cB s hs s' hs'
  have hsa := (Finset.mem_filter.mp hs).2
  have hsa' := (Finset.mem_filter.mp hs').2
  have hb : ∀ τ, s τ ≤ L := fun τ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp hs).1 τ))
  have hb' : ∀ τ, s' τ ≤ L := fun τ => Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp
    (Finset.mem_filter.mp hs').1 τ))
  obtain ⟨φ, hφ⟩ : ∃ φ : ℕ → ℕ → ℕ → ℝ, ∀ g a b, φ g a b =
      (sixjSqR (s' 0) (s' 1) (s' 2) b (s 2) g * (((b : ℝ) + 1) * cB b)) *
        (sixjSqR (s 2) g (s' 0) a (s 0) (s 1) * ((g : ℝ) + 1) * (((a : ℝ) + 1) * cA a)) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hφA : ∀ g a b, a + s 1 < g → φ g a b = 0 := by
    intro g a b hg
    have hz : sixjSqR (s 2) g (s' 0) a (s 0) (s 1) = 0 := sixjSqR_zero_dbf fun ht => by
      obtain ⟨_, _, h2, _⟩ := ht
      omega
    rw [hφ, hz]
    ring
  have hφB : ∀ g a b, 2 * L < g → φ g a b = 0 := by
    intro g a b hg
    have hz : sixjSqR (s 2) g (s' 0) a (s 0) (s 1) = 0 := sixjSqR_zero_abc fun ht => by
      obtain ⟨_, _, h2, _⟩ := ht
      have := hb 2
      have := hb' 0
      omega
    rw [hφ, hz]
    ring
  have hL : vertMat 4 J Lv cA cB s' s =
      Real.sqrt (kS 4 J s') * Real.sqrt (kS 4 J s) *
        (Real.sqrt (((s' 0 : ℝ) + 1) * ((s' 1 : ℝ) + 1) * ((s' 2 : ℝ) + 1)) *
          Real.sqrt (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) *
          ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), φ g a b) := by
    rw [vertMat_eqN (by norm_num) hJ, inner_eS_mop_vertC]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb2 => ?_
    have ha' := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb2' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb2)
    rw [inner_eS_Zpq_of_tet4 hT ha' hb2' hsa hsa']
    have hsub : Finset.range (a + s 1 + 1) ⊆ Finset.range (Lv + 2 * L + 1) := fun g hg => by
      simp only [Finset.mem_range] at hg ⊢
      have := hb 1
      omega
    rw [← Finset.sum_subset hsub fun g _ hg => hφA g a b (by simp only [Finset.mem_range] at hg; omega)]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [hφ]
    ring
  have hR : replayM4 sixjSqR J L Lv cA cB s' s =
      Real.sqrt (((s' 0 : ℝ) + 1) * ((s' 1 : ℝ) + 1) * ((s' 2 : ℝ) + 1)) * Real.sqrt (kS 4 J s') *
        (Real.sqrt (((s 0 : ℝ) + 1) * ((s 1 : ℝ) + 1) * ((s 2 : ℝ) + 1)) * Real.sqrt (kS 4 J s)) *
        ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1), φ g a b := by
    have hW : ∀ t : Fin 3 → ℕ, Real.sqrt (W4 J (t 0) * W4 J (t 1) * W4 J (t 2)) =
        Real.sqrt (((t 0 : ℝ) + 1) * ((t 1 : ℝ) + 1) * ((t 2 : ℝ) + 1)) * Real.sqrt (kS 4 J t) := by
      intro t
      rw [← Real.sqrt_mul (show (0 : ℝ) ≤ ((t 0 : ℝ) + 1) * ((t 1 : ℝ) + 1) * ((t 2 : ℝ) + 1) by positivity)
        (kS 4 J t)]
      congr 1
      simp only [W4, kS, Fin.prod_univ_three]
      ring
    have hsub : Finset.range (2 * L + 1) ⊆ Finset.range (Lv + 2 * L + 1) := fun g hg => by
      simp only [Finset.mem_range] at hg ⊢
      omega
    unfold replayM4
    rw [hW s', hW s, ← Finset.sum_subset hsub fun g _ hg => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero
      fun b _ => hφB g a b (by simp only [Finset.mem_range] at hg; omega)]
    congr 1
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hφ]
  have e : ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), φ g a b =
      ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ a ∈ Finset.range (Lv + 1), ∑ b ∈ Finset.range (Lv + 1), φ g a b := by
    calc _ = ∑ a ∈ Finset.range (Lv + 1), ∑ g ∈ Finset.range (Lv + 2 * L + 1), ∑ b ∈ Finset.range (Lv + 1), φ g a b :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hL, hR, e]
  ring

end G2S4a
