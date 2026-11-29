/-
G2S4a.Link3 (post-freeze): the eigenvalue link at N = 3, in the signed basis eS3 s = (−1)^{(t+h+bb)/2} e_s of hRecoupling3,
through the generic family part of Link4: the family eS3 (st i) is orthonormal (hRecoupling3 (i)), invariant, and expands
P_L on H (hRecoupling3 (ii)); the replay matrix M3 is its matrix of T (hRecoupling3 (iii), (iv)).
-/
import G2S4a.Link4
import G2S4a.LinkDefs2

noncomputable section
open MeasureTheory Filter Topology Set Module
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

/-! ### The signed basis -/

theorem sign3_sq (s : Fin 3 → ℕ) :
    (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) * (-1 : ℝ) ^ ((s 0 + s 1 + s 2) / 2) = 1 := by
  rw [← mul_pow]
  norm_num

theorem eS3_mem_Hinv (s : Fin 3 → ℕ) : eS3 s ∈ Hinv 3 := by
  unfold eS3
  exact Submodule.smul_mem _ _ (eS_mem_Hinv (by norm_num) s)

theorem eS3_enum_mem {m : ℕ} (st : Fin m → Fin 3 → ℕ) (i : Fin m) : eS3 (st i) ∈ Hinv 3 := eS3_mem_Hinv _

theorem norm_eS3_enum (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (i : Fin m) :
    ‖eS3 (st i)‖ = 1 := by
  unfold eS3
  rw [norm_smul, norm_eS (st i) (hR3.1 _ (mem_enum hst i)), mul_one, norm_pow, norm_neg, norm_one, one_pow]

theorem inner_eS3_of_ne {s s' : Fin 3 → ℕ} (h : s ≠ s') : ⟪eS3 s, eS3 s'⟫_ℝ = 0 := by
  unfold eS3
  rw [real_inner_smul_left, real_inner_smul_right, inner_eS_of_ne (by norm_num) h, mul_zero, mul_zero]

theorem orthonormal_eS3_enum (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    Orthonormal ℝ (fun i => eS3 (st i)) :=
  ⟨fun i => norm_eS3_enum sixj three0 hR3 hst i, fun _ _ hij => inner_eS3_of_ne fun h => hij (hst.1 h)⟩

theorem eS3_proj (s : Fin 3 → ℕ) (y : Lp ℝ 2 (mu3 3)) : ⟪eS3 s, y⟫_ℝ • eS3 s = ⟪eS 3 s, y⟫_ℝ • eS 3 s := by
  have hσ := sign3_sq s
  unfold eS3
  rw [real_inner_smul_left, smul_smul]
  congr 1
  linear_combination ⟪eS 3 s, y⟫_ℝ * hσ

theorem inner_eS_sq_eq_eS3 (s : Fin 3 → ℕ) (z : Lp ℝ 2 (mu3 3)) : ⟪eS 3 s, z⟫_ℝ ^ 2 = ⟪eS3 s, z⟫_ℝ ^ 2 := by
  have hσ := sign3_sq s
  unfold eS3
  rw [real_inner_smul_left]
  linear_combination (-(⟪eS 3 s, z⟫_ℝ ^ 2)) * hσ

theorem exp_enum3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    ∀ x ∈ Hinv 3, PL 3 L x = ∑ i, ⟪eS3 (st i), x⟫_ℝ • eS3 (st i) := fun x hx => by
  rw [hR3.2.1 x hx, sum_admBox_enum hst]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eS3_proj]

/-! ### The replay matrix (N = 3) -/

theorem MOp3_eq_sandwich (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (Lv : ℕ) (cP cQ : ℕ → ℝ) (i j : Fin m) :
    MOp3 sixj three0 J L Lv cP cQ st i j =
      ⟪eS3 (st i), (Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv cP cQ) ∘L Khalf 3 J) (eS3 (st j))⟫_ℝ :=
  (hR3.2.2.1 J hJ Lv cP cQ (st j) (mem_enum hst j) (st i) (mem_enum hst i)).symm

theorem M3_eq_inner_Top (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (i j : Fin m) : M3 sixj three0 J L st i j = ⟪eS3 (st i), Top 3 J (eS3 (st j))⟫_ℝ := by
  have h3 : (2 : ℕ) ≤ 3 := by norm_num
  rw [show M3 sixj three0 J L st i j =
      MOp3 sixj three0 J L (2 * L) (fun a => kConc 3 a J) (fun a => kConc 3 a J) st i j from rfl,
    MOp3_eq_sandwich sixj three0 hR3 hJ hst, inner_eS3_sandwich hJ, ← vertMat_eqN h3 hJ,
    ← (hR3.2.2.2 J hJ (st j) (mem_enum hst j) (st i) (mem_enum hst i)).1]
  unfold eS3
  rw [map_smul, real_inner_smul_left, real_inner_smul_right]
  ring

theorem M3_eq_inner (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (i j : Fin m) : M3 sixj three0 J L st i j = ⟪eS3 (st i), S0op 3 J (eS3 (st j))⟫_ℝ := by
  rw [M3_eq_inner_Top sixj three0 hR3 hJ hst, S0op, ContinuousLinearMap.comp_apply, PH_of_mem _ (eS3_enum_mem st j)]

theorem M3_isSymmetric (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric :=
  isSymmetric_of_entries (fun i => eS3 (st i)) (by norm_num) hJ _ (M3_eq_inner_Top sixj three0 hR3 hJ hst)

theorem PL_S0_PL_apply3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (x : Lp ℝ 2 (mu3 3)) :
    (PL 3 L ∘L S0op 3 J ∘L PL 3 L) x = ∑ i, ∑ j, (M3 sixj three0 J L st i j * ⟪eS3 (st j), x⟫_ℝ) • eS3 (st i) :=
  PL_S0_PL_apply_gen (fun i => eS3 (st i)) (by norm_num) hJ (eS3_enum_mem st) (exp_enum3 sixj three0 hR3 hst) _
    (M3_eq_inner_Top sixj three0 hR3 hJ hst) x

/-- ★ the eigenvalues of the replay matrix are the deflation eigenvalues of P_L S0 P_L (N = 3) -/
theorem dLam_PL_S0_eq_M3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m) :
    dLam (PL 3 L ∘L S0op 3 J ∘L PL 3 L) k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ :=
  dLam_PL_S0_eq_gen (fun i => eS3 (st i)) (by norm_num) hJ (orthonormal_eS3_enum sixj three0 hR3 hst)
    (eS3_enum_mem st) (exp_enum3 sixj three0 hR3 hst) _ (M3_eq_inner_Top sixj three0 hR3 hJ hst) hM k hk

theorem eig_M3_le_lam (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m) :
    hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ lam 3 J (k + 1) := by
  rw [← dLam_PL_S0_eq_M3 sixj three0 hR3 hJ st hst hM k hk, lam, Nat.add_sub_cancel]
  exact dLam_PL_le (by norm_num) hJ L k

theorem lam_le_eig_M3_tri (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ)
    (hR3 : ∀ L, hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ)
    (hst : IsEnum L st) (hM : (Matrix.toEuclideanLin (M3 sixj three0 J L st)).IsSymmetric) (k : ℕ) (hk : k < m)
    (hμ : Real.exp (2 * J) * kapQtri 3 J L < hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩) :
    lam 3 J (k + 1) ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ +
      (Real.exp (2 * J) * Real.sqrt (kConc 3 0 J ^ 3 * kapQtri 3 J L)) ^ 2 /
        (hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - Real.exp (2 * J) * kapQtri 3 J L) := by
  have he := dLam_PL_S0_eq_M3 sixj three0 (hR3 L) hJ st hst hM k hk
  rw [← he] at hμ ⊢
  rw [lam, Nat.add_sub_cancel]
  exact dLam_le_schur_tri (by norm_num) hJ (hAdmVanish_of_hRecoupling3 sixj three0 hR3) L k hμ

/-! ### Coordinates (N = 3) -/

theorem embS3_mem_Hinv {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y : EuclideanSpace ℝ (Fin m)) : embS3 st y ∈ Hinv 3 :=
  embE_mem_Hinv (fun i => eS3 (st i)) (eS3_enum_mem st) y

theorem inner_eS3_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin m) : ⟪eS3 (st i), embS3 st y⟫_ℝ = y i :=
  inner_embE (orthonormal_eS3_enum sixj three0 hR3 hst) y i

theorem norm_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (y : EuclideanSpace ℝ (Fin m)) : ‖embS3 st y‖ = ‖y‖ :=
  norm_embE (orthonormal_eS3_enum sixj three0 hR3 hst) y

theorem coordS3_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (y : EuclideanSpace ℝ (Fin m)) : coordS3 st (embS3 st y) = y :=
  coord_embE (orthonormal_eS3_enum sixj three0 hR3 hst) y

theorem PL_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (y : EuclideanSpace ℝ (Fin m)) : PL 3 L (embS3 st y) = embS3 st y :=
  PL_embE_of_exp (fun i => eS3 (st i)) (orthonormal_eS3_enum sixj three0 hR3 hst) (eS3_enum_mem st)
    (exp_enum3 sixj three0 hR3 hst) y

theorem embS3_coordS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 3))
    (hx : x ∈ Hinv 3) (hPx : PL 3 L x = x) : embS3 st (coordS3 st x) = x :=
  embE_coord_of_exp (fun i => eS3 (st i)) (exp_enum3 sixj three0 hR3 hst) x hx hPx

theorem PL_op_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (Op : Lp ℝ 2 (mu3 3) →L[ℝ] Lp ℝ 2 (mu3 3)) (hOpH : ∀ y ∈ Hinv 3, Op y ∈ Hinv 3)
    (MOp : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, MOp i j = ⟪eS3 (st i), Op (eS3 (st j))⟫_ℝ)
    (y : EuclideanSpace ℝ (Fin m)) : PL 3 L (Op (embS3 st y)) = embS3 st (Matrix.toEuclideanLin MOp y) :=
  PL_op_embE (fun i => eS3 (st i)) (eS3_enum_mem st) (exp_enum3 sixj three0 hR3 hst) Op hOpH MOp hent y

theorem PL_S0_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st)
    (y : EuclideanSpace ℝ (Fin m)) :
    PL 3 L (S0op 3 J (embS3 st y)) = embS3 st (Matrix.toEuclideanLin (M3 sixj three0 J L st) y) :=
  PL_op_embS3 sixj three0 hR3 hst (S0op 3 J) (fun z _ => Top_mem (by norm_num) hJ _ (PH_mem z)) _
    (M3_eq_inner sixj three0 hR3 hJ hst) y

theorem abs_quad_M3v_sub_le (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {J : ℝ} (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (Lv : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    |⟪Matrix.toEuclideanLin (MOp3 sixj three0 J L Lv (fun a => kConc 3 a J) (fun a => kConc 3 a J) st) y, y⟫_ℝ -
      ⟪Matrix.toEuclideanLin (M3 sixj three0 J L st) y, y⟫_ℝ| ≤
      kConc 3 0 J ^ 3 * (ktail 3 J Lv * (2 * Real.exp J + ktail 3 J Lv)) * ‖y‖ ^ 2 := by
  have h3 : (2 : ℕ) ≤ 3 := by norm_num
  obtain ⟨V, hV⟩ : ∃ V, V = Khalf 3 J ∘L mop (mu3 3) (vertC 3 Lv (fun a => kConc 3 a J) (fun a => kConc 3 a J)) ∘L
      Khalf 3 J := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = embE (fun i => eS3 (st i)) y := ⟨_, rfl⟩
  have hent1 : ∀ i j, MOp3 sixj three0 J L Lv (fun a => kConc 3 a J) (fun a => kConc 3 a J) st i j =
      ⟪eS3 (st i), V (eS3 (st j))⟫_ℝ := by
    intro i j
    rw [hV]
    exact MOp3_eq_sandwich sixj three0 hR3 hJ hst Lv _ _ i j
  rw [quad_embE (fun i => eS3 (st i)) V _ hent1 y,
    quad_embE (fun i => eS3 (st i)) (Top 3 J) _ (M3_eq_inner_Top sixj three0 hR3 hJ hst) y, ← hz,
    ← inner_sub_right, ← ContinuousLinearMap.sub_apply]
  have hn : ‖z‖ = ‖y‖ := by
    rw [hz]
    exact norm_embE (orthonormal_eS3_enum sixj three0 hR3 hst) y
  have hop : ‖V - Top 3 J‖ ≤ kConc 3 0 J ^ 3 * (ktail 3 J Lv * (2 * Real.exp J + ktail 3 J Lv)) := by
    rw [norm_sub_rev, hV]
    exact norm_Top_sub_vert_le h3 hJ Lv
  calc |⟪z, (V - Top 3 J) z⟫_ℝ| ≤ ‖z‖ * ‖(V - Top 3 J) z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖V - Top 3 J‖ * ‖z‖) := mul_le_mul_of_nonneg_left ((V - Top 3 J).le_opNorm z) (norm_nonneg _)
    _ ≤ ‖z‖ * ((kConc 3 0 J ^ 3 * (ktail 3 J Lv * (2 * Real.exp J + ktail 3 J Lv))) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) (norm_nonneg _)
    _ = kConc 3 0 J ^ 3 * (ktail 3 J Lv * (2 * Real.exp J + ktail 3 J Lv)) * ‖y‖ ^ 2 := by
        rw [hn]
        ring

theorem vecWeight_embS3 (sixj : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (three0 : ℕ → ℕ → ℕ → ℝ) {L : ℕ}
    (hR3 : hRecoupling3 sixj three0 L) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (J δ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 3 J s * ⟪eS 3 s, embS3 st y⟫_ℝ ^ 2 =
      ∑ i, Real.exp (2 * δ * Psi (st i)) * kS 3 J (st i) * y i ^ 2 := by
  rw [sum_admBox_enum hst]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eS_sq_eq_eS3, inner_eS3_embS3 sixj three0 hR3 hst]

/-! ### The recorded statements (N = 3) -/

theorem dLam_PL_S0_eq_M3_holds : stmt_dLam_PL_S0_eq_M3 := by
  intro sixj three0 L hR3 J hJ m st hst hM k hk
  exact dLam_PL_S0_eq_M3 sixj three0 hR3 hJ st hst hM k hk

theorem eig_M3_le_lam_holds : stmt_eig_M3_le_lam := by
  intro sixj three0 L hR3 J hJ m st hst hM k hk
  exact eig_M3_le_lam sixj three0 hR3 hJ st hst hM k hk

theorem lam_le_eig_M3_tri_holds : stmt_lam_le_eig_M3_tri := by
  intro sixj three0 hR3 J hJ L m st hst hM k hk hμ
  exact lam_le_eig_M3_tri sixj three0 hR3 hJ L st hst hM k hk hμ

theorem norm_embS3_holds : stmt_norm_embS3 := by
  intro sixj three0 L hR3 m st hst y
  exact norm_embS3 sixj three0 hR3 hst y

theorem embS3_coordS3_holds : stmt_embS3_coordS3 := by
  intro sixj three0 L hR3 m st hst x hx hPx
  exact embS3_coordS3 sixj three0 hR3 hst x hx hPx

theorem PL_op_embS3_holds : stmt_PL_op_embS3 := by
  intro sixj three0 L hR3 m st hst Op hOpH MOp hent y
  exact PL_op_embS3 sixj three0 hR3 hst Op hOpH MOp hent y

theorem PL_S0_embS3_holds : stmt_PL_S0_embS3 := by
  intro sixj three0 L hR3 J hJ m st hst y
  exact PL_S0_embS3 sixj three0 hR3 hJ hst y

theorem abs_quad_M3v_sub_le_holds : stmt_abs_quad_M3v_sub_le := by
  intro sixj three0 L hR3 J hJ m st hst Lv y
  exact abs_quad_M3v_sub_le sixj three0 hR3 hJ st hst Lv y

theorem vecWeight_embS3_v2_holds : stmt_vecWeight_embS3_v2 := by
  intro sixj three0 L hR3 m st hst J δ y
  exact vecWeight_embS3 sixj three0 hR3 hst J δ y

end G2S4a
