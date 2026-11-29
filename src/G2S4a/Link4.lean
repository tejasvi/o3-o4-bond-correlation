/-
G2S4a.Link4 (post-freeze): the eigenvalue link at N = 4. A generic-N part works with any orthonormal family b of
invariant vectors that expands P_L on H (∀ x ∈ H, P_L x = Σ_i ⟪b_i, x⟫ b_i): then P_L S0 P_L acts as the matrix
⟪b_i, T b_j⟫, its deflation eigenvalues are the matrix eigenvalues, and coordinates translate vectors. At N = 4 the family
is e_{st i} for an enumeration st of admBox L (hRecoupling4 (i) gives the expansion), and the matrix is the replay matrix
M4 (hRecoupling4 (ii), (iii)).
-/
import G2S4a.LinkGen

noncomputable section
open MeasureTheory Filter Topology Set Module
open scoped InnerProductSpace

namespace G2S4a

open G2Kernel

variable {N : ℕ}

/-! ### The basis e_s is invariant; enumerations -/

theorem gTB_rot (s : Fin 3 → ℕ) (A : Amb N ≃ₗᵢ[ℝ] Amb N) (x : Col N) : gTB N s (rotC A x) = gTB N s x := by
  simp only [gTB, ContinuousMap.coe_mk, rotC, zonal_rotS]

theorem eS_mem_Hinv (hN : 2 ≤ N) (s : Fin 3 → ℕ) : eS N s ∈ Hinv N := by
  have h1 : toL2 (mu3 N) (gTB N s) ∈ Hinv N := by
    have h := mop_mem_Hinv (gTB N s) (fun A x => gTB_rot s A x) (one N) one_mem_Hinv
    rwa [one, mop_toL2, mul_one] at h
  have h2 : thetaFn N s ∈ Hinv N := by
    rw [thetaFn_eq_PiS hN]
    exact PiS_mem s _ h1
  rw [eS]
  exact Submodule.smul_mem _ _ h2

theorem mem_enum {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (i : Fin m) : st i ∈ admBox L :=
  (hst.2 _).mpr ⟨i, rfl⟩

theorem sum_admBox_enum {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) {X : Type*} [AddCommMonoid X]
    (f : (Fin 3 → ℕ) → X) : ∑ s ∈ admBox L, f s = ∑ i, f (st i) := by
  have he : admBox L = Finset.univ.map ⟨st, hst.1⟩ := by
    ext s
    rw [hst.2 s, Finset.mem_map]
    simp
  rw [he, Finset.sum_map]
  all_goals rfl

theorem PL_eS (hN : 2 ≤ N) {L : ℕ} {s : Fin 3 → ℕ} (hs : s ∈ box L) : PL N L (eS N s) = eS N s := by
  rw [← PiS_eS hN s]
  simp only [PL, ContinuousLinearMap.sum_apply]
  rw [Finset.sum_eq_single s]
  · exact PiS_idem hN s _
  · intro s' _ hs'
    rw [← ContinuousLinearMap.comp_apply, PiS_comp hN, if_neg hs']
    simp
  · intro h
    exact absurd hs h

/-! ### A family expanding P_L on H (any N) -/

section Fam

variable {m : ℕ} (b : Fin m → Lp ℝ 2 (mu3 N))

theorem embE_mem_Hinv (hbH : ∀ i, b i ∈ Hinv N) (y : EuclideanSpace ℝ (Fin m)) : embE b y ∈ Hinv N :=
  Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hbH i)

theorem PL_embE_of_exp {L : ℕ} (hb : Orthonormal ℝ b) (hbH : ∀ i, b i ∈ Hinv N)
    (hexp : ∀ x ∈ Hinv N, PL N L x = ∑ i, ⟪b i, x⟫_ℝ • b i) (y : EuclideanSpace ℝ (Fin m)) :
    PL N L (embE b y) = embE b y := by
  rw [hexp _ (embE_mem_Hinv b hbH y)]
  simp_rw [inner_embE hb]
  all_goals rfl

theorem embE_coord_of_exp {L : ℕ} (hexp : ∀ x ∈ Hinv N, PL N L x = ∑ i, ⟪b i, x⟫_ℝ • b i) (x : Lp ℝ 2 (mu3 N))
    (hx : x ∈ Hinv N) (hPx : PL N L x = x) : embE b (WithLp.toLp 2 fun i => ⟪b i, x⟫_ℝ) = x := by
  conv_rhs => rw [← hPx, hexp x hx]
  rfl

theorem PL_op_embE {L : ℕ} (hbH : ∀ i, b i ∈ Hinv N) (hexp : ∀ x ∈ Hinv N, PL N L x = ∑ i, ⟪b i, x⟫_ℝ • b i)
    (Op : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (hOpH : ∀ y ∈ Hinv N, Op y ∈ Hinv N)
    (MOp : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, MOp i j = ⟪b i, Op (b j)⟫_ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    PL N L (Op (embE b y)) = embE b (Matrix.toEuclideanLin MOp y) := by
  rw [hexp _ (hOpH _ (embE_mem_Hinv b hbH y))]
  unfold embE
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [toEuclideanLin_apply_coord, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

theorem quad_embE (Op : Lp ℝ 2 (mu3 N) →L[ℝ] Lp ℝ 2 (mu3 N)) (MOp : Matrix (Fin m) (Fin m) ℝ)
    (hent : ∀ i j, MOp i j = ⟪b i, Op (b j)⟫_ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪Matrix.toEuclideanLin MOp y, y⟫_ℝ = ⟪embE b y, Op (embE b y)⟫_ℝ := by
  rw [real_inner_comm, inner_eucl]
  unfold embE
  rw [map_sum, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord, real_inner_smul_left, inner_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, real_inner_smul_right, hent, mul_comm]

theorem isSymmetric_of_entries (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) (M : Matrix (Fin m) (Fin m) ℝ)
    (hent : ∀ i j, M i j = ⟪b i, Top N J (b j)⟫_ℝ) : (Matrix.toEuclideanLin M).IsSymmetric := by
  have hsym : ∀ i j, M i j = M j i := by
    intro i j
    rw [hent, hent, ← sa_inner _ (Top_isSelfAdjoint hN hJ)]
    exact real_inner_comm _ _
  intro y z
  rw [inner_eucl, inner_eucl]
  simp only [toEuclideanLin_apply_coord, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hsym]
  ring

theorem PL_S0_PL_apply_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) {L : ℕ} (hbH : ∀ i, b i ∈ Hinv N)
    (hexp : ∀ x ∈ Hinv N, PL N L x = ∑ i, ⟪b i, x⟫_ℝ • b i) (M : Matrix (Fin m) (Fin m) ℝ)
    (hent : ∀ i j, M i j = ⟪b i, Top N J (b j)⟫_ℝ) (x : Lp ℝ 2 (mu3 N)) :
    (PL N L ∘L S0op N J ∘L PL N L) x = ∑ i, ∑ j, (M i j * ⟪b j, x⟫_ℝ) • b i := by
  have hPLPH : PL N L (PH N x) = ∑ j, ⟪b j, x⟫_ℝ • b j := by
    rw [hexp _ (PH_mem x)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← sa_inner _ PH_isSelfAdjoint, PH_of_mem _ (hbH j)]
  have hT : ∀ j, PL N L (Top N J (b j)) = ∑ i, M i j • b i := by
    intro j
    rw [hexp _ (Top_mem hN hJ _ (hbH j))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hent]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, S0op, ContinuousLinearMap.comp_apply,
    PL_comm_PH, hPLPH, map_sum, map_sum]
  simp only [map_smul, hT, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

theorem dLam_PL_S0_eq_gen (hN : 2 ≤ N) {J : ℝ} (hJ : 0 < J) {L : ℕ} (hb : Orthonormal ℝ b)
    (hbH : ∀ i, b i ∈ Hinv N) (hexp : ∀ x ∈ Hinv N, PL N L x = ∑ i, ⟪b i, x⟫_ℝ • b i)
    (M : Matrix (Fin m) (Fin m) ℝ) (hent : ∀ i j, M i j = ⟪b i, Top N J (b j)⟫_ℝ)
    (hM : (Matrix.toEuclideanLin M).IsSymmetric) (k : ℕ) (hk : k < m) :
    dLam (PL N L ∘L S0op N J ∘L PL N L) k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ :=
  dLam_eq_eigenvalues _ (good_compress (PL N L) (PL_isSelfAdjoint L) (S0op N J) (S0op_good hN hJ)) b hb M
    (PL_S0_PL_apply_gen b hN hJ hbH hexp M hent) hM k hk

end Fam

/-! ### N = 4 -/

theorem eS_enum_mem {m : ℕ} (st : Fin m → Fin 3 → ℕ) (i : Fin m) : eS 4 (st i) ∈ Hinv 4 :=
  eS_mem_Hinv (by norm_num) _

theorem orthonormal_eS_enum {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    Orthonormal ℝ (fun i => eS 4 (st i)) := by
  refine ⟨fun i => norm_eS4 (Finset.mem_filter.mp (mem_enum hst i)).2, fun i j hij => ?_⟩
  exact inner_eS_of_ne (by norm_num) fun h => hij (hst.1 h)

theorem exp_enum4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {m : ℕ}
    {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    ∀ x ∈ Hinv 4, PL 4 L x = ∑ i, ⟪eS 4 (st i), x⟫_ℝ • eS 4 (st i) := fun x hx => by
  rw [hR.1 x hx, sum_admBox_enum hst]

theorem MOp4_eq_vertMat (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (Lv : ℕ) (cA cB : ℕ → ℝ) (i j : Fin m) :
    MOp4 sixjSq J L Lv cA cB st i j = vertMat 4 J Lv cA cB (st i) (st j) :=
  (hR.2.1 J hJ Lv cA cB (st j) (mem_enum hst j) (st i) (mem_enum hst i)).symm

theorem M4_eq_inner_Top (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (i j : Fin m) :
    M4 sixjSq J L st i j = ⟪eS 4 (st i), Top 4 J (eS 4 (st j))⟫_ℝ := by
  rw [(hR.2.2 J hJ (st j) (mem_enum hst j) (st i) (mem_enum hst i)).1]
  exact MOp4_eq_vertMat sixjSq hR hJ hst (2 * L) _ _ i j

theorem M4_eq_inner (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (i j : Fin m) :
    M4 sixjSq J L st i j = ⟪eS 4 (st i), S0op 4 J (eS 4 (st j))⟫_ℝ := by
  rw [M4_eq_inner_Top sixjSq hR hJ hst, S0op, ContinuousLinearMap.comp_apply, PH_of_mem _ (eS_enum_mem st j)]

theorem M4_isSymmetric (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) :
    (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric :=
  isSymmetric_of_entries (fun i => eS 4 (st i)) (by norm_num) hJ _ (M4_eq_inner_Top sixjSq hR hJ hst)

theorem PL_S0_PL_apply (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 4)) :
    (PL 4 L ∘L S0op 4 J ∘L PL 4 L) x = ∑ i, ∑ j, (M4 sixjSq J L st i j * ⟪eS 4 (st j), x⟫_ℝ) • eS 4 (st i) :=
  PL_S0_PL_apply_gen (fun i => eS 4 (st i)) (by norm_num) hJ (eS_enum_mem st) (exp_enum4 sixjSq hR hst) _
    (M4_eq_inner_Top sixjSq hR hJ hst) x

/-- ★ the eigenvalues of the replay matrix are the deflation eigenvalues of P_L S0 P_L (N = 4) -/
theorem dLam_PL_S0_eq_M4 (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m) :
    dLam (PL 4 L ∘L S0op 4 J ∘L PL 4 L) k = hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ :=
  dLam_PL_S0_eq_gen (fun i => eS 4 (st i)) (by norm_num) hJ (orthonormal_eS_enum hst) (eS_enum_mem st)
    (exp_enum4 sixjSq hR hst) _ (M4_eq_inner_Top sixjSq hR hJ hst) hM k hk

/-- ★ interlacing: the matrix eigenvalue is a lower bound of λ_{k+1} -/
theorem eig_M4_le_lam (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m) :
    hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ ≤ lam 4 J (k + 1) := by
  rw [← dLam_PL_S0_eq_M4 sixjSq hR hJ st hst hM k hk, lam, Nat.add_sub_cancel]
  exact dLam_PL_le (by norm_num) hJ L k

/-- ★ the tri-mode Schur bound in terms of the matrix eigenvalue -/
theorem lam_le_eig_M4_tri (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) (hR : ∀ L, hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) (L : ℕ) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st)
    (hM : (Matrix.toEuclideanLin (M4 sixjSq J L st)).IsSymmetric) (k : ℕ) (hk : k < m)
    (hμ : Real.exp (2 * J) * kapQtri 4 J L < hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩) :
    lam 4 J (k + 1) ≤ hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ +
      (Real.exp (2 * J) * Real.sqrt (kConc 4 0 J ^ 3 * kapQtri 4 J L)) ^ 2 /
        (hM.eigenvalues finrank_euclideanSpace_fin ⟨k, hk⟩ - Real.exp (2 * J) * kapQtri 4 J L) := by
  have he := dLam_PL_S0_eq_M4 sixjSq (hR L) hJ st hst hM k hk
  rw [← he] at hμ ⊢
  rw [lam, Nat.add_sub_cancel]
  exact dLam_le_schur_tri (by norm_num) hJ (hAdmVanish_of_hRecoupling4 sixjSq hR) L k hμ

/-! ### Coordinates (N = 4) -/

theorem embS_mem_Hinv {m : ℕ} (st : Fin m → Fin 3 → ℕ) (y : EuclideanSpace ℝ (Fin m)) : embS 4 st y ∈ Hinv 4 :=
  embE_mem_Hinv (fun i => eS 4 (st i)) (eS_enum_mem st) y

theorem PL_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    PL 4 L (embS 4 st y) = embS 4 st y := by
  unfold embS
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]

theorem inner_eS_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m))
    (i : Fin m) : ⟪eS 4 (st i), embS 4 st y⟫_ℝ = y i :=
  inner_embE (orthonormal_eS_enum hst) y i

theorem norm_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    ‖embS 4 st y‖ = ‖y‖ :=
  norm_embE (orthonormal_eS_enum hst) y

theorem coordS_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    coordS 4 st (embS 4 st y) = y :=
  coord_embE (orthonormal_eS_enum hst) y

/-- ★ every x ∈ P_L H is the image of its coordinates -/
theorem embS_coordS (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {m : ℕ}
    {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 4)) (hx : x ∈ Hinv 4) (hPx : PL 4 L x = x) :
    embS 4 st (coordS 4 st x) = x :=
  embE_coord_of_exp (fun i => eS 4 (st i)) (exp_enum4 sixjSq hR hst) x hx hPx

/-- ★ an operator preserving H acts on P_L H through the matrix of its e_s-entries -/
theorem PL_op_embS (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {m : ℕ}
    {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (Op : Lp ℝ 2 (mu3 4) →L[ℝ] Lp ℝ 2 (mu3 4))
    (hOpH : ∀ y ∈ Hinv 4, Op y ∈ Hinv 4) (MOp : Matrix (Fin m) (Fin m) ℝ)
    (hent : ∀ i j, MOp i j = ⟪eS 4 (st i), Op (eS 4 (st j))⟫_ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    PL 4 L (Op (embS 4 st y)) = embS 4 st (Matrix.toEuclideanLin MOp y) :=
  PL_op_embE (fun i => eS 4 (st i)) (eS_enum_mem st) (exp_enum4 sixjSq hR hst) Op hOpH MOp hent y

theorem PL_S0_embS (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (y : EuclideanSpace ℝ (Fin m)) :
    PL 4 L (S0op 4 J (embS 4 st y)) = embS 4 st (Matrix.toEuclideanLin (M4 sixjSq J L st) y) :=
  PL_op_embS sixjSq hR hst (S0op 4 J) (fun z _ => Top_mem (by norm_num) hJ _ (PH_mem z)) _
    (M4_eq_inner sixjSq hR hJ hst) y

/-- ★ the vertically truncated replay matrix is ε_v-close to M4 as a quadratic form -/
theorem abs_quad_M4v_sub_le (sixjSq : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ) {L : ℕ} (hR : hRecoupling4 sixjSq L) {J : ℝ}
    (hJ : 0 < J) {m : ℕ} (st : Fin m → Fin 3 → ℕ) (hst : IsEnum L st) (Lv : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    |⟪Matrix.toEuclideanLin (MOp4 sixjSq J L Lv (fun a => kConc 4 a J) (fun a => kConc 4 a J) st) y, y⟫_ℝ -
      ⟪Matrix.toEuclideanLin (M4 sixjSq J L st) y, y⟫_ℝ| ≤
      kConc 4 0 J ^ 3 * (ktail 4 J Lv * (2 * Real.exp J + ktail 4 J Lv)) * ‖y‖ ^ 2 := by
  have h4 : (2 : ℕ) ≤ 4 := by norm_num
  obtain ⟨V, hV⟩ : ∃ V, V = Khalf 4 J ∘L mop (mu3 4) (vertC 4 Lv (fun a => kConc 4 a J) (fun a => kConc 4 a J)) ∘L
      Khalf 4 J := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z, z = embE (fun i => eS 4 (st i)) y := ⟨_, rfl⟩
  have hent1 : ∀ i j, MOp4 sixjSq J L Lv (fun a => kConc 4 a J) (fun a => kConc 4 a J) st i j =
      ⟪eS 4 (st i), V (eS 4 (st j))⟫_ℝ := by
    intro i j
    rw [hV]
    exact MOp4_eq_vertMat sixjSq hR hJ hst Lv _ _ i j
  rw [quad_embE (fun i => eS 4 (st i)) V _ hent1 y,
    quad_embE (fun i => eS 4 (st i)) (Top 4 J) _ (M4_eq_inner_Top sixjSq hR hJ hst) y, ← hz, ← inner_sub_right,
    ← ContinuousLinearMap.sub_apply]
  have hn : ‖z‖ = ‖y‖ := by
    rw [hz]
    exact norm_embE (orthonormal_eS_enum hst) y
  have hop : ‖V - Top 4 J‖ ≤ kConc 4 0 J ^ 3 * (ktail 4 J Lv * (2 * Real.exp J + ktail 4 J Lv)) := by
    rw [norm_sub_rev, hV]
    exact norm_Top_sub_vert_le h4 hJ Lv
  calc |⟪z, (V - Top 4 J) z⟫_ℝ| ≤ ‖z‖ * ‖(V - Top 4 J) z‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖z‖ * (‖V - Top 4 J‖ * ‖z‖) := mul_le_mul_of_nonneg_left ((V - Top 4 J).le_opNorm z) (norm_nonneg _)
    _ ≤ ‖z‖ * ((kConc 4 0 J ^ 3 * (ktail 4 J Lv * (2 * Real.exp J + ktail 4 J Lv))) * ‖z‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hop (norm_nonneg _)) (norm_nonneg _)
    _ = kConc 4 0 J ^ 3 * (ktail 4 J Lv * (2 * Real.exp J + ktail 4 J Lv)) * ‖y‖ ^ 2 := by
        rw [hn]
        ring

/-- the vec-mode weight of x = embS y in coordinates -/
theorem vecWeight_embS {L m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (J δ : ℝ)
    (y : EuclideanSpace ℝ (Fin m)) :
    ∑ s ∈ admBox L, Real.exp (2 * δ * Psi s) * kS 4 J s * ⟪eS 4 s, embS 4 st y⟫_ℝ ^ 2 =
      ∑ i, Real.exp (2 * δ * Psi (st i)) * kS 4 J (st i) * y i ^ 2 := by
  rw [sum_admBox_enum hst]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_eS_embS hst]

/-! ### The recorded statements (N = 4) -/

theorem dLam_PL_S0_eq_M4_holds : stmt_dLam_PL_S0_eq_M4 := by
  intro sixjSq L hR J hJ m st hst hM k hk
  exact dLam_PL_S0_eq_M4 sixjSq hR hJ st hst hM k hk

theorem eig_M4_le_lam_holds : stmt_eig_M4_le_lam := by
  intro sixjSq L hR J hJ m st hst hM k hk
  exact eig_M4_le_lam sixjSq hR hJ st hst hM k hk

theorem lam_le_eig_M4_tri_holds : stmt_lam_le_eig_M4_tri := by
  intro sixjSq hR J hJ L m st hst hM k hk hμ
  exact lam_le_eig_M4_tri sixjSq hR hJ L st hst hM k hk hμ

theorem norm_embS_holds : stmt_norm_embS := by
  intro L m st hst y
  exact norm_embS hst y

theorem embS_coordS_holds : stmt_embS_coordS := by
  intro sixjSq L hR m st hst x hx hPx
  exact embS_coordS sixjSq hR hst x hx hPx

theorem PL_op_embS_holds : stmt_PL_op_embS := by
  intro sixjSq L hR m st hst Op hOpH MOp hent y
  exact PL_op_embS sixjSq hR hst Op hOpH MOp hent y

theorem PL_S0_embS_holds : stmt_PL_S0_embS := by
  intro sixjSq L hR J hJ m st hst y
  exact PL_S0_embS sixjSq hR hJ hst y

theorem abs_quad_M4v_sub_le_holds : stmt_abs_quad_M4v_sub_le := by
  intro sixjSq L hR J hJ m st hst Lv y
  exact abs_quad_M4v_sub_le sixjSq hR hJ st hst Lv y

theorem vecWeight_embS_holds : stmt_vecWeight_embS := by
  intro L m st hst J δ y
  exact vecWeight_embS hst J δ y

end G2S4a
