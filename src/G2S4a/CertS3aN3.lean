/- N = 3 port of G2S4a.CertS3a generated (do not edit by hand; hand changes are listed in
   the hand-patch record) -/
/-
G2S4a.CertS3a (post-freeze; cert stage S3, part a;. The facts of core 5c's frame and gap stages at one t of the
interval, mapped onto the generic S3 (G2S4a.S3Gen): Weinstein radii R_k = (frRk_k/2^Q)/√(denlo_k/2^Q) ≤ rr_k/2^Q, the
separations sepfC ≤ |ρ_k - ρ_j| 2^Q, the gaps from gapOf, the separation from λ5 (sepOkOf with S2), and s3_coreN3: the S3 conclusion
at t given the order of the Rayleigh quotients (the final theorem derives the order from the verdict's checks).
-/
import G2S4a.S3Gen
import G2S4a.CertS2hN3
import G2NumX.CertStmtsSep

set_option autoImplicit false

noncomputable section

namespace G2S4a.Cert

open G2Kernel G2Num.PilotF5c G2Num.Cert5c G2Num.L5
open scoped InnerProductSpace

/-! ### the folds of gapOf -/

theorem foldl_min_specN3 (L : List ℕ) (k : ℕ) (f : ℕ → ℤ) : ∀ g0 : ℤ,
    L.foldl (fun g j => if (j != k) = true then min g (f j) else g) g0 ≤ g0 ∧
      ∀ j ∈ L, j ≠ k → L.foldl (fun g j => if (j != k) = true then min g (f j) else g) g0 ≤ f j := by
  induction L with
  | nil => intro g0; simp
  | cons x L ih =>
    intro g0
    rw [List.foldl_cons]
    obtain ⟨i1, i2⟩ := ih (if (x != k) = true then min g0 (f x) else g0)
    have hstep : (if (x != k) = true then min g0 (f x) else g0) ≤ g0 := by
      split_ifs
      · exact min_le_left _ _
      · exact le_rfl
    refine ⟨i1.trans hstep, fun j hj hjk => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hj
    · have h3 : (if (j != k) = true then min g0 (f j) else g0) ≤ f j := by
        rw [if_pos (by simpa using hjk)]
        exact min_le_right _ _
      exact i1.trans h3
    · exact i2 j hj hjk

theorem gap_le_sepN3 (iv : IvData) (k j : ℕ) (hj : j < 4) (hjk : j ≠ k) :
    gapOf iv k ≤ sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j := by
  unfold gapOf
  exact le_trans (min_le_left _ _)
    ((foldl_min_specN3 _ k (fun j => sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j) SI.BIG).2 j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hjk)

theorem gap_le_lam5N3 (iv : IvData) (k : ℕ) :
    gapOf iv k ≤ TM.lower (ctxOf iv) (frRho iv k) - frRk iv k - lam5Of iv := by
  unfold gapOf
  exact min_le_right _ _

/-! ### the separations -/

theorem sepf_leN3 (c : Ctx) (a b : TM) (x : ℝ) (hlo : (TM.lower c (a - b) : ℝ) ≤ x * 2 ^ Q)
    (hhi : x * 2 ^ Q ≤ (TM.upper c (a - b) : ℝ)) : (sepfC c a b : ℝ) ≤ |x| * 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have habs : |x| * 2 ^ Q = |x * 2 ^ Q| := by rw [abs_mul, abs_of_pos hQ]
  unfold sepfC
  dsimp only
  split_ifs with h
  · simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [habs]
    rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
    · have h3 : ((min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs : ℕ) : ℤ) ≤ TM.lower c (a - b) := by
        have h4 : (((TM.lower c (a - b)).natAbs : ℕ) : ℤ) = TM.lower c (a - b) := Int.natAbs_of_nonneg h1.le
        have h5 : min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs ≤ (TM.lower c (a - b)).natAbs :=
          min_le_left _ _
        omega
      have h6 : (((min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs : ℕ) : ℤ) : ℝ) ≤
          (TM.lower c (a - b) : ℝ) := by exact_mod_cast h3
      exact h6.trans (hlo.trans (le_abs_self _))
    · have h3 : ((min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs : ℕ) : ℤ) ≤ -TM.upper c (a - b) := by
        have h4 : (((TM.upper c (a - b)).natAbs : ℕ) : ℤ) = -TM.upper c (a - b) := Int.ofNat_natAbs_of_nonpos h2.le
        have h5 : min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs ≤ (TM.upper c (a - b)).natAbs :=
          min_le_right _ _
        omega
      have h6 : (((min (TM.lower c (a - b)).natAbs (TM.upper c (a - b)).natAbs : ℕ) : ℤ) : ℝ) ≤
          -(TM.upper c (a - b) : ℝ) := by exact_mod_cast h3
      exact h6.trans ((neg_le_neg hhi).trans (neg_le_abs _))
  · rw [Int.cast_zero]
    positivity

/-! ### the Weinstein radius and rrOf -/

theorem sqrtSI_lo_posN3 (a : SI) (ha : 0 < a.lo) : 0 < (SI.sqrt a).lo := by
  unfold SI.sqrt
  dsimp only
  have h2 : 0 < SQ.toNat := by
    have := SQ_pos
    omega
  have h1 : 0 < (max a.lo 0).toNat := by omega
  have h4 : 0 < isqrtN ((max a.lo 0).toNat * SQ.toNat) := by
    unfold isqrtN
    exact Nat.sqrt_pos.mpr (Nat.mul_pos h1 h2)
  exact_mod_cast h4

/-- SI.mem_div stated with the division instance (so that the kernel compares rrOf syntactically) -/
theorem mem_hdivN3 {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hs : 0 < b.lo ∨ b.hi < 0) : (a / b).Mem (x / y) :=
  SI.mem_div ha hb hs

theorem R_le_rr_genN3 (fr d : ℤ) (s : SI) (hs : s.Mem (Real.sqrt ((d : ℝ) / 2 ^ Q))) (hlo : 0 < s.lo) :
    ((fr : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) ≤ ((SI.pt fr / s).hi : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hm := mem_hdivN3 (SI.mem_pt fr) hs (Or.inl hlo)
  rw [le_div_iff₀ hQ]
  exact hm.2

/-- rrOf as a function equation: the kernel unfolds rrOf and compares the two bodies
syntactically, so it never reduces the projection `.hi` of the interval division -/
theorem rrOf_defN3 : rrOf = fun iv k => (SI.pt (frRk iv k) / sqdOf iv k).hi := rfl

theorem rrOf_eqN3 (iv : IvData) (k : ℕ) : rrOf iv k = (SI.pt (frRk iv k) / sqdOf iv k).hi :=
  congrFun (congrFun rrOf_defN3 iv) k

theorem R_le_rrN3 (iv : IvData) (k : ℕ) (hd : 0 < denloOf iv k) :
    ((frRk iv k : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) ≤ (rrOf iv k : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hd' : (0 : ℝ) ≤ (denloOf iv k : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hd.le) hQ.le
  have hs : (sqdOf iv k).Mem (Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q)) := SI.mem_sqrt (SI.mem_pt (denloOf iv k)) hd'
  have hlo : 0 < (sqdOf iv k).lo := sqrtSI_lo_posN3 (SI.pt (denloOf iv k)) (by rw [pt_loN3]; exact hd)
  rw [rrOf_eqN3]
  exact R_le_rr_genN3 (frRk iv k) (denloOf iv k) (sqdOf iv k) hs hlo

/-! ### the frame vectors -/

/-- the frame k at t as a vector of the cut-state space -/
def vEN3 (iv : IvData) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (nSt iv)) := WithLp.toLp 2 (vFr iv k t)

theorem normsq_vEN3 (iv : IvData) (k : ℕ) (t : ℝ) : ‖vEN3 iv k t‖ ^ 2 = dotR (vFr iv k t) (vFr iv k t) := by
  rw [norm_sq_eucl]
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => ?_
  show vFr iv k t i ^ 2 = vFr iv k t i * vFr iv k t i
  ring

theorem inner_vEN3 (iv : IvData) (k : ℕ) (t : ℝ) :
    ⟪vEN3 iv k t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv k t)⟫_ℝ =
      dotR (vFr iv k t) ((Xtil3 iv Kind.S t).mulVec (vFr iv k t)) := by
  rw [inner_eucl]
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord]
  rfl

theorem rho_vEN3 (iv : IvData) (k : ℕ) (t : ℝ) :
    ⟪vEN3 iv k t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv k t)⟫_ℝ / ‖vEN3 iv k t‖ ^ 2 = rhoR3 iv k t := by
  rw [inner_vEN3, normsq_vEN3]
  rfl

theorem res_vEN3 (iv : IvData) (k : ℕ) (t σ : ℝ) :
    ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv k t) - σ • vEN3 iv k t‖ =
      normR (fun i => (Xtil3 iv Kind.S t).mulVec (vFr iv k t) i - σ * vFr iv k t i) := by
  rw [EuclideanSpace.norm_eq]
  unfold normR dotR
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  show ((Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv k t)) i - σ * vEN3 iv k t i) ^ 2 = _
  rw [toEuclideanLin_apply_coord]
  show (∑ j, Xtil3 iv Kind.S t i j * vFr iv k t j - σ * vFr iv k t i) ^ 2 = _
  rw [sq]
  rfl

/-! ### S3 at one t, given the order of the Rayleigh quotients -/

theorem s3_coreN3 (h1 : stmt_S1_frame2_3) (h2 : stmt_S2_lam5_2_3) {iv : IvData} (hC2 : HypC2_3 iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (hsep : sepOkOf iv = true) {t : ℝ} (ht : InI iv t)
    (hρ : ∀ a b : ℕ, a < b → b < 4 → rhoR3 iv b t < rhoR3 iv a t) (k : ℕ) (hk : k < 4) :
    |eigR (Xtil3 iv .S t) k - rhoR3 iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil3 iv .S t) j - rhoR3 iv k t| := by
  have hC := hC2.1
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hposJ := pos_of_InIN3 hC ht
  have hH : (Xtil3 iv Kind.S t).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact Xs_symmN3 hC t hposJ j i
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have heig : ∀ j (hj : j < nSt iv), eigR (Xtil3 iv .S t) j = hT.eigenvalues hn ⟨j, hj⟩ := fun j hj => by
    unfold eigR
    rw [dif_pos ⟨hT, hj⟩]
  -- the checks
  simp only [gapsOk, disjointOf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hgp
  obtain ⟨⟨hden, hgap⟩, hdisj⟩ := hgp
  simp only [sepOkOf, List.all_eq_true, decide_eq_true_eq] at hsep
  have hmem : ∀ a : Fin 4, (a : ℕ) ∈ List.range' 0 4 := fun a => List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  -- S1 at the four frames
  have hS1 : ∀ a : Fin 4, TM.Encl (G2Num.L5.hQ iv) (frDen iv a) (fun t => dotR (vFr iv a t) (vFr iv a t)) ∧
      TM.Encl (G2Num.L5.hQ iv) (frRho iv a) (rhoR3 iv a) ∧ ∀ t, InI iv t →
        normR (fun i => (Xtil3 iv .S t).mulVec (vFr iv a t) i - midPoly (TM.midTM (frRho iv a)) t * vFr iv a t i) ≤
          (frRk iv a : ℝ) / 2 ^ Q := fun a => h1 iv hC2 hfr a a.isLt
  -- the norms
  have hnorm : ∀ a : Fin 4, (denloOf iv a : ℝ) / 2 ^ Q ≤ ‖vEN3 iv a t‖ ^ 2 := fun a => by
    rw [normsq_vEN3, div_le_iff₀ hQ]
    exact TM.lower_le (hS1 a).1 ht
  have hdpos : ∀ a : Fin 4, 0 < denloOf iv a := fun a => hden a (hmem a)
  have hdposR : ∀ a : Fin 4, (0 : ℝ) < (denloOf iv a : ℝ) / 2 ^ Q := fun a =>
    div_pos (by exact_mod_cast hdpos a) hQ
  have hvpos : ∀ a : Fin 4, 0 < ‖vEN3 iv a t‖ := fun a => by
    have h0 := (hdposR a).trans_le (hnorm a)
    refine lt_of_le_of_ne (norm_nonneg _) (fun h => ?_)
    rw [← h] at h0
    norm_num at h0
  have hsq : ∀ a : Fin 4, Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) ≤ ‖vEN3 iv a t‖ := fun a => by
    rw [← Real.sqrt_sq (norm_nonneg (vEN3 iv a t))]
    exact Real.sqrt_le_sqrt (hnorm a)
  -- frRk ≥ 0
  have hrk0 : ∀ a : Fin 4, (0 : ℝ) ≤ (frRk iv a : ℝ) / 2 ^ Q := fun a =>
    le_trans (Real.sqrt_nonneg _) ((hS1 a).2.2 t ht)
  -- the inputs of s3_gen
  have hρE : ∀ a : Fin 4, ⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2 =
      rhoR3 iv a t := fun a => rho_vEN3 iv a t
  have hR : ∀ a : Fin 4,
      ‖Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t) -
          (⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2) • vEN3 iv a t‖ /
        ‖vEN3 iv a t‖ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a => by
    have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil3 iv Kind.S t)) (vEN3 iv a t)
      (midPoly (TM.midTM (frRho iv a)) t)
    rw [res_vEN3 iv a t (midPoly (TM.midTM (frRho iv a)) t)] at hmin
    have hres := (hmin.trans ((hS1 a).2.2 t ht))
    calc _ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / ‖vEN3 iv a t‖ := div_le_div_of_nonneg_right hres (norm_nonneg _)
      _ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left (hrk0 a) (Real.sqrt_pos.mpr (hdposR a)) (hsq a)
  have hRrr : ∀ a : Fin 4, ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) ≤
      (rrOf iv a : ℝ) / 2 ^ Q := fun a => R_le_rrN3 iv a (hdpos a)
  have hR0 : ∀ a : Fin 4, 0 ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a =>
    div_nonneg (hrk0 a) (Real.sqrt_nonneg _)
  -- the separations at t
  have hsepf : ∀ a b : Fin 4, (sepfC (ctxOf iv) (frRho iv a) (frRho iv b) : ℝ) ≤ |rhoR3 iv a t - rhoR3 iv b t| * 2 ^ Q :=
    fun a b => sepf_leN3 _ _ _ _ (TM.lower_le (TM.encl_sub (hS1 a).2.1 (hS1 b).2.1) ht)
      (TM.le_upper (TM.encl_sub (hS1 a).2.1 (hS1 b).2.1) ht)
  have hord : ∀ a b : Fin 4, a < b →
      ⟪vEN3 iv b t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv b t)⟫_ℝ / ‖vEN3 iv b t‖ ^ 2 +
          ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) <
        ⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2 -
          ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a b hab => by
    rw [hρE a, hρE b]
    have hab' : (a : ℕ) < b := hab
    have hd := hdisj a (hmem a) b (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    have hd' : ((rrOf iv a + rrOf iv b : ℤ) : ℝ) < (sepfC (ctxOf iv) (frRho iv a) (frRho iv b) : ℝ) := by
      exact_mod_cast hd
    push_cast at hd'
    have h3 := (hd'.trans_le (hsepf a b))
    have h4 := hρ a b hab' b.isLt
    rw [abs_of_pos (by linarith)] at h3
    have h5 := hRrr a
    have h6 := hRrr b
    have h7 : ((rrOf iv a : ℝ) + (rrOf iv b : ℝ)) / 2 ^ Q < rhoR3 iv a t - rhoR3 iv b t := by
      rw [div_lt_iff₀ hQ]; linarith
    rw [add_div] at h7
    linarith
  have hbelow : ∀ i : Fin (nSt iv), 4 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ (lam5Of iv : ℝ) / 2 ^ Q := fun i hi => by
    have h4lt : 4 < nSt iv := lt_of_lt_of_le (by omega) (Nat.succ_le_of_lt i.isLt)
    have hl := h2 iv hC2 hfr t ht
    rw [heig 4 h4lt] at hl
    exact le_trans ((hT.eigenvalues_antitone hn) (show (⟨4, h4lt⟩ : Fin (nSt iv)) ≤ i from hi)) hl
  have hB : ∀ a : Fin 4, (lam5Of iv : ℝ) / 2 ^ Q <
      ⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2 -
        ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a => by
    rw [hρE a]
    have hs := hsep a (hmem a)
    have hs' : ((rrOf iv a + lam5Of iv : ℤ) : ℝ) < (TM.lower (ctxOf iv) (frRho iv a) : ℝ) := by exact_mod_cast hs
    push_cast at hs'
    have hl : (TM.lower (ctxOf iv) (frRho iv a) : ℝ) ≤ rhoR3 iv a t * 2 ^ Q := TM.lower_le (hS1 a).2.1 ht
    have h5 := hRrr a
    have h6 : ((rrOf iv a : ℝ) + (lam5Of iv : ℝ)) / 2 ^ Q < rhoR3 iv a t := by
      rw [div_lt_iff₀ hQ]; linarith
    rw [add_div] at h6
    linarith
  have hδ : ∀ a : Fin 4, 0 < (gapOf iv a : ℝ) / 2 ^ Q := fun a => div_pos (by exact_mod_cast hgap a (hmem a)) hQ
  have hδ1 : ∀ a b : Fin 4, a ≠ b → (gapOf iv a : ℝ) / 2 ^ Q ≤
      |⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2 -
        ⟪vEN3 iv b t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv b t)⟫_ℝ / ‖vEN3 iv b t‖ ^ 2| -
        ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) := fun a b hab => by
    rw [hρE a, hρE b]
    have hab' : (b : ℕ) ≠ a := fun h => hab (Fin.ext h.symm)
    have hg := gap_le_sepN3 iv a b b.isLt hab'
    have hg' : (gapOf iv a : ℝ) ≤ (sepfC (ctxOf iv) (frRho iv a) (frRho iv b) : ℝ) - (rrOf iv b : ℝ) := by
      exact_mod_cast hg
    have h3 := hsepf a b
    have h5 := hRrr b
    rw [div_le_iff₀ hQ]
    have h6 : ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (rrOf iv b : ℝ) := by
      rwa [le_div_iff₀ hQ] at h5
    nlinarith
  have hδ2 : ∀ a : Fin 4, (gapOf iv a : ℝ) / 2 ^ Q ≤
      ⟪vEN3 iv a t, Matrix.toEuclideanLin (Xtil3 iv Kind.S t) (vEN3 iv a t)⟫_ℝ / ‖vEN3 iv a t‖ ^ 2 - (lam5Of iv : ℝ) / 2 ^ Q :=
    fun a => by
    rw [hρE a]
    have hg := gap_le_lam5N3 iv a
    have hg' : (gapOf iv a : ℝ) ≤ (TM.lower (ctxOf iv) (frRho iv a) : ℝ) - (frRk iv a : ℝ) - (lam5Of iv : ℝ) := by
      exact_mod_cast hg
    have hl : (TM.lower (ctxOf iv) (frRho iv a) : ℝ) ≤ rhoR3 iv a t * 2 ^ Q := TM.lower_le (hS1 a).2.1 ht
    have hr := hrk0 a
    have hr' : (0 : ℝ) ≤ (frRk iv a : ℝ) := by
      have := mul_nonneg hr hQ.le
      rwa [div_mul_cancel₀ _ hQ.ne'] at this
    calc (gapOf iv a : ℝ) / 2 ^ Q ≤ (rhoR3 iv a t * 2 ^ Q - (lam5Of iv : ℝ)) / 2 ^ Q :=
          div_le_div_of_nonneg_right (by linarith) hQ.le
      _ = rhoR3 iv a t - (lam5Of iv : ℝ) / 2 ^ Q := by field_simp
  obtain ⟨h4, hmain⟩ := s3_gen hn hT (fun a => vEN3 iv a t) (fun a => (norm_pos_iff.mp (hvpos a)))
    (fun a => ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q))
    (fun a => (gapOf iv a : ℝ) / 2 ^ Q) ((lam5Of iv : ℝ) / 2 ^ Q) hR hord hbelow hB hδ hδ1 hδ2
  obtain ⟨hA, hG⟩ := hmain ⟨k, hk⟩
  have hkm : k < nSt iv := lt_of_lt_of_le hk h4
  refine ⟨?_, fun j hj hjk => ?_⟩
  · rw [heig k hkm]
    have e := hA
    rw [rho_vEN3] at e
    have hdk : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := hdposR ⟨k, hk⟩
    refine le_trans e (le_of_eq ?_)
    rw [div_pow ((frRk iv k : ℝ) / 2 ^ Q), Real.sq_sqrt hdk.le, div_div, mul_comm ((denloOf iv k : ℝ) / 2 ^ Q)]
  · rw [heig j hj]
    have e := hG ⟨j, hj⟩ hjk
    rw [rho_vEN3] at e
    exact e

end G2S4a.Cert
