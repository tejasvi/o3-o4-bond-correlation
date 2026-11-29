/- patched from CertS3aH.lean 367116b3 with (0 replacements) -/
/- generated from G2Num.SJ4.CertS3aH 7930092a (N = 4 -> N = 3 renames in code; comments are the N = 4 text; tier T1) -/
/- generated (mode x2h) from CertS3a.lean fc083e81 -/
/- patched from CertS3a.lean 310089ce with (17 replacements) -/
/- generated (mode s4a2sj4) from CertS3a.lean 833a3f25 -/
/-
G2S4a.CertS3a (post-freeze; cert stage S3, part a;. The facts of core 5c's frame and gap stages at one t of the
interval, mapped onto the generic S3 (G2S4a.S3Gen): Weinstein radii R_k = (frRk_k/2^Q)/√(denlo_k/2^Q) ≤ rr_k/2^Q, the
separations sepfC ≤ |ρ_k - ρ_j| 2^Q, the gaps from gapOf, the separation from λ5 (sepOkOf with S2), and s3_core: the S3 conclusion
at t given the order of the Rayleigh quotients (the final theorem derives the order from the verdict's checks).
Port to the small-J staged world (: mode s4a2sj4, then):
gapOf, rrOf and sqdOf read the stage-3 record gapsS (record-level equations with symbolic arguments); the symmetry of X~
comes from S0b (stmt_S0_applyK), the checks of gapsOk from IR.s3_gaps and the stage-3 disjointness field, sepOkOf is
extraOkOf_SJ's sepOkR (G2SJ.MirW5); S1 has five conjuncts and S2 reads pointOk. The final theorem S3_holds replaces
CertS3b: the frame order comes from orderOkOf with the op-mode lamT radii ≥ 0 (epsVs ≥ 0 by the S4 rows, c > 0 by
IR.s3_cR_pos), and c₊ > 0 is the first conjunct of stmt_S3_gaps.
-/
import G2S4a.S3Gen
import G2SJ.MirW5H3Y
import G2Num.SJ3Y.S3S10SignH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.P3

open G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 MeasureTheory
open scoped InnerProductSpace

/-! ### the folds of gapOf -/

theorem foldl_min_spec (L : List ℕ) (k : ℕ) (f : ℕ → ℤ) : ∀ g0 : ℤ,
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

/-- gaps_k of stage 3 (record level, symbolic arguments) -/
theorem gaps_get (r : R0) (f : R1) (lam5 : Int) {k : ℕ} (hk : k < 4) :
    (gapsS r f lam5).gaps[k]! = min ((List.range' 0 4).foldl (fun g j => if (j != k) = true then
        min g (sepfC r.c f.rhos[k]! f.rhos[j]! - (gapsS r f lam5).rr[j]!) else g) SI.BIG)
      (TM.lower r.c f.rhos[k]! - f.rkh[k]! - lam5) := by
  unfold gapsS
  dsimp only
  rw [M.get_range_map _ hk]

theorem gap_le_sep (iv : IvData) (k j : ℕ) (hk : k < 4) (hj : j < 4) (hjk : j ≠ k) :
    gapOf iv k ≤ sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j := by
  have e : gapOf iv k = (s3Of iv).gaps[k]! := rfl
  rw [e]
  unfold s3Of
  rw [gaps_get _ _ _ hk]
  exact le_trans (min_le_left _ _)
    ((foldl_min_spec _ k (fun j => sepfC (ctxOf iv) (frRho iv k) (frRho iv j) - rrOf iv j) SI.BIG).2 j
      (List.mem_range'_1.mpr ⟨by omega, by omega⟩) hjk)

theorem gap_le_lam5 (iv : IvData) (k : ℕ) (hk : k < 4) :
    gapOf iv k ≤ TM.lower (ctxOf iv) (frRho iv k) - frRk iv k - lam5Of iv := by
  have e : gapOf iv k = (s3Of iv).gaps[k]! := rfl
  rw [e]
  unfold s3Of
  rw [gaps_get _ _ _ hk]
  exact min_le_right _ _

/-- the disjointness field of stage 3 (record level) -/
theorem disjoint_rec (r : R0) (f : R1) (lam5 : Int) :
    (gapsS r f lam5).disjoint = (List.range' 0 4).all (fun k => (List.range' (k + 1) (3 - k)).all (fun j =>
      decide (sepfC r.c f.rhos[k]! f.rhos[j]! > (gapsS r f lam5).rr[k]! + (gapsS r f lam5).rr[j]!))) := by
  unfold gapsS
  rfl

theorem disj_of {iv : IvData} (hgp : gapsOk iv = true) :
    ∀ k ∈ List.range' 0 4, ∀ j ∈ List.range' (k + 1) (3 - k),
      rrOf iv k + rrOf iv j < sepfC (ctxOf iv) (frRho iv k) (frRho iv j) := by
  unfold gapsOk gapsOkR at hgp
  simp only [Bool.and_eq_true] at hgp
  have h := hgp.2
  unfold s3Of at h
  rw [disjoint_rec] at h
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h

/-! ### the separations -/

theorem sepf_le (c : Ctx) (a b : TM) (x : ℝ) (hlo : (TM.lower c (a - b) : ℝ) ≤ x * 2 ^ Q)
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

theorem sqrtSI_lo_pos (a : SI) (ha : 0 < a.lo) : 0 < (SI.sqrt a).lo := by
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
theorem mem_hdiv {a b : SI} {x y : ℝ} (ha : a.Mem x) (hb : b.Mem y) (hs : 0 < b.lo ∨ b.hi < 0) : (a / b).Mem (x / y) :=
  SI.mem_div ha hb hs

theorem R_le_rr_gen (fr d : ℤ) (s : SI) (hs : s.Mem (Real.sqrt ((d : ℝ) / 2 ^ Q))) (hlo : 0 < s.lo) :
    ((fr : ℝ) / 2 ^ Q) / Real.sqrt ((d : ℝ) / 2 ^ Q) ≤ ((SI.pt fr / s).hi : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hm := mem_hdiv (SI.mem_pt fr) hs (Or.inl hlo)
  rw [le_div_iff₀ hQ]
  exact hm.2

/-- sqd_k is the interval square root of denlo_k (k < 4) -/
theorem sqd_eq (iv : IvData) {k : ℕ} (hk : k < 4) : sqdOf iv k = SI.sqrt (SI.pt (denloOf iv k)) := by
  have e1 : sqdOf iv k = (s3Of iv).sqd[k]! := rfl
  have e2 : denloOf iv k = (s3Of iv).denlo[k]! := rfl
  rw [e1, e2]
  unfold s3Of gapsS
  dsimp only
  exact getElem!_amap _ _ (by simp only [Array.size_map]; rw [P14.dens_size]; exact hk)

/-- denlo_k is the lower end of the norm of frame k (k < 4) -/
theorem denlo_eq (iv : IvData) {k : ℕ} (hk : k < 4) : denloOf iv k = TM.lower (ctxOf iv) (frDen iv k) := by
  have e : denloOf iv k = (s3Of iv).denlo[k]! := rfl
  rw [e]
  unfold s3Of gapsS
  dsimp only
  exact getElem!_amap _ _ (by rw [P14.dens_size]; exact hk)

theorem rrOf_eq (iv : IvData) {k : ℕ} (hk : k < 4) : rrOf iv k = (SI.pt (frRk iv k) / sqdOf iv k).hi := by
  have e1 : rrOf iv k = (s3Of iv).rr[k]! := rfl
  have e2 : sqdOf iv k = (s3Of iv).sqd[k]! := rfl
  have e3 : frRk iv k = (s1Of iv).rkh[k]! := rfl
  rw [e1, e2, e3]
  unfold s3Of gapsS
  dsimp only
  rw [M.get_range_map _ hk]

theorem R_le_rr (iv : IvData) (k : ℕ) (hk : k < 4) (hd : 0 < denloOf iv k) :
    ((frRk iv k : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q) ≤ (rrOf iv k : ℝ) / 2 ^ Q := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hd' : (0 : ℝ) ≤ (denloOf iv k : ℝ) / 2 ^ Q := div_nonneg (by exact_mod_cast hd.le) hQ.le
  have hsq := sqd_eq iv hk
  have hs : (sqdOf iv k).Mem (Real.sqrt ((denloOf iv k : ℝ) / 2 ^ Q)) := by
    rw [hsq]
    exact SI.mem_sqrt (SI.mem_pt (denloOf iv k)) hd'
  have hlo : 0 < (sqdOf iv k).lo := by
    rw [hsq]
    exact sqrtSI_lo_pos (SI.pt (denloOf iv k)) hd
  rw [rrOf_eq iv hk]
  exact R_le_rr_gen (frRk iv k) (denloOf iv k) (sqdOf iv k) hs hlo

/-! ### the frame vectors -/

/-- the frame k at t as a vector of the cut-state space -/
def vE (iv : IvData) (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin (nSt iv)) := WithLp.toLp 2 (vFr iv k t)

theorem normsq_vE (iv : IvData) (k : ℕ) (t : ℝ) : ‖vE iv k t‖ ^ 2 = dotR (vFr iv k t) (vFr iv k t) := by
  rw [norm_sq_eucl]
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => ?_
  show vFr iv k t i ^ 2 = vFr iv k t i * vFr iv k t i
  ring

theorem inner_vE (iv : IvData) (k : ℕ) (t : ℝ) :
    ⟪vE iv k t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv k t)⟫_ℝ =
      dotR (vFr iv k t) ((Xtil iv Kind.S t).mulVec (vFr iv k t)) := by
  rw [inner_eucl]
  unfold dotR
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toEuclideanLin_apply_coord]
  rfl

theorem rho_vE (iv : IvData) (k : ℕ) (t : ℝ) :
    ⟪vE iv k t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv k t)⟫_ℝ / ‖vE iv k t‖ ^ 2 = rhoR iv k t := by
  rw [inner_vE, normsq_vE]
  rfl

theorem res_vE (iv : IvData) (k : ℕ) (t σ : ℝ) :
    ‖Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv k t) - σ • vE iv k t‖ =
      normR (fun i => (Xtil iv Kind.S t).mulVec (vFr iv k t) i - σ * vFr iv k t i) := by
  rw [EuclideanSpace.norm_eq]
  unfold normR dotR
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs]
  show ((Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv k t)) i - σ * vE iv k t i) ^ 2 = _
  rw [toEuclideanLin_apply_coord]
  show (∑ j, Xtil iv Kind.S t i j * vFr iv k t j - σ * vFr iv k t i) ^ 2 = _
  rw [sq]
  rfl

/-! ### S3 at one t, given the order of the Rayleigh quotients -/

theorem s3_core (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) {iv : IvData} (hC2 : HypSJ iv)
    (hfr : frameOk iv = true) (hpt : pointOk iv = true) (hgp : gapsOk iv = true) (hsep : sepOkOf iv = true) {t : ℝ}
    (ht : InI iv t)
    (hρ : ∀ a b : ℕ, a < b → b < 4 → rhoR iv b t < rhoR iv a t) (k : ℕ) (hk : k < 4) :
    |eigR (Xtil iv .S t) k - rhoR iv k t| ≤
        ((frRk iv k : ℝ) / 2 ^ Q) ^ 2 / (((gapOf iv k : ℝ) / 2 ^ Q) * ((denloOf iv k : ℝ) / 2 ^ Q)) ∧
      ∀ j < nSt iv, j ≠ k → (gapOf iv k : ℝ) / 2 ^ Q ≤ |eigR (Xtil iv .S t) j - rhoR iv k t| := by
  have hQ : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have hH : (Xtil iv Kind.S t).IsHermitian := Matrix.IsHermitian.ext fun i j => by
    rw [star_trivial]
    exact (h0b iv hC2).1 t j i
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin (nSt iv))) = nSt iv := finrank_euclideanSpace_fin
  have heig : ∀ j (hj : j < nSt iv), eigR (Xtil iv .S t) j = hT.eigenvalues hn ⟨j, hj⟩ := fun j hj => by
    unfold eigR
    rw [dif_pos ⟨hT, hj⟩]
  -- the checks
  obtain ⟨hden', hgap'⟩ := IR.s3_gaps hgp
  have hden : ∀ k ∈ List.range' 0 4, 0 < denloOf iv k := fun k hk =>
    hden' k (by have := List.mem_range'_1.mp hk; omega)
  have hgap : ∀ k ∈ List.range' 0 4, 0 < gapOf iv k := fun k hk =>
    hgap' k (by have := List.mem_range'_1.mp hk; omega)
  have hdisj := disj_of hgp
  simp only [sepOkOf, sepOkR, List.all_eq_true, decide_eq_true_eq] at hsep
  have hmem : ∀ a : Fin 4, (a : ℕ) ∈ List.range' 0 4 := fun a => List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩
  -- S1 at the four frames
  have hS1 : ∀ a : Fin 4, TM.Encl ((s0Of iv).hq) (frDen iv a) (fun t => dotR (vFr iv a t) (vFr iv a t)) ∧
      TM.Encl ((s0Of iv).hq) (frRho iv a) (rhoR iv a) ∧ ∀ t, InI iv t →
        normR (fun i => (Xtil iv .S t).mulVec (vFr iv a t) i - midPoly (TM.midTM (frRho iv a)) t * vFr iv a t i) ≤
          (frRk iv a : ℝ) / 2 ^ Q := fun a =>
    ⟨(h1 iv hC2 hfr a a.isLt).1, (h1 iv hC2 hfr a a.isLt).2.1, (h1 iv hC2 hfr a a.isLt).2.2.1⟩
  -- the norms
  have hnorm : ∀ a : Fin 4, (denloOf iv a : ℝ) / 2 ^ Q ≤ ‖vE iv a t‖ ^ 2 := fun a => by
    rw [normsq_vE, div_le_iff₀ hQ, denlo_eq iv a.isLt]
    exact TM.lower_le (hS1 a).1 ht
  have hdpos : ∀ a : Fin 4, 0 < denloOf iv a := fun a => hden a (hmem a)
  have hdposR : ∀ a : Fin 4, (0 : ℝ) < (denloOf iv a : ℝ) / 2 ^ Q := fun a =>
    div_pos (by exact_mod_cast hdpos a) hQ
  have hvpos : ∀ a : Fin 4, 0 < ‖vE iv a t‖ := fun a => by
    have h0 := (hdposR a).trans_le (hnorm a)
    refine lt_of_le_of_ne (norm_nonneg _) (fun h => ?_)
    rw [← h] at h0
    norm_num at h0
  have hsq : ∀ a : Fin 4, Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) ≤ ‖vE iv a t‖ := fun a => by
    rw [← Real.sqrt_sq (norm_nonneg (vE iv a t))]
    exact Real.sqrt_le_sqrt (hnorm a)
  -- frRk ≥ 0
  have hrk0 : ∀ a : Fin 4, (0 : ℝ) ≤ (frRk iv a : ℝ) / 2 ^ Q := fun a =>
    le_trans (Real.sqrt_nonneg _) ((hS1 a).2.2 t ht)
  -- the inputs of s3_gen
  have hρE : ∀ a : Fin 4, ⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2 =
      rhoR iv a t := fun a => rho_vE iv a t
  have hR : ∀ a : Fin 4,
      ‖Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t) -
          (⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2) • vE iv a t‖ /
        ‖vE iv a t‖ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a => by
    have hmin := norm_sub_rayleigh_le (Matrix.toEuclideanLin (Xtil iv Kind.S t)) (vE iv a t)
      (midPoly (TM.midTM (frRho iv a)) t)
    rw [res_vE iv a t (midPoly (TM.midTM (frRho iv a)) t)] at hmin
    have hres := (hmin.trans ((hS1 a).2.2 t ht))
    calc _ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / ‖vE iv a t‖ := div_le_div_of_nonneg_right hres (norm_nonneg _)
      _ ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) :=
        div_le_div_of_nonneg_left (hrk0 a) (Real.sqrt_pos.mpr (hdposR a)) (hsq a)
  have hRrr : ∀ a : Fin 4, ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) ≤
      (rrOf iv a : ℝ) / 2 ^ Q := fun a => R_le_rr iv a a.isLt (hdpos a)
  have hR0 : ∀ a : Fin 4, 0 ≤ ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a =>
    div_nonneg (hrk0 a) (Real.sqrt_nonneg _)
  -- the separations at t
  have hsepf : ∀ a b : Fin 4, (sepfC (ctxOf iv) (frRho iv a) (frRho iv b) : ℝ) ≤ |rhoR iv a t - rhoR iv b t| * 2 ^ Q :=
    fun a b => sepf_le _ _ _ _ (TM.lower_le (TM.encl_sub (hS1 a).2.1 (hS1 b).2.1) ht)
      (TM.le_upper (TM.encl_sub (hS1 a).2.1 (hS1 b).2.1) ht)
  have hord : ∀ a b : Fin 4, a < b →
      ⟪vE iv b t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv b t)⟫_ℝ / ‖vE iv b t‖ ^ 2 +
          ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) <
        ⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2 -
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
    have h7 : ((rrOf iv a : ℝ) + (rrOf iv b : ℝ)) / 2 ^ Q < rhoR iv a t - rhoR iv b t := by
      rw [div_lt_iff₀ hQ]; linarith
    rw [add_div] at h7
    linarith
  have hbelow : ∀ i : Fin (nSt iv), 4 ≤ (i : ℕ) → hT.eigenvalues hn i ≤ (lam5Of iv : ℝ) / 2 ^ Q := fun i hi => by
    have h4lt : 4 < nSt iv := lt_of_lt_of_le (by omega) (Nat.succ_le_of_lt i.isLt)
    have hl := h2 iv hC2 hfr hpt t ht
    rw [heig 4 h4lt] at hl
    exact le_trans ((hT.eigenvalues_antitone hn) (show (⟨4, h4lt⟩ : Fin (nSt iv)) ≤ i from hi)) hl
  have hB : ∀ a : Fin 4, (lam5Of iv : ℝ) / 2 ^ Q <
      ⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2 -
        ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q) := fun a => by
    rw [hρE a]
    have hs := hsep a (hmem a)
    have hs' : ((rrOf iv a + lam5Of iv : ℤ) : ℝ) < (TM.lower (ctxOf iv) (frRho iv a) : ℝ) := by exact_mod_cast hs
    push_cast at hs'
    have hl : (TM.lower (ctxOf iv) (frRho iv a) : ℝ) ≤ rhoR iv a t * 2 ^ Q := TM.lower_le (hS1 a).2.1 ht
    have h5 := hRrr a
    have h6 : ((rrOf iv a : ℝ) + (lam5Of iv : ℝ)) / 2 ^ Q < rhoR iv a t := by
      rw [div_lt_iff₀ hQ]; linarith
    rw [add_div] at h6
    linarith
  have hδ : ∀ a : Fin 4, 0 < (gapOf iv a : ℝ) / 2 ^ Q := fun a => div_pos (by exact_mod_cast hgap a (hmem a)) hQ
  have hδ1 : ∀ a b : Fin 4, a ≠ b → (gapOf iv a : ℝ) / 2 ^ Q ≤
      |⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2 -
        ⟪vE iv b t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv b t)⟫_ℝ / ‖vE iv b t‖ ^ 2| -
        ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) := fun a b hab => by
    rw [hρE a, hρE b]
    have hab' : (b : ℕ) ≠ a := fun h => hab (Fin.ext h.symm)
    have hg := gap_le_sep iv a b a.isLt b.isLt hab'
    have hg' : (gapOf iv a : ℝ) ≤ (sepfC (ctxOf iv) (frRho iv a) (frRho iv b) : ℝ) - (rrOf iv b : ℝ) := by
      exact_mod_cast hg
    have h3 := hsepf a b
    have h5 := hRrr b
    rw [div_le_iff₀ hQ]
    have h6 : ((frRk iv b : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv b : ℝ) / 2 ^ Q) * 2 ^ Q ≤ (rrOf iv b : ℝ) := by
      rwa [le_div_iff₀ hQ] at h5
    nlinarith
  have hδ2 : ∀ a : Fin 4, (gapOf iv a : ℝ) / 2 ^ Q ≤
      ⟪vE iv a t, Matrix.toEuclideanLin (Xtil iv Kind.S t) (vE iv a t)⟫_ℝ / ‖vE iv a t‖ ^ 2 - (lam5Of iv : ℝ) / 2 ^ Q :=
    fun a => by
    rw [hρE a]
    have hg := gap_le_lam5 iv a a.isLt
    have hg' : (gapOf iv a : ℝ) ≤ (TM.lower (ctxOf iv) (frRho iv a) : ℝ) - (frRk iv a : ℝ) - (lam5Of iv : ℝ) := by
      exact_mod_cast hg
    have hl : (TM.lower (ctxOf iv) (frRho iv a) : ℝ) ≤ rhoR iv a t * 2 ^ Q := TM.lower_le (hS1 a).2.1 ht
    have hr := hrk0 a
    have hr' : (0 : ℝ) ≤ (frRk iv a : ℝ) := by
      have := mul_nonneg hr hQ.le
      rwa [div_mul_cancel₀ _ hQ.ne'] at this
    calc (gapOf iv a : ℝ) / 2 ^ Q ≤ (rhoR iv a t * 2 ^ Q - (lam5Of iv : ℝ)) / 2 ^ Q :=
          div_le_div_of_nonneg_right (by linarith) hQ.le
      _ = rhoR iv a t - (lam5Of iv : ℝ) / 2 ^ Q := by field_simp
  obtain ⟨h4, hmain⟩ := s3_gen hn hT (fun a => vE iv a t) (fun a => (norm_pos_iff.mp (hvpos a)))
    (fun a => ((frRk iv a : ℝ) / 2 ^ Q) / Real.sqrt ((denloOf iv a : ℝ) / 2 ^ Q))
    (fun a => (gapOf iv a : ℝ) / 2 ^ Q) ((lam5Of iv : ℝ) / 2 ^ Q) hR hord hbelow hB hδ hδ1 hδ2
  obtain ⟨hA, hG⟩ := hmain ⟨k, hk⟩
  have hkm : k < nSt iv := lt_of_lt_of_le hk h4
  refine ⟨?_, fun j hj hjk => ?_⟩
  · rw [heig k hkm]
    have e := hA
    rw [rho_vE] at e
    have hdk : (0 : ℝ) < (denloOf iv k : ℝ) / 2 ^ Q := hdposR ⟨k, hk⟩
    refine le_trans e (le_of_eq ?_)
    rw [div_pow ((frRk iv k : ℝ) / 2 ^ Q), Real.sq_sqrt hdk.le, div_div, mul_comm ((denloOf iv k : ℝ) / 2 ^ Q)]
  · rw [heig j hj]
    have e := hG ⟨j, hj⟩ hjk
    rw [rho_vE] at e
    exact e

/-! ### S3 for the small-J core c (op mode): the frame order and the theorem -/

/-- orderOk of stage 5 (record level, symbolic arguments) -/
theorem orderOk_rec (r : R0) (f : R1) (lam5 : Int) (g : R3) (tc : TC) :
    (schurS r f lam5 g tc).orderOk =
      (decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[0]! - (schurS r f lam5 g tc).lamT[1]!) > 0) &&
        decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[1]! - (schurS r f lam5 g tc).lamT[2]!) > 0) &&
        decide (TM.lower r.c ((schurS r f lam5 g tc).lamT[2]! - (schurS r f lam5 g tc).lamT[3]!) > 0) &&
        decide ((schurS r f lam5 g tc).llo[3]! > (schurS r f lam5 g tc).lam5full)) := by
  unfold schurS
  rfl

/-- lamT_k encloses the Rayleigh quotient of frame k: its radius is ≥ 0 (op mode: epsVs ≥ 0 by the S4 rows, c > 0) -/
theorem lamT_encl_sj (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) {k : ℕ} (hk : k < 4) :
    TM.Encl (s0Of iv).hq (s5Of iv).lamT[k]! (rhoR iv k) := by
  have he := IR.s3_epsVs_nonneg h4 hH htr (IR.s3_cR_pos h1 hH hfr hs1)
  rw [IR.s3_lamT_get iv hk]
  exact TM.encl_addball (IR.s3_lamT_r_nonneg hgp hs1 he hk) (h1 iv hH hfr k hk).2.1

/-- ★ the frame order from orderOkOf (the op-mode lamT radii are ≥ 0) -/
theorem rho_order_sj (h1 : stmt_S1_frame) (h4 : stmt_S4_L5) {iv : IvData} (hH : HypSJ iv) (hfr : frameOk iv = true)
    (hgp : gapsOk iv = true) (htr : truncOk iv = true) (hs1 : schurOk1 iv = true) (hord : orderOkOf iv = true)
    {t : ℝ} (ht : InI iv t) : ∀ a b : ℕ, a < b → b < 4 → rhoR iv b t < rhoR iv a t := by
  have hQp : (0 : ℝ) < 2 ^ Q := pow_pos (by norm_num) Q
  have ho : (s5Of iv).orderOk = true := hord
  unfold s5Of at ho
  rw [orderOk_rec] at ho
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
  obtain ⟨⟨⟨o1, o2⟩, o3⟩, _⟩ := ho
  have step : ∀ k j : ℕ, k < 4 → j < 4 →
      (0 : ℤ) < TM.lower (ctxOf iv) ((s5Of iv).lamT[k]! - (s5Of iv).lamT[j]!) → rhoR iv j t < rhoR iv k t := by
    intro k j hk hj hlow
    have e : (TM.lower (ctxOf iv) ((s5Of iv).lamT[k]! - (s5Of iv).lamT[j]!) : ℝ) ≤
        (rhoR iv k t - rhoR iv j t) * 2 ^ Q :=
      TM.lower_le (TM.encl_sub (lamT_encl_sj h1 h4 hH hfr hgp htr hs1 hk)
        (lamT_encl_sj h1 h4 hH hfr hgp htr hs1 hj)) ht
    have h0 : (0 : ℝ) < (TM.lower (ctxOf iv) ((s5Of iv).lamT[k]! - (s5Of iv).lamT[j]!) : ℝ) := by
      exact_mod_cast hlow
    have h3 : 0 < (rhoR iv k t - rhoR iv j t) * 2 ^ Q := lt_of_lt_of_le h0 e
    have h4' := (mul_pos_iff_of_pos_right hQp).mp h3
    linarith
  have r01 := step 0 1 (by norm_num) (by norm_num) o1
  have r12 := step 1 2 (by norm_num) (by norm_num) o2
  have r23 := step 2 3 (by norm_num) (by norm_num) o3
  intro a b hab hb
  interval_cases b <;> interval_cases a <;> linarith

theorem sepOk_of_X {iv : IvData} (hX : XOK_SJ iv) : sepOkOf iv = true := by
  unfold XOK_SJ extraOkOf_SJx extraOkOf_SJ at hX
  simp only [Bool.and_eq_true] at hX
  exact hX.1.1

/-- ★ **S3** (stmt_S3_gaps) for the small-J core c: c₊ > 0 (IR.s3_cR_pos) and the core-5c S3 at each t of the interval,
with the frame order of rho_order_sj -/
theorem S3_holds (h0b : stmt_S0_applyK) (h1 : stmt_S1_frame) (h2 : stmt_S2_lam5) (h4 : stmt_S4_L5) :
    stmt_S3_gaps := by
  intro iv hH hX hfr hpt hgp htr hs1 hord
  refine ⟨lt_of_lt_of_le (IR.s3_cR_pos h1 hH hfr hs1) (le_max_left _ _), fun k hk t ht => ?_⟩
  exact s3_core h0b h1 h2 hH hfr hpt hgp (sepOk_of_X hX) ht (rho_order_sj h1 h4 hH hfr hgp htr hs1 hord ht) k hk

end G2Num.CertSJ3Y.P3

#check @G2Num.CertSJ3Y.P3.S3_holds
#print axioms G2Num.CertSJ3Y.P3.S3_holds
