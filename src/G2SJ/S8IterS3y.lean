/- generated from G2SJ3.S8IterS 6bdfa325 -/
/-
G2SJ3.S8IterS (small-J S10 port, stage S8 part 1, over G2SJ.Spec4h): my N = 3 G2Num.S3S8Iter (dfae9315) in the staged
small-J core (mode S, then hand patches). The class iteration itOf = iterS step by step (sizes, the rescaling
polynomials q, the products; the step is P14.iterStepOf), q > 0 on the interval, the cut iterates as functions φ_i
(VTEncl through stmt_S0_vtmv, closed as T3.S0_vtmv_full), and their coordinate vectors. Op mode: the step is the replay matrix of the
vertically cut kind S, vecAt φ_{i+1} = q_{i+1} s M_L vecAt φ_i with M_L = MOp3 at Lv = L and s = c₊⁵ e^{-κ t}; embS3 φ_0 =
q0 e^{-kb t} P_L b (the boundary function bFnS of G2SJ3.BvecM).
-/
import G2SJ.BvecM3y
import G2SJ.T3Full3y2
import G2SJ.BvecS3y
import G2Num.SJ3Y.S3S10SignH

set_option autoImplicit false

noncomputable section

namespace G2Num.CertSJ3Y.S10

open G2Num.CertSJ3N G2S4a G2Kernel G2Num.PilotS3c G2Num.Link5c G2Num.LinkS3c G2Num.Link G2Num.L7 G2Num.CertSJ3Y.P14 MeasureTheory
open scoped InnerProductSpace

/-! ### arrays -/

theorem push_get_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : ℕ} (hi : i < a.size) : (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i hi, Array.getElem_push_lt]

theorem push_get_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

/-! ### the rescaling polynomials -/

/-- the polynomial of a Taylor model with point coefficients (its lower ends) -/
def qFn (q : TM) (t : ℝ) : ℝ := (q.a0.lo : ℝ) / 2 ^ Q + (q.a1.lo : ℝ) / 2 ^ Q * t + (q.a2.lo : ℝ) / 2 ^ Q * t ^ 2

theorem qpoly_spec {c : Ctx} {nn q : TM} (h : qpolyC c nn = some q) :
    q = ⟨SI.pt (TM.mid (TM.inv c nn).a0), SI.pt (TM.mid (TM.inv c nn).a1), SI.pt (TM.mid (TM.inv c nn).a2), SI.zero⟩ ∧
      TM.lower c q > 0 := by
  unfold qpolyC at h
  dsimp only at h
  split_ifs at h with h1 h2
  obtain rfl := Option.some.inj h
  exact ⟨rfl, h2⟩

theorem qpoly_encl {h : ℤ} {nn q : TM} (hq : qpolyC (mkCtx h) nn = some q) : TM.Encl h q (qFn q) := by
  obtain ⟨e, _⟩ := qpoly_spec hq
  subst e
  exact ⟨_, _, _, SI.mem_pt _, SI.mem_pt _, SI.mem_pt _, fun t _ => ⟨0, TM.mem_zero, by simp [qFn, SI.pt]⟩⟩

theorem qpoly_pos {h : ℤ} {nn q : TM} (hq : qpolyC (mkCtx h) nn = some q) {t : ℝ} (ht : |t| * 2 ^ Q ≤ h) :
    0 < qFn q t := by
  have hl := TM.lower_le (qpoly_encl hq) ht
  have h2 := (qpoly_spec hq).2
  have h2' : (0 : ℝ) < (TM.lower (mkCtx h) q : ℝ) := by exact_mod_cast h2
  have hQ0 : (0 : ℝ) < 2 ^ Q := by positivity
  nlinarith

/-! ### the iteration -/

/-- the frame-0 vector of the iteration and the shifted boundary vector (core-5c mirror names over the staged records) -/
def phi0Of (iv : IvData) : VT := phi0S (s0Of iv) (s6Of iv)
def bvtOf (iv : IvData) : VT := (s7Of iv).bvt

theorem iterStep_some {iv : IvData} {s s' : ItSt} {i : ℕ} (h : iterStepOf iv s i = some s') :
    ∃ qj, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!)) =
        some qj ∧
      s'.1 = s.1.push (vsmul (ctxOf iv) qj ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!)) ∧
      s'.2.1 = s.2.1.push qj ∧
      s'.2.2.1 = s.2.2.1.push (TM.mul (ctxOf iv)
        (vdot (ctxOf iv) (phi0Of iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!))
        (TM.inv (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) s.1[i]!))) ∧
      s'.2.2.2 = s.2.2.2.push (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1 := by
  unfold iterStepOf iterStep at h
  simp only at h
  split at h
  · exact absurd h (by simp)
  · rename_i qj hqj
    split_ifs at h
    obtain rfl := (Option.some.inj h)
    exact ⟨qj, hqj, rfl, rfl, rfl, rfl⟩

/-- step i of the iteration: q_{i+1}, the iterate i + 1 and the products MV[i] -/
def StepOK (iv : IvData) (s : ItSt) (i : ℕ) : Prop :=
  ∃ qj, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!)) =
      some qj ∧
    s.1[i + 1]! = vsmul (ctxOf iv) qj ((vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1[0]!) ∧
    s.2.1[i + 1]! = qj ∧ s.2.2.2[i]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[i]!).1

theorem fold_spec (iv : IvData) (x0 : VT) (n : ℕ) (s : ItSt)
    (h : (List.range' 0 n).foldlM (iterStepOf iv) ((#[x0], #[TM.ofSI 0], #[TM.ofSI 0], #[]) : ItSt) = some s) :
    s.1.size = n + 1 ∧ s.2.1.size = n + 1 ∧ s.2.2.1.size = n + 1 ∧ s.2.2.2.size = n ∧ s.1[0]! = x0 ∧
      ∀ i < n, StepOK iv s i := by
  induction n generalizing s with
  | zero =>
    simp only [List.range'_zero, List.foldlM_nil] at h
    obtain rfl := (Option.some.inj h)
    exact ⟨rfl, rfl, rfl, rfl, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
    rw [List.range'_1_concat, List.foldlM_append] at h
    simp only [Nat.zero_add, List.foldlM_cons, List.foldlM_nil] at h
    obtain ⟨s0, h0, h1⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨hs1, hs2, hs3, hs4, hx0, hok⟩ := ih s0 h0
    have h1' : iterStepOf iv s0 n = some s := by
      obtain ⟨s1, hs1', hs1''⟩ := Option.bind_eq_some_iff.mp h1
      rw [hs1']; simpa using hs1''
    obtain ⟨qj, hq, e1, e2, e3, e4⟩ := iterStep_some h1'
    refine ⟨by rw [e1, Array.size_push, hs1], by rw [e2, Array.size_push, hs2], by rw [e3, Array.size_push, hs3],
      by rw [e4, Array.size_push, hs4], by rw [e1, push_get_lt _ _ (by omega), hx0], fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · obtain ⟨q, hq', f1, f2, f3⟩ := hok i hi
      have g0 : s.1[i]! = s0.1[i]! := by rw [e1, push_get_lt _ _ (by omega)]
      have g1 : s.1[i + 1]! = s0.1[i + 1]! := by rw [e1, push_get_lt _ _ (by omega)]
      refine ⟨q, by rw [g0]; exact hq', by rw [g1, g0]; exact f1, ?_, ?_⟩
      · rw [e2, push_get_lt _ _ (by omega)]; exact f2
      · rw [e4, push_get_lt _ _ (by omega), g0]; exact f3
    · rw [hi]
      have g0 : s.1[n]! = s0.1[n]! := by rw [e1, push_get_lt _ _ (by omega)]
      refine ⟨qj, by rw [g0]; exact hq, ?_, ?_, ?_⟩
      · rw [g0, e1, show n + 1 = s0.1.size by omega, push_get_eq]
      · rw [e2, show n + 1 = s0.2.1.size by omega, push_get_eq]
      · rw [g0, e4, show n = s0.2.2.2.size by omega, push_get_eq]

theorem itOf_spec {iv : IvData} {s : ItSt} (h : itOf iv = some s) :
    ∃ q0, qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0 ∧
      s.1.size = iv.II + 2 ∧ s.2.1.size = iv.II + 2 ∧ s.2.2.1.size = iv.II + 2 ∧ s.2.2.2.size = iv.II + 2 ∧
      s.1[0]! = vsmul (ctxOf iv) q0 (bvtOf iv) ∧ (∀ i < iv.II + 1, StepOK iv s i) ∧
      s.2.2.2[iv.II + 1]! = (vtmv (ctxOf iv) (PTOf iv) (BLOf iv) kinds4 s.1[iv.II + 1]!).1 := by
  have hII : (s0Of iv).II = iv.II := rfl
  unfold itOf iterS at h
  rw [hII] at h
  split at h
  · exact absurd h (by simp)
  · rename_i q0 hq0
    split at h
    · exact absurd h (by simp)
    · rename_i s' hs'
      obtain rfl := (Option.some.inj h)
      obtain ⟨z1, z2, z3, z4, z5, z6⟩ := fold_spec iv _ (iv.II + 1) s' hs'
      refine ⟨q0, hq0, z1, z2, z3, by simp [z4], z5, fun i hi => ?_, ?_⟩
      · obtain ⟨q, hq, f1, f2, f3⟩ := z6 i hi
        exact ⟨q, hq, f1, f2, by simp only; rw [push_get_lt _ _ (by omega), f3]⟩
      · simp only
        rw [show iv.II + 1 = s'.2.2.2.size by omega, push_get_eq, ← show iv.II + 1 = s'.2.2.2.size by omega]
        rfl

/-! ### the cut iterates as functions -/

/-- φ_0 = q0 · bFn, φ_{i+1} = q_{i+1} · X~_S φ_i -/
def phiIt (iv : IvData) (s : ItSt) (q0 : TM) : ℕ → ℝ → ℕ → ℝ
  | 0 => fun t j => qFn q0 t * M.S10.bFnS iv t j
  | i + 1 => fun t j => qFn s.2.1[i + 1]! t *
      (if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv .S t ⟨j, h⟩ k * phiIt iv s q0 i t k.val else 0)

theorem phiIt_encl {iv : IvData} (hH : HypSJ iv) {s : ItSt} {q0 : TM}
    (hq0 : qpolyC (ctxOf iv) (vdot (ctxOf iv) (phi0Of iv) (bvtOf iv)) = some q0)
    (hx0 : s.1[0]! = vsmul (ctxOf iv) q0 (bvtOf iv)) (hok : ∀ i < iv.II + 1, StepOK iv s i) :
    ∀ i ≤ iv.II + 1, VTEncl ((s0Of iv).hq) s.1[i]! (nSt iv) (phiIt iv s q0 i) := by
  intro i hi
  induction i with
  | zero => rw [hx0]; exact encl_vsmul (qpoly_encl hq0) (M.S10.bvt_encl_S iv hH)
  | succ i ih =>
    obtain ⟨qj, hq, f1, f2, _⟩ := hok i (by omega)
    have hres := T3.S0_vtmv_full iv hH kinds4 s.1[i]! (phiIt iv s q0 i) (ih (by omega)) 0 (by decide)
    rw [f1]
    have e : phiIt iv s q0 (i + 1) = fun t j => qFn qj t *
        (if h : j < nSt iv then ∑ k : Fin (nSt iv), Xtil iv kinds4[0]! t ⟨j, h⟩ k * phiIt iv s q0 i t k.val else 0) := by
      funext t j; simp only [phiIt, f2]; rfl
    rw [e]
    exact encl_vsmul (qpoly_encl hq) hres

/-! ### the iterates as coordinate vectors and in L² -/

theorem embS_smul {m : ℕ} (st : Fin m → Fin 3 → ℕ) (a : ℝ) (y : EuclideanSpace ℝ (Fin m)) :
    embS3 st (a • y) = a • embS3 st y := by
  unfold embS3
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PiLp.smul_apply, smul_eq_mul, mul_smul]

/-- the scale of X~: s = c₊⁵ e^{-κ t} -/
def sR (iv : IvData) (t : ℝ) : ℝ := cP iv ^ 5 * Real.exp (-(kapR iv * t))

/-- the replay matrix of the cut kind S at t (op mode, vertical labels at most Lv = L): X~ = s M_L -/
def ML (iv : IvData) (t : ℝ) : Matrix (Fin (nSt iv)) (Fin (nSt iv)) ℝ :=
  MOp3 G2Num.Link.sixjR G2Num.Link.three0R (J0S3 iv + t) iv.L iv.L (wA .S (J0S3 iv + t)) (wB .S (J0S3 iv + t)) (stE iv)

theorem Xtil_S_eq (iv : IvData) (t : ℝ) : Xtil iv .S t = sR iv t • ML iv t := rfl

theorem vecAt_phiIt_succ (iv : IvData) (s : ItSt) (q0 : TM) (i : ℕ) (t : ℝ) :
    vecAt (nSt iv) (phiIt iv s q0 (i + 1)) t =
      (qFn s.2.1[i + 1]! t * sR iv t) • Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t) := by
  ext j
  rw [PiLp.smul_apply, toEuclideanLin_apply_coord]
  simp only [vecAt, PiLp.toLp_apply, phiIt, dite_eq_left j.isLt, Xtil, Matrix.smul_apply, smul_eq_mul, sR, ML]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

theorem embS_phiIt_succ (iv : IvData) (s : ItSt) (q0 : TM) (i : ℕ) (t : ℝ) :
    embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 (i + 1)) t) = (qFn s.2.1[i + 1]! t * sR iv t) •
      embS3 (stE iv) (Matrix.toEuclideanLin (ML iv t) (vecAt (nSt iv) (phiIt iv s q0 i) t)) := by
  rw [vecAt_phiIt_succ, embS_smul]

/-- hand block (N = 3): the coordinates in the signed basis do not see P_L (PL_eS for e_s, and e'_s = ± e_s) -/
theorem coordS_PL (L : ℕ) {m : ℕ} {st : Fin m → Fin 3 → ℕ} (hst : IsEnum L st) (x : Lp ℝ 2 (mu3 3)) :
    coordS3 st (PL 3 L x) = coordS3 st x := by
  ext i
  simp only [coordS3, PiLp.toLp_apply]
  rw [← sa_inner _ (PL_isSelfAdjoint L)]
  unfold eS3
  rw [map_smul, PL_eS (by norm_num) (Finset.mem_filter.mp (mem_enum hst i)).1]

theorem PL_PL (L : ℕ) (x : Lp ℝ 2 (mu3 3)) : PL 3 L (PL 3 L x) = PL 3 L x := by
  rw [← ContinuousLinearMap.comp_apply, PL_idem (by norm_num) L]

theorem embS_phiIt_zero {iv : IvData} (hH : HypSJ iv) (s : ItSt) (q0 : TM) {t : ℝ} (hJ : 0 < J0S3 iv + t) :
    embS3 (stE iv) (vecAt (nSt iv) (phiIt iv s q0 0) t) =
      (qFn q0 t * Real.exp (-(M.S10.kbR iv * t))) • PL 3 iv.L (bvec 3 (J0S3 iv + t)) := by
  have hst : IsEnum iv.L (stE iv) := T3.stE_isEnum3_full iv
  have e : vecAt (nSt iv) (phiIt iv s q0 0) t = (qFn q0 t * Real.exp (-(M.S10.kbR iv * t))) •
      coordS3 (stE iv) (PL 3 iv.L (bvec 3 (J0S3 iv + t))) := by
    rw [coordS_PL iv.L hst]
    ext j
    simp only [vecAt, PiLp.toLp_apply, phiIt, M.S10.bFnS, dite_eq_left j.isLt, PiLp.smul_apply, smul_eq_mul, coordS3]
    ring
  have hb := bvec_mem (N := 3) (by norm_num) hJ
  rw [e, embS_smul, embS3_coordS3 G2Num.Link.sixjR G2Num.Link.three0R (hH.2.1 iv.L) hst _ (PL_mem iv.L _ hb) (PL_PL iv.L _)]

end G2Num.CertSJ3Y.S10
